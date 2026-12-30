"""Offline source checks and optional Lean verification. Python 3.10+, stdlib only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "lean"
LOCK = json.loads((ROOT / "proof-lock.json").read_text(encoding="utf-8"))
ENTRY = "Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount"
CHECKS = ("AuditPackage", "AuditAllEven")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module(name):
    return name.removesuffix(".lean").replace("/", ".")


def file_for(name, suffix=".lean"):
    return Path(*name.split(".")).with_suffix(suffix)


def verify_files(folder, expected):
    for relative, checksum in expected.items():
        f = folder / relative
        require(f.is_file() and digest(f) == checksum, f"Missing or changed file: {f}")


def plan():
    actual = {f.relative_to(SRC).as_posix() for f in SRC.rglob("*.lean")}
    require(actual == set(LOCK["sources"]), "Source list differs from proof-lock.json")
    verify_files(SRC, LOCK["sources"])
    require((ROOT / "lean-toolchain").read_text().strip() == LOCK["toolchain"],
            "Lean toolchain differs from lock")
    public = {module(n) for n in LOCK["dependencies"] if n.endswith(".lean")}
    local = {module(n) for n in actual}
    deps = {}
    for name in sorted(local):
        code = (SRC / file_for(name)).read_text(encoding="utf-8")
        imports = re.findall(r"^import\s+([\w.]+)", code, re.M)
        for dep in imports:
            require(dep in public or dep in local or dep.split(".")[0] == "Mathlib",
                    f"Unknown import in {name}: {dep}")
        deps[name] = [x for x in imports if x in local]

    def ordered(roots):
        done, active, result = set(), set(), []
        def visit(n):
            if n in done:
                return
            require(n not in active, f"Cyclic import: {n}")
            active.add(n)
            for d in deps[n]:
                visit(d)
            active.remove(n)
            result.append(n)
            done.add(n)
        for n in roots:
            visit(n)
        return result

    base = set(ordered([ENTRY]))
    extension = set(ordered(["GoldbachAllEven"]))
    require(len(base) == 120 and len(public) == 23, "Unexpected dependency count")
    require(extension == (base - {ENTRY}) | {"GoldbachAllEven"},
            "Unexpected extension dependencies")
    order = ordered(CHECKS)
    require(set(order) == local and len(local) == 124, "Unreachable or missing module")
    print("Source checks passed: 120 base modules, 2 extensions, 2 audits.")
    print("The extension uses 119 base modules and excludes the adjacent-pair theorem.")
    return public, base, order


def stage(objects, work, name):
    src = objects / file_for(name, ".olean")
    require(src.is_file(), f"Prebuilt module not found: {src}")
    out = work / src.relative_to(objects)
    out.parent.mkdir(exist_ok=True, parents=True)
    # Lean resolves the entire Conjectures namespace from one directory.
    for suffix in ("", ".private", ".server"):
        f = Path(str(src) + suffix)
        if f.is_file():
            shutil.copyfile(f, str(out) + suffix)
    ir = src.with_suffix(".ir")
    if ir.is_file():
        shutil.copyfile(ir, out.with_suffix(".ir"))


def check_audit(name, report):
    code = (SRC / file_for(name)).read_text(encoding="utf-8")
    expected = re.findall(r"^#print axioms (\S+)$", code, re.M)
    require(len(expected) == (8 if name == "AuditPackage" else 17), "Audit list changed")
    for decl in expected:
        match = re.search(re.escape("'" + decl + "'") + r" depends on axioms:\s*\[([^\]]*)\]", report)
        require(match is not None, f"No axiom report for {decl}")
        used = set(map(str.strip, match.group(1).split(",")))
        require(used <= ALLOWED, f"Unexpected axioms for {decl}: {used - ALLOWED}")
    print(f"{name}: {len(expected)} declarations checked", flush=True)


def build(args, public, base, order):
    upstream = args.upstream.resolve()
    verify_files(upstream, LOCK["dependencies"])
    objects = (args.objects or upstream / ".lake/build/lib/lean").resolve()
    require(objects.is_dir(), f"Missing prebuilt dependencies: {objects}")
    version = subprocess.check_output(["lean", "--version"], cwd=SRC, encoding="utf-8")
    require(LOCK["lean_revision"] in version, "Unexpected Lean compiler: " + version)
    print(version.strip())
    out = ROOT / ".build"
    out.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out, prefix="lean-") as folder:
        work = Path(folder)
        for name in sorted(public):
            stage(objects, work, name)
        if args.reuse:
            print("Using trusted cached objects for the 120 base modules.")
            for name in sorted(base):
                stage(args.reuse.resolve(), work, name)
        env = os.environ.copy()
        paths = [work, objects]
        paths += [Path(x).resolve() for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
        env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
        todo = [n for n in order if not args.reuse or n not in base]
        for i, name in enumerate(todo, 1):
            print(f"[{i}/{len(todo)}] {name}", flush=True)
            command = ["lean", f"-j{args.jobs}", "-DautoImplicit=false",
                       "-DrelaxedAutoImplicit=false", "--tstack=131072"]
            if name not in CHECKS:
                obj = work / file_for(name, ".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                command.extend(["-o", str(obj)])
            command.append(str(file_for(name)))
            result = subprocess.run(command, cwd=SRC, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if result.stdout:
                print(result.stdout, end="", flush=True)
            require(result.returncode == 0, f"Lean failed for {name} ({result.returncode})")
            if name in CHECKS:
                check_audit(name, result.stdout)
    print("Lean verification and both axiom audits passed.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--upstream", type=Path, help="pinned goldbach-proofs/lean directory")
    p.add_argument("--objects", type=Path, help="compiled community modules (lib/lean root)")
    p.add_argument("--reuse", type=Path, help="trusted matching base objects (lib/lean root)")
    p.add_argument("--jobs", type=int, default=2, help="threads within one Lean process")
    p.add_argument("--list-deps", action="store_true", help="list external Conjectures modules")
    args = p.parse_args()
    if args.jobs <= 0 or (not args.upstream and (args.objects or args.reuse)):
        p.error("use positive --jobs and supply --upstream for Lean checks")
    if args.list_deps:
        print(" ".join(sorted(module(n) for n in LOCK["dependencies"] if n.endswith(".lean"))))
        return
    public, base, order = plan()
    if args.upstream:
        build(args, public, base, order)
    else:
        print("No Lean process was run. See REPRODUCE.md for the full check.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))

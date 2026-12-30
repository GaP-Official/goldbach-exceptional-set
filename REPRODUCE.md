# Reproducing the Lean checks

[English overview](README.md) · [中文概览](README.zh.md) · [源码与依赖清单](proof-lock.json)

## 1. Check the source package

From the root of this repository, run with Python 3.10 or newer. No third-party Python packages are needed.

```sh
python3 verify.py
```

This offline check compares SHA-256 digests with `proof-lock.json`, checks the import graph for cycles and missing local files, and verifies that the extension reaches all 119 supporting modules without importing the original theorem. It does not run Lean. These hashes detect differences from the supplied manifest. They do not authenticate its origin.

在 Windows 中可用 `python` 代替 `python3`。不带参数时只检查文件与依赖图。执行 Lean 检查需要提供上游 `lean` 源码目录及相应的编译产物。

## 2. Use the pinned upstream environment

| Component | Version |
| --- | --- |
| [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da) | `fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da` |
| Lean | `4.36.0`, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Community modules | 23 source hashes in [proof-lock.json](proof-lock.json) |

Use a checkout of the pinned project with its existing Lake manifest. The repository includes the new proofs and certificates. Mathlib, GRH and the upstream community modules are external. Use a trusted compatible environment with their compiled artifacts already available when possible. Do not run `lake update`.

The following POSIX shell example assumes you are at this repository's root and already have the upstream checkout and compiled dependencies. Change the path assigned to `UP`. The argument to `--upstream` is the upstream **lean directory**, not its parent. Running through `lake env` supplies the imported libraries to Lean.

```sh
PROJECT="$PWD"
UP="/path/to/goldbach-proofs/lean"
cd "$UP"
lake env lean --version
lake env python3 "$PROJECT/verify.py" --upstream "$UP"
```

If setting up a separate checkout from scratch, a possible preparation sequence is below. It requires Git, Python and elan. This can entail a substantial download and build. Skip it for a prepared environment. Run the commands in a shell starting at this project's root, with a new target directory next to the project.

```sh
PROJECT="$PWD"
git clone --config core.autocrlf=false --no-checkout --filter=blob:none https://github.com/CGandGameEngineLearner/goldbach-proofs.git ../goldbach-proofs-pinned
git -C ../goldbach-proofs-pinned checkout --detach fbbe8ff1e9d338b3da4d2b2267e1b6d7527f37da
cd ../goldbach-proofs-pinned/lean
lake exe cache get
lake build $(python3 "$PROJECT/verify.py" --list-deps)
lake env python3 "$PROJECT/verify.py" --upstream "$PWD"
```

Keep LF line endings in the checkout. The script checks the upstream manifest, project file, toolchain and community source digests. It uses prebuilt external modules and compiles the 120 files of the base proof from source, both extension modules and both audit files. A temporary output directory under `.build/` isolates the run. The script does not download dependencies or write into an existing proof cache.

## 3. Reuse a trusted base build

For a quicker check, supply `--reuse` with a directory containing the original 120 compiled modules. They must correspond to exactly the base sources in the manifest. `--objects` optionally overrides the upstream community object directory, which defaults to `$UP/.lake/build/lib/lean`. Each path must be the directory **containing** `Conjectures/`. If GRH is stored separately, include the directory containing `Main.olean`, `Lib/` and `New/` in `LEAN_PATH`.

```sh
# Use PROJECT and UP from step 2 and run in "$UP".
BASE="/path/to/trusted-base/lib/lean"
lake env python3 "$PROJECT/verify.py" --upstream "$UP" --reuse "$BASE" --jobs 2
```

PowerShell equivalent, starting in the release directory.

```powershell
$project = (Get-Location).Path
$upstream = 'D:\path\to\goldbach-proofs\lean'
$base = 'D:\path\to\trusted-base\lib\lean'
Push-Location -LiteralPath $upstream
try {
  lake env python "$project\verify.py" --upstream "$upstream" --reuse "$base" --jobs 2
} finally {
  Pop-Location
}
```

This mode trusts the supplied base objects. It compiles the two extension sources and runs both audits. It does not validate that a third party's object files were built from the claimed sources. Use step 2 without `--reuse` to rebuild the base proof. The flag `--jobs` controls threads within one Lean process. The script checks one module at a time.

## 4. Inspect the results

- [AuditPackage.lean](lean/AuditPackage.lean) checks eight declarations from the adjacent-pair proof. [Recorded output](docs/AuditPackage.txt).
- [AuditAllEven.lean](lean/AuditAllEven.lean) displays the extension statements, checks 17 declarations, and derives the original target by inclusion. [Recorded output](docs/AuditAllEven.txt).

An unexpected axiom, missing report or failed compilation produces a nonzero exit status. The expected final line is `Lean verification and both axiom audits passed.` The allowed names are `propext`, `Classical.choice` and `Quot.sound`. Review the theorem types as well as their axiom reports.

本机核验使用了已编译的上游依赖与原题缓存。`--reuse` 模式会复编新增的区间证明和累计证明，并执行两份公理检查。省略 `--reuse` 时会逐个编译原题的 120 个模块。核对时请同时阅读定理的类型和公理清单，特别是 `GoldbachAllEven.simultaneous` 中共同的阈值与指数余量。

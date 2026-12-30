import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.OrdClose
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitAssemblyCount
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesFinal
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkLabels
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkKlBudget
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkPayoff

/-!
# A ninth-root bound for all exceptional even numbers in [X, 2X)

The eight imports above are the supporting modules. The theorem on
adjacent pairs is not imported. We use its ordinary-column construction.
We select labels directly from all exceptional even integers. The
contradiction uses Walk.reject on this family, independently of any
representation property of a neighbouring integer.
-/

open Finset Filter
open scoped Classical
noncomputable section

namespace GoldbachAllEven

/-- Even natural numbers that are not the sum of two primes.
The two primes may coincide. -/
def exceptional (m : ℕ) : Prop := Even m ∧ AdjacentPair.bad m

/-- The full exceptional set in the half-open dyadic interval. -/
def block (X : ℕ) : Finset ℕ := (Ico X (2 * X)).filter exceptional

end GoldbachAllEven

namespace AdjacentPair.Walk
open AdjacentPair.Ord Selberg Reflect

variable {X W R : ℕ} {Y K ρ ξ κ : ℝ}

private theorem block_maps (hw : 0 < W) (R : ℕ) :
    ∀ x ∈ GoldbachAllEven.block X, color W R x ∈ boxes X W R := by
  intro x hx
  have hu := (mem_Ico.mp (mem_filter.mp hx).1).2
  exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw),mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right hu.le))⟩

/-- Extract one fibre. There is only one non-representation assumption on each label. -/
private theorem block_pick (hw : 0 < W) (hK : 0 < K)
    (hh : (boxes X W R).card * K < ((GoldbachAllEven.block X).card:ℝ)) :
    ∃ U : Finset ℤ, U.Nonempty ∧ Labels X W R U ∧ K ≤ U.card := by
  obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (block_maps (X := X) hw R) (b := K) (by rwa [nsmul_eq_mul])
  let V := (GoldbachAllEven.block X).filter fun x => color W R x = c
  let U := V.image (fun x : ℕ => (x:ℤ))
  have he : U.card = V.card := card_image_of_injective _ Int.ofNat_injective
  have hk : K ≤ U.card := by rw [he];exact hc.le
  refine ⟨U,card_pos.mp (by exact_mod_cast hK.trans_le hk),?_,hk⟩
  constructor
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hI,heven,hbad⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨hl,hu⟩ := mem_Ico.mp hI
    exact ⟨by omega, by omega, by exact_mod_cast heven, by simpa using hbad⟩
  intro x hx y hy
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  exact color_near ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

private theorem block_many (hx : 1 ≤ X) (hξ : 0 < ξ) (hw : 0 < W) (hw' : (W:ℝ) ≤ Y)
    (hy : 20 ≤ Y) (hY : Y = (X:ℝ)^ρ)
    (hm : (X:ℝ)^(κ + 2*ξ + 10*ρ) < (GoldbachAllEven.block X).card) :
    ∃ U : Finset ℤ, U.Nonempty ∧ Labels X W (radius X ξ) U ∧
      (X:ℝ)^κ * Y^8 ≤ U.card := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hpos : 0 < (X:ℝ) := by positivity
  apply block_pick hw (by positivity)
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right
    (box_count hx hξ hw' hy) (by positivity)).trans ?_) hm
  rw [show (X:ℝ)^(2*ξ)*Y^2 * ((X:ℝ)^κ*Y^8) =
    ((X:ℝ)^κ*(X:ℝ)^(2*ξ))*Y^10 by ring,hY,← Real.rpow_mul_natCast hpos.le,
    ← Real.rpow_add hpos,← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le hx'
  push_cast
  linarith

/-- The underlying selection and rejection argument works for all even exceptions.
The order of the quantifiers over the two levels and the approximation degree
is inherited from `choose` and `reject`. -/
theorem transfer_all (h : Ordinary wheel) :
    ∃ β : ℝ, 0 < β ∧ β < 1/9 ∧
      ∀ᶠ X : ℕ in atTop, ((GoldbachAllEven.block X).card : ℝ) ≤ (X:ℝ)^β := by
  obtain ⟨κ,s,C,η,γ,ξ,hκ,_,hs,hc,hη,hγ,hξ,hgap,ho⟩ := h
  let ρ := min (ξ/8) (min (1/8) ((1/9-(κ+2*ξ))/20))
  have hp : 0 < ρ := by
    have h0 := sub_pos.mpr hgap
    unfold ρ
    positivity
  have hp1 : 8*ρ ≤ ξ := by
    have h : ρ ≤ ξ/8 := min_le_left _ _
    linarith
  have hp2 : 8*ρ ≤ 1 := by
    have h : ρ ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hp3 : κ+2*ξ+10*ρ < 1/9 := by
    have h : ρ ≤ (1/9-(κ+2*ξ))/20 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨κ + 2*ξ + 10*ρ, by positivity, hp3, ?_⟩
  obtain ⟨N,hN⟩ := choose hp
  let r := min s (min 1 (ρ/(2*degree N)))
  have hd : 0 < degree N := by have := degree_ge N;omega
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r/4 ≤ s := by
    have h : r ≤ s := min_le_left _ _
    linarith
  have hr2 : r/4 < 1 := by
    have h : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr3 : ∀ i ≤ N, 2*r*degree i ≤ ρ := by
    intro i hi
    have h : r ≤ ρ / (2*degree N) := (min_le_right _ _).trans (min_le_right _ _)
    have hle : degree i ≤ degree N := by
      unfold degree
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have h' := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hle : (degree i:ℝ) ≤ degree N) hr.le
    linarith only [h',(le_div_iff₀ (by positivity)).mp h]
  obtain ⟨n,hn⟩ := reject hκ hc hη hγ hξ hp hp1 hp2 hr hr1 hr2 ho
  obtain ⟨J,hJ⟩ := hN n
  have hall : ∀ᶠ X : ℕ in atTop, ∀ i ∈ Iic N, ∀ j ∈ Iic J,
      ∀ U : Finset ℤ, ∀ hu : U.Nonempty, Labels X (wheel X) (radius X ξ) U →
      Choice hu i j n ((X:ℝ)^κ) ((X:ℝ)^ρ) → False :=
    (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun j _ => hn i (hr3 i (mem_Iic.mp hi)) j
  filter_upwards [hall,hJ,wheel_small hp,(growth hp).eventually_ge_atTop 20,
    eventually_ge_atTop 1] with X hbad hv hw hy hx
  by_contra! hm
  obtain ⟨A,ha,hl,hsize⟩ := block_many hx hξ (wheel_pos X) hw hy rfl hm
  obtain ⟨U,hu,hU,i,hi,j,hj,hc'⟩ := hv A ha hl.diam _ hsize
  exact hbad i (mem_Iic.mpr hi) j (mem_Iic.mpr hj) U hU (hl.sub hu) hc'

end AdjacentPair.Walk

namespace GoldbachAllEven

/-- Keep half the exponent slack in the ordinary estimate. -/
theorem block_saving :
    ∃ β : ℝ, 0 < β ∧ β < 1/9 ∧
      ∀ᶠ X : ℕ in atTop, ((block X).card : ℝ) ≤ (X:ℝ)^β := by
  obtain ⟨K, hK, hT⟩ := Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix
  have geometry := AdjacentPair.Long.geometric_of_saving AdjacentPair.Projective.Stage.saving
  have translation := AdjacentPair.Long.translation_of_geometric geometry
  exact AdjacentPair.Walk.transfer_all
    (AdjacentPair.Ord.ordinary_of_twist hK hT translation AdjacentPair.Shares.witness)

theorem ninth_of_bound {n X : ℕ} {β : ℝ} (hx : 1 ≤ X)
    (hβ : β ≤ 1/9) (h : (n:ℝ) ≤ (X:ℝ)^β) : n^9 ≤ X := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hv := h.trans (Real.rpow_le_rpow_of_exponent_le hx' hβ)
  have hp := pow_le_pow_left₀ (by positivity) hv 9
  rw [← Real.rpow_mul_natCast (by positivity)] at hp
  norm_num at hp
  exact_mod_cast hp

theorem block_eventually : ∀ᶠ X : ℕ in atTop, (block X).card ^ 9 ≤ X := by
  obtain ⟨β,_,hβ,h⟩ := block_saving
  filter_upwards [h,eventually_ge_atTop 1] with X hv hx
  exact ninth_of_bound hx hβ.le hv

/-- The complete interval statement with the exceptional predicate expanded. -/
theorem interval :
    ∃ T : ℕ, ∀ X ≥ T,
      ((Ico X (2*X)).filter (fun m =>
        Even m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q)).card ^ 9 ≤ X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp block_eventually
  refine ⟨T, fun X hX => ?_⟩
  have heq : ((Ico X (2*X)).filter (fun m =>
      Even m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q)) = block X := by
    ext n
    simp only [block, mem_filter, exceptional, AdjacentPair.bad]
  rw [heq]
  exact hT X hX

end GoldbachAllEven
end

import GoldbachAllEven

/-!
# The cumulative count of binary Goldbach exceptions

Use the dyadic result on [⌊X/2⌋+1, 2(⌊X/2⌋+1)). This covers all integers above
⌊X/2⌋ and at most X, for both parities of X. A strong induction absorbs the
whole geometric tail with a constant independent of the scale.
-/

open Finset Filter Asymptotics
open scoped Classical
noncomputable section

namespace GoldbachAllEven

/-- Inclusive count. Even 0 and 2 are allowed, so this also bounds the usual
count starting at 4. -/
def count (X : ℕ) : ℕ := ((range (X+1)).filter exceptional).card

/-- Usual convention for the binary Goldbach exceptional-counting function. -/
def E (X : ℕ) : ℕ := ((Icc 4 X).filter exceptional).card

theorem E_le_count (X : ℕ) : E X ≤ count X := by
  apply card_le_card
  intro m hm
  obtain ⟨hi,he⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2), he⟩

private theorem count_trivial (X : ℕ) : count X ≤ X+1 := by
  unfold count
  exact (card_filter_le _ _).trans (card_range _).le

/-- An upper bound rather than equality allows the last interval to extend
past X by one when X is even. -/
theorem count_split (X : ℕ) :
    count X ≤ count (X/2) + (block (X/2+1)).card := by
  unfold count
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro m hm
  obtain ⟨hi,he⟩ := mem_filter.mp hm
  have hmX := mem_range.mp hi
  by_cases h : m ≤ X/2
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, he⟩))

private theorem half_power (X : ℕ) {β : ℝ} (hb : 0 < β) :
    (2:ℝ)^β * ((X/2:ℕ):ℝ)^β ≤ (X:ℝ)^β := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hb.le
  exact_mod_cast (show 2 * (X/2) ≤ X by omega)

/-- Preserve the same positive exponent in passing from dyadic intervals to
the initial segment. The implicit constant may depend on β and the threshold. -/
theorem sum_blocks {β : ℝ} (hb : 0 < β)
    (h : ∀ᶠ Y : ℕ in atTop, ((block Y).card : ℝ) ≤ (Y:ℝ)^β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 1 ≤ X → (count X : ℝ) ≤ C * (X:ℝ)^β := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  let C : ℝ := max (2*(T:ℝ)+2) ((2:ℝ)^β / ((2:ℝ)^β - 1))
  have h0 : 2*(T:ℝ)+2 ≤ C := le_max_left _ _
  have hC : 1 ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have h2 : 1 < (2:ℝ)^β := Real.one_lt_rpow (by norm_num) hb
  have hcoeff : C ≤ (C-1)*(2:ℝ)^β := by
    have hh : (2:ℝ)^β / ((2:ℝ)^β - 1) ≤ C := le_max_right _ _
    have hm := (div_le_iff₀ (sub_pos.mpr h2)).mp hh
    linarith only [hm]
  refine ⟨C, hC, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hx
    by_cases hl : X ≤ 2*T+1
    · have ht : (count X : ℝ) ≤ 2*(T:ℝ)+2 := by
        exact_mod_cast ((count_trivial X).trans (by omega : X+1 ≤ 2*T+2))
      have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
      exact (ht.trans h0).trans (le_mul_of_one_le_right (zero_le_one.trans hC)
        (Real.one_le_rpow hx' hb.le))
    have hsmall := ih (X/2) (by omega) (by omega)
    have hblock : ((block (X/2+1)).card:ℝ) ≤ (X:ℝ)^β :=
      (hT _ (by omega : T ≤ X/2+1)).trans
        (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast (show X/2+1 ≤ X by omega)) hb.le)
    have hprev : (count (X/2):ℝ) ≤ (C-1)*(X:ℝ)^β := by
      calc
        _ ≤ C * ((X/2:ℕ):ℝ)^β := hsmall
        _ ≤ ((C-1)*(2:ℝ)^β) * ((X/2:ℕ):ℝ)^β :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = (C-1) * ((2:ℝ)^β * ((X/2:ℕ):ℝ)^β) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (half_power X hb) (sub_nonneg.mpr hC)
    calc
      _ ≤ (count (X/2):ℝ) + ((block (X/2+1)).card:ℝ) := by exact_mod_cast count_split X
      _ ≤ (C-1)*(X:ℝ)^β + (X:ℝ)^β := add_le_add hprev hblock
      _ = _ := by ring

/-- One fixed exponent strictly below 1/9 suffices for the cumulative count.
Absorb the constant by using part of the remaining exponent slack. -/
theorem joint_saving :
    ∃ b : ℝ, 0 < b ∧ b < 1/9 ∧
      ∀ᶠ X : ℕ in atTop, ((block X).card : ℝ) ≤ (X:ℝ)^b ∧
        (count X : ℝ) ≤ (X:ℝ)^b := by
  obtain ⟨β,hb,hb9,h⟩ := block_saving
  obtain ⟨C,_,hC⟩ := sum_blocks hb h
  obtain ⟨b,hl,hu⟩ := exists_between hb9
  refine ⟨b, hb.trans hl, hu, ?_⟩
  filter_upwards [h, (AdjacentPair.Walk.growth (sub_pos.mpr hl)).eventually_ge_atTop C,
      eventually_ge_atTop 1] with X hblock hX hx
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  refine ⟨hblock.trans (Real.rpow_le_rpow_of_exponent_le hx1 hl.le), ?_⟩
  calc
    _ ≤ C * (X:ℝ)^β := hC X hx
    _ ≤ (X:ℝ)^(b-β) * (X:ℝ)^β := mul_le_mul_of_nonneg_right hX (by positivity)
    _ = _ := by rw [← Real.rpow_add hx', sub_add_cancel]

theorem cumulative_saving :
    ∃ b : ℝ, 0 < b ∧ b < 1/9 ∧
      ∀ᶠ X : ℕ in atTop, (count X : ℝ) ≤ (X:ℝ)^b := by
  obtain ⟨b,hb,hb9,h⟩ := joint_saving
  exact ⟨b,hb,hb9,h.mono fun _ hx => hx.2⟩

/-- Both conclusions with the same exponent saving and the same threshold. -/
theorem simultaneous :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/9 ∧ ∃ T : ℕ, ∀ X ≥ T,
      ((block X).card : ℝ) ≤ (X:ℝ)^(1/9-δ) ∧
      (E X : ℝ) ≤ (X:ℝ)^(1/9-δ) := by
  obtain ⟨b,hb,hb9,h⟩ := joint_saving
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨1/9-b, sub_pos.mpr hb9, by linarith, T, fun X hX => ?_⟩
  rw [sub_sub_cancel]
  exact ⟨(hT X hX).1, le_trans (Nat.cast_le.mpr (E_le_count X)) (hT X hX).2⟩

/-- A fixed positive saving in the exponent for the usual counting function. -/
theorem E_saving :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/9 ∧
      ∀ᶠ X : ℕ in atTop, (E X : ℝ) ≤ (X:ℝ)^(1/9-δ) := by
  obtain ⟨δ,hδ,hδ9,T,hT⟩ := simultaneous
  exact ⟨δ,hδ,hδ9,eventually_atTop.mpr ⟨T,fun X hx => (hT X hx).2⟩⟩

/-- All even exceptions at or below X, including the two trivial inputs. -/
theorem count_ninth : ∀ᶠ X : ℕ in atTop, (count X)^9 ≤ X := by
  obtain ⟨b,_,hb,h⟩ := cumulative_saving
  filter_upwards [h,eventually_ge_atTop 1] with X hX hx
  exact ninth_of_bound hx hb.le hX

private theorem littleO_of_le_count (F : ℕ → ℕ) (hf : ∀ X, F X ≤ count X) :
    (fun X : ℕ => (F X : ℝ)) =o[atTop] (fun X : ℕ => (X:ℝ)^(1/9:ℝ)) := by
  obtain ⟨b,_,hb,h⟩ := cumulative_saving
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [h,(AdjacentPair.Walk.growth (sub_pos.mpr hb)).eventually_ge_atTop (1/c),
      eventually_ge_atTop 1] with X hX hbig hx
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hh : 1 ≤ c * (X:ℝ)^(1/9-b) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hbig
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (F X)),
    abs_of_nonneg (by positivity : 0 ≤ (X:ℝ)^(1/9:ℝ))]
  calc
    _ ≤ (count X : ℝ) := by exact_mod_cast hf X
    _ ≤ (X:ℝ)^b := hX
    _ ≤ (c * (X:ℝ)^(1/9-b)) * (X:ℝ)^b := le_mul_of_one_le_left (by positivity) hh
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx', sub_add_cancel]

/-- Every exception is counted, even at 0 and 2. -/
theorem count_littleO :
    (fun X : ℕ => (count X : ℝ)) =o[atTop] (fun X : ℕ => (X:ℝ)^(1/9:ℝ)) :=
  littleO_of_le_count count fun _ => le_rfl

/-- The usual inclusive count is little-o of the ninth root. -/
theorem E_littleO :
    (fun X : ℕ => (E X : ℝ)) =o[atTop] (fun X : ℕ => (X:ℝ)^(1/9:ℝ)) :=
  littleO_of_le_count E E_le_count

theorem E_bigO :
    (fun X : ℕ => (E X : ℝ)) =O[atTop] (fun X : ℕ => (X:ℝ)^(1/9:ℝ)) :=
  E_littleO.isBigO

/-- The same asymptotic for a real upper limit x, with the endpoint included. -/
theorem E_real_littleO :
    (fun x : ℝ => (E ⌊x⌋₊ : ℝ)) =o[atTop] (fun x : ℝ => x^(1/9:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  have h := (tendsto_nat_floor_atTop (α := ℝ)).eventually (E_littleO.bound hc)
  filter_upwards [h, eventually_ge_atTop 0] with x hX hx
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (⌊x⌋₊:ℝ)^(1/9:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ x^(1/9:ℝ))]
  exact Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) (by norm_num)

theorem E_real_bigO :
    (fun x : ℝ => (E ⌊x⌋₊ : ℝ)) =O[atTop] (fun x : ℝ => x^(1/9:ℝ)) :=
  E_real_littleO.isBigO

/-- The usual count has ninth power at most X for all sufficiently large X. -/
theorem cumulative :
    ∃ T : ℕ, ∀ X ≥ T,
      ((Icc 4 X).filter (fun m =>
        Even m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q)).card ^ 9 ≤ X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp count_ninth
  refine ⟨T, fun X hX => ?_⟩
  have heq : ((Icc 4 X).filter (fun m =>
      Even m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q)) = (Icc 4 X).filter exceptional := by
    ext n
    simp only [mem_filter, exceptional, AdjacentPair.bad]
  rw [heq]
  exact (Nat.pow_le_pow_left (E_le_count X) 9).trans (hT X hX)

end GoldbachAllEven
end

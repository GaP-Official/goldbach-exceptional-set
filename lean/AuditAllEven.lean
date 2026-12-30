import GoldbachCumulative

open Finset
open scoped Classical

/-- The original frozen statement follows by taking a subset. This check
does not invoke the submitted theorem. -/
theorem GoldbachAllEven.recover_adjacent : AdjacentPair.Target := by
  obtain ⟨T,hT⟩ := GoldbachAllEven.interval
  refine ⟨T,fun X hX => ?_⟩
  refine le_trans (Nat.pow_le_pow_left (card_le_card ?_) 9) (hT X hX)
  intro m hm
  obtain ⟨hI, he, h0, _⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hI, he, h0⟩

#check GoldbachAllEven.interval
#check GoldbachAllEven.block_saving
#check GoldbachAllEven.cumulative_saving
#check GoldbachAllEven.simultaneous
#check GoldbachAllEven.E_saving
#check GoldbachAllEven.count_ninth
#check GoldbachAllEven.cumulative
#check GoldbachAllEven.E_littleO
#check GoldbachAllEven.E_bigO
#check GoldbachAllEven.E_real_littleO
#check GoldbachAllEven.E_real_bigO
#print axioms AdjacentPair.Walk.transfer_all
#print axioms GoldbachAllEven.block_saving
#print axioms GoldbachAllEven.interval
#print axioms GoldbachAllEven.count_split
#print axioms GoldbachAllEven.sum_blocks
#print axioms GoldbachAllEven.joint_saving
#print axioms GoldbachAllEven.simultaneous
#print axioms GoldbachAllEven.cumulative_saving
#print axioms GoldbachAllEven.count_ninth
#print axioms GoldbachAllEven.count_littleO
#print axioms GoldbachAllEven.E_littleO
#print axioms GoldbachAllEven.E_bigO
#print axioms GoldbachAllEven.E_saving
#print axioms GoldbachAllEven.E_real_littleO
#print axioms GoldbachAllEven.E_real_bigO
#print axioms GoldbachAllEven.cumulative
#print axioms GoldbachAllEven.recover_adjacent

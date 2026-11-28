import OMAStatements.S_oeis_a159082

-- Reduction oeis-a159082.R1 of oeis-a159082: splits the target conjunction into 3 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a159082_R1

open OMA.S_oeis_a159082

/-- Step H1 of the reduction. -/
def H1 : Prop := a159082Set.Infinite

/-- Step H2 of the reduction. -/
def H2 : Prop := {k : ℕ | k ∈ a159082Set ∧ k.Prime}.Infinite

/-- Step H3 of the reduction. -/
def H3 : Prop := {k : ℕ | k ∈ a159082Set ∧ IsSquare k}.Infinite

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a159082.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a159082_R1

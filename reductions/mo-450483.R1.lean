import OMAStatements.S_mo_450483

-- Reduction mo-450483.R1 of mo-450483: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_mo_450483_R1

open OMA.S_mo_450483

/-- Step H1 of the reduction. -/
def H1 : Prop := (∃ x y z : ℚ, z ^ 3 - 1 = x ^ 4 + y ^ 4 ∧ x ^ 4 + y ^ 4 ≠ 0)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∃ x y z : ℚ, z ^ 3 - z = x ^ 4 + y ^ 4 ∧ x ^ 4 + y ^ 4 ≠ 0)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_450483.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_450483_R1

import OMAStatements.S_oeis_a037197

-- Reduction oeis-a037197.R1 of oeis-a037197: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a037197_R1

open OMA.S_oeis_a037197

/-- Step H1 of the reduction. -/
def H1 : Prop := S.Infinite

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, 10 ^ 6 < n → a n < n ^ 2

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037197.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a037197_R1

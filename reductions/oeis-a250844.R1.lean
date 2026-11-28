import OMAStatements.S_oeis_a250844

-- Reduction oeis-a250844.R1 of oeis-a250844: splits the target conjunction into 3 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a250844_R1

open OMA.S_oeis_a250844

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, a n + 42 ≤ a (n + 1))

/-- Step H2 of the reduction. -/
def H2 : Prop := {n : ℕ | a (n + 1) = a n + 42}.Infinite

/-- Step H3 of the reduction. -/
def H3 : Prop := (∀ n : ℕ, a (n + 1) = a n + 42 →
      ∃ y : ℕ, a n = 7 ^ 1 + y ^ 7 ∧ a (n + 1) = 7 ^ 2 + y ^ 7)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a250844.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a250844_R1

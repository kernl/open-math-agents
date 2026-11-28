import OMAStatements.S_oeis_a303432

-- Reduction oeis-a303432.R1 of oeis-a303432: splits the target conjunction into 3 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a303432_R1

open OMA.S_oeis_a303432

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
      n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
      n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d)

/-- Step H3 of the reduction. -/
def H3 : Prop := (∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
      n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a303432.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a303432_R1

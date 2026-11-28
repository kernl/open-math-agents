import OMAStatements.S_oeis_a238458

-- Reduction oeis-a238458.R1 of oeis-a238458: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a238458_R1

open OMA.S_oeis_a238458

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (2 * P (n - p) + 1).Prime)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 3 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (2 * P (n - p) - 1).Prime)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238458.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238458_R1

import OMAStatements.S_oeis_a237598

-- Reduction oeis-a237598.R1 of oeis-a237598: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a237598_R1

open OMA.S_oeis_a237598

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 0 < n → 0 < a n)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, 9 < n → ∃ k, 0 < k ∧ 2 * k < prime n ∧
        ∃ t : ℕ, Nat.primeCounting (k * n) = t * (t + 1) / 2

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237598.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a237598_R1

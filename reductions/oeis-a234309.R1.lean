import OMAStatements.S_oeis_a234309

-- Reduction oeis-a234309.R1 of oeis-a234309: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a234309_R1

open OMA.S_oeis_a234309

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 5 < n → ∃ k : ℕ, 2 < k ∧ 2 * k ≤ n ∧
      (2 ^ Nat.totient k + 2 ^ Nat.totient (n - k) - 1).Prime)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 1 < n →
      (∃ k : ℕ, 0 < k ∧ k < n ∧ (2 ^ k + 2 ^ Nat.totient (n - k) - 1).Prime) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧
        (2 ^ ArithmeticFunction.sigma 1 j + 2 ^ Nat.totient (n - j) - 1).Prime))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234309.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a234309_R1

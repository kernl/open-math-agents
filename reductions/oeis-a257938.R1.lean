import OMAStatements.S_oeis_a257938

-- Reduction oeis-a257938.R1 of oeis-a257938: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a257938_R1

open OMA.S_oeis_a257938

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ i j k : ℕ, 0 < i ∧ i < j ∧ j < k ∧
        prime (k * n) - 1 = (prime (i * n) - 1) * (prime (j * n) - 1))

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ m : ℤ, m ≠ 0 → ∀ n : ℕ, 1 ≤ n → ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((prime (a * n) : ℤ) + m) * ((prime (b * n) : ℤ) + m) = (prime (c * n) : ℤ) + m

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257938.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a257938_R1

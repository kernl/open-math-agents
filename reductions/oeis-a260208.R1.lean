import OMAStatements.S_oeis_a260208

-- Reduction oeis-a260208.R1 of oeis-a260208: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a260208_R1

open OMA.S_oeis_a260208

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * p * n + 1 = Nat.nth Nat.Prime (q * n - 1))

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ a : ℕ, 0 < a → Even a → ∀ b : ℤ, (b = 1 ∨ b = -1) → ∀ n : ℕ, 1 ≤ n →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
          (a : ℤ) * p * n + b = (Nat.nth Nat.Prime (q * n - 1) : ℤ)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260208.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a260208_R1

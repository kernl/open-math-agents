import OMAStatements.S_oeis_a260197

-- Reduction oeis-a260197.R1 of oeis-a260197: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a260197_R1

open OMA.S_oeis_a260197

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        Nat.primeCounting (p * n) = Nat.nth Nat.Prime (q * n - 1))

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.primeCounting (p * n) = q * n

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260197.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a260197_R1

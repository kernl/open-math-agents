import OMAStatements.S_oeis_a257928

-- Reduction oeis-a257928.R1 of oeis-a257928: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a257928_R1

open OMA.S_oeis_a257928

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧
        Nat.primeCounting (p * n) = Nat.primeCounting (q * n) * Nat.primeCounting (r * n))

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        Nat.primeCounting (p * n) = Nat.primeCounting (q * n) + Nat.primeCounting (r * n)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257928.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a257928_R1

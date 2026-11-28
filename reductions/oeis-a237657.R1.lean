import OMAStatements.S_oeis_a237657

-- Reduction oeis-a237657.R1 of oeis-a237657: splits the target conjunction into 4 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a237657_R1

open OMA.S_oeis_a237657

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 8 < n → 0 < a n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 1 < n → ∃ p, p.Prime ∧ p ≤ n ∧ (n + Nat.primeCounting p).Prime)

/-- Step H3 of the reduction. -/
def H3 : Prop := (∀ n : ℕ, 5 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting p).Prime)

/-- Step H4 of the reduction. -/
def H4 : Prop := ∀ n : ℕ, 20 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a237657.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a237657_R1

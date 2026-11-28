import OMAStatements.S_oeis_a237615

-- Reduction oeis-a237615.R1 of oeis-a237615: splits the target conjunction into 4 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a237615_R1

open OMA.S_oeis_a237615

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 5 < n → 0 < a n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 4 ≤ n → ∃ k, 0 < k ∧ k < n ∧ (k ^ 2 + k - 1).Prime ∧
        (Nat.primeCounting (k * n) + 1).Prime)

/-- Step H3 of the reduction. -/
def H3 : Prop := (∀ n : ℕ, 6 < n → ∃ k, 0 < k ∧ k < n ∧ (k ^ 2 + k - 1).Prime ∧
        (Nat.primeCounting (k * n) - 1).Prime)

/-- Step H4 of the reduction. -/
def H4 : Prop := ∀ n : ℕ, 15 < n → ∃ k, 0 < k ∧ k < n ∧ (Nat.primeCounting k - 1).Prime ∧
        (Nat.primeCounting (k * n)).Prime

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a237615.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a237615_R1

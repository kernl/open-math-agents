import OMAStatements.S_oeis_a158979

-- Reduction oeis-a158979.R1 of oeis-a158979: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a158979_R1

open OMA.S_oeis_a158979

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 0 < n → ∃ m : ℕ, n < m ∧ Nat.Prime (n ^ 4 + m ^ 4))

/-- Step H2 of the reduction. -/
def H2 : Prop := Set.Infinite {n : ℕ | Nat.Prime (n ^ 4 + (n + 1) ^ 4)}

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a158979.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a158979_R1

import OMAStatements.S_oeis_a031930

-- Reduction oeis-a031930.R1 of oeis-a031930: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a031930_R1

open OMA.S_oeis_a031930

/-- Step H1 of the reduction. -/
def H1 : Prop := {p : ℕ | IsTerm p}.Infinite

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
        (Nat.nth IsTerm n : ℝ) < (Nat.nth IsTerm (n - 1) : ℝ) ^ (1 + 1 / (n : ℝ))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031930.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a031930_R1

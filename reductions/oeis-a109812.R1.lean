import OMAStatements.S_oeis_a109812

-- Reduction oeis-a109812.R1 of oeis-a109812: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a109812_R1

open OMA.S_oeis_a109812

/-- Step H1 of the reduction. -/
def H1 : Prop := (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ C * n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ C : ℝ, 0 < C → ∃ n : ℕ, 1 ≤ n ∧ C * a n < n)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109812.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a109812_R1

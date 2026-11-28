import OMAStatements.S_oeis_a153367

-- Reduction oeis-a153367.R1 of oeis-a153367: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a153367_R1

open OMA.S_oeis_a153367

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 0 < n → (a n : ℝ) =
      ((2 : ℝ) ^ n)⁻¹ * ((5 - Real.sqrt 5) ^ n * (-5 + 3 * Real.sqrt 5) +
        (5 + Real.sqrt 5) ^ n * (5 + 3 * Real.sqrt 5)) / (5 * Real.sqrt 5))

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 2 < n → (a n : ℤ) = 5 * a (n - 1) - 5 * a (n - 2))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a153367.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a153367_R1

import OMAStatements.S_wp_hadamard_s_maximal_determinant_problem

-- Reduction wp-hadamard-s-maximal-determinant-problem.R1 of wp-hadamard-s-maximal-determinant-problem: splits the target conjunction into 4 steps.
-- Credit: @kernl

namespace OMA.R_wp_hadamard_s_maximal_determinant_problem_R1

open OMA.S_wp_hadamard_s_maximal_determinant_problem
open Matrix

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 0 < n → (D n : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2))

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 0 < n → (D n : ℝ) = (n : ℝ) ^ ((n : ℝ) / 2) → n = 1 ∨ n = 2 ∨ 4 ∣ n)

/-- Step H3 of the reduction. -/
def H3 : Prop := (∀ n : ℕ, 0 < n → n % 2 = 1 →
      (D n : ℝ) ≤ Real.sqrt ((2 : ℝ) * n - 1) * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2))

/-- Step H4 of the reduction. -/
def H4 : Prop := ( (∀ n : ℕ, 0 < n → n % 4 = 2 →
      (D n : ℝ) ≤ ((2 : ℝ) * n - 2) * ((n : ℝ) - 2) ^ (((n : ℝ) - 2) / 2)) ∧ (∀ n : ℕ, 0 < n → D n = 2 ^ (n - 1) * D01 (n - 1)) ∧ (∀ n : ℕ, 0 < n → ∀ M : Matrix (Fin n) (Fin n) ℤ, IsPM1 M → (2 : ℤ) ^ (n - 1) ∣ M.det) )

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_hadamard_s_maximal_determinant_problem.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_wp_hadamard_s_maximal_determinant_problem_R1

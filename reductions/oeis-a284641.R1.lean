import OMAStatements.S_oeis_a284641

-- Reduction oeis-a284641.R1 of oeis-a284641: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a284641_R1

open OMA.S_oeis_a284641

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, ∃ b : Fin 12 → ℕ, (∀ i, IsTriangularSquare (b i)) ∧ ∑ i, b i = n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, ∃ (r : ℕ) (b : Fin r → ℕ), r ≤ 12 ∧
      (∀ i, IsTriangularSquare (b i)) ∧ ∑ i, b i = n)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284641.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a284641_R1

import OMAStatements.S_mo_507228

-- Reduction mo-507228.R1 of mo-507228: splits the target conjunction into 3 steps.
-- Credit: @kernl

namespace OMA.R_mo_507228_R1

open OMA.S_mo_507228
open scoped BigOperators

/-- Step H1 of the reduction. -/
def H1 : Prop := ∀ k : ℕ, 2 < k → (∀ n : ℕ, 2 ^ k - 2 ≤ n → sumWithLcm k n)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ k : ℕ, 2 < k → (∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n)

/-- Step H3 of the reduction. -/
def H3 : Prop := ∀ k : ℕ, 2 < k → ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M ≤ n → sumWithProduct k n

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_507228.main := by
  intro h1 h2 h3 x1 x2
  exact ⟨h1 x1 x2, h2 x1 x2, h3 x1 x2⟩

end OMA.R_mo_507228_R1

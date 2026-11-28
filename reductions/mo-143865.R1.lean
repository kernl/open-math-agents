import OMAStatements.S_mo_143865

-- Reduction mo-143865.R1 of mo-143865: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_mo_143865_R1

open OMA.S_mo_143865

/-- Step H1 of the reduction. -/
def H1 : Prop := ∀ a : ℝ, 0 < a → (∃ x, Recurs a x)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ a : ℝ, 0 < a → ∀ x, Recurs a x →
    (∀ r : ℝ, 0 < r → (OrderOf x (fun n => (n:ℝ)^r) ↔
      (a < 1 ∧ r=1) ∨ (1 ≤ a ∧ a < 2 ∧ r=2) ∨
        (2 < a ∧ r=1+Real.log a/Real.log 2))) ∧
    (a=2 → OrderOf x (fun n => (n:ℝ)^2*Real.log n)) ∧
    (∀ i j : ℕ, 0 < i → 0 < j →
      (x (i+j)=cost a x i j ↔
        (a < 1 ∧ (i=1 ∨ j=1)) ∨ a=1 ∨ (1 < a ∧ i ≤ j+1 ∧ j ≤ i+1)))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_143865.main := by
  intro h1 h2 x1 x2
  exact ⟨h1 x1 x2, h2 x1 x2⟩

end OMA.R_mo_143865_R1

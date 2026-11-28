import OMAStatements.S_oeis_a238646

-- Reduction oeis-a238646.R1 of oeis-a238646: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a238646_R1

open OMA.S_oeis_a238646

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 3 < n → 0 < a n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([4, 10, 12, 14, 16, 24, 36] : List ℕ)))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238646.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238646_R1

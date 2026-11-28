import OMAStatements.S_oeis_a304522

-- Reduction oeis-a304522.R1 of oeis-a304522: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a304522_R1

open OMA.S_oeis_a304522

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 0 < n → 0 < a n)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → a n = 1 → n = 1 ∨ n = 2 ∨ n = 27 ∨ n = 83 ∨ n = 31509

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304522.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a304522_R1

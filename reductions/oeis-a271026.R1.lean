import OMAStatements.S_oeis_a271026

-- Reduction oeis-a271026.R1 of oeis-a271026: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a271026_R1

open OMA.S_oeis_a271026

/-- Step H1 of the reduction. -/
def H1 : Prop := ∀ n : ℕ, 0 < a n

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, (a n = 1 →
      n ∈ ({0, 47, 61, 62, 112, 175, 448, 573, 714, 1073, 1175, 1839, 2167, 8043, 13844} : Finset
      ℕ))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271026.main := by
  intro h1 h2 x1
  exact ⟨h1 x1, h2 x1⟩

end OMA.R_oeis_a271026_R1

import OMAStatements.S_oeis_a238890

-- Reduction oeis-a238890.R1 of oeis-a238890: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a238890_R1

open OMA.S_oeis_a238890

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 0 < n → 0 < countPrimeDifferences n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 28 < n → countPrimeDifferences n ≠ 1)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238890.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238890_R1

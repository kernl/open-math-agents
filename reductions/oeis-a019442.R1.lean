import OMAStatements.S_oeis_a019442

-- Reduction oeis-a019442.R1 of oeis-a019442: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a019442_R1

open OMA.S_oeis_a019442

/-- Step H1 of the reduction. -/
def H1 : Prop := S = {m | m = 1 ∨ m = 2 ∨ (0 < m ∧ 4 ∣ m)}

/-- Step H2 of the reduction. -/
def H2 : Prop := PowerSeries.mk (fun n => (Nat.nth (· ∈ S) n : ℤ)) * (PowerSeries.X - 1) ^ 2 =
      2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + 1

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019442.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a019442_R1

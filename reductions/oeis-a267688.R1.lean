import OMAStatements.S_oeis_a267688

-- Reduction oeis-a267688.R1 of oeis-a267688: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a267688_R1

open OMA.S_oeis_a267688
open PowerSeries

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 5 ≤ n → (a n : ℚ) = 110 * a (n - 1) - 999 * a (n - 2) - 110 * a (n - 3) + 1000 * a (n - 4))

/-- Step H2 of the reduction. -/
def H2 : Prop := (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 - 100 * X) : PowerSeries ℚ) = 1 - X ^ 2 + 10 * X ^ 3 - 1000 * X ^ 4)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267688.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a267688_R1

import OMAStatements.S_oeis_a284350

-- Reduction oeis-a284350.R1 of oeis-a284350: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a284350_R1

open OMA.S_oeis_a284350
open PowerSeries

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 24 ≤ n → (a n : ℚ) = 2 * a (n - 1) + a (n - 8) - 2 * a (n - 9))

/-- Step H2 of the reduction. -/
def H2 : Prop := (PowerSeries.mk (fun n => (a n : ℚ)) * (2 * X ^ 9 - X ^ 8 - 2 * X + 1 : PowerSeries ℚ) = -32768 * X ^ 23 + 8192 * X ^ 22 - 6144 * X ^ 21 + 2560 * X ^ 20 + 768 * X ^ 19 + 256 * X ^ 18 + 32608 * X ^ 15 - 8144 * X ^ 14 + 6128 * X ^ 13 - 2544 * X ^ 12 - 768 * X ^ 11 - 132 * X ^ 10 - 20 * X ^ 9 - 11 * X ^ 8 + 158 * X ^ 7 - 46 * X ^ 6 + 26 * X ^ 5 - 10 * X ^ 4 - 2 * X ^ 3 + 6 * X ^ 2 - 2 * X + 1)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284350.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a284350_R1

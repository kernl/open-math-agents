import OMAStatements.S_oeis_a250065

-- Reduction oeis-a250065.R1 of oeis-a250065: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a250065_R1

open OMA.S_oeis_a250065
open PowerSeries

/-- Step H1 of the reduction. -/
def H1 : Prop := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 13 =
      X * (21 + 12011 * X + 757010 * X ^ 2 + 11894854 * X ^ 3 + 66128388 * X ^ 4
        + 153231228 * X ^ 5 + 158628614 * X ^ 6 + 73421530 * X ^ 7 + 14037031 * X ^ 8
        + 882297 * X ^ 9 + 8616 * X ^ 10)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, 13 < n →
      (a n : ℤ) = 13 * a (n - 1) - 78 * a (n - 2) + 286 * a (n - 3) - 715 * a (n - 4)
        + 1287 * a (n - 5) - 1716 * a (n - 6) + 1716 * a (n - 7) - 1287 * a (n - 8)
        + 715 * a (n - 9) - 286 * a (n - 10) + 78 * a (n - 11) - 13 * a (n - 12)
        + a (n - 13)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250065.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a250065_R1

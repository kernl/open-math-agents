import OMAStatements.S_oeis_a315418

-- Reduction oeis-a315418.R1 of oeis-a315418: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a315418_R1

open OMA.S_oeis_a315418
open PowerSeries

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 6 < n → a n = a (n - 1) + a (n - 5) - a (n - 6))

/-- Step H2 of the reduction. -/
def H2 : Prop := mk a * (X^6 - X^5 - X + 1 : PowerSeries ℤ) =
        X^6 + 5*X^5 + 5*X^4 + 4*X^3 + 5*X^2 + 5*X + 1

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a315418.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a315418_R1

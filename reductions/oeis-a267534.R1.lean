import OMAStatements.S_oeis_a267534

-- Reduction oeis-a267534.R1 of oeis-a267534: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a267534_R1

open OMA.S_oeis_a267534
open PowerSeries

/-- Step H1 of the reduction. -/
def H1 : Prop := (X * PowerSeries.mk (fun k => (term k : ℤ))) *
      ((1-X)^2*(1+X+X^2+X^3+X^4+X^5+X^6)) =
      X*(2+X)*(2+X+X^2+2*X^3+X^4+X^6)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 8 < n → (term (n-1) : ℤ) =
      (term (n-2):ℤ) + (term (n-8):ℤ) - (term (n-9):ℤ))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267534.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a267534_R1

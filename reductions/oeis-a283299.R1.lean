import OMAStatements.S_oeis_a283299

-- Reduction oeis-a283299.R1 of oeis-a283299: splits the target conjunction into 3 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a283299_R1

open OMA.S_oeis_a283299
open Classical

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 0 < a n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, a n = 1 ↔ n ∈ ({0, 3, 6, 8, 17, 23, 41, 128, 197, 372, 764, 1143, 1893, 3761, 4307, 6408,
        6918} : Finset ℕ))

/-- Step H3 of the reduction. -/
def H3 : Prop := ∀ n : ℕ, Odd n → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = n ∧ SqOrTwice (x + 2 * y + 3 * z)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a283299.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a283299_R1

import OMAStatements.S_oeis_a102297

-- Reduction oeis-a102297.R1 of oeis-a102297: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a102297_R1

open OMA.S_oeis_a102297

/-- Step H1 of the reduction. -/
def H1 : Prop := ∀ x m y n : ℕ, 2 ≤ x → 2 ≤ m → 2 ≤ y → 2 ≤ n → x ^ m + 1 = y ^ n → x ^ m = 8

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ x m y n : ℕ, 2 ≤ x → 2 ≤ m → 2 ≤ y → 2 ≤ n → x ^ m + 1 = y ^ n → y ^ n = 9

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a102297.main := by
  intro h1 h2 x1 x2 x3 x4 x5 x6 x7 x8 x9
  exact ⟨h1 x1 x2 x3 x4 x5 x6 x7 x8 x9, h2 x1 x2 x3 x4 x5 x6 x7 x8 x9⟩

end OMA.R_oeis_a102297_R1

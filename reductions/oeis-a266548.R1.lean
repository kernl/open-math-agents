import OMAStatements.S_oeis_a266548

-- Reduction oeis-a266548.R1 of oeis-a266548: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a266548_R1

open OMA.S_oeis_a266548

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ m : ℤ, ∃ x y p : ℕ, 0 < x ∧ 0 < y ∧ p.Prime ∧ (x : ℤ) ^ 2 + (y : ℤ) ^ 3 - (p : ℤ) ^ 3 = m)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ m : ℤ, ∃ x y p : ℕ, 0 < x ∧ 0 < y ∧ p.Prime ∧ (x : ℤ) ^ 2 - (y : ℤ) ^ 3 + (p : ℤ) ^ 3 = m

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266548.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a266548_R1

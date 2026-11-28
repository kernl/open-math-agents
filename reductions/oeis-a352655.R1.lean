import OMAStatements.S_oeis_a352655

-- Reduction oeis-a352655.R1 of oeis-a352655: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a352655_R1

open OMA.S_oeis_a352655

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ p : ℕ, p.Prime → 5 ≤ p → ∃ z : ℤ, a p - 2 = (p : ℚ) ^ 5 * z)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
        ∃ z : ℤ, a (p ^ r) - a (p ^ (r - 1)) = (p : ℚ) ^ (3 * r + 3) * z

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352655.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a352655_R1

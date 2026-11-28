import OMAStatements.S_oeis_a352656

-- Reduction oeis-a352656.R1 of oeis-a352656: splits the target conjunction into 3 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a352656_R1

open OMA.S_oeis_a352656

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ p r a b c : ℕ, p.Prime → 0 < r →
      ∃ t : ℤ, box (a*p^r) (b*p^r) (c*p^r) -
        box (a*p^(r-1)) (b*p^(r-1)) (c*p^(r-1)) ^ p = (p:ℚ)^(4*r)*t)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ p n r : ℕ, p.Prime → 0 < n → 0 < r →
      ∃ t : ℤ, a (n*p^r) - a (n*p^(r-1)) = (p:ℚ)^r*t)

/-- Step H3 of the reduction. -/
def H3 : Prop := (∀ p n r : ℕ, p.Prime → 0 < n → 0 < r →
      ∃ t : ℤ, a (n*p^r) - a (n*p^(r-1))^p = (p:ℚ)^(4*r)*t)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352656.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a352656_R1

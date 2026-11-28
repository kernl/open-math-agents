import OMAStatements.S_oeis_a023503

-- Reduction oeis-a023503.R1 of oeis-a023503: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a023503_R1

open OMA.S_oeis_a023503

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ IsGpf q (p - 1))

/-- Step H2 of the reduction. -/
def H2 : Prop := ({p : ℕ | p.Prime ∧ 3 ≤ p ∧ IsGpf 2 (p - 1)}.Finite ∧
      {p : ℕ | p.Prime ∧ IsGpf 3 (p - 1)}.Infinite)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023503.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a023503_R1

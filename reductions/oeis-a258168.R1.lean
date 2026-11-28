import OMAStatements.S_oeis_a258168

-- Reduction oeis-a258168.R1 of oeis-a258168: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a258168_R1

open OMA.S_oeis_a258168

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p ^ 2 + q) / 5 = n)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ i < 4, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 * n + i = p ^ 2 + q

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258168.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a258168_R1

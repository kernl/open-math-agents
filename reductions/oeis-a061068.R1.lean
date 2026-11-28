import OMAStatements.S_oeis_a061068

-- Reduction oeis-a061068.R1 of oeis-a061068: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a061068_R1

open OMA.S_oeis_a061068

/-- Step H1 of the reduction. -/
def H1 : Prop := {q : ℕ | q.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ q = b k}.Infinite

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ L : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i < L → ¬ (b (k + i)).Prime)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061068.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a061068_R1

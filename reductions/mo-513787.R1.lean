import OMAStatements.S_mo_513787

-- Reduction mo-513787.R1 of mo-513787: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_mo_513787_R1

open OMA.S_mo_513787

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ l : ℕ, ∃ n d : ℕ, ∀ i < l, s (n + i) = s n + i * d)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ l : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ j < l, 1 + j * k ∈ S)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_513787.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_513787_R1

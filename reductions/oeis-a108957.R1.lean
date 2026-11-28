import OMAStatements.S_oeis_a108957

-- Reduction oeis-a108957.R1 of oeis-a108957: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a108957_R1

open OMA.S_oeis_a108957

/-- Step H1 of the reduction. -/
def H1 : Prop := a108957Set.Infinite

/-- Step H2 of the reduction. -/
def H2 : Prop := {n : ℕ | n ∈ a108957Set ∧ n + 1 ∈ a108957Set}.Infinite

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108957.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a108957_R1

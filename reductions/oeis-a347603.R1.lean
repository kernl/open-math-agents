import OMAStatements.S_oeis_a347603

-- Reduction oeis-a347603.R1 of oeis-a347603: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a347603_R1

open OMA.S_oeis_a347603

/-- Step H1 of the reduction. -/
def H1 : Prop := Filter.Tendsto (fun N : ℕ => ((Set.ncard {k ∈ S | k ≤ N} : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0)

/-- Step H2 of the reduction. -/
def H2 : Prop := S.Infinite

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347603.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a347603_R1

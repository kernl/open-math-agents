import OMAStatements.S_oeis_a317518

-- Reduction oeis-a317518.R1 of oeis-a317518: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a317518_R1

open OMA.S_oeis_a317518

/-- Step H1 of the reduction. -/
def H1 : Prop := terms.ncard = 120

/-- Step H2 of the reduction. -/
def H2 : Prop := IsGreatest terms 7675044034503567507122937600

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317518.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a317518_R1

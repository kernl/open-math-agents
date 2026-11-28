import OMAStatements.S_mo_13933

-- Reduction mo-13933.R1 of mo-13933: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_mo_13933_R1

open OMA.S_mo_13933
open scoped BigOperators ContDiff

/-- Step H1 of the reduction. -/
def H1 : Prop := ∀ (m : Fin 3 → ℝ) (q : Positions) (tc : ℝ),
      (∀ i, 0 < m i) → StartsFromRest m q tc → AntitoneOn (inertia m q) (Set.Ioo 0 tc)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ (m : Fin 3 → ℝ) (q : Positions) (tc : ℝ),
      (∀ i, 0 < m i) → StartsFromRest m q tc → ((∀ i j, m i = m j) → OrderedSides q 0 →
          ∀ t ∈ Set.Ioo 0 tc, OrderedSides q t)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_13933.main := by
  intro h1 h2 x1 x2 x3 x4 x5
  exact ⟨h1 x1 x2 x3 x4 x5, h2 x1 x2 x3 x4 x5⟩

end OMA.R_mo_13933_R1

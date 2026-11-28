import OMAStatements.S_opg_universal_steiner_triple_systems

-- Reduction opg-universal-steiner-triple-systems.R1 of opg-universal-steiner-triple-systems: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_opg_universal_steiner_triple_systems_R1

open OMA.S_opg_universal_steiner_triple_systems

/-- Step H1 of the reduction. -/
def H1 : Prop := IsLeast {n : ℕ | HasUniversalSystem n} 13

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ blocks : Finset (Finset (Fin 13)),
        IsSteinerTripleSystem blocks → IsUniversal blocks

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_opg_universal_steiner_triple_systems.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_opg_universal_steiner_triple_systems_R1

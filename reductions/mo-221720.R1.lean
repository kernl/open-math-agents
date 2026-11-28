import OMAStatements.S_mo_221720

-- Reduction mo-221720.R1 of mo-221720: splits the target conjunction into 3 steps.
-- Credit: @kernl

namespace OMA.R_mo_221720_R1

open OMA.S_mo_221720
open FirstOrder FirstOrder.Language

/-- Step H1 of the reduction. -/
def H1 : Prop := ((∃ (c : Cardinal.{0}) (j : VSet c.ord ↪ₑ[setLang] VSet c.ord), ∃ x, j x ≠ x) ↔
    ∃ (c : Cardinal.{0}) (t : ℕ → UnaryTerm), RootChain c.ord t)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ (c : Cardinal.{0}) (t : ℕ → UnaryTerm), (Set.range t).Finite → ¬ RootChain c.ord t)

/-- Step H3 of the reduction. -/
def H3 : Prop := (∀ (c : Cardinal.{0}) (t : UnaryTerm), ¬ RootChain c.ord (fun _ => t))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_221720.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_221720_R1

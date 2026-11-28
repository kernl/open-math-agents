import OMAStatements.S_wp_decidable

-- Reduction wp-decidable.R1 of wp-decidable: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_wp_decidable_R1

open OMA.S_wp_decidable
open FirstOrder

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ (p : ℕ) [Fact p.Prime], hasDecidableTheory (LaurentSeries (ZMod p)))

/-- Step H2 of the reduction. -/
def H2 : Prop := hasDecidableTheory (RatFunc ℂ)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_wp_decidable.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_decidable_R1

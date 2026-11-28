import OMAStatements.S_oeis_a237839

-- Reduction oeis-a237839.R1 of oeis-a237839: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a237839_R1

open OMA.S_oeis_a237839

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 3 < n → 0 < a n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, 3 < n → a n = 1 → n ∈ ({5, 9, 25, 77, 104} : Finset ℕ))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237839.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a237839_R1

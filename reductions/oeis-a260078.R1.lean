import OMAStatements.S_oeis_a260078

-- Reduction oeis-a260078.R1 of oeis-a260078: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a260078_R1

open OMA.S_oeis_a260078

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ x ∈ S (-1) n, ∃ y ∈ S (-1) n, x + y ∈ S (-1) n ∧ x - y ∈ S (-1) n)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ m : ℤ, Int.gcd 6 m = 1 → ∀ n : ℕ, 1 ≤ n →
        ∃ x ∈ S m n, ∃ y ∈ S m n, x ≠ y ∧ x + y ∈ S m n ∧ x - y ∈ S m n

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260078.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a260078_R1

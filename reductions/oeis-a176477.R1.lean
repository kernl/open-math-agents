import OMAStatements.S_oeis_a176477

-- Reduction oeis-a176477.R1 of oeis-a176477: splits the target conjunction into 3 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a176477_R1

open OMA.S_oeis_a176477

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ a n = m)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n m : ℕ, 1 ≤ n → a n = m → (Odd m ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k))

/-- Step H3 of the reduction. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
        ((p : ℤ) ^ 8 ∣ (∑ k ∈ Finset.range p,
            ((21 * k ^ 3 + 22 * k ^ 2 + 8 * k + 1) * ((2 * k).choose k) ^ 7 * 256 ^ (p - 1 - k) : ℕ) : ℤ) -
          (p : ℤ) ^ 3 * 256 ^ (p - 1))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a176477.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a176477_R1

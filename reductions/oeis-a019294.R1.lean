import OMAStatements.S_oeis_a019294

-- Reduction oeis-a019294.R1 of oeis-a019294: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a019294_R1

open OMA.S_oeis_a019294
open Filter Topology ArithmeticFunction

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∃ C : ℝ, 1.6 ≤ C ∧ C < 1.7 ∧
      Tendsto (fun n : ℕ => Real.log (∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / Real.log n) atTop
        (𝓝 C))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019294.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a019294_R1

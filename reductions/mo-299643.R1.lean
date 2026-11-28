import OMAStatements.S_mo_299643

-- Reduction mo-299643.R1 of mo-299643: splits the target conjunction into 4 steps.
-- Credit: @kernl

namespace OMA.R_mo_299643_R1

open OMA.S_mo_299643
open MeasureTheory ProbabilityTheory Matrix Finset Set

/-- Step H1 of the reduction. -/
def H1 : Prop := (IsProbabilityMeasure lognormal ∧ lognormal ≪ volume ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => x^k) lognormal) ∧
      (∀ n (i j : Fin n), gram lognormal n i j=Real.exp (-2*((i.val:ℝ)-j.val)^2)) ∧
      ∀ n (i : Fin n), 1/3≤eigenvalue lognormal n i)

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ n : ℕ, ∃ i : Fin (n+1), eigenvalue symmetricUniform (n+1) i≤(2*(n:ℝ)+1)/4^(n-1))

/-- Step H3 of the reduction. -/
def H3 : Prop := (∀ n : ℕ, ∃ i : Fin (n+1), eigenvalue (gaussianReal 0 1) (n+1) i≤((n:ℝ)+1)/2^n)

/-- Step H4 of the reduction. -/
def H4 : Prop := (∀ n : ℕ, 0<n → ∀ (A : Mat n) (hA : A.PosDef), (∀ i,A i i=1) →
      (∀ k : ℕ, 0<k → ∀ i, traceBound A k≤hA.1.eigenvalues i) ∧
        ∃ k : ℕ, 0<k ∧ 0<traceBound A k)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_299643.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_mo_299643_R1

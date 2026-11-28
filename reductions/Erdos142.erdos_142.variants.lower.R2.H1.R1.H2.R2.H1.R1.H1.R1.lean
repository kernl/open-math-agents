import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1 of step
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1 (the dense cover bound).
-- Genuine split, not a top-level ∧-split: the sparse case (S.card^2 ≤ N, explicit cost 4N)
-- is isolated as H1, the dense hard core (N < S.card^2) as H2. Credit: @kernl

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1

open Erdos142 Filter

/-- Sparse case: a 4-AP-free set with S.card^2 ≤ N admits a 3-AP-free cover of cost ≤ 4N. -/
def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → S.card ^ 2 ≤ N →
    ∃ (q : ℕ) (B : Fin q → Finset ℕ),
      S ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (q : ℝ) ^ 2 * S.card ≤ 4 * N

/-- Dense hard core: eventually, every 4-AP-free S with N < S.card^2 has a 3-AP-free
cover with q^2 * S.card ≤ D^3 * N for an absolute D ≥ 2. -/
def H2 : Prop :=
  ∃ D : ℝ, 2 ≤ D ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → N < S.card ^ 2 →
    ∃ (q : ℕ) (B : Fin q → Finset ℕ),
      S ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (q : ℝ) ^ 2 * S.card ≤ D ^ 3 * N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨D, hD, hev⟩ := h2
  have hD0 : (0:ℝ) ≤ D := by linarith
  refine ⟨max D 2, le_max_right _ _, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hNpos
  intro S hS hf
  by_cases hdense : N < S.card ^ 2
  · intro _
    obtain ⟨q, B, hsub, hB, hcost⟩ := hN S hS hf hdense
    refine ⟨q, B, hsub, hB, ?_⟩
    exact hcost.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hD0 (le_max_left _ _) 3) (Nat.cast_nonneg N))
  · intro hd
    obtain ⟨q, B, hsub, hB, hcost⟩ := h1 N S hS hf (Nat.le_of_not_gt hdense)
    refine ⟨q, B, hsub, hB, ?_⟩
    have h8 : (4:ℝ) ≤ (max D 2) ^ 3 := by
      have h2 : (2:ℝ) ≤ max D 2 := le_max_right _ _
      calc (4:ℝ) = (2:ℝ) ^ 2 := by norm_num
        _ ≤ (2:ℝ) ^ 3 := by norm_num
        _ ≤ (max D 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    exact hcost.trans (mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg N))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1

import OMAReductions.R_Erdos388_erdos_388_variants_general_R1_H2_R1

-- Step Erdos388.erdos_388.variants.general.R1.H2.R1.H1: hypothesis H1 of reduction Erdos388.erdos_388.variants.general.R1.H2.R1
-- Credit: @dogaozden

open Finset in
theorem OMA.solution : OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1.H1 := by
  intro a b m₁ k₁ m₂ k₂ _ hb _ _ hm ham hlt he
  have hL : 0 < ∏ i ∈ Icc 1 k₁, (m₁ + i) := Finset.prod_pos (fun i hi => by
    have := (Finset.mem_Icc.mp hi).1; omega)
  have hdom : ∏ i ∈ Icc 1 k₁, (m₁ + i) ≤ ∏ i ∈ Icc 1 k₁, (m₂ + i) :=
    Finset.prod_le_prod' (fun i _ => by omega)
  have hnot : k₂ ∉ Icc 1 k₁ := fun h => by grind
  have hsub : insert k₂ (Icc 1 k₁) ⊆ Icc 1 k₂ := by grind
  have hU : (m₂ + k₂) * ∏ i ∈ Icc 1 k₁, (m₂ + i) ≤ ∏ j ∈ Icc 1 k₂, (m₂ + j) := by
    rw [← Finset.prod_insert hnot]
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    omega
  have h2 : ∏ j ∈ Icc 1 k₂, (m₂ + j) ≤ b * ∏ j ∈ Icc 1 k₂, (m₂ + j) :=
    Nat.le_mul_of_pos_left _ hb
  nlinarith

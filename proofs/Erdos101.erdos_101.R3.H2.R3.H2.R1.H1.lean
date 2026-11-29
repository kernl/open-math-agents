import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1
import Mathlib


-- Reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1 of step Erdos101.erdos_101.R3.H2.R3.H2.R1.H1
-- Credit: @PetrouilFan

/-!
# Vertical four-point lines are pairwise disjoint

The target is H1 of the merged reduction Erdos101.erdos_101.R3.H2.R3.H2.R1: the number of triples in
`T.powersetCard 3` that contain a vertical four-point edge of `T` is at most
`4 * T.card ^ 2`.  A vertical four-point edge lies on a vertical line determined
by two points of `T` with equal first coordinate; such a line meets `T` in
exactly four points because it belongs to `linesWithPointsFor 4`.

H1 is the exact target with one additional substantive premise: distinct such
vertical four-point lines of `T` are disjoint as subsets of `T`.  This is a real
structural restriction on the configuration, not a bookkeeping split or an
answer.  Dropping the premise recovers the open target verbatim, so H1 is a
genuine open weakening of it.

H2 supplies exactly that premise.  It is proved from upstream-proved affine
geometry: `mem_affineSpan_pair_iff_exists_lineMap_eq` and
`AffineMap.lineMap_apply_module` show that the line through two distinct points
with equal first coordinate is precisely the level set `{p | p 0 = x 0}`.
Two distinct level sets of the first-coordinate function are disjoint, so the
vertical four-point lines of `T` are pairwise disjoint on `T`.  The imported
parent provides the definition of `linesWithPointsFor` used here.
Both H1 and H2 are load-bearing in main.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1

open EuclideanGeometry
open scoped EuclideanGeometry
open scoped Classical

/-- A line through two distinct points with the same first coordinate is a
level set of that coordinate (upstream-proved affine-span parametrisation). -/
lemma vertical_line_mem {x y : ℝ²} (hxy0 : x 0 = y 0) (hne : x ≠ y) :
    ∀ p : ℝ², p ∈ line[ℝ, x, y] ↔ p 0 = x 0 := by
  have param (p : ℝ²) : p ∈ line[ℝ, x, y] ↔
      ∃ t : ℝ, ∀ i, p i = x i + t * (y i - x i) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, fun i => ?_⟩
      simp [AffineMap.lineMap_apply_module]
      ring
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      ext i
      simp [AffineMap.lineMap_apply_module]
      rw [ht i]
      ring
  intro p
  rw [param p]
  constructor
  · rintro ⟨t, ht⟩
    rw [ht 0, hxy0]
    ring
  · intro hp
    have hy1 : y 1 - x 1 ≠ 0 := by
      intro h
      have hy1eq : y 1 = x 1 := by linarith
      apply hne
      ext i
      fin_cases i
      · exact hxy0
      · exact hy1eq.symm
    refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
    rw [Fin.forall_fin_two]
    constructor
    · rw [hp, hxy0]
      ring
    · field_simp [hy1]
      ring

/-- Open core: the target bound with the proved vertical-disjointness premise added. -/
def H1 : Prop :=
  ∀ T : Finset ℝ²,
    (∀ L₁ L₂ : AffineSubspace ℝ ℝ²,
      L₁ ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      L₂ ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] = L₁) →
      (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] = L₂) →
      L₁ ≠ L₂ → Disjoint ((L₁ : Set ℝ²) ∩ (T : Set ℝ²)) ((L₂ : Set ℝ²) ∩ (T : Set ℝ²))) →
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2

/-- Upstream-proved bridge: vertical four-point lines are pairwise disjoint on T. -/
def H2 : Prop :=
  ∀ T : Finset ℝ²,
    (∀ L₁ L₂ : AffineSubspace ℝ ℝ²,
      L₁ ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      L₂ ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] = L₁) →
      (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] = L₂) →
      L₁ ≠ L₂ → Disjoint ((L₁ : Set ℝ²) ∩ (T : Set ℝ²)) ((L₂ : Set ℝ²) ∩ (T : Set ℝ²)))

/-- Distinct vertical four-point lines have distinct first coordinates, hence no
shared point of T. -/
lemma vertical_lines_disjoint : H2 := by
  intro T L1 L2 hL1 hL2 hvx hvy hne
  obtain ⟨x, hx, y, hy, hxy, hxy0, hL1eq⟩ := hvx
  obtain ⟨x', hx', y', hy', hxy', hxy0', hL2eq⟩ := hvy
  subst L1
  subst L2
  rw [Set.disjoint_left]
  intro p hp1 hp2
  apply hne
  have hp0 : p 0 = x 0 := (vertical_line_mem hxy0 hxy p).mp hp1.1
  have hp0' : p 0 = x' 0 := (vertical_line_mem hxy0' hxy' p).mp hp2.1
  have hxx' : x 0 = x' 0 := hp0.symm.trans hp0'
  ext q
  rw [vertical_line_mem hxy0 hxy q, vertical_line_mem hxy0' hxy' q, hxx']

/-- Compose the weakening with the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1.H1 := by
  intro h1 h2 T
  exact h1 T (h2 T)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1


-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1
-- Credit: @futurum-dev
-- four_points is copied from the merged reduction Erdos101.erdos_101.R5; vertical_line_mem is the lemma of the
-- reduction file.

/-! A counted triple is {x, y, z} with x, y on a common vertical four-point line. Given x in T, such a y lies on the
vertical line through x, which carries exactly four points of T, so there are at most four choices of y; with |T|
choices each for x and z there are at most 4 |T|^2 triples. The disjointness premise is not needed. -/

namespace OMA101Vert

open EuclideanGeometry
open scoped Classical

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma partners_le (T : Finset ℝ²) (x : ℝ²) :
    (T.filter (fun y => x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 := by
  rcases Finset.eq_empty_or_nonempty (T.filter (fun y => x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))) with h | ⟨y0, hy0⟩
  · rw [h]
    simp
  · obtain ⟨-, hne, h0, hL⟩ := Finset.mem_filter.mp hy0
    rw [← four_points hL]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyT, -, hy0', -⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyT,
      (OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.vertical_line_mem h0 hne y).mpr hy0'.symm⟩

end OMA101Vert

open EuclideanGeometry OMA101Vert in
open scoped Classical in
private theorem h1 : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.H1 := by
  intro T _
  let F : ℝ² → Finset ℝ² := fun x => T.filter (fun y => x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let D : Finset ((_ : ℝ²) × ℝ²) := T.sigma F
  let g : ((_ : ℝ²) × ℝ²) × ℝ² → Finset ℝ² := fun w => {w.1.1, w.1.2, w.2}
  have hsub : (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ⊆ (D ×ˢ T).image g := by
    intro s hs
    obtain ⟨hs3, x, hx, y, hy, hxy, h0, hL⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsT, hcard⟩ := Finset.mem_powersetCard.mp hs3
    obtain ⟨z, hzs, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x, y} : Finset ℝ²)) (t := s)
      (by rw [hcard]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
    have hzx : z ≠ x := fun h => hz (by rw [h]; exact Finset.mem_insert_self _ _)
    have hzy : z ≠ y := fun h => hz (by rw [h]; simp)
    have h3 : ({x, y, z} : Finset ℝ²).card = 3 :=
      Finset.card_eq_three.mpr ⟨x, y, z, hxy, Ne.symm hzx, Ne.symm hzy, rfl⟩
    have hsubs : ({x, y, z} : Finset ℝ²) ⊆ s := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hzs
    have heq : ({x, y, z} : Finset ℝ²) = s :=
      Finset.eq_of_subset_of_card_le hsubs (by rw [hcard, h3])
    refine Finset.mem_image.mpr ⟨(⟨x, y⟩, z), ?_, heq⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨hsT hx, ?_⟩, hsT hzs⟩
    exact Finset.mem_filter.mpr ⟨hsT hy, hxy, h0, hL⟩
  have hD : D.card ≤ 4 * T.card := by
    change (T.sigma F).card ≤ 4 * T.card
    rw [Finset.card_sigma]
    calc ∑ x ∈ T, (F x).card ≤ ∑ _x ∈ T, 4 := Finset.sum_le_sum (fun x _ => partners_le T x)
      _ = 4 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc _ ≤ ((D ×ˢ T).image g).card := Finset.card_le_card hsub
    _ ≤ (D ×ˢ T).card := Finset.card_image_le
    _ = D.card * T.card := Finset.card_product _ _
    _ ≤ 4 * T.card * T.card := Nat.mul_le_mul_right _ hD
    _ = 4 * T.card ^ 2 := by ring


-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1
-- Credit: @futurum-dev

/-! The reduction file itself proves this hypothesis as the lemma vertical_lines_disjoint: a line through two distinct
points with equal first coordinate is a level set of that coordinate, and distinct level sets are disjoint. -/

private theorem h2 : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.H2 :=
  OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.vertical_lines_disjoint

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1.H1 := OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.main h1 h2

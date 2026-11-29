import OMAReductions.R_Erdos396_erdos_396_R5_H3_R4
import Mathlib

/-! First hypothesis of the reduction by @Carson1903 in PR #70274.
For primes of equal logarithmic depth, the largest prime is smaller than the
square of every prime in the group. Their positive multiples up to that largest
prime are disjoint. Grouping by depth then gives a geometric tail. -/

namespace OMA.Step_Erdos396_erdos_396_R5_H3_R4_H1

theorem sum_div_le (S : Finset ℕ) (P : ℕ) (h : ∀ p ∈ S, p.Prime ∧ P < p ^ 2) :
    (∑ p ∈ S, P / p) ≤ P := by
  have hcard : ∀ p ∈ S, P / p = ((Finset.range P).filter fun x => p ∣ x + 1).card :=
    fun p _ => (Nat.card_multiples P p).symm
  have hdisj : (S : Set ℕ).PairwiseDisjoint
      (fun p => (Finset.range P).filter fun x => p ∣ x + 1) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro x hx hxq
    simp only [Finset.mem_filter] at hx hxq
    obtain ⟨hxr, hpx⟩ := hx
    obtain ⟨_, hqx⟩ := hxq
    have hcop := (Nat.coprime_primes (h p hp).1 (h q hq).1).2 hpq
    have hdvd : p * q ∣ x + 1 := hcop.mul_dvd_of_dvd_of_dvd hpx hqx
    have hlt : P < p * q := by
      rcases le_total p q with hle | hle
      · have e : p ^ 2 ≤ p * q := by
          simpa [pow_two] using Nat.mul_le_mul_left p hle
        exact lt_of_lt_of_le (h p hp).2 e
      · have e : q ^ 2 ≤ p * q := by
          simpa [pow_two] using Nat.mul_le_mul_right q hle
        exact lt_of_lt_of_le (h q hq).2 e
    have hle : p * q ≤ x + 1 := Nat.le_of_dvd (by omega) hdvd
    have hxP : x + 1 ≤ P := by
      have := Finset.mem_range.mp hxr
      omega
    omega
  calc (∑ p ∈ S, P / p)
      = ∑ p ∈ S, ((Finset.range P).filter fun x => p ∣ x + 1).card :=
        Finset.sum_congr rfl fun p hp => hcard p hp
    _ = (S.biUnion fun p => (Finset.range P).filter fun x => p ∣ x + 1).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.range P).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun p _ => Finset.filter_subset _ _)
    _ = P := Finset.card_range P

open Finset
theorem shell (s : Finset ℕ) (T n : ℕ) (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ Nat.log p T = n) : (∑ p ∈ s, 1 / (p:ℝ)) ≤ 2 := by
  classical
  obtain he | he := s.eq_empty_or_nonempty
  · simp [he]
  let P := s.max' he
  have hmax := hs P (s.max'_mem he)
  have hP : P ^ n ≤ T := hmax.2 ▸ Nat.pow_log_le_self P (by omega)
  have hsq (p) (hp : p ∈ s) : P < p^2 := by
    obtain ⟨prime, hlog⟩ := hs p hp
    have hlt := Nat.lt_pow_succ_log_self prime.one_lt T
    rw [hlog] at hlt
    by_contra! hc
    have h := Nat.pow_le_pow_left hc n
    rw [← pow_mul] at h
    exact (not_lt_of_ge ((Nat.pow_le_pow_right prime.pos (show n+1 ≤ 2*n by omega)).trans (h.trans hP))) hlt
  have count := sum_div_le s P fun p hp => ⟨(hs p hp).1, hsq p hp⟩
  have hPr : (0:ℝ) < P := by exact_mod_cast hmax.1.pos
  apply (le_of_mul_le_mul_right ?_ hPr : _ ≤ _)
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ s, 2 * ((P / p : ℕ):ℝ) := by
      apply sum_le_sum
      intro p hp
      have pos := (hs p hp).1.pos
      have le : p ≤ P := s.le_max' p hp
      have hquot := Nat.div_pos le pos
      have hprod : P ≤ 2 * (P / p) * p := by
        have hrem := Nat.mod_lt P pos
        have hid := Nat.div_add_mod P p
        nlinarith [Nat.mul_le_mul_right p hquot]
      have pr : (0:ℝ) < p := by exact_mod_cast pos
      rw [div_mul_eq_mul_div, div_le_iff₀ pr, one_mul]
      exact_mod_cast hprod
    _ = 2 * ((∑ p ∈ s, P / p : ℕ):ℝ) := by simp [mul_sum]
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left 2 count

theorem prime_tail :
    OMA.R_Erdos396_erdos_396_R5_H3_R4.H1 := by
  intro ε hε
  let q : ℝ := 2/3
  have hq : 0 ≤ q := by norm_num [q]
  obtain ⟨v, hv⟩ := exists_pow_lt_of_lt_one (show 0 < ε/6 by positivity) (show q < 1 by norm_num [q])
  let u := v + 2
  refine ⟨u, by dsimp [u]; omega, ?_⟩
  intro B T Y hB hT hY
  let s := (Ioc B Y).filter Nat.Prime
  let f := fun p => Nat.log p T - (u + 2)
  have low (p) (hp : p ∈ s) : u+2 ≤ Nat.log p T := by
    obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
    exact (Nat.le_log_iff_pow_le hprime.one_lt (by omega)).2
      ((Nat.pow_le_pow_left (mem_Ioc.mp hpI).2 _).trans hY)
  have maps (p) (_ : p ∈ s) : f p ∈ range (T+1) := by
    have := Nat.log_le_self p T
    simp only [f, mem_range]; omega
  change ∑ p ∈ s, q ^ (Nat.log p T - 2) / p ≤ ε
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ j ∈ range (T+1), q^u * 2 * q^j := by
      apply sum_le_sum
      intro j _
      let a := s.filter fun p => f p = j
      have index (p) (hp : p ∈ a) : Nat.log p T = u+2+j := by
        obtain ⟨hs, hj⟩ := mem_filter.mp hp
        have := low p hs
        change Nat.log p T - (u+2) = j at hj
        omega
      have hb := shell a T (u+2+j) (by omega) hT (fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2, index p hp⟩)
      calc
        _ = q^(u+j) * ∑ p ∈ a, 1 / (p:ℝ) := by
          rw [mul_sum]; apply sum_congr rfl
          intro p hp
          rw [show Nat.log p T - 2 = u+j by have := index p hp; omega]
          ring
        _ ≤ q^(u+j) * 2 := mul_le_mul_of_nonneg_left hb (pow_nonneg hq _)
        _ = _ := by rw [pow_add]; ring
    _ = q^u * 2 * ∑ j ∈ range (T+1), q^j := (mul_sum ..).symm
    _ ≤ q^u * 2 * 3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hg := geom_sum_mul_neg q (T+1)
      have hn := pow_nonneg hq (T+1)
      dsimp [q] at hg hn ⊢
      linarith
    _ ≤ ε := by
      have hpow : q^u ≤ q^v := pow_le_pow_of_le_one hq (by norm_num [q]) (by dsimp [u]; omega)
      linarith

end OMA.Step_Erdos396_erdos_396_R5_H3_R4_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R4.H1 :=
  OMA.Step_Erdos396_erdos_396_R5_H3_R4_H1.prime_tail

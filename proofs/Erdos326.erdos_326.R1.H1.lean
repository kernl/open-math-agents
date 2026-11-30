import OMAReductions.R_Erdos326_erdos_326_R1

open Filter
open scoped Topology Pointwise

namespace Racer326

theorem basis (B : Set ℕ) :
    B.IsAsymptoticAddBasisOfOrder 2 ↔ ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ B, ∃ y ∈ B, x + y = n := by
  unfold Set.IsAsymptoticAddBasisOfOrder
  rw [← Nat.cofinite_eq_atTop.symm]
  simp only [two_nsmul, Set.mem_add, eventually_atTop]

theorem divide_bound (x y k m n : ℕ) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (h : k * x * n ^ 2 ≤ k * y * m ^ 2 + m ^ 2 * n ^ 2) :
    (x : ℝ) / (m : ℝ)^2 - (y : ℝ) / (n : ℝ)^2 ≤ 1 / (k : ℝ) := by
  have h' : (k : ℝ) * x * (n : ℝ)^2 ≤ k * y * (m : ℝ)^2 + (m : ℝ)^2 * (n : ℝ)^2 := by exact_mod_cast h
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith only [h']

end Racer326

theorem OMA.solution : OMA.R_Erdos326_erdos_326_R1.H1 := by
  rintro ⟨a, ha, ⟨N, hN⟩, hdel, ⟨d, L, hd, hL⟩, hseq⟩
  refine ⟨a, strictMono_nat_of_lt_succ ha, ⟨Racer326.basis _ |>.2 ?_, ?_⟩, ?_⟩
  · aesop
  · intro B hB hBA x hx
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨M, hM⟩ := (Racer326.basis B).1 hB
    obtain ⟨n, hn, hf⟩ := hdel m M
    obtain ⟨x, hx, y, hy, hxy⟩ := hM n hn
    obtain ⟨i, rfl⟩ := hBA hx
    obtain ⟨j, rfl⟩ := hBA hy
    rcases hf i j hxy with rfl | rfl
    · exact hx
    · exact hy
  · let u : ℕ → ℝ := fun n => (a n : ℝ) / (n : ℝ)^2
    have hu : CauchySeq u := by
      apply Metric.cauchySeq_iff.2
      intro ε hε
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      obtain ⟨M, hM⟩ := hseq (q+1) (by omega)
      refine ⟨max M 1, fun m hm n hn => ?_⟩
      have am := Racer326.divide_bound _ _ _ _ _ (Nat.succ_pos q) (by omega) (by omega)
        (hM m (by omega) n (by omega))
      have an := Racer326.divide_bound _ _ _ _ _ (Nat.succ_pos q) (by omega) (by omega)
        (hM n (by omega) m (by omega))
      rw [Real.dist_eq, abs_lt]
      grind
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hu
    have lower : 1 / (d:ℝ) ≤ c := by
      apply ge_of_tendsto hc
      apply eventually_atTop.2
      refine ⟨max L 1, fun n hn => ?_⟩
      have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hb : (n : ℝ)^2 ≤ d * (a n : ℝ) := by exact_mod_cast hL n (by omega)
      dsimp [u]
      field_simp
      omega
    exact ⟨c, ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 1 / (d : ℝ)) lower), hc⟩

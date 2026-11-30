import OMAStatements.S_oeis_a309616

open OMA.S_oeis_a309616 Finset

theorem OMA.A309616w (m : ℕ) : representations m = ∑ t ∈ Icc (m / 2 - 4) (m / 2), representations t := by
  cases m with
  | zero => simp [representations]
  | succ m =>
    rw [representations]
    exact sum_congr rfl fun t ht => dif_pos (by have := (mem_Icc.1 ht).2; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a309616.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have s := sum_Ioc_add_eq_sum_Icc (f := representations) (show k ≤ k + 1 + 4 by omega)
  have t : ∑ t ∈ Icc k (k + 1 + 4), representations t = _ + representations (k + 5) :=
    sum_Icc_succ_top (by omega) _
  rw [← Icc_add_one_left_eq_Ioc] at s
  have e (j) : a (j + 5) = ∑ t ∈ Icc j (j + 4), representations t := by grind [a, OMA.A309616w]
  have c (m) : a ((m + 2) / 2) = representations m := by grind [a, OMA.A309616w]
  grind

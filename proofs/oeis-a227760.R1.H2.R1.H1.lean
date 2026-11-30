import OMAReductions.R_oeis_a227760_R1_H2_R1

open ArithmeticFunction

/-! Reduce `σ(s) = s + n` modulo a prime `p ∣ s = σ(n)`, using `σ(p^e) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_oeis_a227760_R1_H2_R1.H1 := by
  intro n p hn _ hp hps hne heq
  apply hne
  set s := sigma 1 n with hs
  have hs0 : 0 < s := by aesop
  set M := s / p ^ s.factorization p with hM
  have hcop : Nat.Coprime (p ^ s.factorization p) M :=
    (Nat.coprime_ordCompl hp hs0.ne').pow_left _
  have hsplit : p ^ s.factorization p * M = s := Nat.ordProj_mul_ordCompl_eq_self s p
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (p ^ s.factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range (s.factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    ring
  have hG : sigma 1 s = sigma 1 M + p * (X * sigma 1 M) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  obtain ⟨c, hc⟩ := hps
  have h1 : (sigma 1 M + p * (X * sigma 1 M)) % p = sigma 1 M % p := Nat.add_mul_mod_self_left _ _ _
  have h2 : (p * c + n) % p = n % p := by simp
  grind

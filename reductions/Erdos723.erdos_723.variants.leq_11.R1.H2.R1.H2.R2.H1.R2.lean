import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2

/-! Fixed-vertex one-factorizations for the abstract hyperoval subproblem.
The matching model is due to the parent reduction by @liquidk. The block
decomposition follows Bright, Cheung, Stevens, Kotsireas and Ganesh,
Nonexistence Certificates for Ovals in a Projective Plane of Order Ten,
and the fixed-vertex observation in @jfleddy49's project notes.
@Tina-Sprant also formalized the block extraction (commit 95e26103).
Here the blocks are encoded by edge colors, with two explicit cycle patterns.
Lean formalization: @kernl. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R2

open Finset

lemma other_endpoint {s : Finset (Fin 12)} {c : Fin 12} (hs : s.card = 2) (hc : c ∈ s) :
    ∃ d, c ≠ d ∧ s = {c,d} := by
  obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp hs
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact ⟨y,h,rfl⟩
  · exact ⟨x,h.symm,Finset.pair_comm _ _⟩

lemma anchor_count (F : Fin 99 → Finset (Finset (Fin 12)))
    (size : ∀ t e, e ∈ F t → e.card = 2)
    (matching : ∀ t (v : Fin 12), ∃! e, e ∈ F t ∧ v ∈ e)
    (cover : ∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → Disjoint e f →
      ∃! t, e ∈ F t ∧ f ∈ F t)
    (a b : Fin 12) (hab : a ≠ b) :
    Fintype.card {t // ({a,b} : Finset (Fin 12)) ∈ F t} = 9 := by
  classical
  obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 12, c ≠ a ∧ c ≠ b := by
    exact (by decide : ∀ a b : Fin 12, ∃ c : Fin 12, c ≠ a ∧ c ≠ b) a b
  let rest : Finset (Fin 12) := univ \ {a,b,c}
  have allowed (d : Fin 12) : d ∈ rest ↔ d ≠ a ∧ d ≠ b ∧ d ≠ c := by simp [rest, not_or]
  have restCard : rest.card = 9 := by
    simp [rest, Finset.card_sdiff_of_subset, hab, hca.symm, hcb.symm]
  let T := {t : Fin 99 // ({a,b} : Finset (Fin 12)) ∈ F t}
  have partner (t : T) : ∃ d : ↥rest, ({c,d.val} : Finset (Fin 12)) ∈ F t.val := by
    obtain ⟨e, ⟨he,hc⟩, _⟩ := matching t.val c
    obtain ⟨d,hcd,rfl⟩ := other_endpoint (size _ _ he) hc
    have hd (x : Fin 12) (hx : x ∈ ({a,b} : Finset (Fin 12))) : d ≠ x := by
      rintro rfl
      have eq := (matching t.val d).unique ⟨he, by simp⟩ ⟨t.property,hx⟩
      have bad : c ∈ ({a,b} : Finset (Fin 12)) := eq ▸ (by simp : c ∈ ({c,d} : Finset (Fin 12)))
      simp [hca,hcb] at bad
    exact ⟨⟨d,(allowed d).2 ⟨hd a (by simp),hd b (by simp),hcd.symm⟩⟩, he⟩
  let f (t : T) := (partner t).choose
  have spec (t : T) : ({c,(f t).val} : Finset (Fin 12)) ∈ F t.val := (partner t).choose_spec
  have pairCover (d : ↥rest) : ∃! t, ({a,b} : Finset (Fin 12)) ∈ F t ∧ {c,d.val} ∈ F t := by
    obtain ⟨da,db,dc⟩ := (allowed d).1 d.property
    apply cover
    · simp [hab]
    · simp [dc.symm]
    · simp [Finset.disjoint_left, hca.symm, hcb.symm, da.symm, db.symm]
  have inj : Function.Injective f := by
    intro t u eq
    exact Subtype.ext ((pairCover (f u)).unique ⟨t.property,eq ▸ spec t⟩ ⟨u.property,spec u⟩)
  have surj : Function.Surjective f := by
    intro d
    obtain ⟨t, ⟨ht,hd⟩, _⟩ := pairCover d
    let x : T := ⟨t,ht⟩
    refine ⟨x, Subtype.ext ?_⟩
    have eq := (matching t c).unique ⟨spec x, by simp⟩ ⟨hd,by simp⟩
    have hm : (f x).val ∈ ({c,d.val} : Finset (Fin 12)) := eq ▸ (by simp : (f x).val ∈ ({c,(f x).val} : Finset (Fin 12)))
    simpa only [Finset.mem_singleton] using (Finset.mem_insert.mp hm).resolve_left ((allowed _).1 (f x).property).2.2
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans ((Fintype.card_coe rest).trans restCard)

lemma pairing_colors (F : Fin 99 → Finset (Finset (Fin 12)))
    (size : ∀ t e, e ∈ F t → e.card = 2)
    (matching : ∀ t (v : Fin 12), ∃! e, e ∈ F t ∧ v ∈ e)
    (cover : ∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → Disjoint e f →
      ∃! t, e ∈ F t ∧ f ∈ F t) :
    ∃ C : Fin 11 → Finset (Fin 11) → Fin 9,
      (∀ k e f, e.card = 2 → f.card = 2 → k ∉ e → k ∉ f →
        C k e = C k f → ∀ v ∈ e, v ∈ f → e = f) ∧
      (∀ e f : Finset (Fin 11), e.card = 2 → f.card = 2 → Disjoint e f →
        ∃! k, k ∉ e ∧ k ∉ f ∧ C k e = C k f) := by
  classical
  let A (k : Fin 11) : Finset (Fin 12) := {0,k.succ}
  let lift (e : Finset (Fin 11)) := e.map (Fin.succEmb 11)
  let T (k : Fin 11) := {t : Fin 99 // A k ∈ F t}
  let idx (k : Fin 11) : T k ≃ Fin 9 := Fintype.equivFinOfCardEq
    (anchor_count F size matching cover 0 k.succ (Fin.succ_ne_zero k).symm)
  have noZero (e : Finset (Fin 11)) : 0 ∉ lift e := by simp [lift, Finset.mem_map]
  have liftMem (k : Fin 11) (e : Finset (Fin 11)) : k.succ ∈ lift e ↔ k ∈ e := by
    exact Finset.mem_map' _
  have one (k : Fin 11) (e : Finset (Fin 11)) (h : e.card = 2 ∧ k ∉ e) :
      ∃! t, A k ∈ F t ∧ lift e ∈ F t := by
    apply cover
    · simp [A, (Fin.succ_ne_zero k).symm]
    · simpa [lift] using h.1
    · simpa [A, Finset.disjoint_left, noZero, liftMem] using h.2
  let pick (k : Fin 11) (e : Finset (Fin 11)) (h : e.card = 2 ∧ k ∉ e) : T k :=
    ⟨(one k e h).choose,(one k e h).choose_spec.1.1⟩
  let C (k : Fin 11) (e : Finset (Fin 11)) : Fin 9 :=
    if h : e.card = 2 ∧ k ∉ e then idx k (pick k e h) else 0
  have pickMem (k e h) : lift e ∈ F (pick k e h).val := (one k e h).choose_spec.1.2
  have same (k e f) (he : e.card = 2 ∧ k ∉ e) (hf : f.card = 2 ∧ k ∉ f) :
      C k e = C k f ↔ ∃ t, A k ∈ F t ∧ lift e ∈ F t ∧ lift f ∈ F t := by
    simp only [C, dif_pos he, dif_pos hf, (idx k).injective.eq_iff]
    constructor
    · intro eq
      exact ⟨_,(pick k e he).property,pickMem k e he, eq ▸ pickMem k f hf⟩
    · rintro ⟨t,ha,hle,hlf⟩
      exact Subtype.ext (((one k e he).unique ⟨(pick k e he).property,pickMem k e he⟩ ⟨ha,hle⟩).trans
        ((one k f hf).unique ⟨ha,hlf⟩ ⟨(pick k f hf).property,pickMem k f hf⟩))
  have anchor (t : Fin 99) : ∃! k, A k ∈ F t := by
    obtain ⟨e, ⟨he,h0⟩, _⟩ := matching t 0
    obtain ⟨d,hd,rfl⟩ := other_endpoint (size _ _ he) h0
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr hd.symm
    refine ⟨k,he,?_⟩
    intro l hl
    have eq := (matching t 0).unique ⟨hl,by simp [A]⟩ ⟨he,by simp⟩
    have hm : l.succ ∈ ({0,k.succ} : Finset (Fin 12)) := eq ▸ (by simp [A] : l.succ ∈ A l)
    simpa using hm
  have avoids (t k e) (ha : A k ∈ F t) (he : lift e ∈ F t) : k ∉ e := by
    intro hk
    have eq := (matching t k.succ).unique ⟨ha,by simp [A]⟩ ⟨he,(liftMem _ _).2 hk⟩
    exact noZero e (eq ▸ (by simp [A] : 0 ∈ A k))
  refine ⟨C, ?_, ?_⟩
  · intro k e f he hf ke kf hc v ve vf
    obtain ⟨t,_,hte,htf⟩ := (same k e f ⟨he,ke⟩ ⟨hf,kf⟩).1 hc
    exact Finset.map_injective _ ((matching t v.succ).unique
      ⟨hte,(liftMem _ _).2 ve⟩ ⟨htf,(liftMem _ _).2 vf⟩)
  · intro e f he hf dis
    have both := cover (lift e) (lift f) (by simpa [lift] using he) (by simpa [lift] using hf)
      (by simpa [lift] using dis)
    obtain ⟨t,⟨hte,htf⟩,uniq⟩ := both
    obtain ⟨k,hak,_⟩ := anchor t
    have ke := avoids t k e hak hte
    have kf := avoids t k f hak htf
    refine ⟨k, ⟨ke,kf,(same k e f ⟨he,ke⟩ ⟨hf,kf⟩).2 ⟨t,hak,hte,htf⟩⟩, ?_⟩
    rintro l ⟨le,lf,hc⟩
    obtain ⟨u,hau,hue,huf⟩ := (same l e f ⟨he,le⟩ ⟨hf,lf⟩).1 hc
    have eq : u = t := uniq _ ⟨hue,huf⟩
    exact (anchor t).unique (eq ▸ hau) hak

-- Normalize two color classes of one K10. Their alternating cycles have
-- lengths ten or four and six. This step uses no cross-block constraints.
def H1 : Prop :=
  ∀ D : Finset (Fin 10) → Fin 9,
    (∀ e f : Finset (Fin 10), e.card = 2 → f.card = 2 → D e = D f →
      ∀ v ∈ e, v ∈ f → e = f) →
    ∃ p : Equiv.Perm (Fin 10),
    let color (u v : Fin 10) := D {p u,p v}
    (∀ xy ∈ ([(0,1),(2,3),(4,5),(6,7),(8,9)] : List (Fin 10 × Fin 10)),
      color xy.1 xy.2 = 0) ∧
    ((∀ xy ∈ ([(1,2),(3,4),(5,6),(7,8),(9,0)] : List (Fin 10 × Fin 10)),
      color xy.1 xy.2 = 1) ∨
     (∀ xy ∈ ([(1,2),(3,0),(5,6),(7,8),(9,4)] : List (Fin 10 × Fin 10)),
      color xy.1 xy.2 = 1))

-- Exclude compatible colorings with either prescribed first-block pattern.
def H2 : Prop :=
  ¬ ∃ C : Fin 11 → Finset (Fin 11) → Fin 9,
    (∀ k e f, e.card = 2 → f.card = 2 → k ∉ e → k ∉ f →
      C k e = C k f → ∀ v ∈ e, v ∈ f → e = f) ∧
    (∀ e f : Finset (Fin 11), e.card = 2 → f.card = 2 → Disjoint e f →
      ∃! k, k ∉ e ∧ k ∉ f ∧ C k e = C k f) ∧
    (let color (u v : Fin 10) := C 0 {u.succ,v.succ}
     (∀ xy ∈ ([(0,1),(2,3),(4,5),(6,7),(8,9)] : List (Fin 10 × Fin 10)),
      color xy.1 xy.2 = 0) ∧
    ((∀ xy ∈ ([(1,2),(3,4),(5,6),(7,8),(9,0)] : List (Fin 10 × Fin 10)),
      color xy.1 xy.2 = 1) ∨
     (∀ xy ∈ ([(1,2),(3,0),(5,6),(7,8),(9,4)] : List (Fin 10 × Fin 10)),
      color xy.1 xy.2 = 1)))

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2.H1 := by
  classical
  intro normalize exclude
  rintro ⟨F,size,matching,cover⟩
  obtain ⟨C,proper,cross⟩ := pairing_colors F size matching cover
  let D (e : Finset (Fin 10)) := C 0 (e.map (Fin.succEmb 10))
  obtain ⟨p,hp⟩ := normalize D (by
    intro e f he hf hc v ve vf
    apply Finset.map_injective (Fin.succEmb 10)
    exact proper 0 _ _ (by simpa using he) (by simpa using hf)
      (by simp [Finset.mem_map]) (by simp [Finset.mem_map]) hc v.succ
      (Finset.mem_map_of_mem _ ve) (Finset.mem_map_of_mem _ vf))
  let σ : Equiv.Perm (Fin 11) := Equiv.Perm.decomposeFin.symm (0,p)
  let C' (k : Fin 11) (e : Finset (Fin 11)) := C (σ k) (e.map σ.toEmbedding)
  apply exclude
  refine ⟨C', ?_, ?_, ?_⟩
  · intro k e f he hf ke kf hc v ve vf
    apply Finset.map_injective σ.toEmbedding
    exact proper (σ k) _ _ (by simpa using he) (by simpa using hf)
      (by simpa using ke) (by simpa using kf) hc (σ v)
      (Finset.mem_map_of_mem _ ve) (Finset.mem_map_of_mem _ vf)
  · intro e f he hf dis
    obtain ⟨k,⟨ke,kf,hc⟩,uniq⟩ := cross (e.map σ.toEmbedding) (f.map σ.toEmbedding)
      (by simpa using he) (by simpa using hf) (by simpa using dis)
    refine ⟨σ.symm k, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro h
      exact ke (by simpa using Finset.mem_map_of_mem σ.toEmbedding h)
    · intro h
      exact kf (by simpa using Finset.mem_map_of_mem σ.toEmbedding h)
    · simpa [C'] using hc
    · rintro l ⟨le,lf,hl⟩
      apply σ.injective
      rw [σ.apply_symm_apply]
      exact uniq _ ⟨by simpa using le,by simpa using lf,hl⟩
  · simpa [C', D, σ, Equiv.Perm.decomposeFin_symm_apply_succ] using hp

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R2

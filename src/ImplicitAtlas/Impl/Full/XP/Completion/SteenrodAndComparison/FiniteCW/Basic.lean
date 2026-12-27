import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Maps
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Lim
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Topology

/-!
# Steenrod homology of a finite CW complex is singular homology

The proof does not use a uniqueness theorem for homology theories. For a compact metric, weakly
locally contractible space the partition nerves and singular chains are compared directly: chain
maps from small singular chains to each nerve and from fine nerves back to singular chains are
built by acyclic carriers, both composites are homotopic to the identity (resp. refinement), and
the higher limits of the finite dimensional inverse system vanish.
-/

open CategoryTheory TopologicalSpace TopCat VFC ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW

/-! ### Homology of a complex of modules as cycles modulo boundaries -/

def homEquiv {ι : Type} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{0} ℚ) c)
    (i j l : ι) (hi : c.prev j = i) (hl : c.next j = l) :
    K.homology j ≃ₗ[ℚ] (LinearMap.ker (K.d j l).hom ⧸
      (LinearMap.range (K.d i j).hom).comap (LinearMap.ker (K.d j l).hom).subtype) :=
  ((ShortComplex.homologyMapIso (K.isoSc' i j l hi hl)).trans
      (K.sc' i j l).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (by
      ext x
      rw [LinearMap.mem_range, Submodule.mem_comap, LinearMap.mem_range]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, congrArg Subtype.val hy⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, Subtype.ext hy⟩))

/-! ### Column zero and one of the totalization -/

section Columns

variable {I : Type} [Preorder I] (F : InverseComplex ℚ I)

/-- The constant zero simplex. -/
def cst (P : I) : Fin 1 →o I := OrderHom.const (Fin 1) P

theorem eq_cst (τ : Fin 1 →o I) : τ = cst (τ 0) :=
  DFunLike.ext _ _ fun j => by rw [Subsingleton.elim j 0]; rfl

/-- The component of a column zero element at a constant simplex. -/
def at0 (P : I) (i : ℤ) (x0 : F.Column 0 i) : (F.obj P).X i := x0 (cst P)

theorem step_chain (i : ℤ) (x0 : F.Column 0 i) (τ : Fin 1 →o I) (Q : I) (hτ : τ = cst Q)
    {R : I} (h : R ≤ τ 0) (h' : R ≤ Q) :
    (F.step h).f i (x0 τ) = (F.step h').f i (at0 F Q i x0) := by
  subst hτ
  rfl

theorem horizontal_zero (i : ℤ) (x0 : F.Column 0 i) (σ : Fin 2 →o I) (h : σ 0 ≤ σ 1) :
    F.horizontal 0 i x0 σ = (F.step h).f i (at0 F (σ 1) i x0) - at0 F (σ 0) i x0 := by
  have e0 : faceChain σ 0 = cst (σ 1) := DFunLike.ext _ _ fun j => by
    obtain rfl : j = 0 := Fin.eq_zero j
    rfl
  have e1 : faceChain σ 1 = cst (σ 0) := DFunLike.ext _ _ fun j => by
    obtain rfl : j = 0 := Fin.eq_zero j
    rfl
  change ∑ k : Fin 2, (-1 : ℚ)^(k : ℕ) •
    (F.step (first_le_face σ k)).f i (x0 (faceChain σ k)) = _
  rw [Fin.sum_univ_two, step_chain F i x0 _ _ e0 (first_le_face σ 0) h,
    step_chain F i x0 _ _ e1 (first_le_face σ 1) (le_refl (σ 0)), F.step_id]
  rw [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- The two lowest components of a cycle are compatible. -/
theorem compat_of_cycle {i j l : ℤ} (e : i = l) (x0 : F.Column 0 i) (x1 : F.Column 1 j)
    (h : F.vertical 1 j l x1 + F.hStep 0 e x0 = 0) (P Q : I) (hPQ : P ≤ Q) :
    ∃ u : (F.obj P).X j,
      (F.obj P).d j i u = (F.step hPQ).f i (at0 F Q i x0) - at0 F P i x0 := by
  subst e
  let σ : Fin 2 →o I := ⟨![P, Q], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_refl _
    · exact hPQ
    · exact absurd hab (by decide)
    · exact le_refl _⟩
  have h' := congrFun h σ
  change (-1 : ℚ)^1 • (F.obj (σ 0)).d j i (x1 σ) + F.horizontal 0 i x0 σ = 0 at h'
  rw [horizontal_zero F i x0 σ hPQ, pow_one, neg_one_smul, neg_add_eq_zero] at h'
  exact ⟨x1 σ, h'⟩

/-- Compatibility in column zero provides the next component. -/
theorem hStep_zero_eq {i j l : ℤ} (e : i = l) (x0 : F.Column 0 i)
    (u : ∀ σ : Fin 2 →o I, (F.obj (σ 0)).X j)
    (hu : ∀ σ, (F.obj (σ 0)).d j i (u σ) = F.horizontal 0 i x0 σ) :
    F.hStep 0 e x0 = F.vertical 1 j l (fun σ => -u σ) := by
  subst e
  funext σ
  change F.horizontal 0 i x0 σ = (-1 : ℚ)^1 • (F.obj (σ 0)).d j i (-u σ)
  rw [map_neg, pow_one, neg_one_smul, neg_neg, hu]

end Columns

/-! ### Coordinates on the partition nerves -/

section Nerve

variable {X : Type} [TopologicalSpace X]

instance finiteDimensional_nerveSystem (P : Pieces X) (n : ℤ) :
    FiniteDimensional ℚ (((nerveSystem ℚ X).obj P).X n) := by
  have h1 : ∀ p, Finite (nerveFaces P p) := fun p => by
    unfold nerveFaces
    infer_instance
  match n with
  | .ofNat 0 => exact inferInstanceAs (FiniteDimensional ℚ (nerveFaces P 0 →₀ ℚ))
  | .ofNat (_+1) => exact inferInstanceAs (FiniteDimensional ℚ (Fin 0 → ℚ))
  | .negSucc p => exact inferInstanceAs (FiniteDimensional ℚ (nerveFaces P (p+1) →₀ ℚ))

/-- Coordinates in a degree which is only propositionally `-n`. -/
def co (P : Pieces X) (n : ℕ) (e : ℤ) (he : e = -(n : ℤ)) :
    (nerveComplex ℚ P).X e ≃ₗ[ℚ] NerveGroup ℚ P n := by
  subst he
  exact nerveCoordinates ℚ P n

theorem co_step (P Q : Pieces X) (h : P ≤ Q) (n : ℕ) (e : ℤ) (he : e = -(n : ℤ))
    (v : (nerveComplex ℚ Q).X e) :
    co P n e he (((nerveSystem ℚ X).step h).f e v) =
      SA.nerveMap ℚ (NerveArrow.refine h) n (co Q n e he v) := by
  subst he
  exact nerveChainMap_apply ℚ (NerveArrow.refine h) n v

theorem co_d (P : Pieces X) (n : ℕ) (e e' : ℤ) (he : e = -(n : ℤ))
    (he' : e' = -((n+1 : ℕ) : ℤ)) (v : (nerveComplex ℚ P).X e') :
    co P n e he ((nerveComplex ℚ P).d e' e v) =
      nerveBoundary ℚ P n (co P (n+1) e' he' v) := by
  subst he he'
  exact nerveCoordinates_d ℚ P n v

theorem d_eq_zero_of_nonneg (P : Pieces X) (e e' : ℤ) (he : e = 0) (he' : e + 1 = e')
    (v : (nerveComplex ℚ P).X e) : (nerveComplex ℚ P).d e e' v = 0 := by
  haveI := nerveComplex_positive ℚ P e' (by omega)
  exact Subsingleton.elim _ _

theorem cyc_of_d (P : Pieces X) (k : ℕ) (e e' : ℤ) (he : e = -(k : ℤ)) (he' : e + 1 = e')
    (v : (nerveComplex ℚ P).X e) (h : (nerveComplex ℚ P).d e e' v = 0) :
    (nerveAug P).Cyc k (co P k e he v) := by
  cases k with
  | zero => trivial
  | succ k =>
    change nerveBoundary ℚ P k (co P (k+1) e he v) = 0
    have he2 : e' = -(k : ℤ) := by push_cast at he; omega
    rw [← co_d P k e' e he2 he, h, map_zero]

theorem d_of_cyc (P : Pieces X) (k : ℕ) (e e' : ℤ) (he : e = -(k : ℤ)) (he' : e + 1 = e')
    (y : NerveGroup ℚ P k) (hy : (nerveAug P).Cyc k y) :
    (nerveComplex ℚ P).d e e' ((co P k e he).symm y) = 0 := by
  cases k with
  | zero => exact d_eq_zero_of_nonneg P e e' (by simpa using he) he' _
  | succ k =>
    have he2 : e' = -(k : ℤ) := by push_cast at he; omega
    refine (co P k e' he2).injective ?_
    rw [co_d P k e' e he2 he, LinearEquiv.apply_symm_apply, map_zero]
    exact hy

end Nerve

theorem based_cyc {X : Type} [TopologicalSpace X] (P : Pieces X) (k : ℕ) (y : NerveGroup ℚ P k)
    (hy : (nerveAug P).Cyc k y) : (nerveBased P).toAug.Cyc k y := by
  cases k with
  | zero => trivial
  | succ k =>
    change Finsupp.linearCombination ℚ
      (fun S => nerveBoundary ℚ P k (Finsupp.single S 1)) y = 0
    rw [nerveBoundary_eq_lc]
    exact hy

/-! ### Radii -/

theorem exists_radii {X : Type} [MetricSpace X] [CompactSpace X] (hX : LC X) (n : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) : ∃ s : ℕ → ℝ, (∀ j, 0 < s j ∧ s j ≤ ρ) ∧ (∀ j, s j ≤ s (j+1)) ∧
      ∀ j < n, 2 * s j ≤ s (j+1) ∧
        ∀ x : X, Nullhom (Metric.ball x (2 * s j)) (Metric.ball x (s (j+1))) := by
  induction n with
  | zero =>
    exact ⟨fun _ => ρ, fun _ => ⟨hρ, le_rfl⟩, fun _ => le_rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    obtain ⟨s, hs, hm, hn⟩ := ih
    obtain ⟨δ, hδ, hδs, hnull⟩ := exists_uniform_nullhom X hX (s 0) (hs 0).1
    let s' : ℕ → ℝ := fun j => match j with
      | 0 => δ/2
      | j+1 => s j
    have h2 : 2 * (δ/2) = δ := by ring
    refine ⟨s', ?_, ?_, ?_⟩
    · rintro (_ | j)
      · exact ⟨half_pos hδ, (half_le_self hδ.le).trans (hδs.trans (hs 0).2)⟩
      · exact hs j
    · rintro (_ | j)
      · exact (half_le_self hδ.le).trans hδs
      · exact hm j
    · rintro (_ | j) hj
      · change 2 * (δ/2) ≤ s 0 ∧ ∀ x : X, Nullhom (Metric.ball x (2 * (δ/2))) (Metric.ball x (s 0))
        rw [h2]
        exact ⟨hδs, hnull⟩
      · exact hn j (by omega)

/-- A sufficiently fine partition with its chain map to singular chains. -/
structure Fine (X : Type) [MetricSpace X] (k : ℕ) (ρ : ℝ) where
  Q : Pieces X
  r : ℕ → ℝ
  ν : ℝ
  hν : ν ≤ ρ
  mesh : Mesh ν Q
  hr : ∀ p ≤ k+1, r p ≤ ρ
  B : BData Q (k+1) r

theorem exists_fineData {X : Type} [MetricSpace X] [CompactSpace X] (hX : LC X) (k : ℕ)
    (l : List (Pieces X)) (ρ : ℝ) (hρ : 0 < ρ) : ∃ F : Fine X k ρ, ∀ P ∈ l, P ≤ F.Q := by
  obtain ⟨s, hs, hm, hn⟩ := exists_radii hX (k+3) ρ hρ
  have hmono : Monotone s := monotone_nat_of_le_succ hm
  obtain ⟨Q, hl, hmesh⟩ := exists_fine l (s 0) (hs 0).1
  obtain ⟨B⟩ := exists_BData Q (k+1) (fun p => s (p+1)) (s 0) hmesh (hs 1).1 (by
    intro p hp x z hz hr
    have h1 := (hn (p+1) (by omega)).2 x
    refine fill_of_nullhom (h1.mono (Metric.ball_subset_ball ?_) subset_rfl) p z hz hr
    have h2 := hmono (Nat.zero_le (p+1))
    linarith)
  exact ⟨⟨Q, fun p => s (p+1), s 0, (hs 0).2, hmesh, fun p _ => (hs (p+1)).2, B⟩, hl⟩

/-! ### The comparison -/

theorem comparison (X : Type) [MetricSpace X] [CompactSpace X] (hX : LC X) (k : ℕ) :
    Nonempty (SteenrodH ℚ X k ≃ₗ[ℚ] singularH ℚ X k) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℤ, -(k : ℤ) = m + 1 := ⟨-(k : ℤ) - 1, by ring⟩
  -- radii and the maps to the nerves
  obtain ⟨t, ht, htm, htn⟩ := exists_radii hX (2*k+3) 1 one_pos
  have htmono : Monotone t := monotone_nat_of_le_succ htm
  have htμ : ∀ j, t 0 ≤ t j := fun j => htmono (Nat.zero_le j)
  set μ : ℝ := t 0 / 4 with hμdef
  have hμ : 0 < μ := div_pos (ht 0).1 (by norm_num)
  choose η hη0 hημ hsep using fun P : Pieces X => exists_sep P μ hμ
  have A : ∀ P : Pieces X, AData P (k+1) (η P / 4) (η P) := fun P =>
    (exists_AData P (k+1) (η P / 4) (η P) (hη0 P) (hsep P) (by linarith [hη0 P])).some
  -- the basic relations
  let BN : ∀ P : Pieces X, Submodule ℚ (NerveGroup ℚ P k) := fun P =>
    LinearMap.range (nerveBoundary ℚ P k)
  let BS : Submodule ℚ ((CQ X).X k) := LinearMap.range (sd X k)
  let π : ∀ P Q : Pieces X, P ≤ Q → NerveGroup ℚ Q k →ₗ[ℚ] NerveGroup ℚ P k := fun P Q h =>
    SA.nerveMap ℚ (NerveArrow.refine h) k
  have πB : ∀ P Q (h : P ≤ Q) (y y' : NerveGroup ℚ Q k), y - y' ∈ BN Q →
      π P Q h y - π P Q h y' ∈ BN P := by
    rintro P Q h y y' ⟨w, hw⟩
    refine ⟨SA.nerveMap ℚ (NerveArrow.refine h) (k+1) w, ?_⟩
    rw [← map_sub, ← hw]
    exact nerveMap_boundary ℚ (NerveArrow.refine h) k w
  have bB : ∀ (ρ : ℝ) (F : Fine X k ρ) (y y' : NerveGroup ℚ F.Q k), y - y' ∈ BN F.Q →
      F.B.b k y - F.B.b k y' ∈ BS := by
    rintro ρ F y y' ⟨w, hw⟩
    refine ⟨F.B.b (k+1) w, ?_⟩
    rw [← map_sub, ← hw]
    exact F.B.comm k (Nat.lt_succ_self k) w
  have bsmall : ∀ (ρ : ℝ) (F : Fine X k ρ) (δ : ℝ), 2 * ρ ≤ δ → ∀ y : NerveGroup ℚ F.Q k,
      F.B.b k y ∈ Sp (Small δ) k := by
    intro ρ F δ hδ y
    refine F.B.mem (Nat.le_succ k) _ (fun T s hs a ha b hb => ?_) y
    have h1 := Metric.mem_ball.1 (hs ha)
    have h2 := Metric.mem_ball.1 (hs hb)
    have h3 := dist_triangle a (npt F.Q T) b
    rw [dist_comm (npt F.Q T) b] at h3
    have h4 := F.hr k (Nat.le_succ k)
    linarith
  have bcyc : ∀ (ρ : ℝ) (F : Fine X k ρ) (y : NerveGroup ℚ F.Q k), (nerveAug F.Q).Cyc k y →
      (singAug X).Cyc k (F.B.b k y) := by
    intro ρ F y hy
    have key : ∀ j ≤ k, ∀ y : NerveGroup ℚ F.Q j, (nerveAug F.Q).Cyc j y →
        (singAug X).Cyc j (F.B.b j y) := by
      intro j hj y hy
      cases j with
      | zero => trivial
      | succ j =>
        change sd X j (F.B.b (j+1) y) = 0
        have hy' : nerveBoundary ℚ F.Q j y = 0 := hy
        rw [F.B.comm j (by omega) y, hy', map_zero]
    exact key k le_rfl y hy
  have Acyc : ∀ (P : Pieces X) (z : (CQ X).X k), z ∈ Sp (Small (η P / 4)) k →
      (singAug X).Cyc k z → (nerveAug P).Cyc k ((A P).A k z) := by
    intro P
    have key : ∀ j ≤ k, ∀ z : (CQ X).X j, z ∈ Sp (Small (η P / 4)) j → (singAug X).Cyc j z →
        (nerveAug P).Cyc j ((A P).A j z) := by
      intro j hj z hz hc
      cases j with
      | zero => trivial
      | succ j =>
        change nerveBoundary ℚ P j ((A P).A (j+1) z) = 0
        have hc' : sd X j z = 0 := hc
        rw [(A P).comm j (by omega) z hz, hc', map_zero]
    exact key k le_rfl
  have AB : ∀ (P : Pieces X) (z z' : (CQ X).X k), z ∈ Sp (Small (η P / 4)) k →
      z' ∈ Sp (Small (η P / 4)) k → (singAug X).Cyc k (z - z') → z - z' ∈ BS →
      (A P).A k z - (A P).A k z' ∈ BN P := by
    rintro P z z' hz hz' hc ⟨w, hw⟩
    obtain ⟨w', hw', e⟩ := exists_small_bound k (η P / 4) (by linarith [hη0 P]) (z - z')
      (sub_mem hz hz') hc w hw
    refine ⟨(A P).A (k+1) w', ?_⟩
    rw [(A P).comm k (Nat.lt_succ_self k) w' hw', e, map_sub]
  have hab : ∀ (P : Pieces X) (ρ : ℝ) (F : Fine X k ρ) (h : P ≤ F.Q), 0 < ρ → ρ ≤ η P / 16 →
      ∀ y : NerveGroup ℚ F.Q k, (nerveAug F.Q).Cyc k y →
        (A P).A k (F.B.b k y) - π P F.Q h y ∈ BN P := by
    intro P ρ F h hρ hρη y hy
    have hν := F.hν
    have hη := hη0 P
    exact ab_homotopy P F.Q h k (η P / 4) (η P) F.ν ρ F.r (A P) F.B (hsep P) F.mesh hη hρ F.hr
      (by linarith) (by linarith) k le_rfl y (based_cyc F.Q k y hy)
  have hba : ∀ (ρ : ℝ) (F : Fine X k ρ), ρ ≤ μ → ∀ δ' : ℝ, δ' ≤ η F.Q / 4 → δ' ≤ μ →
      ∀ z : (CQ X).X k, z ∈ Sp (Small δ') k → (singAug X).Cyc k z →
        F.B.b k ((A F.Q).A k z) - z ∈ BS := by
    intro ρ F hρ δ' hδ' hδμ z hz hc
    have hημ' := hημ F.Q
    have hη' := hη0 F.Q
    have hν := F.hν
    have h4 : 4 * μ = t 0 := by rw [hμdef]; ring
    refine ba_homotopy F.Q k (η F.Q / 4) δ' (η F.Q) F.ν ρ F.r (fun p => t (2*p+1))
      (fun p => t (2*p+2)) (A F.Q) F.B F.mesh F.hr hδ' (fun p _ => ?_) (fun p _ => ?_)
      (fun p hp => ?_) (fun p hp x z hz hr => ?_) k le_rfl z hz hc
    · have := htμ (2*p+1)
      linarith
    · have := htμ (2*p+1)
      linarith
    · have h1 := (htn (2*p+2) (by omega)).1
      have h2 := htμ (2*p+2)
      change t (2*p+2) + δ' ≤ t (2*p+2+1)
      linarith
    · have h1 := (htn (2*p+1) (by omega)).2 x
      have h2 := (ht (2*p+1)).1
      exact fill_of_nullhom (h1.mono (Metric.ball_subset_ball (by linarith)) subset_rfl) p z hz hr
  have πc : ∀ (P P' Q : Pieces X) (h : P ≤ P') (g : P' ≤ Q) (y : NerveGroup ℚ Q k),
      π P P' h (π P' Q g y) = π P Q (h.trans g) y := by
    intro P P' Q h g y
    have he : -(k : ℤ) = -(k : ℤ) := rfl
    let v := (co Q k _ he).symm y
    have hv : co Q k _ he v = y := LinearEquiv.apply_symm_apply _ _
    change SA.nerveMap ℚ (NerveArrow.refine h) k (SA.nerveMap ℚ (NerveArrow.refine g) k y) =
      SA.nerveMap ℚ (NerveArrow.refine (h.trans g)) k y
    rw [← hv, ← co_step P' Q g, ← co_step P P' h, ← co_step P Q (h.trans g),
      (nerveSystem ℚ X).step_twice h g]
  -- the base partition
  obtain ⟨F0, -⟩ := exists_fineData hX k [] μ hμ
  have hdir : ∀ s : Finset (Pieces X), ∃ M, ∀ i ∈ s, i ≤ M := fun s => by
    obtain ⟨Q, hQ⟩ := exists_common s.toList
    exact ⟨Q, fun i hi => hQ i (Finset.mem_toList.2 hi)⟩
  -- degrees
  have he0 : m + 1 - ((0 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; omega
  have he0' : m + 1 - ((0 : ℕ) : ℤ) + 1 = m + 1 + 1 - ((0 : ℕ) : ℤ) := by ring
  have he1 : m - ((0 : ℕ) : ℤ) = -((k+1 : ℕ) : ℤ) := by push_cast; omega
  have heq1 : m + 1 - ((0 : ℕ) : ℤ) = m + 1 + 1 - ((1 : ℕ) : ℤ) := by push_cast; ring
  have heq2 : m + 1 - ((1 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ) := by push_cast; ring
  let F := nerveSystem ℚ X
  -- the column zero coordinates of a cycle of the totalization
  let y : F.Total (m+1) → ∀ P : Pieces X, NerveGroup ℚ P k := fun x P =>
    co P k _ he0 (at0 F P _ (x 0))
  have ycyc : ∀ x : F.Total (m+1), F.totalD (m+1) x = 0 → ∀ P, (nerveAug P).Cyc k (y x P) := by
    intro x hx P
    have h0 : (-1 : ℚ)^0 • (F.obj P).d (m + 1 - ((0 : ℕ) : ℤ)) (m + 1 + 1 - ((0 : ℕ) : ℤ))
        (at0 F P _ (x 0)) + 0 = 0 := congrFun (congrFun hx 0) (cst P)
    rw [pow_zero, one_smul, add_zero] at h0
    exact cyc_of_d P k _ _ he0 he0' _ h0
  have ycompat : ∀ x : F.Total (m+1), F.totalD (m+1) x = 0 → ∀ P Q (h : P ≤ Q),
      π P Q h (y x Q) - y x P ∈ BN P := by
    intro x hx P Q h
    obtain ⟨u, hu⟩ := compat_of_cycle F heq1 (x 0) (x 1) (congrFun hx 1) P Q h
    have he2 : m + 1 + 1 - ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = -((k+1 : ℕ) : ℤ) := by
      push_cast; omega
    have he3 : m + 1 - ((1 : ℕ) : ℤ) = -((k+1 : ℕ) : ℤ) := by push_cast; omega
    refine ⟨co P (k+1) _ he3 u, ?_⟩
    refine (co_d P k _ _ he0 he3 u).symm.trans ((congrArg (co P k _ he0) hu).trans ?_)
    rw [map_sub]
    exact congrArg (· - y x P) (co_step P Q h k _ he0 _)
  -- the comparison map on cycles
  let Zd := LinearMap.ker (((derivedLimit F).d (m+1) (m+1+1)).hom)
  let Zs := LinearMap.ker (((CQ X).d k ((ComplexShape.down ℕ).next k)).hom)
  let Bd := (LinearMap.range (((derivedLimit F).d m (m+1)).hom)).comap Zd.subtype
  let Bs := (LinearMap.range (((CQ X).d (k+1) k).hom)).comap Zs.subtype
  have hZs : ∀ z : (CQ X).X k, z ∈ Zs ↔ (singAug X).Cyc k z := by
    have key : ∀ j (z : (CQ X).X j),
        ((CQ X).d j ((ComplexShape.down ℕ).next j)) z = 0 ↔ (singAug X).Cyc j z := by
      intro j z
      cases j with
      | zero =>
        refine iff_of_true ?_ trivial
        have h0 : (CQ X).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
          (CQ X).shape _ _ (by
            rw [ChainComplex.next_nat_zero]
            exact fun h => Nat.succ_ne_zero 0 h)
        rw [h0]
        rfl
      | succ j =>
        rw [ChainComplex.next_nat_succ]
        exact Iff.rfl
    exact key k
  have hZd : ∀ x : (derivedLimit F).X (m+1), x ∈ Zd ↔ F.totalD (m+1) x = 0 := by
    intro x
    change (derivedLimit F).d (m+1) (m+1+1) x = 0 ↔ _
    rw [derivedLimit_d]
    exact Iff.rfl
  let g0 : (derivedLimit F).X (m+1) →ₗ[ℚ] (CQ X).X k :=
    { toFun := fun x => F0.B.b k (y x F0.Q)
      map_add' := fun a b => by
        change F0.B.b k (co F0.Q k _ he0 (at0 F F0.Q _ (a 0) + at0 F F0.Q _ (b 0))) = _
        rw [map_add, map_add]
      map_smul' := fun c a => by
        change F0.B.b k (co F0.Q k _ he0 (c • at0 F F0.Q _ (a 0))) = _
        rw [map_smul, map_smul]
        rfl }
  have g0val : ∀ x : F.Total (m+1), g0 x = F0.B.b k (y x F0.Q) := fun x => rfl
  have g0mem : ∀ x : Zd, g0 x.1 ∈ Zs := by
    intro x
    rw [hZs, g0val]
    exact bcyc μ F0 _ (ycyc x.1 ((hZd _).1 x.2) F0.Q)
  let Φ : Zd →ₗ[ℚ] (Zs ⧸ Bs) :=
    Bs.mkQ.comp (LinearMap.codRestrict Zs (g0.comp Zd.subtype) g0mem)
  have hBs : ∀ z : Zs, Bs.mkQ z = 0 ↔ (z : (CQ X).X k) ∈ BS := by
    intro z
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hΦs : Function.Surjective Φ := by
    intro c
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective Bs c
    have hzc : (singAug X).Cyc k z.1 := (hZs _).1 z.2
    have hrep := fun P : Pieces X =>
      exists_small_rep k (η P / 4) (by linarith [hη0 P]) z.1 hzc
    choose zP hzP hzPc w hzPw using hrep
    have hzz : ∀ P, zP P - z.1 ∈ BS := fun P => ⟨w P, by rw [hzPw P, add_sub_cancel_left]⟩
    let h : ∀ P : Pieces X, NerveGroup ℚ P k := fun P => (A P).A k (zP P)
    have hcyc : ∀ P, (nerveAug P).Cyc k (h P) := fun P => Acyc P _ (hzP P) (hzPc P)
    have hcompat : ∀ P P' (hPP : P ≤ P'), π P P' hPP (h P') - h P ∈ BN P := by
      intro P P' hPP
      set ρ : ℝ := min (min (η P / 16) (η P' / 16)) μ with hρdef
      have hρ : 0 < ρ := lt_min (lt_min (by linarith [hη0 P]) (by linarith [hη0 P'])) hμ
      have hρ1 : ρ ≤ η P / 16 := (min_le_left _ _).trans (min_le_left _ _)
      have hρ2 : ρ ≤ η P' / 16 := (min_le_left _ _).trans (min_le_right _ _)
      have hρ3 : ρ ≤ μ := min_le_right _ _
      obtain ⟨F1, hF1⟩ := exists_fineData hX k [P, P'] ρ hρ
      have hP : P ≤ F1.Q := hF1 P (by simp)
      have hP' : P' ≤ F1.Q := hF1 P' (by simp)
      let v := (A F1.Q).A k (zP F1.Q)
      have hv : (nerveAug F1.Q).Cyc k v := Acyc F1.Q _ (hzP F1.Q) (hzPc F1.Q)
      have h1 : F1.B.b k v - zP F1.Q ∈ BS :=
        hba ρ F1 hρ3 (η F1.Q / 4) le_rfl (by linarith [hημ F1.Q, hη0 F1.Q]) _ (hzP F1.Q)
          (hzPc F1.Q)
      have h2 : ∀ R : Pieces X, F1.B.b k v - zP R ∈ BS := by
        intro R
        have e : F1.B.b k v - zP R =
            (F1.B.b k v - zP F1.Q) + (zP F1.Q - z.1) - (zP R - z.1) := by abel
        rw [e]
        exact sub_mem (add_mem h1 (hzz F1.Q)) (hzz R)
      have h3 : ∀ R (hR : R ≤ F1.Q), ρ ≤ η R / 16 → π R F1.Q hR v - h R ∈ BN R := by
        intro R hR hρR
        have hs : F1.B.b k v ∈ Sp (Small (η R / 4)) k :=
          bsmall ρ F1 _ (by linarith [hη0 R]) v
        have hbc := bcyc ρ F1 v hv
        have hdc : (singAug X).Cyc k (F1.B.b k v - zP R) := by
          have key : ∀ j (a b : (CQ X).X j), (singAug X).Cyc j a → (singAug X).Cyc j b →
              (singAug X).Cyc j (a - b) := by
            intro j a b ha hb
            cases j with
            | zero => trivial
            | succ j =>
              change sd X j (a - b) = 0
              have ha' : sd X j a = 0 := ha
              have hb' : sd X j b = 0 := hb
              rw [map_sub, ha', hb', sub_zero]
          exact key k _ _ hbc (hzPc R)
        have h4 := AB R _ _ hs (hzP R) hdc (h2 R)
        have h5 := hab R ρ F1 hR hρ hρR v hv
        have e : π R F1.Q hR v - h R =
            ((A R).A k (F1.B.b k v) - (A R).A k (zP R)) -
              ((A R).A k (F1.B.b k v) - π R F1.Q hR v) := by
          change _ - (A R).A k (zP R) = _
          abel
        rw [e]
        exact sub_mem h4 h5
      have h4 := h3 P hP hρ1
      have h5 := πB P P' hPP _ _ (h3 P' hP' hρ2)
      rw [πc P P' F1.Q hPP hP' v] at h5
      have e : π P P' hPP (h P') - h P =
          (π P F1.Q (hPP.trans hP') v - h P) -
            (π P F1.Q (hPP.trans hP') v - π P P' hPP (h P')) := by abel
      rw [e]
      exact sub_mem h4 h5
    -- lift the compatible family to a cycle of the totalization
    let z0 : F.Column 0 (m + 1 - ((0 : ℕ) : ℤ)) := fun τ => (co (τ 0) k _ he0).symm (h (τ 0))
    have hz0 : F.vertical 0 (m + 1 - ((0 : ℕ) : ℤ)) (m + 1 + 1 - ((0 : ℕ) : ℤ)) z0 = 0 := by
      funext τ
      change (-1 : ℚ)^0 • (F.obj (τ 0)).d _ _ (z0 τ) = 0
      have h0 : (F.obj (τ 0)).d (m + 1 - ((0 : ℕ) : ℤ)) (m + 1 + 1 - ((0 : ℕ) : ℤ)) (z0 τ) = 0 :=
        d_of_cyc (τ 0) k _ _ he0 he0' _ (hcyc (τ 0))
      rw [h0, smul_zero]
    have he3 : m + 1 - ((1 : ℕ) : ℤ) = -((k+1 : ℕ) : ℤ) := by push_cast; omega
    have hu : ∀ σ : Fin 2 →o Pieces X, ∃ u : (F.obj (σ 0)).X (m + 1 - ((1 : ℕ) : ℤ)),
        (F.obj (σ 0)).d (m + 1 - ((1 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) u =
          F.horizontal 0 (m + 1 - ((0 : ℕ) : ℤ)) z0 σ := by
      intro σ
      have hle : σ 0 ≤ σ 1 := σ.mono (Fin.zero_le _)
      obtain ⟨a, ha⟩ := hcompat (σ 0) (σ 1) hle
      refine ⟨(co (σ 0) (k+1) _ he3).symm a, (co (σ 0) k _ he0).injective ?_⟩
      have e1 := co_d (σ 0) k _ _ he0 he3 ((co (σ 0) (k+1) _ he3).symm a)
      rw [LinearEquiv.apply_symm_apply, ha] at e1
      refine e1.trans ?_
      rw [horizontal_zero F _ z0 σ hle, map_sub]
      have e2 : co (σ 0) k _ he0 (((F.step hle).f (m + 1 - ((0 : ℕ) : ℤ)))
          (at0 F (σ 1) _ z0)) = π (σ 0) (σ 1) hle (h (σ 1)) := by
        refine (co_step (σ 0) (σ 1) hle k _ he0 _).trans ?_
        exact congrArg _ (LinearEquiv.apply_symm_apply (co (σ 1) k _ he0) (h (σ 1)))
      have e3 : co (σ 0) k _ he0 (at0 F (σ 0) _ z0) = h (σ 0) :=
        LinearEquiv.apply_symm_apply (co (σ 0) k _ he0) (h (σ 0))
      rw [e2, e3]
    choose u hu using hu
    obtain ⟨x, hx, hx0⟩ := total_surj F hdir (m+1) z0 hz0 (fun σ => -u σ)
      (hStep_zero_eq F heq1 z0 u hu)
    have hyx : ∀ P, y x P = h P := fun P => by
      change co P k _ he0 (x 0 (cst P)) = h P
      rw [hx0]
      exact LinearEquiv.apply_symm_apply (co P k _ he0) (h P)
    refine ⟨⟨x, (hZd _).2 hx⟩, ?_⟩
    change Bs.mkQ _ = Bs.mkQ z
    rw [← sub_eq_zero, ← map_sub, hBs]
    change g0 x - z.1 ∈ BS
    rw [g0val, hyx]
    have h1 : F0.B.b k (h F0.Q) - zP F0.Q ∈ BS :=
      hba μ F0 le_rfl (η F0.Q / 4) le_rfl (by linarith [hημ F0.Q, hη0 F0.Q]) _ (hzP F0.Q)
        (hzPc F0.Q)
    have e : F0.B.b k (h F0.Q) - z.1 =
        (F0.B.b k (h F0.Q) - zP F0.Q) + (zP F0.Q - z.1) := by abel
    rw [e]
    exact add_mem h1 (hzz F0.Q)
  have hΦk : LinearMap.ker Φ = Bd := by
    refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · have hxc : F.totalD (m+1) x.1 = 0 := (hZd _).1 x.2
      have h0 : F0.B.b k (y x.1 F0.Q) ∈ BS := by
        have := (hBs _).1 (LinearMap.mem_ker.1 hx)
        exact this
      have hyB : ∀ P, y x.1 P ∈ BN P := by
        intro P
        set ρ : ℝ := min (min (η P / 16) (η F0.Q / 16)) μ with hρdef
        have hρ : 0 < ρ := lt_min (lt_min (by linarith [hη0 P]) (by linarith [hη0 F0.Q])) hμ
        have hρ1 : ρ ≤ η P / 16 := (min_le_left _ _).trans (min_le_left _ _)
        have hρ2 : ρ ≤ η F0.Q / 16 := (min_le_left _ _).trans (min_le_right _ _)
        obtain ⟨F1, hF1⟩ := exists_fineData hX k [P, F0.Q] ρ hρ
        have hP : P ≤ F1.Q := hF1 P (by simp)
        have hQ0 : F0.Q ≤ F1.Q := hF1 F0.Q (by simp)
        let v := y x.1 F1.Q
        have hv : (nerveAug F1.Q).Cyc k v := ycyc x.1 hxc F1.Q
        have hbc := bcyc ρ F1 v hv
        have hs : ∀ R : Pieces X, ρ ≤ η R / 16 → F1.B.b k v ∈ Sp (Small (η R / 4)) k :=
          fun R hR => bsmall ρ F1 _ (by linarith [hη0 R]) v
        have h1 := ycompat x.1 hxc F0.Q F1.Q hQ0
        have h2 := hab F0.Q ρ F1 hQ0 hρ hρ2 v hv
        have h3 : y x.1 F0.Q - (A F0.Q).A k (F1.B.b k v) ∈ BN F0.Q := by
          have e : y x.1 F0.Q - (A F0.Q).A k (F1.B.b k v) =
              -((π F0.Q F1.Q hQ0 v - y x.1 F0.Q) +
                ((A F0.Q).A k (F1.B.b k v) - π F0.Q F1.Q hQ0 v)) := by abel
          rw [e]
          exact neg_mem (add_mem h1 h2)
        have h4 := bB μ F0 _ _ h3
        have h5 : F0.B.b k ((A F0.Q).A k (F1.B.b k v)) - F1.B.b k v ∈ BS :=
          hba μ F0 le_rfl (η F0.Q / 4) le_rfl (by linarith [hημ F0.Q, hη0 F0.Q]) _
            (hs F0.Q hρ2) hbc
        have h6 : F1.B.b k v ∈ BS := by
          have e : F1.B.b k v = F0.B.b k (y x.1 F0.Q) -
              (F0.B.b k (y x.1 F0.Q) - F0.B.b k ((A F0.Q).A k (F1.B.b k v))) -
              (F0.B.b k ((A F0.Q).A k (F1.B.b k v)) - F1.B.b k v) := by abel
          rw [e]
          exact sub_mem (sub_mem h0 h4) h5
        have h7 : (A P).A k (F1.B.b k v) - (A P).A k 0 ∈ BN P :=
          AB P _ _ (hs P hρ1) (zero_mem _) (by rw [sub_zero]; exact hbc)
            (by rw [sub_zero]; exact h6)
        rw [map_zero, sub_zero] at h7
        have h8 := hab P ρ F1 hP hρ hρ1 v hv
        have h9 := ycompat x.1 hxc P F1.Q hP
        have e : y x.1 P = (A P).A k (F1.B.b k v) -
            ((A P).A k (F1.B.b k v) - π P F1.Q hP v) - (π P F1.Q hP v - y x.1 P) := by abel
        rw [e]
        exact sub_mem (sub_mem h7 h8) h9
      -- the column zero component is a boundary
      have hx0 : ∀ P : Pieces X, ∃ u : (F.obj P).X (m - ((0 : ℕ) : ℤ)),
          (F.obj P).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) u = x.1 0 (cst P) := by
        intro P
        obtain ⟨a, ha⟩ := hyB P
        refine ⟨(co P (k+1) _ he1).symm a, (co P k _ he0).injective ?_⟩
        have e1 := co_d P k _ _ he0 he1 ((co P (k+1) _ he1).symm a)
        rw [LinearEquiv.apply_symm_apply, ha] at e1
        exact e1
      have hx0' : ∀ τ : Fin 1 →o Pieces X, ∃ u : (F.obj (τ 0)).X (m - ((0 : ℕ) : ℤ)),
          (F.obj (τ 0)).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) u = x.1 0 τ := by
        have key : ∀ (P : Pieces X) (τ : Fin 1 →o Pieces X), τ = cst P →
            ∃ u : (F.obj (τ 0)).X (m - ((0 : ℕ) : ℤ)),
              (F.obj (τ 0)).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) u = x.1 0 τ := by
          rintro P τ rfl
          exact hx0 P
        exact fun τ => key (τ 0) τ (eq_cst τ)
      choose b hb using hx0'
      have hb' : F.vertical 0 (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) b = x.1 0 := by
        funext τ
        change (-1 : ℚ)^0 • (F.obj (τ 0)).d _ _ (b τ) = x.1 0 τ
        rw [pow_zero, one_smul, hb]
      obtain ⟨w, hw⟩ := total_inj F hdir m x.1 hxc b hb'
      change x.1 ∈ LinearMap.range (((derivedLimit F).d m (m+1)).hom)
      refine ⟨w, ?_⟩
      change (derivedLimit F).d m (m+1) w = x.1
      rw [derivedLimit_d]
      exact hw
    · obtain ⟨w, hw⟩ := hx
      have hw' : F.totalD m w = x.1 := by
        have h1 : (derivedLimit F).d m (m+1) w = x.1 := hw
        rwa [derivedLimit_d] at h1
      refine LinearMap.mem_ker.2 ((hBs _).2 ?_)
      change F0.B.b k (y x.1 F0.Q) ∈ BS
      have h0 : (-1 : ℚ)^0 • (F.obj F0.Q).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ))
          (w 0 (cst F0.Q)) + 0 = x.1 0 (cst F0.Q) :=
        congrFun (congrFun hw' 0) (cst F0.Q)
      rw [pow_zero, one_smul, add_zero] at h0
      have hyb : y x.1 F0.Q - 0 ∈ BN F0.Q := by
        rw [sub_zero]
        refine ⟨co F0.Q (k+1) _ he1 (w 0 (cst F0.Q)), ?_⟩
        exact (co_d F0.Q k _ _ he0 he1 _).symm.trans (congrArg (co F0.Q k _ he0) h0)
      have h1 := bB μ F0 _ _ hyb
      rwa [map_zero, sub_zero] at h1
  -- assembly
  have e1 : (derivedLimit F).homology (m+1) ≃ₗ[ℚ] (Zd ⧸ Bd) :=
    homEquiv (derivedLimit F) m (m+1) (m+1+1) (by simp) (by simp)
  have e2 : (CQ X).homology k ≃ₗ[ℚ] (Zs ⧸ Bs) :=
    homEquiv (CQ X) (k+1) k _ (ChainComplex.prev ℕ k) rfl
  have e3 : (Zd ⧸ Bd) ≃ₗ[ℚ] (Zs ⧸ Bs) :=
    (Submodule.quotEquivOfEq _ _ hΦk.symm).trans (Φ.quotKerEquivOfSurjective hΦs)
  change Nonempty ((derivedLimit F).homology (-(k : ℤ)) ≃ₗ[ℚ] (CQ X).homology k)
  rw [hm]
  exact ⟨(e1.trans e3).trans e2.symm⟩

/-- The finite CW comparison with rational coefficients. -/
theorem proved : SteenrodFiniteCWStatement ℚ := by
  intro X _ h k
  obtain ⟨hc, hmet, hlc⟩ := topology_of_isFiniteCWComplex h
  haveI := hmet
  letI := TopologicalSpace.metrizableSpaceMetric X
  haveI := hc
  exact comparison X hlc k

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW
end

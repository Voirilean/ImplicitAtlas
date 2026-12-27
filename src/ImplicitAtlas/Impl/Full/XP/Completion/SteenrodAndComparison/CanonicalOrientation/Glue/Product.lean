import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Basic

/-! Compatible local product structures of the thickened equations (5.3.1) for `I ⊆ J` at a
regular point: both are cut out of one local diffeomorphism straightening the equation for `J`. -/

noncomputable section
open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart (fibreEq)

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

/-- Restriction of the obstruction parameters. -/
def resO {I J : Finset ι} (h : I ⊆ J) : Obs k J →L[ℝ] Obs k I :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (⟨a.val, h a.property⟩ : ↥J)

/-- The added obstruction parameters. -/
def nrmO (I J : Finset ι) : Obs k J →L[ℝ] Obs k (J \ I) :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (⟨a.val, (Finset.mem_sdiff.1 a.property).1⟩ : ↥J)

/-- Reassembling old and added parameters. -/
def glueO (I J : Finset ι) : Obs k I × Obs k (J \ I) →L[ℝ] Obs k J :=
  ContinuousLinearMap.pi fun a =>
    if ha : a.val ∈ I then
      (ContinuousLinearMap.proj (⟨a.val, ha⟩ : ↥I)).comp (ContinuousLinearMap.fst ℝ _ _)
    else (ContinuousLinearMap.proj (⟨a.val, Finset.mem_sdiff.2 ⟨a.property, ha⟩⟩ :
      ↥(J \ I))).comp (ContinuousLinearMap.snd ℝ _ _)

theorem glueO_old {I J : Finset ι} (v : Obs k I × Obs k (J \ I)) (a : ↥J) (ha : a.val ∈ I) :
    glueO I J v a = v.1 ⟨a.val, ha⟩ := by
  simp [glueO, ha]

theorem glueO_new {I J : Finset ι} (v : Obs k I × Obs k (J \ I)) (a : ↥J) (ha : a.val ∉ I) :
    glueO I J v a = v.2 ⟨a.val, Finset.mem_sdiff.2 ⟨a.property, ha⟩⟩ := by
  simp [glueO, ha]

theorem resO_glueO {I J : Finset ι} (h : I ⊆ J) (v : Obs k I × Obs k (J \ I)) :
    resO h (glueO I J v) = v.1 := by
  funext a
  exact glueO_old v ⟨a.val, h a.property⟩ a.property

theorem nrmO_glueO (I J : Finset ι) (v : Obs k I × Obs k (J \ I)) :
    nrmO I J (glueO I J v) = v.2 := by
  funext a
  exact glueO_new v ⟨a.val, _⟩ (Finset.mem_sdiff.1 a.property).2

theorem glueO_res_nrm {I J : Finset ι} (h : I ⊆ J) (e : Obs k J) :
    glueO I J (resO h e, nrmO I J e) = e := by
  funext a
  by_cases ha : a.val ∈ I
  · rw [glueO_old _ a ha]
    rfl
  · rw [glueO_new _ a ha]
    rfl

theorem thickEq_glueO {I J : Finset ι} (h : I ⊆ J) (x : B) (a : Obs k I) :
    thickEq s D J x (glueO I J (a, 0)) = thickEq s D I x a := by
  classical
  unfold thickEq
  congr 1
  let g : ι → E x := fun i => if hi : i ∈ I then D.L i x (a ⟨i, hi⟩) else 0
  have hJ : ∀ i : ↥J, D.L i.val x (glueO I J (a, 0) i) = g i.val := by
    intro i
    by_cases hi : i.val ∈ I
    · rw [glueO_old _ i hi]
      simp only [g, dif_pos hi]
    · rw [glueO_new _ i hi]
      simp only [g, dif_neg hi]
      exact map_zero (D.L i.val x)
  have hI : ∀ i : ↥I, D.L i.val x (a i) = g i.val := fun i => by
    simp only [g, dif_pos i.property]
  rw [Finset.sum_congr rfl fun i _ => hJ i, Finset.sum_congr rfl fun i _ => hI i,
    Finset.sum_coe_sort J g, Finset.sum_coe_sort I g]
  exact (Finset.sum_subset h fun i _ hi => dif_neg hi).symm

theorem thickLocal_eq_fibreEq (I : Finset ι) (x : B) (u : VFC.Rn n) (a : Obs k I) :
    PhaseOne.thickLocal s D I x (u, a) = fibreEq s D (trivializationAt (VFC.Rn r) E x) I
      ((chartAt (VFC.Rn n) x).symm u, a) := rfl

theorem fibreEq_eq_zero_iff (I : Finset ι)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (q : B × Obs k I) (hq : q.1 ∈ e₀.baseSet) :
    fibreEq s D e₀ I q = 0 ↔ thickEq s D I q.1 q.2 = 0 :=
  (e₀.continuousLinearEquivAt ℝ q.1 hq).map_eq_zero_iff

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- A local diffeomorphism straightening the equation for `J`, keeping the added parameters. -/
theorem exists_straightening {I J : Finset ι} (h : I ⊆ J) (x : B) (yI : thickRegular s D I)
    (yJ : thickRegular s D J) (hI : yI.val.val = (x, 0)) (hJ : yJ.val.val = (x, 0)) :
    ∃ (m : ℕ) (Q : (VFC.Rn n × Obs k I) →L[ℝ] VFC.Rn m)
      (T : PartialHomeomorph (VFC.Rn n × (Obs k I × Obs k (J \ I)))
        (VFC.Rn r × (VFC.Rn m × Obs k (J \ I)))),
      (∀ p ∈ T.source, (p.1, glueO I J p.2) ∈ PhaseOne.thickLocalDomain D J x) ∧
      (∀ p, T p = (PhaseOne.thickLocal s D J x (p.1, glueO I J p.2),
        (Q (p.1 - chartAt (VFC.Rn n) x x, p.2.1), p.2.2))) ∧
      (chartAt (VFC.Rn n) x x, (0 : Obs k I × Obs k (J \ I))) ∈ T.source ∧
      T (chartAt (VFC.Rn n) x x, 0) = 0 := by
  classical
  set c := chartAt (VFC.Rn n) x with hc
  set u₀ := c x with hu₀
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hxe : x ∈ (trivializationAt (VFC.Rn r) E x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x
  have hxV : ∀ a ∈ J, x ∈ D.V a := by
    intro a ha
    have h1 := yJ.val.property.1 a ha
    rwa [hJ] at h1
  have hsx : s x = 0 := by
    have h1 := yI.val.property.2
    rw [hI] at h1
    have h2 : thickEq s D I x 0 = 0 := h1
    rwa [thickEq_zero] at h2
  have hstrict : ∀ (H : Finset ι), (∀ a ∈ H, x ∈ D.V a) →
      HasStrictFDerivAt (PhaseOne.thickLocal s D H x) (thickVertical s D H (x, 0)) (u₀, 0) := by
    intro H hV
    have hp : ((u₀, 0) : VFC.Rn n × Obs k H) ∈ PhaseOne.thickLocalDomain D H x := by
      refine ⟨c.map_source hxc, ?_, ?_⟩
      · show c.symm (c x) ∈ (trivializationAt (VFC.Rn r) E x).baseSet
        rw [c.left_inv hxc]
        exact hxe
      · intro a ha
        show c.symm (c x) ∈ D.V a
        rw [c.left_inv hxc]
        exact hV a ha
    exact ((PhaseOne.contDiffOn_thickLocal s D H x).contDiffAt
      ((PhaseOne.isOpen_thickLocalDomain D H x).mem_nhds hp)).hasStrictFDerivAt
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  let gl : VFC.Rn n × (Obs k I × Obs k (J \ I)) →L[ℝ] VFC.Rn n × Obs k J :=
    (ContinuousLinearMap.id ℝ (VFC.Rn n)).prodMap (glueO I J)
  let F : VFC.Rn n × (Obs k I × Obs k (J \ I)) → VFC.Rn r := fun p => PhaseOne.thickLocal s D J x (p.1, glueO I J p.2)
  let DF : VFC.Rn n × (Obs k I × Obs k (J \ I)) →L[ℝ] VFC.Rn r := (thickVertical s D J (x, 0)).comp gl
  have hF : HasStrictFDerivAt F DF (u₀, 0) := by
    have h1 : gl (u₀, 0) = (u₀, 0) := by
      show (u₀, glueO I J (0 : Obs k I × Obs k (J \ I))) = (u₀, 0)
      rw [map_zero]
    have h2 := hstrict J hxV
    rw [← h1] at h2
    exact h2.comp (u₀, (0 : Obs k I × Obs k (J \ I))) gl.hasStrictFDerivAt
  let inl : VFC.Rn n × Obs k I →L[ℝ] VFC.Rn n × (Obs k I × Obs k (J \ I)) :=
    (ContinuousLinearMap.id ℝ (VFC.Rn n)).prodMap (ContinuousLinearMap.inl ℝ (Obs k I) _)
  let DI : VFC.Rn n × Obs k I →L[ℝ] VFC.Rn r := thickVertical s D I (x, 0)
  have hDI : DI = DF.comp inl := by
    have h1 := hstrict I fun a ha => hxV a (h ha)
    have h2 : HasStrictFDerivAt (PhaseOne.thickLocal s D I x) (DF.comp inl) (u₀, 0) := by
      have h3 : inl (u₀, 0) = (u₀, 0) := rfl
      have h4 := hF
      rw [← h3] at h4
      have h5 := h4.comp (u₀, (0 : Obs k I)) inl.hasStrictFDerivAt
      refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      show PhaseOne.thickLocal s D J x (q.1, glueO I J (q.2, 0)) = PhaseOne.thickLocal s D I x q
      show _ = PhaseOne.thickLocal s D I x (q.1, q.2)
      rw [thickLocal_eq_fibreEq, thickLocal_eq_fibreEq]
      unfold fibreEq
      rw [thickEq_glueO s D h]
    exact h1.hasFDerivAt.unique h2.hasFDerivAt
  have hsurj : LinearMap.range DI = ⊤ := by
    have h1 := yI.property
    rw [mem_thickRegular, hI] at h1
    exact LinearMap.range_eq_top.2 h1
  obtain ⟨pj, hpj⟩ := DI.ker_closedComplemented_of_finiteDimensional_range
  let m := Module.finrank ℝ (LinearMap.ker DI)
  let Lm : LinearMap.ker DI ≃L[ℝ] VFC.Rn m := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let Q : (VFC.Rn n × Obs k I) →L[ℝ] VFC.Rn m := (Lm : LinearMap.ker DI →L[ℝ] VFC.Rn m).comp pj
  let pr : VFC.Rn n × (Obs k I × Obs k (J \ I)) →L[ℝ] VFC.Rn n × Obs k I :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let nr : VFC.Rn n × (Obs k I × Obs k (J \ I)) →L[ℝ] Obs k (J \ I) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let f : VFC.Rn n × (Obs k I × Obs k (J \ I)) → VFC.Rn r × (VFC.Rn m × Obs k (J \ I)) := fun p =>
    (F p, (Q (p.1 - u₀, p.2.1), p.2.2))
  let f' : VFC.Rn n × (Obs k I × Obs k (J \ I)) →L[ℝ] VFC.Rn r × (VFC.Rn m × Obs k (J \ I)) :=
    DF.prod ((Q.comp pr).prod nr)
  have hf : HasStrictFDerivAt f f' (u₀, 0) := by
    have hQ : HasStrictFDerivAt (fun p : VFC.Rn n × (Obs k I × Obs k (J \ I)) => Q (p.1 - u₀, p.2.1)) (Q.comp pr)
        (u₀, 0) := by
      have h1 := ((Q.comp pr).hasStrictFDerivAt (x := ((u₀, 0) : VFC.Rn n × (Obs k I × Obs k (J \ I))))).sub_const
        (Q (u₀, 0))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      show Q (p.1, p.2.1) - Q (u₀, 0) = Q (p.1 - u₀, p.2.1)
      rw [← map_sub]
      congr 1
      exact Prod.ext rfl (sub_zero _)
    exact hF.prod (hQ.prod nr.hasStrictFDerivAt)
  have hinj : Function.Injective (f' : VFC.Rn n × (Obs k I × Obs k (J \ I)) →ₗ[ℝ] VFC.Rn r × (VFC.Rn m × Obs k (J \ I))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : DF v = 0 := congrArg Prod.fst hv
    have h2 : Q (v.1, v.2.1) = 0 := congrArg (fun q => q.2.1) hv
    have h3 : v.2.2 = 0 := congrArg (fun q => q.2.2) hv
    have h4 : inl (v.1, v.2.1) = v := Prod.ext rfl (Prod.ext rfl h3.symm)
    have h5 : DI (v.1, v.2.1) = 0 := by
      rw [hDI]
      show DF (inl (v.1, v.2.1)) = 0
      rw [h4]
      exact h1
    have h6 : (v.1, v.2.1) ∈ LinearMap.ker DI := h5
    have h7 : pj (v.1, v.2.1) = ⟨(v.1, v.2.1), h6⟩ := hpj ⟨_, h6⟩
    have h8 : (⟨(v.1, v.2.1), h6⟩ : LinearMap.ker DI) = 0 := by
      apply Lm.injective
      rw [map_zero, ← h7]
      exact h2
    have h9 : (v.1, v.2.1) = 0 := congrArg Subtype.val h8
    have h10 : v.1 = 0 := congrArg Prod.fst h9
    have h11 : v.2.1 = 0 := congrArg Prod.snd h9
    exact Prod.ext h10 (Prod.ext h11 h3)
  have hdim : Module.finrank ℝ (VFC.Rn n × (Obs k I × Obs k (J \ I))) =
      Module.finrank ℝ (VFC.Rn r × (VFC.Rn m × Obs k (J \ I))) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker DI.toLinearMap
    have h2 : Module.finrank ℝ (LinearMap.range DI.toLinearMap) = r := by
      have hr : LinearMap.range DI.toLinearMap = ⊤ := hsurj
      rw [hr, finrank_top, finrank_euclideanSpace_fin]
    have h3 : Module.finrank ℝ (LinearMap.ker DI.toLinearMap) = m := rfl
    rw [h2, h3, Module.finrank_prod] at h1
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin] at h1 ⊢
    omega
  let fe : (VFC.Rn n × (Obs k I × Obs k (J \ I))) ≃L[ℝ] VFC.Rn r × (VFC.Rn m × Obs k (J \ I)) :=
    (LinearMap.linearEquivOfInjective
      (f' : VFC.Rn n × (Obs k I × Obs k (J \ I)) →ₗ[ℝ] VFC.Rn r × (VFC.Rn m × Obs k (J \ I))) hinj
      hdim).toContinuousLinearEquiv
  have hfe : (fe : VFC.Rn n × (Obs k I × Obs k (J \ I)) →L[ℝ] VFC.Rn r × (VFC.Rn m × Obs k (J \ I))) = f' :=
    ContinuousLinearMap.ext fun v => LinearMap.linearEquivOfInjective_apply hinj hdim v
  rw [← hfe] at hf
  have hS : IsOpen {p : VFC.Rn n × (Obs k I × Obs k (J \ I)) | (p.1, glueO I J p.2) ∈ PhaseOne.thickLocalDomain D J x} :=
    (PhaseOne.isOpen_thickLocalDomain D J x).preimage gl.continuous
  let T₀ := hf.toPartialHomeomorph f
  have hT₀ : ⇑T₀ = f := hf.toPartialHomeomorph_coe
  have h0s : (u₀, (0 : Obs k I × Obs k (J \ I))) ∈ T₀.source := hf.mem_toPartialHomeomorph_source
  have h0d : (u₀, (0 : Obs k I × Obs k (J \ I))) ∈
      {p : VFC.Rn n × (Obs k I × Obs k (J \ I)) | (p.1, glueO I J p.2) ∈ PhaseOne.thickLocalDomain D J x} := by
    show (u₀, glueO I J (0 : Obs k I × Obs k (J \ I))) ∈ PhaseOne.thickLocalDomain D J x
    rw [map_zero]
    refine ⟨c.map_source hxc, ?_, ?_⟩
    · show c.symm (c x) ∈ (trivializationAt (VFC.Rn r) E x).baseSet
      rw [c.left_inv hxc]
      exact hxe
    · intro a ha
      show c.symm (c x) ∈ D.V a
      rw [c.left_inv hxc]
      exact hxV a ha
  refine ⟨m, Q, T₀.restrOpen _ hS, fun p hp => hp.2, fun p => ?_, ⟨h0s, h0d⟩, ?_⟩
  · show T₀ p = f p
    rw [hT₀]
  · show T₀ (u₀, 0) = 0
    rw [hT₀]
    have h1 : F (u₀, (0 : Obs k I × Obs k (J \ I))) = 0 := by
      show PhaseOne.thickLocal s D J x (u₀, glueO I J (0 : Obs k I × Obs k (J \ I))) = 0
      rw [map_zero, thickLocal_eq_fibreEq]
      have h2 : c.symm u₀ = x := c.left_inv hxc
      rw [← hc, h2]
      refine (fibreEq_eq_zero_iff s D J _ (x, 0) hxe).2 ?_
      show thickEq s D J x 0 = 0
      rw [thickEq_zero, hsx]
    have h3 : Q (u₀ - u₀, (0 : Obs k I × Obs k (J \ I)).1) = 0 := by
      rw [sub_self]
      exact map_zero Q
    exact Prod.ext h1 (Prod.ext h3 rfl)

/-- The product structure cut out of a straightening on the parameters of `H`. -/
theorem product_of_straightening {P N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (x : B) (H : Finset ι)
    (T : PartialHomeomorph (VFC.Rn n × P) (VFC.Rn r × N)) (jn : Obs k H →L[ℝ] P)
    (pn : P →L[ℝ] Obs k H) (hpj : ∀ a, pn (jn a) = a)
    (hdom : ∀ p ∈ T.source, p.1 ∈ (chartAt (VFC.Rn n) x).target ∧
      (chartAt (VFC.Rn n) x).symm p.1 ∈ (trivializationAt (VFC.Rn r) E x).baseSet ∧
      ∀ a ∈ H, (chartAt (VFC.Rn n) x).symm p.1 ∈ D.V a)
    (hT : ∀ u a, (u, jn a) ∈ T.source → (T (u, jn a)).1 = PhaseOne.thickLocal s D H x (u, a))
    (hsat : ∀ q ∈ T.source, ∀ t ∈ T.source, (T t).2 = (T q).2 → jn (pn q.2) = q.2 →
      jn (pn t.2) = t.2)
    (hopen : IsOpen (thickRegular s D H)) (y : thickRegular s D H) (hy : y.val.val = (x, 0))
    (h0 : (chartAt (VFC.Rn n) x x, (0 : P)) ∈ T.source) :
    ∃ (M : Opens (VFC.Rn r × thickRegular s D H)) (_ : ((0 : VFC.Rn r), y) ∈ M)
      (ψ : C(M, B × Obs k H)), Topology.IsOpenEmbedding ψ ∧
      (∀ z : M, z.val.1 = 0 → ψ z = z.val.2.val.val) ∧
      (∀ z : M, (ψ z).1 ∈ (trivializationAt (VFC.Rn r) E x).baseSet ∧
        (ψ z).1 ∈ (chartAt (VFC.Rn n) x).source) ∧
      (∀ z : M, fibreEq s D (trivializationAt (VFC.Rn r) E x) H (ψ z) = z.val.1) ∧
      (∀ z : M, z.val.2.val.val.1 ∈ (chartAt (VFC.Rn n) x).source ∧
        (chartAt (VFC.Rn n) x z.val.2.val.val.1, jn z.val.2.val.val.2) ∈ T.source ∧
        (chartAt (VFC.Rn n) x (ψ z).1, jn (ψ z).2) ∈ T.source ∧
        T (chartAt (VFC.Rn n) x (ψ z).1, jn (ψ z).2) =
          (z.val.1, (T (chartAt (VFC.Rn n) x z.val.2.val.val.1, jn z.val.2.val.val.2)).2)) := by
  classical
  set c := chartAt (VFC.Rn n) x with hc
  set e₀ := trivializationAt (VFC.Rn r) E x with he₀
  have hxc : x ∈ c.source := mem_chart_source _ x
  let g : thickRegular s D H → VFC.Rn n × P := fun w => (c w.val.val.1, jn w.val.val.2)
  have hw1 : Continuous fun w : thickRegular s D H => w.val.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hw2 : Continuous fun w : thickRegular s D H => w.val.val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hgc : ContinuousOn g ((fun w : thickRegular s D H => w.val.val.1) ⁻¹' c.source) :=
    (c.continuousOn.comp hw1.continuousOn fun _ h => h).prod
      (jn.continuous.comp hw2).continuousOn
  let S : Set (thickRegular s D H) :=
    (fun w => w.val.val.1) ⁻¹' c.source ∩ g ⁻¹' T.source
  have hS : IsOpen S := hgc.isOpen_inter_preimage (c.open_source.preimage hw1) T.open_source
  let κ : thickRegular s D H → N := fun w => (T (g w)).2
  have hκ : ContinuousOn κ S :=
    continuous_snd.comp_continuousOn
      (T.continuousOn.comp (hgc.mono Set.inter_subset_left) fun _ h => h.2)
  have hgz : ∀ w ∈ S, T (g w) = (0, κ w) := by
    intro w hw
    refine Prod.ext ?_ rfl
    show (T (c w.val.val.1, jn w.val.val.2)).1 = 0
    rw [hT _ _ hw.2, thickLocal_eq_fibreEq]
    have h1 : c.symm (c w.val.val.1) = w.val.val.1 := c.left_inv hw.1
    rw [← hc, h1]
    have h2 : w.val.val.1 ∈ e₀.baseSet := by
      have h3 := (hdom _ hw.2).2.1
      rwa [show (g w).1 = c w.val.val.1 from rfl, h1] at h3
    exact (fibreEq_eq_zero_iff s D H _ w.val.val h2).2 w.val.property.2
  let K : Set (VFC.Rn r × thickRegular s D H) := {z | z.2 ∈ S}
  have hK : IsOpen K := hS.preimage continuous_snd
  let h : VFC.Rn r × thickRegular s D H → VFC.Rn r × N := fun z => (z.1, κ z.2)
  have hh : ContinuousOn h K :=
    continuous_fst.continuousOn.prod (hκ.comp continuous_snd.continuousOn fun _ hz => hz)
  let M : Opens (VFC.Rn r × thickRegular s D H) :=
    ⟨K ∩ h ⁻¹' T.target, hh.isOpen_inter_preimage hK T.open_target⟩
  let q : M → VFC.Rn n × P := fun z => T.symm (h z.val)
  have hqs : ∀ z : M, q z ∈ T.source := fun z => T.map_target z.2.2
  have hTq : ∀ z : M, T (q z) = (z.val.1, κ z.val.2) := fun z => T.right_inv z.2.2
  have hqc : Continuous q :=
    T.continuousOn_symm.comp_continuous (hh.comp_continuous continuous_subtype_val
      fun z => z.2.1) fun z => z.2.2
  have hgR : ∀ w : thickRegular s D H, jn (pn (g w).2) = (g w).2 := fun w => by
    show jn (pn (jn w.val.val.2)) = jn w.val.val.2
    rw [hpj]
  have hqR : ∀ z : M, jn (pn (q z).2) = (q z).2 := fun z =>
    hsat (g z.val.2) z.2.1.2 (q z) (hqs z) (by rw [hTq]) (hgR _)
  have hψc : Continuous fun z : M => (c.symm (q z).1, pn (q z).2) :=
    (c.continuousOn_symm.comp_continuous (continuous_fst.comp hqc)
      fun z => (hdom _ (hqs z)).1).prod_mk (pn.continuous.comp (continuous_snd.comp hqc))
  let ψ : C(M, B × Obs k H) := ⟨_, hψc⟩
  have hψq : ∀ z : M, (c (ψ z).1, jn (ψ z).2) = q z := by
    intro z
    refine Prod.ext ?_ (hqR z)
    exact c.right_inv (hdom _ (hqs z)).1
  have hψsrc : ∀ z : M, (ψ z).1 ∈ c.source := fun z => c.map_target (hdom _ (hqs z)).1
  have hrec : ∀ w ∈ S, (c.symm (g w).1, pn (g w).2) = w.val.val := by
    intro w hw
    exact Prod.ext (c.left_inv hw.1) (hpj _)
  have h0y : ((0 : VFC.Rn r), y) ∈ M := by
    have hgy : g y = (c x, 0) := by
      show (c y.val.val.1, jn y.val.val.2) = (c x, 0)
      rw [hy, map_zero]
    have hyS : y ∈ S := by
      refine ⟨?_, ?_⟩
      · show y.val.val.1 ∈ c.source
        rw [hy]
        exact hxc
      · show g y ∈ T.source
        rw [hgy]
        exact h0
    refine ⟨hyS, ?_⟩
    show (0, κ y) ∈ T.target
    rw [← hgz y hyS]
    exact T.map_source hyS.2
  have hψinj : Function.Injective ψ := by
    intro z z' hz
    have h1 : q z = q z' := by rw [← hψq z, ← hψq z', hz]
    have h2 : (z.val.1, κ z.val.2) = (z'.val.1, κ z'.val.2) := by rw [← hTq, ← hTq, h1]
    have h3 : κ z.val.2 = κ z'.val.2 := (Prod.ext_iff.1 h2).2
    have h4 : g z.val.2 = g z'.val.2 := by
      apply T.injOn z.2.1.2 z'.2.1.2
      rw [hgz _ z.2.1, hgz _ z'.2.1, h3]
    have h5 : z.val.2 = z'.val.2 := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← hrec _ z.2.1, ← hrec _ z'.2.1, h4]
    exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h2).1 h5)
  have hψo : IsOpenMap ψ := by
    intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    let gp : B × Obs k H → VFC.Rn n × P := fun p => (c p.1, jn p.2)
    have hgp : ContinuousOn gp (Prod.fst ⁻¹' c.source) :=
      (c.continuousOn.comp continuous_fst.continuousOn fun _ h => h).prod
        (jn.continuous.comp continuous_snd).continuousOn
    let W1 : Set (B × Obs k H) := Prod.fst ⁻¹' c.source ∩ gp ⁻¹' T.source
    have hW1 : IsOpen W1 :=
      hgp.isOpen_inter_preimage (c.open_source.preimage continuous_fst) T.open_source
    let h1 : B × Obs k H → VFC.Rn r × N := fun p => (0, (T (gp p)).2)
    have hh1 : ContinuousOn h1 W1 :=
      continuousOn_const.prod (continuous_snd.comp_continuousOn
        (T.continuousOn.comp (hgp.mono Set.inter_subset_left) fun _ h => h.2))
    let W2 : Set (B × Obs k H) := W1 ∩ h1 ⁻¹' T.target
    have hW2 : IsOpen W2 := hh1.isOpen_inter_preimage hW1 T.open_target
    let t : W2 → VFC.Rn n × P := fun p => T.symm (h1 p.val)
    have hts : ∀ p : W2, t p ∈ T.source := fun p => T.map_target p.2.2
    have hTt : ∀ p : W2, T (t p) = (0, (T (gp p.val)).2) := fun p => T.right_inv p.2.2
    have htR : ∀ p : W2, jn (pn (t p).2) = (t p).2 := fun p =>
      hsat (gp p.val) p.2.1.2 (t p) (hts p) (by rw [hTt]) (by
        show jn (pn (jn p.val.2)) = jn p.val.2
        rw [hpj])
    have htc : Continuous t :=
      T.continuousOn_symm.comp_continuous (hh1.comp_continuous continuous_subtype_val
        fun p => p.2.1) fun p => p.2.2
    have hzero : ∀ p : W2, thickEq s D H (c.symm (t p).1) (pn (t p).2) = 0 := by
      intro p
      have h2 : PhaseOne.thickLocal s D H x ((t p).1, pn (t p).2) = 0 := by
        have h3 : ((t p).1, jn (pn (t p).2)) = t p := Prod.ext rfl (htR p)
        rw [← hT _ _ (by rw [h3]; exact hts p), h3, hTt]
      rw [thickLocal_eq_fibreEq] at h2
      exact (fibreEq_eq_zero_iff s D H _ (c.symm (t p).1, pn (t p).2)
        (hdom _ (hts p)).2.1).1 h2
    let wp : W2 → thickSpace s D H := fun p =>
      ⟨(c.symm (t p).1, pn (t p).2), (hdom _ (hts p)).2.2, hzero p⟩
    have hwc : Continuous wp :=
      Continuous.subtype_mk
        ((c.continuousOn_symm.comp_continuous (continuous_fst.comp htc)
          fun p => (hdom _ (hts p)).1).prod_mk (pn.continuous.comp (continuous_snd.comp htc))) _
    let W3 : Set W2 := wp ⁻¹' thickRegular s D H
    have hW3 : IsOpen W3 := hopen.preimage hwc
    let zp : W3 → VFC.Rn r × thickRegular s D H := fun p =>
      ((T (gp p.val.val)).1, ⟨wp p.val, p.2⟩)
    have hzc : Continuous zp := by
      refine Continuous.prod_mk ?_ (Continuous.subtype_mk (hwc.comp continuous_subtype_val) _)
      exact continuous_fst.comp (T.continuousOn.comp_continuous
        (hgp.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun p => p.val.2.1.1) fun p => p.val.2.1.2)
    have hW4 : IsOpen (Subtype.val '' (Subtype.val '' (zp ⁻¹' ((M : Set _) ∩ O')) : Set W2)) :=
      hW2.isOpenMap_subtype_val _
        (hW3.isOpenMap_subtype_val _ ((M.2.inter hO').preimage hzc))
    have e : ψ '' (Subtype.val ⁻¹' O') =
        Subtype.val '' (Subtype.val '' (zp ⁻¹' ((M : Set _) ∩ O')) : Set W2) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have hgψ : gp (ψ z) = q z := hψq z
        have hpW1 : ψ z ∈ W1 := by
          refine ⟨hψsrc z, ?_⟩
          show gp (ψ z) ∈ T.source
          rw [hgψ]
          exact hqs z
        have hh1ψ : h1 (ψ z) = T (g z.val.2) := by
          show (0, (T (gp (ψ z))).2) = T (g z.val.2)
          rw [hgψ, hTq, hgz _ z.2.1]
        have hpW2 : ψ z ∈ W2 := by
          refine ⟨hpW1, ?_⟩
          show h1 (ψ z) ∈ T.target
          rw [hh1ψ]
          exact T.map_source z.2.1.2
        let p2 : W2 := ⟨ψ z, hpW2⟩
        have ht : t p2 = g z.val.2 := by
          show T.symm (h1 (ψ z)) = g z.val.2
          rw [hh1ψ, T.left_inv z.2.1.2]
        have hwp : (wp p2).val = z.val.2.val.val := by
          show (c.symm (t p2).1, pn (t p2).2) = z.val.2.val.val
          rw [ht]
          exact hrec _ z.2.1
        have hreg : p2 ∈ W3 := by
          show wp p2 ∈ thickRegular s D H
          rw [show wp p2 = z.val.2.val from Subtype.ext hwp]
          exact z.val.2.property
        have hzp : zp ⟨p2, hreg⟩ = z.val := by
          refine Prod.ext ?_ (Subtype.ext (Subtype.ext hwp))
          show (T (gp (ψ z))).1 = z.val.1
          rw [hgψ, hTq]
        refine ⟨p2, ⟨⟨p2, hreg⟩, ?_, rfl⟩, rfl⟩
        show zp ⟨p2, hreg⟩ ∈ (M : Set _) ∩ O'
        rw [hzp]
        exact ⟨z.2, hz⟩
      · rintro _ ⟨p2, ⟨p3, hp3, rfl⟩, rfl⟩
        obtain ⟨hM', hO''⟩ := hp3
        let z : M := ⟨zp p3, hM'⟩
        have hgw : g z.val.2 = t p3.val := by
          show (c (c.symm (t p3.val).1), jn (pn (t p3.val).2)) = t p3.val
          exact Prod.ext (c.right_inv (hdom _ (hts _)).1) (htR _)
        have hq : q z = gp p3.val.val := by
          have h2 : h z.val = T (gp p3.val.val) := by
            show ((T (gp p3.val.val)).1, (T (g z.val.2)).2) = T (gp p3.val.val)
            rw [hgw, hTt]
          show T.symm (h z.val) = gp p3.val.val
          rw [h2, T.left_inv p3.val.2.1.2]
        refine ⟨z, hO'', ?_⟩
        show (c.symm (q z).1, pn (q z).2) = p3.val.val
        rw [hq]
        exact Prod.ext (c.left_inv p3.val.2.1.1) (hpj _)
    rw [e]
    exact hW4
  refine ⟨M, h0y, ψ, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ψ.continuous
    hψinj hψo, fun z hz => ?_, fun z => ⟨(hdom _ (hqs z)).2.1, hψsrc z⟩, fun z => ?_,
    fun z => ⟨z.2.1.1, z.2.1.2, ?_, ?_⟩⟩
  · have h1 : q z = g z.val.2 := by
      have h2 : h z.val = T (g z.val.2) := by
        show (z.val.1, κ z.val.2) = T (g z.val.2)
        rw [hz, hgz _ z.2.1]
      show T.symm (h z.val) = g z.val.2
      rw [h2, T.left_inv z.2.1.2]
    show (c.symm (q z).1, pn (q z).2) = z.val.2.val.val
    rw [h1]
    exact hrec _ z.2.1
  · have h1 : (ψ z).1 ∈ c.source := hψsrc z
    have h2 := hψq z
    have h3 : PhaseOne.thickLocal s D H x (c (ψ z).1, (ψ z).2) = z.val.1 := by
      rw [← hT _ _ (by rw [h2]; exact hqs z), h2, hTq]
    rw [thickLocal_eq_fibreEq, ← hc, c.left_inv h1] at h3
    exact h3
  · rw [hψq]
    exact hqs z
  · rw [hψq, hTq]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
end

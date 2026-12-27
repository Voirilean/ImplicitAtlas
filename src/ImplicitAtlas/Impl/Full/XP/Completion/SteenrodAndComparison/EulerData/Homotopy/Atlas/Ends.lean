import ImplicitAtlas.Specs.Full.SA.SectionAtlas

/-!
# The cylinder `B × [0,1]`: covering by all data, reindexing and both ends

The five statements used to embed thickening data into the cylinder.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Ends

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

section Generic

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] [IsManifold IB ∞ B] {r : ℕ}
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB]
  {ι : Type}

/-- In a trivialization the family equation splits into the section and the coefficient terms. -/
lemma triv_famEq (s : ContMDiffSection IB (VFC.Rn r) ∞ E) (φ : ι → ThickeningDatum IB r E)
    (I : Finset ι) (x y : B) (hy : y ∈ (trivializationAt (VFC.Rn r) E x).baseSet)
    (e : Obs (famDim φ) I) :
    (trivializationAt (VFC.Rn r) E x ⟨y, famEq s φ I y e⟩).2 =
      (trivializationAt (VFC.Rn r) E x ⟨y, s y⟩).2 +
        ∑ a : ↥I, (trivializationAt (VFC.Rn r) E x ⟨y, (φ a.val).L y (e a)⟩).2 := by
  have h : ∀ v : E y, (trivializationAt (VFC.Rn r) E x ⟨y, v⟩).2 =
      (trivializationAt (VFC.Rn r) E x).linearMapAt ℝ y v := fun v => by
    rw [Trivialization.coe_linearMapAt_of_mem _ hy]
  simp only [h]
  unfold famEq
  rw [map_add, map_sum]

/-- The local equation is differentiable at every point of the thickening. -/
lemma diff_loc (s : ContMDiffSection IB (VFC.Rn r) ∞ E) (φ : ι → ThickeningDatum IB r E)
    (I : Finset ι) (x : B) (e₀ : Obs (famDim φ) I) (hx : ∀ a ∈ I, x ∈ (φ a).V) :
    DifferentiableWithinAt ℝ (localEquation s φ I x) (range IB ×ˢ univ)
      (extChartAt IB x x, e₀) := by
  have hxT : x ∈ (trivializationAt (VFC.Rn r) E x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  let g : B × Obs (famDim φ) I → VFC.Rn r := fun p =>
    (trivializationAt (VFC.Rn r) E x ⟨p.1, s p.1⟩).2 +
      ∑ a : ↥I, (trivializationAt (VFC.Rn r) E x ⟨p.1, (φ a.val).L p.1 (p.2 a)⟩).2
  have h1 : ContMDiffAt (IB.prod 𝓘(ℝ, Obs (famDim φ) I)) 𝓘(ℝ, VFC.Rn r) ∞
      (fun p : B × Obs (famDim φ) I => (trivializationAt (VFC.Rn r) E x ⟨p.1, s p.1⟩).2)
      (x, e₀) := by
    have hmem : (⟨x, s x⟩ : TotalSpace (VFC.Rn r) E) ∈
        (trivializationAt (VFC.Rn r) E x).source := by
      rw [Trivialization.mem_source]; exact hxT
    have hsec : ContMDiffAt IB (IB.prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun y => (⟨y, s y⟩ : TotalSpace (VFC.Rn r) E)) x := s.contMDiff x
    have h3 : ContMDiffAt IB 𝓘(ℝ, VFC.Rn r) ∞
        (fun y => (trivializationAt (VFC.Rn r) E x ⟨y, s y⟩).2) x :=
      (((trivializationAt (VFC.Rn r) E x).contMDiffAt_iff (IB := IB)
        (f := fun y => (⟨y, s y⟩ : TotalSpace (VFC.Rn r) E)) hmem).1 hsec).2
    have hf : ContMDiffAt (IB.prod 𝓘(ℝ, Obs (famDim φ) I)) IB ∞
        (Prod.fst : B × Obs (famDim φ) I → B) (x, e₀) := contMDiffAt_fst
    have h4 := h3.comp (x, e₀) hf
    exact h4
  have h2 : ∀ a : ↥I, ContMDiffAt (IB.prod 𝓘(ℝ, Obs (famDim φ) I)) 𝓘(ℝ, VFC.Rn r) ∞
      (fun p : B × Obs (famDim φ) I =>
        (trivializationAt (VFC.Rn r) E x ⟨p.1, (φ a.val).L p.1 (p.2 a)⟩).2) (x, e₀) := by
    intro a
    have hopen : IsOpen {p : B × VFC.Rn (φ a.val).dim | p.1 ∈ (φ a.val).V} :=
      (φ a.val).isOpen_V.preimage continuous_fst
    have hL := (φ a.val).smooth.contMDiffAt
      (hopen.mem_nhds (show (x, e₀ a) ∈ _ from hx _ a.2))
    have hmem : (⟨x, (φ a.val).L x (e₀ a)⟩ : TotalSpace (VFC.Rn r) E) ∈
        (trivializationAt (VFC.Rn r) E x).source := by
      rw [Trivialization.mem_source]; exact hxT
    have hc : ContMDiffAt (IB.prod 𝓘(ℝ, VFC.Rn (φ a.val).dim)) 𝓘(ℝ, VFC.Rn r) ∞
        (fun p : B × VFC.Rn (φ a.val).dim =>
          (trivializationAt (VFC.Rn r) E x ⟨p.1, (φ a.val).L p.1 p.2⟩).2) (x, e₀ a) :=
      (((trivializationAt (VFC.Rn r) E x).contMDiffAt_iff (IB := IB)
        (f := fun p : B × VFC.Rn (φ a.val).dim =>
          (⟨p.1, (φ a.val).L p.1 p.2⟩ : TotalSpace (VFC.Rn r) E)) hmem).1 hL).2
    have hpr : ContMDiffAt (IB.prod 𝓘(ℝ, Obs (famDim φ) I)) (IB.prod 𝓘(ℝ, VFC.Rn (φ a.val).dim)) ∞
        (fun p : B × Obs (famDim φ) I => (p.1, p.2 a)) (x, e₀) :=
      contMDiffAt_fst.prod_mk
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun b : ↥I => VFC.Rn (φ b.val).dim)
          a).contMDiff.contMDiffAt).comp (x, e₀) contMDiffAt_snd)
    have h4 := hc.comp (x, e₀) hpr
    exact h4
  have hg : ContMDiffAt (IB.prod 𝓘(ℝ, Obs (famDim φ) I)) 𝓘(ℝ, VFC.Rn r) ∞ g (x, e₀) :=
    h1.add (contMDiffAt_finset_sum fun a _ => h2 a)
  have h := (contMDiffAt_iff.1 hg).2
  have hr : range (IB.prod 𝓘(ℝ, Obs (famDim φ) I)) = range IB ×ˢ univ := by
    rw [ModelWithCorners.range_prod]; simp
  have hpt : extChartAt (IB.prod 𝓘(ℝ, Obs (famDim φ) I)) (x, e₀) (x, e₀) =
      (extChartAt IB x x, e₀) := by
    rw [extChartAt_prod]; simp
  have hf : (extChartAt 𝓘(ℝ, VFC.Rn r) (g (x, e₀))) ∘ g ∘
      (extChartAt (IB.prod 𝓘(ℝ, Obs (famDim φ) I)) (x, e₀)).symm =
        fun p => g ((extChartAt IB x).symm p.1, p.2) := by
    funext p
    rw [extChartAt_prod]
    simp
  rw [hr, hpt, hf] at h
  have hd : DifferentiableWithinAt ℝ (fun p => g ((extChartAt IB x).symm p.1, p.2))
      (range IB ×ˢ univ) (extChartAt IB x x, e₀) :=
    h.differentiableWithinAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hnear : ∀ᶠ u in 𝓝 (extChartAt IB x x),
      (extChartAt IB x).symm u ∈ (trivializationAt (VFC.Rn r) E x).baseSet :=
    (continuousAt_extChartAt_symm x).preimage_mem_nhds
      ((trivializationAt (VFC.Rn r) E x).open_baseSet.mem_nhds (by
        rw [extChartAt_to_inv]; exact hxT))
  refine hd.congr_of_eventuallyEq ?_ ?_
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [(continuous_fst.tendsto (extChartAt IB x x, e₀)).eventually hnear] with p hp
    exact triv_famEq s φ I x _ hp p.2
  · refine triv_famEq s φ I x _ ?_ e₀
    rw [extChartAt_to_inv]; exact hxT

/-- The datum given by a local frame: the obstruction directions are already surjective. -/
def frameDatum (x : B) : ThickeningDatum IB r E where
  dim := r
  V := (trivializationAt (VFC.Rn r) E x).baseSet
  isOpen_V := (trivializationAt (VFC.Rn r) E x).open_baseSet
  L q := (trivializationAt (VFC.Rn r) E x).symmₗ ℝ q
  eq_zero_of_not_mem q hq := by
    refine LinearMap.ext fun v => ?_
    exact (trivializationAt (VFC.Rn r) E x).symm_apply_of_not_mem hq v
  smooth := by
    refine (((trivializationAt (VFC.Rn r) E x).contMDiffOn_symm (IB := IB) (n := ∞)).mono
      (fun p hp => ?_)).congr (fun p hp => ?_)
    · rw [Trivialization.target_eq]; exact ⟨hp, mem_univ _⟩
    · exact (trivializationAt (VFC.Rn r) E x).mk_symm hp p.2

omit [T2Space B] [IsManifold IB ∞ B] in
lemma ext_mem_range (x : B) : extChartAt IB x x ∈ range IB := by
  rw [extChartAt_coe]; exact mem_range_self _

/-- All thickening data cover the zero set regularly. -/
theorem allData (s : ContMDiffSection IB (VFC.Rn r) ∞ E) : AllDataRegularCoverClaim s := by
  intro x hx
  have hs : s x = 0 := hx
  have hxT : x ∈ (trivializationAt (VFC.Rn r) E x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  set a : ThickeningDatum IB r E := frameDatum x with ha
  have haV : x ∈ a.V := hxT
  have hV : ∀ b ∈ ({a} : Finset (ThickeningDatum IB r E)), x ∈ (id b : ThickeningDatum IB r E).V := by
    intro b hb
    rw [Finset.mem_singleton] at hb
    subst hb
    exact haV
  have hmem : (x, (0 : Obs (famDim (id : ThickeningDatum IB r E → _)) {a})) ∈
      famSpace s id {a} := by
    refine ⟨hV, ?_⟩
    simp [famEq, hs]
  refine ⟨{a}, hmem, fun w => ?_⟩
  have key : ∀ b : ↥({a} : Finset (ThickeningDatum IB r E)),
      ∃ e : VFC.Rn (b.val).dim, ∀ t : ℝ,
        (trivializationAt (VFC.Rn r) E x ⟨x, (b.val).L x (t • e)⟩).2 = t • w := by
    rintro ⟨b, hb⟩
    rw [Finset.mem_singleton] at hb
    subst hb
    refine ⟨w, fun t => ?_⟩
    show (trivializationAt (VFC.Rn r) E x
      ⟨x, (trivializationAt (VFC.Rn r) E x).symmₗ ℝ x (t • w)⟩).2 = t • w
    show (trivializationAt (VFC.Rn r) E x
      ⟨x, (trivializationAt (VFC.Rn r) E x).symm x (t • w)⟩).2 = t • w
    rw [(trivializationAt (VFC.Rn r) E x).apply_mk_symm hxT]
  choose e he using key
  refine ⟨0, ?_, e, ?_⟩
  · refine Eventually.of_forall fun t => ?_
    simpa using ext_mem_range (IB := IB) x
  have hd := (diff_loc s id {a} x 0 hV).hasFDerivWithinAt
  set p₀ : EB × Obs (famDim (id : ThickeningDatum IB r E → _)) {a} := (extChartAt IB x x, 0)
    with hp₀
  set d : EB × Obs (famDim (id : ThickeningDatum IB r E → _)) {a} := (0, e) with hd'
  have hγ : HasDerivAt (fun t : ℝ => p₀ + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p₀
  have hmaps : MapsTo (fun t : ℝ => p₀ + t • d) univ (range IB ×ˢ univ) := by
    intro t _
    refine ⟨?_, mem_univ _⟩
    simpa [hp₀, hd'] using ext_mem_range (IB := IB) x
  have hc : HasDerivAt (localEquation s id {a} x ∘ fun t : ℝ => p₀ + t • d)
      (fderivWithin ℝ (localEquation s id {a} x) (range IB ×ˢ univ) p₀ d) 0 := by
    rw [← hasDerivWithinAt_univ]
    refine HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) ?_ hγ.hasDerivWithinAt hmaps
    have h1 : p₀ + (0 : ℝ) • d = p₀ := by simp
    rw [h1]
    exact hd
  have hval : (localEquation s id {a} x ∘ fun t : ℝ => p₀ + t • d) = fun t => t • w := by
    funext t
    have h1 : (p₀ + t • d).1 = extChartAt IB x x := by simp [hp₀, hd']
    have h2 : (p₀ + t • d).2 = t • e := by simp [hp₀, hd']
    show (trivializationAt (VFC.Rn r) E x
      ⟨(extChartAt IB x).symm (p₀ + t • d).1,
        famEq s id {a} ((extChartAt IB x).symm (p₀ + t • d).1) (p₀ + t • d).2⟩).2 = t • w
    rw [h1, h2, extChartAt_to_inv, triv_famEq s id {a} x x hxT]
    have h3 : (trivializationAt (VFC.Rn r) E x ⟨x, s x⟩).2 = 0 := by
      rw [hs]
      exact ((trivializationAt (VFC.Rn r) E x).linearEquivAt ℝ x hxT).map_zero
    rw [h3, zero_add, Fintype.sum_subsingleton _ (⟨a, Finset.mem_singleton_self a⟩ :
      ↥({a} : Finset (ThickeningDatum IB r E)))]
    exact he _ t
  have hw : HasDerivAt (localEquation s id {a} x ∘ fun t : ℝ => p₀ + t • d) w 0 := by
    rw [hval]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  exact hc.unique hw

omit [IsManifold IB ∞ B] in
/-- Reindexing does not change the regular locus. -/
theorem reindex [IsManifold IB ∞ B] (s : ContMDiffSection IB (VFC.Rn r) ∞ E) {κ : Type}
    (f : κ ↪ ι) (φ : ι → ThickeningDatum IB r E) : ReindexRegularClaim f s φ := by
  intro I z
  let R : Obs (famDim fun a => φ (f a)) I →L[ℝ] Obs (famDim φ) (I.map f) :=
    AddMonoidHom.toRealLinearMap (AddMonoidHom.mk' (reindexObs f I φ) (fun e e' => by
      funext b
      obtain ⟨a, rfl⟩ := (reindexEquiv f I).surjective b
      rw [Pi.add_apply, reindexObs_apply, reindexObs_apply, reindexObs_apply, Pi.add_apply]))
      (reindexObs f I φ).continuous
  set x := z.val.1 with hx
  set e₀ := z.val.2 with he₀
  have hV : ∀ b ∈ I.map f, x ∈ (φ b).V := (reindexSpace f I s φ z).property.1
  let P : EB × Obs (famDim fun a => φ (f a)) I →L[ℝ] EB × Obs (famDim φ) (I.map f) :=
    (ContinuousLinearMap.id ℝ EB).prodMap R
  have hG : localEquation s (fun a => φ (f a)) I x = localEquation s φ (I.map f) x ∘ P := by
    funext u
    show _ = (trivializationAt (VFC.Rn r) E x
      ⟨(extChartAt IB x).symm u.1,
        famEq s φ (I.map f) ((extChartAt IB x).symm u.1) (reindexObs f I φ u.2)⟩).2
    rw [famEq_reindex]
    rfl
  have hd := (diff_loc s φ (I.map f) x (reindexObs f I φ e₀) hV).hasFDerivWithinAt
  have hJ : jointLinearization s (fun a => φ (f a)) I (x, e₀) =
      (jointLinearization s φ (I.map f) (x, reindexObs f I φ e₀)).comp P := by
    have hc : HasFDerivWithinAt (localEquation s (fun a => φ (f a)) I x)
        ((jointLinearization s φ (I.map f) (x, reindexObs f I φ e₀)).comp P)
        (range IB ×ˢ univ) (extChartAt IB x x, e₀) := by
      rw [hG]
      refine HasFDerivWithinAt.comp (extChartAt IB x x, e₀) ?_ P.hasFDerivWithinAt
        (t := range IB ×ˢ univ) (fun u hu => ⟨hu.1, mem_univ _⟩)
      exact hd
    exact hc.fderivWithin ((IB.uniqueDiffOn.prod uniqueDiffOn_univ) _
      ⟨ext_mem_range x, mem_univ _⟩)
  constructor
  · intro h w
    obtain ⟨v, hv, e, he⟩ := h w
    refine ⟨v, hv, reindexObs f I φ e, ?_⟩
    exact (congrArg (fun L : EB × Obs (famDim fun a => φ (f a)) I →L[ℝ] VFC.Rn r => L (v, e))
      hJ).symm.trans he
  · intro h w
    obtain ⟨v, hv, e', he⟩ := h w
    refine ⟨v, hv, (reindexObs f I φ).symm e', ?_⟩
    refine (congrArg (fun L : EB × Obs (famDim fun a => φ (f a)) I →L[ℝ] VFC.Rn r =>
      L (v, (reindexObs f I φ).symm e')) hJ).trans ?_
    show jointLinearization s φ (I.map f) (x, reindexObs f I φ e₀)
      (v, reindexObs f I φ ((reindexObs f I φ).symm e')) = w
    rw [Homeomorph.apply_symm_apply]
    exact he

/-! ### The two ends of the cylinder -/

omit [T2Space B] [IsManifold IB ∞ B] [ChartedSpace HB B] in
/-- Directions tangent to an end of the cylinder have no component along `[0,1]`. -/
lemma tan_cyl (u v : EB) (τ : EuclideanSpace ℝ (Fin 1)) :
    ((v, τ) : EB × EuclideanSpace ℝ (Fin 1)) ∈
        tangentDirections (IB.prod (𝓡∂ 1)) ((u, 0) : EB × EuclideanSpace ℝ (Fin 1)) ↔
      v ∈ tangentDirections IB u ∧ τ = 0 := by
  have hr : range (IB.prod (𝓡∂ 1)) = range IB ×ˢ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} := by
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  constructor
  · intro h
    have h' : ∀ᶠ t : ℝ in 𝓝 0, u + t • v ∈ range IB ∧ 0 ≤ t * τ 0 := by
      refine h.mono fun t ht => ?_
      rw [hr] at ht
      refine ⟨ht.1, ?_⟩
      have h2 : (0 : ℝ) ≤ (0 + t • τ : EuclideanSpace ℝ (Fin 1)) 0 := ht.2
      simpa using h2
    refine ⟨h'.mono fun t ht => ht.1, ?_⟩
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h'
    have h1 := (hb (y := ε / 2) (by
      rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε)).2
    have h2 := (hb (y := -(ε / 2)) (by
      rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε)).2
    have h3 : τ 0 = 0 := by nlinarith
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simpa using h3
  · rintro ⟨hv, rfl⟩
    refine hv.mono fun t ht => ?_
    rw [hr]
    refine ⟨ht, ?_⟩
    show (0 : ℝ) ≤ (0 + t • (0 : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1)) 0
    simp

/-- The thickening of `s` and the part of the cylinder thickening over an end have the same
regular locus. -/
theorem cyl_end (s : ContMDiffSection IB (VFC.Rn r) ∞ E)
    (S : ContMDiffSection (IB.prod (𝓡∂ 1)) (VFC.Rn r) ∞ (CylBundle (E := E) IB))
    (t₀ : Set.Icc (0 : ℝ) 1) (h0 : ∀ x, S (x, t₀) = s x)
    (ht : extChartAt (𝓡∂ 1) t₀ t₀ = 0) (φ : ι → ThickeningDatum IB r E) (I : Finset ι)
    (z : ↥(famSpace s φ I))
    (w : ↥(famSpace S (fun a => cylinderDatum IB (φ a)) I))
    (hw : w.val = ((z.val.1, t₀), z.val.2)) :
    z ∈ famRegular s φ I ↔ w ∈ famRegular S (fun a => cylinderDatum IB (φ a)) I := by
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) IB) :=
    VectorBundle.pullback ℝ (cylProj IB)
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) IB) (IB.prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (IB.prod (𝓡∂ 1)) (cylProj IB)
  set x := z.val.1 with hx
  set e₀ := z.val.2 with he₀
  have hV : ∀ a ∈ I, ((x, t₀) : B × Set.Icc (0 : ℝ) 1) ∈ (cylinderDatum IB (φ a)).V :=
    fun a ha => z.property.1 a ha
  let P : EB × Obs (famDim φ) I →L[ℝ]
      (EB × EuclideanSpace ℝ (Fin 1)) × Obs (famDim fun a => cylinderDatum IB (φ a)) I :=
    (ContinuousLinearMap.inl ℝ EB (EuclideanSpace ℝ (Fin 1))).prodMap
      (ContinuousLinearMap.id ℝ (Obs (famDim φ) I))
  have hpt : extChartAt (IB.prod (𝓡∂ 1)) (x, t₀) (x, t₀) =
      ((extChartAt IB x x, 0) : EB × EuclideanSpace ℝ (Fin 1)) := by
    rw [extChartAt_prod]
    exact Prod.ext rfl ht
  have hsym : ∀ u : EB, (extChartAt (IB.prod (𝓡∂ 1)) (x, t₀)).symm
      ((u, 0) : EB × EuclideanSpace ℝ (Fin 1)) = ((extChartAt IB x).symm u, t₀) := by
    intro u
    rw [extChartAt_prod]
    refine Prod.ext rfl ?_
    show (extChartAt (𝓡∂ 1) t₀).symm 0 = t₀
    rw [← ht]
    exact (extChartAt (𝓡∂ 1) t₀).left_inv (mem_extChartAt_source t₀)
  have hG : localEquation s φ I x =
      localEquation S (fun a => cylinderDatum IB (φ a)) I (x, t₀) ∘ P := by
    funext u
    have hfe : famEq S (fun a => cylinderDatum IB (φ a)) I ((extChartAt IB x).symm u.1, t₀) u.2 =
        famEq s φ I ((extChartAt IB x).symm u.1) u.2 :=
      congrArg (fun t : E ((extChartAt IB x).symm u.1) =>
        t + ∑ a : ↥I, (φ a.val).L ((extChartAt IB x).symm u.1) (u.2 a)) (h0 _)
    have key : ∀ y : B × Set.Icc (0 : ℝ) 1, y = ((extChartAt IB x).symm u.1, t₀) →
        (trivializationAt (VFC.Rn r) (CylBundle (E := E) IB) (x, t₀)
          ⟨y, famEq S (fun a => cylinderDatum IB (φ a)) I y u.2⟩).2 =
        localEquation s φ I x u := by
      intro y hy
      subst hy
      rw [hfe]
      rfl
    exact (key _ (hsym u.1)).symm
  have hd := (diff_loc S (fun a => cylinderDatum IB (φ a)) I (x, t₀) e₀ hV).hasFDerivWithinAt
  rw [hpt] at hd
  have hJ : jointLinearization s φ I (x, e₀) =
      (fderivWithin ℝ (localEquation S (fun a => cylinderDatum IB (φ a)) I (x, t₀))
        (range (IB.prod (𝓡∂ 1)) ×ˢ univ) (P (extChartAt IB x x, e₀))).comp P := by
    have hmaps : MapsTo P (range IB ×ˢ univ) (range (IB.prod (𝓡∂ 1)) ×ˢ univ) := by
      intro u hu
      refine ⟨?_, mem_univ _⟩
      rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
      refine ⟨hu.1, ?_⟩
      show (0 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0
      simp
    have hc := HasFDerivWithinAt.comp (extChartAt IB x x, e₀)
      (show HasFDerivWithinAt (localEquation S (fun a => cylinderDatum IB (φ a)) I (x, t₀))
        (fderivWithin ℝ (localEquation S (fun a => cylinderDatum IB (φ a)) I (x, t₀))
          (range (IB.prod (𝓡∂ 1)) ×ˢ univ) (P (extChartAt IB x x, e₀)))
        (range (IB.prod (𝓡∂ 1)) ×ˢ univ) (P (extChartAt IB x x, e₀)) from
        hd.differentiableWithinAt.hasFDerivWithinAt)
      (P.hasFDerivWithinAt (s := range IB ×ˢ univ)) hmaps
    rw [← hG] at hc
    exact hc.fderivWithin ((IB.uniqueDiffOn.prod uniqueDiffOn_univ) _
      ⟨ext_mem_range x, mem_univ _⟩)
  have hJ' : ∀ (v : EB) (e : Obs (famDim φ) I),
      jointLinearization s φ I (x, e₀) (v, e) =
        jointLinearization S (fun a => cylinderDatum IB (φ a)) I ((x, t₀), e₀)
          (((v, 0) : EB × EuclideanSpace ℝ (Fin 1)), e) := by
    intro v e
    rw [hJ]
    unfold jointLinearization
    rw [hpt]
    rfl
  have hz : z.val = (x, e₀) := rfl
  constructor
  · intro h q
    obtain ⟨v, hv, e, he⟩ := h q
    rw [hz] at hv he
    rw [hw]
    refine ⟨((v, 0) : EB × EuclideanSpace ℝ (Fin 1)), ?_, e, (hJ' v e).symm.trans he⟩
    rw [hpt]
    exact (tan_cyl _ _ _).2 ⟨hv, rfl⟩
  · intro h q
    obtain ⟨⟨v, τ⟩, hv, e, he⟩ := h q
    rw [hw] at hv he
    rw [hpt] at hv
    obtain ⟨hv', rfl⟩ := (tan_cyl _ _ _).1 hv
    exact ⟨v, hv', e, (hJ' v e).trans he⟩

end Generic

/-! ### The boundary of the cylinder -/

/-- The top end `1 ∈ [0,1]`. -/
def cylTop : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩

lemma chart_bot : chartAt (EuclideanHalfSpace 1) cylBot = IccLeftChart (0 : ℝ) 1 :=
  if_pos (show (0 : ℝ) < 1 from zero_lt_one)

lemma chart_top : chartAt (EuclideanHalfSpace 1) cylTop = IccRightChart (0 : ℝ) 1 :=
  if_neg (show ¬ (1 : ℝ) < 1 from lt_irrefl 1)

lemma ext_bot : extChartAt (𝓡∂ 1) cylBot cylBot = 0 := by
  rw [extChartAt_coe, Function.comp_apply, chart_bot]
  ext i
  show (IccLeftChart (0 : ℝ) 1 cylBot).val i = 0
  simp [IccLeftChart, cylBot]

lemma ext_top : extChartAt (𝓡∂ 1) cylTop cylTop = 0 := by
  rw [extChartAt_coe, Function.comp_apply, chart_top]
  ext i
  show (IccRightChart (0 : ℝ) 1 cylTop).val i = 0
  simp [IccRightChart, cylTop]

section Boundary

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- The boundary of the cylinder over a boundaryless base consists of the two ends. -/
theorem boundary_cyl (hIB : range IB = univ) :
    baseBoundary (IB.prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) =
      {q | q.2.val = 0 ∨ q.2.val = 1} := by
  ext q
  obtain ⟨x, t⟩ := q
  constructor
  · intro hq
    by_contra hne
    have hne' : t.val ≠ 0 ∧ t.val ≠ 1 := not_or.1 hne
    have hlt : t.val < 1 := lt_of_le_of_ne t.2.2 hne'.2
    have h := hq (chartAt (ModelProd HB (EuclideanHalfSpace 1)) (x, t))
      (chart_mem_atlas _ _) (mem_chart_source _ _)
    rw [ModelWithCorners.range_prod, hIB, frontier_prod_eq, frontier_univ, Set.empty_prod,
      Set.union_empty] at h
    have h2 := h.2
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h2
    change (0 : ℝ) = ((chartAt (EuclideanHalfSpace 1) t) t).val 0 at h2
    rw [show chartAt (EuclideanHalfSpace 1) t = IccLeftChart (0 : ℝ) 1 from if_pos hlt] at h2
    simp [IccLeftChart] at h2
    exact hne'.1 (by linarith)
  · rintro (h | h)
    · have ht : t = cylBot := Subtype.ext h
      subst ht
      exact mk_cylBot_mem_baseBoundary IB x
    · have ht : t = cylTop := Subtype.ext h
      subst ht
      intro e he hx
      obtain ⟨e₁, _, e₂, h₂, rfl⟩ := he
      have h₂' : e₂ = IccLeftChart (0 : ℝ) 1 ∨ e₂ = IccRightChart (0 : ℝ) 1 := h₂
      have htop : cylTop ∈ e₂.source := hx.2
      rcases h₂' with rfl | rfl
      · exact absurd (show (cylTop : Set.Icc (0 : ℝ) 1).val < 1 from htop) (lt_irrefl (1 : ℝ))
      · rw [ModelWithCorners.range_prod, frontier_prod_eq]
        refine Or.inl ⟨subset_closure (Set.mem_range_self _), ?_⟩
        rw [frontier_range_modelWithCornersEuclideanHalfSpace]
        show (0 : ℝ) = (IccRightChart (0 : ℝ) 1 cylTop).val 0
        simp [IccRightChart, cylTop]

end Boundary

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [TopologicalSpace.MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
      VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
    haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
        (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
      ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        (cylProj 𝓘(ℝ, VFC.Rn n))
    AllDataRegularCoverClaim S ∧
    (∀ (κ ι : Type) (f : κ ↪ ι)
        (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
          (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
      ReindexRegularClaim f S φ) ∧
    (∀ (s : VFC.Sec n r E) (h0 : ∀ x, S (x, cylBot) = s x) (ι : Type)
        (φ : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E),
      CylinderRegularClaim 𝓘(ℝ, VFC.Rn n) s S h0 φ) ∧
    (∀ (s : VFC.Sec n r E), (∀ x, S (x, (⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) = s x) →
      ∀ (ι : Type) (φ : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E) (I : Finset ι)
        (z : ↥(famSpace s φ I))
        (w : ↥(famSpace S (fun a => cylinderDatum 𝓘(ℝ, VFC.Rn n) (φ a)) I)),
      w.val = ((z.val.1, (⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)), z.val.2) →
        (z ∈ famRegular s φ I ↔
          w ∈ famRegular S (fun a => cylinderDatum 𝓘(ℝ, VFC.Rn n) (φ a)) I)) ∧
    baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) =
      {q | q.2.val = 0 ∨ q.2.val = 1} := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ S
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  refine ⟨allData S, fun κ ι f φ => reindex S f φ, fun s h0 ι φ I z => ?_,
    fun s h1 ι φ I z w hw => ?_, boundary_cyl 𝓘(ℝ, VFC.Rn n) (by simp)⟩
  · exact cyl_end s S cylBot h0 ext_bot φ I z _ rfl
  · exact cyl_end s S cylTop h1 ext_top φ I z w hw

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Ends

import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover

/-!
# Normalising lifts

Pardon, arXiv:1309.2370, Appendix B.1.3; Deligne–Mumford 1969, §1, Lemma 1.4 (the Montel argument
for openness).

Given nonzero lifts over `a k → b`, the maximum of the product-chart coefficients on the inner
discs of radius `1` is finite, attained and positive, because the base component is `v ≠ 0`.
Rescaling by its inverse gives a unit witness.  The inner discs cover each fibre, and the
transition derivatives are bounded on the compact set lying over `{b} ∪ range a`, which bounds the
rescaled coefficients on the outer discs of radius `2` uniformly in `k`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

variable {g n : ℕ}

/-- A holomorphic tangent section stays holomorphic after multiplication by a constant. -/
private theorem contMDiff_smul_tangent {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : Type*} [TopologicalSpace T]
    [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ω T] {ν : M → T} {ξ : M → E}
    (h : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, E)).tangent ω
      (fun z => (⟨ν z, ξ z⟩ : TangentBundle 𝓘(ℂ, E) T))) (c : ℂ) :
    ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, E)).tangent ω
      (fun z => (⟨ν z, c • ξ z⟩ : TangentBundle 𝓘(ℂ, E) T)) := by
  intro z₀
  obtain ⟨h1, h2⟩ := (Bundle.contMDiffAt_totalSpace _ _).mp (h z₀)
  refine (Bundle.contMDiffAt_totalSpace _ _).mpr ⟨h1, ?_⟩
  set e := trivializationAt E (TangentSpace 𝓘(ℂ, E) : T → Type _) (ν z₀) with he
  have hmem : ∀ᶠ z in 𝓝 z₀, ν z ∈ e.baseSet := h1.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (ν z₀)))
  have h3 := ((c • ContinuousLinearMap.id ℂ E).contDiff.contMDiff.contMDiffAt).comp z₀ h2
  refine h3.congr_of_eventuallyEq (hmem.mono fun z hz => ?_)
  exact (e.linear ℂ hz).map_smul c (ξ z)

/-- The derivative of a holomorphic map applied to a holomorphic tangent section. -/
private theorem contMDiffAt_mfderiv_section {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {T : Type*} [TopologicalSpace T] [ChartedSpace E T]
    [IsManifold 𝓘(ℂ, E) ω T] {Ξ : M → TangentBundle 𝓘(ℂ, E) T}
    (hΞ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, E)).tangent ω Ξ)
    {φ : T → E'} {U : Set T} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E') ω φ U)
    {y : M} (hy : (Ξ y).proj ∈ U) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E') ω
      (fun y => (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') φ (Ξ y).proj (Ξ y).snd : E')) y := by
  have h1 := hφ.contMDiffOn_tangentMapWithin (m := ω) (by simp) hU.uniqueMDiffOn
  have hπ : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ, E) T → T) :=
    FiberBundle.continuous_proj _ _
  have h2 := (h1.contMDiffAt ((hU.preimage hπ).mem_nhds hy)).comp y (hΞ y)
  have h3 := ((Bundle.contMDiffAt_totalSpace _ _).mp h2).2
  refine h3.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y' in 𝓝 y, (Ξ y').proj ∈ U :=
    (hπ.comp hΞ.continuous).continuousAt.preimage_mem_nhds (hU.mem_nhds hy)
  filter_upwards [hev] with y' hy'
  show (show E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') φ (Ξ y').proj (Ξ y').snd) = _
  rw [← mfderivWithin_of_isOpen hU hy']
  simp [TangentBundle.trivializationAt_apply, tangentMapWithin, mfld_simps]

variable {F : CurveFamilyData g n} {b : F.B}

private theorem proj_normalization (a : F.B) (z : (F.geom.norm a).surface.carrier) :
    F.F.proj ((F.geom.norm a).ν z).val = a :=
  ((F.geom.norm a).ν z).2

/-- The points of the normalization lying in the disc of radius `r` of the `i`-th chart. -/
private def discSet (D : ProductCover F b) (i : D.ι) (a : F.B) (r : ℝ) :
    Set (F.geom.norm a).surface.carrier :=
  {z | ((F.geom.norm a).ν z).val ∈ (D.chart i).source ∧
    ‖(D.chart i ((F.geom.norm a).ν z).val).2‖ ≤ r}

private theorem chart_normalization (D : ProductCover F b) {i : D.ι} {a : F.B}
    {z : (F.geom.norm a).surface.carrier}
    (h : ((F.geom.norm a).ν z).val ∈ (D.chart i).source) :
    D.chart i ((F.geom.norm a).ν z).val = (chartAt (BaseModel g n) b a,
      (D.chart i ((F.geom.norm a).ν z).val).2) := by
  refine Prod.ext ?_ rfl
  rw [(D.base i _ h).2, proj_normalization]

private theorem isCompact_discSet (D : ProductCover F b) (i : D.ι) {a : F.B} (ha : a ∈ D.U) {r : ℝ}
    (hr : r < 3) : IsCompact (discSet D i a r) := by
  letI := F.geom.total_hausdorff
  let Q : Set (BaseModel g n × ℂ) := {chartAt (BaseModel g n) b a} ×ˢ closedBall 0 r
  have hQt : Q ⊆ (D.chart i).target := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    rw [mem_singleton_iff] at hu
    subst hu
    exact D.mem_target i a ha w (closedBall_subset_ball hr hw)
  have hQ : IsCompact ((D.chart i).symm '' Q) :=
    (isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((D.chart i).continuousOn_symm.mono hQt)
  have e : discSet D i a r =
      (fun z => ((F.geom.norm a).ν z).val) ⁻¹' ((D.chart i).symm '' Q) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨D.chart i ((F.geom.norm a).ν z).val, ?_, (D.chart i).left_inv h1⟩
      rw [chart_normalization D h1]
      exact ⟨rfl, mem_closedBall_zero_iff.mpr h2⟩
    · rintro ⟨p, hp, hpz'⟩
      have hpz : (D.chart i).symm p = ((F.geom.norm a).ν z).val := hpz'
      have hpt := hQt hp
      have h1 : ((F.geom.norm a).ν z).val ∈ (D.chart i).source :=
        hpz ▸ (D.chart i).map_target hpt
      refine ⟨h1, ?_⟩
      have : D.chart i ((F.geom.norm a).ν z).val = p := by
        rw [← hpz]
        exact (D.chart i).right_inv hpt
      rw [this]
      exact mem_closedBall_zero_iff.mp hp.2
  rw [e]
  exact (hQ.isClosed.preimage
    (continuous_subtype_val.comp (F.geom.norm a).continuous)).isCompact

private theorem continuousOn_coeff (D : ProductCover F b) (i : D.ι) (a : F.B) {v : BaseModel g n}
    {ξ : LiftVec F a} (hl : IsLift F a v ξ) :
    ContinuousOn (D.coeff i a ξ)
      {z | ((F.geom.norm a).ν z).val ∈ (D.chart i).source} := by
  intro z hz
  have h := contMDiffAt_mfderiv_section hl.holo (D.chart i).open_source (D.holo i) (y := z) hz
  exact h.continuousAt.continuousWithinAt

/-- The base component of a coefficient is the derivative of the base chart applied to `v`. -/
private theorem coeff_ne_zero (D : ProductCover F b) (i : D.ι) {a : F.B} (ha : a ∈ D.U)
    {v : BaseModel g n} {ξ : LiftVec F a} (hl : IsLift F a v ξ) (hv : v ≠ 0)
    {z : (F.geom.norm a).surface.carrier}
    (hz : ((F.geom.norm a).ν z).val ∈ (D.chart i).source) : D.coeff i a ξ z ≠ 0 := by
  intro h0
  apply hv
  let cb := chartAt (BaseModel g n) b
  let x : F.T := ((F.geom.norm a).ν z).val
  have hax : a ∈ cb.source := D.subset_source ha
  have hx : F.F.proj x = a := proj_normalization a z
  have hchart : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) x :=
    ((D.holo i).contMDiffAt ((D.chart i).open_source.mem_nhds hz)).mdifferentiableAt le_top
  have hproj : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj x :=
    (F.hol x).mdifferentiableAt le_top
  have hcb : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb a :=
    (contMDiffOn_chart.contMDiffAt (cb.open_source.mem_nhds hax)).mdifferentiableAt le_top
  have hcbx : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (F.F.proj x) :=
    hx.symm ▸ hcb
  have e1 : (cb ∘ F.F.proj) =ᶠ[𝓝 x]
      ((ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ) ∘ (D.chart i)) := by
    have : ∀ᶠ y in 𝓝 x, y ∈ (D.chart i).source := (D.chart i).open_source.mem_nhds hz
    exact this.mono fun y hy => ((D.base i y hy).2).symm
  have h1 := (ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ).hasMFDerivAt
    (x := D.chart i x) |>.comp x hchart.hasMFDerivAt
  have h2 := hcbx.hasMFDerivAt.comp x hproj.hasMFDerivAt
  have h4 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq e1) h2
  have h5 : (show BaseModel g n × ℂ from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) x (ξ z)).1 =
      (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb (F.F.proj x)
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj x (ξ z))) :=
    congrArg (fun L => L (ξ z)) h4
  have hcoeff : (show BaseModel g n × ℂ from
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) x (ξ z)) = 0 := h0
  have hpv : (show BaseModel g n from
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj x (ξ z)) = v := hl.proj z
  rw [hcoeff, Prod.fst_zero] at h5
  have h6 : (show BaseModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb a v) = 0 := by
    rw [h5, ← hpv, hx]
  have hsymm : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb.symm (cb a) :=
    (contMDiffOn_chart_symm.contMDiffAt
      (cb.open_target.mem_nhds (cb.map_source hax))).mdifferentiableAt le_top
  have h7 := hsymm.hasMFDerivAt.comp a hcb.hasMFDerivAt
  have e2 : (cb.symm ∘ cb) =ᶠ[𝓝 a] id := by
    have : ∀ᶠ y in 𝓝 a, y ∈ cb.source := cb.open_source.mem_nhds hax
    exact this.mono fun y hy => cb.left_inv hy
  have h8 := hasMFDerivAt_unique h7
    ((hasMFDerivAt_id (I := 𝓘(ℂ, BaseModel g n)) a).congr_of_eventuallyEq e2)
  have h9 : (show BaseModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb.symm (cb a)
        (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb a v)) = v :=
    congrArg (fun L => L v) h8
  rw [← h9]
  have h6' : (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb a v) =
      (0 : BaseModel g n) := h6
  rw [h6']
  exact map_zero _

private theorem isOpen_transition (D : ProductCover F b) (i j : D.ι) :
    IsOpen ((D.chart j).target ∩ (D.chart j).symm ⁻¹' (D.chart i).source) :=
  (D.chart j).isOpen_inter_preimage_symm (D.chart i).open_source

private theorem contDiffOn_transition (D : ProductCover F b) (i j : D.ι) :
    ContDiffOn ℂ ω (fun p => D.chart i ((D.chart j).symm p))
      ((D.chart j).target ∩ (D.chart j).symm ⁻¹' (D.chart i).source) :=
  (ContMDiffOn.comp (D.holo i) ((D.holo_symm j).mono inter_subset_left)
    inter_subset_right).contDiffOn

private theorem coeff_transition (D : ProductCover F b) (i j : D.ι) (a : F.B) (ξ : LiftVec F a)
    {z : (F.geom.norm a).surface.carrier}
    (hi : ((F.geom.norm a).ν z).val ∈ (D.chart i).source)
    (hj : ((F.geom.norm a).ν z).val ∈ (D.chart j).source) :
    D.coeff i a ξ z = fderiv ℂ (fun p => D.chart i ((D.chart j).symm p))
      (D.chart j ((F.geom.norm a).ν z).val) (D.coeff j a ξ z) := by
  let x : F.T := ((F.geom.norm a).ν z).val
  have hp : D.chart j x ∈ (D.chart j).target ∩ (D.chart j).symm ⁻¹' (D.chart i).source := by
    refine ⟨(D.chart j).map_source hj, ?_⟩
    show (D.chart j).symm (D.chart j x) ∈ (D.chart i).source
    rw [(D.chart j).left_inv hj]
    exact hi
  have hτ : DifferentiableAt ℂ (fun p => D.chart i ((D.chart j).symm p)) (D.chart j x) :=
    ((contDiffOn_transition D i j).contDiffAt
      ((isOpen_transition D i j).mem_nhds hp)).differentiableAt le_top
  have hcj : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart j) x :=
    ((D.holo j).contMDiffAt ((D.chart j).open_source.mem_nhds hj)).mdifferentiableAt le_top
  have e : (D.chart i) =ᶠ[𝓝 x]
      ((fun p => D.chart i ((D.chart j).symm p)) ∘ (D.chart j)) := by
    have : ∀ᶠ y in 𝓝 x, y ∈ (D.chart j).source := (D.chart j).open_source.mem_nhds hj
    refine this.mono fun y hy => ?_
    show D.chart i y = D.chart i ((D.chart j).symm (D.chart j y))
    rw [(D.chart j).left_inv hy]
  have h1 := (hτ.hasFDerivAt.hasMFDerivAt).comp x hcj.hasMFDerivAt
  have h2 := (h1.congr_of_eventuallyEq e).mfderiv
  exact congrArg (fun L => L (ξ z)) h2

/-- Rescaled lifts have a uniform bound on the outer discs and a unit witness on the inner
discs. -/
theorem normalize_lifts :
  ∀ (g n : ℕ) (hg : stableRange g n) (F : CurveFamilyData g n)
    (hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B) (D : ProductCover F b)
    (a : ℕ → F.B), (∀ k, a k ∈ D.U) → Tendsto a atTop (𝓝 b) →
    (∀ k, ∃ (v : BaseModel g n) (ξ : LiftVec F (a k)), v ≠ 0 ∧ IsLift F (a k) v ξ) →
    ∃ (M : ℝ) (v : ℕ → BaseModel g n) (ξ : ∀ k, LiftVec F (a k)),
      0 < M ∧ ∀ k, IsLift F (a k) (v k) (ξ k) ∧ Bound D (a k) (ξ k) M ∧
        UnitWitness D (a k) (ξ k) := by
  intro g n _ F _ b D a haU hlim hlift
  classical
  haveI := Fintype.ofFinite D.ι
  letI := F.geom.total_hausdorff
  choose v ξ hv hl using hlift
  have hmax : ∀ k, ∃ m : ℝ, 0 < m ∧
      (∀ i z, z ∈ discSet D i (a k) 1 → ‖D.coeff i (a k) (ξ k) z‖ ≤ m) ∧
      ∃ i z, z ∈ discSet D i (a k) 1 ∧ ‖D.coeff i (a k) (ξ k) z‖ = m := by
    intro k
    let S : Set ℝ := ⋃ i, (fun z => ‖D.coeff i (a k) (ξ k) z‖) '' discSet D i (a k) 1
    have hS : IsCompact S := isCompact_iUnion fun i =>
      (isCompact_discSet D i (haU k) (by norm_num)).image_of_continuousOn
        ((continuousOn_coeff D i (a k) (hl k)).mono fun z hz => hz.1).norm
    obtain ⟨z₀⟩ : Nonempty (F.geom.norm (a k)).surface.carrier :=
      (F.geom.norm (a k)).surface.nonempty
    obtain ⟨i₀, hi₀, hlt⟩ := D.cover ((F.geom.norm (a k)).ν z₀).val
      (by rw [proj_normalization]; exact haU k)
    have hne : S.Nonempty := ⟨_, mem_iUnion.mpr ⟨i₀, z₀, ⟨hi₀, hlt.le⟩, rfl⟩⟩
    obtain ⟨m, hmS, hm⟩ := hS.exists_isGreatest hne
    obtain ⟨i, z, hz, hzm⟩ := mem_iUnion.mp hmS
    refine ⟨m, ?_, fun i z hz => hm (mem_iUnion.mpr ⟨i, z, hz, rfl⟩), i, z, hz, hzm⟩
    rw [← hzm]
    exact norm_pos_iff.mpr (coeff_ne_zero D i (haU k) (hl k) (hv k) hz.1)
  choose m hm0 hmle hmeq using hmax
  -- uniform bound of the transition derivatives over `{b} ∪ range a`
  let cb := chartAt (BaseModel g n) b
  let K : Set F.B := insert b (range a)
  have hK : IsCompact K := hlim.isCompact_insert_range
  have hKU : K ⊆ D.U := insert_subset D.mem (range_subset_iff.mpr haU)
  have hcbK : IsCompact (cb '' K) :=
    hK.image_of_continuousOn (cb.continuousOn.mono (hKU.trans D.subset_source))
  have hQt : ∀ i, (cb '' K) ×ˢ closedBall (0 : ℂ) 2 ⊆ (D.chart i).target := by
    rintro i ⟨u, w⟩ ⟨⟨a', ha', rfl⟩, hw⟩
    exact D.mem_target i a' (hKU ha') w (closedBall_subset_ball (by norm_num) hw)
  have hsubQ : ∀ (r : ℝ), r ≤ 2 → (cb '' K) ×ˢ closedBall (0 : ℂ) r ⊆
      (cb '' K) ×ˢ closedBall (0 : ℂ) 2 :=
    fun r hr => prod_mono Subset.rfl (closedBall_subset_closedBall hr)
  have hQ : ∀ i (r : ℝ), r ≤ 2 →
      IsCompact ((D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) r)) := fun i r hr =>
    (hcbK.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((D.chart i).continuousOn_symm.mono ((hsubQ r hr).trans (hQt i)))
  have hbound : ∀ i j, ∃ B : ℝ, ∀ x ∈
      (D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 2) ∩
      (D.chart j).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 1),
      ‖fderiv ℂ (fun p => D.chart i ((D.chart j).symm p)) (D.chart j x)‖ ≤ B := by
    intro i j
    have hC := (hQ i 2 le_rfl).inter (hQ j 1 one_le_two)
    have hsub : (D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 2) ∩
        (D.chart j).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 1) ⊆
        (D.chart i).source ∩ (D.chart j).source := by
      rintro x ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
      refine ⟨(D.chart i).map_target (hQt i hp), ?_⟩
      rw [← hqp]
      exact (D.chart j).map_target (hQt j (hsubQ 1 one_le_two hq))
    have hcont : ContinuousOn
        (fun x => fderiv ℂ (fun p => D.chart i ((D.chart j).symm p)) (D.chart j x))
        ((D.chart i).source ∩ (D.chart j).source) := by
      have hf := (contDiffOn_transition D i j).continuousOn_fderiv_of_isOpen
        (isOpen_transition D i j) le_top
      refine hf.comp ((D.chart j).continuousOn.mono inter_subset_right) fun x hx => ?_
      refine ⟨(D.chart j).map_source hx.2, ?_⟩
      show (D.chart j).symm (D.chart j x) ∈ (D.chart i).source
      rw [(D.chart j).left_inv hx.2]
      exact hx.1
    exact hC.exists_bound_of_continuousOn (hcont.mono hsub)
  choose B hB using hbound
  let M : ℝ := 1 + ∑ i, ∑ j, |B i j|
  have hsum : (0 : ℝ) ≤ ∑ i, ∑ j, |B i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM0 : 0 < M := by
    show (0 : ℝ) < 1 + ∑ i, ∑ j, |B i j|
    linarith
  have hM : ∀ i j, B i j ≤ M := by
    intro i j
    have h1 : |B i j| ≤ ∑ j, |B i j| :=
      Finset.single_le_sum (f := fun j => |B i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j, |B i j|) ≤ ∑ i, ∑ j, |B i j| :=
      Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := le_abs_self (B i j)
    show B i j ≤ 1 + ∑ i, ∑ j, |B i j|
    linarith
  refine ⟨M, fun k => ((m k)⁻¹ : ℂ) • v k, fun k => ((m k)⁻¹ : ℂ) • ξ k, hM0, fun k => ?_⟩
  have hnorm : ‖((m k)⁻¹ : ℂ)‖ = (m k)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hm0 k).le]
  have hsc : ∀ i z, D.coeff i (a k) (((m k)⁻¹ : ℂ) • ξ k) z =
      ((m k)⁻¹ : ℂ) • D.coeff i (a k) (ξ k) z := fun i z =>
    map_smul (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i)
      ((F.geom.norm (a k)).ν z).val) ((m k)⁻¹ : ℂ) (ξ k z)
  have hone : ∀ i z, z ∈ discSet D i (a k) 1 →
      ‖D.coeff i (a k) (((m k)⁻¹ : ℂ) • ξ k) z‖ ≤ 1 := by
    intro i z hz
    rw [hsc, norm_smul, hnorm, inv_mul_le_iff₀ (hm0 k), mul_one]
    exact hmle k i z hz
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨contMDiff_smul_tangent (hl k).holo _, fun z z' h => ?_, fun z => ?_,
      fun i z h => ?_⟩
    · show ((m k)⁻¹ : ℂ) • ξ k z = ((m k)⁻¹ : ℂ) • ξ k z'
      rw [(hl k).compat z z' h]
    · exact (map_smul (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm (a k)).ν z).val) ((m k)⁻¹ : ℂ) (ξ k z)).trans
        (congrArg (fun u : BaseModel g n => ((m k)⁻¹ : ℂ) • u) ((hl k).proj z))
    · exact (congrArg (fun u : TotalModel g n => ((m k)⁻¹ : ℂ) • u) ((hl k).marks i z h)).trans
        (map_smul (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) (a k))
          ((m k)⁻¹ : ℂ) (v k)).symm
  · intro i z hz hz2
    let x : F.T := ((F.geom.norm (a k)).ν z).val
    obtain ⟨j, hj, hlt⟩ := D.cover x (by
      show F.F.proj ((F.geom.norm (a k)).ν z).val ∈ D.U
      rw [proj_normalization]
      exact haU k)
    have hmemK : cb (a k) ∈ cb '' K := ⟨a k, mem_insert_of_mem _ ⟨k, rfl⟩, rfl⟩
    have hin : ∀ (i : D.ι) (r : ℝ), x ∈ (D.chart i).source → ‖(D.chart i x).2‖ ≤ r →
        x ∈ (D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) r) := by
      intro i r h1 h2
      refine ⟨D.chart i x, ?_, (D.chart i).left_inv h1⟩
      rw [chart_normalization D h1]
      exact ⟨hmemK, mem_closedBall_zero_iff.mpr h2⟩
    rw [coeff_transition D i j (a k) _ hz hj]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul ((hB i j x ⟨hin i 2 hz hz2, hin j 1 hj hlt.le⟩).trans (hM i j))
      (hone j z ⟨hj, hlt.le⟩) (norm_nonneg _) hM0.le).trans (le_of_eq (mul_one M))
  · obtain ⟨i, z, hz, hzm⟩ := hmeq k
    refine ⟨i, z, hz.1, hz.2, ?_⟩
    rw [hsc, norm_smul, hnorm, hzm, inv_mul_cancel₀ (hm0 k).ne']

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

end

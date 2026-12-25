import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Cover
import Mathlib

/-!
# Normalising lifts over fibres tending to a nodal fibre

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.

Given nonzero lifts over `a k → b`, take the maximum of the chart coefficients on the inner discs
of the product charts and on the outer part of the node charts, and rescale by it.  The
coefficients are holomorphic on the normalization, so by the maximum principle their size on the
neck `‖x‖, ‖y‖ < 1` is at most their size on the outer part: a whole component of the
normalization cannot stay inside a neck, since the normalization is an immersion.  Transition
derivatives over a compact set then bound the outer discs of the product charts.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

variable {g n : ℕ}

/-- A holomorphic tangent section stays holomorphic after multiplication by a constant. -/
private theorem nl_smul_tangent {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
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
private theorem nl_mfderiv_section {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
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

/-- A holomorphic function with a local maximum of the norm is locally constant. -/
private theorem nl_eq_of_max {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] {X : M → ℂ} {w : M}
    (hd : ∀ᶠ u in 𝓝 w, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) X u) (hmax : IsLocalMax (norm ∘ X) w) :
    ∀ᶠ u in 𝓝 w, X u = X w := by
  have h2 : ‖X w + X w‖ = 2 * ‖X w‖ := by
    rw [← two_mul, norm_mul]
    norm_num
  have hd' : ∀ᶠ u in 𝓝 w, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u => X u + X w) u := by
    filter_upwards [hd] with u hu
    exact hu.add mdifferentiableAt_const
  have hm' : IsLocalMax (norm ∘ fun u => X u + X w) w := by
    filter_upwards [hmax] with u hu
    have hu' : ‖X u‖ ≤ ‖X w‖ := hu
    show ‖X u + X w‖ ≤ ‖X w + X w‖
    rw [h2]
    exact (norm_add_le _ _).trans (by linarith)
  filter_upwards [Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hd' hm', hmax]
    with u h1 hu
  have hu' : ‖X u‖ ≤ ‖X w‖ := hu
  have h1' : ‖X u + X w‖ = 2 * ‖X w‖ := h1.trans h2
  have h3 : ‖X u‖ = ‖X w‖ := by
    have := norm_add_le (X u) (X w)
    rw [h1'] at this
    linarith
  refine eq_of_norm_eq_of_norm_add_eq h3 ?_
  rw [h1', h3, two_mul]

variable {F : CurveFamilyData g n} {b : F.B}

/-- The point of the total space under a point of the normalization. -/
private abbrev npt (F : CurveFamilyData g n) (a : F.B) (z : (F.geom.norm a).surface.carrier) :
    F.T :=
  ((F.geom.norm a).ν z).val

private theorem proj_npt (a : F.B) (z : (F.geom.norm a).surface.carrier) :
    F.F.proj (npt F a z) = a :=
  ((F.geom.norm a).ν z).2

private theorem npt_holo (a : F.B) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (npt F a) :=
  F.holNorm a

/-! ## Coefficients in a chart of the total space -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A lift read in a chart. -/
private def lc (φ : PartialHomeomorph F.T E) (a : F.B) (ξ : LiftVec F a)
    (z : (F.geom.norm a).surface.carrier) : E :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) φ (npt F a z) (ξ z)

private theorem chart_md (φ : PartialHomeomorph F.T E)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω φ φ.source)
    (h2 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) ω φ.symm φ.target) :
    φ.MDifferentiable 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) :=
  ⟨h1.mdifferentiableOn le_top, h2.mdifferentiableOn le_top⟩

private theorem lc_smul (φ : PartialHomeomorph F.T E) (a : F.B) (ξ : LiftVec F a) (c : ℂ)
    (z : (F.geom.norm a).surface.carrier) : lc φ a (c • ξ) z = c • lc φ a ξ z :=
  map_smul (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) φ (npt F a z)) c (ξ z)

private theorem lc_ne_zero (φ : PartialHomeomorph F.T E)
    (hmd : φ.MDifferentiable 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E)) {a : F.B} {v : BaseModel g n}
    {ξ : LiftVec F a} (hl : IsLift F a v ξ) (hv : v ≠ 0) {z : (F.geom.norm a).surface.carrier}
    (hz : npt F a z ∈ φ.source) : lc φ a ξ z ≠ 0 := by
  intro h0
  apply hv
  have hinj := hmd.mfderiv_injective hz
  have h1 : ξ z = (0 : TotalModel g n) := by
    refine hinj (?_ : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) φ (npt F a z) (ξ z) =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) φ (npt F a z) (0 : TotalModel g n))
    exact h0.trans (map_zero _).symm
  have h2 := hl.proj z
  rw [h1] at h2
  exact h2.symm.trans (map_zero _)

private theorem lc_holo (φ : PartialHomeomorph F.T E)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω φ φ.source) {a : F.B} {v : BaseModel g n}
    {ξ : LiftVec F a} (hl : IsLift F a v ξ) {z : (F.geom.norm a).surface.carrier}
    (hz : npt F a z ∈ φ.source) : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (lc φ a ξ) z :=
  nl_mfderiv_section hl.holo φ.open_source h1 (y := z) hz

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

private theorem trans_open (φ : PartialHomeomorph F.T E) (ψ : PartialHomeomorph F.T E') :
    IsOpen (ψ.target ∩ ψ.symm ⁻¹' φ.source) :=
  ψ.isOpen_inter_preimage_symm φ.open_source

private theorem trans_smooth (φ : PartialHomeomorph F.T E) (ψ : PartialHomeomorph F.T E')
    (hφ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω φ φ.source)
    (hψ : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, TotalModel g n) ω ψ.symm ψ.target) :
    ContDiffOn ℂ ω (fun p => φ (ψ.symm p)) (ψ.target ∩ ψ.symm ⁻¹' φ.source) :=
  (ContMDiffOn.comp hφ (hψ.mono inter_subset_left) inter_subset_right).contDiffOn

private theorem lc_trans (φ : PartialHomeomorph F.T E) (ψ : PartialHomeomorph F.T E')
    (hφ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω φ φ.source)
    (hψ1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E') ω ψ ψ.source)
    (hψ2 : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, TotalModel g n) ω ψ.symm ψ.target)
    (a : F.B) (ξ : LiftVec F a) {z : (F.geom.norm a).surface.carrier}
    (hi : npt F a z ∈ φ.source) (hj : npt F a z ∈ ψ.source) :
    lc φ a ξ z = fderiv ℂ (fun p => φ (ψ.symm p)) (ψ (npt F a z)) (lc ψ a ξ z) := by
  set x : F.T := npt F a z with hx
  have hp : ψ x ∈ ψ.target ∩ ψ.symm ⁻¹' φ.source := by
    refine ⟨ψ.map_source hj, ?_⟩
    show ψ.symm (ψ x) ∈ φ.source
    rw [ψ.left_inv hj]
    exact hi
  have hτ : DifferentiableAt ℂ (fun p => φ (ψ.symm p)) (ψ x) :=
    ((trans_smooth φ ψ hφ hψ2).contDiffAt ((trans_open φ ψ).mem_nhds hp)).differentiableAt le_top
  have hcj : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E') ψ x :=
    (hψ1.contMDiffAt (ψ.open_source.mem_nhds hj)).mdifferentiableAt le_top
  have e : φ =ᶠ[𝓝 x] ((fun p => φ (ψ.symm p)) ∘ ψ) := by
    have : ∀ᶠ y in 𝓝 x, y ∈ ψ.source := ψ.open_source.mem_nhds hj
    refine this.mono fun y hy => ?_
    show φ y = φ (ψ.symm (ψ y))
    rw [ψ.left_inv hy]
  have h1 := (hτ.hasFDerivAt.hasMFDerivAt).comp x hcj.hasMFDerivAt
  have h2 := (h1.congr_of_eventuallyEq e).mfderiv
  exact congrArg (fun L => L (ξ z)) h2

private theorem trans_bound (φ : PartialHomeomorph F.T E) (ψ : PartialHomeomorph F.T E')
    (hφ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω φ φ.source)
    (hψ2 : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, TotalModel g n) ω ψ.symm ψ.target)
    {C : Set F.T} (hC : IsCompact C) (hsub : C ⊆ φ.source ∩ ψ.source) :
    ∃ B : ℝ, ∀ x ∈ C, ‖fderiv ℂ (fun p => φ (ψ.symm p)) (ψ x)‖ ≤ B := by
  have hcont : ContinuousOn (fun x => fderiv ℂ (fun p => φ (ψ.symm p)) (ψ x))
      (φ.source ∩ ψ.source) := by
    have hf := (trans_smooth φ ψ hφ hψ2).continuousOn_fderiv_of_isOpen (trans_open φ ψ) le_top
    refine hf.comp (ψ.continuousOn.mono inter_subset_right) fun x hx => ?_
    refine ⟨ψ.map_source hx.2, ?_⟩
    show ψ.symm (ψ x) ∈ φ.source
    rw [ψ.left_inv hx.2]
    exact hx.1
  exact hC.exists_bound_of_continuousOn (hcont.mono hsub)

end Chart

/-! ## Node charts -/

/-- Points of the normalization in the polydisc of radius `r` of a node chart. -/
private def nset {U : Set F.B} (N : NodeChart F b U) (a : F.B) (r : ℝ) :
    Set (F.geom.norm a).surface.carrier :=
  {z | npt F a z ∈ N.a.source ∧ ‖(N.a (npt F a z)).1‖ ≤ r ∧ ‖(N.a (npt F a z)).2.1‖ ≤ r}

/-- The part of the node chart away from the neck. -/
private def oset {U : Set F.B} (N : NodeChart F b U) (a : F.B) :
    Set (F.geom.norm a).surface.carrier :=
  {z | z ∈ nset N a 2 ∧ (1 ≤ ‖(N.a (npt F a z)).1‖ ∨ 1 ≤ ‖(N.a (npt F a z)).2.1‖)}

private theorem snd_small {U : Set F.B} (N : NodeChart F b U) {a : F.B} (ha : a ∈ U)
    {z : (F.geom.norm a).surface.carrier} (hz : npt F a z ∈ N.a.source) :
    ‖(N.a (npt F a z)).2.2‖ < 1 := by
  have h := (N.base _ hz).2
  rw [proj_npt] at h
  have h2 : (N.β a).2 = (N.a (npt F a z)).2.2 := by rw [h]
  rw [← h2]
  exact (N.base_small a ha).2

private theorem polydisc_target {U : Set F.B} (N : NodeChart F b U) {r : ℝ} (hr : r < 3) :
    closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r ×ˢ closedBall (0 : Fin N.k → ℂ) 1 ⊆
      N.a.target := by
  rintro ⟨x, y, s⟩ ⟨hx, hy, hs⟩
  rw [mem_closedBall_zero_iff] at hx hy hs
  exact N.mem_target _ (lt_of_le_of_lt hx hr) (lt_of_le_of_lt hy hr)
    (lt_of_le_of_lt hs (by norm_num))

private theorem polydisc_compact {U : Set F.B} (N : NodeChart F b U) {r : ℝ} (hr : r < 3) :
    IsCompact (N.a.symm ''
      (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r ×ˢ closedBall (0 : Fin N.k → ℂ) 1)) :=
  ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image_of_continuousOn
    (N.a.continuousOn_symm.mono (polydisc_target N hr))

private theorem mem_polydisc {U : Set F.B} (N : NodeChart F b U) {a : F.B} (ha : a ∈ U)
    {r : ℝ} {z : (F.geom.norm a).surface.carrier} (hz : z ∈ nset N a r) :
    npt F a z ∈ N.a.symm ''
      (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r ×ˢ closedBall (0 : Fin N.k → ℂ) 1) := by
  obtain ⟨h1, h2, h3⟩ := hz
  exact ⟨N.a (npt F a z), ⟨mem_closedBall_zero_iff.2 h2, mem_closedBall_zero_iff.2 h3,
    mem_closedBall_zero_iff.2 (snd_small N ha h1).le⟩, N.a.left_inv h1⟩

private theorem isCompact_nset {U : Set F.B} (N : NodeChart F b U) {a : F.B} (ha : a ∈ U)
    {r : ℝ} (hr : r < 3) : IsCompact (nset N a r) := by
  letI := F.geom.total_hausdorff
  have e : nset N a r = npt F a ⁻¹' (N.a.symm ''
      (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r ×ˢ closedBall (0 : Fin N.k → ℂ) 1)) := by
    ext z
    constructor
    · exact fun hz => mem_polydisc N ha hz
    · rintro ⟨p, hp, hpz⟩
      have hpt := polydisc_target N hr hp
      have h1 : npt F a z ∈ N.a.source := hpz ▸ N.a.map_target hpt
      have h2 : N.a (npt F a z) = p := by
        rw [← hpz]
        exact N.a.right_inv hpt
      obtain ⟨hx, hy, _⟩ := hp
      refine ⟨h1, ?_, ?_⟩
      · rw [h2]; exact mem_closedBall_zero_iff.1 hx
      · rw [h2]; exact mem_closedBall_zero_iff.1 hy
  rw [e]
  exact ((polydisc_compact N hr).isClosed.preimage (npt_holo a).continuous).isCompact

private theorem holo_x {U : Set F.B} (N : NodeChart F b U) (a : F.B)
    {w : (F.geom.norm a).surface.carrier} (hw : npt F a w ∈ N.a.source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => (N.a (npt F a w)).1) w := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) ω (fun w => N.a (npt F a w)) w :=
    (N.holo.contMDiffAt (N.a.open_source.mem_nhds hw)).comp w (npt_holo a w)
  have h2 : ContDiff ℂ ω (fun p : ℂ × ℂ × (Fin N.k → ℂ) => p.1) := contDiff_fst
  exact h2.contMDiff.contMDiffAt.comp w h1

private theorem holo_y {U : Set F.B} (N : NodeChart F b U) (a : F.B)
    {w : (F.geom.norm a).surface.carrier} (hw : npt F a w ∈ N.a.source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => (N.a (npt F a w)).2.1) w := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) ω (fun w => N.a (npt F a w)) w :=
    (N.holo.contMDiffAt (N.a.open_source.mem_nhds hw)).comp w (npt_holo a w)
  have h2 : ContDiff ℂ ω (fun p : ℂ × ℂ × (Fin N.k → ℂ) => p.2.1) := contDiff_fst.comp contDiff_snd
  exact h2.contMDiff.contMDiffAt.comp w h1

private theorem isOpen_neck {U : Set F.B} (N : NodeChart F b U) (a : F.B) :
    IsOpen {w : (F.geom.norm a).surface.carrier | npt F a w ∈ N.a.source ∧
      ‖(N.a (npt F a w)).1‖ < 1 ∧ ‖(N.a (npt F a w)).2.1‖ < 1} := by
  have hWo : IsOpen (npt F a ⁻¹' N.a.source) := N.a.open_source.preimage (npt_holo a).continuous
  have hXc : ContinuousOn (fun w => (N.a (npt F a w)).1) (npt F a ⁻¹' N.a.source) :=
    fun w hw => (holo_x N a hw).continuousAt.continuousWithinAt
  have hYc : ContinuousOn (fun w => (N.a (npt F a w)).2.1) (npt F a ⁻¹' N.a.source) :=
    fun w hw => (holo_y N a hw).continuousAt.continuousWithinAt
  exact (hXc.norm.prod hYc.norm).isOpen_inter_preimage hWo
    ((isOpen_Iio (a := (1 : ℝ))).prod (isOpen_Iio (a := (1 : ℝ))))

private theorem isCompact_oset {U : Set F.B} (N : NodeChart F b U) {a : F.B} (ha : a ∈ U) :
    IsCompact (oset N a) := by
  have e : oset N a = nset N a 2 \ {w : (F.geom.norm a).surface.carrier |
      npt F a w ∈ N.a.source ∧ ‖(N.a (npt F a w)).1‖ < 1 ∧ ‖(N.a (npt F a w)).2.1‖ < 1} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      rcases h2 with h2 | h2
      · exact absurd h.2.1 (not_lt.2 h2)
      · exact absurd h.2.2 (not_lt.2 h2)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h
      rw [not_or, not_le, not_le] at h
      exact h2 ⟨h1.1, h.1, h.2⟩
  rw [e]
  exact (isCompact_nset N ha (by norm_num)).diff (isOpen_neck N a)

/-- Maximum principle on the neck: a coefficient at a point of the neck is bounded by its value
at some point away from the neck. -/
private theorem neck_max {U : Set F.B} (N : NodeChart F b U) {a : F.B} (ha : a ∈ U)
    {v : BaseModel g n} {ξ : LiftVec F a} (hl : IsLift F a v ξ)
    {z : (F.geom.norm a).surface.carrier} (hz : z ∈ nset N a 1) :
    ∃ w ∈ oset N a, ‖lc N.a a ξ z‖ ≤ ‖lc N.a a ξ w‖ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨W, hW⟩ : ∃ s : Set (F.geom.norm a).surface.carrier, s = npt F a ⁻¹' N.a.source :=
    ⟨_, rfl⟩
  have hWo : IsOpen W := hW ▸ N.a.open_source.preimage (npt_holo a).continuous
  obtain ⟨f, hf⟩ : ∃ f : (F.geom.norm a).surface.carrier → ℂ × ℂ × (Fin N.k → ℂ),
      f = lc N.a a ξ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (F.geom.norm a).surface.carrier → ℂ,
      X = fun w => (N.a (npt F a w)).1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (F.geom.norm a).surface.carrier → ℂ,
      Y = fun w => (N.a (npt F a w)).2.1 := ⟨_, rfl⟩
  have hfh : ∀ w ∈ W, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) ω f w := by
    intro w hw
    rw [hf]
    rw [hW] at hw
    exact lc_holo N.a N.holo hl hw
  have hXh : ∀ w ∈ W, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X w := by
    intro w hw
    rw [hX]
    rw [hW] at hw
    exact holo_x N a hw
  have hYh : ∀ w ∈ W, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Y w := by
    intro w hw
    rw [hY]
    rw [hW] at hw
    exact holo_y N a hw
  have hfc : ContinuousOn f W := fun w hw => (hfh w hw).continuousAt.continuousWithinAt
  have hXc : ContinuousOn X W := fun w hw => (hXh w hw).continuousAt.continuousWithinAt
  have hYc : ContinuousOn Y W := fun w hw => (hYh w hw).continuousAt.continuousWithinAt
  obtain ⟨Z, hZ⟩ : ∃ s : Set (F.geom.norm a).surface.carrier, s = {w | npt F a w ∈ N.a.source ∧
      ‖(N.a (npt F a w)).1‖ < 1 ∧ ‖(N.a (npt F a w)).2.1‖ < 1} := ⟨_, rfl⟩
  have hZo : IsOpen Z := hZ ▸ isOpen_neck N a
  have hKW : nset N a 1 ⊆ W := fun w hw => by
    rw [hW]; exact hw.1
  have hZK : Z ⊆ nset N a 1 := by
    intro w hw
    rw [hZ] at hw
    exact ⟨hw.1, hw.2.1.le, hw.2.2.le⟩
  have hfr : ∀ w ∈ nset N a 1, w ∉ Z → ‖f w‖ < ‖f z‖ := by
    intro w hw hwZ
    rw [hf]
    refine hcon w ⟨⟨hw.1, hw.2.1.trans one_le_two, hw.2.2.trans one_le_two⟩, ?_⟩
    by_contra h
    rw [not_or, not_le, not_le] at h
    apply hwZ
    rw [hZ]
    exact ⟨hw.1, h.1, h.2⟩
  have hKc : IsCompact (nset N a 1) := isCompact_nset N ha (by norm_num)
  obtain ⟨z₁, hz₁, hmax⟩ := hKc.exists_isMaxOn ⟨z, hz⟩ (hfc.mono hKW).norm
  have hz₁z : ‖f z‖ ≤ ‖f z₁‖ := hmax hz
  obtain ⟨S, hS⟩ : ∃ s : Set (F.geom.norm a).surface.carrier,
      s = nset N a 1 ∩ (fun w => ‖f w‖) ⁻¹' {‖f z₁‖} := ⟨_, rfl⟩
  have hSK : S ⊆ nset N a 1 := hS ▸ inter_subset_left
  have hSval : ∀ w ∈ S, ‖f w‖ = ‖f z₁‖ := fun w hw => by
    rw [hS] at hw; exact hw.2
  have hSZ : S ⊆ Z := fun w hw => by
    by_contra hwZ
    exact absurd (hfr w (hSK hw) hwZ) (not_lt.2 (hz₁z.trans (hSval w hw).ge))
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hwZ := hSZ hw
    have hloc : IsLocalMax (norm ∘ f) w := by
      filter_upwards [hZo.mem_nhds hwZ] with u hu
      show ‖f u‖ ≤ ‖f w‖
      rw [hSval w hw]
      exact hmax (hZK hu)
    have hd : ∀ᶠ u in 𝓝 w, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) f u := by
      filter_upwards [hWo.mem_nhds (hKW (hSK hw))] with u hu
      exact (hfh u hu).mdifferentiableAt le_top
    filter_upwards [Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hd hloc,
      hZo.mem_nhds hwZ] with u h1 h2
    rw [hS]
    exact ⟨hZK h2, h1.trans (hSval w hw)⟩
  have hScl : IsCompact S := by
    refine hKc.of_isClosed_subset ?_ hSK
    rw [hS]
    exact (hfc.mono hKW).norm.preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton
  have hz₁S : z₁ ∈ S := by
    rw [hS]; exact ⟨hz₁, rfl⟩
  -- maximise `‖x‖`, then `‖y‖`, on the clopen set `S`
  have hSW : S ⊆ W := hSK.trans hKW
  obtain ⟨z₂, hz₂, hmaxX⟩ := hScl.exists_isMaxOn ⟨z₁, hz₁S⟩ (hXc.mono hSW).norm
  obtain ⟨T, hT⟩ : ∃ s : Set (F.geom.norm a).surface.carrier,
      s = S ∩ (fun w => ‖X w‖) ⁻¹' {‖X z₂‖} := ⟨_, rfl⟩
  have hTS : T ⊆ S := hT ▸ inter_subset_left
  have hXT : ∀ w ∈ T, ∀ᶠ u in 𝓝 w, X u = X w ∧ u ∈ S := by
    intro w hw
    have hwS := hTS hw
    have hwv : ‖X w‖ = ‖X z₂‖ := by
      rw [hT] at hw; exact hw.2
    have hm : IsLocalMax (norm ∘ X) w := by
      filter_upwards [hSo.mem_nhds hwS] with u hu
      show ‖X u‖ ≤ ‖X w‖
      rw [hwv]
      exact hmaxX hu
    have hd : ∀ᶠ u in 𝓝 w, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) X u := by
      filter_upwards [hWo.mem_nhds (hSW hwS)] with u hu
      exact (hXh u hu).mdifferentiableAt le_top
    filter_upwards [nl_eq_of_max hd hm, hSo.mem_nhds hwS] with u h1 h2
    exact ⟨h1, h2⟩
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hwv : ‖X w‖ = ‖X z₂‖ := by
      rw [hT] at hw; exact hw.2
    filter_upwards [hXT w hw] with u hu
    rw [hT]
    refine ⟨hu.2, ?_⟩
    show ‖X u‖ = ‖X z₂‖
    rw [hu.1, hwv]
  have hTc : IsCompact T := by
    refine hScl.of_isClosed_subset ?_ hTS
    rw [hT]
    exact (hXc.mono hSW).norm.preimage_isClosed_of_isClosed hScl.isClosed isClosed_singleton
  have hz₂T : z₂ ∈ T := by
    rw [hT]; exact ⟨hz₂, rfl⟩
  have hTW : T ⊆ W := hTS.trans hSW
  obtain ⟨z₃, hz₃, hmaxY⟩ := hTc.exists_isMaxOn ⟨z₂, hz₂T⟩ (hYc.mono hTW).norm
  have h3W : z₃ ∈ W := hTW hz₃
  have hm : IsLocalMax (norm ∘ Y) z₃ := by
    filter_upwards [hTo.mem_nhds hz₃] with u hu
    exact hmaxY hu
  have hd : ∀ᶠ u in 𝓝 z₃, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Y u := by
    filter_upwards [hWo.mem_nhds h3W] with u hu
    exact (hYh u hu).mdifferentiableAt le_top
  have hconst : npt F a =ᶠ[𝓝 z₃] fun _ => npt F a z₃ := by
    filter_upwards [hXT z₃ hz₃, nl_eq_of_max hd hm, hWo.mem_nhds h3W] with u h1 h2 h3
    rw [hW] at h3 h3W
    refine N.a.injOn h3 h3W ?_
    have e1 : (N.a (npt F a u)).2.2 = (N.a (npt F a z₃)).2.2 := by
      have hu := (N.base _ h3).2
      have h0 := (N.base _ h3W).2
      rw [proj_npt] at hu h0
      exact (Prod.ext_iff.1 (hu.symm.trans h0)).2
    have eX : (N.a (npt F a u)).1 = (N.a (npt F a z₃)).1 := by
      have h := h1.1
      rw [hX] at h
      exact h
    have eY : (N.a (npt F a u)).2.1 = (N.a (npt F a z₃)).2.1 := by
      have h := h2
      rw [hY] at h
      exact h
    exact Prod.ext eX (Prod.ext eY e1)
  have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (fun q => ((F.geom.norm a).ν q).val) z₃ = 0 := by
    have h := hconst.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, TotalModel g n))
    exact h.trans mfderiv_const
  have hinj := (F.geom.norm a).immersion z₃
  rw [h0] at hinj
  have h1 : (show TangentSpace 𝓘(ℝ, ℂ) z₃ from (1 : ℂ)) = 0 := hinj rfl
  exact one_ne_zero (α := ℂ) h1

/-! ## Product charts -/

/-- The points of the normalization lying in the disc of radius `r` of the `i`-th chart. -/
private def dset (D : NodeCover F b) (i : D.ι) (a : F.B) (r : ℝ) :
    Set (F.geom.norm a).surface.carrier :=
  {z | npt F a z ∈ (D.chart i).source ∧ ‖(D.chart i (npt F a z)).2‖ ≤ r}

private theorem dset_chart (D : NodeCover F b) {i : D.ι} {a : F.B}
    {z : (F.geom.norm a).surface.carrier} (h : npt F a z ∈ (D.chart i).source) :
    D.chart i (npt F a z) = (chartAt (BaseModel g n) b a, (D.chart i (npt F a z)).2) := by
  refine Prod.ext ?_ rfl
  rw [(D.base i _ h).2, proj_npt]

private theorem isCompact_dset (D : NodeCover F b) (i : D.ι) {a : F.B} (ha : a ∈ D.U) {r : ℝ}
    (hr : r < 3) : IsCompact (dset D i a r) := by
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
  have e : dset D i a r = npt F a ⁻¹' ((D.chart i).symm '' Q) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨D.chart i (npt F a z), ?_, (D.chart i).left_inv h1⟩
      rw [dset_chart D h1]
      exact ⟨rfl, mem_closedBall_zero_iff.mpr h2⟩
    · rintro ⟨p, hp, hpz'⟩
      have hpz : (D.chart i).symm p = npt F a z := hpz'
      have hpt := hQt hp
      have h1 : npt F a z ∈ (D.chart i).source := hpz ▸ (D.chart i).map_target hpt
      refine ⟨h1, ?_⟩
      have : D.chart i (npt F a z) = p := by
        rw [← hpz]
        exact (D.chart i).right_inv hpt
      rw [this]
      exact mem_closedBall_zero_iff.mp hp.2
  rw [e]
  exact (hQ.isClosed.preimage (npt_holo a).continuous).isCompact

/-- Rescaled lifts have a uniform bound on the discs of radius `2` of all charts and a unit
witness away from the necks. -/
theorem normalize_lifts :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (D : NodeCover F b)
    (a : ℕ → F.B), (∀ k, a k ∈ D.U) → Tendsto a atTop (𝓝 b) →
    (∀ k, ∃ (v : BaseModel g n) (ξ : LiftVec F (a k)), v ≠ 0 ∧ IsLift F (a k) v ξ) →
    ∃ (M : ℝ) (v : ℕ → BaseModel g n) (ξ : ∀ k, LiftVec F (a k)),
      0 < M ∧ ∀ k, IsLift F (a k) (v k) (ξ k) ∧
      NodeCover.Bound D (a k) (ξ k) M ∧ NodeCover.UnitWitness D (a k) (ξ k) := by
  intro g n _ F b D a haU hlim hlift
  classical
  haveI := Fintype.ofFinite D.ι
  haveI := Fintype.ofFinite D.κ
  letI := F.geom.total_hausdorff
  choose v ξ hv hl using hlift
  have hmd : ∀ i, (D.chart i).MDifferentiable 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) :=
    fun i => chart_md _ (D.holo i) (D.holo_symm i)
  have hmdn : ∀ j, (D.node j).a.MDifferentiable 𝓘(ℂ, TotalModel g n)
      𝓘(ℂ, ℂ × ℂ × (Fin (D.node j).k → ℂ)) :=
    fun j => chart_md _ (D.node j).holo (D.node j).holo_symm
  have hmax : ∀ k, ∃ m : ℝ, 0 < m ∧
      (∀ i z, z ∈ dset D i (a k) 1 → ‖lc (D.chart i) (a k) (ξ k) z‖ ≤ m) ∧
      (∀ j z, z ∈ oset (D.node j) (a k) → ‖lc (D.node j).a (a k) (ξ k) z‖ ≤ m) ∧
      ((∃ i z, z ∈ dset D i (a k) 1 ∧ ‖lc (D.chart i) (a k) (ξ k) z‖ = m) ∨
        ∃ j z, z ∈ oset (D.node j) (a k) ∧ ‖lc (D.node j).a (a k) (ξ k) z‖ = m) := by
    intro k
    let S₁ : Set ℝ := ⋃ i, (fun z => ‖lc (D.chart i) (a k) (ξ k) z‖) '' dset D i (a k) 1
    let S₂ : Set ℝ := ⋃ j, (fun z => ‖lc (D.node j).a (a k) (ξ k) z‖) '' oset (D.node j) (a k)
    have hS₁ : IsCompact S₁ := isCompact_iUnion fun i =>
      (isCompact_dset D i (haU k) (by norm_num)).image_of_continuousOn
        (ContinuousOn.norm fun z hz =>
          (lc_holo (D.chart i) (D.holo i) (hl k) hz.1).continuousAt.continuousWithinAt)
    have hS₂ : IsCompact S₂ := isCompact_iUnion fun j =>
      (isCompact_oset (D.node j) (haU k)).image_of_continuousOn
        (ContinuousOn.norm fun z hz =>
          (lc_holo (D.node j).a (D.node j).holo (hl k) hz.1.1).continuousAt.continuousWithinAt)
    obtain ⟨z₀⟩ : Nonempty (F.geom.norm (a k)).surface.carrier :=
      (F.geom.norm (a k)).surface.nonempty
    have hne : (S₁ ∪ S₂).Nonempty := by
      rcases D.cover (npt F (a k) z₀) (by rw [proj_npt]; exact haU k) with
        ⟨i, hi, hlt⟩ | ⟨j, hj, hx, hy⟩
      · exact ⟨_, Or.inl (mem_iUnion.mpr ⟨i, z₀, ⟨hi, hlt.le⟩, rfl⟩)⟩
      · obtain ⟨w, hw, _⟩ := neck_max (D.node j) (haU k) (hl k) (z := z₀) ⟨hj, hx.le, hy.le⟩
        exact ⟨_, Or.inr (mem_iUnion.mpr ⟨j, w, hw, rfl⟩)⟩
    obtain ⟨m, hmS, hm⟩ := (hS₁.union hS₂).exists_isGreatest hne
    have h1 : ∀ i z, z ∈ dset D i (a k) 1 → ‖lc (D.chart i) (a k) (ξ k) z‖ ≤ m :=
      fun i z hz => hm (Or.inl (mem_iUnion.mpr ⟨i, z, hz, rfl⟩))
    have h2 : ∀ j z, z ∈ oset (D.node j) (a k) → ‖lc (D.node j).a (a k) (ξ k) z‖ ≤ m :=
      fun j z hz => hm (Or.inr (mem_iUnion.mpr ⟨j, z, hz, rfl⟩))
    rcases hmS with h | h
    · obtain ⟨i, z, hz, hzm⟩ := mem_iUnion.mp h
      refine ⟨m, ?_, h1, h2, Or.inl ⟨i, z, hz, hzm⟩⟩
      rw [← hzm]
      exact norm_pos_iff.mpr (lc_ne_zero (D.chart i) (hmd i) (hl k) (hv k) hz.1)
    · obtain ⟨j, z, hz, hzm⟩ := mem_iUnion.mp h
      refine ⟨m, ?_, h1, h2, Or.inr ⟨j, z, hz, hzm⟩⟩
      rw [← hzm]
      exact norm_pos_iff.mpr (lc_ne_zero (D.node j).a (hmdn j) (hl k) (hv k) hz.1.1)
  choose m hm0 hmle hmle' hmeq using hmax
  -- the whole polydisc of radius `2` of a node chart
  have hnode : ∀ k j z, z ∈ nset (D.node j) (a k) 2 →
      ‖lc (D.node j).a (a k) (ξ k) z‖ ≤ m k := by
    intro k j z hz
    by_cases h : 1 ≤ ‖((D.node j).a (npt F (a k) z)).1‖ ∨
        1 ≤ ‖((D.node j).a (npt F (a k) z)).2.1‖
    · exact hmle' k j z ⟨hz, h⟩
    · rw [not_or, not_le, not_le] at h
      obtain ⟨w, hw, hle⟩ := neck_max (D.node j) (haU k) (hl k) (z := z) ⟨hz.1, h.1.le, h.2.le⟩
      exact hle.trans (hmle' k j w hw)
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
  have hQs : ∀ i (r : ℝ), r ≤ 2 →
      (D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) r) ⊆ (D.chart i).source := by
    rintro i r hr x ⟨p, hp, rfl⟩
    exact (D.chart i).map_target (hQt i (hsubQ r hr hp))
  have hbound : ∀ i j, ∃ B : ℝ, ∀ x ∈
      (D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 2) ∩
      (D.chart j).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 1),
      ‖fderiv ℂ (fun p => D.chart i ((D.chart j).symm p)) (D.chart j x)‖ ≤ B := fun i j =>
    trans_bound (D.chart i) (D.chart j) (D.holo i) (D.holo_symm j)
      ((hQ i 2 le_rfl).inter (hQ j 1 one_le_two))
      (inter_subset_inter (hQs i 2 le_rfl) (hQs j 1 one_le_two))
  choose B hB using hbound
  have hbound' : ∀ i j, ∃ B : ℝ, ∀ x ∈
      (D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) 2) ∩
      (D.node j).a.symm '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ×ˢ
        closedBall (0 : Fin (D.node j).k → ℂ) 1),
      ‖fderiv ℂ (fun p => D.chart i ((D.node j).a.symm p)) ((D.node j).a x)‖ ≤ B := by
    intro i j
    refine trans_bound (D.chart i) (D.node j).a (D.holo i) (D.node j).holo_symm
      ((hQ i 2 le_rfl).inter (polydisc_compact (D.node j) (by norm_num)))
      (inter_subset_inter (hQs i 2 le_rfl) ?_)
    rintro x ⟨p, hp, rfl⟩
    exact (D.node j).a.map_target (polydisc_target (D.node j) (by norm_num) hp)
  choose B' hB' using hbound'
  let M : ℝ := 1 + (∑ i, ∑ j, |B i j|) + ∑ i, ∑ j, |B' i j|
  have hsum : (0 : ℝ) ≤ ∑ i, ∑ j, |B i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hsum' : (0 : ℝ) ≤ ∑ i, ∑ j, |B' i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by
    show (1 : ℝ) ≤ 1 + (∑ i, ∑ j, |B i j|) + ∑ i, ∑ j, |B' i j|
    linarith
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hM : ∀ i j, B i j ≤ M := by
    intro i j
    have h1 : |B i j| ≤ ∑ j, |B i j| :=
      Finset.single_le_sum (f := fun j => |B i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j, |B i j|) ≤ ∑ i, ∑ j, |B i j| :=
      Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := le_abs_self (B i j)
    show B i j ≤ 1 + (∑ i, ∑ j, |B i j|) + ∑ i, ∑ j, |B' i j|
    linarith
  have hM' : ∀ i j, B' i j ≤ M := by
    intro i j
    have h1 : |B' i j| ≤ ∑ j, |B' i j| :=
      Finset.single_le_sum (f := fun j => |B' i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j, |B' i j|) ≤ ∑ i, ∑ j, |B' i j| :=
      Finset.single_le_sum (f := fun i => ∑ j, |B' i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := le_abs_self (B' i j)
    show B' i j ≤ 1 + (∑ i, ∑ j, |B i j|) + ∑ i, ∑ j, |B' i j|
    linarith
  refine ⟨M, fun k => ((m k)⁻¹ : ℂ) • v k, fun k => ((m k)⁻¹ : ℂ) • ξ k, hM0, fun k => ?_⟩
  have hnorm : ‖((m k)⁻¹ : ℂ)‖ = (m k)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hm0 k).le]
  have hsc : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (φ : PartialHomeomorph F.T E) z, ‖lc φ (a k) (ξ k) z‖ ≤ m k →
      ‖lc φ (a k) (((m k)⁻¹ : ℂ) • ξ k) z‖ ≤ 1 := by
    intro E _ _ φ z h
    rw [lc_smul, norm_smul, hnorm, inv_mul_le_iff₀ (hm0 k), mul_one]
    exact h
  have heq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (φ : PartialHomeomorph F.T E) z, ‖lc φ (a k) (ξ k) z‖ = m k →
      ‖lc φ (a k) (((m k)⁻¹ : ℂ) • ξ k) z‖ = 1 := by
    intro E _ _ φ z h
    rw [lc_smul, norm_smul, hnorm, h, inv_mul_cancel₀ (hm0 k).ne']
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨nl_smul_tangent (hl k).holo _, fun z z' h => ?_, fun z => ?_,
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
    have hxU : F.F.proj (npt F (a k) z) ∈ D.U := by
      rw [proj_npt]
      exact haU k
    have hmemK : cb (a k) ∈ cb '' K := ⟨a k, mem_insert_of_mem _ ⟨k, rfl⟩, rfl⟩
    have hin : ∀ (i : D.ι) (r : ℝ), npt F (a k) z ∈ (D.chart i).source →
        ‖(D.chart i (npt F (a k) z)).2‖ ≤ r →
        npt F (a k) z ∈ (D.chart i).symm '' ((cb '' K) ×ˢ closedBall (0 : ℂ) r) := by
      intro i r h1 h2
      refine ⟨D.chart i (npt F (a k) z), ?_, (D.chart i).left_inv h1⟩
      rw [dset_chart D h1]
      exact ⟨hmemK, mem_closedBall_zero_iff.mpr h2⟩
    show ‖lc (D.chart i) (a k) (((m k)⁻¹ : ℂ) • ξ k) z‖ ≤ M
    rcases D.cover (npt F (a k) z) hxU with ⟨j, hj, hlt⟩ | ⟨j, hj, hx, hy⟩
    · rw [lc_trans (D.chart i) (D.chart j) (D.holo i) (D.holo j) (D.holo_symm j) (a k) _ hz hj]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul ((hB i j _ ⟨hin i 2 hz hz2, hin j 1 hj hlt.le⟩).trans (hM i j))
        (hsc (D.chart j) z (hmle k j z ⟨hj, hlt.le⟩)) (norm_nonneg _) hM0.le).trans
        (le_of_eq (mul_one M))
    · rw [lc_trans (D.chart i) (D.node j).a (D.holo i) (D.node j).holo (D.node j).holo_symm
        (a k) _ hz hj]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : z ∈ nset (D.node j) (a k) 1 := ⟨hj, hx.le, hy.le⟩
      refine (mul_le_mul ((hB' i j _ ⟨hin i 2 hz hz2, mem_polydisc (D.node j) (haU k) h1⟩).trans
        (hM' i j))
        (hsc (D.node j).a z (hnode k j z ⟨hj, hx.le.trans one_le_two, hy.le.trans one_le_two⟩))
        (norm_nonneg _) hM0.le).trans (le_of_eq (mul_one M))
  · intro j z hz hx hy
    exact (hsc (D.node j).a z (hnode k j z ⟨hz, hx, hy⟩)).trans hM1
  · rcases hmeq k with ⟨i, z, hz, hzm⟩ | ⟨j, z, hz, hzm⟩
    · exact Or.inl ⟨i, z, hz.1, hz.2, heq (D.chart i) z hzm⟩
    · exact Or.inr ⟨j, z, hz.1.1, hz.1.2.1, hz.1.2.2, hz.2, heq (D.node j).a z hzm⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

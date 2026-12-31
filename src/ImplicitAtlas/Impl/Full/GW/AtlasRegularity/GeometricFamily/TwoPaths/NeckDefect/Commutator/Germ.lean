import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Transport
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.PositionDecay

/-!
# Smoothness of the Parallel-Transport Germ (Pardon B.7.3–4)

Defines the fixed germ `transportGerm g j : I.V × I.V → (I.R →L[ℝ] I.R)` on a ball around `0`
such that `T g p j b y = transportGerm g j (position g 0 j b y, position g p j b y)` on
`0 < y 1 < 5 * length (p.1 j)`, and proves `∃ r > 0, ContDiffOn ℝ ∞ (transportGerm g j) (Metric.ball 0 r)`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator

variable {I : Context} {g : G I}

/-- A smooth map `γ : E → I.TX` with constant basepoint `x₀ : I.X` has smooth fibre part
`y ↦ (γ y).2 : E → I.V`. -/
theorem contDiffOn_tangent_snd_of_const_base_general
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (x₀ : I.X)
    {γ : E → I.TX} (hbase : ∀ y ∈ U, (γ y).1 = x₀)
    (hγ : letI := I.J.ac.manifold; ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ γ U) :
    ContDiffOn ℝ ∞ (fun y => (γ y).2) U := by
  letI := I.J.ac.manifold
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hx0_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hcomp : ContDiffOn ℝ ∞ (fun y => extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX) (γ y)) U := by
    intro y hy
    have hmd := hγ y hy
    rw [contMDiffWithinAt_iff] at hmd
    have hchart_eq : chartAt (ModelProd I.V I.V) (γ y) =
        chartAt (ModelProd I.V I.V) (⟨x₀, 0⟩ : I.TX) := by
      simp only [FiberBundle.chartedSpace_chartAt, hbase y hy]
    have hbase_chart : extChartAt 𝓘(ℝ, I.V).tangent (γ y) =
        extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX) := by
      simp only [extChartAt, hchart_eq]
    have hcd := hmd.2
    rw [hbase_chart] at hcd
    simpa [extChartAt, Function.comp_def] using hcd
  have hsnd : ContDiffOn ℝ ∞ (fun y => (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX) (γ y)).2) U :=
    contDiff_snd.comp_contDiffOn hcomp
  let invL : I.V →L[ℝ] I.V := (e.continuousLinearEquivAt ℝ x₀ hx0_base).symm.toContinuousLinearMap
  have hinv : ContDiffOn ℝ ∞ (fun y => invL (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX) (γ y)).2) U :=
    invL.contDiff.comp_contDiffOn hsnd
  refine hinv.congr fun y hy => ?_
  have hb : (γ y).1 = x₀ := hbase y hy
  cases hgy : γ y with
  | mk x v =>
    simp only [hgy] at hb
    subst hb
    symm
    simp only [invL, ContinuousLinearEquiv.coe_coe, extChartAt_coe, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_apply, PartialHomeomorph.prod_apply, PartialHomeomorph.refl_apply,
      Trivialization.coe_coe]
    exact (e.continuousLinearEquivAt ℝ x hx0_base).symm_apply_apply v

/-- The fibre inclusion `v ↦ ⟨x₀, v⟩ : I.V → I.TX` is `ContMDiff`. -/
theorem contMDiff_totalSpace_mk (x₀ : I.X) :
    letI := I.J.ac.manifold
    ContMDiff 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞ (fun v : I.V => (⟨x₀, v⟩ : I.TX)) := by
  letI := I.J.ac.manifold
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hx0_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  intro v
  rw [contMDiffAt_iff]
  refine ⟨(FiberBundle.continuous_totalSpaceMk (F := I.V) (E := TangentSpace 𝓘(ℝ, I.V)) x₀).continuousAt, ?_⟩
  let L : I.V →L[ℝ] I.V := (e.continuousLinearEquivAt ℝ x₀ hx0_base).toContinuousLinearMap
  have hcd : ContDiff ℝ ∞ (fun u : I.V => (extChartAt 𝓘(ℝ, I.V) x₀ x₀, L u)) :=
    contDiff_const.prod L.contDiff
  refine hcd.contDiffWithinAt.congr (fun u _ => ?_) ?_
  · simp only [Function.comp_def, extChartAt_coe, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_apply, PartialHomeomorph.prod_apply, PartialHomeomorph.refl_apply,
      Trivialization.coe_coe, L, ContinuousLinearEquiv.coe_coe, e]
    rfl
  · simp only [Function.comp_def, extChartAt_coe, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_apply, PartialHomeomorph.prod_apply, PartialHomeomorph.refl_apply,
      Trivialization.coe_coe, L, ContinuousLinearEquiv.coe_coe, e]
    rfl

/-- Fixed parallel-transport germ `I.V × I.V → (I.R →L[ℝ] I.R)` around the node `g.node j`. -/
def transportGerm (g : G I) (j : Fin g.D.N) (w : I.V × I.V) : I.R →L[ℝ] I.R :=
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let x₀ := g.tube.exp (g.node j) w.1
  let x₁ := g.tube.exp (g.node j) w.2
  LinearMap.toContinuousLinearMap
    ((g.nodeFrame j).toLinearMap.comp
      ((g.tube.pt x₁ (g.node j)).toLinearMap.comp
        ((g.tube.pt x₀ x₁).toLinearMap.comp
          ((g.tube.pt (g.node j) x₀).toLinearMap.comp
            (g.nodeFrame j).symm.toLinearMap))))

theorem T_eq_transportGerm (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord}
    (hy0 : 0 < y 1) (hy5 : y 1 < 5 * length (p.1 j)) :
    T g p j b y = transportGerm g j (position g 0 j b y, position g p j b y) := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy0.le, Or.inl rfl⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y ⟨hy0.le, Or.inr (by linarith)⟩
  ext v r
  simp only [T, transportSide, transportGerm, position, if_neg (not_le.mpr hy0),
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    hu0.1, hup.1]

/-- Smoothness of `transportGerm g j` on a small ball around `0 : I.V × I.V`. -/
theorem exists_contDiffOn_transportGerm (hg : g.Good) (j : Fin g.D.N) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ (transportGerm g j) (Metric.ball (0 : I.V × I.V) r) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hsrc_open : IsOpen g.tube.source := hg.2.2.2.1.1
  have htgt_open : IsOpen g.tube.target := hg.2.2.2.1.2.1
  have hexp_sm : ContMDiffOn 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => g.tube.exp t.1 t.2) g.tube.source := hg.2.2.2.1.2.2.1
  have hpt_sm : ContMDiffOn (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
      {t | (t.1.1, t.2) ∈ g.tube.target} := hg.2.2.2.1.2.2.2.2.1
  have h0_src : (⟨g.node j, (0 : I.V)⟩ : I.TX) ∈ g.tube.source :=
    (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
  have h0_exp : g.tube.exp (g.node j) 0 = g.node j :=
    (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
  have h0_tgt : (g.node j, g.node j) ∈ g.tube.target := by
    simpa [h0_exp] using (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ h0_src).1
  have hmk_cont : Continuous (fun v : I.V => (⟨g.node j, v⟩ : I.TX)) :=
    (contMDiff_totalSpace_mk (g.node j)).continuous
  have hexp_cont : ContinuousAt (fun v : I.V => g.tube.exp (g.node j) v) 0 := by
    have h1 := (hexp_sm.contMDiffAt (hsrc_open.mem_nhds h0_src)).continuousAt
    exact h1.comp hmk_cont.continuousAt
  let S : Set (I.V × I.V) :=
    {w | (⟨g.node j, w.1⟩ : I.TX) ∈ g.tube.source ∧
      (⟨g.node j, w.2⟩ : I.TX) ∈ g.tube.source ∧
      (g.node j, g.tube.exp (g.node j) w.1) ∈ g.tube.target ∧
      (g.tube.exp (g.node j) w.1, g.tube.exp (g.node j) w.2) ∈ g.tube.target ∧
      (g.tube.exp (g.node j) w.2, g.node j) ∈ g.tube.target}
  have hS_nhds : S ∈ 𝓝 (0 : I.V × I.V) := by
    have h1 : {w : I.V × I.V | (⟨g.node j, w.1⟩ : I.TX) ∈ g.tube.source} ∈ 𝓝 (0 : I.V × I.V) :=
      (hmk_cont.comp continuous_fst).continuousAt.preimage_mem_nhds (hsrc_open.mem_nhds h0_src)
    have h2 : {w : I.V × I.V | (⟨g.node j, w.2⟩ : I.TX) ∈ g.tube.source} ∈ 𝓝 (0 : I.V × I.V) :=
      (hmk_cont.comp continuous_snd).continuousAt.preimage_mem_nhds (hsrc_open.mem_nhds h0_src)
    have hexp1 : ContinuousAt (fun w : I.V × I.V => g.tube.exp (g.node j) w.1) (0 : I.V × I.V) :=
      ContinuousAt.comp (x := ((0 : I.V), (0 : I.V))) hexp_cont continuous_fst.continuousAt
    have hexp2 : ContinuousAt (fun w : I.V × I.V => g.tube.exp (g.node j) w.2) (0 : I.V × I.V) :=
      ContinuousAt.comp (x := ((0 : I.V), (0 : I.V))) hexp_cont continuous_snd.continuousAt
    have h3 : {w : I.V × I.V | (g.node j, g.tube.exp (g.node j) w.1) ∈ g.tube.target} ∈ 𝓝 (0 : I.V × I.V) :=
      (continuousAt_const.prod hexp1).preimage_mem_nhds (by simpa [h0_exp] using htgt_open.mem_nhds h0_tgt)
    have h4 : {w : I.V × I.V | (g.tube.exp (g.node j) w.1, g.tube.exp (g.node j) w.2) ∈ g.tube.target} ∈ 𝓝 (0 : I.V × I.V) :=
      (hexp1.prod hexp2).preimage_mem_nhds (by simpa [h0_exp] using htgt_open.mem_nhds h0_tgt)
    have h5 : {w : I.V × I.V | (g.tube.exp (g.node j) w.2, g.node j) ∈ g.tube.target} ∈ 𝓝 (0 : I.V × I.V) :=
      (hexp2.prod continuousAt_const).preimage_mem_nhds (by simpa [h0_exp] using htgt_open.mem_nhds h0_tgt)
    exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 (Filter.inter_mem h4 h5)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hS_nhds
  refine ⟨r, hr_pos, ?_⟩
  set U := Metric.ball (0 : I.V × I.V) r
  have hfst_sm : ContMDiff 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞ (fun w : I.V × I.V => w.1) :=
    (ContinuousLinearMap.fst ℝ I.V I.V).contDiff.contMDiff
  have hsnd_sm : ContMDiff 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞ (fun w : I.V × I.V => w.2) :=
    (ContinuousLinearMap.snd ℝ I.V I.V).contDiff.contMDiff
  have hexp1_sm : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun w : I.V × I.V => g.tube.exp (g.node j) w.1) U :=
    hexp_sm.comp ((contMDiff_totalSpace_mk (g.node j)).comp hfst_sm).contMDiffOn
      (fun w hw => (hr_sub hw).1)
  have hexp2_sm : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun w : I.V × I.V => g.tube.exp (g.node j) w.2) U :=
    hexp_sm.comp ((contMDiff_totalSpace_mk (g.node j)).comp hsnd_sm).contMDiffOn
      (fun w hw => (hr_sub hw).2.1)
  have hcol : ∀ col : Fin (Module.finrank ℝ I.V),
      ContDiffOn ℝ ∞ (fun w : I.V × I.V => transportGerm g j w (Pi.single col 1)) U := by
    intro col
    set v₀ : I.V := (g.nodeFrame j).symm (Pi.single col 1)
    let γ₁ : I.V × I.V → I.TX := fun w =>
      ⟨g.tube.exp (g.node j) w.1, g.tube.pt (g.node j) (g.tube.exp (g.node j) w.1) v₀⟩
    have hγ₁ : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞ γ₁ U :=
      hpt_sm.comp ((contMDiffOn_const (c := (⟨g.node j, v₀⟩ : I.TX))).prod_mk hexp1_sm)
        (fun w hw => (hr_sub hw).2.2.1)
    let γ₂ : I.V × I.V → I.TX := fun w =>
      ⟨g.tube.exp (g.node j) w.2, g.tube.pt (g.tube.exp (g.node j) w.1) (g.tube.exp (g.node j) w.2) (γ₁ w).2⟩
    have hγ₂ : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞ γ₂ U :=
      hpt_sm.comp (hγ₁.prod_mk hexp2_sm) (fun w hw => (hr_sub hw).2.2.2.1)
    let γ₃ : I.V × I.V → I.TX := fun w =>
      ⟨g.node j, g.tube.pt (g.tube.exp (g.node j) w.2) (g.node j) (γ₂ w).2⟩
    have hγ₃ : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞ γ₃ U :=
      hpt_sm.comp (hγ₂.prod_mk (contMDiffOn_const (c := g.node j)))
        (fun w hw => (hr_sub hw).2.2.2.2)
    have hvec : ContDiffOn ℝ ∞ (fun w : I.V × I.V => (γ₃ w).2) U :=
      contDiffOn_tangent_snd_of_const_base_general (g.node j) (fun _ _ => rfl) hγ₃
    exact (LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap).contDiff.comp_contDiffOn hvec
  have hsum : transportGerm g j = fun w =>
      ∑ col : Fin (Module.finrank ℝ I.V),
        (ContinuousLinearMap.proj (R := ℝ) col).smulRight (transportGerm g j w (Pi.single col 1)) := by
    ext w v r
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun col _ => ?_
    have h1 : (Pi.single col (v col) : I.R) = v col • (Pi.single col (1 : ℝ) : I.R) := by
      ext k; by_cases hk : k = col <;> simp [hk, Pi.single_apply]
    rw [h1, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  refine ContDiffOn.sum fun col _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ I.R I.R
    (ContinuousLinearMap.proj (R := ℝ) col)).contDiff.comp_contDiffOn (hcol col)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator

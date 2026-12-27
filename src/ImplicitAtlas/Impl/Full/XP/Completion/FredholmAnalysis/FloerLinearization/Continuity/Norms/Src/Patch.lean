import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.Setup

/-!
# Continuity of source patch norms under geometric trivializations

For a fixed reference patch `P = c₀.patch j` and a point `x₁ ∈ U`, builds a `fiberCoreSet`
open neighborhood of `x₁` in `FloerOperatorTopology` on which the patch Sobolev norm difference
`‖castPatchExpr u_x ... ζx - castPatchExpr u₁ ... ζ₁‖_{W^{k,2}(V)}` is bounded by
`ε * c₀.sourceNorm ξ` uniformly over `ξ ∈ c₀.sourceCarrier`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
open scoped Manifold ContDiff Topology ENNReal BigOperators

/-- Any `IsChartSobolev U k 2 f` has finite `chartSobolevENorm U k 2 f`. -/
theorem chartSobolevENorm_ne_top_of_isChartSobolev {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f ≠ ⊤ := by
  obtain ⟨G, hG⟩ := hf
  have hpow : chartSobolevNormPow U k 2 f < ⊤ := by
    unfold chartSobolevNormPow
    refine lt_of_le_of_lt (iInf₂_le G hG) ?_
    refine ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hlt := (hG ab hab).2.eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)).1 hlt
  unfold chartSobolevENorm
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hpow.ne).ne

private noncomputable def patchToE₁ {T : FloerTarget} {dim : ℕ}
    (fr : T.E ≃L[ℝ] (Fin dim → ℝ)) : ℝ × (Fin (dim + dim) → ℝ) →L[ℝ] T.E :=
  (fr.symm : (Fin dim → ℝ) →L[ℝ] T.E).comp
    ((ContinuousLinearMap.fst ℝ (Fin dim → ℝ) (Fin dim → ℝ)).comp
      (((pairEquiv dim).symm : (Fin (dim + dim) → ℝ) →L[ℝ] ((Fin dim → ℝ) × (Fin dim → ℝ))).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin (dim + dim) → ℝ))))

private noncomputable def patchToE₂ {T : FloerTarget} {dim : ℕ}
    (fr : T.E ≃L[ℝ] (Fin dim → ℝ)) : ℝ × (Fin (dim + dim) → ℝ) →L[ℝ] T.E :=
  (fr.symm : (Fin dim → ℝ) →L[ℝ] T.E).comp
    ((ContinuousLinearMap.snd ℝ (Fin dim → ℝ) (Fin dim → ℝ)).comp
      (((pairEquiv dim).symm : (Fin (dim + dim) → ℝ) →L[ℝ] ((Fin dim → ℝ) × (Fin dim → ℝ))).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin (dim + dim) → ℝ))))

private def patchDom {T : FloerTarget} (tr : FloerRealTransport T)
    (base : T.M) {dim : ℕ} (fr : T.E ≃L[ℝ] (Fin dim → ℝ)) :
    Set (ℝ × (Fin (dim + dim) → ℝ)) :=
  (patchToE₁ fr ⁻¹' (extChartAt T.I base).target ∩
    patchToE₂ fr ⁻¹' (extChartAt T.I base).target) ∩
    (fun z => ((extChartAt T.I base).symm (patchToE₁ fr z),
      (extChartAt T.I base).symm (patchToE₂ fr z))) ⁻¹' tr.diagNbhd

private noncomputable def patchPhi {T : FloerTarget} (tr : FloerRealTransport T)
    (base : T.M) {dim : ℕ} (fr : T.E ≃L[ℝ] (Fin dim → ℝ)) :
    ℝ × (Fin (dim + dim) → ℝ) → (Fin dim → ℝ) →L[ℝ] (Fin dim → ℝ) := fun z =>
  let w₁ := (extChartAt T.I base).symm (patchToE₁ fr z)
  let w₂ := (extChartAt T.I base).symm (patchToE₂ fr z)
  (fr : T.E →L[ℝ] (Fin dim → ℝ)).comp
    ((T.toCoords base w₂).comp
      ((tr.map w₁ w₂).comp
        ((T.fromCoords base w₁).comp (fr.symm : (Fin dim → ℝ) →L[ℝ] T.E))))

private lemma isOpen_patchDom {T : FloerTarget} (tr : FloerRealTransport T)
    (base : T.M) {dim : ℕ} (fr : T.E ≃L[ℝ] (Fin dim → ℝ)) :
    IsOpen (patchDom tr base fr) := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hdom : IsOpen (patchToE₁ fr ⁻¹' (extChartAt T.I base).target ∩
      patchToE₂ fr ⁻¹' (extChartAt T.I base).target) :=
    ((isOpen_extChartAt_target base).preimage (patchToE₁ fr).continuous).inter
      ((isOpen_extChartAt_target base).preimage (patchToE₂ fr).continuous)
  refine ContinuousOn.isOpen_inter_preimage ?_ hdom tr.isOpen_diagNbhd
  exact ((continuousOn_extChartAt_symm base).comp (patchToE₁ fr).continuous.continuousOn
    fun _ hz => hz.1).prod
    ((continuousOn_extChartAt_symm base).comp (patchToE₂ fr).continuous.continuousOn
      fun _ hz => hz.2)

private lemma contDiffOn_patchPhi {T : FloerTarget} (tr : FloerRealTransport T)
    (base : T.M) {dim : ℕ} (fr : T.E ≃L[ℝ] (Fin dim → ℝ)) :
    ContDiffOn ℝ ∞ (patchPhi tr base fr) (patchDom tr base fr) := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let toPairE : ℝ × (Fin (dim + dim) → ℝ) →L[ℝ] (T.E × T.E) :=
    (patchToE₁ fr).prod (patchToE₂ fr)
  intro z hz
  have hv₁ : patchToE₁ fr z ∈ (extChartAt T.I base).target := hz.1.1
  have hv₂ : patchToE₂ fr z ∈ (extChartAt T.I base).target := hz.1.2
  set w₁ := (extChartAt T.I base).symm (patchToE₁ fr z)
  set w₂ := (extChartAt T.I base).symm (patchToE₂ fr z)
  have hw₁s : w₁ ∈ (extChartAt T.I base).source := (extChartAt T.I base).map_target hv₁
  have hw₂s : w₂ ∈ (extChartAt T.I base).source := (extChartAt T.I base).map_target hv₂
  obtain ⟨V₁, V₂, hV₁o, hV₂o, hv₁V, hv₂V, hΨ⟩ :=
    tr.smooth_in_charts w₁ w₂ hz.2 base base hw₁s hw₂s
  rw [(extChartAt T.I base).right_inv hv₁] at hv₁V
  rw [(extChartAt T.I base).right_inv hv₂] at hv₂V
  have hΨat : ContDiffAt ℝ ∞
      (fun p : T.E × T.E =>
        let a₁ := (extChartAt T.I base).symm p.1
        let a₂ := (extChartAt T.I base).symm p.2
        (T.toCoords base a₂).comp ((tr.map a₁ a₂).comp (T.fromCoords base a₁)))
      (toPairE z) :=
    hΨ.contDiffAt ((hV₁o.prod hV₂o).mem_nhds ⟨hv₁V, hv₂V⟩)
  have hcomp : ContDiffAt ℝ ∞
      (fun z' =>
        (fr : T.E →L[ℝ] (Fin dim → ℝ)).comp
          (((T.toCoords base ((extChartAt T.I base).symm (patchToE₂ fr z'))).comp
            ((tr.map ((extChartAt T.I base).symm (patchToE₁ fr z'))
              ((extChartAt T.I base).symm (patchToE₂ fr z'))).comp
              (T.fromCoords base ((extChartAt T.I base).symm (patchToE₁ fr z'))))).comp
            (fr.symm : (Fin dim → ℝ) →L[ℝ] T.E))) z :=
    (contDiffAt_const (c := (fr : T.E →L[ℝ] (Fin dim → ℝ)))).clm_comp
      ((hΨat.comp z toPairE.contDiff.contDiffAt).clm_comp
        (contDiffAt_const (c := (fr.symm : (Fin dim → ℝ) →L[ℝ] T.E))))
  have heq : (fun z' =>
        (fr : T.E →L[ℝ] (Fin dim → ℝ)).comp
          (((T.toCoords base ((extChartAt T.I base).symm (patchToE₂ fr z'))).comp
            ((tr.map ((extChartAt T.I base).symm (patchToE₁ fr z'))
              ((extChartAt T.I base).symm (patchToE₂ fr z'))).comp
              (T.fromCoords base ((extChartAt T.I base).symm (patchToE₁ fr z'))))).comp
            (fr.symm : (Fin dim → ℝ) →L[ℝ] T.E))) = patchPhi tr base fr := by
    funext z'
    ext v
    rfl
  rw [heq] at hcomp
  exact hcomp.contDiffWithinAt

private lemma patch_diff_pointwise
    {T : FloerTarget} {p q : FloerEnd T} {P₀ : FloerCylinderPath T p q}
    {u₀ : FloerCylinderMap T p q} {k : ℕ} {δ : ℝ}
    (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      (⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ :
        FloerParameterFiber T p q k δ) U)
    (base : T.M) {dim : ℕ} (fr : T.E ≃L[ℝ] (Fin dim → ℝ))
    (U_mid : Set PlaneCoord) (hU_mid_open : IsOpen U_mid)
    (hU_mid_comp : IsCompact (closure U_mid)) (hu₀_inMid : u₀.inPatch base U_mid)
    (x' : U) (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩) (y : PlaneCoord)
    (hu₀s : u₀.outward true y ∈ (extChartAt T.I base).source)
    (hxs : x'.1.castMap.outward true y ∈ (extChartAt T.I base).source) :
    let P_mid : FloerPatch ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ :=
      { base := base, dim := dim, frame := fr, region := U_mid,
        isOpen_region := hU_mid_open, isCompact_closure := hU_mid_comp, inPatch := hu₀_inMid }
    patchPhi g.transport base fr
      (y 0, pairEquiv dim (u₀.coord base fr y, x'.1.castMap.coord base fr y)) (P_mid.expr ξ y) =
    castPatchExpr x'.1.castMap base dim fr
      (fun z => x'.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x') ξ z)) y := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  intro P_mid
  have h1 : patchToE₁ fr (y 0, pairEquiv dim (u₀.coord base fr y, x'.1.castMap.coord base fr y)) =
      extChartAt T.I base (u₀.outward true y) := by simp [patchToE₁, FloerCylinderMap.coord]
  have h2 : patchToE₂ fr (y 0, pairEquiv dim (u₀.coord base fr y, x'.1.castMap.coord base fr y)) =
      extChartAt T.I base (x'.1.castMap.outward true y) := by simp [patchToE₂, FloerCylinderMap.coord]
  dsimp only [patchPhi, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [h1, h2, (extChartAt T.I base).left_inv hu₀s, (extChartAt T.I base).left_inv hxs]
  have hP : fr.symm (P_mid.expr ξ y) = T.toCoords base (u₀.outward true y) (ξ y) := by
    dsimp only [P_mid, FloerPatch.expr, FloerTarget.toCoords, FloerCylinderInput.liftMap]
    exact fr.symm_apply_apply _
  rw [hP]
  have hfc : T.fromCoords base (u₀.outward true y) (T.toCoords base (u₀.outward true y) (ξ y)) =
      ξ y :=
    fromCoords_toCoords (X := ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩) base (u₀.outward true y) hu₀s (ξ y)
  rw [hfc]
  have htr := g.srcTransport_eq x' y (ξ y)
  dsimp only [castPatchExpr, floerTransportSection]
  rw [htr]
  rfl

private lemma patch_diff_estimate
    {T : FloerTarget} {p q : FloerEnd T} {P₀ : FloerCylinderPath T p q}
    {u₀ : FloerCylinderMap T p q} {k : ℕ} {δ : ℝ}
    (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      (⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ :
        FloerParameterFiber T p q k δ) U)
    (x₁ : U) (j : Fin g.toTrivialization.srcRef.choice.m)
    {ε : ℝ} (hε : 0 < ε)
    {U_mid U_big : Set PlaneCoord}
    (hU_mid_open : IsOpen U_mid) (hU_big_open : IsOpen U_big)
    (hU_mid_comp : IsCompact (closure U_mid))
    (hV_U_mid : IsChartRelCompact (g.toTrivialization.srcRef.choice.patch j).region U_mid)
    (hU_mid_U_big : IsChartRelCompact U_mid U_big)
    (hu₀_inMid : u₀.inPatch (g.toTrivialization.srcRef.choice.patch j).base U_mid)
    (hu₁_inMid : x₁.1.castMap.inPatch (g.toTrivialization.srcRef.choice.patch j).base U_mid)
    (hu₁_inBig : x₁.1.castMap.inPatch (g.toTrivialization.srcRef.choice.patch j).base U_big)
    {r C_ext C_emb η₁ η : ℝ} (hr : 0 < r) (hC_ext_nn : 0 ≤ C_ext) (hC_emb : 0 < C_emb)
    (hη₁ : 0 < η₁) (hη : 0 < η)
    (hη_le₁ : η ≤ η₁ / ((g.toTrivialization.srcRef.choice.patch j).dim + 1))
    (hη_le₂ : η ≤ r / (C_emb + 1))
    (hC_ext : ∀ ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier,
      let P := g.toTrivialization.srcRef.choice.patch j
      let P_mid : FloerPatch ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ :=
        { base := P.base, dim := P.dim, frame := P.frame, region := U_mid,
          isOpen_region := hU_mid_open, isCompact_closure := hU_mid_comp, inPatch := hu₀_inMid }
      IsChartSobolevVec U_mid k 2 (P_mid.expr ξ) ∧
      chartSobolevNormVec U_mid k 2 (P_mid.expr ξ) ≤
        C_ext * g.toTrivialization.srcRef.choice.sourceNorm ξ)
    (hemb : ∀ f : PlaneCoord → ℝ, ContinuousOn f U_big → ∀ M : ℝ, 0 ≤ M →
      chartSobolevENorm U_big k 2 f ≤ ENNReal.ofReal M →
      ∀ y ∈ U_mid, |f y| ≤ C_emb * M)
    (K : Set (ℝ × (Fin ((g.toTrivialization.srcRef.choice.patch j).dim +
        (g.toTrivialization.srcRef.choice.patch j).dim) → ℝ)))
    (hK_mem : ∀ (z₁ z₂ : ℝ × (Fin ((g.toTrivialization.srcRef.choice.patch j).dim +
        (g.toTrivialization.srcRef.choice.patch j).dim) → ℝ)),
      (∃ y ∈ closure U_mid, z₂ = (y 0, pairEquiv (g.toTrivialization.srcRef.choice.patch j).dim
        (u₀.coord (g.toTrivialization.srcRef.choice.patch j).base
          (g.toTrivialization.srcRef.choice.patch j).frame y,
         x₁.1.castMap.coord (g.toTrivialization.srcRef.choice.patch j).base
          (g.toTrivialization.srcRef.choice.patch j).frame y))) →
      dist z₁ z₂ ≤ r → z₁ ∈ K)
    (hloc_mult :
      let P := g.toTrivialization.srcRef.choice.patch j
      let f₁ : PlaneCoord → Fin (P.dim + P.dim) → ℝ :=
        fun y => pairEquiv P.dim (u₀.coord P.base P.frame y, x₁.1.castMap.coord P.base P.frame y)
      let R : ℝ≥0∞ := ∑ i : Fin (P.dim + P.dim), chartSobolevENorm U_mid k 2 (fun y => f₁ y i)
      ∀ (f g_ref : PlaneCoord → Fin (P.dim + P.dim) → ℝ) (h : PlaneCoord → Fin P.dim → ℝ),
        ContinuousOn f U_mid → ContinuousOn g_ref U_mid →
        (∀ y ∈ U_mid, (y 0, f y) ∈ K) → (∀ y ∈ U_mid, (y 0, g_ref y) ∈ K) →
        (∑ i, chartSobolevENorm U_mid k 2 (fun y => g_ref y i)) ≤ R →
        (∑ i, chartSobolevENorm U_mid k 2 (fun y => f y i - g_ref y i)) ≤ ENNReal.ofReal η₁ →
        IsChartSobolevVec U_mid k 2 h →
        IsChartSobolevVec P.region k 2
          (fun y => (patchPhi g.transport P.base P.frame (y 0, f y) -
            patchPhi g.transport P.base P.frame (y 0, g_ref y)) (h y)) ∧
        (∑ i : Fin P.dim, chartSobolevENorm P.region k 2
          (fun y => (patchPhi g.transport P.base P.frame (y 0, f y) -
            patchPhi g.transport P.base P.frame (y 0, g_ref y)) (h y) i)) ≤
          ENNReal.ofReal (ε / (C_ext + 1)) *
            ∑ i : Fin P.dim, chartSobolevENorm U_mid k 2 (fun y => h y i))
    (x : U)
    (hxO : x.1 ∈ fiberCoreSet x₁.1.castMap
      (g.toTrivialization.srcRef.choice.patch j).base U_big
      (g.toTrivialization.srcRef.choice.patch j).dim
      (g.toTrivialization.srcRef.choice.patch j).frame η)
    (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    (hξ : ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier) :
    let P := g.toTrivialization.srcRef.choice.patch j
    let ζx : PlaneCoord → T.E := fun y =>
      x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
    let ζ₁ : PlaneCoord → T.E := fun y =>
      x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
    chartSobolevNormVec P.region k 2
      (castPatchExpr x.1.castMap P.base P.dim P.frame ζx -
       castPatchExpr x₁.1.castMap P.base P.dim P.frame ζ₁) ≤
      ε * g.toTrivialization.srcRef.choice.sourceNorm ξ := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let c₀ := g.toTrivialization.srcRef.choice
  let P := c₀.patch j
  let V := P.region
  let base : T.M := P.base
  let dim : ℕ := P.dim
  let fr : T.E ≃L[ℝ] (Fin dim → ℝ) := P.frame
  let u₁ : FloerCylinderMap T p q := x₁.1.castMap
  let u_x : FloerCylinderMap T p q := x.1.castMap
  let f₁ : PlaneCoord → Fin (dim + dim) → ℝ :=
    fun y => pairEquiv dim (u₀.coord base fr y, u₁.coord base fr y)
  let P_mid : FloerPatch ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ :=
    { base := base, dim := dim, frame := fr, region := U_mid,
      isOpen_region := hU_mid_open, isCompact_closure := hU_mid_comp, inPatch := hu₀_inMid }
  let ε₁ : ℝ := ε / (C_ext + 1)
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith)
  have hu₀_cont : ContinuousOn (u₀.coord base fr) (closure U_mid) :=
    fr.continuous.comp_continuousOn
      ((continuousOn_extChartAt base).comp (FloerEndMap.Tube.outward_cont u₀ true).continuousOn
        hu₀_inMid)
  have hu₁_cont : ContinuousOn (u₁.coord base fr) (closure U_mid) :=
    fr.continuous.comp_continuousOn
      ((continuousOn_extChartAt base).comp (FloerEndMap.Tube.outward_cont u₁ true).continuousOn
        hu₁_inMid)
  have hf₁_cont : ContinuousOn f₁ (closure U_mid) :=
    (pairEquiv dim).continuous.comp_continuousOn (hu₀_cont.prod hu₁_cont)
  have hux_inBig : u_x.inPatch base U_big := hxO.1
  have hux_inMid : u_x.inPatch base U_mid :=
    fun y hy => hux_inBig (closure_mono (subset_closure.trans hU_mid_U_big.2) hy)
  have hux_cont : ContinuousOn (u_x.coord base fr) U_mid :=
    fr.continuous.comp_continuousOn
      ((continuousOn_extChartAt base).comp (FloerEndMap.Tube.outward_cont u_x true).continuousOn
        (fun y hy => hux_inMid (subset_closure hy)))
  have hux_contBig : ContinuousOn (u_x.coord base fr) U_big :=
    fr.continuous.comp_continuousOn
      ((continuousOn_extChartAt base).comp (FloerEndMap.Tube.outward_cont u_x true).continuousOn
        (fun y hy => hux_inBig (subset_closure hy)))
  have hu₁_contBig : ContinuousOn (u₁.coord base fr) U_big :=
    fr.continuous.comp_continuousOn
      ((continuousOn_extChartAt base).comp (FloerEndMap.Tube.outward_cont u₁ true).continuousOn
        (fun y hy => hu₁_inBig (subset_closure hy)))
  let f_x : PlaneCoord → Fin (dim + dim) → ℝ :=
    fun y => pairEquiv dim (u₀.coord base fr y, u_x.coord base fr y)
  have hfx_cont : ContinuousOn f_x U_mid :=
    (pairEquiv dim).continuous.comp_continuousOn
      ((hu₀_cont.mono subset_closure).prod hux_cont)
  have hfx_inK : ∀ y ∈ U_mid, (y 0, f_x y) ∈ K := by
    intro y hy
    have hdist : dist (y 0, f_x y) (y 0, f₁ y) ≤ r := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, norm_pairEquiv_sub]
      rw [pi_norm_le_iff_of_nonneg hr.le]
      intro i
      have hdiff_cont : ContinuousOn (fun z => u_x.coord base fr z i - u₁.coord base fr z i) U_big :=
        ((continuous_apply i).comp_continuousOn hux_contBig).sub
          ((continuous_apply i).comp_continuousOn hu₁_contBig)
      have hle_i := hemb _ hdiff_cont η hη.le (hxO.2 i).le y hy
      have hC_le : C_emb * η ≤ r := by
        have h1 : C_emb * η ≤ C_emb * (r / (C_emb + 1)) :=
          mul_le_mul_of_nonneg_left hη_le₂ hC_emb.le
        have h2 : C_emb * (r / (C_emb + 1)) ≤ r := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C_emb + 1)]
          nlinarith
        linarith
      exact le_trans (by simpa [Real.norm_eq_abs] using hle_i) hC_le
    exact hK_mem (y 0, f_x y) (y 0, f₁ y) ⟨y, subset_closure hy, rfl⟩ hdist
  have hf₁_inK : ∀ y ∈ U_mid, (y 0, f₁ y) ∈ K := fun y hy =>
    hK_mem (y 0, f₁ y) (y 0, f₁ y) ⟨y, subset_closure hy, rfl⟩ (by rw [dist_self]; exact hr.le)
  have hdiff_enorm : (∑ i : Fin (dim + dim),
      chartSobolevENorm U_mid k 2 (fun y => f_x y i - f₁ y i)) ≤ ENNReal.ofReal η₁ := by
    rw [Fin.sum_univ_add]
    have hleft : (∑ i : Fin dim,
        chartSobolevENorm U_mid k 2 (fun y => f_x y (Fin.castAdd dim i) - f₁ y (Fin.castAdd dim i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : (fun y => f_x y (Fin.castAdd dim i) - f₁ y (Fin.castAdd dim i)) = fun _ => 0 := by
        funext y
        simp [f_x, f₁]
      rw [h0, FloerEndMap.Topo.enorm_zero]
    rw [hleft, zero_add]
    have hright : (∑ i : Fin dim,
        chartSobolevENorm U_mid k 2 (fun y => f_x y (Fin.natAdd dim i) - f₁ y (Fin.natAdd dim i))) ≤
        ∑ _i : Fin dim, ENNReal.ofReal η := by
      refine Finset.sum_le_sum fun i _ => ?_
      have heq_i : (fun y => f_x y (Fin.natAdd dim i) - f₁ y (Fin.natAdd dim i)) =
          fun y => u_x.coord base fr y i - u₁.coord base fr y i := by
        funext y
        simp only [f_x, f₁, pairEquiv_apply_natAdd]
      rw [heq_i]
      exact (chartSobolevENorm_mono hU_big_open hU_mid_open
        (subset_closure.trans hU_mid_U_big.2) _).trans (hxO.2 i).le
    refine hright.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg dim)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (dim : ℝ) * η ≤ (dim : ℝ) * (η₁ / (dim + 1)) :=
      mul_le_mul_of_nonneg_left hη_le₁ (Nat.cast_nonneg dim)
    have h2 : (dim : ℝ) * (η₁ / (dim + 1)) ≤ η₁ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (dim : ℝ) + 1)]
      nlinarith
    linarith
  obtain ⟨hg_sob, hg_norm⟩ := hC_ext ξ hξ
  have hmult := hloc_mult f_x f₁ (P_mid.expr ξ) hfx_cont (hf₁_cont.mono subset_closure)
    hfx_inK hf₁_inK le_rfl hdiff_enorm hg_sob
  have hpt : ∀ y ∈ V,
      (castPatchExpr u_x base dim fr
        (fun z => x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ z)) -
       castPatchExpr u₁ base dim fr
        (fun z => x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ z))) y =
      (patchPhi g.transport base fr (y 0, f_x y) - patchPhi g.transport base fr (y 0, f₁ y))
        (P_mid.expr ξ y) := by
    intro y hy
    have hyM : y ∈ closure U_mid := subset_closure (hV_U_mid.2 (subset_closure hy))
    have hu₀s : u₀.outward true y ∈ (extChartAt T.I base).source := hu₀_inMid hyM
    have huxs : u_x.outward true y ∈ (extChartAt T.I base).source := hux_inMid hyM
    have hu₁s : u₁.outward true y ∈ (extChartAt T.I base).source := hu₁_inMid hyM
    have hEval : ∀ (x' : U) (hxs : x'.1.castMap.outward true y ∈ (extChartAt T.I base).source),
        patchPhi g.transport base fr
          (y 0, pairEquiv dim (u₀.coord base fr y, x'.1.castMap.coord base fr y)) (P_mid.expr ξ y) =
        castPatchExpr x'.1.castMap base dim fr
          (fun z => x'.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x') ξ z)) y :=
      fun x' hxs => patch_diff_pointwise hs₀ hw₀ g base fr U_mid hU_mid_open hU_mid_comp hu₀_inMid x' ξ y hu₀s hxs
    rw [Pi.sub_apply, ContinuousLinearMap.sub_apply, hEval x huxs, hEval x₁ hu₁s]
  have hEqV : ∀ i : Fin dim,
      chartSobolevENorm V k 2
        (fun y => (castPatchExpr u_x base dim fr
          (fun z => x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ z)) -
         castPatchExpr u₁ base dim fr
          (fun z => x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ z))) y i) =
      chartSobolevENorm V k 2
        (fun y => (patchPhi g.transport base fr (y 0, f_x y) -
          patchPhi g.transport base fr (y 0, f₁ y)) (P_mid.expr ξ y) i) := by
    intro i
    refine FloerEndMap.Topo.enorm_congr ?_
    filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
    exact congrFun (hpt y hy) i
  change (∑ i : Fin dim,
    (chartSobolevENorm V k 2
      (fun y => (castPatchExpr u_x base dim fr
        (fun z => x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ z)) -
       castPatchExpr u₁ base dim fr
        (fun z => x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ z))) y i)).toReal) ≤ _
  simp_rw [hEqV]
  have hfin_lhs : ∀ i : Fin dim,
      chartSobolevENorm V k 2
        (fun y => (patchPhi g.transport base fr (y 0, f_x y) -
          patchPhi g.transport base fr (y 0, f₁ y)) (P_mid.expr ξ y) i) ≠ ⊤ :=
    fun i => chartSobolevENorm_ne_top_of_isChartSobolev (hmult.1 i)
  have hfin_rhs : ∀ i : Fin dim,
      chartSobolevENorm U_mid k 2 (fun y => P_mid.expr ξ y i) ≠ ⊤ :=
    fun i => chartSobolevENorm_ne_top_of_isChartSobolev (hg_sob i)
  rw [← ENNReal.toReal_sum (fun i _ => hfin_lhs i)]
  have hsum_ne_top : (∑ i : Fin dim, chartSobolevENorm U_mid k 2 (fun y => P_mid.expr ξ y i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => lt_top_iff_ne_top.2 (hfin_rhs i)).ne
  have hbound := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_ne_top) hmult.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₁.le,
    ENNReal.toReal_sum (fun i _ => hfin_rhs i)] at hbound
  have hgn : (∑ i : Fin dim, (chartSobolevENorm U_mid k 2 (fun y => P_mid.expr ξ y i)).toReal) ≤
      C_ext * c₀.sourceNorm ξ := hg_norm
  have hprod : ε₁ * (C_ext * c₀.sourceNorm ξ) ≤ ε * c₀.sourceNorm ξ := by
    have hnn : 0 ≤ c₀.sourceNorm ξ := by
      obtain ⟨w, hw⟩ := g.toTrivialization.srcRef.isRealization.surj ξ hξ
      rw [← g.toTrivialization.srcRef.isRealization.norm_rep w ξ hw]
      exact norm_nonneg w
    have hcoef : ε₁ * C_ext ≤ ε := by
      dsimp only [ε₁]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < C_ext + 1)]
      nlinarith
    calc ε₁ * (C_ext * c₀.sourceNorm ξ) = (ε₁ * C_ext) * c₀.sourceNorm ξ := by ring
      _ ≤ ε * c₀.sourceNorm ξ := mul_le_mul_of_nonneg_right hcoef hnn
  exact hbound.trans ((mul_le_mul_of_nonneg_left hgn hε₁.le).trans hprod)

private lemma patch_diff_continuous_aux (hl : FloerLocalMultiplierContinuity)
    {T : FloerTarget} {p q : FloerEnd T} {P₀ : FloerCylinderPath T p q}
    {u₀ : FloerCylinderMap T p q} {k : ℕ} {δ : ℝ}
    (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      (⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ :
        FloerParameterFiber T p q k δ) U)
    (x₁ : U) (j : Fin g.toTrivialization.srcRef.choice.m) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set (FloerParameterFiber T p q k δ),
      @IsOpen _ (FloerOperatorTopology T p q k δ) O ∧ x₁.1 ∈ O ∧
      ∀ (x : U), x.1 ∈ O → ∀ (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩),
        ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier →
        let P := g.toTrivialization.srcRef.choice.patch j
        let ζx : PlaneCoord → T.E := fun y =>
          x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
        let ζ₁ : PlaneCoord → T.E := fun y =>
          x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
        chartSobolevNormVec P.region k 2
          (castPatchExpr x.1.castMap P.base P.dim P.frame ζx -
           castPatchExpr x₁.1.castMap P.base P.dim P.frame ζ₁) ≤
          ε * g.toTrivialization.srcRef.choice.sourceNorm ξ := by
  let x₀ : FloerParameterFiber T p q k δ :=
    ⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let c₀ := g.toTrivialization.srcRef.choice
  let P := c₀.patch j
  let V := P.region
  let base : T.M := P.base
  let dim : ℕ := P.dim
  let fr : T.E ≃L[ℝ] (Fin dim → ℝ) := P.frame
  let u₁ : FloerCylinderMap T p q := x₁.1.castMap
  have hk : 4 ≤ k := le_trans (by norm_num) hs₀.1
  have hu₁_w : u₁.weighted k δ := cast_weighted x₁.1
  have hu₀_inV : u₀.inPatch base V := P.inPatch
  have hu₁_inV : u₁.inPatch base V := cast_patch_inPatch (g.same_src_choice x₁) j
  -- Step 1: Thicken V ⊂⊂ U_mid ⊂⊂ U_big inside O_src
  let O_src : Set PlaneCoord :=
    (u₀.outward true ⁻¹' (extChartAt T.I base).source) ∩
    (u₁.outward true ⁻¹' (extChartAt T.I base).source)
  have hO_src_open : IsOpen O_src :=
    ((isOpen_extChartAt_source base).preimage (FloerEndMap.Tube.outward_cont u₀ true)).inter
      ((isOpen_extChartAt_source base).preimage (FloerEndMap.Tube.outward_cont u₁ true))
  have hclV_sub : closure V ⊆ O_src := fun y hy => ⟨hu₀_inV hy, hu₁_inV hy⟩
  obtain ⟨U_mid, hU_mid_open, hV_U_mid, hU_mid_O⟩ :=
    exists_relCompact_thickening P.isCompact_closure hO_src_open hclV_sub
  obtain ⟨U_big, hU_big_open, hU_mid_U_big, hU_big_O⟩ :=
    exists_relCompact_thickening hU_mid_O.1 hO_src_open hU_mid_O.2
  have hu₀_inMid : u₀.inPatch base U_mid := fun y hy => (hU_mid_O.2 hy).1
  have hu₁_inMid : u₁.inPatch base U_mid := fun y hy => (hU_mid_O.2 hy).2
  have hu₁_inBig : u₁.inPatch base U_big := fun y hy => (hU_big_O.2 hy).2
  -- Step 2: Smooth multiplier Φ_patch on open W_patch
  let toE₁ := patchToE₁ fr
  let toE₂ := patchToE₂ fr
  let W_patch := patchDom g.transport base fr
  have hW_open : IsOpen W_patch := isOpen_patchDom g.transport base fr
  let Φ_patch := patchPhi g.transport base fr
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ_patch W_patch := contDiffOn_patchPhi g.transport base fr
  -- Step 3: Compact set K₀ and thickening K ⊆ W_patch
  let f₁ : PlaneCoord → Fin (dim + dim) → ℝ :=
    fun y => pairEquiv dim (u₀.coord base fr y, u₁.coord base fr y)
  have hu₀_cont : ContinuousOn (u₀.coord base fr) (closure U_mid) :=
    fr.continuous.comp_continuousOn
      ((continuousOn_extChartAt base).comp (FloerEndMap.Tube.outward_cont u₀ true).continuousOn
        hu₀_inMid)
  have hu₁_cont : ContinuousOn (u₁.coord base fr) (closure U_mid) :=
    fr.continuous.comp_continuousOn
      ((continuousOn_extChartAt base).comp (FloerEndMap.Tube.outward_cont u₁ true).continuousOn
        hu₁_inMid)
  have hf₁_cont : ContinuousOn f₁ (closure U_mid) :=
    (pairEquiv dim).continuous.comp_continuousOn (hu₀_cont.prod hu₁_cont)
  let K₀ : Set (ℝ × (Fin (dim + dim) → ℝ)) := (fun y => (y 0, f₁ y)) '' closure U_mid
  have hK₀_comp : IsCompact K₀ :=
    hU_mid_O.1.image_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn.prod hf₁_cont)
  have hK₀_sub : K₀ ⊆ W_patch := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : toE₁ (y 0, f₁ y) = extChartAt T.I base (u₀.outward true y) := by
      simp [toE₁, patchToE₁, f₁, FloerCylinderMap.coord]
    have h2 : toE₂ (y 0, f₁ y) = extChartAt T.I base (u₁.outward true y) := by
      simp [toE₂, patchToE₂, f₁, FloerCylinderMap.coord]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show toE₁ (y 0, f₁ y) ∈ (extChartAt T.I base).target
      rw [h1]; exact (extChartAt T.I base).map_source (hu₀_inMid hy)
    · show toE₂ (y 0, f₁ y) ∈ (extChartAt T.I base).target
      rw [h2]; exact (extChartAt T.I base).map_source (hu₁_inMid hy)
    · show ((extChartAt T.I base).symm (toE₁ (y 0, f₁ y)),
        (extChartAt T.I base).symm (toE₂ (y 0, f₁ y))) ∈ g.transport.diagNbhd
      rw [h1, h2, (extChartAt T.I base).left_inv (hu₀_inMid hy),
        (extChartAt T.I base).left_inv (hu₁_inMid hy)]
      exact g.inDiagNbhd x₁ y
  obtain ⟨r, hr, hK_comp, hK_sub⟩ := exists_compact_cthickening hW_open hK₀_comp hK₀_sub
  set K : Set (ℝ × (Fin (dim + dim) → ℝ)) := Metric.cthickening r K₀
  -- Step 4: Extra patch bound on U_mid
  let P_mid : FloerPatch x₀.1.raw :=
    { base := base
      dim := dim
      frame := fr
      region := U_mid
      isOpen_region := hU_mid_open
      isCompact_closure := hU_mid_O.1
      inPatch := hu₀_inMid }
  obtain ⟨C_ext, hC_ext_nn, hC_ext⟩ :=
    extra_patches_bound g.toTrivialization.srcRef (fun _ : Fin 1 => P_mid)
  -- Step 5: Apply hl and Topo.embed
  set ε₁ : ℝ := ε / (C_ext + 1)
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith)
  have hf₁_sob : ∀ i : Fin (dim + dim), IsChartSobolev U_mid k 2 (fun y => f₁ y i) := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · have h := hw₀.1 base U_mid hU_mid_open hU_mid_O.1 hu₀_inMid dim fr a
      convert h using 1
      funext y
      exact pairEquiv_apply_castAdd _ _ a
    · have h := hu₁_w.1 base U_mid hU_mid_open hU_mid_O.1 hu₁_inMid dim fr a
      convert h using 1
      funext y
      exact pairEquiv_apply_natAdd _ _ a
  set R : ℝ≥0∞ := ∑ i : Fin (dim + dim), chartSobolevENorm U_mid k 2 (fun y => f₁ y i)
  have hR_ne_top : R ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ =>
      lt_top_iff_ne_top.2 (chartSobolevENorm_ne_top_of_isChartSobolev (hf₁_sob i))).ne
  obtain ⟨η₁, hη₁, hloc_mult⟩ := hl (dim + dim) dim dim k hk U_mid V hU_mid_open P.isOpen_region hV_U_mid
    W_patch K hW_open hK_comp hK_sub Φ_patch hΦ_smooth R hR_ne_top ε₁ hε₁
  obtain ⟨C_emb, hC_emb, hemb⟩ := FloerEndMap.Topo.embed (k := k) hU_big_open hU_mid_open hU_mid_U_big hk
  set η : ℝ := min (η₁ / (dim + 1)) (r / (C_emb + 1))
  have hη : 0 < η := lt_min (div_pos hη₁ (by positivity)) (div_pos hr (by linarith))
  -- Step 6: Build open neighborhood O in FloerOperatorTopology
  refine ⟨fiberCoreSet u₁ base U_big dim fr η,
    isOpen_fiberCoreSet hu₁_w base U_big hU_big_open hU_big_O.1 hu₁_inBig dim fr hη,
    mem_fiberCoreSet_self base U_big hu₁_inBig dim fr hη, ?_⟩
  intro x hxO ξ hξ
  exact patch_diff_estimate hs₀ hw₀ g x₁ j hε hU_mid_open hU_big_open hU_mid_O.1
    hV_U_mid hU_mid_U_big hu₀_inMid hu₁_inMid hu₁_inBig hr hC_ext_nn hC_emb hη₁ hη
    (min_le_left _ _) (min_le_right _ _)
    (fun ξ' hξ' => hC_ext ξ' hξ' 0) hemb K
    (fun z₁ z₂ ⟨y, hy, hz₂⟩ hdist =>
      Metric.mem_cthickening_of_dist_le z₁ z₂ r K₀ ⟨y, hy, hz₂.symm⟩ hdist)
    hloc_mult x hxO ξ hξ

/-- Continuity of the `j`-th source patch norm at `x₁ ∈ U`. -/
theorem patch_diff_continuous (hl : FloerLocalMultiplierContinuity)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ : FloerParameterFiber T p q k δ} {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x₀ U) (x₁ : U)
    (j : Fin g.toTrivialization.srcRef.choice.m) {ε : ℝ} (hε : 0 < ε) :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    let c₀ := g.toTrivialization.srcRef.choice
    let base := x₀.castPoint (c₀.patch j).base
    let dim := (c₀.patch j).dim
    let fr : T.E ≃L[ℝ] (Fin dim → ℝ) := x₀.targetEquiv.symm.trans (c₀.patch j).frame
    ∃ O : Set (FloerParameterFiber T p q k δ), IsOpen O ∧ x₁.1 ∈ O ∧
      ∀ (x : U), x.1 ∈ O → ∀ (ξ : FloerAlong x₀.1.raw), ξ ∈ c₀.sourceCarrier →
        let ζx : PlaneCoord → T.E := fun y =>
          x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
        let ζ₁ : PlaneCoord → T.E := fun y =>
          x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
        chartSobolevNormVec (c₀.patch j).region k 2
          (castPatchExpr x.1.castMap base dim fr ζx -
           castPatchExpr x₁.1.castMap base dim fr ζ₁) ≤ ε * c₀.sourceNorm ξ := by
  rcases x₀ with ⟨⟨⟨T₀, p₀, q₀, P₀, u₀, k₀, δ₀, hs₀⟩, hw₀⟩, hT₀, hp₀, hq₀, hk₀, hδ₀⟩
  change T₀ = T at hT₀; cases hT₀
  change HEq p₀ p at hp₀; cases eq_of_heq hp₀
  change HEq q₀ q at hq₀; cases eq_of_heq hq₀
  change k₀ = k at hk₀; cases hk₀
  change δ₀ = δ at hδ₀; cases hδ₀
  exact patch_diff_continuous_aux hl hs₀ hw₀ g x₁ j hε

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src
end

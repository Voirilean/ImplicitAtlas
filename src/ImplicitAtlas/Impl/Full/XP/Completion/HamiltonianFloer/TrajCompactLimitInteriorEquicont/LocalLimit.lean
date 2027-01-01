import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont.DiscLift
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic

/-!
# Interior and bubble-neck equicontinuity via `FloerGraphTarget`

Adapts `GW.GromovBubbling.Neck.Basic` to lifted `GT.J_big`-holomorphic maps on a
universal `CurvePatch 0 (2 + S.r)`, proving pointwise value uniqueness (`interior_local_limit`)
and local equicontinuity (`interior_equicont`) around every punctured point `q₀ ∈ Dom.tree.puncturedNorm i`.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

private lemma firstCountable_of_normed (H : Type*) [NormedAddCommGroup H] :
    FirstCountableTopology H := inferInstance

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Pointwise limit equality in `GT.X_big` (and hence in `X`) for two sequences converging to the
same point `y₀` of a holomorphic `CurvePatch 0 (2 + S.r)` over a punctured limit point `q₀`. -/
theorem interior_local_limit_on_patch
    {C : DM.CurveMetrics} (hcf : GW.ContinuousFibres C)
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} (hDC : D.curves = C)
    {x : ℕ → FloerModuli σ γm γp} {S : FloerMarkedSeq D x}
    (hNC : S.NoConcentration)
    (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom)
    (GT : FloerGraphTarget σ)
    (i : Fin Dom.k) (q₀ : Dom.tree.Preimage) (hq₀ : q₀ ∈ Dom.tree.puncturedNorm i)
    (hsr : stableRange 0 (2 + S.r))
    (P : CurvePatch 0 (2 + S.r)) (hP : CurvePatchHolomorphic P)
    (htc : letI := D.curves.points 0 (2 + S.r); Continuous P.total)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (Z W : ∀ j, (S.rep (ML.seq (φ j))).1.2.tree.Preimage)
    (hZdom : ∀ j, (Z j).2 ∈ AN.cylinderDomain (S.rep (ML.seq (φ j))).1.2.tree.main
      (S.rep (ML.seq (φ j))).1.2.tree.negEnd (S.rep (ML.seq (φ j))).1.2.tree.posEnd
      ((S.rep (ML.seq (φ j))).1.2.tree.pieceOf (Z j).1) (Z j).1)
    (hWdom : ∀ j, (W j).2 ∈ AN.cylinderDomain (S.rep (ML.seq (φ j))).1.2.tree.main
      (S.rep (ML.seq (φ j))).1.2.tree.negEnd (S.rep (ML.seq (φ j))).1.2.tree.posEnd
      ((S.rep (ML.seq (φ j))).1.2.tree.pieceOf (W j).1) (W j).1)
    (y₀ : P.T) (hy₀ : P.total y₀ = Dom.L_lim.point q₀)
    (zt wt : ℕ → P.T)
    (hzt : Tendsto zt atTop (𝓝 y₀)) (hwt : Tendsto wt atTop (𝓝 y₀))
    (hfib : ∀ j, P.F.proj (wt j) = P.F.proj (zt j))
    (e : ∀ j, MarkedCurve.Iso (P.obj (P.F.proj (zt j))).val (S.L (ML.seq (φ j))).markedCurve.val)
    (heZ : ∀ j, ∀ h : P.F.proj (zt j) = P.F.proj (zt j),
      (e j).hom ((P.realise _).symm ⟨zt j, h⟩) =
        (S.L (ML.seq (φ j))).presentation.curve.symm
          ((S.rep (ML.seq (φ j))).1.2.tree.curveMk (Z j)))
    (heW : ∀ᶠ j in atTop, ∀ h : P.F.proj (wt j) = P.F.proj (zt j),
      (e j).hom ((P.realise _).symm ⟨wt j, h⟩) =
        (S.L (ML.seq (φ j))).presentation.curve.symm
          ((S.rep (ML.seq (φ j))).1.2.tree.curveMk (W j)))
    (Pz Pw : X)
    (hPz : Tendsto (fun j => (S.rep (ML.seq (φ j))).1.2.building.value (Z j)) atTop (𝓝 Pz))
    (hPw : Tendsto (fun j => (S.rep (ML.seq (φ j))).1.2.building.value (W j)) atTop (𝓝 Pw)) :
    Pz = Pw := by
  haveI : FirstCountableTopology GT.E_big := firstCountable_of_normed GT.E_big
  haveI : FirstCountableTopology GT.X_big := firstCountable_of_charts GT.E_big
  classical
  letI := D.curves.points 0 (2 + S.r)
  haveI := M.compact
  haveI := M.hausdorff
  haveI := GT.M_big.compact
  haveI := GT.M_big.hausdorff
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : Nonempty X := ⟨Pz⟩
  have hL : LocalFacts GT.J_big :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic.proved GT.M_big GT.J_big
  obtain ⟨δm, Cm, hδm, hCm, hmv⟩ := hL.meanValue
  obtain ⟨δn, hδn, hneck⟩ := hL.neck
  set η_real : ℝ := min δm δn with hη_real
  have hη_pos : 0 < η_real := lt_min hδm hδn
  set η : ℝ≥0∞ := ENNReal.ofReal η_real with hη
  have hηm : η ≤ ENNReal.ofReal δm := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hηn : η ≤ ENNReal.ofReal δn := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  -- Choose `ε < 1/2` small enough that `GT.C_upper * (2 * ε)^2 ≤ η_real / 2`
  set ε : ℝ := min (1 / 4) (Real.sqrt (η_real / (8 * GT.C_upper))) with hεdef
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.2 (by
    have := GT.C_upper_pos; positivity))
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_sq : (2 * ε) ^ 2 ≤ η_real / (2 * GT.C_upper) := by
    have h1 : ε ≤ Real.sqrt (η_real / (8 * GT.C_upper)) := min_le_right _ _
    have h2 : ε ^ 2 ≤ η_real / (8 * GT.C_upper) := by
      have hsq := mul_self_le_mul_self hε_pos.le h1
      rw [← sq, Real.mul_self_sqrt (by have := GT.C_upper_pos; positivity)] at hsq
      exact hsq
    calc (2 * ε) ^ 2 = 4 * ε ^ 2 := by ring
      _ ≤ 4 * (η_real / (8 * GT.C_upper)) := by linarith
      _ = η_real / (2 * GT.C_upper) := by ring
  -- No-concentration ball for `η_real / (2 * GT.C_upper)`
  set η_f : ℝ := η_real / (2 * GT.C_upper) with hηf
  have hηf_pos : 0 < η_f := by have := GT.C_upper_pos; positivity
  obtain ⟨δ_nc, hδ_nc, hE_nc⟩ := hNC (ENNReal.ofReal η_f) (ENNReal.ofReal_pos.2 hηf_pos)
  -- Domain cylinder localization ball for `ε`
  obtain ⟨δ_cyl, hδ_cyl, hCyl_ev⟩ := near_punctured_cylinder_bound hcf hDC Dom ML i q₀ hq₀ hε_pos
  set δ : ℝ := min δ_nc δ_cyl with hδdef
  have hδ_pos : 0 < δ := lt_min hδ_nc hδ_cyl
  have hE_bound : ENNReal.ofReal GT.C_upper * (ENNReal.ofReal η_f + ENNReal.ofReal ((2 * ε) ^ 2)) ≤ η := by
    rw [← ENNReal.ofReal_add hηf_pos.le (by positivity),
      ← ENNReal.ofReal_mul GT.C_upper_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : η_f + (2 * ε) ^ 2 ≤ η_real / GT.C_upper := by
      have : η_f + η_f = η_real / GT.C_upper := by simp only [hηf]; ring
      linarith
    calc GT.C_upper * (η_f + (2 * ε) ^ 2)
        ≤ GT.C_upper * (η_real / GT.C_upper) :=
          mul_le_mul_of_nonneg_left hsum GT.C_upper_pos.le
      _ = η_real := mul_div_cancel₀ η_real GT.C_upper_pos.ne'
  set t₀ : AN.AngleCircle := (Dom.tree.cylinder i q₀.1 q₀.2).1 with ht₀
  set s₀ : ℝ := (Dom.tree.cylinder i q₀.1 q₀.2).2 with hs₀
  -- Reference `s`-coordinate and Morse parameter lift for each term `j`
  let i_j : ∀ j, Fin (S.rep (ML.seq (φ j))).1.1 := fun j => Dom.pieceIdx (ML.ψ₂ (φ j)) i
  let s₀_j : ℕ → ℝ := fun j => Dom.sShift (ML.ψ₂ (φ j)) i + s₀
  have hθ_ex : ∀ j, ∃ θ : GT.T_param,
      GT.paramMap θ = (S.rep (ML.seq (φ j))).1.2.line.line (i_j j) (s₀_j j) :=
    fun j => GT.paramMap_surj _
  choose θ hθ using hθ_ex
  -- Lifted maps on the fibres into `GT.X_big`
  set U : ℕ → P.T → GT.X_big := fun j y =>
    if h : P.F.proj y = P.F.proj (zt j) then
      let ptC := (S.L (ML.seq (φ j))).presentation.curve
        ((e j).hom ((P.realise _).symm ⟨y, h⟩))
      GT.mkPoint
        (uCurve (S.rep (ML.seq (φ j))).1.2.tree (S.rep (ML.seq (φ j))).1.2.building.map ptC)
        (cylCurve (S.rep (ML.seq (φ j))).1.2.tree ptC).1
        ((cylCurve (S.rep (ML.seq (φ j))).1.2.tree ptC).2 - s₀_j j)
        (θ j)
    else
      GT.mkPoint ((S.rep (ML.seq (φ j))).1.2.building.value (Z j)) t₀ 0 (θ j) with hU
  have hUv : ∀ j y (h : P.F.proj y = P.F.proj (zt j)),
      let ptC := (S.L (ML.seq (φ j))).presentation.curve
        ((e j).hom ((P.realise _).symm ⟨y, h⟩))
      U j y = GT.mkPoint
        (uCurve (S.rep (ML.seq (φ j))).1.2.tree (S.rep (ML.seq (φ j))).1.2.building.map ptC)
        (cylCurve (S.rep (ML.seq (φ j))).1.2.tree ptC).1
        ((cylCurve (S.rep (ML.seq (φ j))).1.2.tree ptC).2 - s₀_j j)
        (θ j) := fun j y h => dif_pos h
  have hproj_Uz : ∀ j, GT.projX (U j (zt j)) = (S.rep (ML.seq (φ j))).1.2.building.value (Z j) := by
    intro j
    rw [hUv j (zt j) rfl, GT.projX_mkPoint, heZ j rfl, Homeomorph.apply_symm_apply,
      uCurve_curveMk _ _ (S.rep (ML.seq (φ j))).1.2.building.map_node (Z j) (hZdom j)]
    rfl
  have hproj_Uw : ∀ᶠ j in atTop,
      GT.projX (U j (wt j)) = (S.rep (ML.seq (φ j))).1.2.building.value (W j) := by
    filter_upwards [heW] with j hj
    rw [hUv j (wt j) (hfib j), GT.projX_mkPoint, hj (hfib j), Homeomorph.apply_symm_apply,
      uCurve_curveMk _ _ (S.rep (ML.seq (φ j))).1.2.building.map_node (W j) (hWdom j)]
    rfl
  -- Extract a subsequence along which `U j (zt j) → Qz` and `U j (wt j) → Qw` in `GT.X_big`
  obtain ⟨Qz, -, α1, hα1, hQz⟩ := (isCompact_univ (X := GT.X_big)).tendsto_subseq
    (x := fun j => U j (zt j)) (fun _ => Set.mem_univ _)
  obtain ⟨Qw, -, α2, hα2, hQw⟩ := (isCompact_univ (X := GT.X_big)).tendsto_subseq
    (x := fun j => U (α1 j) (wt (α1 j))) (fun _ => Set.mem_univ _)
  set α : ℕ → ℕ := fun k => α1 (α2 k) with hαdef
  have hαt : Tendsto α atTop atTop := (hα1.comp hα2).tendsto_atTop
  have hQz' : Tendsto (fun k => U (α k) (zt (α k))) atTop (𝓝 Qz) :=
    hQz.comp hα2.tendsto_atTop
  have hQw' : Tendsto (fun k => U (α k) (wt (α k))) atTop (𝓝 Qw) := hQw
  -- Suffices to show `Qz = Qw`, since `GT.projX Qz = Pz` and `GT.projX Qw = Pw`
  suffices hQeq : Qz = Qw by
    have h1 : GT.projX Qz = Pz :=
      tendsto_nhds_unique ((GT.projX_smooth.continuous.tendsto Qz).comp hQz')
        ((hPz.comp hαt).congr fun k => (hproj_Uz (α k)).symm)
    have h2 : GT.projX Qw = Pw :=
      tendsto_nhds_unique ((GT.projX_smooth.continuous.tendsto Qw).comp hQw')
        ((hPw.comp hαt).congr' ((hαt.eventually hproj_Uw).mono fun k hk => hk.symm))
    rw [← h1, ← h2, hQeq]
  -- Eventual no-concentration and cylinder localization along `α`
  have hE_α : ∀ᶠ k in atTop,
      floerEnergyOn σ (S.rep (ML.seq (φ (α k)))).1.2.toData
        {q | dist ((S.L (ML.seq (φ (α k)))).point q) (P.total y₀) < δ} ≤
        ENNReal.ofReal η_f := by
    have h1 := ((ML.seq_strictMono.tendsto_atTop).comp (hφ.comp hαt)).eventually hE_nc
    filter_upwards [h1] with k hk
    refine (floerEnergyOn_mono σ _ fun q hq => ?_).trans
      ((floerEnergyOn_le_floerActivityOn σ _ _).trans (hk (P.total y₀)))
    exact lt_of_lt_of_le (show dist _ _ < δ from hq) (min_le_left _ _)
  have hCyl_α : ∀ᶠ k in atTop,
      ∀ q : (S.rep (ML.seq (φ (α k)))).1.2.tree.Preimage,
        dist ((S.L (ML.seq (φ (α k)))).point q) (P.total y₀) < δ →
        q.2 ∈ AN.cylinderDomain (S.rep (ML.seq (φ (α k)))).1.2.tree.main
          (S.rep (ML.seq (φ (α k)))).1.2.tree.negEnd
          (S.rep (ML.seq (φ (α k)))).1.2.tree.posEnd
          ((S.rep (ML.seq (φ (α k)))).1.2.tree.pieceOf q.1) q.1 ∧
        (S.rep (ML.seq (φ (α k)))).1.2.tree.pieceOf q.1 = i_j (α k) ∧
        dist (((S.rep (ML.seq (φ (α k)))).1.2.tree.cylinder
            ((S.rep (ML.seq (φ (α k)))).1.2.tree.pieceOf q.1) q.1 q.2).1) t₀ < ε ∧
        |((S.rep (ML.seq (φ (α k)))).1.2.tree.cylinder
            ((S.rep (ML.seq (φ (α k)))).1.2.tree.pieceOf q.1) q.1 q.2).2 - s₀_j (α k)| < ε := by
    have h1 := (hφ.comp hαt).eventually hCyl_ev
    filter_upwards [h1] with k hk q hq
    rw [hy₀] at hq
    exact hk q (lt_of_lt_of_le hq (min_le_right _ _))
  -- Continuity of `t ↦ U (α k) (Φ t)` on any set mapped into the `δ`-ball around `P.total y₀`
  have hUc : ∀ (k) (Φ : ℂ → P.T) (D0 : Set ℂ),
      (∀ q : (S.rep (ML.seq (φ (α k)))).1.2.tree.Preimage,
        dist ((S.L (ML.seq (φ (α k)))).point q) (P.total y₀) < δ →
        q.2 ∈ AN.cylinderDomain (S.rep (ML.seq (φ (α k)))).1.2.tree.main
          (S.rep (ML.seq (φ (α k)))).1.2.tree.negEnd
          (S.rep (ML.seq (φ (α k)))).1.2.tree.posEnd
          ((S.rep (ML.seq (φ (α k)))).1.2.tree.pieceOf q.1) q.1) →
      ContinuousOn Φ D0 →
      (∀ t ∈ D0, P.F.proj (Φ t) = P.F.proj (zt (α k))) →
      (∀ t ∈ D0, dist (P.total (Φ t)) (P.total y₀) < δ) →
      ContinuousOn (fun t => U (α k) (Φ t)) D0 := by
    intro k Φ D0 hcyl_k hΦc hfibre hdist
    set a_k := (S.rep (ML.seq (φ (α k)))).1.2
    set L_k := S.L (ML.seq (φ (α k)))
    rw [continuousOn_iff_continuous_restrict]
    let ptC_fn : D0 → a_k.tree.Curve := fun t =>
      L_k.presentation.curve ((e (α k)).hom ((P.realise _).symm ⟨Φ t.1, hfibre t.1 t.2⟩))
    have hptC_cont : Continuous ptC_fn :=
      L_k.presentation.curve.continuous.comp ((e (α k)).toHomeomorph.continuous.comp
        ((P.realise _).symm.continuous.comp
          ((continuousOn_iff_continuous_restrict.1 hΦc).subtype_mk _)))
    have hptC_mem : ∀ t : D0, ptC_fn t ∈ (Set.range a_k.tree.markPoint)ᶜ := by
      intro t
      obtain ⟨q, hq⟩ := Quotient.exists_rep (ptC_fn t)
      change a_k.tree.curveMk q = ptC_fn t at hq
      rw [← hq]
      refine (mem_cylinderDomain_iff_not_range a_k.tree q).mp (hcyl_k q ?_)
      have hLpt : L_k.point q = P.total (Φ t.1) := by
        unfold FloerAuxMarks.point
        rw [hq]
        change intoUniversal L_k.markedCurve
          (L_k.presentation.curve.symm (L_k.presentation.curve
            ((e (α k)).hom ((P.realise _).symm ⟨Φ t.1, hfibre t.1 t.2⟩)))) = P.total (Φ t.1)
        rw [Homeomorph.symm_apply_apply, Basic.total_eq P (Φ t.1) _ (hfibre t.1 t.2)]
        exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + S.r)))
          (a := ⟨P.obj _, (P.realise _).symm ⟨Φ t.1, hfibre t.1 t.2⟩⟩)
          (b := ⟨L_k.markedCurve, (e (α k)).hom ((P.realise _).symm ⟨Φ t.1, hfibre t.1 t.2⟩)⟩)
          ⟨(e (α k)).hom, ⟨e (α k), rfl⟩, (e (α k)).hom_mark, rfl⟩).symm
      rw [hLpt]
      exact hdist t.1 t.2
    have hu_cont : Continuous (fun t : D0 => uCurve a_k.tree a_k.building.map (ptC_fn t)) :=
      (continuousOn_uCurve a_k.tree L_k.presentation a_k.building.map a_k.building.map_node
        (fun i' c' hc' => (a_k.building.map_smooth i' c' hc').continuousOn)).comp_continuous
        hptC_cont hptC_mem
    have hcyl_cont : Continuous (fun t : D0 => cylCurve a_k.tree (ptC_fn t)) :=
      (continuousOn_cylCurve a_k.tree L_k.presentation).comp_continuous hptC_cont hptC_mem
    have hmk : Continuous (fun t : D0 =>
        GT.mkPoint (uCurve a_k.tree a_k.building.map (ptC_fn t))
          (cylCurve a_k.tree (ptC_fn t)).1
          ((cylCurve a_k.tree (ptC_fn t)).2 - s₀_j (α k))
          (θ (α k))) :=
      GT.mkPoint_cont.comp (hu_cont.prod_mk
        ((continuous_fst.comp hcyl_cont).prod_mk
          (((continuous_snd.comp hcyl_cont).sub continuous_const).prod_mk continuous_const)))
    refine hmk.congr fun t => (hUv (α k) (Φ t.1) (hfibre t.1 t.2)).symm
  -- Holomorphy and energy bound on discs / annuli in `NodalSmooth P`
  have disc : ∀ (Φ : ℕ → ℂ → P.T) (D0 : ℕ → Set ℂ),
      (∀ᶠ k in atTop, IsOpen (D0 k) ∧ IsPreconnected (D0 k) ∧
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S.r)) ω (Φ k) (D0 k) ∧
        Set.InjOn (Φ k) (D0 k) ∧
        (∀ t ∈ D0 k, P.F.proj (Φ k t) = P.F.proj (zt (α k)) ∧ Φ k t ∈ NodalSmooth P) ∧
        ∀ t ∈ D0 k, dist (P.total (Φ k t)) (P.total y₀) < δ) →
      ∀ᶠ k in atTop, HolomorphicOn GT.J_big (fun t => U (α k) (Φ k t)) (D0 k) ∧
        localEnergy GT.J_big (fun t => U (α k) (Φ k t)) (D0 k) ≤ η := by
    intro Φ D0 h
    filter_upwards [h, hE_α, hCyl_α] with k hk hkE hkC
    obtain ⟨h1, h1c, h2, h3, h4, h5⟩ := hk
    have hd := floer_disc_data GT (S.rep (ML.seq (φ (α k)))).1.2 (S.L (ML.seq (φ (α k))))
      P hP _ (e (α k)) (Φ k) (D0 k) h1 h1c h2 h3 h4 (i_j (α k)) (s₀_j (α k)) (θ (α k))
      (hθ (α k)) t₀ ε hε_pos hε_half
      (fun q ⟨t, ht, hqt⟩ => hkC q (hqt ▸ h5 t ht))
      (fun t => U (α k) (Φ k t)) (fun t _ ht => hUv (α k) _ ht)
    refine ⟨hd.1, hd.2.trans ((mul_le_mul_left' (add_le_add_right
      ((floerEnergyOn_mono σ _ ?_).trans hkE) _) _).trans hE_bound)⟩
    rintro q ⟨t, ht, hqt⟩
    show dist _ (P.total y₀) < δ
    rw [hqt]
    exact h5 t ht
  -- Re-index `zt, wt` along `α`
  set zt' : ℕ → P.T := fun k => zt (α k) with hzt'
  set wt' : ℕ → P.T := fun k => wt (α k) with hwt'
  have hzt't : Tendsto zt' atTop (𝓝 y₀) := hzt.comp hαt
  have hwt't : Tendsto wt' atTop (𝓝 y₀) := hwt.comp hαt
  have hfib' : ∀ k, P.F.proj (wt' k) = P.F.proj (zt' k) := fun k => hfib (α k)
  have hb0 : Tendsto (fun k => P.F.proj (zt' k)) atTop (𝓝 (P.F.proj y₀)) :=
    (P.F.proj_continuous.tendsto y₀).comp hzt't
  by_cases hsm : y₀ ∈ NodalSmooth P
  · obtain ⟨Φ, τ, V, B0, r, hr, hVo, hyV, hB0o, hbB0, hτc, hτ0, hΦc, hΦ0, hinv, hfam⟩ :=
      exists_smooth_coords P y₀ hsm
    have h1 : ∀ᶠ q : P.B × ℂ in 𝓝 (P.F.proj y₀, 0),
        dist (P.total (Φ q.1 q.2)) (P.total y₀) < δ := by
      have h2 : ContinuousAt (fun q : P.B × ℂ => P.total (Φ q.1 q.2)) (P.F.proj y₀, 0) :=
        htc.continuousAt.comp hΦc
      have h3 := h2.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ_pos)
      simpa only [hΦ0, Set.preimage, Metric.mem_ball] using h3
    rw [nhds_prod_eq] at h1
    obtain ⟨pb, hpb, pt, hpt, hprod⟩ := eventually_prod_iff.1 h1
    obtain ⟨r2, hr2, hr2t⟩ := Metric.eventually_nhds_iff.1 hpt
    set r1 : ℝ := min r r2 with hr1
    have hr1p : 0 < r1 := lt_min hr hr2
    have hr1c : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr1p.ne'
    have hscale : ∀ t ∈ Metric.ball (0 : ℂ) 1, ‖(r1 : ℂ) * t‖ < r1 := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1p.le]
      rw [mem_ball_zero_iff] at ht
      exact mul_lt_of_lt_one_right hr1p ht
    set v : ℕ → ℂ → GT.X_big := fun k t => U (α k) (Φ (P.F.proj (zt' k)) ((r1 : ℂ) * t)) with hv
    have hvd : ∀ᶠ k in atTop, HolomorphicOn GT.J_big (v k) (Metric.ball 0 1) ∧
        localEnergy GT.J_big (v k) (Metric.ball 0 1) ≤ η := by
      refine disc (fun k t => Φ (P.F.proj (zt' k)) ((r1 : ℂ) * t)) (fun _ => Metric.ball 0 1) ?_
      filter_upwards [hb0 (hB0o.mem_nhds hbB0), hb0.eventually hpb] with k hk hkb
      have hmap : Set.MapsTo (fun t : ℂ => (r1 : ℂ) * t) (Metric.ball 0 1) (Metric.ball 0 r) := by
        intro t ht
        rw [mem_ball_zero_iff]
        exact lt_of_lt_of_le (hscale t ht) (min_le_left _ _)
      obtain ⟨hf1, hf2, hf3⟩ := hfam _ hk
      refine ⟨Metric.isOpen_ball, (convex_ball 0 1).isPreconnected, ?_, ?_,
        fun t ht => hf1 _ (hmap ht), fun t ht => ?_⟩
      · exact hf2.comp ((contDiff_const.mul contDiff_id).contMDiff.contMDiffOn) hmap
      · intro s hs t ht h
        exact mul_left_cancel₀ hr1c (hf3 (hmap hs) (hmap ht) h)
      · refine hprod hkb (hr2t ?_)
        rw [dist_zero_right]
        exact lt_of_lt_of_le (hscale t ht) (min_le_right _ _)
    have coord : ∀ (yt : ℕ → P.T), Tendsto yt atTop (𝓝 y₀) →
        (∀ k, P.F.proj (yt k) = P.F.proj (zt' k)) →
        Tendsto (fun k => τ (yt k) / r1) atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, v k (τ (yt k) / r1) = U (α k) (yt k) := by
      intro yt hyt hfy
      constructor
      · have h := (hτc.tendsto.comp hyt).div_const (r1 : ℂ)
        rwa [hτ0, zero_div] at h
      · filter_upwards [hyt (hVo.mem_nhds hyV)] with k hk
        have h := hinv (yt k) hk
        rw [hfy k] at h
        simp only [hv, mul_div_cancel₀ _ hr1c, h]
    obtain ⟨hz1, hz2⟩ := coord zt' hzt't (fun _ => rfl)
    obtain ⟨hw1, hw2⟩ := coord wt' hwt't hfib'
    refine disc_limit GT.J_big hL hδm hCm hmv (v := v)
      (hvd.mono fun k hk => ⟨hk.1, hk.2.trans hηm⟩) hz1 hw1
      (hQz'.congr' (hz2.mono fun _ h => h.symm))
      (hQw'.congr' (hw2.mono fun _ h => h.symm))
  · obtain ⟨m, A, B, hyA, hA0, hAB, hAs, hAi, hBs, hBi, hid⟩ :=
      ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm 0 (2 + S.r) hsr (P.toData hP) y₀ hsm
    have h0t : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ A.target := hA0 ▸ A.map_source hyA
    have hA0s : A.symm 0 = y₀ := by
      rw [← hA0]
      exact A.left_inv hyA
    have h1 : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ × (Fin m → ℂ)), q ∈ A.target ∧
        dist (P.total (A.symm q)) (P.total y₀) < δ := by
      have h2 : ContinuousAt (fun q => P.total (A.symm q)) 0 :=
        htc.continuousAt.comp (A.continuousAt_symm h0t)
      have h3 := h2.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ_pos)
      refine Filter.Eventually.and (A.open_target.mem_nhds h0t) ?_
      simpa only [hA0s, Set.preimage, Metric.mem_ball] using h3
    obtain ⟨R, hR, hRt⟩ := Metric.eventually_nhds_iff.1 h1
    set r : ℝ := R / 2 with hr
    have hr0 : 0 < r := half_pos hR
    have hrR : r < R := half_lt_self hR
    have hball : ∀ (x y : ℂ) (s : Fin m → ℂ), ‖x‖ ≤ r → ‖y‖ ≤ r → ‖s‖ ≤ r →
        ((x, y, s) : ℂ × ℂ × (Fin m → ℂ)) ∈ A.target ∧
          dist (P.total (A.symm (x, y, s))) (P.total y₀) < δ := by
      intro x y s hx hy hs
      refine hRt ?_
      rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
      exact max_lt (lt_of_le_of_lt hx hrR)
        (max_lt (lt_of_le_of_lt hy hrR) (lt_of_le_of_lt hs hrR))
    have hfibre : ∀ k (q : ℂ × ℂ × (Fin m → ℂ)), q ∈ A.target →
        P.F.proj (zt' k) ∈ B.source → (q.1 * q.2.1, q.2.2) = B (P.F.proj (zt' k)) →
        P.F.proj (A.symm q) = P.F.proj (zt' k) := by
      intro k q hq hbk hqb
      have h2 := hid _ (A.map_target hq)
      rw [A.right_inv hq] at h2
      exact B.injOn (hAB (A.map_target hq)) hbk (h2.trans hqb)
    have hsmooth : ∀ q ∈ A.target, q.1 ≠ 0 ∨ q.2.1 ≠ 0 → A.symm q ∈ NodalSmooth P :=
      fun q hq h0 => mem_smooth_of_node P A B hAB hAi hBs hBi hid hq h0
    have hcz : Tendsto (fun k => A (zt' k)) atTop (𝓝 0) := by
      have h := (A.continuousAt hyA).tendsto.comp hzt't
      rwa [hA0] at h
    have hcw : Tendsto (fun k => A (wt' k)) atTop (𝓝 0) := by
      have h := (A.continuousAt hyA).tendsto.comp hwt't
      rwa [hA0] at h
    have hgood : ∀ᶠ k in atTop, zt' k ∈ A.source ∧ wt' k ∈ A.source ∧
        ‖(A (zt' k)).2.2‖ ≤ r := by
      have h2 : ∀ᶠ k in atTop, ‖(A (zt' k)).2.2‖ ≤ r := by
        have h3 : Tendsto (fun k => ‖(A (zt' k)).2.2‖) atTop (𝓝 0) := by
          have h4 := ((continuous_snd.comp continuous_snd).tendsto
            (0 : ℂ × ℂ × (Fin m → ℂ)) |>.comp hcz).norm
          change Tendsto (fun k => ‖(A (zt' k)).2.2‖) atTop (𝓝 ‖(0 : Fin m → ℂ)‖) at h4
          rwa [norm_zero] at h4
        exact h3.eventually (Iic_mem_nhds hr0)
      filter_upwards [hzt't (A.open_source.mem_nhds hyA), hwt't (A.open_source.mem_nhds hyA), h2]
        with k a1 a2 a3 using ⟨a1, a2, a3⟩
    have hsame : ∀ᶠ k in atTop, P.F.proj (zt' k) ∈ B.source ∧
        ((A (zt' k)).1 * (A (zt' k)).2.1, (A (zt' k)).2.2) = B (P.F.proj (zt' k)) ∧
        (A (wt' k)).1 * (A (wt' k)).2.1 = (A (zt' k)).1 * (A (zt' k)).2.1 ∧
        (A (wt' k)).2.2 = (A (zt' k)).2.2 := by
      filter_upwards [hgood] with k hk
      have h2 := hid _ hk.1
      have h3 := hid _ hk.2.1
      rw [show (P.toData hP).F.proj (wt' k) = (P.toData hP).F.proj (zt' k) from hfib' k, h2] at h3
      exact ⟨hAB hk.1, h2.symm, (congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
    have hfst : Continuous fun q : ℂ × ℂ × (Fin m → ℂ) => q.1 := continuous_fst
    have hsnd : Continuous fun q : ℂ × ℂ × (Fin m → ℂ) => q.2.1 :=
      continuous_fst.comp continuous_snd
    by_cases hτ : ∃ᶠ k in atTop, (A (zt' k)).1 * (A (zt' k)).2.1 = 0
    · -- Fibres keep a node: two branches joined at the node
      obtain ⟨ψ, hψ, hψ0⟩ := extraction_of_frequently_atTop hτ
      have hψt := hψ.tendsto_atTop
      set q : Bool → ℕ → ℂ → ℂ × ℂ × (Fin m → ℂ) := fun ib k t =>
        if ib then ((r : ℂ) * t, 0, (A (zt' k)).2.2) else (0, (r : ℂ) * t, (A (zt' k)).2.2) with hq
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
      have hnorm : ∀ t ∈ Metric.ball (0 : ℂ) 1, ‖(r : ℂ) * t‖ ≤ r := by
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        rw [mem_ball_zero_iff] at ht
        exact mul_le_of_le_one_right hr0.le ht.le
      have hqt : ∀ ib k, ‖(A (zt' k)).2.2‖ ≤ r → ∀ t ∈ Metric.ball (0 : ℂ) 1,
          q ib k t ∈ A.target ∧ dist (P.total (A.symm (q ib k t))) (P.total y₀) < δ := by
        intro ib k hs t ht
        have h0 : ‖(0 : ℂ)‖ ≤ r := by rw [norm_zero]; exact hr0.le
        cases ib
        · exact hball _ _ _ h0 (hnorm t ht) hs
        · exact hball _ _ _ (hnorm t ht) h0 hs
      have hqd : ∀ ib k, ContDiff ℂ ω (q ib k) := by
        intro ib k
        cases ib
        · exact contDiff_const.prod ((contDiff_const.mul contDiff_id).prod contDiff_const)
        · exact (contDiff_const.mul contDiff_id).prod (contDiff_const.prod contDiff_const)
      have hqi : ∀ ib k, Function.Injective (q ib k) := by
        intro ib k s t h
        cases ib
        · exact mul_left_cancel₀ hrc (congrArg (fun p : ℂ × ℂ × (Fin m → ℂ) => p.2.1) h)
        · exact mul_left_cancel₀ hrc (congrArg (fun p : ℂ × ℂ × (Fin m → ℂ) => p.1) h)
      have hbranch : ∀ ib : Bool, ∀ᶠ j in atTop,
          HolomorphicOn GT.J_big (fun t => U (α (ψ j)) (A.symm (q ib (ψ j) t))) (Metric.ball 0 1) ∧
          localEnergy GT.J_big (fun t => U (α (ψ j)) (A.symm (q ib (ψ j) t))) (Metric.ball 0 1) ≤ η := by
        intro ib
        have hfull : ∀ᶠ k in atTop, (A (zt' k)).1 * (A (zt' k)).2.1 = 0 →
            ContinuousOn (fun t => U (α k) (A.symm (q ib k t))) (Metric.ball 0 1) ∧
            IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) ∧
            IsPreconnected (Metric.ball (0 : ℂ) 1 \ {0}) ∧
            ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S.r)) ω (fun t => A.symm (q ib k t))
              (Metric.ball 0 1 \ {0}) ∧
            Set.InjOn (fun t => A.symm (q ib k t)) (Metric.ball 0 1 \ {0}) ∧
            (∀ t ∈ Metric.ball (0 : ℂ) 1 \ {0},
              P.F.proj (A.symm (q ib k t)) = P.F.proj (zt' k) ∧
              A.symm (q ib k t) ∈ NodalSmooth P) ∧
            ∀ t ∈ Metric.ball (0 : ℂ) 1 \ {0},
              dist (P.total (A.symm (q ib k t))) (P.total y₀) < δ := by
          filter_upwards [hgood, hsame, hCyl_α] with k hk hk' hkC h0
          have hs := hk.2.2
          have hmap : Set.MapsTo (q ib k) (Metric.ball 0 1) A.target :=
            fun t ht => (hqt ib k hs t ht).1
          have hfb : ∀ t ∈ Metric.ball (0 : ℂ) 1,
              P.F.proj (A.symm (q ib k t)) = P.F.proj (zt' k) := by
            intro t ht
            refine hfibre k _ (hmap ht) hk'.1 (Eq.trans ?_ hk'.2.1)
            rw [h0]
            cases ib <;> simp [hq]
          have hsymm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S.r)) ω
              (fun t => A.symm (q ib k t)) (Metric.ball 0 1) :=
            hAi.comp (hqd ib k).contMDiff.contMDiffOn hmap
          refine ⟨hUc k _ _ (fun p hp => (hkC p hp).1) hsymm.continuousOn hfb
              (fun t ht => (hqt ib k hs t ht).2),
            Metric.isOpen_ball.sdiff isClosed_singleton, isPreconnected_punctured_ball 1,
            hsymm.mono Set.diff_subset, ?_,
            fun t ht => ⟨hfb t ht.1, hsmooth _ (hmap ht.1) ?_⟩,
            fun t ht => (hqt ib k hs t ht.1).2⟩
          · intro s hs' t ht h
            exact hqi ib k (A.symm.injOn (hmap hs'.1) (hmap ht.1) h)
          · have ht0 : (r : ℂ) * t ≠ 0 := mul_ne_zero hrc ht.2
            cases ib
            · exact Or.inr ht0
            · exact Or.inl ht0
        filter_upwards [hψt.eventually hfull, hψt.eventually hE_α, hψt.eventually hCyl_α]
          with j hj hjE hjC
        obtain ⟨hc, ho, hpc, hs, hi, hfb, hd⟩ := hj (hψ0 j)
        have h := floer_disc_data GT (S.rep (ML.seq (φ (α (ψ j))))).1.2
          (S.L (ML.seq (φ (α (ψ j))))) P hP _ (e (α (ψ j))) _ _ ho hpc hs hi hfb
          (i_j (α (ψ j))) (s₀_j (α (ψ j))) (θ (α (ψ j))) (hθ (α (ψ j))) t₀ ε hε_pos hε_half
          (fun p ⟨t, ht, hpt⟩ => hjC p (hpt ▸ hd t ht))
          (fun t => U (α (ψ j)) (A.symm (q ib (ψ j) t)))
          (fun t _ ht => hUv (α (ψ j)) _ ht)
        refine holomorphicOn_of_punctured GT.J_big hL hc h.1 ENNReal.ofReal_lt_top
          (h.2.trans ((mul_le_mul_left' (add_le_add_right
            ((floerEnergyOn_mono σ _ ?_).trans hjE) _) _).trans hE_bound))
        rintro p ⟨t, ht, hpt⟩
        show dist _ (P.total y₀) < δ
        rw [hpt]
        exact hd t ht
      -- Node values converge along a further subsequence `χ`
      set Q : ℕ → GT.X_big := fun k => U (α k) (A.symm (0, 0, (A (zt' k)).2.2)) with hQ
      obtain ⟨q_node, -, χ, hχ, hQlim⟩ := (isCompact_univ (X := GT.X_big)).tendsto_subseq
        (x := fun j => Q (ψ j)) (fun _ => Set.mem_univ _)
      have hχt := hχ.tendsto_atTop
      have side : ∀ (yt : ℕ → P.T), Tendsto yt atTop (𝓝 y₀) →
          (∀ᶠ k in atTop, yt k ∈ A.source ∧ (A (yt k)).2.2 = (A (zt' k)).2.2) →
          (∀ᶠ j in atTop, (A (yt (ψ j))).1 * (A (yt (ψ j))).2.1 = 0) →
          ∀ R_pt : GT.X_big, Tendsto (fun k => U (α k) (yt k)) atTop (𝓝 R_pt) → R_pt = q_node := by
        intro yt hyt hgy hy0 R_pt hRlim
        have hct : Tendsto (fun k => A (yt k)) atTop (𝓝 0) := by
          have h := (A.continuousAt hyA).tendsto.comp hyt
          rwa [hA0] at h
        set br : ℕ → Bool := fun j => decide ((A (yt (ψ (χ j)))).2.1 = 0) with hbr
        obtain ⟨ib, ρ, hρ, hρi⟩ := exists_constant_subseq br
        have hρt := hρ.tendsto_atTop
        have hidx : Tendsto (fun j => ψ (χ (ρ j))) atTop atTop := hψt.comp (hχt.comp hρt)
        set xseq : ℕ → ℂ := fun j =>
          (if ib then (A (yt (ψ (χ (ρ j))))).1 else (A (yt (ψ (χ (ρ j))))).2.1) / r with hxseq
        have hx0 : Tendsto xseq atTop (𝓝 0) := by
          have h2 : Tendsto (fun j => if ib then (A (yt (ψ (χ (ρ j))))).1
              else (A (yt (ψ (χ (ρ j))))).2.1) atTop (𝓝 0) := by
            cases ib
            · exact ((hsnd.tendsto 0).comp hct).comp hidx
            · exact ((hfst.tendsto 0).comp hct).comp hidx
          have h3 := h2.div_const (r : ℂ)
          rwa [zero_div] at h3
        have hpts : ∀ᶠ j in atTop,
            A.symm (q ib (ψ (χ (ρ j))) (xseq j)) = yt (ψ (χ (ρ j))) := by
          filter_upwards [hidx.eventually hgy, (hχt.comp hρt).eventually hy0] with j hj hj0
          have hq' : q ib (ψ (χ (ρ j))) (xseq j) = A (yt (ψ (χ (ρ j)))) := by
            have hbk := hρi j
            simp only [hbr] at hbk
            simp only [hq, hxseq, mul_div_cancel₀ _ hrc]
            cases ib
            · have h2 : (A (yt (ψ (χ (ρ j))))).2.1 ≠ 0 := by simpa using hbk
              have h3 : (A (yt (ψ (χ (ρ j))))).1 = 0 :=
                (mul_eq_zero.1 hj0).resolve_right h2
              exact Prod.ext h3.symm (Prod.ext rfl hj.2.symm)
            · have h2 : (A (yt (ψ (χ (ρ j))))).2.1 = 0 := by simpa using hbk
              exact Prod.ext rfl (Prod.ext h2.symm hj.2.symm)
          rw [hq', A.left_inv hj.1]
        have hzero : ∀ j, A.symm (q ib (ψ (χ (ρ j))) 0) =
            A.symm (0, 0, (A (zt' (ψ (χ (ρ j))))).2.2) := by
          intro j; cases ib <;> simp [hq]
        refine disc_limit GT.J_big hL hδm hCm hmv
          (v := fun j t => U (α (ψ (χ (ρ j)))) (A.symm (q ib (ψ (χ (ρ j))) t)))
          (x := xseq) (x' := fun _ => 0) (P := R_pt) (Q := q_node) ?_ hx0 tendsto_const_nhds ?_ ?_
        · exact ((hχt.comp hρt).eventually (hbranch ib)).mono fun j hj => ⟨hj.1, hj.2.trans hηm⟩
        · refine (hRlim.comp hidx).congr' ?_
          filter_upwards [hpts] with j hj
          simp only [Function.comp_apply, hj]
        · refine (hQlim.comp hρt).congr fun j => ?_
          simp only [Function.comp_apply, hQ, hzero j]
      have hz0 : ∀ᶠ j in atTop, (A (zt' (ψ j))).1 * (A (zt' (ψ j))).2.1 = 0 :=
        Eventually.of_forall hψ0
      have hw0 : ∀ᶠ j in atTop, (A (wt' (ψ j))).1 * (A (wt' (ψ j))).2.1 = 0 := by
        filter_upwards [hψt.eventually hsame] with j hj
        rw [hj.2.2.1]; exact hψ0 j
      have hz := side zt' hzt't (hgood.mono fun k hk => ⟨hk.1, rfl⟩) hz0 Qz hQz'
      have hw := side wt' hwt't
        (by filter_upwards [hgood, hsame] with k hk hk' using ⟨hk.2.1, hk'.2.2.2⟩) hw0 Qw hQw'
      exact hz.trans hw.symm
    · -- Nodes are smoothed: both points lie deep in the neck
      have hτ' : ∀ᶠ k in atTop, (A (zt' k)).1 * (A (zt' k)).2.1 ≠ 0 := not_frequently.1 hτ
      set τ : ℕ → ℂ := fun k => (A (zt' k)).1 * (A (zt' k)).2.1 with hτd
      set ρ : ℕ → ℝ := fun k => ‖τ k‖ / r with hρ
      set Φ : ℕ → ℂ → P.T := fun k t => A.symm (t, τ k / t, (A (zt' k)).2.2) with hΦ
      set D0 : ℕ → Set ℂ := fun k => {t | ρ k < ‖t‖ ∧ ‖t‖ < r} with hD0
      have hvd : ∀ᶠ k in atTop, HolomorphicOn GT.J_big (fun t => U (α k) (Φ k t)) (D0 k) ∧
          localEnergy GT.J_big (fun t => U (α k) (Φ k t)) (D0 k) ≤ η := by
        refine disc Φ D0 ?_
        filter_upwards [hgood, hsame, hτ'] with k hk hk' hk0
        have hρ0 : 0 < ρ k := div_pos (norm_pos_iff.2 hk0) hr0
        have ht0 : ∀ t ∈ D0 k, t ≠ 0 := fun t ht => norm_pos_iff.1 (hρ0.trans ht.1)
        have hq : ∀ t ∈ D0 k, ((t, τ k / t, (A (zt' k)).2.2) : ℂ × ℂ × (Fin m → ℂ)) ∈ A.target ∧
            dist (P.total (Φ k t)) (P.total y₀) < δ := by
          intro t ht
          refine hball _ _ _ ht.2.le ?_ hk.2.2
          rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (ht0 t ht))]
          have h2 := ht.1
          rw [hρ] at h2
          have h3 := (div_lt_iff₀ hr0).1 h2
          rw [mul_comm]
          exact h3.le
        have hDo : IsOpen (D0 k) :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        have hqd : ContDiffOn ℂ ω (fun t : ℂ =>
            ((t, τ k / t, (A (zt' k)).2.2) : ℂ × ℂ × (Fin m → ℂ))) (D0 k) :=
          contDiffOn_id.prod ((contDiffOn_const.div contDiffOn_id ht0).prod contDiffOn_const)
        refine ⟨hDo, isPreconnected_annulus hρ0, hAi.comp hqd.contMDiffOn (fun t ht => (hq t ht).1),
          ?_, fun t ht => ⟨?_, hsmooth _ (hq t ht).1 (Or.inl (ht0 t ht))⟩,
          fun t ht => (hq t ht).2⟩
        · intro s hs t ht h
          exact congrArg Prod.fst (A.symm.injOn (hq s hs).1 (hq t ht).1 h)
        · refine hfibre k _ (hq t ht).1 hk'.1 (Eq.trans ?_ hk'.2.1)
          exact Prod.ext (mul_div_cancel₀ _ (ht0 t ht)) rfl
      have side : ∀ (yt : ℕ → P.T), Tendsto yt atTop (𝓝 y₀) →
          (∀ᶠ k in atTop, yt k ∈ A.source ∧ (A (yt k)).2.2 = (A (zt' k)).2.2 ∧
            (A (yt k)).1 * (A (yt k)).2.1 = τ k) →
          Tendsto (fun k => (A (yt k)).1) atTop (𝓝 0) ∧
          (∀ᶠ k in atTop, (A (yt k)).1 ≠ 0) ∧
          Tendsto (fun k => ρ k / ‖(A (yt k)).1‖) atTop (𝓝 0) ∧
          ∀ᶠ k in atTop, U (α k) (Φ k (A (yt k)).1) = U (α k) (yt k) := by
        intro yt hyt hgy
        have hct : Tendsto (fun k => A (yt k)) atTop (𝓝 0) := by
          have h := (A.continuousAt hyA).tendsto.comp hyt
          rwa [hA0] at h
        have hne : ∀ᶠ k in atTop, (A (yt k)).1 ≠ 0 ∧ (A (yt k)).2.1 = τ k / (A (yt k)).1 := by
          filter_upwards [hgy, hτ'] with k hk hk0
          have h0 : (A (yt k)).1 ≠ 0 := by
            intro h
            apply hk0
            show τ k = 0
            rw [← hk.2.2, h, zero_mul]
          refine ⟨h0, ?_⟩
          rw [← hk.2.2, mul_div_cancel_left₀ _ h0]
        refine ⟨(hfst.tendsto 0).comp hct, hne.mono fun k hk => hk.1, ?_, ?_⟩
        · have h2 : Tendsto (fun k => ‖(A (yt k)).2.1‖ / r) atTop (𝓝 0) := by
            have h3 := (((hsnd.tendsto 0).comp hct).norm).div_const r
            change Tendsto (fun k => ‖(A (yt k)).2.1‖ / r) atTop (𝓝 (‖(0 : ℂ)‖ / r)) at h3
            rwa [norm_zero, zero_div] at h3
          refine h2.congr' ?_
          filter_upwards [hne] with k hk
          rw [hρ, hk.2, norm_div, div_right_comm]
        · filter_upwards [hgy, hne] with k hk hk'
          have h2 : ((A (yt k)).1, τ k / (A (yt k)).1, (A (zt' k)).2.2) = A (yt k) :=
            Prod.ext rfl (Prod.ext hk'.2.symm hk.2.1.symm)
          simp only [hΦ, h2, A.left_inv hk.1]
      obtain ⟨z1, z2, z3, z4⟩ := side zt' hzt't (hgood.mono fun k hk => ⟨hk.1, rfl, rfl⟩)
      obtain ⟨w1, w2, w3, w4⟩ := side wt' hwt't
        (by filter_upwards [hgood, hsame] with k hk hk' using ⟨hk.2.1, hk'.2.2.2, hk'.2.2.1⟩)
      refine neck_limit GT.J_big hneck (v := fun k t => U (α k) (Φ k t)) (ρ := ρ) hr0
        (x := fun k => (A (zt' k)).1) (x' := fun k => (A (wt' k)).1) ?_ z1 w1 z2 w2 z3 w3
        (hQz'.congr' (z4.mono fun _ h => h.symm))
        (hQw'.congr' (w4.mono fun _ h => h.symm))
      filter_upwards [hvd, hτ'] with k hk hk0
      exact ⟨div_pos (norm_pos_iff.2 hk0) hr0, hk.1, hk.2.trans hηn⟩

/-- Two sequences of punctured points converging to the same punctured point `q₀` of `Dom.tree`
have the same limit values in `X`. -/
theorem interior_local_limit
    {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (dm : Genus0DMData C A) (hcf : GW.ContinuousFibres C)
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} (hDC : D.curves = C)
    {x : ℕ → FloerModuli σ γm γp} {S : FloerMarkedSeq D x}
    (hNC : S.NoConcentration)
    (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom)
    (GT : FloerGraphTarget σ)
    (i : Fin Dom.k) (q₀ : Dom.tree.Preimage) (hq₀ : q₀ ∈ Dom.tree.puncturedNorm i)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (Z W : ∀ j, (S.rep (ML.seq (φ j))).1.2.tree.Preimage)
    (hZdom : ∀ j, (Z j).2 ∈ AN.cylinderDomain (S.rep (ML.seq (φ j))).1.2.tree.main
      (S.rep (ML.seq (φ j))).1.2.tree.negEnd (S.rep (ML.seq (φ j))).1.2.tree.posEnd
      ((S.rep (ML.seq (φ j))).1.2.tree.pieceOf (Z j).1) (Z j).1)
    (hWdom : ∀ j, (W j).2 ∈ AN.cylinderDomain (S.rep (ML.seq (φ j))).1.2.tree.main
      (S.rep (ML.seq (φ j))).1.2.tree.negEnd (S.rep (ML.seq (φ j))).1.2.tree.posEnd
      ((S.rep (ML.seq (φ j))).1.2.tree.pieceOf (W j).1) (W j).1)
    (hZpt : letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun j => (S.L (ML.seq (φ j))).point (Z j)) atTop (𝓝 (Dom.L_lim.point q₀)))
    (hWpt : letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun j => (S.L (ML.seq (φ j))).point (W j)) atTop (𝓝 (Dom.L_lim.point q₀)))
    (Pz Pw : X)
    (hPz : Tendsto (fun j => (S.rep (ML.seq (φ j))).1.2.building.value (Z j)) atTop (𝓝 Pz))
    (hPw : Tendsto (fun j => (S.rep (ML.seq (φ j))).1.2.building.value (W j)) atTop (𝓝 Pw)) :
    Pz = Pw := by
  have hsr : stableRange 0 (2 + S.r) := by unfold stableRange; have := S.r_pos; omega
  set x₀ : StableClasses 0 (2 + S.r) :=
    DMcoarsePoint (markedRelation 0 (2 + S.r)) S.C_lim with hx₀
  set P := A 0 (2 + S.r) hsr x₀ with hPdef
  haveI : FirstCountableTopology (TotalModel 0 (2 + S.r)) :=
    firstCountable_of_normed (TotalModel 0 (2 + S.r))
  haveI : FirstCountableTopology P.T := firstCountable_of_charts (TotalModel 0 (2 + S.r))
  classical
  letI := D.curves.points 0 (2 + S.r)
  letI := D.curves.curves 0 (2 + S.r)
  have hPh : CurvePatchHolomorphic P := dm.holomorphic S.r hsr x₀
  have hatlas := hDC ▸ dm.atlas S.r hsr
  obtain ⟨-, hT2S, hcP, hT2P, hcoarse, hpatch, -, -⟩ := hatlas
  obtain ⟨⟨b0, hb0⟩, -, -, htc, hto, hbg, -⟩ := hpatch x₀
  haveI : T2Space P.B := P.geom.base_hausdorff
  haveI : T2Space P.T := P.geom.total_hausdorff
  set p := Dom.L_lim.point q₀ with hpdef
  have hcp : UniversalCurve.coarseProjQuot (markedRelation 0 (2 + S.r)) p = x₀ := by
    have h1 : UniversalCurve.coarseProjQuot (markedRelation 0 (2 + S.r)) p =
        DMcoarsePoint (markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve := rfl
    exact h1.trans Dom.base_eq
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : P.T, P.total y₀ = p := by
    obtain ⟨⟨A', x'⟩, hA'⟩ := Quotient.exists_rep p
    have h1 : DMcoarsePoint (markedRelation 0 (2 + S.r)) (P.obj b0) =
        DMcoarsePoint (markedRelation 0 (2 + S.r)) A' := by
      have h2 : DMcoarsePoint (markedRelation 0 (2 + S.r)) A' = x₀ := by
        rw [← hcp, ← hA']; rfl
      rw [h2]; exact hb0
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    refine ⟨(P.realise b0 (f.symm x')).val, ?_⟩
    rw [Basic.total_realise, ← hA']
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + S.r)))
      (a := ⟨P.obj b0, f.symm x'⟩) (b := ⟨A', x'⟩) ⟨f, hf, hfm, f.apply_symm_apply x'⟩
  have hrig : Subsingleton (automorphismGroup (markedRelation 0 (2 + S.r)) (P.obj b0).val) := by
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 hb0
    haveI : Subsingleton (automorphismGroup (markedRelation 0 (2 + S.r)) S.C_lim.val) := S.rigid
    exact (conjugateWith_injective (markedRelation 0 (2 + S.r)) f hf hfm).subsingleton
  -- Lift both sequences to the total space `P.T`
  have hlift : Tendsto (fun j =>
      ((S.L (ML.seq (φ j))).point (Z j), (S.L (ML.seq (φ j))).point (W j))) atTop
      (𝓝 (Prod.map P.total P.total (y₀, y₀))) := by
    rw [Prod.map_apply, hy₀]
    exact hZpt.prod_mk_nhds hWpt
  obtain ⟨ψ, hψ, t, ht, htf⟩ := exists_lift_seq (hto.prodMap hto) hlift
  have htz : Tendsto (fun j => (t j).1) atTop (𝓝 y₀) := (continuous_fst.tendsto _).comp ht
  have htw : Tendsto (fun j => (t j).2) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp ht
  have htotz : ∀ j, P.total (t j).1 = (S.L (ML.seq (φ (ψ j)))).point (Z (ψ j)) :=
    fun j => congrArg Prod.fst (htf j)
  have htotw : ∀ j, P.total (t j).2 = (S.L (ML.seq (φ (ψ j)))).point (W (ψ j)) :=
    fun j => congrArg Prod.snd (htf j)
  have hover : ∀ j, ∃ γ : P.G, γ • P.F.proj (t j).1 = P.F.proj (t j).2 := by
    intro j
    refine (hbg _ _).1 ?_
    rw [← P.over, ← P.over, htotz j, htotw j]
    rfl
  choose γ hγ using hover
  obtain ⟨γ1, ψ2, hψ2, hγ1⟩ := exists_constant_subseq γ
  have hψ2t := hψ2.tendsto_atTop
  have hby : P.base (P.F.proj y₀) = x₀ := by rw [← P.over, hy₀, hcp]
  have hrigy : ∀ γ' : P.G, γ' • P.F.proj y₀ = P.F.proj y₀ → γ' = 1 := by
    intro γ' h
    obtain ⟨δ, hδ⟩ := (hbg b0 (P.F.proj y₀)).1 (hb0.trans hby.symm)
    have h1 : (δ⁻¹ * γ' * δ) • b0 = b0 := by
      rw [mul_smul, mul_smul, hδ, h, ← hδ, inv_smul_smul]
    have h2 := Basic.stabilizer_trivial P b0 hrig _ h1
    have h3 := congrArg (fun s => δ * s * δ⁻¹) h2
    simpa [mul_assoc] using h3
  have hbz : Tendsto (fun j => P.F.proj (t (ψ2 j)).1) atTop (𝓝 (P.F.proj y₀)) :=
    (P.F.proj_continuous.tendsto y₀).comp (htz.comp hψ2t)
  have hbw : Tendsto (fun j => P.F.proj (t (ψ2 j)).2) atTop (𝓝 (P.F.proj y₀)) :=
    (P.F.proj_continuous.tendsto y₀).comp (htw.comp hψ2t)
  have hγ11 : γ1 = 1 := by
    refine hrigy γ1 ?_
    have h1 : Tendsto (fun j => γ1 • P.F.proj (t (ψ2 j)).1) atTop (𝓝 (γ1 • P.F.proj y₀)) :=
      ((P.actB γ1).continuous.tendsto _).comp hbz
    refine tendsto_nhds_unique h1 (hbw.congr fun j => ?_)
    rw [← hγ (ψ2 j), hγ1 j]
  have hfib : ∀ j, P.F.proj (t (ψ2 j)).2 = P.F.proj (t (ψ2 j)).1 := by
    intro j
    rw [← hγ (ψ2 j), hγ1 j, hγ11, one_smul]
  have hstab : ∀ᶠ j in atTop, ∀ γ' : P.G,
      γ' • P.F.proj (t (ψ2 j)).1 = P.F.proj (t (ψ2 j)).1 → γ' = 1 := by
    rw [eventually_all]
    intro γ'
    by_cases h1 : γ' = 1
    · exact Eventually.of_forall fun _ _ => h1
    have h2 : γ' • P.F.proj y₀ ≠ P.F.proj y₀ := fun h => h1 (hrigy γ' h)
    have h3 : Tendsto (fun j => γ' • P.F.proj (t (ψ2 j)).1) atTop (𝓝 (γ' • P.F.proj y₀)) :=
      ((P.actB γ').continuous.tendsto _).comp hbz
    obtain ⟨V, W0, hV, hW0, hVm, hWm, hVW⟩ := t2_separation h2
    filter_upwards [h3 (hV.mem_nhds hVm), hbz (hW0.mem_nhds hWm)] with j hj hj' h
    have hj2 : γ' • P.F.proj (t (ψ2 j)).1 ∈ V := hj
    rw [h] at hj2
    exact absurd hj' (Set.disjoint_left.1 hVW hj2)
  set K : ℕ → ℕ := fun j => φ (ψ (ψ2 j)) with hK
  have hKt : Tendsto K atTop atTop := hφ.comp (hψ.comp hψ2).tendsto_atTop
  have hiso : ∀ (j : ℕ) (y : P.T) (h : P.F.proj y = P.F.proj (t (ψ2 j)).1)
      (q : (S.rep (ML.seq (K j))).1.2.tree.Preimage),
      P.total y = (S.L (ML.seq (K j))).point q →
      ∃ e : MarkedCurve.Iso (P.obj (P.F.proj (t (ψ2 j)).1)).val (S.L (ML.seq (K j))).markedCurve.val,
        e.hom ((P.realise _).symm ⟨y, h⟩) =
          (S.L (ML.seq (K j))).presentation.curve.symm
            ((S.rep (ML.seq (K j))).1.2.tree.curveMk q) := by
    intro j y h q hq
    rw [Basic.total_eq P y _ h] at hq
    obtain ⟨f, hf, hfm, hfx⟩ := Quotient.exact hq
    obtain ⟨e, he⟩ := iso_mem_iff.1 hf
    refine ⟨e, ?_⟩
    rw [he]
    exact hfx
  have hez : ∀ j,
      ∃ e : MarkedCurve.Iso (P.obj (P.F.proj (t (ψ2 j)).1)).val (S.L (ML.seq (K j))).markedCurve.val,
        e.hom ((P.realise _).symm ⟨(t (ψ2 j)).1, rfl⟩) =
          (S.L (ML.seq (K j))).presentation.curve.symm
            ((S.rep (ML.seq (K j))).1.2.tree.curveMk (Z (ψ (ψ2 j)))) := fun j =>
    hiso j _ rfl _ (htotz (ψ2 j))
  choose e he using hez
  have heW : ∀ᶠ j in atTop, ∀ h : P.F.proj (t (ψ2 j)).2 = P.F.proj (t (ψ2 j)).1,
      (e j).hom ((P.realise _).symm ⟨(t (ψ2 j)).2, h⟩) =
        (S.L (ML.seq (K j))).presentation.curve.symm
          ((S.rep (ML.seq (K j))).1.2.tree.curveMk (W (ψ (ψ2 j)))) := by
    filter_upwards [hstab] with j hj h
    obtain ⟨e', he'⟩ := hiso j _ h _ (htotw (ψ2 j))
    have h1 := Basic.automorphism_trivial P _ hj (e'.trans (e j).symm)
      ((P.realise _).symm ⟨(t (ψ2 j)).2, h⟩)
    have h2 : (e j).hom.symm (e'.hom ((P.realise _).symm ⟨(t (ψ2 j)).2, h⟩)) =
        (P.realise _).symm ⟨(t (ψ2 j)).2, h⟩ := h1
    have h3 := congrArg (e j).hom h2
    rw [Equiv.apply_symm_apply] at h3
    exact h3.symm.trans he'
  exact interior_local_limit_on_patch hcf hDC hNC Dom ML GT i q₀ hq₀ hsr P hPh htc K hKt
    (fun j => Z (ψ (ψ2 j))) (fun j => W (ψ (ψ2 j)))
    (fun j => hZdom (ψ (ψ2 j))) (fun j => hWdom (ψ (ψ2 j)))
    y₀ hy₀ (fun j => (t (ψ2 j)).1) (fun j => (t (ψ2 j)).2)
    (htz.comp hψ2t) (htw.comp hψ2t) hfib e (fun j _ => he j) heW Pz Pw
    (hPz.comp (hψ.comp hψ2).tendsto_atTop) (hPw.comp (hψ.comp hψ2).tendsto_atTop)

/-- Local equicontinuity around any punctured point `q₀ ∈ Dom.tree.puncturedNorm i`. -/
theorem interior_equicont
    {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (dm : Genus0DMData C A) (hcf : GW.ContinuousFibres C)
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} (hDC : D.curves = C)
    {x : ℕ → FloerModuli σ γm γp} {S : FloerMarkedSeq D x}
    (hNC : S.NoConcentration)
    (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom)
    (GT : FloerGraphTarget σ)
    (i : Fin Dom.k) (q₀ : Dom.tree.Preimage) (hq₀ : q₀ ∈ Dom.tree.puncturedNorm i)
    {U : Set (X × X)} (hUo : IsOpen U) (hUdiag : Set.diagonal X ⊆ U) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      ∀ z w : (S.rep (ML.seq m)).1.2.tree.Preimage,
        z.2 ∈ AN.cylinderDomain (S.rep (ML.seq m)).1.2.tree.main
          (S.rep (ML.seq m)).1.2.tree.negEnd (S.rep (ML.seq m)).1.2.tree.posEnd
          ((S.rep (ML.seq m)).1.2.tree.pieceOf z.1) z.1 →
        w.2 ∈ AN.cylinderDomain (S.rep (ML.seq m)).1.2.tree.main
          (S.rep (ML.seq m)).1.2.tree.negEnd (S.rep (ML.seq m)).1.2.tree.posEnd
          ((S.rep (ML.seq m)).1.2.tree.pieceOf w.1) w.1 →
        dist ((S.L (ML.seq m)).point z) (Dom.L_lim.point q₀) < δ →
        dist ((S.L (ML.seq m)).point w) (Dom.L_lim.point q₀) < δ →
        ((S.rep (ML.seq m)).1.2.building.value z,
          (S.rep (ML.seq m)).1.2.building.value w) ∈ U := by
  haveI : FirstCountableTopology E := firstCountable_of_normed E
  haveI : FirstCountableTopology X := firstCountable_of_charts E
  classical
  letI := D.curves.points 0 (2 + S.r)
  haveI := M.compact
  haveI := M.hausdorff
  by_contra hcontra
  have hbad : ∀ N : ℕ, ∃ᶠ m in atTop,
      ∃ z w : (S.rep (ML.seq m)).1.2.tree.Preimage,
        z.2 ∈ AN.cylinderDomain (S.rep (ML.seq m)).1.2.tree.main
          (S.rep (ML.seq m)).1.2.tree.negEnd (S.rep (ML.seq m)).1.2.tree.posEnd
          ((S.rep (ML.seq m)).1.2.tree.pieceOf z.1) z.1 ∧
        w.2 ∈ AN.cylinderDomain (S.rep (ML.seq m)).1.2.tree.main
          (S.rep (ML.seq m)).1.2.tree.negEnd (S.rep (ML.seq m)).1.2.tree.posEnd
          ((S.rep (ML.seq m)).1.2.tree.pieceOf w.1) w.1 ∧
        dist ((S.L (ML.seq m)).point z) (Dom.L_lim.point q₀) < 1 / ((N : ℝ) + 1) ∧
        dist ((S.L (ML.seq m)).point w) (Dom.L_lim.point q₀) < 1 / ((N : ℝ) + 1) ∧
        ((S.rep (ML.seq m)).1.2.building.value z,
          (S.rep (ML.seq m)).1.2.building.value w) ∉ U := by
    intro N h
    refine hcontra ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
    filter_upwards [h] with m hm z w hz hw hdz hdw
    by_contra hnot
    exact hm ⟨z, w, hz, hw, hdz, hdw, hnot⟩
  obtain ⟨φ, hφ, hex⟩ := extraction_forall_of_frequently hbad
  choose z w hzdom hwdom hdz hdw hnotU using hex
  obtain ⟨Pz, -, α1, hα1, hPz⟩ := (isCompact_univ (X := X)).tendsto_subseq
    (x := fun m => (S.rep (ML.seq (φ m))).1.2.building.value (z m)) (fun _ => Set.mem_univ _)
  obtain ⟨Pw, -, α2, hα2, hPw⟩ := (isCompact_univ (X := X)).tendsto_subseq
    (x := fun m => (S.rep (ML.seq (φ (α1 m)))).1.2.building.value (w (α1 m)))
    (fun _ => Set.mem_univ _)
  set α : ℕ → ℕ := fun k => α1 (α2 k)
  have hαm : StrictMono α := hα1.comp hα2
  have hZpt : Tendsto (fun k => (S.L (ML.seq (φ (α k)))).point (z (α k))) atTop
      (𝓝 (Dom.L_lim.point q₀)) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun k hk => lt_trans (hdz (α k)) (lt_of_le_of_lt ?_ hN)⟩
    have hle : N ≤ α k := hk.trans (hαm.id_le k)
    have hle' : (N : ℝ) + 1 ≤ (α k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
    exact one_div_le_one_div_of_le (by positivity) hle'
  have hWpt : Tendsto (fun k => (S.L (ML.seq (φ (α k)))).point (w (α k))) atTop
      (𝓝 (Dom.L_lim.point q₀)) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun k hk => lt_trans (hdw (α k)) (lt_of_le_of_lt ?_ hN)⟩
    have hle : N ≤ α k := hk.trans (hαm.id_le k)
    have hle' : (N : ℝ) + 1 ≤ (α k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
    exact one_div_le_one_div_of_le (by positivity) hle'
  have hPz' : Tendsto (fun k => (S.rep (ML.seq (φ (α k)))).1.2.building.value (z (α k)))
      atTop (𝓝 Pz) := hPz.comp hα2.tendsto_atTop
  have hPw' : Tendsto (fun k => (S.rep (ML.seq (φ (α k)))).1.2.building.value (w (α k)))
      atTop (𝓝 Pw) := hPw
  have hPQ : Pz = Pw :=
    interior_local_limit dm hcf hDC hNC Dom ML GT i q₀ hq₀ (fun k => φ (α k))
      (hφ.comp hαm).tendsto_atTop (fun k => z (α k)) (fun k => w (α k))
      (fun k => hzdom (α k)) (fun k => hwdom (α k)) hZpt hWpt Pz Pw hPz' hPw'
  subst hPQ
  obtain ⟨k, hk⟩ := ((hPz'.prod_mk_nhds hPw').eventually (hUo.mem_nhds (hUdiag rfl))).exists
  exact hnotU (α k) hk

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont
end

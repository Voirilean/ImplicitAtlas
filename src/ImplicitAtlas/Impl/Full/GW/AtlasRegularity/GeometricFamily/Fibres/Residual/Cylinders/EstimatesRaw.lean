import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.EstimatesAux

/-!
# Single-Side Estimates for `raw` and `variation`

For fixed `p`, `j : Fin g.D.N`, and `b : Bool` with `p.1 j = 0 ∨ b = true`, defines `SidePiece`
and proves:
1. `side_diff_and_var_eq`: pointwise `DifferentiableAt` of `raw` at `0` on `{valid}` and the
   exact identity `g.neckForm p (variation S p t x) j b y = linNeckExpr ...`.
2. `side_raw_mem`: for every `‖x‖ < R`, `∃ s, SidePiece g p j b (raw S p t x) s`.
3. `side_var_bound`: `∃ C ≥ 0, ∀ x, ∃ s, SidePiece g p j b (variation S p t x) s ∧ s ≤ C * ‖x‖ ^ 2`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

/-- Region associated to node `j` at parameter `p`. -/
def sideRegion {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N) : CylinderRegion :=
  (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region

/-- Single-side membership predicate matching the `piece` clause in `CylSq false`. -/
def SidePiece {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool)
    (f : g.Form p) (s : ℝ) : Prop :=
  ContinuousOn (g.neckForm p f j b) {y | valid (p.1 j) (y 1)} ∧
  IsPeriodicIn (sideRegion g p j) (g.neckForm p f j b) ∧
  HasPieceNormSq (sideRegion g p j) 0 (g.D.k - 1) g.D.δ 0 (g.neckForm p f j b) s

lemma sideRegion_strip_valid {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N)
    {y : PlaneCoord} (hy : y ∈ (sideRegion g p j).strip) : valid (p.1 j) (y 1) := by
  by_cases ha : p.1 j = 0
  · simp only [sideRegion, if_pos ha, PieceKind.region, CylinderRegion.strip] at hy
    exact ⟨le_of_lt hy, Or.inl ha⟩
  · simp only [sideRegion, if_neg ha, PieceKind.region, CylinderRegion.strip] at hy
    exact ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩

lemma sideRegion_strip_iff {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N)
    (y : PlaneCoord) :
    y ∈ (sideRegion g p j).strip ↔ 0 < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j)) := by
  by_cases ha : p.1 j = 0
  · simp [sideRegion, ha, PieceKind.region, CylinderRegion.strip]
  · simp [sideRegion, ha, PieceKind.region, CylinderRegion.strip]

lemma sideRegion_strip_shift {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N)
    {y : PlaneCoord} (hy : y ∈ (sideRegion g p j).strip) :
    y + planeDir 0 ∈ (sideRegion g p j).strip := by
  by_cases ha : p.1 j = 0 <;>
    simpa [sideRegion, ha, PieceKind.region, CylinderRegion.strip, planeDir,
      EuclideanSpace.single_apply] using hy

/-- For fixed `x` with `‖x‖ < R`, the raw residual form belongs to the single-side weighted
Sobolev space `SidePiece`. -/
theorem side_raw_mem {I : Context} {g : G I} {S : FiberSpaces g}
    {p : g.D.P} {t : Picks S p} {R : ℝ}
    (hg : g.Good) (hp : p ∈ g.D.Ω) (hW : Window S p t R)
    (hCh : ∀ a, ∀ z ∈ buffer g p a, ∃ c, Changes g p a c z)
    (hSp : S.SpacesAt p) {C_sob : ℝ} (hC_sob : 0 < C_sob)
    (hSob : ∀ ξ : S.X p, ∀ j : Fin g.D.N,
      let a := p.1 j
      let f := g.neckField p (S.fld p ξ) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_sob * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C_sob * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {x : S.X p} (hx : ‖x‖ < R) :
    ∃ s : ℝ, SidePiece g p j b (raw S p t x) s := by
  haveI : T2Space I.R := ⟨fun u v huv => by
    have hpos : 0 < dist u v := dist_pos.mpr huv
    refine ⟨ball u (dist u v / 2), ball v (dist u v / 2), isOpen_ball, isOpen_ball,
      mem_ball_self (half_pos hpos), mem_ball_self (half_pos hpos), ?_⟩
    rw [Set.disjoint_left]
    intro z hzu hzv
    rw [mem_ball] at hzu hzv
    linarith [dist_triangle u z v, dist_comm z u]⟩
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have htube := hg.2.2.2.1
  have hprep := hg.2.2.2.2.1.2.2 p hp
  set r := sideRegion g p j
  set u₀ : PlaneCoord → I.R := flatPlane g p j b
  set ξ : PlaneCoord → I.R := g.neckField p (S.fld p x) j b
  obtain ⟨U_base, _K_u, M_u, L_u, hU_open, hU_sub, hU_sm, hU_u, hU_per, _, _, _,
    hM_u_nn, hL_u_nn, hu_reg, hu_dec⟩ := flatPlane_data hg hp j b
  obtain ⟨hξ_cd, hξ_per, _, hξ_reg, hξ_dec⟩ := neckField_data hg hp hCh hSp hC_sob hSob j b hb x
  have hu_diff : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → DifferentiableAt ℝ u₀ y := fun y hy =>
    (hU_sm.contDiffAt (hU_open.mem_nhds (hU_sub hy))).differentiableAt (by simp)
  have hξ_diff : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → DifferentiableAt ℝ ξ y := fun y hy =>
    (hξ_cd y hy).differentiableAt (by norm_cast; omega)
  have heval : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      g.neckForm p (raw S p t x) j b y =
        evalNeckExpr g j (u₀ y) (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ u₀ y (planeDir 1))
          (ξ y) (fderiv ℝ ξ y (planeDir 0)) (fderiv ℝ ξ y (planeDir 1)) := fun y hy =>
    neckForm_raw_eq_evalNeckExpr hg hp hW hx j b hy (hu_diff y hy)
      (Filter.eventually_iff_exists_mem.mpr ⟨U_base, hU_open.mem_nhds (hU_sub hy), hU_u⟩)
      (hξ_diff y hy)
  have hcont_u : ContinuousOn u₀ {y | valid (p.1 j) (y 1)} := hU_sm.continuousOn.mono hU_sub
  have hcont_ξ : ContinuousOn ξ {y | valid (p.1 j) (y 1)} := fun y hy =>
    (hξ_cd y hy).continuousAt.continuousWithinAt
  have hper_u_val : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → u₀ (y + planeDir 0) = u₀ y :=
    eq_on_valid_of_strip (fun ha => ((hg.2.2.1.2 p hp).2.2 j).1 ha)
      (hcont_u.comp (continuous_id.add continuous_const).continuousOn fun y hy => by
        simpa [planeDir, EuclideanSpace.single_apply] using hy)
      hcont_u fun y hy => hU_per y ((sideRegion_strip_iff g p j y).mpr hy)
  have hper_ξ_val : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → ξ (y + planeDir 0) = ξ y :=
    eq_on_valid_of_strip (fun ha => ((hg.2.2.1.2 p hp).2.2 j).1 ha)
      (hcont_ξ.comp (continuous_id.add continuous_const).continuousOn fun y hy => by
        simpa [planeDir, EuclideanSpace.single_apply] using hy)
      hcont_ξ fun y hy => hξ_per y ((sideRegion_strip_iff g p j y).mpr hy)
  have hlim0 : p.1 j = 0 →
      (∀ ε > 0, ∃ M : ℝ, ∀ y : PlaneCoord, 0 ≤ y 1 → M ≤ y 1 → ‖u₀ y‖ < ε) ∧
      ∃ c_node : I.R, ((0 : I.R), c_node) ∈ nodeDom g j ∧
        ∀ ε > 0, ∃ M : ℝ, ∀ y : PlaneCoord, 0 ≤ y 1 → M ≤ y 1 → ‖ξ y - c_node‖ < ε := by
    intro ha
    refine ⟨?_, ?_⟩
    · intro ε hε
      obtain ⟨_, _, _, _, _, C_old, hC_nn, hold_dec⟩ := oldPlane_smooth_and_decay g hg j b
      let B : ℝ := ‖nodeFrameCLM' g j‖ * C_old + 1
      refine ⟨Real.log (B / ε) + 1, fun y hy0 hyM => ?_⟩
      have hflat_eq : u₀ y = nodeFrameCLM' g j (oldPlane g j b y) := by
        simp [u₀, flatPlane, G.flat, ha, oldPlane, nodeFrameCLM']
      rw [hflat_eq]
      have h1 : ‖nodeFrameCLM' g j (oldPlane g j b y)‖ ≤ B * Real.exp (-y 1) := by
        calc ‖nodeFrameCLM' g j (oldPlane g j b y)‖
            ≤ ‖nodeFrameCLM' g j‖ * ‖oldPlane g j b y‖ := (nodeFrameCLM' g j).le_opNorm _
          _ ≤ ‖nodeFrameCLM' g j‖ * (C_old * Real.exp (-y 1)) :=
              mul_le_mul_of_nonneg_left (hold_dec y hy0).1 (norm_nonneg _)
          _ = (‖nodeFrameCLM' g j‖ * C_old) * Real.exp (-y 1) := by ring
          _ ≤ B * Real.exp (-y 1) :=
              mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_pos _).le
      have hBpos : 0 < B := by dsimp [B]; positivity
      have hexp_lt : Real.exp (-y 1) < ε / B := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (div_pos hε hBpos), inv_div]
        rw [← Real.exp_log (div_pos hBpos hε)]
        exact Real.exp_lt_exp.mpr (by linarith)
      calc ‖nodeFrameCLM' g j (oldPlane g j b y)‖ ≤ B * Real.exp (-y 1) := h1
        _ < B * (ε / B) := mul_lt_mul_of_pos_left hexp_lt hBpos
        _ = ε := mul_div_cancel₀ ε hBpos.ne'
    · let c_node : I.R := g.nodeFrame j (S.fld p x (g.c.pair p j 0))
      have hc_dom : ((0 : I.R), c_node) ∈ nodeDom g j := by
        refine ⟨by simp [(htube.2.2.2.2.2.1 (g.node j)).1], ?_⟩
        have h0exp : g.tube.exp (g.node j) 0 = g.node j := (htube.2.2.2.2.2.1 (g.node j)).2.1
        have hpt0 : g.tube.pt (g.node j) (g.node j) (S.fld p x (g.c.pair p j 0)) =
            S.fld p x (g.c.pair p j 0) :=
          (htube.2.2.2.2.2.1 (g.node j)).2.2.2 _
        have hu0_node : g.u p (g.c.pair p j 0) = g.node j := (hprep.2.2.2 j).1 ha
        change (⟨g.tube.exp (g.node j) ((g.nodeFrame j).symm 0),
          g.tube.pt (g.node j) (g.tube.exp (g.node j) ((g.nodeFrame j).symm 0))
            ((g.nodeFrame j).symm c_node)⟩ : I.TX) ∈ g.tube.source
        rw [map_zero, h0exp]
        simp only [c_node, LinearEquiv.symm_apply_apply, hpt0]
        rw [← hu0_node]
        exact (hW.1 x hx).1.2.2.1 (g.c.pair p j 0)
      obtain ⟨_, _, _, _, hneck, _⟩ := hSp.2.2.1 x
      have hnj := hneck j
      simp only [CylSq, if_pos ha] at hnj
      obtain ⟨_, _, h1, h2, _⟩ := hnj
      have hisc : PieceKind.bubbleEnd.IsConstant ξ c_node := by
        cases b with
        | true => exact h1.2.2.1
        | false => exact h2.2.2.1
      refine ⟨c_node, hc_dom, fun ε hε => ?_⟩
      obtain ⟨M, hM⟩ := hisc ε hε
      exact ⟨max M 1, fun y _ hyM =>
        hM y (lt_of_lt_of_le one_pos ((le_max_right M 1).trans hyM)) ((le_max_left M 1).trans hyM)⟩
  obtain ⟨K, hK_cpt, hK_sub, hK_mem⟩ :=
    pair_compact_in_nodeDom hg hp (hW.1 x hx).1 j b hper_u_val hper_ξ_val hcont_u hcont_ξ hlim0
  -- Continuity on `{y | valid (p.1 j) (y 1)}`
  have hcont_du : ContinuousOn (fun y => fderiv ℝ u₀ y) {y | valid (p.1 j) (y 1)} :=
    continuousOn_fderiv_of_contDiffAt (m := 1) le_rfl fun y hy =>
      (hU_sm.contDiffAt (hU_open.mem_nhds (hU_sub hy))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont_dξ : ContinuousOn (fun y => fderiv ℝ ξ y) {y | valid (p.1 j) (y 1)} :=
    continuousOn_fderiv_of_contDiffAt (m := g.D.k - 2) (by omega) hξ_cd
  have hcont_eval : ContinuousOn (g.neckForm p (raw S p t x) j b) {y | valid (p.1 j) (y 1)} := by
    refine ContinuousOn.congr ?_ (fun y hy => heval y hy)
    refine continuousOn_pi.mpr fun ⟨d, r_c⟩ => ?_
    have hcont_dir : ∀ e : Fin 2, ∀ c' : Component I, ContinuousOn
        (fun y => evalDir g j (u₀ y, ξ y) (fderiv ℝ u₀ y (planeDir e))
          (fderiv ℝ ξ y (planeDir e)) c') {y | valid (p.1 j) (y 1)} := by
      intro e c'
      refine ContinuousOn.add (continuousOn_finset_sum _ fun c _ => ?_)
        (continuousOn_finset_sum _ fun c _ => ?_)
      · exact ((matA1_contDiffOn hg j c' c).continuousOn.comp (hcont_u.prod hcont_ξ)
          fun y hy => hK_sub (hK_mem y hy)).mul
          ((continuous_apply c).comp_continuousOn
            (hcont_du.clm_apply continuousOn_const))
      · exact ((matA2_contDiffOn hg j c' c).continuousOn.comp (hcont_u.prod hcont_ξ)
          fun y hy => hK_sub (hK_mem y hy)).mul
          ((continuous_apply c).comp_continuousOn
            (hcont_dξ.clm_apply continuousOn_const))
    fin_cases d
    · exact continuousOn_const.mul ((hcont_dir 0 r_c).sub
        (continuousOn_const.mul (continuousOn_finset_sum _ fun c _ =>
          continuousOn_const.mul (hcont_dir 1 c))))
    · exact continuousOn_const.mul ((hcont_dir 1 r_c).add
        (continuousOn_const.mul (continuousOn_finset_sum _ fun c _ =>
          continuousOn_const.mul (hcont_dir 0 c))))
  -- Periodicity on `r.strip`
  have hper_form : IsPeriodicIn r (g.neckForm p (raw S p t x) j b) := by
    change ∀ y ∈ r.strip, u₀ (y + planeDir 0) = u₀ y at hU_per
    change ∀ y ∈ r.strip, ξ (y + planeDir 0) = ξ y at hξ_per
    refine ae_restrict_of_forall_mem r.isOpen_strip.measurableSet fun y hy => ?_
    have hy_sh : y + planeDir 0 ∈ r.strip := sideRegion_strip_shift g p j hy
    rw [heval _ (sideRegion_strip_valid g p j hy_sh), heval _ (sideRegion_strip_valid g p j hy),
      hU_per y hy, hξ_per y hy,
      fderiv_periodic_of_strip hU_per y hy, fderiv_periodic_of_strip hξ_per y hy]
  -- `HasPieceNormSq` via `goodReg_comp_smooth` on `K_fin`
  let dI := Module.finrank ℝ I.V
  let K_fin : Set (Fin (dI + dI) → ℝ) := pairToFin '' K
  let W_fin : Set (Fin (dI + dI) → ℝ) := finToPair ⁻¹' nodeDom g j
  have hK_fin_cpt : IsCompact K_fin := hK_cpt.image (pairToFin_contDiff dI).continuous
  have hW_fin_open : IsOpen W_fin := (nodeDom_isOpen hg j).preimage (finToPair_contDiff dI).continuous
  have hK_fin_sub : K_fin ⊆ W_fin := by
    rintro _ ⟨q, hq, rfl⟩; simp [W_fin, finToPair_pairToFin, hK_sub hq]
  let F_pair : PlaneCoord → Fin (dI + dI) → ℝ := fun y => pairToFin (u₀ y, ξ y)
  let M_p : ℝ := max M_u (2 * C_sob * ‖x‖)
  let L_p : ℝ := max L_u ‖x‖
  have hM_p_nn : 0 ≤ M_p := le_trans hM_u_nn (le_max_left _ _)
  have hL_p_nn : 0 ≤ L_p := le_trans hL_u_nn (le_max_left _ _)
  have hF_K : ∀ y ∈ r.strip, F_pair y ∈ K_fin := fun y hy =>
    ⟨(u₀ y, ξ y), hK_mem y (sideRegion_strip_valid g p j hy), rfl⟩
  have hF_cd : ∀ l : Fin (dI + dI),
      ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun y => F_pair y l) r.strip := fun l => by
    by_cases h : l.1 < dI
    · have heq : (fun y => F_pair y l) = fun y => u₀ y ⟨l.1, h⟩ := funext fun y => by
        simp [F_pair, pairToFin, h]
      rw [heq]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) ⟨l.1, h⟩).contDiff.comp_contDiffOn
        (hU_sm.mono fun y hy => hU_sub (sideRegion_strip_valid g p j hy))).of_le
          (WithTop.coe_le_coe.mpr le_top)
    · have heq : (fun y => F_pair y l) = fun y => ξ y ⟨l.1 - dI, by omega⟩ := funext fun y => by
        simp [F_pair, pairToFin, h]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ)
        ⟨l.1 - dI, by omega⟩).contDiff.comp_contDiffOn
          (fun y hy => (hξ_cd y (sideRegion_strip_valid g p j hy)).contDiffWithinAt)
  have hF_dec : ∀ (l : Fin (dI + dI)) (d : Fin 2),
      GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => fderiv ℝ (fun z => F_pair z l) y (planeDir d)) M_p L_p := fun l d => by
    by_cases h : l.1 < dI
    · have heq : (fun z => F_pair z l) = fun z => u₀ z ⟨l.1, h⟩ := funext fun z => by
        simp [F_pair, pairToFin, h]
      rw [heq]
      exact (hu_dec ⟨l.1, h⟩ d).mono_bound (le_max_left _ _) (le_max_left _ _)
    · have heq : (fun z => F_pair z l) = fun z => ξ z ⟨l.1 - dI, by omega⟩ := funext fun z => by
        simp [F_pair, pairToFin, h]
      rw [heq]
      exact (hξ_dec ⟨l.1 - dI, by omega⟩ d).mono_bound
        (le_trans (by linarith [mul_nonneg hC_sob.le (norm_nonneg x)]) (le_max_right _ _))
        (le_max_right _ _)
  have hA1_reg : ∀ r_c c : Component I, ∃ M L, 0 ≤ M ∧ 0 ≤ L ∧
      GoodReg r g.D.k g.D.δ (g.D.k - 1) (fun y => matA1 g j (u₀ y, ξ y) r_c c) M L := by
    intro r_c c
    obtain ⟨M, L, hM, hL, hreg⟩ := goodReg_comp_smooth hk
      hK_fin_cpt hW_fin_open hK_fin_sub hM_p_nn hL_p_nn (g.D.k - 1) le_rfl
      ((matA1_contDiffOn hg j r_c c).comp (finToPair_contDiff dI).contDiffOn fun _ hw => hw)
    exact ⟨M, L, hM, hL, (hreg F_pair hF_K hF_cd hF_dec).congr fun y _ => by
      simp [F_pair, finToPair_pairToFin]⟩
  have hA2_reg : ∀ r_c c : Component I, ∃ M L, 0 ≤ M ∧ 0 ≤ L ∧
      GoodReg r g.D.k g.D.δ (g.D.k - 1) (fun y => matA2 g j (u₀ y, ξ y) r_c c) M L := by
    intro r_c c
    obtain ⟨M, L, hM, hL, hreg⟩ := goodReg_comp_smooth hk
      hK_fin_cpt hW_fin_open hK_fin_sub hM_p_nn hL_p_nn (g.D.k - 1) le_rfl
      ((matA2_contDiffOn hg j r_c c).comp (finToPair_contDiff dI).contDiffOn fun _ hw => hw)
    exact ⟨M, L, hM, hL, (hreg F_pair hF_K hF_cd hF_dec).congr fun y _ => by
      simp [F_pair, finToPair_pairToFin]⟩
  choose MA1 LA1 hMA1_nn hLA1_nn hA1 using hA1_reg
  choose MA2 LA2 hMA2_nn hLA2_nn hA2 using hA2_reg
  let MA : ℝ := ∑ r_c : Component I, ∑ c : Component I, (MA1 r_c c + MA2 r_c c)
  let LA : ℝ := ∑ r_c : Component I, ∑ c : Component I, (LA1 r_c c + LA2 r_c c)
  have hA1_unif : ∀ r_c c, GoodReg r g.D.k g.D.δ (g.D.k - 1)
      (fun y => matA1 g j (u₀ y, ξ y) r_c c) MA LA := fun r_c c =>
    (hA1 r_c c).mono_bound
      ((le_add_of_nonneg_right (hMA2_nn r_c c)).trans
        ((Finset.single_le_sum (fun c' _ => add_nonneg (hMA1_nn r_c c') (hMA2_nn r_c c'))
          (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun r' : Component I => ∑ c' : Component I, (MA1 r' c' + MA2 r' c'))
            (fun r' _ => Finset.sum_nonneg fun c' _ => add_nonneg (hMA1_nn r' c') (hMA2_nn r' c'))
            (Finset.mem_univ r_c))))
      ((le_add_of_nonneg_right (hLA2_nn r_c c)).trans
        ((Finset.single_le_sum (fun c' _ => add_nonneg (hLA1_nn r_c c') (hLA2_nn r_c c'))
          (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun r' : Component I => ∑ c' : Component I, (LA1 r' c' + LA2 r' c'))
            (fun r' _ => Finset.sum_nonneg fun c' _ => add_nonneg (hLA1_nn r' c') (hLA2_nn r' c'))
            (Finset.mem_univ r_c))))
  have hA2_unif : ∀ r_c c, GoodReg r g.D.k g.D.δ (g.D.k - 1)
      (fun y => matA2 g j (u₀ y, ξ y) r_c c) MA LA := fun r_c c =>
    (hA2 r_c c).mono_bound
      ((le_add_of_nonneg_left (hMA1_nn r_c c)).trans
        ((Finset.single_le_sum (fun c' _ => add_nonneg (hMA1_nn r_c c') (hMA2_nn r_c c'))
          (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun r' : Component I => ∑ c' : Component I, (MA1 r' c' + MA2 r' c'))
            (fun r' _ => Finset.sum_nonneg fun c' _ => add_nonneg (hMA1_nn r' c') (hMA2_nn r' c'))
            (Finset.mem_univ r_c))))
      ((le_add_of_nonneg_left (hLA1_nn r_c c)).trans
        ((Finset.single_le_sum (fun c' _ => add_nonneg (hLA1_nn r_c c') (hLA2_nn r_c c'))
          (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun r' : Component I => ∑ c' : Component I, (LA1 r' c' + LA2 r' c'))
            (fun r' _ => Finset.sum_nonneg fun c' _ => add_nonneg (hLA1_nn r' c') (hLA2_nn r' c'))
            (Finset.mem_univ r_c))))
  let D : Fin 2 → Component I → PlaneCoord → ℝ := fun e r_c y =>
    evalDir g j (u₀ y, ξ y) (fderiv ℝ u₀ y (planeDir e)) (fderiv ℝ ξ y (planeDir e)) r_c
  let M_dir : ℝ := (Fintype.card (Component I) : ℝ) *
    ((2 : ℝ) ^ g.D.k * (MA * M_u) + (2 : ℝ) ^ g.D.k * (MA * (C_sob * ‖x‖)))
  let L_dir : ℝ := Real.sqrt 2 * ((Real.sqrt 2) ^ Fintype.card (Component I) *
    (Fintype.card (Component I) : ℝ) *
    ((4 : ℝ) ^ g.D.k * (MA * L_u + M_u * LA) +
     (4 : ℝ) ^ g.D.k * (MA * ‖x‖ + C_sob * ‖x‖ * LA)))
  have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun c' _ =>
    add_nonneg (hMA1_nn r' c') (hMA2_nn r' c')
  have hLA_nn : 0 ≤ LA := Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun c' _ =>
    add_nonneg (hLA1_nn r' c') (hLA2_nn r' c')
  have hD_dec : ∀ e r_c, GoodDecay r g.D.k g.D.δ (g.D.k - 1) (D e r_c) M_dir L_dir := by
    intro e r_c
    obtain ⟨M1, L1, rfl, rfl, hsum1⟩ := GoodDecay.finset_sum fun c : Component I =>
      (hA1_unif r_c c).mul_decay hk le_rfl (hu_dec c e)
    obtain ⟨M2, L2, rfl, rfl, hsum2⟩ := GoodDecay.finset_sum fun c : Component I =>
      (hA2_unif r_c c).mul_decay hk le_rfl (hξ_dec c e)
    have hadd := hsum1.add hsum2
    have hMeq : (∑ _c : Component I, (2 : ℝ) ^ g.D.k * (MA * M_u)) +
        (∑ _c : Component I, (2 : ℝ) ^ g.D.k * (MA * (C_sob * ‖x‖))) = M_dir := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M_dir]; ring
    have hLeq : Real.sqrt 2 *
        ((Real.sqrt 2) ^ Fintype.card (Component I) *
          (∑ _c : Component I, (4 : ℝ) ^ g.D.k * (MA * L_u + M_u * LA)) +
         (Real.sqrt 2) ^ Fintype.card (Component I) *
          (∑ _c : Component I, (4 : ℝ) ^ g.D.k * (MA * ‖x‖ + C_sob * ‖x‖ * LA))) = L_dir := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L_dir]; ring
    rw [hMeq, hLeq] at hadd
    refine hadd.congr fun y hy => ?_
    have hval := sideRegion_strip_valid g p j hy
    simp only [D, evalDir]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [fderiv_proj_apply (hu_diff y hval) c (planeDir e)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [fderiv_proj_apply (hξ_diff y hval) c (planeDir e)]
  obtain ⟨C_vec, _, hvec⟩ := combine_dirs_to_hasPieceNormSq g j (r := r) hk (δ := g.D.δ)
  obtain ⟨s, hs, _⟩ := hvec D M_dir L_dir (by dsimp [M_dir]; positivity)
    (by dsimp [L_dir]; positivity) hD_dec
  have hFeq : ∀ y ∈ r.strip, g.neckForm p (raw S p t x) j b y =
      fun l : Fin 2 × Component I => match l.1 with
        | ⟨0, _⟩ => (1 / 2 : ℝ) * (D 0 l.2 y -
            (2 * Real.pi) * ∑ c : Component I, J0Mat g j l.2 c * D 1 c y)
        | ⟨1, _⟩ => (1 / 2 : ℝ) * (D 1 l.2 y +
            (2 * Real.pi)⁻¹ * ∑ c : Component I, J0Mat g j l.2 c * D 0 c y) := fun y hy =>
    heval y (sideRegion_strip_valid g p j hy)
  exact ⟨s, hcont_eval, hper_form,
    hasPieceNormSq_congr_strip (fun y hy => (hFeq y hy).symm) hs⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

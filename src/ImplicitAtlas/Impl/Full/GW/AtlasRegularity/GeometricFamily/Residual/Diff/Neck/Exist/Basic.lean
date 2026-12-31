import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.PieceExist

/-!
# Pardon B.8.2 · Neck Directional Derivative Weighted Sobolev Norm Existence (`Basic`)

Assembles `ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck.UniformNeckDiffExist` by applying
`inWeightedL2_comp_mul_term` to each finite-sum term of `dnform2` on `neckKind g p j`,
together with `ContinuousOn` and `IsPeriodicIn`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.Basic

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {I : Context}

/-! ### 1. `partialWord` vs `iteratedFDeriv` and subtraction of a constant -/

private lemma chartWeakCovWord_congr_left_b {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    {f₁ f₂ : PlaneCoord → ι → ℝ} (h : f₁ =ᵐ[volume.restrict U] f₂) :
    ∀ {w : List (Fin 2)} {g : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 w f₁ g → chartWeakCovWord U 0 w f₂ g
  | [], _, hcov => h.symm.trans hcov
  | _ :: _, _, ⟨hprev, hcov, hd⟩ => ⟨hprev, chartWeakCovWord_congr_left_b h hcov, hd⟩

private lemma partialWord_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E} :
    ∀ (u : List (Fin 2)), ContDiffOn ℝ (u.length : WithTop ℕ∞) f U →
      ∀ y ∈ U, partialWord u f y = iteratedFDeriv ℝ u.length f y (fun i => planeDir (u.get i))
  | [], _, y, _ => by simp [partialWord, iteratedFDeriv_zero_apply]
  | d :: u, hcd, y, hy => by
    have hcd_u : ContDiffOn ℝ (u.length : WithTop ℕ∞) f U :=
      hcd.of_le (by exact_mod_cast Nat.le_succ u.length)
    have hcd_at : ContDiffAt ℝ ((u.length + 1 : ℕ) : WithTop ℕ∞) f y := by
      simpa [List.length_cons] using hcd.contDiffAt (hU.mem_nhds hy)
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ u.length f) y :=
      (hcd_at.iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast; omega)).differentiableAt (by norm_cast)
    let v : Fin u.length → PlaneCoord := fun i => planeDir (u.get i)
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin u.length => PlaneCoord) E →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin u.length => PlaneCoord) E v
    have hev : partialWord u f =ᶠ[𝓝 y] fun z => ev (iteratedFDeriv ℝ u.length f z) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact partialWord_eq_iteratedFDeriv hU u hcd_u z hz
    change fderiv ℝ (partialWord u f) y (planeDir d) = _
    rw [hev.fderiv_eq]
    change fderiv ℝ (ev ∘ iteratedFDeriv ℝ u.length f) y (planeDir d) = _
    rw [(ev.hasFDerivAt.comp y hdiff_it.hasFDerivAt).fderiv]
    simp only [List.length_cons]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private lemma norm_partialWord_le_norm_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E}
    {u : List (Fin 2)} (hcd : ContDiffOn ℝ (u.length : WithTop ℕ∞) f U) {y : PlaneCoord} (hy : y ∈ U) :
    ‖partialWord u f y‖ ≤ ‖iteratedFDeriv ℝ u.length f y‖ := by
  rw [partialWord_eq_iteratedFDeriv hU u hcd y hy]
  calc ‖iteratedFDeriv ℝ u.length f y (fun i => planeDir (u.get i))‖
      ≤ ‖iteratedFDeriv ℝ u.length f y‖ * ∏ i : Fin u.length, ‖planeDir (u.get i)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ u.length f y‖ := by
        simp [planeDir, EuclideanSpace.norm_single]

private lemma partialWord_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PlaneCoord → E) (c : E) :
    ∀ (u : List (Fin 2)), 1 ≤ u.length → ∀ y : PlaneCoord,
      partialWord u (fun z => f z - c) y = partialWord u f y
  | [], h, _ => by simp at h
  | [d], _, y => by
    change fderiv ℝ (fun z => f z - c) y (planeDir d) = fderiv ℝ f y (planeDir d)
    rw [fderiv_sub_const]
  | d :: d' :: u, _, y => by
    have ih : partialWord (d' :: u) (fun z => f z - c) = partialWord (d' :: u) f :=
      funext (partialWord_sub_const f c (d' :: u) (by simp))
    change fderiv ℝ (partialWord (d' :: u) (fun z => f z - c)) y (planeDir d) = _
    rw [ih]; rfl

/-! ### 2. Piece-level `CylSq` existence for a single `(p, ξ, ζ, j, b)` -/

private lemma t2Space_of_metric_b {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm z x]⟩

private lemma continuousAt_finset_sum_b {α β : Type*} [TopologicalSpace α]
    {s : Finset β} {f : β → α → ℝ} {x : α} (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousAt_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma mem_exp2Dom_of_dom_b {g : G I} {w : W g} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) {η : (w.f p).X} (hdom : η ∈ w.dom p) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1)) :
    (flatPlane g p j b y, g.neckField p (w.fld p η) j b y) ∈ exp2Dom g j := by
  have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hpre1 : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (flatPlane g p j b y) := hpre.1
  have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, flatPlane g p j b y⟩ hpre.2.1).1
  have htar1' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
  have hpt_inv : g.tube.pt (g.node j) (g.tube.exp (g.node j) (flatPlane g p j b y))
      ((g.nodeFrame j).symm (g.neckField p (w.fld p η) j b y)) =
      w.fld p η (g.c.endPt p j b y) := by
    rw [G.neckField, G.anchored, LinearEquiv.symm_apply_apply, hpre1]
    exact (((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1').2.2.2 _).1)
  refine ⟨hpre.2.1, ?_⟩
  rw [hpt_inv, ← hpre1]
  exact hdom.2.2.1 (g.c.endPt p j b y)

private abbrev StateIdx (I : Context) :=
  G.UnitFrame (I := I) ⊕ (G.UnitFrame (I := I) ⊕ G.UnitFrame (I := I))

private def stateEquiv (g : G I) (j : Fin g.D.N) :
    (StateIdx I → ℝ) ≃L[ℝ] ((I.V × I.R) × I.R) :=
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric_b
  haveI : T2Space I.R := t2Space_of_metric_b
  haveI : T2Space (StateIdx I → ℝ) := t2Space_of_metric_b
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q =>
        (((g.nodeFrame j).symm (fun α => q (Sum.inl α)),
          fun β => q (Sum.inr (Sum.inl β))),
         fun γ => q (Sum.inr (Sum.inr γ)))
      invFun := fun p a => match a with
        | Sum.inl α => g.nodeFrame j p.1.1 α
        | Sum.inr (Sum.inl β) => p.1.2 β
        | Sum.inr (Sum.inr γ) => p.2 γ
      map_add' := fun q₁ q₂ => by
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        exact _root_.map_add (g.nodeFrame j).symm _ _
      map_smul' := fun c q => by
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        exact _root_.map_smul (g.nodeFrame j).symm c _
      left_inv := fun q => by
        funext a; rcases a with α | (β | γ) <;> simp
      right_inv := fun ⟨⟨x, v⟩, w⟩ => by
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        simp }

private lemma neckDiff_piece_exist {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p)
    {ξ ζ : (w.f p).X} (hdom_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ξ + t • ζ ∈ w.dom p)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) :
    ContinuousOn (g.neckForm p (diffForm w p ξ ζ) j b) {y | valid (p.1 j) (y 1)} ∧
    IsPeriodicIn (neckKind g p j).region (g.neckForm p (diffForm w p ξ ζ) j b) ∧
    ∃ s : ℝ, HasPieceNormSq (neckKind g p j).region 0 (g.D.k - 1) g.D.δ 0
      (g.neckForm p (diffForm w p ξ ζ) j b) s := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric_b
  haveI : T2Space I.R := t2Space_of_metric_b
  haveI : T2Space (StateIdx I → ℝ) := t2Space_of_metric_b
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hdom0 : ξ ∈ w.dom p := by simpa using hdom_nhds.self_of_nhds
  have hsrc_ξ := hsp.2.2.1 ξ
  have hsrc_ζ := hsp.2.2.1 ζ
  let r := (neckKind g p j).region
  let m : ℕ := g.D.k - 2
  have hm2 : 2 ≤ m := by omega
  have hm_succ : m + 1 = g.D.k - 1 := by omega
  have hm_succ2 : m + 2 = g.D.k := by omega
  have hae := ae_mem_strip_neckKind hg hp j
  have hexp := integrableOn_exp_neg_two_delta_neckKind hg p j
  let v_ξ := g.neckField p (w.fld p ξ) j b
  let v_ζ := g.neckField p (w.fld p ζ) j b
  let fp := flatPlane g p j b
  have hstrip_val : ∀ y ∈ r.strip, valid (p.1 j) (y 1) := fun y hy => by
    by_cases ha : p.1 j = 0
    · have hy1 : 0 < y 1 := by simpa [r, neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
      exact ⟨hy1.le, Or.inl ha⟩
    · have hy1 : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
        simpa [r, neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
      exact ⟨hy1.1.le, Or.inr hy1.2.le⟩
  obtain ⟨ε, hε0, _, hfp_sm, C_fp, hC_fp0, hfp_dec⟩ := flatPlane_smooth_and_decay hg hp j b hb
  have hUfp_open : IsOpen {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} := by
    by_cases ha : p.1 j = 0
    · have : {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} = {y | -ε < y 1} := by
        ext y; simp [ha]
      rw [this]; exact isOpen_lt continuous_const coord1_cont
    · have : {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} =
          {y | -ε < y 1} ∩ {y | y 1 < 6 * length (p.1 j) + ε} := by ext y; simp [ha]
      rw [this]; exact (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
  have hval_Ufp : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      y ∈ {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} := fun y hy =>
    ⟨by linarith [hy.1], hy.2.imp id fun h => by linarith⟩
  have hfp_cd_strip : ContDiffOn ℝ ∞ fp r.strip :=
    hfp_sm.mono fun y hy => hval_Ufp y (hstrip_val y hy)
  have hvξ_cd_strip : ContDiffOn ℝ (m : WithTop ℕ∞) v_ξ r.strip := fun y hy =>
    (neckField_contDiffAt_valid hg hp hsrc_ξ j b hb (hstrip_val y hy)).contDiffWithinAt
  have hvζ_cd_strip : ContDiffOn ℝ (m : WithTop ℕ∞) v_ζ r.strip := fun y hy =>
    (neckField_contDiffAt_valid hg hp hsrc_ζ j b hb (hstrip_val y hy)).contDiffWithinAt
  -- 1. Continuity on `valid`
  have hcont : ContinuousOn (g.neckForm p (diffForm w p ξ ζ) j b) {y | valid (p.1 j) (y 1)} := by
    rw [continuousOn_pi]
    rintro ⟨a, i⟩ y hy
    have heq_on : Set.EqOn (fun y' => g.neckForm p (diffForm w p ξ ζ) j b y' (a, i))
        (fun y' => dnform2 g j (cst a) i (fp y') (v_ξ y') (v_ζ y')
          (fderiv ℝ fp y' (planeDir a)) (fderiv ℝ fp y' (planeDir (1 - a)))
          (fderiv ℝ v_ξ y' (planeDir a)) (fderiv ℝ v_ξ y' (planeDir (1 - a)))
          (fderiv ℝ v_ζ y' (planeDir a)) (fderiv ℝ v_ζ y' (planeDir (1 - a))))
        {y' | valid (p.1 j) (y' 1)} := fun y' hy' =>
      neckForm_diffForm_eq hg hp hsp heq hdom_nhds j b hb hy' a i
    refine ContinuousWithinAt.congr ?_ heq_on (heq_on hy)
    have hfp_at : ContDiffAt ℝ ∞ fp y := hfp_sm.contDiffAt (hUfp_open.mem_nhds (hval_Ufp y hy))
    have hvξ_at : ContDiffAt ℝ (m : WithTop ℕ∞) v_ξ y := neckField_contDiffAt_valid hg hp hsrc_ξ j b hb hy
    have hvζ_at : ContDiffAt ℝ (m : WithTop ℕ∞) v_ζ y := neckField_contDiffAt_valid hg hp hsrc_ζ j b hb hy
    have hq_mem : (fp y, v_ξ y) ∈ exp2Dom g j := mem_exp2Dom_of_dom_b hg hp hdom0 j b hy
    have hpair_c : ContinuousAt (fun y' => (fp y', v_ξ y')) y := hfp_at.continuousAt.prod hvξ_at.continuousAt
    have hcoeff_c : ∀ {h : I.V × I.R → ℝ}, ContDiffOn ℝ ∞ h (exp2Dom g j) →
        ContinuousAt (fun y' => h (fp y', v_ξ y')) y := fun {h} hh =>
      ContinuousAt.comp (g := h) (hh.continuousOn.continuousAt ((exp2Dom_open hg j).mem_nhds hq_mem)) hpair_c
    have hfp_fd_c : ∀ d : Fin 2, ContinuousAt (fun y' => fderiv ℝ fp y' (planeDir d)) y := fun d =>
      (ContinuousLinearMap.apply ℝ I.V (planeDir d)).continuous.continuousAt.comp
        ((hfp_at.fderiv_right (m := 1)
          (by change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
              exact WithTop.coe_le_coe.mpr le_top)).continuousAt)
    have hvξ_fd_c : ∀ d : Fin 2, ContinuousAt (fun y' => fderiv ℝ v_ξ y' (planeDir d)) y := fun d =>
      (ContinuousLinearMap.apply ℝ I.R (planeDir d)).continuous.continuousAt.comp
        ((hvξ_at.fderiv_right (m := 1) (by exact_mod_cast (show 1 + 1 ≤ m by omega))).continuousAt)
    have hvζ_fd_c : ∀ d : Fin 2, ContinuousAt (fun y' => fderiv ℝ v_ζ y' (planeDir d)) y := fun d =>
      (ContinuousLinearMap.apply ℝ I.R (planeDir d)).continuous.continuousAt.comp
        ((hvζ_at.fderiv_right (m := 1) (by exact_mod_cast (show 1 + 1 ≤ m by omega))).continuousAt)
    have hvζ_c : ∀ γ, ContinuousAt (fun y' => v_ζ y' γ) y := fun γ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) γ).continuous.continuousAt.comp hvζ_at.continuousAt
    have hnf_c : Continuous (g.nodeFrame j).toLinearMap := LinearMap.continuous_of_finiteDimensional _
    have hdn_at : ContinuousAt (fun y' => dnform2 g j (cst a) i (fp y') (v_ξ y') (v_ζ y')
          (fderiv ℝ fp y' (planeDir a)) (fderiv ℝ fp y' (planeDir (1 - a)))
          (fderiv ℝ v_ξ y' (planeDir a)) (fderiv ℝ v_ξ y' (planeDir (1 - a)))
          (fderiv ℝ v_ζ y' (planeDir a)) (fderiv ℝ v_ζ y' (planeDir (1 - a)))) y := by
      unfold dnform2
      refine (((((continuousAt_finset_sum_b fun α _ => continuousAt_finset_sum_b fun γ _ =>
          ((hcoeff_c (d2_smooth hg j (coeffU_smooth hg j i α) γ)).mul (hvζ_c γ)).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).continuous.comp hnf_c).continuousAt.comp
              (hfp_fd_c a))).add
        (continuousAt_finset_sum_b fun β _ => continuousAt_finset_sum_b fun γ _ =>
          ((hcoeff_c (d2_smooth hg j (coeffV_smooth hg j i β) γ)).mul (hvζ_c γ)).mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).continuous.continuousAt.comp
              (hvξ_fd_c a)))).add
        (continuousAt_finset_sum_b fun α _ => continuousAt_finset_sum_b fun γ _ =>
          ((hcoeff_c (d2_smooth hg j (coeffU'_smooth hg j (cst a) i α) γ)).mul (hvζ_c γ)).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).continuous.comp hnf_c).continuousAt.comp
              (hfp_fd_c (1 - a))))).add
        (continuousAt_finset_sum_b fun β _ => continuousAt_finset_sum_b fun γ _ =>
          ((hcoeff_c (d2_smooth hg j (coeffV'_smooth hg j (cst a) i β) γ)).mul (hvζ_c γ)).mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).continuous.continuousAt.comp
              (hvξ_fd_c (1 - a))))).add
        (continuousAt_finset_sum_b fun β _ =>
          (hcoeff_c (coeffV_smooth hg j i β)).mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).continuous.continuousAt.comp
              (hvζ_fd_c a)))).add
        (continuousAt_finset_sum_b fun β _ =>
          (hcoeff_c (coeffV'_smooth hg j (cst a) i β)).mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).continuous.continuousAt.comp
              (hvζ_fd_c (1 - a))))
    exact hdn_at.continuousWithinAt
  -- 2. Periodicity on `r`
  have hper : IsPeriodicIn r (g.neckForm p (diffForm w p ξ ζ) j b) := by
    filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
    have hshift_r : y + planeDir 0 ∈ r.strip := by
      by_cases ha : p.1 j = 0 <;>
        simpa [r, neckKind, ha, PieceKind.region, CylinderRegion.strip, planeDir,
          EuclideanSpace.single_apply] using hy
    have hy_val : valid (p.1 j) (y 1) := hstrip_val y hy
    have hy1_val : valid (p.1 j) ((y + planeDir 0) 1) := hstrip_val _ hshift_r
    have hfp_p : fp (y + planeDir 0) = fp y := by
      simpa using flatPlane_add_int_valid hg hp j b hy_val 1
    have hvξ_p : v_ξ (y + planeDir 0) = v_ξ y := by
      simpa using neckField_add_int_wide hg hp (w.fld p ξ) j b (valid_mem_wide_pf hy_val) 1
    have hvζ_p : v_ζ (y + planeDir 0) = v_ζ y := by
      simpa using neckField_add_int_wide hg hp (w.fld p ζ) j b (valid_mem_wide_pf hy_val) 1
    have hfd_p : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : PlaneCoord → E),
        (∀ z ∈ r.strip, φ (z + planeDir 0) = φ z) →
        fderiv ℝ φ (y + planeDir 0) = fderiv ℝ φ y := fun φ hφ => by
      have hev : (fun z => φ (z + planeDir 0)) =ᶠ[𝓝 y] φ := by
        filter_upwards [r.isOpen_strip.mem_nhds hy] with z hz using hφ z hz
      rw [← fderiv_comp_add_right (planeDir 0), hev.fderiv_eq]
    have hfp_fd_p := hfd_p (E := I.V) fp fun z hz => by
      simpa using flatPlane_add_int_valid hg hp j b (hstrip_val z hz) 1
    have hvξ_fd_p := hfd_p (E := I.R) v_ξ fun z hz => by
      simpa using neckField_add_int_wide hg hp (w.fld p ξ) j b (valid_mem_wide_pf (hstrip_val z hz)) 1
    have hvζ_fd_p := hfd_p (E := I.R) v_ζ fun z hz => by
      simpa using neckField_add_int_wide hg hp (w.fld p ζ) j b (valid_mem_wide_pf (hstrip_val z hz)) 1
    dsimp only [fp, v_ξ, v_ζ] at hfp_p hvξ_p hvζ_p hfp_fd_p hvξ_fd_p hvζ_fd_p
    funext ⟨a, i⟩
    rw [neckForm_diffForm_eq hg hp hsp heq hdom_nhds j b hb hy1_val a i,
      neckForm_diffForm_eq hg hp hsp heq hdom_nhds j b hb hy_val a i,
      hfp_p, hvξ_p, hvζ_p, hfp_fd_p, hvξ_fd_p, hvζ_fd_p]
  -- 3. Weighted Sobolev norm existence
  refine ⟨hcont, hper, ?_⟩
  -- Extract weak jets and decay for v_ξ and v_ζ
  have extract_piece : ∀ {u_x : (w.f p).X}, g.SourceSq p (w.fld p u_x) (w.coeff p u_x) (‖u_x‖ ^ 2) →
      ∃ (c_u : I.R) (Ju : List (Fin 2) → PlaneCoord → I.R),
        HasCovJet r.strip 0 g.D.k (g.neckField p (w.fld p u_x) j b) Ju ∧
        (∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k → ∀ β,
          InWeightedL2 r g.D.δ (fun y => Ju u y β)) ∧
        (∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ y ∈ r.strip, ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => g.neckField p (w.fld p u_x) j b z - c_u) y‖ ≤
            Cu * Real.exp (-g.D.δ * r.distance y)) := by
    intro u_x hsrc_u
    obtain ⟨C₂, hC₂0, hneck⟩ := neck_sobolev_bound hg
    obtain ⟨c_u, _, _, hdec_u⟩ := hneck p hp (w.fld p u_x) (w.coeff p u_x) (‖u_x‖ ^ 2) hsrc_u j
    have hnorm_u : ∃ c' s', HasPieceNormSq r 0 g.D.k g.D.δ c' (g.neckField p (w.fld p u_x) j b) s' := by
      rcases hsrc_u with ⟨_, _, b_sq, _, hcyl, _⟩
      have hcj := hcyl j
      by_cases ha : p.1 j = 0
      · simp only [CylSq, ha, ↓reduceIte] at hcj
        rcases hcj with ⟨x, y', hx, hy', _⟩
        cases b
        · exact ⟨_, y', by simpa [r, neckKind, ha] using hy'.2.2.2⟩
        · exact ⟨_, x, by simpa [r, neckKind, ha] using hx.2.2.2⟩
      · have hbt : b = true := hb.resolve_left ha
        subst hbt
        simp only [CylSq, ha, ↓reduceIte] at hcj
        rcases hcj with ⟨c', hc'⟩
        exact ⟨c', b_sq j, by simpa [r, neckKind, ha] using hc'.2.2.2⟩
    rcases hnorm_u with ⟨c', s', hpn⟩
    obtain ⟨Ju, hJu, hJu_l2⟩ := inWeightedL2_of_hasPieceNormSq hae hpn
    refine ⟨c_u, Ju, hJu, hJu_l2, C₂ * Real.sqrt (‖u_x‖ ^ 2), by positivity, fun y hy l hl => ?_⟩
    have h0 := hdec_u b y (hstrip_val y hy) l hl
    calc ‖iteratedFDeriv ℝ l (fun z => g.neckField p (w.fld p u_x) j b z - c_u) y‖
        ≤ C₂ * Real.exp (-g.D.δ * r.distance y) * Real.sqrt (‖u_x‖ ^ 2) := by
          simpa [r, neckKind] using h0
      _ = C₂ * Real.sqrt (‖u_x‖ ^ 2) * Real.exp (-g.D.δ * r.distance y) := by ring
  obtain ⟨c_ξ, J_ξ, hJ_ξ, hJ_ξ_l2, C_ξ, hC_ξ0, hdec_ξ⟩ := extract_piece hsrc_ξ
  obtain ⟨c_ζ, J_ζ, hJ_ζ, hJ_ζ_l2, C_ζ, hC_ζ0, hdec_ζ⟩ := extract_piece hsrc_ζ
  -- Build combined state `z₃ : PlaneCoord → StateIdx I → ℝ`
  let e := stateEquiv g j
  let z₃ : PlaneCoord → StateIdx I → ℝ := fun y => e.symm ((fp y, v_ξ y), v_ζ y)
  let Jz₃ : List (Fin 2) → PlaneCoord → StateIdx I → ℝ := fun u y a =>
    match a with
    | Sum.inl α => partialWord u (fun y' => g.nodeFrame j (fp y') α) y
    | Sum.inr (Sum.inl β) => J_ξ u y β
    | Sum.inr (Sum.inr γ) => J_ζ u y γ
  obtain ⟨K, hK_cpt, hK_sub, hK_mem⟩ := flatAndField_compact_image hg hp hdom0 hsrc_ξ j b hb
  let R_ζ : ℝ := C_ζ + ‖c_ζ‖
  let Ω₃ : Set (StateIdx I → ℝ) := e ⁻¹' (exp2Dom g j ×ˢ Set.univ)
  let K₃ : Set (StateIdx I → ℝ) := e ⁻¹' (K ×ˢ Metric.closedBall (0 : I.R) R_ζ)
  have hΩ₃ : IsOpen Ω₃ := ((exp2Dom_open hg j).prod isOpen_univ).preimage e.continuous
  have hK₃ : IsCompact K₃ := by
    have h := (hK_cpt.prod (isCompact_closedBall (0 : I.R) R_ζ)).image e.symm.continuous
    convert h using 1; ext q; constructor
    · intro hq; exact ⟨e q, hq, e.symm_apply_apply q⟩
    · rintro ⟨x, hx, rfl⟩; simp only [K₃, mem_preimage, e.apply_symm_apply]; exact hx
  have hK₃Ω₃ : K₃ ⊆ Ω₃ := fun q hq => ⟨hK_sub hq.1, trivial⟩
  have hz₃_cd : ContDiffOn ℝ (m : WithTop ℕ∞) z₃ r.strip :=
    (e.symm.contDiff.comp_contDiffOn
      (((hfp_cd_strip.of_le (WithTop.coe_le_coe.mpr le_top)).prod hvξ_cd_strip).prod hvζ_cd_strip))
  have hz₃K : ∀ y ∈ r.strip, z₃ y ∈ K₃ := fun y hy => by
    simp only [K₃, mem_preimage, z₃, e.apply_symm_apply]
    refine ⟨hK_mem y (hstrip_val y hy), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 := hdec_ζ y hy 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at h0
    have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
    calc ‖v_ζ y‖ = ‖(v_ζ y - c_ζ) + c_ζ‖ := by simp
      _ ≤ ‖v_ζ y - c_ζ‖ + ‖c_ζ‖ := norm_add_le _ _
      _ ≤ C_ζ * Real.exp (-g.D.δ * r.distance y) + ‖c_ζ‖ := by linarith
      _ ≤ C_ζ * 1 + ‖c_ζ‖ := by nlinarith
      _ = R_ζ := by ring
  have hz₃_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ r.strip, ‖partialWord u z₃ y‖ ≤ M * Real.exp (-g.D.δ * r.distance y) := by
    intro u hu1 hum
    let M : ℝ := max (‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ * C_fp) (max C_ξ C_ζ)
    refine ⟨M, by positivity, fun y hy => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [partialWord_pi_apply r.isOpen_strip hz₃_cd u hum y hy a]
    rcases a with α | (β | γ)
    · have hcd_fp : ContDiffOn ℝ ∞ (fun y' => g.nodeFrame j (fp y') α) r.strip :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
          (g.nodeFrame j).toLinearMap.toContinuousLinearMap).contDiff.comp_contDiffOn hfp_cd_strip
      let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
        (g.nodeFrame j).toLinearMap.toContinuousLinearMap
      have hpw_L : partialWord u (fun y' => L (fp y')) y = L (partialWord u fp y) := by
        have haux : ∀ (v : List (Fin 2)) (z : PlaneCoord), z ∈ r.strip →
            partialWord v (fun y' => L (fp y')) z = L (partialWord v fp z) := by
          intro v; induction v with
          | nil => intro z _; rfl
          | cons d v ih =>
            intro z hz
            have hcd : ContDiffOn ℝ ∞ (partialWord v fp) r.strip := by
              clear ih; induction v with
              | nil => exact hfp_cd_strip
              | cons d' v' ih' => exact (ih'.fderiv_of_isOpen r.isOpen_strip (by simp)).clm_apply contDiffOn_const
            have hdiff := (hcd.contDiffAt (r.isOpen_strip.mem_nhds hz)).differentiableAt (by simp)
            have hev : partialWord v (fun y' => L (fp y')) =ᶠ[𝓝 z] fun y' => L (partialWord v fp y') := by
              filter_upwards [r.isOpen_strip.mem_nhds hz] with y' hy' using ih y' hy'
            change fderiv ℝ (partialWord v (fun y' => L (fp y'))) z (planeDir d) = _
            rw [hev.fderiv_eq]
            change fderiv ℝ (L ∘ partialWord v fp) z (planeDir d) = _
            rw [(L.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]; rfl
        exact haux u y hy
      change ‖partialWord u (fun y' => L (fp y')) y‖ ≤ _
      rw [hpw_L]
      have hL_le : ‖L‖ ≤ ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
        exact (norm_le_pi_norm _ α).trans (ContinuousLinearMap.le_opNorm _ x)
      calc ‖L (partialWord u fp y)‖ ≤ ‖L‖ * ‖partialWord u fp y‖ := L.le_opNorm _
        _ ≤ ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ *
              (C_fp * Real.exp (-g.D.δ * r.distance y)) :=
            mul_le_mul hL_le (hfp_dec y hy u hu1 (by omega)) (norm_nonneg _) (norm_nonneg _)
        _ ≤ M * Real.exp (-g.D.δ * r.distance y) := by
            have := le_max_left (‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ * C_fp) (max C_ξ C_ζ)
            nlinarith [Real.exp_pos (-g.D.δ * r.distance y)]
    · change ‖partialWord u (fun y' => v_ξ y' β) y‖ ≤ _
      rw [← partialWord_pi_apply r.isOpen_strip hvξ_cd_strip u hum y hy β]
      calc ‖partialWord u v_ξ y β‖
          ≤ ‖partialWord u v_ξ y‖ := norm_le_pi_norm _ β
        _ = ‖partialWord u (fun z => v_ξ z - c_ξ) y‖ := by
            rw [partialWord_sub_const v_ξ c_ξ u hu1 y]
        _ ≤ ‖iteratedFDeriv ℝ u.length (fun z => v_ξ z - c_ξ) y‖ :=
            norm_partialWord_le_norm_iteratedFDeriv r.isOpen_strip
              ((hvξ_cd_strip.sub contDiffOn_const).of_le (by exact_mod_cast hum)) hy
        _ ≤ C_ξ * Real.exp (-g.D.δ * r.distance y) := hdec_ξ y hy u.length (by omega)
        _ ≤ M * Real.exp (-g.D.δ * r.distance y) :=
            mul_le_mul_of_nonneg_right ((le_max_left C_ξ C_ζ).trans (le_max_right _ _)) (Real.exp_pos _).le
    · change ‖partialWord u (fun y' => v_ζ y' γ) y‖ ≤ _
      rw [← partialWord_pi_apply r.isOpen_strip hvζ_cd_strip u hum y hy γ]
      calc ‖partialWord u v_ζ y γ‖
          ≤ ‖partialWord u v_ζ y‖ := norm_le_pi_norm _ γ
        _ = ‖partialWord u (fun z => v_ζ z - c_ζ) y‖ := by
            rw [partialWord_sub_const v_ζ c_ζ u hu1 y]
        _ ≤ ‖iteratedFDeriv ℝ u.length (fun z => v_ζ z - c_ζ) y‖ :=
            norm_partialWord_le_norm_iteratedFDeriv r.isOpen_strip
              ((hvζ_cd_strip.sub contDiffOn_const).of_le (by exact_mod_cast hum)) hy
        _ ≤ C_ζ * Real.exp (-g.D.δ * r.distance y) := hdec_ζ y hy u.length (by omega)
        _ ≤ M * Real.exp (-g.D.δ * r.distance y) :=
            mul_le_mul_of_nonneg_right ((le_max_right C_ξ C_ζ).trans (le_max_right _ _)) (Real.exp_pos _).le
  have hJz₃ : HasCovJet r.strip 0 (m + 1) z₃ Jz₃ := by
    refine hasCovJet_pi_of_coord r.isOpen_strip (fun a u y _ => Jz₃ u y a) fun a => ?_
    rcases a with α | (β | γ)
    · exact hasCovJet_of_contDiffOn_nat (ι := Fin 1) r.isOpen_strip fun _ =>
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
          (g.nodeFrame j).toLinearMap.toContinuousLinearMap).contDiff.comp_contDiffOn hfp_cd_strip).of_le
          (WithTop.coe_le_coe.mpr le_top)
    · exact hasCovJet_pi_of_coord r.isOpen_strip (fun _ u y _ => J_ξ u y β) fun _ => by
        intro w
        induction w with
        | nil =>
          intro _
          filter_upwards [hJ_ξ [] (by omega)] with y hy; funext _; exact congrFun hy β
        | cons d w ih =>
          intro hlen
          have hstep := hJ_ξ (d :: w) (by simp only [List.length_cons] at hlen ⊢ ; omega)
          have hlen_w : w.length ≤ m + 1 := by simp only [List.length_cons] at hlen; omega
          rcases hstep with ⟨hprev, hcov_prev, hd_vec, hwd_vec, hgd_eq⟩
          have hprev_eq := chartWeakCovWord_zero_ae_unique r.isOpen_strip w EventuallyEq.rfl hcov_prev
            (hJ_ξ w (by omega))
          refine ⟨fun y _ => J_ξ w y β, ih hlen_w, fun y _ => J_ξ (d :: w) y β, fun _ => ?_,
            Eventually.of_forall fun _ => by simp⟩
          exact chartWeakDeriv_congr_right (hgd_eq.symm.mono fun x hx => by simpa using congrFun hx β)
            (chartWeakDeriv_congr_left (hprev_eq.mono fun x hx => by simpa using congrFun hx β) (hwd_vec β))
    · exact hasCovJet_pi_of_coord r.isOpen_strip (fun _ u y _ => J_ζ u y γ) fun _ => by
        intro w
        induction w with
        | nil =>
          intro _
          filter_upwards [hJ_ζ [] (by omega)] with y hy; funext _; exact congrFun hy γ
        | cons d w ih =>
          intro hlen
          have hstep := hJ_ζ (d :: w) (by simp only [List.length_cons] at hlen ⊢ ; omega)
          have hlen_w : w.length ≤ m + 1 := by simp only [List.length_cons] at hlen; omega
          rcases hstep with ⟨hprev, hcov_prev, hd_vec, hwd_vec, hgd_eq⟩
          have hprev_eq := chartWeakCovWord_zero_ae_unique r.isOpen_strip w EventuallyEq.rfl hcov_prev
            (hJ_ζ w (by omega))
          refine ⟨fun y _ => J_ζ w y γ, ih hlen_w, fun y _ => J_ζ (d :: w) y γ, fun _ => ?_,
            Eventually.of_forall fun _ => by simp⟩
          exact chartWeakDeriv_congr_right (hgd_eq.symm.mono fun x hx => by simpa using congrFun hx γ)
            (chartWeakDeriv_congr_left (hprev_eq.mono fun x hx => by simpa using congrFun hx γ) (hwd_vec γ))
  have hJz₃_top : ∀ u : List (Fin 2), u.length = m + 1 → ∀ a : StateIdx I,
      InWeightedL2 r g.D.δ (fun y => Jz₃ u y a) := by
    intro u hu a
    rcases a with α | (β | γ)
    · exact inWeightedL2_flatPlane_deriv hg hp j b hb α (by omega) (by omega)
    · exact hJ_ξ_l2 u (by omega) (by omega) β
    · exact hJ_ζ_l2 u (by omega) (by omega) γ
  -- Helper for each `(a, i)` coordinate of `g.neckForm p (diffForm w p ξ ζ) j b`
  have hcoord_exist : ∀ l : Fin 2 × G.UnitFrame (I := I),
      ∃ Jl : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
        HasCovJet r.strip 0 (m + 1) (fun y _ => g.neckForm p (diffForm w p ξ ζ) j b y l) Jl ∧
        ∀ u : List (Fin 2), u.length ≤ m + 1 → InWeightedL2 r g.D.δ (fun y => Jl u y 0) := by
    rintro ⟨a, i⟩
    -- Helper for `F (z₃ y) * g_fac y`
    have mk_fp : ∀ {H : I.V × I.R → ℝ} (hH : ContDiffOn ℝ ∞ H (exp2Dom g j))
        (γ α : G.UnitFrame (I := I)) (a' : Fin 2),
        ∃ Jt : List (Fin 2) → PlaneCoord → Fin 1 → ℝ, HasCovJet r.strip 0 (m + 1)
          (fun y (_ : Fin 1) => H (fp y, v_ξ y) * v_ζ y γ * g.nodeFrame j (fderiv ℝ fp y (planeDir a')) α) Jt ∧
          ∀ u, u.length ≤ m + 1 → InWeightedL2 r g.D.δ (fun y => Jt u y 0) := by
      intro H hH γ α a'
      let F : (StateIdx I → ℝ) → ℝ := fun q => H (e q).1 * (e q).2 γ
      have hF : ContDiffOn ℝ ∞ F Ω₃ :=
        (hH.comp (contDiff_fst.comp e.contDiff).contDiffOn fun q hq => hq.1).mul
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) γ).contDiff.comp
            (contDiff_snd.comp e.contDiff)).contDiffOn)
      let g_fac : PlaneCoord → ℝ := fun y => g.nodeFrame j (fderiv ℝ fp y (planeDir a')) α
      let g_fac' : PlaneCoord → ℝ := partialWord [a'] (fun y => g.nodeFrame j (fp y) α)
      have hg'_cd : ContDiffOn ℝ ∞ g_fac' r.strip :=
        (((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
          (g.nodeFrame j).toLinearMap.toContinuousLinearMap).contDiff.comp_contDiffOn hfp_cd_strip).fderiv_of_isOpen
          r.isOpen_strip (by simp)).clm_apply contDiffOn_const)
      have hJg : HasCovJet r.strip 0 (m + 1) (fun y (_ : Fin 1) => g_fac' y)
          (fun v y (_ : Fin 1) => partialWord (v ++ [a']) (fun y' => g.nodeFrame j (fp y') α) y) := by
        have h := hasCovJet_of_contDiffOn_nat (ι := Fin 1) r.isOpen_strip (m := m + 1)
          (f := fun y _ => g_fac' y) fun _ => hg'_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        have hpw_app : ∀ v : List (Fin 2), partialWord v g_fac' =
            partialWord (v ++ [a']) (fun y' => g.nodeFrame j (fp y') α) := by
          intro v; induction v with
          | nil => rfl
          | cons d v ih => funext y; change fderiv ℝ (partialWord v g_fac') y (planeDir d) = _; rw [ih]; rfl
        simpa [hpw_app] using h
      have hJg_bdd : ∃ Cg, ∀ y ∈ r.strip, ‖partialWord ([] ++ [a']) (fun y' => g.nodeFrame j (fp y') α) y‖ ≤ Cg := by
        obtain ⟨M, _, hM⟩ := hz₃_dec [a'] (by simp) (by simp; omega)
        refine ⟨M, fun y hy => ?_⟩
        have h1 := partialWord_pi_apply r.isOpen_strip hz₃_cd [a'] (by simp; omega) y hy (Sum.inl α)
        have h2 : ‖partialWord [a'] (fun y' => g.nodeFrame j (fp y') α) y‖ ≤ ‖partialWord [a'] z₃ y‖ := by
          change ‖partialWord [a'] (fun y' => z₃ y' (Sum.inl α)) y‖ ≤ _
          rw [← h1]; exact norm_le_pi_norm _ (Sum.inl α)
        have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
        exact h2.trans ((hM y hy).trans (by nlinarith))
      obtain ⟨Jt, hJt, hJt_l2⟩ := inWeightedL2_comp_mul_term hδ0 hae hexp hΩ₃ hK₃ hK₃Ω₃ hF hm2
        hz₃_cd hz₃K hz₃_dec hJz₃ hJz₃_top (hg'_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hJg hJg_bdd
        (fun v hv => inWeightedL2_flatPlane_deriv hg hp j b hb α (by simp) (by simp; omega))
      refine ⟨Jt, ?_, hJt_l2⟩
      have hae_eq : (fun y (_ : Fin 1) => F (z₃ y) * g_fac' y) =ᵐ[volume.restrict r.strip]
          (fun y _ => H (fp y, v_ξ y) * v_ζ y γ * g_fac y) := by
        filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
        funext _
        have hdiff := (hfp_cd_strip.contDiffAt (r.isOpen_strip.mem_nhds hy)).differentiableAt (by simp)
        let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
          (g.nodeFrame j).toLinearMap.toContinuousLinearMap
        have hgf : g_fac' y = g_fac y := by
          change fderiv ℝ (L ∘ fp) y (planeDir a') = L (fderiv ℝ fp y (planeDir a'))
          rw [(L.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv]; rfl
        simp only [F, z₃, e.apply_symm_apply, hgf]
      exact fun u hu => chartWeakCovWord_congr_left_b hae_eq (hJt u hu)
    have mk_v : ∀ {u_x : (w.f p).X} {vu : PlaneCoord → I.R} {Ju : List (Fin 2) → PlaneCoord → I.R}
        {F : (StateIdx I → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω₃)
        (hvu_cd : ContDiffOn ℝ (m : WithTop ℕ∞) vu r.strip)
        (hJu : HasCovJet r.strip 0 g.D.k vu Ju)
        (hJu_l2 : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k → ∀ β,
          InWeightedL2 r g.D.δ (fun y => Ju u y β))
        {Cu : ℝ} (hCu0 : 0 ≤ Cu) {cu : I.R}
        (hdec_u : ∀ y ∈ r.strip, ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => vu z - cu) y‖ ≤ Cu * Real.exp (-g.D.δ * r.distance y))
        (β : G.UnitFrame (I := I)) (a' : Fin 2),
        ∃ Jt : List (Fin 2) → PlaneCoord → Fin 1 → ℝ, HasCovJet r.strip 0 (m + 1)
          (fun y (_ : Fin 1) => F (z₃ y) * fderiv ℝ vu y (planeDir a') β) Jt ∧
          ∀ u, u.length ≤ m + 1 → InWeightedL2 r g.D.δ (fun y => Jt u y 0) := by
      intro _ vu Ju F hF hvu_cd hJu hJu_l2 Cu hCu0 cu hdec_u β a'
      have hg_cd : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun y => fderiv ℝ vu y (planeDir a') β) r.strip :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).contDiff.comp_contDiffOn
          ((hvu_cd.fderiv_of_isOpen r.isOpen_strip (m := ((m - 1 : ℕ) : WithTop ℕ∞))
            (by exact_mod_cast (show (m - 1) + 1 ≤ m by omega))).clm_apply contDiffOn_const)
      have hJg := hasCovJet_shift r.isOpen_strip (hvu_cd.of_le (by exact_mod_cast (show 1 ≤ m by omega)))
        (by rwa [hm_succ2]) a' β
      have hJg_bdd : ∃ Cg, ∀ y ∈ r.strip, ‖shiftedJet vu Ju a' β [] y 0‖ ≤ Cg := by
        refine ⟨Cu, fun y hy => ?_⟩
        change ‖fderiv ℝ vu y (planeDir a') β‖ ≤ Cu
        have h1 : fderiv ℝ vu y (planeDir a') β = partialWord [a'] (fun z => vu z - cu) y β := by
          rw [partialWord_sub_const vu cu [a'] (by simp) y]; rfl
        rw [h1]
        have h2 := (norm_le_pi_norm (partialWord [a'] (fun z => vu z - cu) y) β).trans
          (norm_partialWord_le_norm_iteratedFDeriv r.isOpen_strip
            ((hvu_cd.sub contDiffOn_const).of_le
              (by simp only [List.length_singleton]; exact_mod_cast (show 1 ≤ m by omega))) hy)
        have h3 := hdec_u y hy 1 (by omega)
        have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
        exact h2.trans (h3.trans (by nlinarith))
      have hJg_l2 : ∀ v : List (Fin 2), v.length ≤ m + 1 →
          InWeightedL2 r g.D.δ (fun y => shiftedJet vu Ju a' β v y 0) := by
        intro v hv
        cases v with
        | nil =>
          have h0_ae := shiftedJet_nil_ae_eq r.isOpen_strip
            (hvu_cd.of_le (by exact_mod_cast (show 1 ≤ m by omega))) (by rwa [hm_succ2]) a' β
          change ∀ᵐ y ∂volume.restrict r.strip, shiftedJet vu Ju a' β [] y 0 = Ju [a'] y β at h0_ae
          rw [ae_restrict_iff' r.isOpen_strip.measurableSet] at h0_ae
          have h0_per : (fun y => shiftedJet vu Ju a' β [] y 0) =ᵐ[volume.restrict r.period]
              (fun y => Ju [a'] y β) := by
            filter_upwards [hae, ae_restrict_of_ae h0_ae] with y hy hpy using hpy hy
          exact inWeightedL2_congr_ae h0_per.symm (hJu_l2 [a'] (by simp) (by simp; omega) β)
        | cons d v' =>
          exact hJu_l2 ((d :: v') ++ [a']) (by simp)
            (by simp only [List.length_cons, List.length_append, List.length_nil] at hv ⊢ ; omega) β
      exact inWeightedL2_comp_mul_term hδ0 hae hexp hΩ₃ hK₃ hK₃Ω₃ hF hm2
        hz₃_cd hz₃K hz₃_dec hJz₃ hJz₃_top hg_cd hJg hJg_bdd hJg_l2
    have hsum_combine : ∀ {α : Type} [Fintype α]
        {f_term : α → PlaneCoord → ℝ}
        (h : ∀ x : α, ∃ Jt : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
          HasCovJet r.strip 0 (m + 1) (fun y (_ : Fin 1) => f_term x y) Jt ∧
          ∀ u, u.length ≤ m + 1 → InWeightedL2 r g.D.δ (fun y => Jt u y 0)),
        ∃ Jt : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
          HasCovJet r.strip 0 (m + 1) (fun y (_ : Fin 1) => ∑ x : α, f_term x y) Jt ∧
          ∀ u, u.length ≤ m + 1 → InWeightedL2 r g.D.δ (fun y => Jt u y 0) := by
      intro α _ f_term h
      choose Jt hJt hJt_l2 using h
      refine ⟨fun u y i => ∑ x : α, Jt x u y i,
        hasCovJet_finset_sum r.isOpen_strip Finset.univ (fun x y _ => f_term x y) Jt (fun x _ => hJt x),
        fun u hu => inWeightedL2_finset_sum Finset.univ _ (fun x _ => hJt_l2 x u hu)⟩
    have hadd_combine : ∀ {f₁ f₂ : PlaneCoord → ℝ}
        (h₁ : ∃ J₁ : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
          HasCovJet r.strip 0 (m + 1) (fun y (_ : Fin 1) => f₁ y) J₁ ∧
          ∀ u, u.length ≤ m + 1 → InWeightedL2 r g.D.δ (fun y => J₁ u y 0))
        (h₂ : ∃ J₂ : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
          HasCovJet r.strip 0 (m + 1) (fun y (_ : Fin 1) => f₂ y) J₂ ∧
          ∀ u, u.length ≤ m + 1 → InWeightedL2 r g.D.δ (fun y => J₂ u y 0)),
        ∃ Jt : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
          HasCovJet r.strip 0 (m + 1) (fun y (_ : Fin 1) => f₁ y + f₂ y) Jt ∧
          ∀ u, u.length ≤ m + 1 → InWeightedL2 r g.D.δ (fun y => Jt u y 0) := by
      rintro f₁ f₂ ⟨J₁, hJ₁, hl₁⟩ ⟨J₂, hJ₂, hl₂⟩
      exact ⟨fun u y i => J₁ u y i + J₂ u y i, hasCovJet_add r.isOpen_strip hJ₁ hJ₂,
        fun u hu => inWeightedL2_add (hl₁ u hu) (hl₂ u hu)⟩
    have hF_d2 : ∀ {H : I.V × I.R → ℝ}, ContDiffOn ℝ ∞ H (exp2Dom g j) → ∀ γ,
        ContDiffOn ℝ ∞ (fun q : StateIdx I → ℝ => H (e q).1 * (e q).2 γ) Ω₃ := fun hH γ =>
      (hH.comp (contDiff_fst.comp e.contDiff).contDiffOn fun q hq => hq.1).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) γ).contDiff.comp
          (contDiff_snd.comp e.contDiff)).contDiffOn)
    have hF_plain : ∀ {H : I.V × I.R → ℝ}, ContDiffOn ℝ ∞ H (exp2Dom g j) →
        ContDiffOn ℝ ∞ (fun q : StateIdx I → ℝ => H (e q).1) Ω₃ := fun hH =>
      hH.comp (contDiff_fst.comp e.contDiff).contDiffOn fun q hq => hq.1
    have ht1 := hsum_combine fun α => hsum_combine fun γ =>
      mk_fp (d2_smooth hg j (coeffU_smooth hg j i α) γ) γ α a
    have ht2 := hsum_combine fun β => hsum_combine fun γ => by
      simpa [z₃, e.apply_symm_apply] using
        mk_v (u_x := ξ) (hF_d2 (d2_smooth hg j (coeffV_smooth hg j i β) γ) γ)
          hvξ_cd_strip hJ_ξ hJ_ξ_l2 hC_ξ0 hdec_ξ β a
    have ht3 := hsum_combine fun α => hsum_combine fun γ =>
      mk_fp (d2_smooth hg j (coeffU'_smooth hg j (cst a) i α) γ) γ α (1 - a)
    have ht4 := hsum_combine fun β => hsum_combine fun γ => by
      simpa [z₃, e.apply_symm_apply] using
        mk_v (u_x := ξ) (hF_d2 (d2_smooth hg j (coeffV'_smooth hg j (cst a) i β) γ) γ)
          hvξ_cd_strip hJ_ξ hJ_ξ_l2 hC_ξ0 hdec_ξ β (1 - a)
    have ht5 := hsum_combine fun β => by
      simpa [z₃, e.apply_symm_apply] using
        mk_v (u_x := ζ) (hF_plain (coeffV_smooth hg j i β))
          hvζ_cd_strip hJ_ζ hJ_ζ_l2 hC_ζ0 hdec_ζ β a
    have ht6 := hsum_combine fun β => by
      simpa [z₃, e.apply_symm_apply] using
        mk_v (u_x := ζ) (hF_plain (coeffV'_smooth hg j (cst a) i β))
          hvζ_cd_strip hJ_ζ hJ_ζ_l2 hC_ζ0 hdec_ζ β (1 - a)
    obtain ⟨Jl, hJl, hJl_l2⟩ := hadd_combine (hadd_combine (hadd_combine (hadd_combine (hadd_combine ht1 ht2) ht3) ht4) ht5) ht6
    refine ⟨Jl, ?_, hJl_l2⟩
    have hae_nf : (fun y (_ : Fin 1) => dnform2 g j (cst a) i (fp y) (v_ξ y) (v_ζ y)
          (fderiv ℝ fp y (planeDir a)) (fderiv ℝ fp y (planeDir (1 - a)))
          (fderiv ℝ v_ξ y (planeDir a)) (fderiv ℝ v_ξ y (planeDir (1 - a)))
          (fderiv ℝ v_ζ y (planeDir a)) (fderiv ℝ v_ζ y (planeDir (1 - a)))) =ᵐ[volume.restrict r.strip]
        (fun y (_ : Fin 1) => g.neckForm p (diffForm w p ξ ζ) j b y (a, i)) := by
      filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
      funext _
      exact (neckForm_diffForm_eq hg hp hsp heq hdom_nhds j b hb (hstrip_val y hy) a i).symm
    exact fun u hu => chartWeakCovWord_congr_left_b hae_nf (hJl u hu)
  choose Jc hJc hJc_l2 using hcoord_exist
  have hJ_all : HasCovJet r.strip 0 (g.D.k - 1) (g.neckForm p (diffForm w p ξ ζ) j b)
      (fun u y l => Jc l u y 0) := by
    rw [← hm_succ]
    exact hasCovJet_pi_of_coord r.isOpen_strip Jc hJc
  exact hasPieceNormSq_exists_of_inWeightedL2 hJ_all hae fun u hu l =>
    hJc_l2 l u (by omega)

/-- Main theorem for `XT3_GW_REG_FAMILY_RESIDUAL_DIFF_NECK_EXIST`:
weighted Sobolev norm existence for the neck/end directional derivative `diffForm w p ξ ζ`. -/
theorem proved : UniformNeckDiffExist := by
  intro I g w hg hw
  rcases hw.2.2.2.2.1 with ⟨C_emb, r₀, _, hr₀_pos, hemb⟩
  refine ⟨r₀ / 2, half_pos hr₀_pos, ?_⟩
  have hΩ_nhds : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ_nhds, hemb, hw.2.2.2.2.2] with p hp hemb_p hgood_p
  intro ξ hξ ζ
  have hdom_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ξ + t • ζ ∈ w.dom p := by
    let δt : ℝ := (r₀ / 2) / (‖ζ‖ + 1)
    have hδt_pos : 0 < δt := div_pos (half_pos hr₀_pos) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδt_pos] with t ht
    have ht_lt : |t| < δt := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hmul : |t| * ‖ζ‖ ≤ r₀ / 2 := by
      have h1 : |t| * ‖ζ‖ ≤ δt * (‖ζ‖ + 1) :=
        mul_le_mul ht_lt.le (by linarith) (norm_nonneg ζ) hδt_pos.le
      have h2 : δt * (‖ζ‖ + 1) = r₀ / 2 := div_mul_cancel₀ _ (by positivity)
      linarith
    have hnorm : ‖ξ + t • ζ‖ ≤ r₀ := calc
      ‖ξ + t • ζ‖ ≤ ‖ξ‖ + ‖t • ζ‖ := norm_add_le _ _
      _ = ‖ξ‖ + |t| * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ r₀ / 2 + r₀ / 2 := add_le_add hξ hmul
      _ = r₀ := add_halves r₀
    exact (hemb_p (ξ + t • ζ)).1 hnorm
  have hnode : ∀ j : Fin g.D.N, ∃ bj : ℝ,
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (diffForm w p ξ ζ) j) 0 bj := by
    intro j
    by_cases ha : p.1 j = 0
    · obtain ⟨hct, hpt, s₁, hs₁⟩ := neckDiff_piece_exist hg hp hgood_p.1 hgood_p.2.1 hdom_nhds j true (Or.inl ha)
      obtain ⟨hcf, hpf, s₂, hs₂⟩ := neckDiff_piece_exist hg hp hgood_p.1 hgood_p.2.1 hdom_nhds j false (Or.inl ha)
      refine ⟨s₁ + s₂, ?_⟩
      simp only [CylSq, ha, ↓reduceIte]
      exact ⟨s₁, s₂, ⟨ha ▸ hct, by simpa [neckKind, ha] using hpt, by simp, by simpa [neckKind, ha] using hs₁⟩,
        ⟨ha ▸ hcf, by simpa [neckKind, ha] using hpf, by simp, by simpa [neckKind, ha] using hs₂⟩, rfl⟩
    · obtain ⟨hct, hpt, s₁, hs₁⟩ := neckDiff_piece_exist hg hp hgood_p.1 hgood_p.2.1 hdom_nhds j true (Or.inr rfl)
      refine ⟨s₁, ?_⟩
      simp only [CylSq, ha, ↓reduceIte]
      exact ⟨0, hct, by simpa [neckKind, ha] using hpt, by simp, by simpa [neckKind, ha] using hs₁⟩
  choose b hb using hnode
  exact ⟨b, hb⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.Basic

import ImplicitAtlas.Specs.Full.GW.AtlasFredholmInclusionsParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.NodeEnd
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Basic

/-!
# Source Inclusion Lift (`XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA_INCLUSIONS_SOURCE`)

Proves `ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts.SourceLift`
(Pardon arXiv:1309.2370v6 §B.5.2): for every good geometric family `g` and `p` near `0`,
every continuous nodal unweighted `W^{k,2}` section `ξ` determines a field `v` realizing `ξ`
with finite weighted source energy `g.SourceSq p v 0 r` satisfying `r ≤ C * ‖ξ‖ ^ 2` for a
constant `C` independent of `ξ` (obtained via the Closed Graph Theorem into the weighted
source Banach space `S.X p`).
-/

noncomputable section
open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.Basic

set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

private lemma t2Space_of_metric (X : Type*) [MetricSpace X] : T2Space X where
  t2 x y hxy := by
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [Metric.mem_ball] at hzx hzy
    rw [dist_comm] at hzx
    linarith

private lemma disc_plane_log_arg {z : ℂ} (hz : z ≠ 0) :
    disc (plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))) = z := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  apply Complex.ext
  · have hmul : 2 * Real.pi * (-Complex.arg z / (2 * Real.pi)) = -Complex.arg z := by
      field_simp [hpi]; ring
    change Real.exp (-(-Real.log ‖z‖)) * Real.cos (2 * Real.pi * (-Complex.arg z / (2 * Real.pi))) = z.re
    rw [neg_neg, Real.exp_log hnorm, hmul, Real.cos_neg, Complex.cos_arg hz,
      Complex.norm_eq_abs, mul_div_cancel₀ _ (Complex.abs.ne_zero hz)]
  · have hmul : 2 * Real.pi * (-Complex.arg z / (2 * Real.pi)) = -Complex.arg z := by
      field_simp [hpi]; ring
    change -(Real.exp (-(-Real.log ‖z‖)) * Real.sin (2 * Real.pi * (-Complex.arg z / (2 * Real.pi)))) = z.im
    rw [neg_neg, Real.exp_log hnorm, hmul, Real.sin_neg, mul_neg, neg_neg, Complex.sin_arg,
      Complex.norm_eq_abs, mul_div_cancel₀ _ (Complex.abs.ne_zero hz)]

/-- Uniqueness of the constant mode on `PieceKind.bubbleEnd`. -/
private lemma bubbleEnd_isConstant_unique {ι : Type} [Fintype ι] {f : PlaneCoord → ι → ℝ}
    {c₁ c₂ : ι → ℝ} (h₁ : PieceKind.bubbleEnd.IsConstant f c₁)
    (h₂ : PieceKind.bubbleEnd.IsConstant f c₂) : c₁ = c₂ := by
  by_contra hne
  have hpos : 0 < ‖c₁ - c₂‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨R₁, hR₁⟩ := h₁ (‖c₁ - c₂‖ / 2) (half_pos hpos)
  obtain ⟨R₂, hR₂⟩ := h₂ (‖c₁ - c₂‖ / 2) (half_pos hpos)
  let y : PlaneCoord := !₂[0, max (max R₁ R₂) 0 + 1]
  have hy_pos : (0 : ℝ) < y 1 := by
    change 0 < max (max R₁ R₂) 0 + 1
    linarith [le_max_right (max R₁ R₂) 0]
  have hy₁ : R₁ ≤ y 1 := by
    change R₁ ≤ max (max R₁ R₂) 0 + 1
    linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
  have hy₂ : R₂ ≤ y 1 := by
    change R₂ ≤ max (max R₁ R₂) 0 + 1
    linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]
  have h1 := hR₁ y hy_pos hy₁
  have h2 := hR₂ y hy_pos hy₂
  have htri : ‖c₁ - c₂‖ ≤ ‖f y - c₁‖ + ‖f y - c₂‖ := by
    calc ‖c₁ - c₂‖ = ‖(f y - c₂) - (f y - c₁)‖ := by congr 1; abel
      _ ≤ ‖f y - c₂‖ + ‖f y - c₁‖ := norm_sub_le _ _
      _ = ‖f y - c₁‖ + ‖f y - c₂‖ := add_comm _ _
  linarith

/-- Continuity of the pointwise evaluation `x ↦ S.fld p x q` on the weighted source space `S.X p`,
deduced from `UniformSobolevBound` and the core/neck covering of `g.D.C p`. -/
private lemma continuous_source_eval {I : Context} {g : G I} (hg : g.Good)
    {S : SourceFiberSpaces g} {p : g.D.P} (hp : p ∈ g.D.Ω) (hSp : S.At p)
    {C_sob : ℝ} (hC_sob : 0 < C_sob)
    (hsobp : ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
      let n := Real.sqrt r
      ‖e‖ ≤ C_sob * n ∧
      (∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
        ‖iteratedFDeriv ℝ l (g.coreField p w i) z‖ ≤ C_sob * n) ∧
      ∀ j, let a := p.1 j
           let f := g.neckField p w j
           let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
           ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_sob * n ∧
             ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
               ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
                 C_sob * Real.exp (-g.D.δ * kind.region.distance y) * n)
    (q : g.D.C p) :
    Continuous (fun x : S.X p => S.fld p x q) := by
  haveI : T2Space I.R := @Pi.t2Space (Fin (Module.finrank ℝ I.V)) (fun _ => ℝ) _ (fun _ => t2Space_of_metric ℝ)
  have hk2 : 0 + 2 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  let ev : S.X p →ₗ[ℝ] I.V :=
    { toFun := fun x => S.fld p x q
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  suffices hbd : ∃ M : ℝ, ∀ x : S.X p, ‖ev x‖ ≤ M * ‖x‖ by
    obtain ⟨M, hM⟩ := hbd
    exact (ev.mkContinuous M hM).continuous
  by_cases hq_mid : q ∈ g.c.middle p (Real.exp (-1 / 4))
  · rcases hq_mid with ⟨j, w, hw_ann, hw_eq⟩
    have hnode := (hg.2.2.1.2 p hp).2.2 j
    by_cases hw1 : w.1 ≠ 0
    · let y : PlaneCoord := plane (-Real.log ‖w.1‖) (-Complex.arg w.1 / (2 * Real.pi))
      have hw1_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr hw1
      have hw1_lt1 : ‖w.1‖ < 1 :=
        lt_trans hw_ann.2.1 (Real.exp_lt_one_iff.mpr (by norm_num))
      have hy1_pos : 0 < y 1 := by
        show 0 < -Real.log ‖w.1‖
        exact neg_pos.mpr (Real.log_neg hw1_pos hw1_lt1)
      have hy_val : valid (p.1 j) (y 1) := by
        refine ⟨hy1_pos.le, ?_⟩
        by_cases ha : p.1 j = 0
        · exact Or.inl ha
        · right
          have hw2_lt1 : ‖w.2‖ < 1 :=
            lt_trans hw_ann.2.2 (Real.exp_lt_one_iff.mpr (by norm_num))
          have ha_pos : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
          have ha_lt : ‖p.1 j‖ < ‖w.1‖ := by
            rw [← hw_ann.1, norm_mul]
            exact mul_lt_of_lt_one_right hw1_pos hw2_lt1
          show -Real.log ‖w.1‖ ≤ 6 * (-Real.log ‖p.1 j‖ / 6)
          linarith [Real.log_lt_log ha_pos ha_lt]
      have hy_wide : y ∈ wide (p.1 j) := by
        refine ⟨by linarith, ?_⟩
        rcases hy_val.2 with ha | hle
        · exact Or.inl ha
        · exact Or.inr (by linarith)
      have hdisc_y : disc y = w.1 := disc_plane_log_arg hw1
      have hbox_y : box (p.1 j) true y = w := by
        simp only [box, ite_true, hdisc_y]
        ext
        · rfl
        · exact (div_eq_iff hw1).mpr (by rw [mul_comm]; exact hw_ann.1.symm)
      have hend : g.c.endPt p j true y = q := by
        rw [← hw_eq, ← hbox_y]
        exact (hnode.2.2.2 true).2 y hy_wide |>.1
      let invL : I.R →L[ℝ] I.V :=
        ((g.tube.pt (g.u p q) (g.node j)).trans (g.nodeFrame j)).symm.toLinearMap.toContinuousLinearMap
      refine ⟨‖invL‖ * (2 * C_sob), fun x => ?_⟩
      have hsrc := hSp.2.1 x
      have hsob := (hsobp (S.fld p x) (S.coeff p x) (‖x‖ ^ 2) hsrc).2.2 j
      obtain ⟨c, _, hc_le, hbd_neck⟩ := hsob
      have hsqrt : Real.sqrt (‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
      rw [hsqrt] at hc_le hbd_neck
      have hsub := hbd_neck true y hy_val 0 hk2
      rw [norm_iteratedFDeriv_zero] at hsub
      have hdist_nn : 0 ≤ (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y := by
        by_cases ha : p.1 j = 0
        · rw [if_pos ha]; show 0 ≤ y 1 - 0; linarith [hy_val.1]
        · rw [if_neg ha]
          show 0 ≤ min (y 1 - 0) (6 * length (p.1 j) - y 1)
          have hle := hy_val.2.resolve_left ha
          exact le_min (by linarith [hy_val.1]) (by linarith)
      have hexp_le : Real.exp (-g.D.δ * (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hsub' : ‖g.neckField p (S.fld p x) j true y - c‖ ≤ C_sob * ‖x‖ := by
        refine hsub.trans ?_
        calc C_sob * Real.exp (-g.D.δ * (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y) * ‖x‖
            ≤ C_sob * 1 * ‖x‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC_sob.le) (norm_nonneg x)
          _ = C_sob * ‖x‖ := by ring
      have hnf_le : ‖g.neckField p (S.fld p x) j true y‖ ≤ 2 * C_sob * ‖x‖ := by
        calc ‖g.neckField p (S.fld p x) j true y‖
            = ‖(g.neckField p (S.fld p x) j true y - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖g.neckField p (S.fld p x) j true y - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ C_sob * ‖x‖ + C_sob * ‖x‖ := add_le_add hsub' hc_le
          _ = 2 * C_sob * ‖x‖ := by ring
      have hev_eq : ev x = invL (g.neckField p (S.fld p x) j true y) := by
        dsimp only [ev, invL, G.neckField, G.anchored]
        rw [hend]
        exact (((g.tube.pt (g.u p q) (g.node j)).trans (g.nodeFrame j)).symm_apply_apply _).symm
      rw [hev_eq]
      calc ‖invL (g.neckField p (S.fld p x) j true y)‖
          ≤ ‖invL‖ * ‖g.neckField p (S.fld p x) j true y‖ := invL.le_opNorm _
        _ ≤ ‖invL‖ * (2 * C_sob * ‖x‖) := mul_le_mul_of_nonneg_left hnf_le (norm_nonneg _)
        _ = ‖invL‖ * (2 * C_sob) * ‖x‖ := by ring
    · push_neg at hw1
      have ha : p.1 j = 0 := by rw [← hw_ann.1, hw1, zero_mul]
      by_cases hw2 : w.2 ≠ 0
      · let y : PlaneCoord := plane (-Real.log ‖w.2‖) (-Complex.arg w.2 / (2 * Real.pi))
        have hw2_pos : 0 < ‖w.2‖ := norm_pos_iff.mpr hw2
        have hw2_lt1 : ‖w.2‖ < 1 :=
          lt_trans hw_ann.2.2 (Real.exp_lt_one_iff.mpr (by norm_num))
        have hy1_pos : 0 < y 1 := by
          show 0 < -Real.log ‖w.2‖
          exact neg_pos.mpr (Real.log_neg hw2_pos hw2_lt1)
        have hy_val : valid (p.1 j) (y 1) := ⟨hy1_pos.le, Or.inl ha⟩
        have hy_wide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inl ha⟩
        have hdisc_y : disc y = w.2 := disc_plane_log_arg hw2
        have hbox_y : box (p.1 j) false y = w := by
          simp only [box, Bool.false_eq_true, ite_false, ha, zero_div, hdisc_y]
          exact Prod.ext hw1.symm rfl
        have hend : g.c.endPt p j false y = q := by
          rw [← hw_eq, ← hbox_y]
          exact (hnode.2.2.2 false).2 y hy_wide |>.1
        let invL : I.R →L[ℝ] I.V :=
          ((g.tube.pt (g.u p q) (g.node j)).trans (g.nodeFrame j)).symm.toLinearMap.toContinuousLinearMap
        refine ⟨‖invL‖ * (2 * C_sob), fun x => ?_⟩
        have hsrc := hSp.2.1 x
        have hsob := (hsobp (S.fld p x) (S.coeff p x) (‖x‖ ^ 2) hsrc).2.2 j
        obtain ⟨c, _, hc_le, hbd_neck⟩ := hsob
        have hsqrt : Real.sqrt (‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
        rw [hsqrt] at hc_le hbd_neck
        have hsub := hbd_neck false y hy_val 0 hk2
        rw [norm_iteratedFDeriv_zero, if_pos ha] at hsub
        have hdist_nn : 0 ≤ PieceKind.bubbleEnd.region.distance y := by
          show 0 ≤ y 1 - 0; linarith [hy_val.1]
        have hexp_le : Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hsub' : ‖g.neckField p (S.fld p x) j false y - c‖ ≤ C_sob * ‖x‖ := by
          refine hsub.trans ?_
          calc C_sob * Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y) * ‖x‖
              ≤ C_sob * 1 * ‖x‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC_sob.le) (norm_nonneg x)
            _ = C_sob * ‖x‖ := by ring
        have hnf_le : ‖g.neckField p (S.fld p x) j false y‖ ≤ 2 * C_sob * ‖x‖ := by
          calc ‖g.neckField p (S.fld p x) j false y‖
              = ‖(g.neckField p (S.fld p x) j false y - c) + c‖ := by rw [sub_add_cancel]
            _ ≤ ‖g.neckField p (S.fld p x) j false y - c‖ + ‖c‖ := norm_add_le _ _
            _ ≤ C_sob * ‖x‖ + C_sob * ‖x‖ := add_le_add hsub' hc_le
            _ = 2 * C_sob * ‖x‖ := by ring
        have hev_eq : ev x = invL (g.neckField p (S.fld p x) j false y) := by
          dsimp only [ev, invL, G.neckField, G.anchored]
          rw [hend]
          exact (((g.tube.pt (g.u p q) (g.node j)).trans (g.nodeFrame j)).symm_apply_apply _).symm
        rw [hev_eq]
        calc ‖invL (g.neckField p (S.fld p x) j false y)‖
            ≤ ‖invL‖ * ‖g.neckField p (S.fld p x) j false y‖ := invL.le_opNorm _
          _ ≤ ‖invL‖ * (2 * C_sob * ‖x‖) := mul_le_mul_of_nonneg_left hnf_le (norm_nonneg _)
          _ = ‖invL‖ * (2 * C_sob) * ‖x‖ := by ring
      · push_neg at hw2
        have hw0 : w = 0 := Prod.ext hw1 hw2
        have hq0 : q = g.c.pair p j 0 := by rw [← hw_eq, hw0]
        let invL : I.R →L[ℝ] I.V := (g.nodeFrame j).symm.toLinearMap.toContinuousLinearMap
        refine ⟨‖invL‖ * C_sob, fun x => ?_⟩
        have hsrc := hSp.2.1 x
        have hsob := (hsobp (S.fld p x) (S.coeff p x) (‖x‖ ^ 2) hsrc).2.2 j
        obtain ⟨c, hconst_c, hc_le, _⟩ := hsob
        rw [Real.sqrt_sq (norm_nonneg x)] at hc_le
        rw [if_pos ha] at hconst_c
        have hconst_q : PieceKind.bubbleEnd.IsConstant (g.neckField p (S.fld p x) j true)
            (g.nodeFrame j (S.fld p x q)) := by
          rcases hsrc with ⟨_, _, _, _, hcyl, _⟩
          have hj := hcyl j
          simp only [CylSq, if_pos ha] at hj
          rcases hj with ⟨_, _, htr, _, _⟩
          rw [hq0]
          exact htr.2.2.1
        have hcq : g.nodeFrame j (S.fld p x q) = c :=
          bubbleEnd_isConstant_unique hconst_q hconst_c
        have hev_eq : ev x = invL (g.nodeFrame j (S.fld p x q)) := by
          dsimp only [ev, invL]
          exact ((g.nodeFrame j).symm_apply_apply _).symm
        rw [hev_eq, hcq]
        calc ‖invL c‖ ≤ ‖invL‖ * ‖c‖ := invL.le_opNorm _
          _ ≤ ‖invL‖ * (C_sob * ‖x‖) := mul_le_mul_of_nonneg_left hc_le (norm_nonneg _)
          _ = ‖invL‖ * C_sob * ‖x‖ := by ring
  · obtain ⟨i, u, hu_disk, hu_eq⟩ := (hg.2.1.2 p hp).2.1 hq_mid
    let invL : I.R →L[ℝ] I.V := (g.frame i u).symm.toLinearMap.toContinuousLinearMap
    refine ⟨‖invL‖ * C_sob, fun x => ?_⟩
    have hsrc := hSp.2.1 x
    have hbd_core := (hsobp (S.fld p x) (S.coeff p x) (‖x‖ ^ 2) hsrc).2.1 i u hu_disk 0 hk2
    rw [norm_iteratedFDeriv_zero, Real.sqrt_sq (norm_nonneg x)] at hbd_core
    have hev_eq : ev x = invL (g.coreField p (S.fld p x) i u) := by
      dsimp only [ev, invL, G.coreField]
      rw [hu_eq]
      exact ((g.frame i u).symm_apply_apply _).symm
    rw [hev_eq]
    calc ‖invL (g.coreField p (S.fld p x) i u)‖
        ≤ ‖invL‖ * ‖g.coreField p (S.fld p x) i u‖ := invL.le_opNorm _
      _ ≤ ‖invL‖ * (C_sob * ‖x‖) := mul_le_mul_of_nonneg_left hbd_core (norm_nonneg _)
      _ = ‖invL‖ * C_sob * ‖x‖ := by ring

theorem proved : SourceLift := by
  intro I g hg
  obtain ⟨S, hS⟩ := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Basic.proved I g hg
  obtain ⟨C_sob, hC_sob, hsob⟩ := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Basic.proved I g hg
  have hcov := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic.proved I g hg
  have hpcs := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic.proved
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ, hS, hsob, hcov] with p hp hSp hsobp hcovp
  intro B Wsp _ _ _ RW evP evM evQ hevP hevM hevQ
  let Lsub := continuousNodalSubspace B.pNode evP evM evQ B.TSub
  have hLsub_closed : IsClosed (Lsub : Set Wsp) :=
    isClosed_continuousNodalSubspace B evP evM evQ
  haveI : CompleteSpace ↥Lsub := hLsub_closed.completeSpace_coe
  -- Every `ξ : ↥Lsub` produces a field `fieldOf ... ξ` with finite weighted source energy.
  have hSource_ex : ∀ ξ : ↥Lsub, ∃ r : ℝ, g.SourceSq p (fieldOf B RW evP evM evQ hg ξ) 0 r := by
    intro ξ
    have htip := fieldOf_tip B RW evP evM evQ hg hevP hevM hevQ ξ
    have hcore_ex : ∀ i : Fin g.c.m,
        ∃ r : ℝ, InnerSq g.D.k (g.coreField p (fieldOf B RW evP evM evQ hg ξ) i) 0 r :=
      fun i => core_innerSq B RW evP evM evQ hg hp hevP hevM ξ i
    have hcap_ex : ∀ j : Fin g.D.N,
        ∃ r : ℝ, capsule g p j (fieldOf B RW evP evM evQ hg ξ) r := by
      intro j
      by_cases h0 : p.1 j = 0
      · obtain ⟨r₁, hr₁⟩ := bubbleEnd_openPiece B RW evP evM evQ hg hp hevP hevM ξ j h0 true
        obtain ⟨r₂, hr₂⟩ := bubbleEnd_openPiece B RW evP evM evQ hg hp hevP hevM ξ j h0 false
        refine ⟨r₁ + r₂, ?_⟩
        simp only [capsule, if_pos h0]
        exact ⟨r₁, r₂, hr₁, hr₂, rfl⟩
      · obtain ⟨c, r, hr⟩ := finiteNeck_openPiece B RW evP evM evQ hg hp hevP hevM ξ j h0
        refine ⟨r, ?_⟩
        simp only [capsule, if_neg h0]
        exact ⟨c, hr⟩
    choose a ha using hcore_ex
    choose b hb using hcap_ex
    let u : Index g → ℝ := Sum.elim a b
    have hu : ∀ idx : Index g, energy g p idx (fieldOf B RW evP evM evQ hg ξ) (u idx) := by
      rintro (i | j)
      · exact ha i
      · exact hb j
    exact ⟨‖(0 : g.D.S.E)‖ ^ 2 + ∑ idx : Index g, u idx,
      fromInterior g p hg hp hpcs hcovp.2.2 (fieldOf B RW evP evM evQ hg ξ) 0 _
        ⟨htip, u, hu, rfl⟩⟩
  -- Lift `ξ ↦ fieldOf ... ξ` to a linear map `L : ↥Lsub →ₗ[ℝ] S.X p`.
  have hLift_ex : ∀ ξ : ↥Lsub, ∃ x : S.X p,
      S.fld p x = fieldOf B RW evP evM evQ hg ξ ∧ S.coeff p x = 0 := fun ξ =>
    (hSp.1 (fieldOf B RW evP evM evQ hg ξ) 0).mpr (hSource_ex ξ)
  choose L_fun hL_fld hL_coeff using hLift_ex
  have hfield_add : ∀ ξ₁ ξ₂ : ↥Lsub,
      fieldOf B RW evP evM evQ hg (ξ₁ + ξ₂) =
        fieldOf B RW evP evM evQ hg ξ₁ + fieldOf B RW evP evM evQ hg ξ₂ := by
    intro ξ₁ ξ₂
    funext q
    have hq := pickN_spec (I := I) (g := g) (p := p) q
    rw [← hq]
    change fieldOf B RW evP evM evQ hg (ξ₁ + ξ₂) (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν (pickN q))) =
      fieldOf B RW evP evM evQ hg ξ₁ (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν (pickN q))) +
      fieldOf B RW evP evM evQ hg ξ₂ (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν (pickN q)))
    rw [fieldOf_apply B RW evP evM evQ hg hevP hevM (ξ₁ + ξ₂),
      fieldOf_apply B RW evP evM evQ hg hevP hevM ξ₁,
      fieldOf_apply B RW evP evM evQ hg hevP hevM ξ₂]
    exact vecAt_add B RW hg ξ₁.val ξ₂.val (pickN q)
  have hfield_smul : ∀ (c : ℝ) (ξ : ↥Lsub),
      fieldOf B RW evP evM evQ hg (c • ξ) = c • fieldOf B RW evP evM evQ hg ξ := by
    intro c ξ
    funext q
    have hq := pickN_spec (I := I) (g := g) (p := p) q
    rw [← hq]
    change fieldOf B RW evP evM evQ hg (c • ξ) (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν (pickN q))) =
      c • fieldOf B RW evP evM evQ hg ξ (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν (pickN q)))
    rw [fieldOf_apply B RW evP evM evQ hg hevP hevM (c • ξ),
      fieldOf_apply B RW evP evM evQ hg hevP hevM ξ]
    exact vecAt_smul B RW hg c ξ.val (pickN q)
  let L : ↥Lsub →ₗ[ℝ] S.X p :=
    { toFun := L_fun
      map_add' := fun ξ₁ ξ₂ => hSp.2.2 (Prod.ext
        (by dsimp only; rw [(S.fld p).map_add, hL_fld, hL_fld, hL_fld, hfield_add])
        (by dsimp only; rw [hL_coeff, map_add, hL_coeff, hL_coeff, add_zero]))
      map_smul' := fun c ξ => hSp.2.2 (Prod.ext
        (by dsimp only [RingHom.id_apply]; rw [(S.fld p).map_smul, hL_fld, hL_fld, hfield_smul])
        (by dsimp only [RingHom.id_apply]; rw [hL_coeff, _root_.map_smul, hL_coeff, smul_zero])) }
  -- Prove `L` is continuous by the Closed Graph Theorem.
  have hgraph_closed : IsClosed (L.graph : Set (↥Lsub × S.X p)) := by
    have hgraph_eq : (L.graph : Set (↥Lsub × S.X p)) =
        {z : ↥Lsub × S.X p | S.coeff p z.2 = 0} ∩
          ⋂ q : g.D.C p, {z : ↥Lsub × S.X p | S.fld p z.2 q = fieldOf B RW evP evM evQ hg z.1 q} := by
      ext ⟨ξ, x⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_inter_iff, mem_setOf_eq, mem_iInter]
      constructor
      · rintro rfl
        exact ⟨hL_coeff ξ, fun q => congrFun (hL_fld ξ) q⟩
      · rintro ⟨hc, hf⟩
        exact hSp.2.2 (Prod.ext ((funext hf).trans (hL_fld ξ).symm) (hc.trans (hL_coeff ξ).symm))
    rw [hgraph_eq]
    haveI : T2Space ℝ := t2Space_of_metric ℝ
    haveI : T2Space I.V := t2Space_of_metric I.V
    have hcoeff_closed : IsClosed {z : ↥Lsub × S.X p | S.coeff p z.2 = 0} := by
      have hset : {z : ↥Lsub × S.X p | S.coeff p z.2 = 0} =
          {z : ↥Lsub × S.X p | ‖S.coeff p z.2‖ = 0} := by
        ext z; exact norm_eq_zero.symm
      rw [hset]
      exact isClosed_eq (((S.coeff p).continuous.comp continuous_snd).norm) continuous_const
    refine hcoeff_closed.inter ?_
    refine isClosed_iInter fun q => isClosed_eq
      ((continuous_source_eval hg hp hSp hC_sob hsobp q).comp continuous_snd)
      ((fieldOf_continuous_eval B RW evP evM evQ hg q).comp continuous_fst)
  have hL_cont : Continuous L := L.continuous_of_isClosed_graph hgraph_closed
  let L_clm : ↥Lsub →L[ℝ] S.X p := ⟨L, hL_cont⟩
  refine ⟨‖L_clm‖ ^ 2, fun ξ hξ => ?_⟩
  let ξ' : ↥Lsub := ⟨ξ, hξ⟩
  refine ⟨fieldOf B RW evP evM evQ hg ξ', fieldOf_realizes B RW evP evM evQ hg hevP hevM ξ',
    ‖L_clm ξ'‖ ^ 2, ?_, ?_⟩
  · have h1 : ‖L_clm ξ'‖ ≤ ‖L_clm‖ * ‖ξ'‖ := L_clm.le_opNorm ξ'
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa [mul_pow] using h2
  · have hsrc := hSp.2.1 (L_clm ξ')
    change g.SourceSq p (S.fld p (L_fun ξ')) (S.coeff p (L_fun ξ')) (‖L_clm ξ'‖ ^ 2) at hsrc
    rwa [hL_fld ξ', hL_coeff ξ'] at hsrc

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.Basic

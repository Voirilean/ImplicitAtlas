import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.SpatialCompact
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.RotationSign

/-!
# Compactness of the three operator differences for `FloerEndFixedUnitaryGauge`

Given a `PartnerPackage m G` (from `ComplexPartner.lean`), constructs smooth core matrix fields
`U_chart`, `U_inv_chart` representing `G.e⁻¹` and `G.f` in the cylindrical presentation, defines
the smooth, natural, collar-vanishing core multipliers `Z₁, Z₂, Z₃`, identifies the three operator
differences with `mulImg D Zᵢ` via `SpatialCompact`, and proves:
1. `IsCompactOperator (conjugated pkg.B G.e G.f - pkg.B)`,
2. `IsCompactOperator ((G.f.toContinuousLinearMap - id).comp (pkg.B - m.op))`,
3. `IsCompactOperator ((pkg.B - m.op).comp (G.e.symm.toContinuousLinearMap - id))`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open Set Filter MeasureTheory Finset
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.PuncturedCoreRegression
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Spatial
open scoped ENNReal Topology ContDiff Manifold Matrix Classical

section GaugeMatrices

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m : FloerModelledDatum T p q k δ} {G : FloerEndFixedUnitaryGauge m}
  (pkg : PartnerPackage m G)

private abbrev pX := m.stage.includeData.1
private abbrev pD := cylD pkg.P.C pkg.P.Cn pkg.P.hN (m.stage.includeData.1.raw.k + 2) pkg.P.E
private abbrev pB := constCylD pkg.P.C pkg.P.Cn pkg.P.hN (m.stage.includeData.1.raw.k + 2) pkg.P.E pkg.P.hd

/-- Matrix of `G.g (liftC a w)` in the global unitary frame `efr C`, extended by `1` at `0`. -/
def uChart (a : Bool) (w : PlaneCoord) : Matrix (Fin (2 * pkg.P.C.d)) (Fin (2 * pkg.P.C.d)) ℝ :=
  if w = 0 then 1 else
    matOf ((efr pkg.P.C (liftC a w)).symm.toContinuousLinearMap.comp
      (((G.g (liftC a w)).toContinuousLinearMap :
          (pX (m := m)).raw.target.E →L[ℝ] (pX (m := m)).raw.target.E).comp
        (efr pkg.P.C (liftC a w)).toContinuousLinearMap))

/-- Matrix of `(G.g (liftC a w))⁻¹` in the global unitary frame `efr C`, extended by `1` at `0`. -/
def uInvChart (a : Bool) (w : PlaneCoord) : Matrix (Fin (2 * pkg.P.C.d)) (Fin (2 * pkg.P.C.d)) ℝ :=
  if w = 0 then 1 else
    matOf ((efr pkg.P.C (liftC a w)).symm.toContinuousLinearMap.comp
      (((G.g (liftC a w)).symm.toContinuousLinearMap :
          (pX (m := m)).raw.target.E →L[ℝ] (pX (m := m)).raw.target.E).comp
        (efr pkg.P.C (liftC a w)).toContinuousLinearMap))

theorem uChart_mulVec {a : Bool} {w : PlaneCoord} (hw : w ≠ 0) (v : Fin (2 * pkg.P.C.d) → ℝ) :
    uChart pkg a w *ᵥ v = (srcFr pkg.P.C a w).symm (G.g (liftC a w) (srcFr pkg.P.C a w v)) := by
  unfold uChart
  rw [if_neg hw]
  have hv : v = eu pkg.P.C.d ((eu pkg.P.C.d).symm v) := ((eu pkg.P.C.d).apply_symm_apply v).symm
  conv_lhs => rw [hv]
  rw [matOf_eu]
  rfl

theorem uInvChart_mul_uChart (a : Bool) (w : PlaneCoord) :
    uInvChart pkg a w * uChart pkg a w = 1 := by
  by_cases hw : w = 0
  · simp [uChart, uInvChart, hw]
  · unfold uChart uInvChart
    rw [if_neg hw, if_neg hw]
    let M₁ := matOf ((efr pkg.P.C (liftC a w)).symm.toContinuousLinearMap.comp
      (((G.g (liftC a w)).symm.toContinuousLinearMap :
          (pX (m := m)).raw.target.E →L[ℝ] (pX (m := m)).raw.target.E).comp
        (efr pkg.P.C (liftC a w)).toContinuousLinearMap))
    let M₂ := matOf ((efr pkg.P.C (liftC a w)).symm.toContinuousLinearMap.comp
      (((G.g (liftC a w)).toContinuousLinearMap :
          (pX (m := m)).raw.target.E →L[ℝ] (pX (m := m)).raw.target.E).comp
        (efr pkg.P.C (liftC a w)).toContinuousLinearMap))
    change M₁ * M₂ = 1
    ext i j
    have hvec : ∀ v : EuclideanSpace ℝ (Fin (2 * pkg.P.C.d)),
        (M₁ * M₂).mulVec (eu pkg.P.C.d v) = eu pkg.P.C.d v := by
      intro v
      dsimp only [M₁, M₂]
      rw [← Matrix.mulVec_mulVec, matOf_eu, matOf_eu]
      congr 1
      change (efr pkg.P.C (liftC a w)).symm
        ((G.g (liftC a w)).symm ((efr pkg.P.C (liftC a w))
          ((efr pkg.P.C (liftC a w)).symm ((G.g (liftC a w)) ((efr pkg.P.C (liftC a w)) v))))) = v
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    have h1 := congrFun (hvec (EuclideanSpace.single j (1 : ℝ))) i
    have h2 : (M₁ * M₂).mulVec (eu pkg.P.C.d (EuclideanSpace.single j (1 : ℝ))) i =
        (M₁ * M₂) i j := (emv_entry (M₁ * M₂) i j).symm
    have h3 : (eu pkg.P.C.d (EuclideanSpace.single j (1 : ℝ))) i = (1 : Matrix _ _ ℝ) i j := by
      rw [emv_entry (1 : Matrix _ _ ℝ) i j, emv_one]; rfl
    rw [← h2, h1, h3]

theorem uChart_mul_uInvChart (a : Bool) (w : PlaneCoord) :
    uChart pkg a w * uInvChart pkg a w = 1 :=
  Matrix.mul_eq_one_comm.mp (uInvChart_mul_uChart pkg a w)

theorem uChart_comm_Jm (a : Bool) (w : PlaneCoord) :
    uChart pkg a w * Jm pkg.P.C.d = Jm pkg.P.C.d * uChart pkg a w := by
  by_cases hw : w = 0
  · simp [uChart, hw]
  · refine Matrix.ext fun i j => ?_
    have hvec : ∀ v : Fin (2 * pkg.P.C.d) → ℝ,
        (uChart pkg a w * Jm pkg.P.C.d) *ᵥ v = (Jm pkg.P.C.d * uChart pkg a w) *ᵥ v := by
      intro v
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, uChart_mulVec pkg hw, uChart_mulVec pkg hw]
      apply (srcFr pkg.P.C a w).injective
      have hgJ : ∀ (y : PlaneCoord) (v : (pX (m := m)).raw.target.E),
          G.g y (((pX (m := m)).raw.path.J (y 1)).endo ((pX (m := m)).raw.liftMap y) v) =
            ((pX (m := m)).raw.path.J (y 1)).endo ((pX (m := m)).raw.liftMap y) (G.g y v) :=
        fun y v => G.g_complex y v
      rw [ContinuousLinearEquiv.apply_symm_apply, srcFr_mulJm, srcFr_mulJm,
        ContinuousLinearEquiv.apply_symm_apply, hgJ]
    have h1 := congrFun (hvec (Pi.single j (1 : ℝ))) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1

theorem uInvChart_comm_Jm (a : Bool) (w : PlaneCoord) :
    uInvChart pkg a w * Jm pkg.P.C.d = Jm pkg.P.C.d * uInvChart pkg a w := by
  calc uInvChart pkg a w * Jm pkg.P.C.d
      = uInvChart pkg a w * (Jm pkg.P.C.d * uChart pkg a w) * uInvChart pkg a w := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, uChart_mul_uInvChart, Matrix.mul_one]
    _ = uInvChart pkg a w * (uChart pkg a w * Jm pkg.P.C.d) * uInvChart pkg a w := by
        rw [uChart_comm_Jm]
    _ = (uInvChart pkg a w * uChart pkg a w) * Jm pkg.P.C.d * uInvChart pkg a w := by
        simp [Matrix.mul_assoc]
    _ = Jm pkg.P.C.d * uInvChart pkg a w := by
        rw [uInvChart_mul_uChart, Matrix.one_mul]

theorem uChart_comm_rhoM (a : Bool) (w : PlaneCoord) (c : ℂ) :
    uChart pkg a w * rhoM pkg.P.C.d c = rhoM pkg.P.C.d c * uChart pkg a w := by
  unfold rhoM
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    uChart_comm_Jm]

theorem uInvChart_comm_rhoM (a : Bool) (w : PlaneCoord) (c : ℂ) :
    uInvChart pkg a w * rhoM pkg.P.C.d c = rhoM pkg.P.C.d c * uInvChart pkg a w := by
  unfold rhoM
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    uInvChart_comm_Jm]

theorem uInvChart_tgtFr_mulVec {a : Bool} {w : PlaneCoord} (hw : w ≠ 0)
    (v : Fin (2 * pkg.P.C.d) → ℝ) :
    uInvChart pkg a w *ᵥ v = (tgtFr pkg.P.C a w).symm ((G.g (liftC a w)).symm (tgtFr pkg.P.C a w v)) := by
  apply (tgtFr pkg.P.C a w).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply (G.g (liftC a w)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  -- Show `G.g (tgtFr (uInvChart *ᵥ v)) = tgtFr v` using `uChart_mulVec` and `rhoM`/`Jm` commutation!
  rw [tgtFr_apply pkg.P.C a hw, tgtFr_apply pkg.P.C a hw]
  have hcomm_rho : ∀ z : EuclideanSpace ℝ (Fin (2 * pkg.P.C.d)),
      G.g (liftC a w) (efr pkg.P.C (liftC a w) (-(JmL pkg.P.C.d (rhoE pkg.P.C.d (lam a w)⁻¹ z)))) =
        efr pkg.P.C (liftC a w) (-(JmL pkg.P.C.d (rhoE pkg.P.C.d (lam a w)⁻¹
          ((eu pkg.P.C.d).symm (uChart pkg a w *ᵥ eu pkg.P.C.d z))))) := by
    intro z
    have hstep1 : ∀ u : EuclideanSpace ℝ (Fin (2 * pkg.P.C.d)),
        G.g (liftC a w) (efr pkg.P.C (liftC a w) u) =
          efr pkg.P.C (liftC a w) ((eu pkg.P.C.d).symm (uChart pkg a w *ᵥ eu pkg.P.C.d u)) := by
      intro u
      have h := uChart_mulVec pkg (a := a) hw (eu pkg.P.C.d u)
      have h2 := congrArg (srcFr pkg.P.C a w) h
      rw [ContinuousLinearEquiv.apply_symm_apply] at h2
      simpa [srcFr_apply] using h2.symm
    have hgJ : ∀ (y : PlaneCoord) (v : (pX (m := m)).raw.target.E),
        G.g y (((pX (m := m)).raw.path.J (y 1)).endo ((pX (m := m)).raw.liftMap y) v) =
          ((pX (m := m)).raw.path.J (y 1)).endo ((pX (m := m)).raw.liftMap y) (G.g y v) :=
      fun y v => G.g_complex y v
    have hstep2 : ∀ c : ℂ, ∀ u : EuclideanSpace ℝ (Fin (2 * pkg.P.C.d)),
        G.g (liftC a w) (efr pkg.P.C (liftC a w) (rhoE pkg.P.C.d c u)) =
          efr pkg.P.C (liftC a w) (rhoE pkg.P.C.d c ((eu pkg.P.C.d).symm (uChart pkg a w *ᵥ eu pkg.P.C.d u))) := by
      intro c u
      unfold rhoE
      simp only [map_sub, _root_.map_smul, efr_cplx, hgJ, hstep1]
    rw [map_neg, map_neg, efr_cplx, hgJ, hstep2, ← efr_cplx, ← map_neg (efr pkg.P.C (liftC a w))]
  rw [hcomm_rho, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
    uChart_mul_uInvChart, Matrix.one_mulVec]

theorem uChart_eq_one_of_norm_lt (a : Bool) {w : PlaneCoord} (hw : ‖w‖ < r0 (pkg.P.T' + 1)) :
    uChart pkg a w = 1 := by
  by_cases hw0 : w = 0
  · simp [uChart, hw0]
  · have hnorm : ‖w‖ = Real.exp (-(2 * Real.pi) * (sg a * liftC a w 1)) := by
      have h := chg_liftC a hw0
      conv_lhs => rw [← h]
      rw [norm_chg]
    have hgt : pkg.P.T' + 1 < sg a * liftC a w 1 := by
      rw [hnorm, r0, Real.exp_lt_exp] at hw
      have := Real.pi_pos; nlinarith
    have habs : G.endCut ≤ |liftC a w 1| := by
      have h1 : sg a * liftC a w 1 ≤ |liftC a w 1| := by
        cases a <;> simp [sg, neg_le_abs, le_abs_self]
      have h2 := pkg.P.hcut
      have h3 := le_abs_self G.endCut
      linarith
    have hg1 : G.g (liftC a w) = ContinuousLinearEquiv.refl ℝ T.E := G.g_end _ habs
    unfold uChart
    rw [if_neg hw0, hg1]
    ext i j
    rw [emv_entry (matOf _), emv_matOf]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply,
      emv_entry (1 : Matrix _ _ ℝ) i j, emv_one]

theorem uInvChart_eq_one_of_norm_lt (a : Bool) {w : PlaneCoord} (hw : ‖w‖ < r0 (pkg.P.T' + 1)) :
    uInvChart pkg a w = 1 := by
  have h := uInvChart_mul_uChart pkg a w
  rwa [uChart_eq_one_of_norm_lt pkg a hw, Matrix.mul_one] at h

theorem uChart_invc (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) :
    uChart pkg (!a) (invc w) = uChart pkg a w := by
  obtain ⟨m₀, hm₀⟩ := liftC_invc a hw
  have hg_per : G.g (liftC (!a) (invc w)) = G.g (liftC a w) := by
    rw [hm₀]
    exact per_int G.g_periodic (liftC a w) m₀
  have hefr_per : efr pkg.P.C (liftC (!a) (invc w)) = efr pkg.P.C (liftC a w) := by
    rw [hm₀]
    exact efr_per_int pkg.P.C (liftC a w) m₀
  unfold uChart
  rw [if_neg (invc_ne hw), if_neg hw, hg_per, hefr_per]

theorem uInvChart_invc (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) :
    uInvChart pkg (!a) (invc w) = uInvChart pkg a w := by
  have h1 := uInvChart_mul_uChart pkg (!a) (invc w)
  rw [uChart_invc pkg a hw] at h1
  calc uInvChart pkg (!a) (invc w)
      = (uInvChart pkg (!a) (invc w) * uChart pkg a w) * uInvChart pkg a w := by
        rw [Matrix.mul_assoc, uChart_mul_uInvChart, Matrix.mul_one]
    _ = uInvChart pkg a w := by rw [h1, Matrix.one_mul]

set_option maxHeartbeats 400000 in
/-- Smoothness of `uChart` on all of `PlaneCoord`. -/
theorem contDiff_uChart (a : Bool) (i j : Fin (2 * pkg.P.C.d)) :
    ContDiff ℝ ∞ (fun w => uChart pkg a w i j) := by
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  by_cases hw : w = 0
  · subst hw
    refine (contDiffAt_const (c := (1 : Matrix _ _ ℝ) i j)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : PlaneCoord) (r0_pos (pkg.P.T' + 1))] with z hz
    rw [uChart_eq_one_of_norm_lt pkg a (by simpa using hz)]
  · obtain ⟨V, f, ⟨hVopen, hwV, hf_smooth, hbranch⟩, _, _⟩ :=
      smooth_liftC a isOpen_compl_singleton (fun _ h => h) w hw
    set y₀ := f w
    set c := (pX (m := m)).raw.liftMap y₀
    have hu : ContMDiff 𝓘(ℝ, PlaneCoord) (pX (m := m)).raw.target.I ∞ (pX (m := m)).raw.liftMap :=
      G.smooth_map.1
    have hdom_open : IsOpen (dom (pX (m := m)).raw c) := isOpen_dom hu c
    have hy₀_mem : y₀ ∈ dom (pX (m := m)).raw c := mem_extChartAt_source _
    let L : PlaneCoord → (EuclideanSpace ℝ (Fin (2 * pkg.P.C.d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * pkg.P.C.d))) :=
      fun y => (Psi pkg.P.C c y).inverse.comp
        ((floerFibreCoord c c ((pX (m := m)).raw.liftMap y) ((pX (m := m)).raw.liftMap y)
          ((G.g y).toContinuousLinearMap :
            (pX (m := m)).raw.target.E →L[ℝ] (pX (m := m)).raw.target.E)).comp
          (Psi pkg.P.C c y))
    have hL_smooth : ContDiffAt ℝ ∞ L y₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun y => (Psi pkg.P.C c y).inverse) y₀ :=
        (contDiffOn_invPsi pkg.P.C hu c).contDiffAt (hdom_open.mem_nhds hy₀_mem)
      have h2 : ContDiffAt ℝ ∞
          (fun y => floerFibreCoord c c ((pX (m := m)).raw.liftMap y) ((pX (m := m)).raw.liftMap y)
            ((G.g y).toContinuousLinearMap :
              (pX (m := m)).raw.target.E →L[ℝ] (pX (m := m)).raw.target.E)) y₀ :=
        (G.g_smooth c).contDiffAt (hdom_open.mem_nhds hy₀_mem)
      have h3 : ContDiffAt ℝ ∞ (Psi pkg.P.C c) y₀ :=
        (contDiffOn_Psi pkg.P.C c).contDiffAt (hdom_open.mem_nhds hy₀_mem)
      exact h1.clm_comp (h2.clm_comp h3)
    have hf_at : ContDiffAt ℝ ∞ f w := hf_smooth.contDiffAt (hVopen.mem_nhds hwV)
    have hcomp_smooth : ContDiffAt ℝ ∞ (fun z => matOf (L (f z)) i j) w :=
      contDiffAt_matOf pkg.P.C.d (hL_smooth.comp w hf_at) i j
    refine hcomp_smooth.congr_of_eventuallyEq ?_
    have hnhds1 : ∀ᶠ z in 𝓝 w, z ≠ 0 := isOpen_compl_singleton.mem_nhds hw
    have hnhds2 : ∀ᶠ z in 𝓝 w, z ∈ V := hVopen.mem_nhds hwV
    have hnhds3 : ∀ᶠ z in 𝓝 w, f z ∈ dom (pX (m := m)).raw c :=
      hf_at.continuousAt.preimage_mem_nhds (hdom_open.mem_nhds hy₀_mem)
    filter_upwards [hnhds1, hnhds2, hnhds3] with z hz0 hzV hzdom
    obtain ⟨m₀, hm₀⟩ := hbranch z hzV
    have hg_per : G.g (liftC a z) = G.g (f z) := by
      rw [hm₀]; exact per_int G.g_periodic (f z) m₀
    have hefr_per : efr pkg.P.C (liftC a z) = efr pkg.P.C (f z) := by
      rw [hm₀]; exact efr_per_int pkg.P.C (f z) m₀
    unfold uChart
    rw [if_neg hz0, hg_per, hefr_per]
    congr 1
    refine ContinuousLinearMap.ext fun v => ?_
    show (efr pkg.P.C (f z)).symm (G.g (f z) (efr pkg.P.C (f z) v)) = L (f z) v
    have hPsi_eq : Psi pkg.P.C c (f z)
        ((efr pkg.P.C (f z)).symm (G.g (f z) (efr pkg.P.C (f z) v))) =
        floerFibreCoord c c ((pX (m := m)).raw.liftMap (f z)) ((pX (m := m)).raw.liftMap (f z))
          ((G.g (f z)).toContinuousLinearMap :
            (pX (m := m)).raw.target.E →L[ℝ] (pX (m := m)).raw.target.E)
          (Psi pkg.P.C c (f z) v) := by
      rw [Psi_apply, ContinuousLinearEquiv.apply_symm_apply]
      unfold floerFibreCoord
      change toC (pX (m := m)).raw c ((pX (m := m)).raw.liftMap (f z))
          (G.g (f z) (efr pkg.P.C (f z) v)) =
        toC (pX (m := m)).raw c ((pX (m := m)).raw.liftMap (f z))
          (G.g (f z) (fromC (pX (m := m)).raw c (uC (pX (m := m)).raw c (f z))
            (toC (pX (m := m)).raw c ((pX (m := m)).raw.liftMap (f z))
              (efr pkg.P.C (f z) v))))
      unfold uC
      rw [fromC_toC hzdom]
    have hinv := Psi_inv_apply pkg.P.C c (f z) hzdom
      ((efr pkg.P.C (f z)).symm (G.g (f z) (efr pkg.P.C (f z) v)))
    rw [hPsi_eq] at hinv
    exact hinv.symm

private theorem contDiff_finset_prod {α : Type*} (s : Finset α) {f : α → PlaneCoord → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) : ContDiff ℝ ∞ (fun w => ∏ a ∈ s, f a w) := by
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | @insert a t ha ih =>
    have h1 : (fun w => ∏ b ∈ insert a t, f b w) = fun w => f a w * ∏ b ∈ t, f b w := by
      funext w; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Smoothness of `uInvChart` on all of `PlaneCoord` (via Cramer's rule `det⁻¹ • adjugate`). -/
theorem contDiff_uInvChart (a : Bool) (i j : Fin (2 * pkg.P.C.d)) :
    ContDiff ℝ ∞ (fun w => uInvChart pkg a w i j) := by
  have hdet_ne : ∀ w, (uChart pkg a w).det ≠ 0 := fun w => by
    intro h0
    have h1 := congrArg Matrix.det (uInvChart_mul_uChart pkg a w)
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hinv_eq : ∀ w, uInvChart pkg a w = (uChart pkg a w).det⁻¹ • (uChart pkg a w).adjugate := by
    intro w
    have h1 := Matrix.mul_adjugate (uChart pkg a w)
    have h2 := congrArg (fun M => uInvChart pkg a w * M) h1
    dsimp only at h2
    rw [← Matrix.mul_assoc, uInvChart_mul_uChart, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
    rw [h2, smul_smul, inv_mul_cancel₀ (hdet_ne w), one_smul]
  have hdet_smooth : ContDiff ℝ ∞ (fun w => (uChart pkg a w).det) := by
    have hform : (fun w => (uChart pkg a w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin (2 * pkg.P.C.d)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k, uChart pkg a w (σ k) k := by
      funext w; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def]
    rw [hform]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finset_prod _ fun k _ => contDiff_uChart pkg a (σ k) k)
  have hadj_smooth : ContDiff ℝ ∞ (fun w => (uChart pkg a w).adjugate i j) := by
    have hform2 : (fun w => (uChart pkg a w).adjugate i j) =
        fun w => ∑ σ : Equiv.Perm (Fin (2 * pkg.P.C.d)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k,
            (if σ k = j then (Pi.single i (1 : ℝ) k) else uChart pkg a w (σ k) k) := by
      funext w
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : σ k = j
      · simp [hk, Matrix.updateRow_apply]
      · simp [hk, Matrix.updateRow_apply]
    rw [hform2]
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finset_prod _ fun k _ => ?_)
    by_cases hk : σ k = j
    · simp only [hk, ↓reduceIte]; exact contDiff_const
    · simp only [hk, ↓reduceIte]; exact contDiff_uChart pkg a (σ k) k
  have hentry : (fun w => uInvChart pkg a w i j) =
      fun w => (uChart pkg a w).det⁻¹ * (uChart pkg a w).adjugate i j := by
    funext w; rw [hinv_eq w]; rfl
  rw [hentry]
  exact (hdet_smooth.inv hdet_ne).mul hadj_smooth

end GaugeMatrices

/-! ### 2. Representative-level action of `e_row⁻¹` and `f_row` -/

section RowAction

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.completeS
  CylindricalFredholmRealization.normedT CylindricalFredholmRealization.spaceT
  CylindricalFredholmRealization.completeT

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m : FloerModelledDatum T p q k δ} {G : FloerEndFixedUnitaryGauge m}
  (pkg : PartnerPackage m G)

def eRow : pkg.rD.Xs ≃L[ℝ] pkg.rD.Xs := pkg.es.trans (G.e.trans pkg.es.symm)
def fRow : pkg.rD.Xt ≃L[ℝ] pkg.rD.Xt := pkg.et.trans (G.f.trans pkg.et.symm)

theorem eRow_symm_rep {u : pkg.rD.Xs} {s s' : SrcTuple (pD pkg)}
    (hs : pkg.rD.relS u s) (hs' : pkg.rD.relS ((eRow pkg).symm u) s') :
    (∀ a, ∀ᵐ z ∂(volume.restrict ((pD pkg).puncturedTarget a)), s'.1 a z = uChart pkg a z *ᵥ s.1 a z) ∧
      ∀ e, ∀ᵐ y ∂(volume.restrict ((pD pkg).endData e).region.strip),
        srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s' e y =
          srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s e y := by
  obtain ⟨ξ, hξc, hξs⟩ := exists_src_corr_of_mem pkg.P.hDa pkg.P.dict m.src
    (pkg.rD.isRealizationS.rep_mem u s hs)
  obtain ⟨ξ', hξ'c, hξ's⟩ := exists_src_corr_of_mem pkg.P.hDa pkg.P.dict m.src
    (pkg.rD.isRealizationS.rep_mem _ s' hs')
  have hmw : m.src.rel (pkg.es u) ξ := pkg.hes u s ξ hs hξs hξc
  have hmw' : m.src.rel (G.e.symm (pkg.es u)) ξ' := by
    have h := pkg.hes ((eRow pkg).symm u) s' ξ' hs' hξ's hξ'c
    simpa [eRow] using h
  have hg_ξ : m.src.rel (G.e.symm (pkg.es u)) (fun y => G.g y (ξ y)) :=
    G.src_rep (G.e.symm (pkg.es u)) ξ (by simpa using hmw)
  have hae : ξ' =ᵐ[volume] fun y => G.g y (ξ y) := src_rel_ae_eq m.src hmw' hg_ξ
  refine ⟨fun a => ?_, fun e => ?_⟩
  · have hlift := ae_comp_lift (pkg.P.hDa.isOpen_puncturedTarget a) (pkg.P.dict.smooth_lift a)
      (pkg.P.dict.lift_diffeo a) hae
    have hpunct : (pD pkg).puncturedTarget a = punct pkg.P.N :=
      punctT pkg.P.C pkg.P.Cn pkg.P.hN _ pkg.P.E a
    filter_upwards [hξs.1 a, hξ's.1 a, hlift,
      ae_restrict_mem (pkg.P.hDa.isOpen_puncturedTarget a).measurableSet] with z h1 h2 h3 hmem
    have hz0 : z ≠ 0 := punct_ne (hpunct ▸ hmem)
    have h3' := h3 0; rw [shift_zero_int] at h3'
    rw [pkg.P.hlift a] at h1 h2 h3'
    rw [pkg.P.hsrcFr a] at h1 h2
    rw [uChart_mulVec pkg hz0, h2, h3',
      show srcFr pkg.P.C a z (s.1 a z) = ξ (liftC a z) by
        have := congrArg (srcFr pkg.P.C a z) h1; rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this]
  · have h1e := hξs.2 e; have h2e := hξ's.2 e
    rw [pkg.P.hendIdx] at h1e h2e
    filter_upwards [h1e, h2e, ae_restrict_of_ae hae,
      ae_restrict_mem ((pD pkg).endData e).region.isOpen_strip.measurableSet] with y h1 h2 h3 hmem
    have hstrip : pkg.P.N - 1 < sg e * y 1 := by
      have hy' : y ∈ ((dirA e).region (stA pkg.P.N e)).strip := hmem
      rw [strip_eq] at hy'; exact hy'
    have habs : G.endCut ≤ |y 1| := by
      have h1' : sg e * y 1 ≤ |y 1| := by cases e <;> simp [sg, neg_le_abs, le_abs_self]
      linarith [pkg.P.hTN, pkg.P.hcut, le_abs_self G.endCut]
    change srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s e y = _ at h1
    change srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s' e y = _ at h2
    rw [h2, h3, G.g_end y habs, ContinuousLinearEquiv.refl_apply, ← h1]

theorem fRow_rep {v : pkg.rD.Xt} {η η' : TgtTuple (pD pkg)}
    (hη : pkg.rD.relT v η) (hη' : pkg.rD.relT (fRow pkg v) η') :
    (∀ a, ∀ᵐ z ∂(volume.restrict ((pD pkg).puncturedTarget a)), η'.1 a z = uInvChart pkg a z *ᵥ η.1 a z) ∧
      ∀ e, ∀ᵐ y ∂(volume.restrict ((pD pkg).endData e).region.strip), η'.2 e y = η.2 e y := by
  obtain ⟨ζ, hζc, hζt⟩ := exists_tgt_corr_of_mem pkg.P.hDa pkg.P.dict m.tgt
    (pkg.rD.isRealizationT.rep_mem v η hη)
  obtain ⟨ζ', hζ'c, hζ't⟩ := exists_tgt_corr_of_mem pkg.P.hDa pkg.P.dict m.tgt
    (pkg.rD.isRealizationT.rep_mem _ η' hη')
  have hmy : m.tgt.rel (pkg.et v) ζ := pkg.het v η ζ hη hζt hζc
  have hmy' : m.tgt.rel (G.f (pkg.et v)) ζ' := by
    have h := pkg.het (fRow pkg v) η' ζ' hη' hζ't hζ'c
    simpa [fRow] using h
  have hg_ζ' : m.tgt.rel (pkg.et v) (fun y => (G.g y : T.E →L[ℝ] T.E).comp (ζ' y)) :=
    G.tgt_rep (pkg.et v) ζ' hmy'
  have hae : ∀ᵐ y : PlaneCoord, G.g y (ζ' y (planeDir 0)) = ζ y (planeDir 0) :=
    tgt_rel_ae_eq m.tgt hg_ζ' hmy
  refine ⟨fun a => ?_, fun e => ?_⟩
  · have hlift := ae_comp_lift (pkg.P.hDa.isOpen_puncturedTarget a) (pkg.P.dict.smooth_lift a)
      (pkg.P.dict.lift_diffeo a) hae
    have hpunct : (pD pkg).puncturedTarget a = punct pkg.P.N :=
      punctT pkg.P.C pkg.P.Cn pkg.P.hN _ pkg.P.E a
    filter_upwards [hζt.1 a, hζ't.1 a, hlift,
      ae_restrict_mem (pkg.P.hDa.isOpen_puncturedTarget a).measurableSet] with z h1 h2 h3 hmem
    have hz0 : z ≠ 0 := punct_ne (hpunct ▸ hmem)
    have h3' := h3 0; rw [shift_zero_int] at h3'
    rw [pkg.P.hlift a] at h1 h2 h3'
    rw [pkg.P.htgtFr a] at h1 h2
    have hζ'_eq : ζ' (liftC a z) (planeDir 0) = (G.g (liftC a z)).symm (ζ (liftC a z) (planeDir 0)) := by
      apply (G.g (liftC a z)).injective; rw [ContinuousLinearEquiv.apply_symm_apply]; exact h3'
    rw [uInvChart_tgtFr_mulVec pkg hz0, h2, hζ'_eq,
      show tgtFr pkg.P.C a z (η.1 a z) = ζ (liftC a z) (planeDir 0) by
        have := congrArg (tgtFr pkg.P.C a z) h1; rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this]
  · have h1e := hζt.2 e; have h2e := hζ't.2 e
    rw [pkg.P.hendIdx] at h1e h2e
    filter_upwards [h1e, h2e, ae_restrict_of_ae hae,
      ae_restrict_mem ((pD pkg).endData e).region.isOpen_strip.measurableSet] with y h1 h2 h3 hmem
    have hstrip : pkg.P.N - 1 < sg e * y 1 := by
      have hy' : y ∈ ((dirA e).region (stA pkg.P.N e)).strip := hmem
      rw [strip_eq] at hy'; exact hy'
    have habs : G.endCut ≤ |y 1| := by
      have h1' : sg e * y 1 ≤ |y 1| := by cases e <;> simp [sg, neg_le_abs, le_abs_self]
      linarith [pkg.P.hTN, pkg.P.hcut, le_abs_self G.endCut]
    change η.2 e y = _ at h1
    change η'.2 e y = _ at h2
    rw [G.g_end y habs, ContinuousLinearEquiv.refl_apply] at h3
    rw [h2, h3, ← h1]

/-! ### 3. The three compact core multipliers `Z₁`, `Z₂`, `Z₃` -/

/-- `Z₁ = U⁻¹ * ((1/2) ∂_0 U + (1/2) Jm ∂_1 U)` for `f ∘ B ∘ e⁻¹ - B`. -/
def Z1 (a : Bool) (w : PlaneCoord) : Matrix (Fin (2 * pkg.P.C.d)) (Fin (2 * pkg.P.C.d)) ℝ :=
  ∑ dir : Fin 2, uInvChart pkg a w *
    ((coreOpB pkg.P.C.d (r0 pkg.P.N) a).A 0 dir *
      Matrix.of fun i j => fderiv ℝ (fun y => uChart pkg a y i j) w (planeDir dir))

/-- `Z₂ = (U⁻¹ - 1) * (B_core - D_core)` for `(f - id) ∘ (B - D)`. -/
def Z2 (a : Bool) (w : PlaneCoord) : Matrix (Fin (2 * pkg.P.C.d)) (Fin (2 * pkg.P.C.d)) ℝ :=
  (uInvChart pkg a w - 1) * (coreBB pkg.P.C.d (r0 pkg.P.N) a w - coreB pkg.P.C pkg.P.Cn (r0 pkg.P.N) a w)

/-- `Z₃ = (B_core - D_core) * (U - 1)` for `(B - D) ∘ (e⁻¹ - id)`. -/
def Z3 (a : Bool) (w : PlaneCoord) : Matrix (Fin (2 * pkg.P.C.d)) (Fin (2 * pkg.P.C.d)) ℝ :=
  (coreBB pkg.P.C.d (r0 pkg.P.N) a w - coreB pkg.P.C pkg.P.Cn (r0 pkg.P.N) a w) * (uChart pkg a w - 1)

private theorem collar_norm_lt_r0 (e : Bool) {y : PlaneCoord}
    (hy : y ∈ ((pD pkg).endData e).collar) :
    ‖((pD pkg).endData e).change y‖ < r0 (pkg.P.T' + 1) := by
  have hyc : y ∈ ((dirA e).region (stA pkg.P.N e)).collarStrip 1 := hy
  have h1 := hyc.1
  rw [dist_eq] at h1
  show ‖chg e y‖ < r0 (pkg.P.T' + 1)
  rw [norm_chg, r0, Real.exp_lt_exp]
  have hpi := Real.pi_pos
  have hTN := pkg.P.hTN
  nlinarith

private theorem Z1_smooth (a : Bool) (i j : Fin (2 * pkg.P.C.d)) :
    SmoothOnAll ((pD pkg).S.chart a).target (fun w => Z1 pkg a w i j) := by
  intro m₀
  have hcd : ContDiff ℝ ∞ (fun w => Z1 pkg a w i j) := by
    simp only [Z1, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    refine ContDiff.sum fun dir _ => ContDiff.sum fun p _ =>
      (contDiff_uInvChart pkg a i p).mul (ContDiff.sum fun q _ => contDiff_const.mul ?_)
    exact ((contDiff_uChart pkg a q j).fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  exact (hcd.of_le (by exact_mod_cast le_top)).contDiffOn

private theorem Z2_smooth (a : Bool) (i j : Fin (2 * pkg.P.C.d)) :
    SmoothOnAll ((pD pkg).S.chart a).target (fun w => Z2 pkg a w i j) := by
  intro m₀
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) (pX (m := m)).raw.target.I ∞ (pX (m := m)).raw.liftMap := G.smooth_map.1
  have hcd : ContDiff ℝ ∞ (fun w => Z2 pkg a w i j) := by
    simp only [Z2, Matrix.mul_apply, Matrix.sub_apply]
    refine ContDiff.sum fun p _ =>
      ((contDiff_uInvChart pkg a i p).sub contDiff_const).mul
        ((contDiff_coreBB pkg.P.C.d (r0_pos pkg.P.N) a p j).sub
          (contDiff_coreB pkg.P.C pkg.P.Cn hu (r0_pos pkg.P.N) a p j))
  exact (hcd.of_le (by exact_mod_cast le_top)).contDiffOn

private theorem Z3_smooth (a : Bool) (i j : Fin (2 * pkg.P.C.d)) :
    SmoothOnAll ((pD pkg).S.chart a).target (fun w => Z3 pkg a w i j) := by
  intro m₀
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) (pX (m := m)).raw.target.I ∞ (pX (m := m)).raw.liftMap := G.smooth_map.1
  have hcd : ContDiff ℝ ∞ (fun w => Z3 pkg a w i j) := by
    simp only [Z3, Matrix.mul_apply, Matrix.sub_apply]
    refine ContDiff.sum fun p _ =>
      ((contDiff_coreBB pkg.P.C.d (r0_pos pkg.P.N) a i p).sub
          (contDiff_coreB pkg.P.C pkg.P.Cn hu (r0_pos pkg.P.N) a i p)).mul
        ((contDiff_uChart pkg a p j).sub contDiff_const)
  exact (hcd.of_le (by exact_mod_cast le_top)).contDiffOn

private theorem Z1_collar (e : Bool) (y : PlaneCoord) (hy : y ∈ ((pD pkg).endData e).collar) :
    Z1 pkg ((pD pkg).endData e).chartIdx (((pD pkg).endData e).change y) = 0 := by
  have hlt := collar_norm_lt_r0 pkg e hy
  set z := ((pD pkg).endData e).change y
  have hfd0 : ∀ i j dir, fderiv ℝ (fun w => uChart pkg e w i j) z (planeDir dir) = 0 := by
    intro i j dir
    have hev : (fun w => uChart pkg e w i j) =ᶠ[𝓝 z] fun _ => (1 : Matrix _ _ ℝ) i j := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with w hw
      rw [uChart_eq_one_of_norm_lt pkg e (mem_ball_zero_iff.mp hw)]
    rw [hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  ext i j
  simp only [Z1, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun dir _ => Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_eq_zero fun q _ => by
    change (coreOpB pkg.P.C.d (r0 pkg.P.N) e).A 0 dir p q *
      fderiv ℝ (fun w => uChart pkg e w q j) z (planeDir dir) = 0
    rw [hfd0 q j dir, mul_zero], mul_zero]

private theorem Z2_collar (e : Bool) (y : PlaneCoord) (hy : y ∈ ((pD pkg).endData e).collar) :
    Z2 pkg ((pD pkg).endData e).chartIdx (((pD pkg).endData e).change y) = 0 := by
  unfold Z2
  change (uInvChart pkg e (((pD pkg).endData e).change y) - 1) * _ = 0
  rw [uInvChart_eq_one_of_norm_lt pkg e (collar_norm_lt_r0 pkg e hy), sub_self, Matrix.zero_mul]

private theorem Z3_collar (e : Bool) (y : PlaneCoord) (hy : y ∈ ((pD pkg).endData e).collar) :
    Z3 pkg ((pD pkg).endData e).chartIdx (((pD pkg).endData e).change y) = 0 := by
  unfold Z3
  change _ * (uChart pkg e (((pD pkg).endData e).change y) - 1) = 0
  rw [uChart_eq_one_of_norm_lt pkg e (collar_norm_lt_r0 pkg e hy), sub_self, Matrix.mul_zero]

private theorem Z1_natural (a b : Bool) (y : PlaneCoord) (hy : y ∈ (pD pkg).S.overlap a b) :
    Z1 pkg b ((pD pkg).S.change a b y) * (pD pkg).src.trans a b (((pD pkg).S.chart a).symm y) =
      (pD pkg).tgt.trans a b (((pD pkg).S.chart a).symm y) * Z1 pkg a y := by
  change Z1 pkg b ((pD pkg).S.change a b y) * 1 = _
  rw [Matrix.mul_one]
  by_cases hab : a = b
  · subst hab
    have hy' : ‖y‖ < rho pkg.P.N := by
      have h : y ∈ Metric.ball (0 : PlaneCoord) (rho pkg.P.N) := by
        rw [← sph_overlap_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a]
        exact hy
      exact mem_ball_zero_iff.mp h
    have hch : (pD pkg).S.change a a y = y := sph_change_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a hy'
    have htr : (pD pkg).tgt.trans a a (((pD pkg).S.chart a).symm y) = 1 := if_pos rfl
    rw [hch, htr, Matrix.one_mul]
  · have hb : b = !a := by cases a <;> cases b <;> simp_all
    subst hb
    have hy_ann : y ∈ annulus (rho pkg.P.N) := by
      rw [← sph_overlap_ne (rho pkg.P.N) (one_lt_rho pkg.P.hN) hab]
      exact hy
    have hy0 : y ≠ 0 := by
      rintro rfl; have h := hy_ann.1; rw [norm_zero] at h
      exact absurd h (not_lt.mpr (inv_nonneg.mpr (lt_trans one_pos (one_lt_rho pkg.P.hN)).le))
    have hch : (pD pkg).S.change a (!a) y = invc y := sph_change_ne (rho pkg.P.N) (one_lt_rho pkg.P.hN) hab hy0
    have htr : (pD pkg).tgt.trans a (!a) (((pD pkg).S.chart a).symm y) = rhoM pkg.P.C.d (-(cxi y) ^ 2) := by
      change tgtT pkg.P.C.d pkg.P.N pkg.P.hN _ a (!a) ((sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a).symm y) = _
      rw [tgtT, if_neg hab]
      show rhoM pkg.P.C.d (-(cxi (sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a
        ((sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a).symm y))) ^ 2) = _
      rw [sph_change_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a hy_ann.2]
    rw [hch, htr]
    -- Show the `∂̄` operator on `uChart` transforms by `rhoM (-(cxi y)^2)`!
    let dbar : Bool → PlaneCoord → Matrix (Fin (2 * pkg.P.C.d)) (Fin (2 * pkg.P.C.d)) ℝ := fun c w =>
      ∑ dir : Fin 2, (coreOpB pkg.P.C.d (r0 pkg.P.N) c).A 0 dir *
        Matrix.of fun i j => fderiv ℝ (fun z => uChart pkg c z i j) w (planeDir dir)
    have hdbar_eq : dbar (!a) (invc y) = rhoM pkg.P.C.d (-(cxi y) ^ 2) * dbar a y := by
      ext i j
      -- View column `j` as `V : PlaneCoord → Euc d`
      let Va : PlaneCoord → EuclideanSpace ℝ (Fin (2 * pkg.P.C.d)) := fun z =>
        (eu pkg.P.C.d).symm (fun r => uChart pkg a z r j)
      let Vb : PlaneCoord → EuclideanSpace ℝ (Fin (2 * pkg.P.C.d)) := fun z =>
        (eu pkg.P.C.d).symm (fun r => uChart pkg (!a) z r j)
      have hev : Va =ᶠ[𝓝 y] fun z => Vb (invc z) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with z hz
        show (eu pkg.P.C.d).symm (fun r => uChart pkg a z r j) =
          (eu pkg.P.C.d).symm (fun r => uChart pkg (!a) (invc z) r j)
        rw [uChart_invc pkg a hz]
      have hVbd : DifferentiableAt ℝ Vb (invc y) := by
        have h1 : DifferentiableAt ℝ (fun z => fun r => uChart pkg (!a) z r j) (invc y) :=
          differentiableAt_pi.mpr fun r =>
            (contDiff_uChart pkg (!a) r j).differentiable (by exact_mod_cast le_top) (invc y)
        exact (eu pkg.P.C.d).symm.differentiableAt.comp (invc y) h1
      have hfd_col : ∀ (c : Bool) (w : PlaneCoord) (dir : Fin 2),
          eu pkg.P.C.d (fderiv ℝ (fun z => (eu pkg.P.C.d).symm (fun r => uChart pkg c z r j)) w (planeDir dir)) =
            fun r => fderiv ℝ (fun z => uChart pkg c z r j) w (planeDir dir) := by
        intro c w dir
        rw [← fderiv_eu]
        have h1 : (fun z => eu pkg.P.C.d ((eu pkg.P.C.d).symm (fun r => uChart pkg c z r j))) =
            fun z r => uChart pkg c z r j := funext fun z => (eu pkg.P.C.d).apply_symm_apply _
        rw [h1]
        have hdiff : ∀ r, DifferentiableAt ℝ (fun z => uChart pkg c z r j) w := fun r =>
          (contDiff_uChart pkg c r j).differentiable (by exact_mod_cast le_top) w
        funext r
        rw [fderiv_pi hdiff]; rfl
      have hcol_dbar : ∀ (c : Bool) (w : PlaneCoord),
          (fun r => dbar c w r j) =
            eu pkg.P.C.d ((1 / 2 : ℝ) •
              (fderiv ℝ (fun z => (eu pkg.P.C.d).symm (fun r => uChart pkg c z r j)) w (planeDir 0) +
                JmL pkg.P.C.d (fderiv ℝ (fun z => (eu pkg.P.C.d).symm (fun r => uChart pkg c z r j)) w (planeDir 1)))) := by
        intro c w
        funext r
        simp only [dbar, Matrix.sum_apply, Fin.sum_univ_two, coreOpB, if_true, show (1 : Fin 2) ≠ 0 by decide,
          if_false, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul]
        have h0 := congrFun (hfd_col c w 0) r
        have hJm : (Jm pkg.P.C.d * Matrix.of fun i' j' => fderiv ℝ (fun z => uChart pkg c z i' j') w (planeDir 1)) r j =
            eu pkg.P.C.d (JmL pkg.P.C.d (fderiv ℝ (fun z => (eu pkg.P.C.d).symm (fun r' => uChart pkg c z r' j)) w (planeDir 1))) r := by
          rw [← Jm_eu, hfd_col c w 1]; rfl
        rw [hJm, ← h0, _root_.map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have hD : fderiv ℝ Va y = (fderiv ℝ Vb (invc y)).comp (mulC (-((cxi y) ^ 2)⁻¹)) := by
        rw [hev.fderiv_eq]
        exact (hVbd.hasFDerivAt.comp y (hasFDerivAt_invc hy0)).fderiv
      have htrans_eu : eu pkg.P.C.d ((1 / 2 : ℝ) • (fderiv ℝ Va y (planeDir 0) + JmL pkg.P.C.d (fderiv ℝ Va y (planeDir 1)))) =
          (rhoM pkg.P.C.d (-((cxi y) ^ 2)⁻¹)).mulVec
            (eu pkg.P.C.d ((1 / 2 : ℝ) • (fderiv ℝ Vb (invc y) (planeDir 0) + JmL pkg.P.C.d (fderiv ℝ Vb (invc y) (planeDir 1))))) := by
        rw [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, conf_mul, ← rhoM_eu]
      have hcol_rel : (fun r => dbar a y r j) =
          (rhoM pkg.P.C.d (-((cxi y) ^ 2)⁻¹)).mulVec (fun r => dbar (!a) (invc y) r j) := by
        rw [hcol_dbar a y, hcol_dbar (!a) (invc y)]
        exact htrans_eu
      have hmul := congrArg ((rhoM pkg.P.C.d (-(cxi y) ^ 2)).mulVec) hcol_rel
      rw [Matrix.mulVec_mulVec, rhoM_mul] at hmul
      have h1 : -(cxi y) ^ 2 * -((cxi y) ^ 2)⁻¹ = 1 := by
        rw [neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 (cxi_ne hy0))]
      rw [h1, rhoM_one, Matrix.one_mulVec] at hmul
      exact congrFun hmul.symm i
    have hZ1_eq : ∀ c w, Z1 pkg c w = uInvChart pkg c w * dbar c w := fun c w => by
      simp only [Z1, dbar, Matrix.mul_sum]
    rw [hZ1_eq (!a) (invc y), hZ1_eq a y, uInvChart_invc pkg a hy0, hdbar_eq,
      ← Matrix.mul_assoc, uInvChart_comm_rhoM, Matrix.mul_assoc]

private theorem coreDiff_natural (a : Bool) {y : PlaneCoord} (hy : y ∈ punct pkg.P.N) :
    coreBB pkg.P.C.d (r0 pkg.P.N) (!a) (invc y) - coreB pkg.P.C pkg.P.Cn (r0 pkg.P.N) (!a) (invc y) =
      rhoM pkg.P.C.d (-(cxi y) ^ 2) *
        (coreBB pkg.P.C.d (r0 pkg.P.N) a y - coreB pkg.P.C pkg.P.Cn (r0 pkg.P.N) a y) := by
  have hy0 := punct_ne hy
  have h1 := cut_one (r0_pos pkg.P.N) (punct_half hy)
  have h2 := cut_one (r0_pos pkg.P.N) (punct_half (punct_invc hy))
  have hlam : -(cxi y) ^ 2 * lam a y = lam (!a) (invc y) := by
    have hl := lam_invc a hy0
    rw [← hl, mul_comm (lam (!a) (invc y)), ← mul_assoc, neg_mul_neg,
      mul_inv_cancel₀ (pow_ne_zero 2 (cxi_ne hy0)), one_mul]
  obtain ⟨m₀, hm₀⟩ := liftC_invc a hy0
  have hBc : Bc pkg.P.C pkg.P.Cn (liftC (!a) (invc y)) = Bc pkg.P.C pkg.P.Cn (liftC a y) := by
    rw [hm₀]; exact per_int (Bc_per pkg.P.C pkg.P.Cn) (liftC a y) m₀
  unfold coreBB coreB
  simp only [h1, h2, one_smul, hBc, mul_sub, ← Matrix.mul_assoc, rhoM_mul, hlam]

private theorem Z2_natural (a b : Bool) (y : PlaneCoord) (hy : y ∈ (pD pkg).S.overlap a b) :
    Z2 pkg b ((pD pkg).S.change a b y) * (pD pkg).src.trans a b (((pD pkg).S.chart a).symm y) =
      (pD pkg).tgt.trans a b (((pD pkg).S.chart a).symm y) * Z2 pkg a y := by
  change Z2 pkg b ((pD pkg).S.change a b y) * 1 = _
  rw [Matrix.mul_one]
  by_cases hab : a = b
  · subst hab
    have hy' : ‖y‖ < rho pkg.P.N := by
      have h : y ∈ Metric.ball (0 : PlaneCoord) (rho pkg.P.N) := by
        rw [← sph_overlap_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a]
        exact hy
      exact mem_ball_zero_iff.mp h
    have hch : (pD pkg).S.change a a y = y := sph_change_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a hy'
    have htr : (pD pkg).tgt.trans a a (((pD pkg).S.chart a).symm y) = 1 := if_pos rfl
    rw [hch, htr, Matrix.one_mul]
  · have hb : b = !a := by cases a <;> cases b <;> simp_all
    subst hb
    have hy_ann : y ∈ annulus (rho pkg.P.N) := by
      rw [← sph_overlap_ne (rho pkg.P.N) (one_lt_rho pkg.P.hN) hab]
      exact hy
    have hy0 : y ≠ 0 := by
      rintro rfl; have h := hy_ann.1; rw [norm_zero] at h
      exact absurd h (not_lt.mpr (inv_nonneg.mpr (lt_trans one_pos (one_lt_rho pkg.P.hN)).le))
    have hch : (pD pkg).S.change a (!a) y = invc y := sph_change_ne (rho pkg.P.N) (one_lt_rho pkg.P.hN) hab hy0
    have htr : (pD pkg).tgt.trans a (!a) (((pD pkg).S.chart a).symm y) = rhoM pkg.P.C.d (-(cxi y) ^ 2) := by
      change tgtT pkg.P.C.d pkg.P.N pkg.P.hN _ a (!a) ((sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a).symm y) = _
      rw [tgtT, if_neg hab]
      show rhoM pkg.P.C.d (-(cxi (sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a
        ((sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a).symm y))) ^ 2) = _
      rw [sph_change_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a hy_ann.2]
    rw [hch, htr]
    by_cases hp : y ∈ punct pkg.P.N
    · unfold Z2
      rw [uInvChart_invc pkg a hy0, coreDiff_natural pkg a hp, ← Matrix.mul_assoc]
      have hcomm : (uInvChart pkg a y - 1) * rhoM pkg.P.C.d (-(cxi y) ^ 2) =
          rhoM pkg.P.C.d (-(cxi y) ^ 2) * (uInvChart pkg a y - 1) := by
        rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, uInvChart_comm_rhoM]
      rw [hcomm, Matrix.mul_assoc]
    · have hr0_lt : r0 pkg.P.N < r0 (pkg.P.T' + 1) := by
        unfold r0; rw [Real.exp_lt_exp]; nlinarith [pkg.P.hTN, Real.pi_pos]
      have hu1 : uInvChart pkg a y = 1 := by
        by_cases hle : ‖y‖ ≤ r0 pkg.P.N
        · exact uInvChart_eq_one_of_norm_lt pkg a (lt_of_le_of_lt hle hr0_lt)
        · have hge : (r0 pkg.P.N)⁻¹ ≤ ‖y‖ := by
            by_contra hlt; exact hp ⟨lt_of_not_ge hle, lt_of_not_ge hlt⟩
          have hinv_le : ‖invc y‖ ≤ r0 pkg.P.N := by
            rw [norm_invc]; exact (inv_le_comm₀ (norm_pos_iff.mpr hy0) (r0_pos pkg.P.N)).mpr hge
          rw [← uInvChart_invc pkg a hy0]
          exact uInvChart_eq_one_of_norm_lt pkg (!a) (lt_of_le_of_lt hinv_le hr0_lt)
      unfold Z2
      simp [uInvChart_invc pkg a hy0, hu1]

private theorem Z3_natural (a b : Bool) (y : PlaneCoord) (hy : y ∈ (pD pkg).S.overlap a b) :
    Z3 pkg b ((pD pkg).S.change a b y) * (pD pkg).src.trans a b (((pD pkg).S.chart a).symm y) =
      (pD pkg).tgt.trans a b (((pD pkg).S.chart a).symm y) * Z3 pkg a y := by
  change Z3 pkg b ((pD pkg).S.change a b y) * 1 = _
  rw [Matrix.mul_one]
  by_cases hab : a = b
  · subst hab
    have hy' : ‖y‖ < rho pkg.P.N := by
      have h : y ∈ Metric.ball (0 : PlaneCoord) (rho pkg.P.N) := by
        rw [← sph_overlap_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a]
        exact hy
      exact mem_ball_zero_iff.mp h
    have hch : (pD pkg).S.change a a y = y := sph_change_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a hy'
    have htr : (pD pkg).tgt.trans a a (((pD pkg).S.chart a).symm y) = 1 := if_pos rfl
    rw [hch, htr, Matrix.one_mul]
  · have hb : b = !a := by cases a <;> cases b <;> simp_all
    subst hb
    have hy_ann : y ∈ annulus (rho pkg.P.N) := by
      rw [← sph_overlap_ne (rho pkg.P.N) (one_lt_rho pkg.P.hN) hab]
      exact hy
    have hy0 : y ≠ 0 := by
      rintro rfl; have h := hy_ann.1; rw [norm_zero] at h
      exact absurd h (not_lt.mpr (inv_nonneg.mpr (lt_trans one_pos (one_lt_rho pkg.P.hN)).le))
    have hch : (pD pkg).S.change a (!a) y = invc y := sph_change_ne (rho pkg.P.N) (one_lt_rho pkg.P.hN) hab hy0
    have htr : (pD pkg).tgt.trans a (!a) (((pD pkg).S.chart a).symm y) = rhoM pkg.P.C.d (-(cxi y) ^ 2) := by
      change tgtT pkg.P.C.d pkg.P.N pkg.P.hN _ a (!a) ((sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a).symm y) = _
      rw [tgtT, if_neg hab]
      show rhoM pkg.P.C.d (-(cxi (sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a
        ((sphChart (rho pkg.P.N) (one_lt_rho pkg.P.hN) a).symm y))) ^ 2) = _
      rw [sph_change_self (rho pkg.P.N) (one_lt_rho pkg.P.hN) a hy_ann.2]
    rw [hch, htr]
    by_cases hp : y ∈ punct pkg.P.N
    · unfold Z3
      rw [uChart_invc pkg a hy0, coreDiff_natural pkg a hp, Matrix.mul_assoc]
    · have hr0_lt : r0 pkg.P.N < r0 (pkg.P.T' + 1) := by
        unfold r0; rw [Real.exp_lt_exp]; nlinarith [pkg.P.hTN, Real.pi_pos]
      have hu1 : uChart pkg a y = 1 := by
        by_cases hle : ‖y‖ ≤ r0 pkg.P.N
        · exact uChart_eq_one_of_norm_lt pkg a (lt_of_le_of_lt hle hr0_lt)
        · have hge : (r0 pkg.P.N)⁻¹ ≤ ‖y‖ := by
            by_contra hlt; exact hp ⟨lt_of_not_ge hle, lt_of_not_ge hlt⟩
          have hinv_le : ‖invc y‖ ≤ r0 pkg.P.N := by
            rw [norm_invc]; exact (inv_le_comm₀ (norm_pos_iff.mpr hy0) (r0_pos pkg.P.N)).mpr hge
          rw [← uChart_invc pkg a hy0]
          exact uChart_eq_one_of_norm_lt pkg (!a) (lt_of_le_of_lt hinv_le hr0_lt)
      unfold Z3
      simp [uChart_invc pkg a hy0, hu1]

/-! ### 4. Compactness of the three operator differences -/

private theorem rel_symm_of_equiv {T X₁ X₂ : Type} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {rel₁ : X₁ → T → Prop} {rel₂ : X₂ → T → Prop} {carrier : Set T} {nrm : T → ℝ}
    (r₁ : IsClassRealization X₁ rel₁ carrier nrm)
    (r₂ : IsClassRealization X₂ rel₂ carrier nrm)
    (e : X₁ ≃L[ℝ] X₂) (he : ∀ u t, rel₁ u t → rel₂ (e u) t)
    {u : X₂} {t : T} (h : rel₂ u t) : rel₁ (e.symm u) t := by
  obtain ⟨t₀, ht₀⟩ := r₁.exists_rep (e.symm u)
  have h1 : rel₂ u t₀ := by simpa using he (e.symm u) t₀ ht₀
  have h0 := rel_sub_of_realization r₂ h1 h
  have hn0 : nrm (t₀ - t) = 0 := by
    have := r₂.norm_rep (u - u) (t₀ - t) h0
    rw [sub_self, norm_zero] at this
    exact this.symm
  obtain ⟨v, hv⟩ := r₁.surj t (r₂.rep_mem u t h)
  have hsub := rel_sub_of_realization r₁ ht₀ hv
  have heq : e.symm u = v :=
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [r₁.norm_rep _ _ hsub, hn0]))
  rwa [heq]

private theorem rB_realizes_of_rD {u : pkg.rD.Xs} {s : SrcTuple (pD pkg)} {η : TgtTuple (pD pkg)}
    (hs : pkg.rD.relS u s) (hη : pkg.rD.relT (pkg.B_row u) η) :
    IsWeakImage (pB pkg) (1 / 2) (pX (m := m)).raw.δ s η := by
  have hsB : pkg.rB.relS (pkg.eSB.symm u) s :=
    rel_symm_of_equiv pkg.rB.isRealizationS pkg.rD.isRealizationS pkg.eSB pkg.heSB_rel hs
  have hηB : pkg.rB.relT (pkg.rB.op (pkg.eSB.symm u)) η := by
    have h := rel_symm_of_equiv pkg.rB.isRealizationT pkg.rD.isRealizationT pkg.eTB pkg.heTB_rel hη
    simpa [pkg.hB_row_eq] using h
  exact pkg.rB.realizes _ s η hsB hηB

private theorem locallyIntegrableOn_congr_ae {α : Type*} [NormedAddCommGroup α]
    {U : Set PlaneCoord} {f g : PlaneCoord → α}
    (hf : LocallyIntegrableOn f U volume) (hfg : f =ᵐ[volume.restrict U] g) :
    LocallyIntegrableOn g U volume := fun x hx => by
  obtain ⟨s, hs, hInt⟩ := hf x hx
  exact ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
    (hInt.mono_set Set.inter_subset_left).congr
      (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hfg)⟩

private theorem locallyIntegrableOn_of_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set PlaneCoord} {g : PlaneCoord → ι → ℝ}
    (hg : ∀ i, LocallyIntegrableOn (fun z => g z i) U volume) :
    LocallyIntegrableOn g U volume := fun x hx => by
  choose s hs hInt using fun i => hg i x hx
  refine ⟨⋂ i, s i, ?_, ?_⟩
  · have hmem : (⋂ i ∈ (Finset.univ : Finset ι), s i) ∈ 𝓝[U] x :=
      (Filter.biInter_finset_mem Finset.univ).mpr fun i _ => hs i
    simpa only [Finset.mem_univ, Set.iInter_true] using hmem
  · have hg_eq : g = fun z => ∑ i : ι, (g z i) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      funext z i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hg_eq]
    have hterm : ∀ i : ι, IntegrableOn (fun z => (g z i) • (Pi.single i (1 : ℝ) : ι → ℝ)) (⋂ j, s j) volume :=
      fun i => ((hInt i).mono_set (Set.iInter_subset s i)).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)
    exact integrable_finset_sum Finset.univ fun i _ => hterm i

theorem compact_conj_B_sub_B : IsCompactOperator (conjugated pkg.B G.e G.f - pkg.B) := by
  let T_row : pkg.rD.Xs →L[ℝ] pkg.rD.Xt := conjugated pkg.B_row (eRow pkg) (fRow pkg) - pkg.B_row
  have hT_comp : IsCompactOperator T_row := by
    refine isCompactOperator_mulZ pkg.P.hDa pkg.rD (Z1 pkg) (Z1_smooth pkg) (Z1_natural pkg)
      (Z1_collar pkg) T_row fun u s η hs hη => ?_
    obtain ⟨s', hs'⟩ := pkg.rD.isRealizationS.exists_rep ((eRow pkg).symm u)
    obtain ⟨η_B, hη_B⟩ := pkg.rD.isRealizationT.exists_rep (pkg.B_row u)
    obtain ⟨η_Be, hη_Be⟩ := pkg.rD.isRealizationT.exists_rep (pkg.B_row ((eRow pkg).symm u))
    obtain ⟨η_conj, hη_conj⟩ := pkg.rD.isRealizationT.exists_rep (fRow pkg (pkg.B_row ((eRow pkg).symm u)))
    have hdiff_rel : pkg.rD.relT (T_row u) (η_conj - η_B) :=
      rel_sub_of_realization pkg.rD.isRealizationT hη_conj hη_B
    have hdiff0 := rel_sub_of_realization pkg.rD.isRealizationT hη hdiff_rel
    have hn0 : tgtNorm (pD pkg) (pX (m := m)).raw.k (1 / 2) (pX (m := m)).raw.δ (η - (η_conj - η_B)) = 0 := by
      have := pkg.rD.isRealizationT.norm_rep (T_row u - T_row u) _ hdiff0
      rw [sub_self, norm_zero] at this
      exact this.symm
    have hae_η := tgt_ae_eq (hD := pkg.P.hDa) (pkg.rD.isRealizationT.rep_mem _ _ hη)
      (pkg.rD.isRealizationT.rep_mem _ _ hdiff_rel) hn0
    have hW_B := rB_realizes_of_rD pkg hs hη_B
    have hW_Be := rB_realizes_of_rD pkg hs' hη_Be
    obtain ⟨he_core, he_end⟩ := eRow_symm_rep pkg hs hs'
    obtain ⟨hf_core, hf_end⟩ := fRow_rep pkg hη_Be hη_conj
    refine ⟨fun a => ?_, fun e => ?_⟩
    · have hU := pkg.P.hDa.isOpen_puncturedTarget a
      have hW_Be' : (coreOpB pkg.P.C.d (r0 pkg.P.N) a).WeakEquation ((pD pkg).puncturedTarget a)
          (fun z => uChart pkg a z *ᵥ s.1 a z) (fun z => uChart pkg a z *ᵥ η_conj.1 a z) := by
        have hBe_eq : ∀ᵐ z ∂(volume.restrict ((pD pkg).puncturedTarget a)),
            η_Be.1 a z = uChart pkg a z *ᵥ η_conj.1 a z := by
          filter_upwards [hf_core a] with z hz
          rw [hz, Matrix.mulVec_mulVec, uChart_mul_uInvChart, Matrix.one_mulVec]
        refine ⟨locallyIntegrableOn_congr_ae (hW_Be.1 a).1 (he_core a),
          locallyIntegrableOn_congr_ae (hW_Be.1 a).2.1 hBe_eq, fun b φ hφ => ?_⟩
        have e := (hW_Be.1 a).2.2 b φ hφ
        unfold ChartFirstOrder.defect nodeDefectPairing at e ⊢
        have h1 : (∫ z in (pD pkg).puncturedTarget a, ∑ r, (uChart pkg a z *ᵥ s.1 a z) r *
            (coreOpB pkg.P.C.d (r0 pkg.P.N) a).adjointTest b φ z r) =
            ∫ z in (pD pkg).puncturedTarget a, ∑ r, s'.1 a z r *
              (coreOpB pkg.P.C.d (r0 pkg.P.N) a).adjointTest b φ z r :=
          integral_congr_ae (by filter_upwards [he_core a] with z hz; rw [hz])
        have h2 : (∫ z in (pD pkg).puncturedTarget a, (uChart pkg a z *ᵥ η_conj.1 a z) b * φ z) =
            ∫ z in (pD pkg).puncturedTarget a, η_Be.1 a z b * φ z :=
          integral_congr_ae (by filter_upwards [hBe_eq] with z hz; rw [hz])
        rw [h1, h2]; exact e
      have hηc_loc : LocallyIntegrableOn (η_conj.1 a) ((pD pkg).puncturedTarget a) volume := by
        have h := (hW_Be'.2.1)
        have hcont : ∀ i j, ContinuousOn (fun z => uInvChart pkg a z i j) ((pD pkg).puncturedTarget a) :=
          fun i j => (contDiff_uInvChart pkg a i j).continuous.continuousOn
        have hcomp : ∀ i, LocallyIntegrableOn (fun z => η_conj.1 a z i) ((pD pkg).puncturedTarget a) volume := by
          intro i
          have heq : (fun z => η_conj.1 a z i) =
              fun z => ∑ j, uInvChart pkg a z i j * (uChart pkg a z *ᵥ η_conj.1 a z) j := by
            funext z
            have h1 : (uInvChart pkg a z *ᵥ (uChart pkg a z *ᵥ η_conj.1 a z)) i = η_conj.1 a z i := by
              rw [Matrix.mulVec_mulVec, uInvChart_mul_uChart, Matrix.one_mulVec]
            exact h1.symm
          rw [heq]
          refine locallyIntegrableOn_finset_sum _ fun j _ =>
            (locallyIntegrableOn_proj h j).continuousOn_mul (hcont i j) hU.isLocallyClosed
        exact locallyIntegrableOn_of_pi hcomp
      have hconj := weakEquation_conj_mul (coreOpB pkg.P.C.d (r0 pkg.P.N) a) hU
        (fun _ _ => rfl)
        (fun i j => (contDiff_coreBB pkg.P.C.d (r0_pos pkg.P.N) a i j).continuous.continuousOn)
        (uChart pkg a) (uInvChart pkg a) (contDiff_uChart pkg a) (contDiff_uInvChart pkg a)
        (uInvChart_mul_uChart pkg a)
        (fun z dir => by fin_cases dir <;> simp [coreOpB, Matrix.mul_smul, Matrix.smul_mul, uInvChart_comm_Jm])
        (fun z => by
          simp only [coreOpB, coreBB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
          rw [uInvChart_comm_rhoM])
        hW_Be' (hW_B.1 a) hηc_loc
      filter_upwards [hae_η.1 a, hconj] with z hz1 hz2
      rw [hz1]; exact hz2
    · have hW_end_eq : (endOp pkg.P.C.d (fun _ => Real.pi • JmL pkg.P.C.d)).WeakEquation
          ((pD pkg).endData e).region.strip
          (srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s e) (η_Be.2 e) := by
        refine ⟨(hW_B.2 e).1, (hW_Be.2 e).2.1, fun b φ hφ => ?_⟩
        have e0 := (hW_Be.2 e).2.2 b φ hφ
        unfold ChartFirstOrder.defect nodeDefectPairing at e0 ⊢
        have h1 : (∫ y in ((pD pkg).endData e).region.strip,
            ∑ r, srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s e y r *
              (endOp pkg.P.C.d (fun _ => Real.pi • JmL pkg.P.C.d)).adjointTest b φ y r) =
            ∫ y in ((pD pkg).endData e).region.strip,
            ∑ r, srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s' e y r *
              (endOp pkg.P.C.d (fun _ => Real.pi • JmL pkg.P.C.d)).adjointTest b φ y r :=
          integral_congr_ae (by filter_upwards [he_end e] with y hy; rw [hy])
        rw [h1]; exact e0
      have hBe_eq_B := weakEquation_rhs_ae_eq (endOp pkg.P.C.d (fun _ => Real.pi • JmL pkg.P.C.d))
        (CylinderRegion.isOpen_strip _) hW_end_eq (hW_B.2 e)
      filter_upwards [hae_η.2 e, hf_end e, ae_all_iff.mpr hBe_eq_B] with y hy1 hy2 hy3
      rw [hy1]; show η_conj.2 e y - η_B.2 e y = 0
      rw [hy2, funext hy3, sub_self]
  have heq : conjugated pkg.B G.e G.f - pkg.B =
      (pkg.et : pkg.rD.Xt →L[ℝ] m.Y).comp (T_row.comp (pkg.es.symm : m.W →L[ℝ] pkg.rD.Xs)) := by
    ext w
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, conjugated_apply,
      pkg.hB_eq, T_row, eRow, fRow, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply, map_sub]
  rw [heq]
  exact isCompactOperator_comp_clm_left (isCompactOperator_comp_clm_right hT_comp _) _

theorem compact_f_sub_id_comp_B_sub_op :
    IsCompactOperator ((G.f.toContinuousLinearMap - ContinuousLinearMap.id ℝ m.Y).comp (pkg.B - m.op)) := by
  let T_row : pkg.rD.Xs →L[ℝ] pkg.rD.Xt :=
    ((fRow pkg).toContinuousLinearMap - ContinuousLinearMap.id ℝ pkg.rD.Xt).comp (pkg.B_row - pkg.rD.op)
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) (pX (m := m)).raw.target.I ∞ (pX (m := m)).raw.liftMap := G.smooth_map.1
  have hT_comp : IsCompactOperator T_row := by
    refine isCompactOperator_mulZ pkg.P.hDa pkg.rD (Z2 pkg) (Z2_smooth pkg) (Z2_natural pkg)
      (Z2_collar pkg) T_row fun u s η hs hη => ?_
    obtain ⟨η_B, hη_B⟩ := pkg.rD.isRealizationT.exists_rep (pkg.B_row u)
    obtain ⟨η_D, hη_D⟩ := pkg.rD.isRealizationT.exists_rep (pkg.rD.op u)
    have hη_diff : pkg.rD.relT ((pkg.B_row - pkg.rD.op) u) (η_B - η_D) :=
      rel_sub_of_realization pkg.rD.isRealizationT hη_B hη_D
    obtain ⟨η_f, hη_f⟩ := pkg.rD.isRealizationT.exists_rep (fRow pkg ((pkg.B_row - pkg.rD.op) u))
    have hT_rel : pkg.rD.relT (T_row u) (η_f - (η_B - η_D)) :=
      rel_sub_of_realization pkg.rD.isRealizationT hη_f hη_diff
    have hdiff0 := rel_sub_of_realization pkg.rD.isRealizationT hη hT_rel
    have hn0 : tgtNorm (pD pkg) (pX (m := m)).raw.k (1 / 2) (pX (m := m)).raw.δ (η - (η_f - (η_B - η_D))) = 0 := by
      have := pkg.rD.isRealizationT.norm_rep (T_row u - T_row u) _ hdiff0
      rw [sub_self, norm_zero] at this
      exact this.symm
    have hae_η := tgt_ae_eq (hD := pkg.P.hDa) (pkg.rD.isRealizationT.rep_mem _ _ hη)
      (pkg.rD.isRealizationT.rep_mem _ _ hT_rel) hn0
    have hW_B := rB_realizes_of_rD pkg hs hη_B
    have hW_D := pkg.rD.realizes u s η_D hs hη_D
    obtain ⟨hf_core, hf_end⟩ := fRow_rep pkg hη_diff hη_f
    refine ⟨fun a => ?_, fun e => ?_⟩
    · have hBD := weakEquation_diff_same_A (coreOpB pkg.P.C.d (r0 pkg.P.N) a)
        (coreOp pkg.P.C pkg.P.Cn (r0 pkg.P.N) a) rfl (fun _ _ => rfl)
        (pkg.P.hDa.isOpen_puncturedTarget a)
        (fun i j => (contDiff_coreBB pkg.P.C.d (r0_pos pkg.P.N) a i j).continuous.continuousOn)
        (fun i j => (contDiff_coreB pkg.P.C pkg.P.Cn hu (r0_pos pkg.P.N) a i j).continuous.continuousOn)
        (hW_B.1 a) (hW_D.1 a)
      filter_upwards [hae_η.1 a, hf_core a, hBD] with z hz1 hz2 hz3
      rw [hz1]; show η_f.1 a z - (η_B.1 a z - η_D.1 a z) = Z2 pkg a z *ᵥ s.1 a z
      rw [hz2]; change uInvChart pkg a z *ᵥ (η_B.1 a z - η_D.1 a z) - (η_B.1 a z - η_D.1 a z) = _
      rw [hz3]
      rw [show Z2 pkg a z *ᵥ s.1 a z = (uInvChart pkg a z - 1) *ᵥ
        (((coreOpB pkg.P.C.d (r0 pkg.P.N) a).B z - (coreOp pkg.P.C pkg.P.Cn (r0 pkg.P.N) a).B z) *ᵥ s.1 a z) by
          rw [Matrix.mulVec_mulVec]; rfl]
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
    · filter_upwards [hae_η.2 e, hf_end e] with y hy1 hy2
      rw [hy1]; show η_f.2 e y - (η_B - η_D).2 e y = 0; rw [hy2, sub_self]
  have heq : (G.f.toContinuousLinearMap - ContinuousLinearMap.id ℝ m.Y).comp (pkg.B - m.op) =
      (pkg.et : pkg.rD.Xt →L[ℝ] m.Y).comp (T_row.comp (pkg.es.symm : m.W →L[ℝ] pkg.rD.Xs)) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, pkg.hB_eq, pkg.hop_eq,
      T_row, fRow, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply, map_sub]
  rw [heq]
  exact isCompactOperator_comp_clm_left (isCompactOperator_comp_clm_right hT_comp _) _

theorem compact_B_sub_op_comp_e_inv_sub_id :
    IsCompactOperator ((pkg.B - m.op).comp (G.e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ m.W)) := by
  let T_row : pkg.rD.Xs →L[ℝ] pkg.rD.Xt :=
    (pkg.B_row - pkg.rD.op).comp ((eRow pkg).symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ pkg.rD.Xs)
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) (pX (m := m)).raw.target.I ∞ (pX (m := m)).raw.liftMap := G.smooth_map.1
  have hT_comp : IsCompactOperator T_row := by
    refine isCompactOperator_mulZ pkg.P.hDa pkg.rD (Z3 pkg) (Z3_smooth pkg) (Z3_natural pkg)
      (Z3_collar pkg) T_row fun u s η hs hη => ?_
    obtain ⟨s', hs'⟩ := pkg.rD.isRealizationS.exists_rep ((eRow pkg).symm u)
    have hs_diff : pkg.rD.relS (((eRow pkg).symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ pkg.rD.Xs) u) (s' - s) :=
      rel_sub_of_realization pkg.rD.isRealizationS hs' hs
    obtain ⟨η_B, hη_B⟩ := pkg.rD.isRealizationT.exists_rep (pkg.B_row (((eRow pkg).symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ pkg.rD.Xs) u))
    obtain ⟨η_D, hη_D⟩ := pkg.rD.isRealizationT.exists_rep (pkg.rD.op (((eRow pkg).symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ pkg.rD.Xs) u))
    have hT_rel : pkg.rD.relT (T_row u) (η_B - η_D) :=
      rel_sub_of_realization pkg.rD.isRealizationT hη_B hη_D
    have hdiff0 := rel_sub_of_realization pkg.rD.isRealizationT hη hT_rel
    have hn0 : tgtNorm (pD pkg) (pX (m := m)).raw.k (1 / 2) (pX (m := m)).raw.δ (η - (η_B - η_D)) = 0 := by
      have := pkg.rD.isRealizationT.norm_rep (T_row u - T_row u) _ hdiff0
      rw [sub_self, norm_zero] at this
      exact this.symm
    have hae_η := tgt_ae_eq (hD := pkg.P.hDa) (pkg.rD.isRealizationT.rep_mem _ _ hη)
      (pkg.rD.isRealizationT.rep_mem _ _ hT_rel) hn0
    have hW_B := rB_realizes_of_rD pkg hs_diff hη_B
    have hW_D := pkg.rD.realizes _ (s' - s) η_D hs_diff hη_D
    obtain ⟨he_core, he_end⟩ := eRow_symm_rep pkg hs hs'
    refine ⟨fun a => ?_, fun e => ?_⟩
    · have hBD := weakEquation_diff_same_A (coreOpB pkg.P.C.d (r0 pkg.P.N) a)
        (coreOp pkg.P.C pkg.P.Cn (r0 pkg.P.N) a) rfl (fun _ _ => rfl)
        (pkg.P.hDa.isOpen_puncturedTarget a)
        (fun i j => (contDiff_coreBB pkg.P.C.d (r0_pos pkg.P.N) a i j).continuous.continuousOn)
        (fun i j => (contDiff_coreB pkg.P.C pkg.P.Cn hu (r0_pos pkg.P.N) a i j).continuous.continuousOn)
        (hW_B.1 a) (hW_D.1 a)
      filter_upwards [hae_η.1 a, he_core a, hBD] with z hz1 hz2 hz3
      rw [hz1]; show η_B.1 a z - η_D.1 a z = Z3 pkg a z *ᵥ s.1 a z
      rw [hz3]; change (coreBB _ _ a z - coreB _ _ _ a z) *ᵥ (s'.1 a z - s.1 a z) = _
      rw [hz2, show Z3 pkg a z *ᵥ s.1 a z =
        (coreBB pkg.P.C.d (r0 pkg.P.N) a z - coreB pkg.P.C pkg.P.Cn (r0 pkg.P.N) a z) *ᵥ
          ((uChart pkg a z - 1) *ᵥ s.1 a z) by rw [Matrix.mulVec_mulVec]; rfl]
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
    · have hsrc0 : ∀ᵐ y ∂(volume.restrict ((pD pkg).endData e).region.strip),
          srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ (s' - s) e y = 0 := by
        filter_upwards [he_end e] with y hy
        have hsub : srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ (s' - s) e y =
            srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s' e y -
              srcEndExpr (pD pkg) (1 / 2) (pX (m := m)).raw.δ s e y := by
          simp only [srcEndExpr, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, smul_sub]; abel
        rw [hsub, hy, sub_self]
      have hB0 := weakEquation_zero_src _ (CylinderRegion.isOpen_strip _) (hW_B.2 e) hsrc0
      have hD0 := weakEquation_zero_src _ (CylinderRegion.isOpen_strip _) (hW_D.2 e) hsrc0
      filter_upwards [hae_η.2 e, hB0, hD0] with y hy1 hy2 hy3
      rw [hy1]; show η_B.2 e y - η_D.2 e y = 0; rw [hy2, hy3, sub_self]
  have heq : (pkg.B - m.op).comp (G.e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ m.W) =
      (pkg.et : pkg.rD.Xt →L[ℝ] m.Y).comp (T_row.comp (pkg.es.symm : m.W →L[ℝ] pkg.rD.Xs)) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, pkg.hB_eq, pkg.hop_eq,
      T_row, eRow, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply, map_sub]
  rw [heq]
  exact isCompactOperator_comp_clm_left (isCompactOperator_comp_clm_right hT_comp _) _

end RowAction

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end

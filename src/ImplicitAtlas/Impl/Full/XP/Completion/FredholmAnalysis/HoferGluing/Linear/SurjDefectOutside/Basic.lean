import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjDefectSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Represent
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Basic

/-!
# Vanishing outside the gluing neck for preglued kernel defect (`FloerGluingPreglueDefectOutside`)

Proves `XT3_FA2_HOFER_GLUE_LINEAR_SURJ_DEFECT_OUTSIDE`: for any fixed kernel element
`x = ((a₁, w₁), (a₂, w₂)) ∈ K₁ × K₂` and any pregluing diagram `d` with glued stabilization
`(L₃, e)`, the preglued defect `stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)`
admits a representative `η` vanishing identically for `|y 1| > 2`.

Proof outline:
1. On `{y | 2 < y 1}` (resp. `{y | y 1 < -2}`), the cutoff `floerCut` equals `1` on the
   `m₁`-side (resp. `m₂`-side) and `0` on the opposite side, while `d.IsPregluing A L` equates
   `(H, J, u)` of `d.glued` with the translate of `m₁` by `d.shift = !₂[0, -L]` (resp. `m₂` by
   `-d.shift = !₂[0, L]`).
2. Pulling back the weak first jet on local chart balls via `weakDeriv_shift` shows that the
   weak Floer equation on `d.glued` coincides a.e. on `{y | 2 < y 1}` (resp. `{y | y 1 < -2}`)
   with the shifted weak Floer equation on `m₁` (resp. `m₂`), where `mᵢ.op wᵢ = -Cᵢ.L aᵢ`.
3. Adding the glued stabilization representative `ηL` cancels `ηD` a.e. on `{y | 2 < |y 1|}`.
   Zeroing `ηD + ηL` pointwise on `{y | 2 < |y 1|}` preserves `AEEqOnPlane`, so
   `targetModel_rel_of_ae` yields a representative vanishing identically outside `|y 1| ≤ 2`.
-/

noncomputable section

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectOutside

open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (outward_cont)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
  (weak_congr)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting
  (weakDeriv_shift)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (floerCut_one_of_two_le floerCut_zero_of_le_one)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (targetModel_rel_of_ae)
open scoped Manifold ContDiff Topology

/-! ### Agreement of connections and principal values under axial shifts -/

private theorem complexAt_eq_of_J_raw {T : FloerTarget}
    {p_d q_d p_s q_s : FloerEnd T} {k_d k_s : ℕ} {δ_d δ_s : ℝ}
    (path_d : FloerCylinderPath T p_d q_d) (map_d : FloerCylinderMap T p_d q_d)
    (small_d : path_d.admissible k_d δ_d)
    (path_s : FloerCylinderPath T p_s q_s) (map_s : FloerCylinderMap T p_s q_s)
    (small_s : path_s.admissible k_s δ_s)
    {s_d s_s : ℝ} (hJ : path_d.J s_d = path_s.J s_s) (a : T.M) :
    (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).complexAt s_d a =
      (FloerCylinderInput.mk T p_s q_s path_s map_s k_s δ_s small_s).complexAt s_s a := by
  funext y
  simp only [FloerCylinderInput.complexAt, hJ]
  rfl

private theorem fieldAt_eq_of_H_raw {T : FloerTarget}
    {p_d q_d p_s q_s : FloerEnd T} {k_d k_s : ℕ} {δ_d δ_s : ℝ}
    (path_d : FloerCylinderPath T p_d q_d) (map_d : FloerCylinderMap T p_d q_d)
    (small_d : path_d.admissible k_d δ_d)
    (path_s : FloerCylinderPath T p_s q_s) (map_s : FloerCylinderMap T p_s q_s)
    (small_s : path_s.admissible k_s δ_s)
    {t s_d s_s : ℝ} (hH : path_d.H s_d = path_s.H s_s) (a : T.M) :
    (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).fieldAt (t, s_d) a =
      (FloerCylinderInput.mk T p_s q_s path_s map_s k_s δ_s small_s).fieldAt (t, s_s) a := by
  funext y
  simp only [FloerCylinderInput.fieldAt, hH]
  rfl

private theorem corrected_eq_of_J_raw {T : FloerTarget}
    {p_d q_d p_s q_s : FloerEnd T} {k_d k_s : ℕ} {δ_d δ_s : ℝ}
    (path_d : FloerCylinderPath T p_d q_d) (map_d : FloerCylinderMap T p_d q_d)
    (small_d : path_d.admissible k_d δ_d)
    (path_s : FloerCylinderPath T p_s q_s) (map_s : FloerCylinderMap T p_s q_s)
    (small_s : path_s.admissible k_s δ_s)
    (C_d : FloerConnectionData (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d))
    (C_s : FloerConnectionData (FloerCylinderInput.mk T p_s q_s path_s map_s k_s δ_s small_s))
    {s_d s_s : ℝ} (hJ : path_d.J s_d = path_s.J s_s) (a : T.M) {y : T.E}
    (hy : y ∈ ((FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).localChart a).target) :
    C_d.corrected s_d a y = C_s.corrected s_s a y := by
  let F_d : FloerCylinderInput := ⟨T, p_d, q_d, path_d, map_d, k_d, δ_d, small_d⟩
  let F_s : FloerCylinderInput := ⟨T, p_s, q_s, path_s, map_s, k_s, δ_s, small_s⟩
  have hm : F_d.metricAt s_d a = F_s.metricAt s_s a := by
    funext z v w
    simp only [FloerCylinderInput.metricAt, FloerCylinderInput.floerMetric, F_d, F_s, hJ]
    rfl
  have hl : C_d.lc s_d a y = C_s.lc s_s a y := by
    ext u v
    refine Connection.connection_unique F_d
      (Connection.gAt F_d s_d a y)
      (Connection.gAt_symm F_d s_d a hy)
      (fun _ hv => Connection.gAt_pos F_d s_d a hy hv)
      (fun u v => C_d.lc s_d a y u v) (fun u v => C_s.lc s_s a y u v)
      (C_d.symmetric s_d a y hy) (C_s.symmetric s_s a y hy) (fun u p' q' => ?_) u v
    simp only [← Connection.metricAt_eq F_d s_d a hy]
    rw [← C_d.metric s_d a y hy, hm, ← C_s.metric s_s a y hy]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h0 := FloerConnectionData.corrected_apply C_d s_d a y v w
  have h1 := FloerConnectionData.corrected_apply C_s s_s a y v w
  exact h0.trans ((by
    rw [complexAt_eq_of_J_raw path_d map_d small_d path_s map_s small_s hJ a, hl] : _ = _).trans h1.symm)

/-! ### Shifted weak-equation agreement on open sets -/

private theorem shifted_princ_eq {T : FloerTarget}
    {p_d q_d p_s q_s : FloerEnd T} {k_d k_s : ℕ} {δ_d δ_s : ℝ}
    (path_d : FloerCylinderPath T p_d q_d) (map_d : FloerCylinderMap T p_d q_d)
    (small_d : path_d.admissible k_d δ_d)
    (path_s : FloerCylinderPath T p_s q_s) (map_s : FloerCylinderMap T p_s q_s)
    (small_s : path_s.admissible k_s δ_s)
    (C_d : FloerConnectionData (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d))
    (C_s : FloerConnectionData (FloerCylinderInput.mk T p_s q_s path_s map_s k_s δ_s small_s))
    (base : T.M) (y c : PlaneCoord) (hc0 : c 0 = 0)
    (hHy : path_d.H (y 1) = path_s.H (y 1 + c 1))
    (hJy : path_d.J (y 1) = path_s.J (y 1 + c 1))
    (huy : (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).liftMap y =
      (FloerCylinderInput.mk T p_s q_s path_s map_s k_s δ_s small_s).liftMap (y + c))
    (hmem_tgt : (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).localChart base
        ((FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).liftMap y) ∈
      ((FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).localChart base).target)
    (ξ_d : PlaneCoord → T.E) (ξ_s : PlaneCoord → T.E)
    (hξy : ξ_d y = ξ_s (y + c))
    (U_s V_s : Fin 2 → PlaneCoord → T.E) (v : PlaneCoord) :
    let F_d : FloerCylinderInput := ⟨T, p_d, q_d, path_d, map_d, k_d, δ_d, small_d⟩
    let F_s : FloerCylinderInput := ⟨T, p_s, q_s, path_s, map_s, k_s, δ_s, small_s⟩
    let U_d : FloerColumns F_d := fun d w => U_s d (w + c)
    let V_d : FloerColumns F_d := fun d w => V_s d (w + c)
    floerPrincipalValue C_d .trajectory base (floerTS y)
        (F_d.toCoords base (F_d.liftMap y) (ξ_d y))
        (FloerColumns.atPoint (F := F_d) U_d y)
        (FloerColumns.atPoint (F := F_d) V_d y) (floerTS v) =
    floerPrincipalValue C_s .trajectory base (floerTS (y + c))
        (F_s.toCoords base (F_s.liftMap (y + c)) (ξ_s (y + c)))
        (FloerColumns.atPoint (F := F_s) U_s (y + c))
        (FloerColumns.atPoint (F := F_s) V_s (y + c)) (floerTS v) := by
  dsimp only
  let F_d : FloerCylinderInput := ⟨T, p_d, q_d, path_d, map_d, k_d, δ_d, small_d⟩
  let F_s : FloerCylinderInput := ⟨T, p_s, q_s, path_s, map_s, k_s, δ_s, small_s⟩
  have hcorr := corrected_eq_of_J_raw path_d map_d small_d path_s map_s small_s C_d C_s hJy base hmem_tgt
  have hcx := complexAt_eq_of_J_raw path_d map_d small_d path_s map_s small_s hJy base
  have hfld := fieldAt_eq_of_H_raw path_d map_d small_d path_s map_s small_s (t := y 0) hHy base
  have hts : floerTS (y + c) = (y 0, y 1 + c 1) := by
    simp [floerTS, hc0]
  have hvc : F_s.toCoords base (F_s.liftMap (y + c)) (ξ_s (y + c)) =
      F_d.toCoords base (F_d.liftMap y) (ξ_d y) := by
    rw [← huy, ← hξy]
    rfl
  have huc : F_s.localMap base (y 0, y 1 + c 1) = F_d.localMap base (y 0, y 1) := by
    have h1' : F_s.localMap base (y 0, y 1 + c 1) = F_s.localChart base (F_s.liftMap (y + c)) := by
      rw [← hts]; rfl
    rw [h1', ← huy]
    rfl
  have huc0 : F_d.localMap base (y 0, y 1) = F_d.localChart base (F_d.liftMap y) := rfl
  have htor : C_d.torsion (y 1) base (F_d.localMap base (y 0, y 1)) =
      C_s.torsion (y 1 + c 1) base (F_d.localMap base (y 0, y 1)) := by
    ext a' b'
    have h0 := FloerConnectionData.torsion_apply C_d (y 1) base
      (F_d.localMap base (y 0, y 1)) a' b'
    have h1' := FloerConnectionData.torsion_apply C_s (y 1 + c 1) base
      (F_d.localMap base (y 0, y 1)) a' b'
    exact h0.trans ((by rw [huc0, hcorr] : _ = _).trans h1'.symm)
  rw [hts, hvc]
  simp only [floerPrincipalValue, cylinderProject, floerPrincipalTensor, floerTS,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    FloerColumns.atPoint]
  rw [huc, hcx, hfld, htor, huc0, hcorr]

private theorem isCompact_closure_ball_plane (z : PlaneCoord) (r : ℝ) :
    IsCompact (closure (ball z r)) :=
  (isCompact_closedBall z r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

private theorem ae_add_right_plane {P : PlaneCoord → Prop} (c : PlaneCoord)
    (h : ∀ᵐ y : PlaneCoord, P y) : ∀ᵐ y : PlaneCoord, P (y + c) :=
  (measurePreserving_add_right (volume : Measure PlaneCoord) c).quasiMeasurePreserving.ae h

private theorem shifted_ae_eq_ball_core {T : FloerTarget}
    {p_d q_d p_s q_s : FloerEnd T} {k_d k_s : ℕ} {δ_d δ_s : ℝ}
    (path_d : FloerCylinderPath T p_d q_d) (map_d : FloerCylinderMap T p_d q_d)
    (small_d : path_d.admissible k_d δ_d)
    (path_s : FloerCylinderPath T p_s q_s) (map_s : FloerCylinderMap T p_s q_s)
    (small_s : path_s.admissible k_s δ_s)
    (Ω : Set PlaneCoord) (c : PlaneCoord) (hc0 : c 0 = 0)
    (hH : ∀ y ∈ Ω, path_d.H (y 1) = path_s.H (y 1 + c 1))
    (hJ : ∀ y ∈ Ω, path_d.J (y 1) = path_s.J (y 1 + c 1))
    (hu : ∀ y ∈ Ω,
      (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).liftMap y =
      (FloerCylinderInput.mk T p_s q_s path_s map_s k_s δ_s small_s).liftMap (y + c))
    (C_d : FloerConnectionData (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d))
    (C_s : FloerConnectionData (FloerCylinderInput.mk T p_s q_s path_s map_s k_s δ_s small_s))
    (ξ_d : PlaneCoord → T.E) (η_d : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (ξ_s : PlaneCoord → T.E) (η_s : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hw_d : FloerWeakEquation C_d .trajectory ξ_d η_d)
    (hw_s : FloerWeakEquation C_s .trajectory ξ_s η_s)
    (hξ : ∀ᵐ y ∂volume.restrict Ω, ξ_d y = ξ_s (y + c))
    {z : PlaneCoord} {r : ℝ}
    (hBsub : closedBall z r ⊆ Ω)
    (hBchart : closedBall z r ⊆
      (FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).liftMap ⁻¹'
        ((FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).localChart
          ((FloerCylinderInput.mk T p_d q_d path_d map_d k_d δ_d small_d).liftMap z)).source) :
    ∀ᵐ y ∂volume.restrict (ball z r), η_d y = η_s (y + c) := by
  let F_d : FloerCylinderInput := ⟨T, p_d, q_d, path_d, map_d, k_d, δ_d, small_d⟩
  let F_s : FloerCylinderInput := ⟨T, p_s, q_s, path_s, map_s, k_s, δ_s, small_s⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  have hT2 : ∀ (α : Type) [MetricSpace α], T2Space α := fun α _ =>
    ⟨fun x y hxy => by
      have hd : 0 < dist x y := dist_pos.2 hxy
      refine ⟨ball x (dist x y / 2), ball y (dist x y / 2), isOpen_ball, isOpen_ball,
        mem_ball_self (by linarith), mem_ball_self (by linarith),
        Set.disjoint_left.2 fun z hzx hzy => ?_⟩
      have htri := dist_triangle x z y
      rw [mem_ball] at hzx hzy
      linarith [dist_comm z x]⟩
  haveI : T2Space T.E := hT2 T.E
  haveI : T2Space (Fin (Module.finrank ℝ T.E) → ℝ) := hT2 _
  obtain ⟨n, ⟨eE⟩⟩ : ∃ n, Nonempty (T.E ≃L[ℝ] (Fin n → ℝ)) :=
    ⟨_, ⟨(Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv⟩⟩
  have hcl : closure (ball z r) ⊆ closedBall z r := closure_ball_subset_closedBall
  let base : T.M := F_d.liftMap z
  let P_d : FloerPatch F_d :=
    { base := base
      dim := n
      frame := eE
      region := ball z r
      isOpen_region := isOpen_ball
      isCompact_closure := isCompact_closure_ball_plane z r
      inPatch := fun y hy => hBchart (hcl hy) }
  let P_s : FloerPatch F_s :=
    { base := base
      dim := n
      frame := eE
      region := ball (z + c) r
      isOpen_region := isOpen_ball
      isCompact_closure := isCompact_closure_ball_plane (z + c) r
      inPatch := fun w hw => by
        have hw1 : w ∈ closedBall (z + c) r := closure_ball_subset_closedBall hw
        have hwc : w - c ∈ closedBall z r := by
          rw [mem_closedBall, dist_eq_norm] at hw1 ⊢
          have : w - c - z = w - (z + c) := by abel
          rwa [this]
        have h1 := hBchart hwc
        have h2 := hu (w - c) (hBsub hwc)
        rw [sub_add_cancel] at h2
        change F_s.liftMap w ∈ (F_d.localChart base).source
        rw [← h2]
        exact h1 }
  obtain ⟨⟨U_s, V_s, hjet_s⟩, hform_s⟩ := hw_s P_s
  let U_d : FloerColumns F_d := fun d y => U_s d (y + c)
  let V_d : FloerColumns F_d := fun d y => V_s d (y + c)
  have hball_shift : ∀ y : PlaneCoord, y + c ∈ ball (z + c) r ↔ y ∈ ball z r := by
    intro y
    simp only [mem_ball, dist_eq_norm]
    have : y + c - (z + c) = y - z := by abel
    rw [this]
  have hξ_ball : ∀ᵐ y ∂volume.restrict (ball z r), ξ_d y = ξ_s (y + c) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hBsub) hξ
  have hjet_d : P_d.IsFirstJet ξ_d U_d V_d := by
    refine ⟨fun d i => ?_, fun d i => ?_⟩
    · have hsh := weakDeriv_shift isOpen_ball c hball_shift (hjet_s.1 d i)
      refine weak_congr isOpen_ball hsh ?_ EventuallyEq.rfl
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hyΩ : y ∈ Ω := hBsub (ball_subset_closedBall hy)
      show eE (F_s.localChart base (F_s.liftMap (y + c))) i =
        eE (F_d.localChart base (F_d.liftMap y)) i
      rw [← hu y hyΩ]
    · have hsh := weakDeriv_shift isOpen_ball c hball_shift (hjet_s.2 d i)
      refine weak_congr isOpen_ball hsh ?_ EventuallyEq.rfl
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hξ_ball] with y hy hξy
      have hyΩ : y ∈ Ω := hBsub (ball_subset_closedBall hy)
      show eE (F_s.toCoords base (F_s.liftMap (y + c)) (ξ_s (y + c))) i =
        eE (F_d.toCoords base (F_d.liftMap y) (ξ_d y)) i
      rw [← hu y hyΩ, hξy]
      rfl
  have h1 : ∀ᵐ y ∂volume.restrict (ball z r), ∀ v : PlaneCoord,
      F_s.toCoords base (F_s.liftMap (y + c)) (η_s (y + c) v) =
        floerPrincipalValue C_s .trajectory base (floerTS (y + c)) (P_s.vCoord ξ_s (y + c))
          (FloerColumns.atPoint (F := F_s) U_s (y + c))
          (FloerColumns.atPoint (F := F_s) V_s (y + c)) (floerTS v) := by
    have hs := hform_s U_s V_s hjet_s
    dsimp only [FloerPatch.DerivativeFormula, P_s] at hs
    rw [ae_restrict_iff' isOpen_ball.measurableSet] at hs ⊢
    filter_upwards [ae_add_right_plane c hs] with y hy hyb
    exact hy ((hball_shift y).2 hyb)
  have h2 := (hw_d P_d).2 U_d V_d hjet_d
  filter_upwards [h1, h2, hξ_ball, ae_restrict_mem isOpen_ball.measurableSet] with y h1y h2y hξy hy
  have hyc : y ∈ closedBall z r := ball_subset_closedBall hy
  have hyΩ : y ∈ Ω := hBsub hyc
  have hHy := hH y hyΩ
  have hJy := hJ y hyΩ
  have huy := hu y hyΩ
  have hmem_src : F_d.liftMap y ∈ (F_d.localChart base).source := hBchart hyc
  have hmem_tgt : F_d.localChart base (F_d.liftMap y) ∈ (F_d.localChart base).target :=
    (F_d.localChart base).map_source hmem_src
  have hmem_chart : F_d.liftMap y ∈ (chartAt T.B base).source := by
    rwa [show F_d.localChart base = extChartAt T.I base from rfl, extChartAt_source] at hmem_src
  ext v
  have hv1 := h1y v
  have hv2 := h2y v
  have hprinc_eq := shifted_princ_eq path_d map_d small_d path_s map_s small_s C_d C_s
    base y c hc0 hHy hJy huy hmem_tgt ξ_d ξ_s hξy U_s V_s v
  have hto : F_d.toCoords base (F_d.liftMap y) (η_d y v) =
      F_d.toCoords base (F_d.liftMap y) (η_s (y + c) v) := by
    have hv1' : F_d.toCoords base (F_d.liftMap y) (η_s (y + c) v) =
        floerPrincipalValue C_s .trajectory base (floerTS (y + c)) (P_s.vCoord ξ_s (y + c))
          (FloerColumns.atPoint (F := F_s) U_s (y + c))
          (FloerColumns.atPoint (F := F_s) V_s (y + c)) (floerTS v) := by
      change F_d.toCoords base (F_s.liftMap (y + c)) (η_s (y + c) v) = _ at hv1
      rwa [← huy] at hv1
    exact hv2.trans (hprinc_eq.trans hv1'.symm)
  have hfc := Connection.fromCoords_toCoords F_d base hmem_chart
  exact (hfc (η_d y v)).symm.trans ((congrArg _ hto).trans (hfc (η_s (y + c) v)))

private theorem shifted_ae_eq_ball {T : FloerTarget} {p_d q_d p_s q_s : FloerEnd T}
    {k : ℕ} {δ : ℝ}
    (m_d : FloerModelledDatum T p_d q_d k δ) (m_s : FloerModelledDatum T p_s q_s k δ)
    (Ω : Set PlaneCoord) (c : PlaneCoord) (hc0 : c 0 = 0)
    (hH : ∀ y ∈ Ω, m_d.stage.path.H (y 1) = m_s.stage.path.H (y 1 + c 1))
    (hJ : ∀ y ∈ Ω, m_d.stage.path.J (y 1) = m_s.stage.path.J (y 1 + c 1))
    (hu : ∀ y ∈ Ω,
      m_d.stage.includeData.1.raw.liftMap y = m_s.stage.includeData.1.raw.liftMap (y + c))
    (C_d : FloerConnectionData m_d.stage.includeData.1.raw)
    (C_s : FloerConnectionData m_s.stage.includeData.1.raw)
    (ξ_d : FloerAlong m_d.stage.includeData.1.raw) (η_d : FloerForms m_d.stage.includeData.1.raw)
    (ξ_s : FloerAlong m_s.stage.includeData.1.raw) (η_s : FloerForms m_s.stage.includeData.1.raw)
    (hw_d : FloerWeakEquation C_d .trajectory ξ_d η_d)
    (hw_s : FloerWeakEquation C_s .trajectory ξ_s η_s)
    (hξ : ∀ᵐ y ∂volume.restrict Ω,
      (show T.E from ξ_d y) = (show T.E from ξ_s (y + c)))
    {z : PlaneCoord} {r : ℝ}
    (hBsub : closedBall z r ⊆ Ω)
    (hBchart : closedBall z r ⊆
      m_d.stage.includeData.1.raw.liftMap ⁻¹'
        (m_d.stage.includeData.1.raw.localChart
          (m_d.stage.includeData.1.raw.liftMap z)).source) :
    ∀ᵐ y ∂volume.restrict (ball z r),
      (show PlaneCoord →L[ℝ] T.E from η_d y) =
        (show PlaneCoord →L[ℝ] T.E from η_s (y + c)) :=
  shifted_ae_eq_ball_core
    m_d.stage.includeData.1.raw.path m_d.stage.includeData.1.raw.map m_d.stage.includeData.1.raw.small
    m_s.stage.includeData.1.raw.path m_s.stage.includeData.1.raw.map m_s.stage.includeData.1.raw.small
    Ω c hc0 hH hJ hu C_d C_s ξ_d η_d ξ_s η_s hw_d hw_s hξ hBsub hBchart

private theorem shifted_ae_eq_open {T : FloerTarget} {p_d q_d p_s q_s : FloerEnd T}
    {k : ℕ} {δ : ℝ}
    (m_d : FloerModelledDatum T p_d q_d k δ) (m_s : FloerModelledDatum T p_s q_s k δ)
    (Ω : Set PlaneCoord) (hΩ : IsOpen Ω) (c : PlaneCoord) (hc0 : c 0 = 0)
    (hH : ∀ y ∈ Ω, m_d.stage.path.H (y 1) = m_s.stage.path.H (y 1 + c 1))
    (hJ : ∀ y ∈ Ω, m_d.stage.path.J (y 1) = m_s.stage.path.J (y 1 + c 1))
    (hu : ∀ y ∈ Ω,
      m_d.stage.includeData.1.raw.liftMap y = m_s.stage.includeData.1.raw.liftMap (y + c))
    (C_d : FloerConnectionData m_d.stage.includeData.1.raw)
    (C_s : FloerConnectionData m_s.stage.includeData.1.raw)
    (ξ_d : FloerAlong m_d.stage.includeData.1.raw) (η_d : FloerForms m_d.stage.includeData.1.raw)
    (ξ_s : FloerAlong m_s.stage.includeData.1.raw) (η_s : FloerForms m_s.stage.includeData.1.raw)
    (hw_d : FloerWeakEquation C_d .trajectory ξ_d η_d)
    (hw_s : FloerWeakEquation C_s .trajectory ξ_s η_s)
    (hξ : ∀ᵐ y ∂volume.restrict Ω,
      (show T.E from ξ_d y) = (show T.E from ξ_s (y + c))) :
    ∀ᵐ y ∂volume.restrict Ω,
      (show PlaneCoord →L[ℝ] T.E from η_d y) =
        (show PlaneCoord →L[ℝ] T.E from η_s (y + c)) := by
  haveI := T.σ.manifold
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  have hball : ∀ z ∈ Ω, ∃ r > 0, closedBall z r ⊆ Ω ∧
      closedBall z r ⊆ m_d.stage.includeData.1.raw.liftMap ⁻¹'
        (m_d.stage.includeData.1.raw.localChart
          (m_d.stage.includeData.1.raw.liftMap z)).source := by
    intro z hz
    have h1 : IsOpen (m_d.stage.includeData.1.raw.liftMap ⁻¹'
        (m_d.stage.includeData.1.raw.localChart
          (m_d.stage.includeData.1.raw.liftMap z)).source) :=
      (isOpen_extChartAt_source (I := m_d.stage.includeData.1.raw.target.I)
        (m_d.stage.includeData.1.raw.liftMap z)).preimage (outward_cont m_d.stage.map true)
    have hz1 : z ∈ Ω ∩ m_d.stage.includeData.1.raw.liftMap ⁻¹'
        (m_d.stage.includeData.1.raw.localChart
          (m_d.stage.includeData.1.raw.liftMap z)).source :=
      ⟨hz, mem_extChartAt_source (I := m_d.stage.includeData.1.raw.target.I)
        (m_d.stage.includeData.1.raw.liftMap z)⟩
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ((hΩ.inter h1).mem_nhds hz1)
    exact ⟨r, hr, hsub.trans inter_subset_left, hsub.trans inter_subset_right⟩
  choose r hr0 hrΩ hrC using fun z : Ω => hball z.1 z.2
  have hcov : Ω ⊆ ⋃ z : Ω, ball z.1 (r z) := fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr0 ⟨z, hz⟩)⟩
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : Ω => ball z.1 (r z)) (fun _ => isOpen_ball)
  have hΩsub : Ω ⊆ ⋃ z ∈ S, ball z.1 (r z) := hcov.trans hScov.symm.subset
  have hnull : ∀ z ∈ S, volume (ball z.1 (r z) ∩
      {y | (show PlaneCoord →L[ℝ] T.E from η_d y) ≠
        (show PlaneCoord →L[ℝ] T.E from η_s (y + c))}) = 0 := by
    intro z _
    have h := shifted_ae_eq_ball m_d m_s Ω c hc0 hH hJ hu C_d C_s ξ_d η_d ξ_s η_s
      hw_d hw_s hξ (hrΩ z) (hrC z)
    rw [ae_iff, Measure.restrict_apply' isOpen_ball.measurableSet] at h
    simpa only [inter_comm] using h
  rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
  refine measure_mono_null
    (show {y | ¬ (show PlaneCoord →L[ℝ] T.E from η_d y) =
          (show PlaneCoord →L[ℝ] T.E from η_s (y + c))} ∩ Ω ⊆
        ⋃ z ∈ S, ball z.1 (r z) ∩ {y | (show PlaneCoord →L[ℝ] T.E from η_d y) ≠
          (show PlaneCoord →L[ℝ] T.E from η_s (y + c))} from ?_)
    ((measure_biUnion_null_iff hSc).2 hnull)
  rintro y ⟨hneq, hyΩ⟩
  obtain ⟨z, hzS, hyB⟩ := mem_iUnion₂.1 (hΩsub hyΩ)
  exact mem_iUnion₂.2 ⟨z, hzS, hyB, hneq⟩

/-! ### Main theorem -/

theorem proved : FloerGluingPreglueDefectOutside := by
  intro T p q r k δ m₁ m₂ _hmatch A C₁ C₂ x
  refine ⟨0, fun L d hd _hL L₃ e hstab => ?_⟩
  rcases hd with ⟨hshift, _hR1, _hR2, hHJ_pos, hHJ_neg, hu_pos, hu_neg, _hneck⟩
  set a₁ : Aux C₁.n := (x.1 : Aux C₁.n × m₁.W).1
  set w₁ : m₁.W := (x.1 : Aux C₁.n × m₁.W).2
  set a₂ : Aux C₂.n := (x.2 : Aux C₂.n × m₂.W).1
  set w₂ : m₂.W := (x.2 : Aux C₂.n × m₂.W).2
  have hker₁ : m₁.op w₁ + C₁.L a₁ = 0 := by
    have hx := x.1.property
    change stabilizedValue m₁.op C₁.L (a₁, w₁) = 0 at hx
    simpa [stabilizedValue, add_comm] using hx
  have hker₂ : m₂.op w₂ + C₂.L a₂ = 0 := by
    have hx := x.2.property
    change stabilizedValue m₂.op C₂.L (a₂, w₂) = 0 at hx
    simpa [stabilizedValue, add_comm] using hx
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
  obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep (C₁.L a₁)
  obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep (C₂.L a₂)
  have hη₁_op : m₁.tgt.rel (m₁.op w₁) ((-1 : ℝ) • η₁) := by
    have h1 : m₁.op w₁ = (-1 : ℝ) • C₁.L a₁ := by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left hker₁
    rw [h1]
    exact m₁.tgt.isRealization.rel_smul (-1) (C₁.L a₁) η₁ hη₁
  have hη₂_op : m₂.tgt.rel (m₂.op w₂) ((-1 : ℝ) • η₂) := by
    have h2 : m₂.op w₂ = (-1 : ℝ) • C₂.L a₂ := by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left hker₂
    rw [h2]
    exact m₂.tgt.isRealization.rel_smul (-1) (C₂.L a₂) η₂ hη₂
  obtain ⟨ξ₃, hξ₃, hξ₃_ae⟩ := d.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  obtain ⟨ηL, hηL, hηL_ae⟩ := hstab.2.2 a₁ a₂ η₁ η₂ hη₁ hη₂
  obtain ⟨ηD, hηD⟩ := d.glued.tgt.isRealization.exists_rep (d.glued.op (d.preglue (w₁, w₂)))
  let ηL' : FloerForms d.glued.stage.includeData.1.raw := ηL
  let η_raw : FloerForms d.glued.stage.includeData.1.raw := ηD + ηL'
  have hη_raw :
      d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η_raw := by
    have hval : stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x) =
        d.glued.op (d.preglue (w₁, w₂)) + L₃ (e.toLinearMap (a₁, a₂)) := by
      simp [stabilizedValue, FloerGluingDiagram.preglueKernel, a₁, w₁, a₂, w₂, add_comm]
    rw [hval]
    exact d.glued.tgt.isRealization.rel_add _ _ ηD ηL' hηD hηL
  have hm_g : RealizesFloerDerivativeOn d.glued.src d.glued.tgt d.glued.op := d.glued.models
  have hm_1 : RealizesFloerDerivativeOn m₁.src m₁.tgt m₁.op := m₁.models
  have hm_2 : RealizesFloerDerivativeOn m₂.src m₂.tgt m₂.op := m₂.models
  obtain ⟨C_g⟩ := hm_g.1
  obtain ⟨C_m₁⟩ := hm_1.1
  obtain ⟨C_m₂⟩ := hm_2.1
  have hw_g : FloerWeakEquation C_g .trajectory ξ₃ ηD := hm_g.weak C_g hξ₃ hηD
  have hw₁ : FloerWeakEquation C_m₁ .trajectory ξ₁ ((-1 : ℝ) • η₁) :=
    hm_1.weak C_m₁ hξ₁ hη₁_op
  have hw₂ : FloerWeakEquation C_m₂ .trajectory ξ₂ ((-1 : ℝ) • η₂) :=
    hm_2.weak C_m₂ hξ₂ hη₂_op
  have hshift0 : d.shift 0 = 0 := by rw [hshift]; rfl
  have hshift1 : d.shift 1 = -L := by rw [hshift]; rfl
  have h1cont : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let Ωpos : Set PlaneCoord := {y : PlaneCoord | 2 < y 1}
  let Ωneg : Set PlaneCoord := {y : PlaneCoord | y 1 < -2}
  have hΩpos : IsOpen Ωpos := isOpen_lt continuous_const h1cont
  have hΩneg : IsOpen Ωneg := isOpen_lt h1cont continuous_const
  have hpos_ae : ∀ᵐ y ∂volume.restrict Ωpos,
      (show PlaneCoord →L[ℝ] T.E from ηD y) =
        (show PlaneCoord →L[ℝ] T.E from ((-1 : ℝ) • η₁) (y + d.shift)) := by
    refine shifted_ae_eq_open d.glued m₁ Ωpos hΩpos d.shift hshift0
      (fun y hy => by
        rw [hshift1, ← sub_eq_add_neg]
        exact (hHJ_pos (y 1) (by linarith [show 2 < y 1 from hy])).1)
      (fun y hy => by
        rw [hshift1, ← sub_eq_add_neg]
        exact (hHJ_pos (y 1) (by linarith [show 2 < y 1 from hy])).2)
      (fun y hy => by
        have hy1 : 1 ≤ y 1 := by linarith [show 2 < y 1 from hy]
        have hlift : d.glued.stage.includeData.1.raw.liftMap y =
            d.glued.stage.map.u ((y 0 : FloerTime), y 1) := rfl
        have hlift1 : m₁.stage.includeData.1.raw.liftMap (y + d.shift) =
            m₁.stage.map.u ((((y + d.shift) 0 : ℝ) : FloerTime), (y + d.shift) 1) := rfl
        rw [hlift, hlift1]
        have h0 : (y + d.shift) 0 = y 0 := by simp [hshift0]
        have h1 : (y + d.shift) 1 = y 1 - L := by simp [hshift1, sub_eq_add_neg]
        rw [h0, h1]
        exact hu_pos (y 0 : FloerTime) (y 1) hy1)
      C_g C_m₁ ξ₃ ηD ξ₁ ((-1 : ℝ) • η₁) hw_g hw₁ ?_
    filter_upwards [ae_restrict_of_ae hξ₃_ae, ae_restrict_mem hΩpos.measurableSet] with y hy hyΩ
    have hc1 : floerCut (y 1) = 1 := floerCut_one_of_two_le (le_of_lt hyΩ)
    have hc2 : floerCut (-(y 1)) = 0 := floerCut_zero_of_le_one (by linarith [show 2 < y 1 from hyΩ])
    simpa [hc1, hc2] using hy
  have hneg_ae : ∀ᵐ y ∂volume.restrict Ωneg,
      (show PlaneCoord →L[ℝ] T.E from ηD y) =
        (show PlaneCoord →L[ℝ] T.E from ((-1 : ℝ) • η₂) (y + (-d.shift))) := by
    refine shifted_ae_eq_open d.glued m₂ Ωneg hΩneg (-d.shift) (by simp [hshift0])
      (fun y hy => by
        have hns1 : (-d.shift) 1 = L := by simp [hshift1]
        rw [hns1]
        exact (hHJ_neg (y 1) (by linarith [show y 1 < -2 from hy])).1)
      (fun y hy => by
        have hns1 : (-d.shift) 1 = L := by simp [hshift1]
        rw [hns1]
        exact (hHJ_neg (y 1) (by linarith [show y 1 < -2 from hy])).2)
      (fun y hy => by
        have hy1 : y 1 ≤ -1 := by linarith [show y 1 < -2 from hy]
        have hlift : d.glued.stage.includeData.1.raw.liftMap y =
            d.glued.stage.map.u ((y 0 : FloerTime), y 1) := rfl
        have hlift2 : m₂.stage.includeData.1.raw.liftMap (y + (-d.shift)) =
            m₂.stage.map.u ((((y + (-d.shift)) 0 : ℝ) : FloerTime), (y + (-d.shift)) 1) := rfl
        rw [hlift, hlift2]
        have h0 : (y + (-d.shift)) 0 = y 0 := by simp [hshift0]
        have h1 : (y + (-d.shift)) 1 = y 1 + L := by simp [hshift1]
        rw [h0, h1]
        exact hu_neg (y 0 : FloerTime) (y 1) hy1)
      C_g C_m₂ ξ₃ ηD ξ₂ ((-1 : ℝ) • η₂) hw_g hw₂ ?_
    filter_upwards [ae_restrict_of_ae hξ₃_ae, ae_restrict_mem hΩneg.measurableSet] with y hy hyΩ
    have hc1 : floerCut (y 1) = 0 := floerCut_zero_of_le_one (by linarith [show y 1 < -2 from hyΩ])
    have hc2 : floerCut (-(y 1)) = 1 :=
      floerCut_one_of_two_le (by linarith [show y 1 < -2 from hyΩ])
    have hsub : y + (-d.shift) = y - d.shift := by abel
    rw [hsub]
    simpa [hc1, hc2] using hy
  have hpos_zero : ∀ᵐ y : PlaneCoord, 2 < y 1 →
      (show PlaneCoord →L[ℝ] T.E from η_raw y) = 0 := by
    rw [ae_restrict_iff' hΩpos.measurableSet] at hpos_ae
    filter_upwards [hpos_ae, hηL_ae] with y hyD hyL hyΩ
    have hc1 : floerCut (y 1) = 1 := floerCut_one_of_two_le (le_of_lt hyΩ)
    have hc2 : floerCut (-(y 1)) = 0 := floerCut_zero_of_le_one (by linarith)
    have hL' : ηL y = η₁ (y + d.shift) := by simpa [hc1, hc2] using hyL
    have hD' : (show PlaneCoord →L[ℝ] T.E from ηD y) = -(η₁ (y + d.shift)) := by
      simpa using hyD hyΩ
    have hsum : (show PlaneCoord →L[ℝ] T.E from ηD y) + ηL y = 0 := by
      rw [hD', hL', neg_add_cancel]
    exact hsum
  have hneg_zero : ∀ᵐ y : PlaneCoord, y 1 < -2 →
      (show PlaneCoord →L[ℝ] T.E from η_raw y) = 0 := by
    rw [ae_restrict_iff' hΩneg.measurableSet] at hneg_ae
    filter_upwards [hneg_ae, hηL_ae] with y hyD hyL hyΩ
    have hc1 : floerCut (y 1) = 0 := floerCut_zero_of_le_one (by linarith)
    have hc2 : floerCut (-(y 1)) = 1 := floerCut_one_of_two_le (by linarith)
    have hL' : ηL y = η₂ (y - d.shift) := by simpa [hc1, hc2] using hyL
    have hsub : y + (-d.shift) = y - d.shift := by abel
    have hD' : (show PlaneCoord →L[ℝ] T.E from ηD y) = -(η₂ (y - d.shift)) := by
      have h := hyD hyΩ
      rw [hsub] at h
      simpa using h
    have hsum : (show PlaneCoord →L[ℝ] T.E from ηD y) + ηL y = 0 := by
      rw [hD', hL', neg_add_cancel]
    exact hsum
  let η : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => if 2 < |y 1| then 0 else η_raw y
  have hae : AEEqOnPlane η_raw η := by
    filter_upwards [hpos_zero, hneg_zero] with y hp hn
    by_cases hgt : 2 < |y 1|
    · simp only [η, if_pos hgt]
      rcases lt_abs.mp hgt with h1 | h2
      · exact hp h1
      · exact hn (by linarith)
    · simp only [η, if_neg hgt]
  exact ⟨η, targetModel_rel_of_ae d.glued.tgt hη_raw hae, fun y hy => if_pos hy⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectOutside

end

import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Geom
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Reps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Core
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Jets

/-!
# Tube-Coordinate Linearized Floer Operator Difference (`StabHom.RightInvTubeOp`)

Expresses the axial component `Dlog A (y 0) (u y) (η y (planeDir 1))` of a weak solution
`FloerWeakEquation C .trajectory ξ η` in tube coordinates as a smooth linear multiplier
`tubeOpCoeff (y 0, pack3 v ∂₀v ∂₁v) (pack3 X ∂₀X ∂₁X)` when `(H, J)` agrees with a fixed
autonomous reference slice `s_ref`.

Using `FloerLocalMultiplierContinuity` at the zero jet `f₁ = 0` and translation invariance
along the `s`-axis, proves `exists_tubeOp_ball_bound`: for any `τ ∈ ℝ` and `ε > 0`, there exist
`r_τ > 0` and `η_τ > 0` (independent of `s₀`) such that whenever two maps `u_a, u_b` lie in the
tube on `ball !₂[τ, s₀] (r_τ / 2)` with `W^{k,2}` tube-coordinate norm `≤ η_τ`, the `W^{k-1,2}`
norm of `Dlog (η_b(∂_s)) - Dlog (η_a(∂_s))` on `ball !₂[τ, s₀] (r_τ / 8)` is bounded by
`ε * ‖X‖_{W^{k,2}(ball !₂[τ, s₀] (r_τ / 4))}`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeOp

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
  (leftCLM rightCLM leftCLM_append rightCLM_append sobolev_append continuousOn_append
   contDiffOn_fieldAt isOpen_field_domain)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex Dexp Dlog Dlog_Dexp Dexp_Dlog eS ex isOpen_eS ex_smooth De De_smooth Dexp_eq
   lS lx isOpen_lS lx_smooth Dl Dl_smooth Dlog_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (sob_add sob_sub sob_res enorm_res enorm_real enorm_ne enorm_add relCompact_ball)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
  (sob_contDiffOn weak_fderiv sob_fderiv sob_shift two_exp2)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (chartJ_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
  (weak_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

/-! ### 1. Three-block packing of `Fin n → ℝ` -/

section Pack3

abbrev TripleDim (n : ℕ) : ℕ := n + (n + n)

def blk0 (n : ℕ) : (Fin (TripleDim n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  leftCLM n (n + n)

def blk1 (n : ℕ) : (Fin (TripleDim n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (leftCLM n n).comp (rightCLM n (n + n))

def blk2 (n : ℕ) : (Fin (TripleDim n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (rightCLM n n).comp (rightCLM n (n + n))

def pack3 {n : ℕ} (a b c : Fin n → ℝ) : Fin (TripleDim n) → ℝ :=
  Fin.append a (Fin.append b c)

theorem blk0_pack3 {n : ℕ} (a b c : Fin n → ℝ) : blk0 n (pack3 a b c) = a :=
  leftCLM_append a (Fin.append b c)

theorem blk1_pack3 {n : ℕ} (a b c : Fin n → ℝ) : blk1 n (pack3 a b c) = b := by
  simp only [blk1, pack3, ContinuousLinearMap.comp_apply, rightCLM_append, leftCLM_append]

theorem blk2_pack3 {n : ℕ} (a b c : Fin n → ℝ) : blk2 n (pack3 a b c) = c := by
  simp only [blk2, pack3, ContinuousLinearMap.comp_apply, rightCLM_append]

theorem pack3_zero (n : ℕ) : pack3 (0 : Fin n → ℝ) 0 0 = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [pack3, Fin.append_left]; rfl
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [pack3, Fin.append_right, Fin.append_left]; rfl
    · rw [pack3, Fin.append_right, Fin.append_right]; rfl

theorem sobolev_pack3 {U : Set PlaneCoord} {k n : ℕ}
    {a b c : PlaneCoord → Fin n → ℝ}
    (ha : ∀ i, IsChartSobolev U k 2 (fun y => a y i))
    (hb : ∀ i, IsChartSobolev U k 2 (fun y => b y i))
    (hc : ∀ i, IsChartSobolev U k 2 (fun y => c y i)) :
    ∀ i, IsChartSobolev U k 2 (fun y => pack3 (a y) (b y) (c y) i) :=
  sobolev_append ha (sobolev_append hb hc)

theorem continuousOn_pack3 {s : Set PlaneCoord} {n : ℕ}
    {a b c : PlaneCoord → Fin n → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s) :
    ContinuousOn (fun y => pack3 (a y) (b y) (c y)) s :=
  continuousOn_append ha (continuousOn_append hb hc)

theorem sum_pack3_enorm {U : Set PlaneCoord} {k n : ℕ}
    (a b c : PlaneCoord → Fin n → ℝ) :
    (∑ i : Fin (TripleDim n), chartSobolevENorm U k 2 (fun y => pack3 (a y) (b y) (c y) i)) =
      (∑ i : Fin n, chartSobolevENorm U k 2 (fun y => a y i)) +
      (∑ i : Fin n, chartSobolevENorm U k 2 (fun y => b y i)) +
      (∑ i : Fin n, chartSobolevENorm U k 2 (fun y => c y i)) := by
  unfold TripleDim pack3
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∀ i : Fin n, (fun y => Fin.append (a y) (Fin.append (b y) (c y)) (Fin.castAdd (n + n) i)) =
      fun y => a y i := fun i => funext fun y => Fin.append_left _ _ i
  have h2 : ∀ i : Fin n, (fun y => Fin.append (a y) (Fin.append (b y) (c y))
      (Fin.natAdd n (Fin.castAdd n i))) = fun y => b y i := fun i => funext fun y => by
    rw [Fin.append_right, Fin.append_left]
  have h3 : ∀ i : Fin n, (fun y => Fin.append (a y) (Fin.append (b y) (c y))
      (Fin.natAdd n (Fin.natAdd n i))) = fun y => c y i := fun i => funext fun y => by
    rw [Fin.append_right, Fin.append_right]
  simp_rw [h1, h2, h3]
  ring

end Pack3

/-! ### 2. Smoothness of the fixed-slice connection and Hamiltonian field -/

section FixedSliceSmooth

variable (F : FloerCylinderInput) (C : FloerConnectionData F) (s_ref : ℝ) (a : F.target.M)

private lemma contDiffOn_complexAt_fixed :
    ContDiffOn ℝ ∞ (fun y : F.target.E => F.complexAt s_ref a y) (F.localChart a).target := by
  have h1 := (chartJ_smooth F.path a).comp ((contDiffOn_const (c := s_ref)).prod contDiffOn_id)
      (fun _ hy => ⟨mem_univ _, hy⟩)
  refine h1.congr fun y hy => ?_
  have hr : (extChartAt F.target.I a) ((extChartAt F.target.I a).symm y) = y :=
    (extChartAt F.target.I a).right_inv hy
  simp only [Function.comp_def, id_eq, FloerCylinderInput.complexAt, FloerCylinderInput.localChart,
    FloerCylinderInput.toCoords, FloerCylinderInput.fromCoords,
    FloerTarget.toCoords, FloerTarget.fromCoords, floerChartJ]
  rw [hr]

private lemma contDiffOn_lc_fixed :
    ContDiffOn ℝ ∞ (fun y : F.target.E => C.lc s_ref a y) (F.localChart a).target :=
  (C.smooth a).comp ((contDiffOn_const (c := s_ref)).prod contDiffOn_id)
    (fun _ hy => ⟨mem_univ _, hy⟩)

private lemma contDiffOn_corrected_fixed :
    ContDiffOn ℝ ∞ (fun y : F.target.E => C.corrected s_ref a y) (F.localChart a).target := by
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  have hO : IsOpen (F.localChart a).target := isOpen_extChartAt_target a
  have hJ := contDiffOn_complexAt_fixed F s_ref a
  have hdJ : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (F.complexAt s_ref a) y) (F.localChart a).target :=
    hJ.fderiv_of_isOpen hO (by exact_mod_cast le_top)
  have hlc := contDiffOn_lc_fixed F C s_ref a
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  have heq : (fun y => C.corrected s_ref a y v w) = fun y =>
      (1 / 2 : ℝ) • (C.lc s_ref a y v w - F.complexAt s_ref a y
        (fderiv ℝ (F.complexAt s_ref a) y v w + C.lc s_ref a y v (F.complexAt s_ref a y w))) :=
    funext fun y => C.corrected_apply s_ref a y v w
  rw [heq]
  have h1 : ContDiffOn ℝ ∞ (fun y => C.lc s_ref a y v w) (F.localChart a).target :=
    (hlc.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (F.complexAt s_ref a) y v w) (F.localChart a).target :=
    (hdJ.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h3 : ContDiffOn ℝ ∞ (fun y => F.complexAt s_ref a y w) (F.localChart a).target :=
    hJ.clm_apply contDiffOn_const
  have h4 : ContDiffOn ℝ ∞ (fun y => C.lc s_ref a y v (F.complexAt s_ref a y w))
      (F.localChart a).target :=
    (hlc.clm_apply contDiffOn_const).clm_apply h3
  have h5 : ContDiffOn ℝ ∞ (fun y => F.complexAt s_ref a y
      (fderiv ℝ (F.complexAt s_ref a) y v w + C.lc s_ref a y v (F.complexAt s_ref a y w)))
      (F.localChart a).target :=
    hJ.clm_apply (h2.add h4)
  exact contDiffOn_const.smul (h1.sub h5)

private lemma contDiffOn_fieldAt_fixed :
    ContDiffOn ℝ ∞ (fun q : ℝ × F.target.E => F.fieldAt (q.1, s_ref) a q.2)
      (univ ×ˢ (F.localChart a).target) := by
  have h := contDiffOn_fieldAt F a
  exact h.comp ((contDiffOn_fst.prod contDiffOn_const).prod contDiffOn_snd)
    (fun q hq => ⟨mem_univ _, hq.2⟩)

private lemma contDiffOn_fderiv_fieldAt_fixed :
    ContDiffOn ℝ ∞ (fun q : ℝ × F.target.E => fderiv ℝ (F.fieldAt (q.1, s_ref) a) q.2)
      (univ ×ˢ (F.localChart a).target) := by
  have hO : IsOpen (univ ×ˢ (F.localChart a).target : Set (ℝ × F.target.E)) :=
    isOpen_univ.prod (isOpen_extChartAt_target a)
  have hf := contDiffOn_fieldAt_fixed F s_ref a
  have hfd : ContDiffOn ℝ ∞ (fun q : ℝ × F.target.E =>
      (fderiv ℝ (fun p : ℝ × F.target.E => F.fieldAt (p.1, s_ref) a p.2) q).comp
        (ContinuousLinearMap.inr ℝ ℝ F.target.E)) (univ ×ˢ (F.localChart a).target) :=
    (hf.fderiv_of_isOpen hO (by exact_mod_cast le_top)).clm_comp contDiffOn_const
  refine hfd.congr fun q hq => ?_
  have hd : DifferentiableAt ℝ (fun p : ℝ × F.target.E => F.fieldAt (p.1, s_ref) a p.2) q :=
    (hf.contDiffAt (hO.mem_nhds hq)).differentiableAt (by exact_mod_cast le_top)
  exact (hd.hasFDerivAt.comp q.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) q.1 q.2)).fderiv

end FixedSliceSmooth

/-! ### 3. The tube-coordinate linearized Floer operator multiplier -/

section TubeOpCoeff

/-- Open domain of `tubeOpCoeff`: points `(t, pack3 v dv0 dv1)` with `(t, v) ∈ eS A a`. -/
def tubeOpDom {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q) (a : T.M) :
    Set (ℝ × (Fin (TripleDim A.n) → ℝ)) :=
  {p | (p.1, blk0 A.n p.2) ∈ eS A a}

theorem isOpen_tubeOpDom {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q) (a : T.M) :
    IsOpen (tubeOpDom A a) :=
  (isOpen_eS A a).preimage (continuous_fst.prod_mk ((blk0 A.n).continuous.comp continuous_snd))

variable (F_ref : FloerCylinderInput) (C_ref : FloerConnectionData F_ref) (s_ref : ℝ)
  {q : FloerEnd F_ref.target} (A : FloerTube q) (a : F_ref.target.M)

/-- Smooth multiplier representing `Dlog A t (Ex A t v) (η(∂_s))` as a linear map of
`pack3 X ∂₀X ∂₁X`, parameterized by `(t, pack3 v ∂₀v ∂₁v)`. -/
def tubeOpCoeff (p : ℝ × (Fin (TripleDim A.n) → ℝ)) :
    (Fin (TripleDim A.n) → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  let t : ℝ := p.1
  let v : Fin A.n → ℝ := blk0 A.n p.2
  let dv0 : Fin A.n → ℝ := blk1 A.n p.2
  let dv1 : Fin A.n → ℝ := blk2 A.n p.2
  let x : F_ref.target.E := ex A a (t, v)
  let u0 : F_ref.target.E := fderiv ℝ (ex A a) (t, v) (1, dv0)
  let u1 : F_ref.target.E := fderiv ℝ (ex A a) (t, v) (0, dv1)
  let J : F_ref.target.E →L[ℝ] F_ref.target.E := F_ref.complexAt s_ref a x
  let A_c : F_ref.target.E →L[ℝ] F_ref.target.E →L[ℝ] F_ref.target.E := C_ref.corrected s_ref a x
  let X_f : F_ref.target.E := F_ref.fieldAt (t, s_ref) a x
  let dX_f : F_ref.target.E →L[ℝ] F_ref.target.E := fderiv ℝ (F_ref.fieldAt (t, s_ref) a) x
  let L_ξ : (Fin (TripleDim A.n) → ℝ) →L[ℝ] F_ref.target.E := (De A a (t, v)).comp (blk0 A.n)
  let L_dξ0 : (Fin (TripleDim A.n) → ℝ) →L[ℝ] F_ref.target.E :=
    ((fderiv ℝ (De A a) (t, v) (1, dv0)).comp (blk0 A.n)) + ((De A a (t, v)).comp (blk1 A.n))
  let L_dξ1 : (Fin (TripleDim A.n) → ℝ) →L[ℝ] F_ref.target.E :=
    ((fderiv ℝ (De A a) (t, v) (0, dv1)).comp (blk0 A.n)) + ((De A a (t, v)).comp (blk2 A.n))
  let L01 : (Fin (TripleDim A.n) → ℝ) →L[ℝ] F_ref.target.E :=
    L_dξ1 + (A_c.flip u1).comp L_ξ
  let L10 : (Fin (TripleDim A.n) → ℝ) →L[ℝ] F_ref.target.E :=
    (L_dξ0 - dX_f.comp L_ξ) + (A_c.flip (u0 - X_f)).comp L_ξ
  (1 / 2 : ℝ) • ((Dl A a (t, x)).comp (L01 + J.comp L10))

theorem contDiffOn_tubeOpCoeff :
    ContDiffOn ℝ ∞ (tubeOpCoeff F_ref C_ref s_ref A a) (tubeOpDom A a) := by
  haveI : FiniteDimensional ℝ F_ref.target.E := F_ref.target.σ.finite
  set W := tubeOpDom A a with hW
  have htv : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) => (p.1, blk0 A.n p.2)) W :=
    contDiffOn_fst.prod ((blk0 A.n).contDiff.comp contDiff_snd).contDiffOn
  have htv_maps : MapsTo (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) => (p.1, blk0 A.n p.2)) W
      (eS A a) := fun _ hp => hp
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      ex A a (p.1, blk0 A.n p.2)) W :=
    (ex_smooth A a).comp htv htv_maps
  have hx_tgt : ∀ p ∈ W, ex A a (p.1, blk0 A.n p.2) ∈ (F_ref.localChart a).target := fun p hp =>
    (extChartAt F_ref.target.I a).map_source hp.2
  have htx_lS : MapsTo (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      (p.1, ex A a (p.1, blk0 A.n p.2))) W (lS A a) := by
    intro p hp
    refine ⟨hx_tgt p hp, ?_⟩
    show (extChartAt F_ref.target.I a).symm (ex A a (p.1, blk0 A.n p.2)) ∈ A.image (p.1 : FloerTime)
    unfold ex
    rw [(extChartAt F_ref.target.I a).left_inv hp.2]
    exact (A.log_exp (p.1 : FloerTime) (blk0 A.n p.2) hp.1).1
  have hDl : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      Dl A a (p.1, ex A a (p.1, blk0 A.n p.2))) W :=
    (Dl_smooth A a).comp (contDiffOn_fst.prod hx) htx_lS
  have hDe : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      De A a (p.1, blk0 A.n p.2)) W :=
    (De_smooth A a).comp htv htv_maps
  have hdex : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      fderiv ℝ (ex A a) (p.1, blk0 A.n p.2)) W :=
    ((ex_smooth A a).fderiv_of_isOpen (isOpen_eS A a) (by exact_mod_cast le_top)).comp htv htv_maps
  have hdDe : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      fderiv ℝ (De A a) (p.1, blk0 A.n p.2)) W :=
    ((De_smooth A a).fderiv_of_isOpen (isOpen_eS A a) (by exact_mod_cast le_top)).comp htv htv_maps
  have hdv0 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      ((1 : ℝ), blk1 A.n p.2)) W :=
    contDiffOn_const.prod ((blk1 A.n).contDiff.comp contDiff_snd).contDiffOn
  have hdv1 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      ((0 : ℝ), blk2 A.n p.2)) W :=
    contDiffOn_const.prod ((blk2 A.n).contDiff.comp contDiff_snd).contDiffOn
  have hu0 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      fderiv ℝ (ex A a) (p.1, blk0 A.n p.2) (1, blk1 A.n p.2)) W :=
    hdex.clm_apply hdv0
  have hu1 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      fderiv ℝ (ex A a) (p.1, blk0 A.n p.2) (0, blk2 A.n p.2)) W :=
    hdex.clm_apply hdv1
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      F_ref.complexAt s_ref a (ex A a (p.1, blk0 A.n p.2))) W :=
    (contDiffOn_complexAt_fixed F_ref s_ref a).comp hx hx_tgt
  have hAc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      C_ref.corrected s_ref a (ex A a (p.1, blk0 A.n p.2))) W :=
    (contDiffOn_corrected_fixed F_ref C_ref s_ref a).comp hx hx_tgt
  have hXf : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      F_ref.fieldAt (p.1, s_ref) a (ex A a (p.1, blk0 A.n p.2))) W :=
    (contDiffOn_fieldAt_fixed F_ref s_ref a).comp (contDiffOn_fst.prod hx)
      (fun p hp => ⟨mem_univ _, hx_tgt p hp⟩)
  have hdXf : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      fderiv ℝ (F_ref.fieldAt (p.1, s_ref) a) (ex A a (p.1, blk0 A.n p.2))) W :=
    (contDiffOn_fderiv_fieldAt_fixed F_ref s_ref a).comp (contDiffOn_fst.prod hx)
      (fun p hp => ⟨mem_univ _, hx_tgt p hp⟩)
  have hLξ : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      (De A a (p.1, blk0 A.n p.2)).comp (blk0 A.n)) W :=
    hDe.clm_comp contDiffOn_const
  have hLdξ0 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      ((fderiv ℝ (De A a) (p.1, blk0 A.n p.2) (1, blk1 A.n p.2)).comp (blk0 A.n)) +
      ((De A a (p.1, blk0 A.n p.2)).comp (blk1 A.n))) W :=
    ((hdDe.clm_apply hdv0).clm_comp contDiffOn_const).add (hDe.clm_comp contDiffOn_const)
  have hLdξ1 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      ((fderiv ℝ (De A a) (p.1, blk0 A.n p.2) (0, blk2 A.n p.2)).comp (blk0 A.n)) +
      ((De A a (p.1, blk0 A.n p.2)).comp (blk2 A.n))) W :=
    ((hdDe.clm_apply hdv1).clm_comp contDiffOn_const).add (hDe.clm_comp contDiffOn_const)
  have hflip : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      (C_ref.corrected s_ref a (ex A a (p.1, blk0 A.n p.2))).flip) W :=
    contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w =>
      (hAc.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hL01 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      (((fderiv ℝ (De A a) (p.1, blk0 A.n p.2) (0, blk2 A.n p.2)).comp (blk0 A.n)) +
        ((De A a (p.1, blk0 A.n p.2)).comp (blk2 A.n))) +
      ((C_ref.corrected s_ref a (ex A a (p.1, blk0 A.n p.2))).flip
        (fderiv ℝ (ex A a) (p.1, blk0 A.n p.2) (0, blk2 A.n p.2))).comp
        ((De A a (p.1, blk0 A.n p.2)).comp (blk0 A.n))) W :=
    hLdξ1.add ((hflip.clm_apply hu1).clm_comp hLξ)
  have hL10 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (TripleDim A.n) → ℝ) =>
      ((((fderiv ℝ (De A a) (p.1, blk0 A.n p.2) (1, blk1 A.n p.2)).comp (blk0 A.n)) +
          ((De A a (p.1, blk0 A.n p.2)).comp (blk1 A.n))) -
        (fderiv ℝ (F_ref.fieldAt (p.1, s_ref) a) (ex A a (p.1, blk0 A.n p.2))).comp
          ((De A a (p.1, blk0 A.n p.2)).comp (blk0 A.n))) +
      ((C_ref.corrected s_ref a (ex A a (p.1, blk0 A.n p.2))).flip
        (fderiv ℝ (ex A a) (p.1, blk0 A.n p.2) (1, blk1 A.n p.2) -
          F_ref.fieldAt (p.1, s_ref) a (ex A a (p.1, blk0 A.n p.2)))).comp
        ((De A a (p.1, blk0 A.n p.2)).comp (blk0 A.n))) W :=
    (hLdξ0.sub (hdXf.clm_comp hLξ)).add ((hflip.clm_apply (hu0.sub hXf)).clm_comp hLξ)
  exact contDiffOn_const.smul (hDl.clm_comp (hL01.add (hJ.clm_comp hL10)))

end TubeOpCoeff

/-! ### 4. Pointwise a.e. identification with `FloerWeakEquation` -/

section Identify

private lemma corrected_eq_of_J_same {T : FloerTarget}
    {p₁ q₁ p₂ q₂ : FloerEnd T} {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
    {path₁ : FloerCylinderPath T p₁ q₁} {map₁ : FloerCylinderMap T p₁ q₁}
    {small₁ : path₁.admissible k₁ δ₁}
    {path₂ : FloerCylinderPath T p₂ q₂} {map₂ : FloerCylinderMap T p₂ q₂}
    {small₂ : path₂.admissible k₂ δ₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, path₁, map₁, k₁, δ₁, small₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, path₂, map₂, k₂, δ₂, small₂⟩)
    {s₁ s₂ : ℝ} (hJ : path₁.J s₁ = path₂.J s₂) (a : T.M) {y : T.E}
    (hy : y ∈ (extChartAt T.I a).target) :
    C₁.corrected s₁ a y = C₂.corrected s₂ a y := by
  let F₁ : FloerCylinderInput := ⟨T, p₁, q₁, path₁, map₁, k₁, δ₁, small₁⟩
  let F₂ : FloerCylinderInput := ⟨T, p₂, q₂, path₂, map₂, k₂, δ₂, small₂⟩
  have hm : F₁.metricAt s₁ a = F₂.metricAt s₂ a := by
    funext z v w
    simp only [FloerCylinderInput.metricAt, FloerCylinderInput.floerMetric, F₁, F₂, hJ]
    rfl
  have hl : C₁.lc s₁ a y = C₂.lc s₂ a y := by
    ext u v
    refine Connection.connection_unique F₁
      (Connection.gAt F₁ s₁ a y)
      (Connection.gAt_symm F₁ s₁ a hy)
      (fun _ hv => Connection.gAt_pos F₁ s₁ a hy hv)
      (fun u v => C₁.lc s₁ a y u v) (fun u v => C₂.lc s₂ a y u v)
      (C₁.symmetric s₁ a y hy) (C₂.symmetric s₂ a y hy) (fun u p' q' => ?_) u v
    simp only [← Connection.metricAt_eq F₁ s₁ a hy]
    rw [← C₁.metric s₁ a y hy, hm, ← C₂.metric s₂ a y hy]
  have hcx : F₁.complexAt s₁ a = F₂.complexAt s₂ a := by
    funext z; simp only [FloerCylinderInput.complexAt, F₁, F₂, hJ]; rfl
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h0 := FloerConnectionData.corrected_apply C₁ s₁ a y v w
  have h1 := FloerConnectionData.corrected_apply C₂ s₂ a y v w
  exact h0.trans ((by rw [hcx, hl] : _ = _).trans h1.symm)

private lemma toCoords_Dexp_eq {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q) (a : T.M)
    {t : ℝ} {v : Fin A.n → ℝ} (hv : (t, v) ∈ eS A a) (w : Fin A.n → ℝ) :
    T.toCoords a (Ex A t v) (Dexp A t v w) = De A a (t, v) w := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  letI := T.σ.manifold
  have ht : ex A a (t, v) ∈ (extChartAt T.I a).target := (extChartAt T.I a).map_source hv.2
  rw [Dexp_eq A a hv w]
  have hleft : (extChartAt T.I a).symm (ex A a (t, v)) = Ex A t v :=
    (extChartAt T.I a).left_inv hv.2
  have hcomp : mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I a) ((extChartAt T.I a).symm (ex A a (t, v)))
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm (ex A a (t, v)) (De A a (t, v) w)) =
      De A a (t, v) w := by
    have hd1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I a)
        ((extChartAt T.I a).symm (ex A a (t, v))) := by
      rw [hleft]
      exact (contMDiffAt_extChartAt' (I := T.I) (n := ∞)
        (by simpa [extChartAt_source] using hv.2)).mdifferentiableAt
        (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
    have hd2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm (ex A a (t, v)) :=
      ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) a).contMDiffAt
        ((isOpen_extChartAt_target a).mem_nhds ht)).mdifferentiableAt
        (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
    have hc := hd1.hasMFDerivAt.comp (ex A a (t, v)) hd2.hasMFDerivAt
    have hev : (extChartAt T.I a ∘ (extChartAt T.I a).symm) =ᶠ[𝓝 (ex A a (t, v))] id := by
      filter_upwards [(isOpen_extChartAt_target a).mem_nhds ht] with z hz
      exact (extChartAt T.I a).right_inv hz
    have hid := (hc.congr_of_eventuallyEq hev.symm).mfderiv.symm.trans
      (mfderiv_id (I := 𝓘(ℝ, T.E)) (x := ex A a (t, v)))
    exact DFunLike.congr_fun hid (De A a (t, v) w)
  rw [hleft] at hcomp
  exact hcomp

/-- On an open ball `B` where `u = A.exp (y 0) (v y)` lies in `eS A a`, `(H, J)` agrees with
the reference slice `s_ref`, and `v, X` are `C^2`, any weak solution `FloerWeakEquation`
satisfies `Dlog A (y 0) (u y) (η y (planeDir 1)) = tubeOpCoeff ...` a.e. on `B`. -/
theorem tubeOpCoeff_ae_eq {T : FloerTarget}
    {p_r q_r p_a q_a : FloerEnd T} {k_r k_a : ℕ} {δ_r δ_a : ℝ}
    {path_r : FloerCylinderPath T p_r q_r} {map_r : FloerCylinderMap T p_r q_r}
    {small_r : path_r.admissible k_r δ_r}
    {path_a : FloerCylinderPath T p_a q_a} {map_a : FloerCylinderMap T p_a q_a}
    {small_a : path_a.admissible k_a δ_a}
    (C_r : FloerConnectionData ⟨T, p_r, q_r, path_r, map_r, k_r, δ_r, small_r⟩)
    (C_a : FloerConnectionData ⟨T, p_a, q_a, path_a, map_a, k_a, δ_a, small_a⟩)
    (s_ref : ℝ) {q : FloerEnd T} (A : FloerTube q) (a : T.M)
    {z₀ : PlaneCoord} {r : ℝ}
    (hH : ∀ y ∈ ball z₀ r, path_a.H (y 1) = path_r.H s_ref)
    (hJ : ∀ y ∈ ball z₀ r, path_a.J (y 1) = path_r.J s_ref)
    {v : PlaneCoord → Fin A.n → ℝ}
    (hv_cl : ∀ y ∈ closure (ball z₀ r), (y 0, v y) ∈ eS A a ∧
      (FloerCylinderInput.mk T p_a q_a path_a map_a k_a δ_a small_a).liftMap y = Ex A (y 0) (v y))
    (hv_C2 : ContDiffOn ℝ 2 v (ball z₀ r))
    {X : PlaneCoord → Fin A.n → ℝ}
    (hX_C2 : ContDiffOn ℝ 2 X (ball z₀ r))
    {ξ : FloerAlong ⟨T, p_a, q_a, path_a, map_a, k_a, δ_a, small_a⟩}
    {η : FloerForms ⟨T, p_a, q_a, path_a, map_a, k_a, δ_a, small_a⟩}
    (hw : FloerWeakEquation C_a .trajectory ξ η)
    (hξ : ∀ᵐ y ∂volume.restrict (ball z₀ r),
      Dlog A (y 0) ((FloerCylinderInput.mk T p_a q_a path_a map_a k_a δ_a small_a).liftMap y)
        (ξ y) = X y) :
    ∀ᵐ y ∂volume.restrict (ball z₀ r),
      Dlog A (y 0) ((FloerCylinderInput.mk T p_a q_a path_a map_a k_a δ_a small_a).liftMap y)
        (η y (planeDir 1)) =
      tubeOpCoeff ⟨T, p_r, q_r, path_r, map_r, k_r, δ_r, small_r⟩ C_r s_ref A a
        (y 0, pack3 (v y) (fderiv ℝ v y (planeDir 0)) (fderiv ℝ v y (planeDir 1)))
        (pack3 (X y) (fderiv ℝ X y (planeDir 0)) (fderiv ℝ X y (planeDir 1))) := by
  let F_r : FloerCylinderInput := ⟨T, p_r, q_r, path_r, map_r, k_r, δ_r, small_r⟩
  let F_a : FloerCylinderInput := ⟨T, p_a, q_a, path_a, map_a, k_a, δ_a, small_a⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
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
  let d : ℕ := Module.finrank ℝ T.E
  haveI : T2Space (Fin d → ℝ) := hT2 _
  let eE : T.E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv
  let P : FloerPatch F_a :=
    { base := a
      dim := d
      frame := eE
      region := ball z₀ r
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall z₀ r).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
      inPatch := fun y hy => by
        change F_a.liftMap y ∈ (extChartAt T.I a).source
        rw [(hv_cl y hy).2]
        exact (hv_cl y hy).1.2 }
  -- Smoothness of `g_u(y) = ex A a (y 0, v y)` and `g_ξ(y) = De A a (y 0, v y) (X y)` on `ball z₀ r`
  have hv_C1 : ContDiffOn ℝ 1 v (ball z₀ r) := hv_C2.of_le (by norm_num)
  have hX_C1 : ContDiffOn ℝ 1 X (ball z₀ r) := hX_C2.of_le (by norm_num)
  have hpair : ContDiffOn ℝ 1 (fun y : PlaneCoord => (y 0, v y)) (ball z₀ r) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn.prod hv_C1
  have hpair_maps : MapsTo (fun y : PlaneCoord => (y 0, v y)) (ball z₀ r) (eS A a) :=
    fun y hy => (hv_cl y (subset_closure hy)).1
  have hgu : ContDiffOn ℝ 1 (fun y : PlaneCoord => ex A a (y 0, v y)) (ball z₀ r) :=
    ((ex_smooth A a).of_le (by exact_mod_cast le_top)).comp hpair hpair_maps
  have hDe_comp : ContDiffOn ℝ 1 (fun y : PlaneCoord => De A a (y 0, v y)) (ball z₀ r) :=
    ((De_smooth A a).of_le (by exact_mod_cast le_top)).comp hpair hpair_maps
  have hgξ : ContDiffOn ℝ 1 (fun y : PlaneCoord => De A a (y 0, v y) (X y)) (ball z₀ r) :=
    hDe_comp.clm_apply hX_C1
  let U : FloerColumns F_a := fun dir y =>
    fderiv ℝ (ex A a) (y 0, v y) (planeDir dir 0, fderiv ℝ v y (planeDir dir))
  let V : FloerColumns F_a := fun dir y =>
    fderiv ℝ (De A a) (y 0, v y) (planeDir dir 0, fderiv ℝ v y (planeDir dir)) (X y) +
      De A a (y 0, v y) (fderiv ℝ X y (planeDir dir))
  have hU_jet : P.WeakColumns P.uCoord U := by
    intro dir i
    have hcomp : ContDiffOn ℝ 1 (fun y : PlaneCoord => eE (ex A a (y 0, v y)) i) (ball z₀ r) :=
      contDiffOn_pi.1 (eE.contDiff.comp_contDiffOn hgu) i
    have hwk := extClassical_weak (v := planeDir dir) isOpen_ball hcomp
    refine weak_congr isOpen_ball hwk ?_ ?_
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      show eE (ex A a (y 0, v y)) i = eE (P.uCoord y) i
      have hu := (hv_cl y (subset_closure hy)).2
      simp only [FloerPatch.uCoord, FloerCylinderInput.localMap, floerTS, ex, P]
      change eE (F_a.localChart a (Ex A (y 0) (v y))) i = eE (F_a.localChart a (F_a.liftMap y)) i
      rw [hu]
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hdv : DifferentiableAt ℝ v y := (hv_C1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt le_rfl
      have hdpair : HasFDerivAt (fun w : PlaneCoord => (w 0, v w))
          ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).prod (fderiv ℝ v y)) y :=
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt.prod hdv.hasFDerivAt
      have hdex : DifferentiableAt ℝ (ex A a) (y 0, v y) :=
        ((ex_smooth A a).contDiffAt ((isOpen_eS A a).mem_nhds (hpair_maps hy))).differentiableAt
          (by exact_mod_cast le_top)
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (eE : T.E →L[ℝ] Fin d → ℝ)).hasFDerivAt.comp y (hdex.hasFDerivAt.comp y hdpair)
      show fderiv ℝ (fun w => eE (ex A a (w 0, v w)) i) y (planeDir dir) = eE (U dir y) i
      have h1_eq : (fun w => eE (ex A a (w 0, v w)) i) =
          (⇑((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
            (eE : T.E →L[ℝ] Fin d → ℝ)) ∘ ex A a ∘ fun w : PlaneCoord => (w 0, v w)) := rfl
      rw [h1_eq, h1.fderiv]
      rfl
  have hξ_vcoord : ∀ᵐ y ∂volume.restrict (ball z₀ r),
      P.vCoord ξ y = De A a (y 0, v y) (X y) := by
    filter_upwards [hξ, ae_restrict_mem isOpen_ball.measurableSet] with y hξy hy
    have hv_mem := (hv_cl y (subset_closure hy)).1
    have hu_eq := (hv_cl y (subset_closure hy)).2
    have himg : F_a.liftMap y ∈ A.image (y 0 : FloerTime) := by
      rw [hu_eq]; exact (A.log_exp (y 0 : FloerTime) (v y) hv_mem.1).1
    have hlog_eq : A.log (y 0 : FloerTime) (F_a.liftMap y) = v y := by
      rw [hu_eq]; exact (A.log_exp (y 0 : FloerTime) (v y) hv_mem.1).2
    have hξ_exp : ξ y = Dexp A (y 0) (v y) (X y) := by
      have h1 := Dexp_Dlog A (y 0) himg (ξ y)
      rw [hlog_eq, hξy] at h1
      exact h1.symm
    show F_a.toCoords a (F_a.liftMap y) (ξ y) = De A a (y 0, v y) (X y)
    rw [hξ_exp, hu_eq]
    exact toCoords_Dexp_eq A a hv_mem (X y)
  have hV_jet : P.WeakColumns (P.vCoord ξ) V := by
    intro dir i
    have hcomp : ContDiffOn ℝ 1 (fun y : PlaneCoord => eE (De A a (y 0, v y) (X y)) i) (ball z₀ r) :=
      contDiffOn_pi.1 (eE.contDiff.comp_contDiffOn hgξ) i
    have hwk := extClassical_weak (v := planeDir dir) isOpen_ball hcomp
    refine weak_congr isOpen_ball hwk ?_ ?_
    · filter_upwards [hξ_vcoord] with y hy
      show eE (De A a (y 0, v y) (X y)) i = eE (P.vCoord ξ y) i
      rw [hy]
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hdv : DifferentiableAt ℝ v y := (hv_C1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt le_rfl
      have hdX : DifferentiableAt ℝ X y := (hX_C1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt le_rfl
      have hdpair : HasFDerivAt (fun w : PlaneCoord => (w 0, v w))
          ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).prod (fderiv ℝ v y)) y :=
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt.prod hdv.hasFDerivAt
      have hdDe : DifferentiableAt ℝ (De A a) (y 0, v y) :=
        ((De_smooth A a).contDiffAt ((isOpen_eS A a).mem_nhds (hpair_maps hy))).differentiableAt
          (by exact_mod_cast le_top)
      have hprod := (hdDe.hasFDerivAt.comp y hdpair).clm_apply hdX.hasFDerivAt
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (eE : T.E →L[ℝ] Fin d → ℝ)).hasFDerivAt.comp y hprod
      show fderiv ℝ (fun w => eE (De A a (w 0, v w) (X w)) i) y (planeDir dir) = eE (V dir y) i
      have h1_eq : (fun w => eE (De A a (w 0, v w) (X w)) i) =
          (⇑((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
            (eE : T.E →L[ℝ] Fin d → ℝ)) ∘ fun y => ((De A a ∘ fun w : PlaneCoord => (w 0, v w)) y) (X y)) := rfl
      rw [h1_eq, h1.fderiv]
      have hproj0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (planeDir dir) = planeDir dir 0 := rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.prod_apply, Function.comp_apply, V, map_add,
        hproj0, Pi.add_apply, ContinuousLinearEquiv.coe_coe]
      ring
  have hform := ((hw P).2 U V ⟨hU_jet, hV_jet⟩).axis
  filter_upwards [hform, hξ_vcoord, ae_restrict_mem isOpen_ball.measurableSet] with y hy hvc hyb
  have hv_mem := (hv_cl y (subset_closure hyb)).1
  have hu_eq := (hv_cl y (subset_closure hyb)).2
  have himg : F_a.liftMap y ∈ A.image (y 0 : FloerTime) := by
    rw [hu_eq]; exact (A.log_exp (y 0 : FloerTime) (v y) hv_mem.1).1
  have hsrc : F_a.liftMap y ∈ (extChartAt T.I a).source := by
    rw [hu_eq]; exact hv_mem.2
  have htgt : ex A a (y 0, v y) ∈ (extChartAt T.I a).target :=
    (extChartAt T.I a).map_source hv_mem.2
  have huc : P.uCoord y = ex A a (y 0, v y) := by
    simp only [FloerPatch.uCoord, FloerCylinderInput.localMap, floerTS, ex, P]
    change F_a.localChart a (F_a.liftMap y) = F_a.localChart a (Ex A (y 0) (v y))
    rw [hu_eq]
  have hJy := hJ y hyb
  have hHy := hH y hyb
  have hcx : F_a.complexAt (y 1) a = F_r.complexAt s_ref a := by
    funext z; simp only [FloerCylinderInput.complexAt, F_a, F_r, hJy]; rfl
  have hfld : F_a.fieldAt (y 0, y 1) a = F_r.fieldAt (y 0, s_ref) a := by
    funext z; simp only [FloerCylinderInput.fieldAt, F_a, F_r, hHy]; rfl
  have hcorr : C_a.corrected (y 1) a (ex A a (y 0, v y)) =
      C_r.corrected s_ref a (ex A a (y 0, v y)) :=
    corrected_eq_of_J_same C_a C_r hJy a htgt
  have hto : F_a.toCoords a (F_a.liftMap y) (η y (planeDir 1)) =
      (1 / 2 : ℝ) •
        (floerPrincipalTensor C_a .trajectory a (floerTS y) (P.uCoord y) (P.vCoord ξ y)
          (FloerColumns.atPoint (F := F_a) U y) (FloerColumns.atPoint (F := F_a) V y) (0, 1) +
         F_a.complexAt (floerTS y).2 a (P.uCoord y)
          (floerPrincipalTensor C_a .trajectory a (floerTS y) (P.uCoord y) (P.vCoord ξ y)
            (FloerColumns.atPoint (F := F_a) U y) (FloerColumns.atPoint (F := F_a) V y) (1, 0))) := by
    have h2 : (1 / 2 : ℝ) • ((2 : ℝ) • F_a.toCoords a (F_a.liftMap y) (η y (planeDir 1))) =
        F_a.toCoords a (F_a.liftMap y) (η y (planeDir 1)) := by
      rw [smul_smul]; norm_num
    rw [← h2, hy]
  rw [Dlog_eq A a (y 0) hsrc himg]
  have hchart_eq : extChartAt T.I a (F_a.liftMap y) = ex A a (y 0, v y) := by
    rw [hu_eq]; rfl
  rw [hchart_eq]
  change Dl A a (y 0, ex A a (y 0, v y)) (F_a.toCoords a (F_a.liftMap y) (η y (planeDir 1))) = _
  rw [hto, _root_.map_smul]
  have hU0 : FloerColumns.atPoint (F := F_a) U y (1, 0) =
      fderiv ℝ (ex A a) (y 0, v y) (1, fderiv ℝ v y (planeDir 0)) := by
    simp [FloerColumns.atPoint, U, planeDir]
  have hU1 : FloerColumns.atPoint (F := F_a) U y (0, 1) =
      fderiv ℝ (ex A a) (y 0, v y) (0, fderiv ℝ v y (planeDir 1)) := by
    simp [FloerColumns.atPoint, U, planeDir]
  have hV0 : FloerColumns.atPoint (F := F_a) V y (1, 0) =
      fderiv ℝ (De A a) (y 0, v y) (1, fderiv ℝ v y (planeDir 0)) (X y) +
        De A a (y 0, v y) (fderiv ℝ X y (planeDir 0)) := by
    simp [FloerColumns.atPoint, V, planeDir]
  have hV1 : FloerColumns.atPoint (F := F_a) V y (0, 1) =
      fderiv ℝ (De A a) (y 0, v y) (0, fderiv ℝ v y (planeDir 1)) (X y) +
        De A a (y 0, v y) (fderiv ℝ X y (planeDir 1)) := by
    simp [FloerColumns.atPoint, V, planeDir]
  have hL01 : floerPrincipalTensor C_a .trajectory a (floerTS y) (P.uCoord y) (P.vCoord ξ y)
      (FloerColumns.atPoint (F := F_a) U y) (FloerColumns.atPoint (F := F_a) V y) (0, 1) =
      (fderiv ℝ (De A a) (y 0, v y) (0, fderiv ℝ v y (planeDir 1)) (X y) +
        De A a (y 0, v y) (fderiv ℝ X y (planeDir 1))) +
      C_r.corrected s_ref a (ex A a (y 0, v y)) (De A a (y 0, v y) (X y))
        (fderiv ℝ (ex A a) (y 0, v y) (0, fderiv ℝ v y (planeDir 1))) := by
    rw [floerPrincipalTensor_apply, hV1, hU1, huc, hvc]
    simp only [FloerHamiltonianConvention.coeff, zero_smul, smul_zero, add_zero, floerTS]
    rw [hcorr]
  have hL10 : floerPrincipalTensor C_a .trajectory a (floerTS y) (P.uCoord y) (P.vCoord ξ y)
      (FloerColumns.atPoint (F := F_a) U y) (FloerColumns.atPoint (F := F_a) V y) (1, 0) =
      ((fderiv ℝ (De A a) (y 0, v y) (1, fderiv ℝ v y (planeDir 0)) (X y) +
          De A a (y 0, v y) (fderiv ℝ X y (planeDir 0))) -
        fderiv ℝ (F_r.fieldAt (y 0, s_ref) a) (ex A a (y 0, v y)) (De A a (y 0, v y) (X y))) +
      C_r.corrected s_ref a (ex A a (y 0, v y)) (De A a (y 0, v y) (X y))
        (fderiv ℝ (ex A a) (y 0, v y) (1, fderiv ℝ v y (planeDir 0)) -
          F_r.fieldAt (y 0, s_ref) a (ex A a (y 0, v y))) := by
    rw [floerPrincipalTensor_apply, hV0, hU0, huc, hvc]
    simp only [FloerHamiltonianConvention.coeff, one_smul, neg_one_smul, floerTS, ← sub_eq_add_neg]
    rw [hfld, hcorr]
  rw [hL01, hL10, huc]
  simp only [floerTS, hcx, tubeOpCoeff, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply,
    blk0_pack3, blk1_pack3, blk2_pack3]
  rfl

end Identify

/-! ### 5. Uniform local commutator estimate via `FloerLocalMultiplierContinuity` -/

section CommutatorBound

private theorem chartWeakDerivWord_zero_fn {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord), chartWeakDerivWord U w (fun _ => 0) (fun _ => 0)
  | [] => EventuallyEq.rfl
  | v :: w => by
      refine ⟨fun _ => 0, chartWeakDerivWord_zero_fn hU w, ?_⟩
      have hwk := extClassical_weak (v := v) hU (contDiffOn_const (c := (0 : ℝ)))
      simpa using hwk

private lemma enorm_shift_ball {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    chartSobolevENorm ((fun y => y + c) ⁻¹' U) m 2 (fun y => f (y + c)) =
      chartSobolevENorm U m 2 f := by
  have hV : IsOpen ((fun y : PlaneCoord => y + c) ⁻¹' U) :=
    hU.preimage (continuous_id.add continuous_const)
  have hle : ∀ (O : Set PlaneCoord) (hO : IsOpen O) (v : PlaneCoord) (g : PlaneCoord → ℝ),
      IsChartSobolev O m 2 g →
      chartSobolevENorm ((fun y => y + v) ⁻¹' O) m 2 (fun y => g (y + v)) ≤
        chartSobolevENorm O m 2 g := by
    intro O hO v g hg
    unfold chartSobolevENorm chartSobolevNormPow
    refine ENNReal.rpow_le_rpow (le_iInf₂ fun G hG => ?_) (by norm_num)
    have hO' : IsOpen ((fun y : PlaneCoord => y + v) ⁻¹' O) :=
      hO.preimage (continuous_id.add continuous_const)
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + v)
        (volume.restrict ((fun y => y + v) ⁻¹' O)) (volume.restrict O) :=
      (measurePreserving_add_right volume v).restrict_preimage hO.measurableSet
    have hG' : ∀ ab ∈ chartMultiIndices m,
        chartWeakDerivMulti ((fun y => y + v) ⁻¹' O) ab (fun y => g (y + v))
          (fun y => G ab (y + v)) ∧
        Memℒp (fun y => G ab (y + v)) 2 (volume.restrict ((fun y => y + v) ⁻¹' O)) := fun ab hab =>
      ⟨ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.jet_shift
        (c := v) hO hO' Subset.rfl (fun ab' hab' => (hG ab' hab').1) ab hab,
       (hG ab hab).2.comp_measurePreserving hmp⟩
    refine (iInf₂_le (fun ab y => G ab (y + v)) hG').trans (le_of_eq ?_)
    unfold chartJetNormPow
    refine Finset.sum_congr rfl fun ab _ => ?_
    exact MeasurePreserving.lintegral_comp_emb hmp (measurableEmbedding_addRight v)
      (fun x => (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
  have h1 := hle U hU c f hf
  have h2 := hle ((fun y => y + c) ⁻¹' U) hV (-c) (fun y => f (y + c)) (sob_shift hU c hf)
  have hpre : (fun y : PlaneCoord => y + -c) ⁻¹' ((fun y => y + c) ⁻¹' U) = U := by
    ext y; simp
  have hfun : (fun y : PlaneCoord => f (y + -c + c)) = f := by
    funext y; simp
  rw [hpre, hfun] at h2
  exact le_antisymm h1 h2

private lemma preimage_add_ball (z₀ c : PlaneCoord) (r : ℝ) :
    (fun y : PlaneCoord => y + c) ⁻¹' ball (z₀ + c) r = ball z₀ r := by
  ext y
  simp only [mem_preimage, mem_ball, dist_eq_norm]
  have : y + c - (z₀ + c) = y - z₀ := by abel
  rw [this]

/-- Local tube-coordinate commutator estimate on shifted balls `ball !₂[τ, s₀] (r_τ / 8)` with
radius `r_τ` and smallness threshold `η_τ` independent of `s₀`. -/
theorem exists_tubeOp_ball_bound {T : FloerTarget}
    {p_r q_r : FloerEnd T} {k : ℕ} {δ_r : ℝ} (hk : 6 ≤ k)
    {path_r : FloerCylinderPath T p_r q_r} {map_r : FloerCylinderMap T p_r q_r}
    {small_r : path_r.admissible k δ_r}
    (C_r : FloerConnectionData ⟨T, p_r, q_r, path_r, map_r, k, δ_r, small_r⟩)
    (s_ref : ℝ) {q : FloerEnd T} (A : FloerTube q) (τ : ℝ) {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ r_τ : ℝ, 0 < r_τ ∧ r_τ ≤ r_max ∧
      ∀ {ε : ℝ}, 0 < ε →
      ∃ η_τ : ℝ, 0 < η_τ ∧
      (∀ (t : ℝ) (v : Fin A.n → ℝ), |t - τ| ≤ r_τ → ‖v‖ ≤ η_τ →
        (t, v) ∈ eS A (A.exp (τ : FloerTime) 0)) ∧
      ∀ (s₀ : ℝ)
        {p_a q_a p_b q_b : FloerEnd T} {δ_a δ_b : ℝ}
        {path_a : FloerCylinderPath T p_a q_a} {map_a : FloerCylinderMap T p_a q_a}
        {small_a : path_a.admissible k δ_a}
        {path_b : FloerCylinderPath T p_b q_b} {map_b : FloerCylinderMap T p_b q_b}
        {small_b : path_b.admissible k δ_b}
        (C_a : FloerConnectionData ⟨T, p_a, q_a, path_a, map_a, k, δ_a, small_a⟩)
        (C_b : FloerConnectionData ⟨T, p_b, q_b, path_b, map_b, k, δ_b, small_b⟩)
        (v_a v_b : PlaneCoord → Fin A.n → ℝ)
        (X : PlaneCoord → Fin A.n → ℝ)
        (ξ_a : FloerAlong ⟨T, p_a, q_a, path_a, map_a, k, δ_a, small_a⟩)
        (η_a : FloerForms ⟨T, p_a, q_a, path_a, map_a, k, δ_a, small_a⟩)
        (ξ_b : FloerAlong ⟨T, p_b, q_b, path_b, map_b, k, δ_b, small_b⟩)
        (η_b : FloerForms ⟨T, p_b, q_b, path_b, map_b, k, δ_b, small_b⟩),
        (∀ y ∈ ball !₂[τ, s₀] (r_τ / 2),
          path_a.H (y 1) = path_r.H s_ref ∧ path_a.J (y 1) = path_r.J s_ref ∧
          path_b.H (y 1) = path_r.H s_ref ∧ path_b.J (y 1) = path_r.J s_ref) →
        (∀ y ∈ ball !₂[τ, s₀] (r_τ / 2),
          (FloerCylinderInput.mk T p_a q_a path_a map_a k δ_a small_a).liftMap y = Ex A (y 0) (v_a y) ∧
          (FloerCylinderInput.mk T p_b q_b path_b map_b k δ_b small_b).liftMap y = Ex A (y 0) (v_b y)) →
        ContinuousOn v_a (ball !₂[τ, s₀] (r_τ / 2)) →
        ContinuousOn v_b (ball !₂[τ, s₀] (r_τ / 2)) →
        (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v_a y i)) →
        (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v_b y i)) →
        (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v_a y i)) ≤ ENNReal.ofReal η_τ →
        (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v_b y i)) ≤ ENNReal.ofReal η_τ →
        (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i)) →
        FloerWeakEquation C_a .trajectory ξ_a η_a →
        FloerWeakEquation C_b .trajectory ξ_b η_b →
        (∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)),
          Dlog A (y 0) ((FloerCylinderInput.mk T p_a q_a path_a map_a k δ_a small_a).liftMap y) (ξ_a y) = X y) →
        (∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)),
          Dlog A (y 0) ((FloerCylinderInput.mk T p_b q_b path_b map_b k δ_b small_b).liftMap y) (ξ_b y) = X y) →
        (∀ j, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 8)) (k - 1) 2 (fun y =>
          (Dlog A (y 0) ((FloerCylinderInput.mk T p_b q_b path_b map_b k δ_b small_b).liftMap y)
              (η_b y (planeDir 1)) -
           Dlog A (y 0) ((FloerCylinderInput.mk T p_a q_a path_a map_a k δ_a small_a).liftMap y)
              (η_a y (planeDir 1))) j)) ∧
        (∑ j, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 8)) (k - 1) 2 (fun y =>
          (Dlog A (y 0) ((FloerCylinderInput.mk T p_b q_b path_b map_b k δ_b small_b).liftMap y)
              (η_b y (planeDir 1)) -
           Dlog A (y 0) ((FloerCylinderInput.mk T p_a q_a path_a map_a k δ_a small_a).liftMap y)
              (η_a y (planeDir 1))) j)) ≤
          ENNReal.ofReal ε * ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) := by
  let F_r : FloerCylinderInput := ⟨T, p_r, q_r, path_r, map_r, k, δ_r, small_r⟩
  let a : T.M := A.exp (τ : FloerTime) 0
  have hmem0 : (τ, (0 : Fin A.n → ℝ)) ∈ eS A a := ⟨A.zero (τ : FloerTime), mem_extChartAt_source a⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.isOpen_iff.1 (isOpen_eS A a) (τ, 0) hmem0
  let r_τ : ℝ := min r_max (ρ₀ / 2)
  have hr_τ_pos : 0 < r_τ := lt_min hr_max (by linarith)
  have hr_τ_le : r_τ ≤ r_max := min_le_left _ _
  let ρ_box : ℝ := ρ₀ / 2
  have hρ_box_pos : 0 < ρ_box := half_pos hρ₀_pos
  have hρ_box_lt : ρ_box < ρ₀ := half_lt_self hρ₀_pos
  have hbox_eS : ∀ (t : ℝ) (v : Fin A.n → ℝ), |t - τ| ≤ r_τ → ‖v‖ ≤ ρ_box → (t, v) ∈ eS A a := by
    intro t v ht hv
    refine hρ₀_ball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq]
      exact ht.trans_lt (lt_of_le_of_lt (min_le_right _ _) hρ_box_lt)
    · rw [dist_zero_right]
      exact hv.trans_lt hρ_box_lt
  -- Compact box `K_op` inside `tubeOpDom A a`
  let K_w : Set (Fin (TripleDim A.n) → ℝ) :=
    {w | ‖blk0 A.n w‖ ≤ ρ_box ∧ ‖blk1 A.n w‖ ≤ 1 ∧ ‖blk2 A.n w‖ ≤ 1}
  have hKw_closed : IsClosed K_w :=
    (isClosed_le (blk0 A.n).continuous.norm continuous_const).inter
      ((isClosed_le (blk1 A.n).continuous.norm continuous_const).inter
        (isClosed_le (blk2 A.n).continuous.norm continuous_const))
  have hKw_bdd : Bornology.IsBounded K_w := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (TripleDim A.n) → ℝ)]
    refine ⟨max ρ_box 1, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h0 : ‖w (Fin.castAdd (A.n + A.n) j)‖ ≤ ‖blk0 A.n w‖ := norm_le_pi_norm (blk0 A.n w) j
      exact h0.trans (hw.1.trans (le_max_left _ _))
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · have h1 : ‖w (Fin.natAdd A.n (Fin.castAdd A.n l))‖ ≤ ‖blk1 A.n w‖ :=
          norm_le_pi_norm (blk1 A.n w) l
        exact h1.trans (hw.2.1.trans (le_max_right _ _))
      · have h2 : ‖w (Fin.natAdd A.n (Fin.natAdd A.n l))‖ ≤ ‖blk2 A.n w‖ :=
          norm_le_pi_norm (blk2 A.n w) l
        exact h2.trans (hw.2.2.trans (le_max_right _ _))
  have hKw_compact : IsCompact K_w := Metric.isCompact_of_isClosed_isBounded hKw_closed hKw_bdd
  let K_op : Set (ℝ × (Fin (TripleDim A.n) → ℝ)) := Icc (τ - r_τ) (τ + r_τ) ×ˢ K_w
  have hKop_compact : IsCompact K_op := isCompact_Icc.prod hKw_compact
  have hKop_sub : K_op ⊆ tubeOpDom A a := fun p hp =>
    hbox_eS p.1 (blk0 A.n p.2) (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) hp.2.1
  -- Apply `local_continuity` at `f₁ = 0` on `ball !₂[τ, 0] (r_τ / 4) → ball !₂[τ, 0] (r_τ / 8)`
  have hm4 : 4 ≤ k - 1 := by omega
  have hmk : (k - 1) + 1 = k := by omega
  let z_ref : PlaneCoord := !₂[τ, 0]
  refine ⟨r_τ, hr_τ_pos, hr_τ_le, fun {ε} hε => ?_⟩
  obtain ⟨η_mult, hη_mult_pos, hmult⟩ :=
    FloerLinearization.Continuity.Norms.Mult.local_continuity
      (TripleDim A.n) (TripleDim A.n) A.n (k - 1) hm4
      (ball z_ref (r_τ / 4)) (ball z_ref (r_τ / 8)) isOpen_ball isOpen_ball
      (relCompact_ball z_ref (by linarith) (by linarith))
      (tubeOpDom A a) K_op (isOpen_tubeOpDom A a) hKop_compact hKop_sub
      (tubeOpCoeff F_r C_r s_ref A a) (contDiffOn_tubeOpCoeff F_r C_r s_ref A a)
      0 ENNReal.zero_ne_top (ε / 6) (by linarith)
  -- Sobolev `C^0` embedding from `ball z_ref (r_τ / 2)` to `ball z_ref (r_τ / 4)`
  obtain ⟨Ce, hCe_pos, hemb⟩ := FloerEndMap.Topo.embed (k := k - 1)
    (U := ball z_ref (r_τ / 2)) (V := ball z_ref (r_τ / 4))
    isOpen_ball isOpen_ball (relCompact_ball z_ref (by linarith) (by linarith)) hm4
  let η_τ : ℝ := min ρ_box (min (η_mult / 3) (min ρ_box 1 / (Ce + 1)))
  have hη_τ_pos : 0 < η_τ := by
    refine lt_min hρ_box_pos (lt_min (by linarith) (div_pos (lt_min hρ_box_pos one_pos) (by linarith)))
  refine ⟨η_τ, hη_τ_pos, fun t v ht hv =>
    hbox_eS t v ht (hv.trans (min_le_left _ _)), ?_⟩
  intro s₀ p_a q_a p_b q_b δ_a δ_b path_a map_a small_a path_b map_b small_b
    C_a C_b v_a v_b X ξ_a η_a ξ_b η_b hHJ hu hv_a_cont hv_b_cont hv_a_sob hv_b_sob
    hv_a_bd hv_b_bd hX_sob hw_a hw_b hξ_a hξ_b
  let F_a : FloerCylinderInput := ⟨T, p_a, q_a, path_a, map_a, k, δ_a, small_a⟩
  let F_b : FloerCylinderInput := ⟨T, p_b, q_b, path_b, map_b, k, δ_b, small_b⟩
  let c : PlaneCoord := !₂[0, s₀]
  have hz_eq : z_ref + c = !₂[τ, s₀] := by
    ext i; fin_cases i <;> simp [z_ref, c]
  have hpre2 : (fun y : PlaneCoord => y + c) ⁻¹' ball !₂[τ, s₀] (r_τ / 2) = ball z_ref (r_τ / 2) := by
    rw [← hz_eq]; exact preimage_add_ball z_ref c (r_τ / 2)
  have hpre4 : (fun y : PlaneCoord => y + c) ⁻¹' ball !₂[τ, s₀] (r_τ / 4) = ball z_ref (r_τ / 4) := by
    rw [← hz_eq]; exact preimage_add_ball z_ref c (r_τ / 4)
  have hpre8 : (fun y : PlaneCoord => y + c) ⁻¹' ball !₂[τ, s₀] (r_τ / 8) = ball z_ref (r_τ / 8) := by
    rw [← hz_eq]; exact preimage_add_ball z_ref c (r_τ / 8)
  -- `C^2` representative of `X` on `ball !₂[τ, s₀] (r_τ / 4)`
  have hpc_k : ChartSobolevPointwiseCondition k 2 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have : (6 : ℝ) ≤ k := by exact_mod_cast hk
    rw [h2]; push_cast; linarith
  have hX_rep_ex : ∀ i : Fin A.n, ∃ R : PlaneCoord → ℝ,
      ContDiffOn ℝ 2 R (ball !₂[τ, s₀] (r_τ / 4)) ∧
      (fun y => X y i) =ᵐ[volume.restrict (ball !₂[τ, s₀] (r_τ / 4))] R := fun i =>
    representativeEmbedding (ball !₂[τ, s₀] (r_τ / 4)) isOpen_ball k 2 2 two_exp2 hpc_k _ (hX_sob i)
  choose Xr hXr_C2 hXr_ae using hX_rep_ex
  let X_rep : PlaneCoord → Fin A.n → ℝ := fun y i => Xr i y
  have hXrep_C2 : ContDiffOn ℝ 2 X_rep (ball !₂[τ, s₀] (r_τ / 4)) := contDiffOn_pi.2 hXr_C2
  have hXrep_ae : ∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)), X y = X_rep y := by
    have hall : ∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)), ∀ i : Fin A.n, X y i = Xr i y :=
      ae_all_iff.2 hXr_ae
    filter_upwards [hall] with y hy
    funext i; exact hy i
  have hXrep_sob : ∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X_rep y i) := by
    intro i
    obtain ⟨G, hG⟩ := hX_sob i
    refine ⟨G, fun ab hab => ⟨?_, (hG ab hab).2⟩⟩
    exact (chartWeakDerivWord_congr _ _ (hXr_ae i) _).1 (hG ab hab).1
  have hXrep_enorm : ∀ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X_rep y i) =
      chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) := fun i =>
    FloerEndMap.Topo.enorm_congr (hXr_ae i).symm
  -- Helper: given a `v` satisfying the `W^{k,2}` bound on `ball !₂[τ, s₀] (r_τ / 2)`,
  -- its shifted `pack3` jet lies in `K_op`, has `W^{k-1,2}` norm `≤ η_mult`, and gives `eS` on `closure (ball (r_τ/4))`.
  have hjet_prep : ∀ (v : PlaneCoord → Fin A.n → ℝ),
      ContinuousOn v (ball !₂[τ, s₀] (r_τ / 2)) →
      (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v y i)) →
      (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v y i)) ≤ ENNReal.ofReal η_τ →
      ContDiffOn ℝ 2 v (ball !₂[τ, s₀] (r_τ / 2)) ∧
      let vs : PlaneCoord → Fin A.n → ℝ := fun y => v (y + c)
      let fv : PlaneCoord → Fin (TripleDim A.n) → ℝ := fun y =>
        pack3 (vs y) (fderiv ℝ vs y (planeDir 0)) (fderiv ℝ vs y (planeDir 1))
      ContinuousOn fv (ball z_ref (r_τ / 4)) ∧
      (∀ y ∈ ball z_ref (r_τ / 4), (y 0, fv y) ∈ K_op) ∧
      (∀ y ∈ closure (ball !₂[τ, s₀] (r_τ / 4)), (y 0, v y) ∈ eS A a) ∧
      (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => fv y i - 0)) ≤
        ENNReal.ofReal η_mult := by
    intro v hv_c hv_s hv_bd
    have hv_C2 : ContDiffOn ℝ 2 v (ball !₂[τ, s₀] (r_τ / 2)) :=
      sob_contDiffOn (by omega) isOpen_ball hv_c hv_s
    let vs : PlaneCoord → Fin A.n → ℝ := fun y => v (y + c)
    have hvs_c : ContinuousOn vs (ball z_ref (r_τ / 2)) :=
      hv_c.comp (continuous_id.add continuous_const).continuousOn (fun y hy => by rwa [← hpre2] at hy)
    have hvs_s : ∀ i, IsChartSobolev (ball z_ref (r_τ / 2)) k 2 (fun y => vs y i) := fun i => by
      have := sob_shift isOpen_ball c (hv_s i)
      rwa [hpre2] at this
    have hvs_bd : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 2)) k 2 (fun y => vs y i)) ≤
        ENNReal.ofReal η_τ := by
      have heq : ∀ i, chartSobolevENorm (ball z_ref (r_τ / 2)) k 2 (fun y => vs y i) =
          chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v y i) := fun i => by
        have := enorm_shift_ball isOpen_ball c (hv_s i)
        rwa [hpre2] at this
      simp_rw [heq]; exact hv_bd
    have hvs_C2 : ContDiffOn ℝ 2 vs (ball z_ref (r_τ / 2)) :=
      sob_contDiffOn (by omega) isOpen_ball hvs_c hvs_s
    have hvs_s' : ∀ i, IsChartSobolev (ball z_ref (r_τ / 2)) ((k - 1) + 1) 2 (fun y => vs y i) := by
      rw [hmk]; exact hvs_s
    have hdv_sob : ∀ (dir : Fin 2) (i : Fin A.n),
        IsChartSobolev (ball z_ref (r_τ / 2)) (k - 1) 2 (fun y => fderiv ℝ vs y (planeDir dir) i) ∧
        chartSobolevENorm (ball z_ref (r_τ / 2)) (k - 1) 2 (fun y => fderiv ℝ vs y (planeDir dir) i) ≤
          chartSobolevENorm (ball z_ref (r_τ / 2)) k 2 (fun y => vs y i) := by
      intro dir i
      have h := sob_fderiv (m := k - 1) (by omega) isOpen_ball hvs_c hvs_s' dir i
      rwa [hmk] at h
    have hv_m_sob : ∀ i : Fin A.n,
        IsChartSobolev (ball z_ref (r_τ / 2)) (k - 1) 2 (fun y => vs y i) ∧
        chartSobolevENorm (ball z_ref (r_τ / 2)) (k - 1) 2 (fun y => vs y i) ≤
          chartSobolevENorm (ball z_ref (r_τ / 2)) k 2 (fun y => vs y i) := fun i =>
      ⟨FloerLinearization.Continuity.Norms.TgtPatch.sob_mono (by omega) (hvs_s i),
       FloerLinearization.Continuity.Norms.TgtPatch.enorm_mono (by omega) _⟩
    have hsub42 : ball z_ref (r_τ / 4) ⊆ ball z_ref (r_τ / 2) := ball_subset_ball (by linarith)
    have hfv_c : ContinuousOn (fun y => pack3 (vs y) (fderiv ℝ vs y (planeDir 0)) (fderiv ℝ vs y (planeDir 1)))
        (ball z_ref (r_τ / 4)) := by
      refine continuousOn_pack3 (hvs_c.mono hsub42) ?_ ?_
      · exact ((hvs_C2.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply
          continuousOn_const).mono hsub42
      · exact ((hvs_C2.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply
          continuousOn_const).mono hsub42
    -- Pointwise `C^0` bounds on `ball z_ref (r_τ / 4)` from `hemb`
    have hsup_le : ∀ (u : PlaneCoord → ℝ),
        ContinuousOn u (ball z_ref (r_τ / 2)) →
        IsChartSobolev (ball z_ref (r_τ / 2)) (k - 1) 2 u →
        chartSobolevENorm (ball z_ref (r_τ / 2)) (k - 1) 2 u ≤ ENNReal.ofReal η_τ →
        ∀ y ∈ ball z_ref (r_τ / 4), ‖u y‖ ≤ min ρ_box 1 := by
      intro u hu_c _hu_s hu_bd y hy
      have h1 : |u y| ≤ Ce * η_τ := hemb u hu_c η_τ hη_τ_pos.le hu_bd y hy
      have h3 : Ce * η_τ ≤ min ρ_box 1 := by
        have hη_le : η_τ ≤ min ρ_box 1 / (Ce + 1) := (min_le_right _ _).trans (min_le_right _ _)
        have h4 : Ce * η_τ ≤ Ce * (min ρ_box 1 / (Ce + 1)) :=
          mul_le_mul_of_nonneg_left hη_le hCe_pos.le
        have h5 : Ce * (min ρ_box 1 / (Ce + 1)) ≤ min ρ_box 1 := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith [lt_min hρ_box_pos one_pos]
        exact h4.trans h5
      rw [Real.norm_eq_abs]
      exact h1.trans h3
    have hfv_K : ∀ y ∈ ball z_ref (r_τ / 4),
        (y 0, pack3 (vs y) (fderiv ℝ vs y (planeDir 0)) (fderiv ℝ vs y (planeDir 1))) ∈ K_op := by
      intro y hy
      have hy0 : |y 0 - τ| ≤ r_τ := by
        have hd : ‖y - z_ref‖ < r_τ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have h0 : |y 0 - τ| ≤ ‖y - z_ref‖ := by
          have hsq : |(y - z_ref) 0| ≤ ‖y - z_ref‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            exact Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖(y - z_ref) 1‖])
          simpa [z_ref] using hsq
        linarith
      refine ⟨⟨by linarith [(abs_le.1 hy0).1], by linarith [(abs_le.1 hy0).2]⟩, ?_, ?_, ?_⟩
      · rw [blk0_pack3, pi_norm_le_iff_of_nonneg hρ_box_pos.le]
        intro i
        have hi_bd : chartSobolevENorm (ball z_ref (r_τ / 2)) (k - 1) 2 (fun w => vs w i) ≤
            ENNReal.ofReal η_τ :=
          (hv_m_sob i).2.trans ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hvs_bd)
        exact (hsup_le _ ((continuous_apply i).comp_continuousOn hvs_c) (hv_m_sob i).1 hi_bd y hy).trans
          (min_le_left _ _)
      · rw [blk1_pack3, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hi_bd : chartSobolevENorm (ball z_ref (r_τ / 2)) (k - 1) 2
            (fun w => fderiv ℝ vs w (planeDir 0) i) ≤ ENNReal.ofReal η_τ :=
          (hdv_sob 0 i).2.trans ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hvs_bd)
        have hc0 : ContinuousOn (fun w => fderiv ℝ vs w (planeDir 0) i) (ball z_ref (r_τ / 2)) :=
          (continuous_apply i).comp_continuousOn
            ((hvs_C2.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply continuousOn_const)
        exact (hsup_le _ hc0 (hdv_sob 0 i).1 hi_bd y hy).trans (min_le_right _ _)
      · rw [blk2_pack3, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hi_bd : chartSobolevENorm (ball z_ref (r_τ / 2)) (k - 1) 2
            (fun w => fderiv ℝ vs w (planeDir 1) i) ≤ ENNReal.ofReal η_τ :=
          (hdv_sob 1 i).2.trans ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hvs_bd)
        have hc1 : ContinuousOn (fun w => fderiv ℝ vs w (planeDir 1) i) (ball z_ref (r_τ / 2)) :=
          (continuous_apply i).comp_continuousOn
            ((hvs_C2.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply continuousOn_const)
        exact (hsup_le _ hc1 (hdv_sob 1 i).1 hi_bd y hy).trans (min_le_right _ _)
    have hv_cl_eS : ∀ y ∈ closure (ball !₂[τ, s₀] (r_τ / 4)), (y 0, v y) ∈ eS A a := by
      intro y hy
      have hy_cb : y ∈ closedBall !₂[τ, s₀] (r_τ / 4) := closure_ball_subset_closedBall hy
      have hy0 : |y 0 - τ| ≤ r_τ := by
        have hd : ‖y - !₂[τ, s₀]‖ ≤ r_τ / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cb
        have h0 : |y 0 - τ| ≤ ‖y - !₂[τ, s₀]‖ := by
          have hsq : |(y - !₂[τ, s₀]) 0| ≤ ‖y - !₂[τ, s₀]‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            exact Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖(y - !₂[τ, s₀]) 1‖])
          simpa using hsq
        linarith
      have hnorm_le : ‖v y‖ ≤ ρ_box := by
        have hy_in2 : y ∈ ball !₂[τ, s₀] (r_τ / 2) :=
          closedBall_subset_ball (by linarith) hy_cb
        have hcont_at : ContinuousAt (fun w => ‖v w‖) y :=
          (hv_c.continuousAt (isOpen_ball.mem_nhds hy_in2)).norm
        have hball_le : ∀ w ∈ ball !₂[τ, s₀] (r_τ / 4), ‖v w‖ ≤ ρ_box := by
          intro w hw
          have hwc : w - c ∈ ball z_ref (r_τ / 4) := by
            have : (w - c) + c ∈ ball !₂[τ, s₀] (r_τ / 4) := by simpa using hw
            rwa [← hpre4]
          have hK := (hfv_K (w - c) hwc).2.1
          simpa [blk0_pack3, vs] using hK
        refine le_of_forall_pos_le_add fun ε' hε' => ?_
        obtain ⟨δ', hδ', hball_cont⟩ := Metric.continuousAt_iff.1 hcont_at ε' hε'
        obtain ⟨w, hw_mem, hdist⟩ := Metric.mem_closure_iff.1 hy δ' hδ'
        have hclose : |‖v w‖ - ‖v y‖| < ε' := by
          simpa [Real.dist_eq] using hball_cont (by rwa [dist_comm])
        have hle := hball_le w hw_mem
        linarith [(abs_lt.1 hclose).1]
      exact hbox_eS (y 0) (v y) hy0 hnorm_le
    have hfv_norm : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2
        (fun y => pack3 (vs y) (fderiv ℝ vs y (planeDir 0)) (fderiv ℝ vs y (planeDir 1)) i - 0)) ≤
        ENNReal.ofReal η_mult := by
      simp_rw [sub_zero]
      rw [sum_pack3_enorm]
      have s0_le : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => vs y i)) ≤
          ENNReal.ofReal η_τ :=
        (Finset.sum_le_sum fun i _ => (enorm_res isOpen_ball isOpen_ball hsub42 (hv_m_sob i).1).trans (hv_m_sob i).2).trans hvs_bd
      have s1_le : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2
          (fun y => fderiv ℝ vs y (planeDir 0) i)) ≤ ENNReal.ofReal η_τ :=
        (Finset.sum_le_sum fun i _ => (enorm_res isOpen_ball isOpen_ball hsub42 (hdv_sob 0 i).1).trans (hdv_sob 0 i).2).trans hvs_bd
      have s2_le : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2
          (fun y => fderiv ℝ vs y (planeDir 1) i)) ≤ ENNReal.ofReal η_τ :=
        (Finset.sum_le_sum fun i _ => (enorm_res isOpen_ball isOpen_ball hsub42 (hdv_sob 1 i).1).trans (hdv_sob 1 i).2).trans hvs_bd
      calc _ ≤ ENNReal.ofReal η_τ + ENNReal.ofReal η_τ + ENNReal.ofReal η_τ := add_le_add (add_le_add s0_le s1_le) s2_le
        _ = ENNReal.ofReal (3 * η_τ) := by
          rw [← ENNReal.ofReal_add hη_τ_pos.le hη_τ_pos.le, ← ENNReal.ofReal_add (by linarith) hη_τ_pos.le]
          congr 1; ring
        _ ≤ ENNReal.ofReal η_mult := ENNReal.ofReal_le_ofReal (by
          have : η_τ ≤ η_mult / 3 := (min_le_right _ _).trans (min_le_left _ _)
          linarith)
    exact ⟨hv_C2, hfv_c, hfv_K, hv_cl_eS, hfv_norm⟩
  obtain ⟨hva_C2, hfa_c, hfa_K, hva_cl, hfa_bd⟩ := hjet_prep v_a hv_a_cont hv_a_sob hv_a_bd
  obtain ⟨hvb_C2, hfb_c, hfb_K, hvb_cl, hfb_bd⟩ := hjet_prep v_b hv_b_cont hv_b_sob hv_b_bd
  -- Shifted `X_rep` and its `pack3` jet on `ball z_ref (r_τ / 4)`
  let Xs : PlaneCoord → Fin A.n → ℝ := fun y => X_rep (y + c)
  have hXs_c : ContinuousOn Xs (ball z_ref (r_τ / 4)) :=
    hXrep_C2.continuousOn.comp (continuous_id.add continuous_const).continuousOn
      (fun y hy => by rwa [← hpre4] at hy)
  have hXs_s : ∀ i, IsChartSobolev (ball z_ref (r_τ / 4)) k 2 (fun y => Xs y i) := fun i => by
    have := sob_shift isOpen_ball c (hXrep_sob i)
    rwa [hpre4] at this
  have hXs_enorm : ∀ i, chartSobolevENorm (ball z_ref (r_τ / 4)) k 2 (fun y => Xs y i) =
      chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) := fun i => by
    have h1 := enorm_shift_ball isOpen_ball c (hXrep_sob i)
    rw [hpre4] at h1
    exact h1.trans (hXrep_enorm i)
  have hXs_s' : ∀ i, IsChartSobolev (ball z_ref (r_τ / 4)) ((k - 1) + 1) 2 (fun y => Xs y i) := by
    rw [hmk]; exact hXs_s
  have hXs_d : ∀ (dir : Fin 2) (i : Fin A.n),
      IsChartSobolev (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => fderiv ℝ Xs y (planeDir dir) i) ∧
      chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => fderiv ℝ Xs y (planeDir dir) i) ≤
        chartSobolevENorm (ball z_ref (r_τ / 4)) k 2 (fun y => Xs y i) := fun dir i => by
    have h := sob_fderiv (m := k - 1) (by omega) isOpen_ball hXs_c hXs_s' dir i
    rwa [hmk] at h
  have hXs_m : ∀ i : Fin A.n,
      IsChartSobolev (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => Xs y i) ∧
      chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => Xs y i) ≤
        chartSobolevENorm (ball z_ref (r_τ / 4)) k 2 (fun y => Xs y i) := fun i =>
    ⟨FloerLinearization.Continuity.Norms.TgtPatch.sob_mono (by omega) (hXs_s i),
     FloerLinearization.Continuity.Norms.TgtPatch.enorm_mono (by omega) _⟩
  let gX : PlaneCoord → Fin (TripleDim A.n) → ℝ := fun y =>
    pack3 (Xs y) (fderiv ℝ Xs y (planeDir 0)) (fderiv ℝ Xs y (planeDir 1))
  have hgX_sob : ∀ i, IsChartSobolev (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => gX y i) :=
    sobolev_pack3 (fun i => (hXs_m i).1) (fun i => (hXs_d 0 i).1) (fun i => (hXs_d 1 i).1)
  have hgX_norm : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => gX y i)) ≤
      3 * ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) := by
    rw [sum_pack3_enorm]
    have h0 : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => Xs y i)) ≤
        ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) :=
      Finset.sum_le_sum fun i _ => (hXs_m i).2.trans (le_of_eq (hXs_enorm i))
    have h1 : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2
        (fun y => fderiv ℝ Xs y (planeDir 0) i)) ≤
        ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) :=
      Finset.sum_le_sum fun i _ => (hXs_d 0 i).2.trans (le_of_eq (hXs_enorm i))
    have h2 : (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2
        (fun y => fderiv ℝ Xs y (planeDir 1) i)) ≤
        ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) :=
      Finset.sum_le_sum fun i _ => (hXs_d 1 i).2.trans (le_of_eq (hXs_enorm i))
    calc _ ≤ (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i)) +
              (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i)) +
              (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i)) :=
            add_le_add (add_le_add h0 h1) h2
      _ = 3 * ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) := by ring
  -- Apply `hmult` to `f_a` and `f_b` against `f₁ = 0`
  have hzero_K : ∀ y ∈ ball z_ref (r_τ / 4), (y 0, (0 : Fin (TripleDim A.n) → ℝ)) ∈ K_op := by
    intro y hy
    have hy0 : |y 0 - τ| ≤ r_τ := by
      have hd : ‖y - z_ref‖ < r_τ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h0 : |y 0 - τ| ≤ ‖y - z_ref‖ := by
        have hsq : |(y - z_ref) 0| ≤ ‖y - z_ref‖ := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          exact Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖(y - z_ref) 1‖])
        simpa [z_ref] using hsq
      linarith
    exact ⟨⟨by linarith [(abs_le.1 hy0).1], by linarith [(abs_le.1 hy0).2]⟩,
      by simp [hρ_box_pos.le], by simp, by simp⟩
  have hzero_norm : (∑ _i : Fin (TripleDim A.n),
      chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun _ => (0 : ℝ))) ≤ 0 := by
    have hz0 : chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun _ => (0 : ℝ)) = 0 := by
      unfold chartSobolevENorm chartSobolevNormPow
      have hjet0 : chartJetNormPow (ball z_ref (r_τ / 4)) (k - 1) 2 (fun _ _ => (0 : ℝ)) = 0 := by
        unfold chartJetNormPow
        simp only [nnnorm_zero, ENNReal.coe_zero,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
          lintegral_zero, Finset.sum_const_zero]
      have h0 : (⨅ (G) (_ : HasChartWeakJet (ball z_ref (r_τ / 4)) (k - 1) 2 (fun _ => (0 : ℝ)) G),
          chartJetNormPow (ball z_ref (r_τ / 4)) (k - 1) 2 G) ≤ 0 := by
        refine (iInf₂_le (fun _ _ => (0 : ℝ)) ?_).trans (le_of_eq hjet0)
        intro ab _
        exact ⟨chartWeakDerivWord_zero_fn isOpen_ball _, Memℒp.zero⟩
      rw [le_antisymm h0 (zero_le _), ENNReal.zero_rpow_of_pos (by norm_num)]
    simp [hz0]
  let fa := fun y : PlaneCoord =>
    pack3 (v_a (y + c)) (fderiv ℝ (fun w => v_a (w + c)) y (planeDir 0))
      (fderiv ℝ (fun w => v_a (w + c)) y (planeDir 1))
  let fb := fun y : PlaneCoord =>
    pack3 (v_b (y + c)) (fderiv ℝ (fun w => v_b (w + c)) y (planeDir 0))
      (fderiv ℝ (fun w => v_b (w + c)) y (planeDir 1))
  have hma := hmult fa (fun _ => 0) gX hfa_c continuousOn_const hfa_K hzero_K hzero_norm hfa_bd hgX_sob
  have hmb := hmult fb (fun _ => 0) gX hfb_c continuousOn_const hfb_K hzero_K hzero_norm hfb_bd hgX_sob
  -- Combine `Φ(fb) - Φ(fa) = (Φ(fb) - Φ(0)) - (Φ(fa) - Φ(0))` on `ball z_ref (r_τ / 8)`
  have hdiff_s : ∀ j, IsChartSobolev (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
      ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
        tubeOpCoeff F_r C_r s_ref A a (y 0, fa y)) (gX y)) j) := fun j => by
    have h := sob_sub isOpen_ball (hmb.1 j) (hma.1 j)
    convert h using 1
    funext y
    simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply]
    ring
  have hdiff_bd : (∑ j, chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
      ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
        tubeOpCoeff F_r C_r s_ref A a (y 0, fa y)) (gX y)) j)) ≤
      ENNReal.ofReal ε * ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) := by
    have htri : ∀ j, chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
        ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
          tubeOpCoeff F_r C_r s_ref A a (y 0, fa y)) (gX y)) j) ≤
        chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
          ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
            tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j) +
        chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
          ((tubeOpCoeff F_r C_r s_ref A a (y 0, fa y) -
            tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j) := fun j => by
      have heq : (fun y => ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
          tubeOpCoeff F_r C_r s_ref A a (y 0, fa y)) (gX y)) j) =
        fun y => ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
          tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j +
          (-(((tubeOpCoeff F_r C_r s_ref A a (y 0, fa y) -
            tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j)) := by
        funext y; simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply]; ring
      rw [heq]
      have hneg_s : IsChartSobolev (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
          -(((tubeOpCoeff F_r C_r s_ref A a (y 0, fa y) -
            tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j)) := by
        have h0 : IsChartSobolev (ball z_ref (r_τ / 8)) (k - 1) 2 (fun _ => (0 : ℝ)) :=
          ⟨fun _ _ => 0, fun _ _ => ⟨chartWeakDerivWord_zero_fn isOpen_ball _, Memℒp.zero⟩⟩
        simpa using sob_sub isOpen_ball h0 (hma.1 j)
      have hneg_eq : chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
          -(((tubeOpCoeff F_r C_r s_ref A a (y 0, fa y) -
            tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j)) =
          chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
            ((tubeOpCoeff F_r C_r s_ref A a (y 0, fa y) -
              tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j) := by
        have hsm := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul
          (ball z_ref (r_τ / 8)) isOpen_ball (k - 1) 2 two_exp2 (-1 : ℝ) _ (hma.1 j)
        rw [enorm_real isOpen_ball hneg_s, enorm_real isOpen_ball (hma.1 j)]
        have : (fun y => -(((tubeOpCoeff F_r C_r s_ref A a (y 0, fa y) -
            tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j)) =
          fun y => (-1 : ℝ) * (((tubeOpCoeff F_r C_r s_ref A a (y 0, fa y) -
            tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j) := by funext y; ring
        rw [this, hsm]; norm_num
      exact (enorm_add isOpen_ball (hmb.1 j) hneg_s).trans (by rw [hneg_eq])
    calc (∑ j, chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
            ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
              tubeOpCoeff F_r C_r s_ref A a (y 0, fa y)) (gX y)) j))
        ≤ (∑ j, chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
            ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
              tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j)) +
          (∑ j, chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
            ((tubeOpCoeff F_r C_r s_ref A a (y 0, fa y) -
              tubeOpCoeff F_r C_r s_ref A a (y 0, 0)) (gX y)) j)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => htri j
      _ ≤ ENNReal.ofReal (ε / 6) * (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => gX y i)) +
          ENNReal.ofReal (ε / 6) * (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => gX y i)) :=
            add_le_add hmb.2 hma.2
      _ = ENNReal.ofReal (ε / 3) * (∑ i, chartSobolevENorm (ball z_ref (r_τ / 4)) (k - 1) 2 (fun y => gX y i)) := by
            rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 2; ring
      _ ≤ ENNReal.ofReal (ε / 3) * (3 * ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i)) :=
            mul_le_mul_left' hgX_norm _
      _ = ENNReal.ofReal ε * ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i) := by
            rw [← mul_assoc]
            congr 1
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by linarith)]
            congr 1; ring
  -- Now shift back by `-c` from `ball z_ref (r_τ / 8)` to `ball !₂[τ, s₀] (r_τ / 8)` and match a.e.
  have hsub42_orig : ball !₂[τ, s₀] (r_τ / 4) ⊆ ball !₂[τ, s₀] (r_τ / 2) := ball_subset_ball (by linarith)
  have hsub84_orig : ball !₂[τ, s₀] (r_τ / 8) ⊆ ball !₂[τ, s₀] (r_τ / 4) := ball_subset_ball (by linarith)
  have hcl42_orig : closure (ball !₂[τ, s₀] (r_τ / 4)) ⊆ ball !₂[τ, s₀] (r_τ / 2) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hae_a' : ∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)),
      Dlog A (y 0) (F_a.liftMap y) (η_a y (planeDir 1)) =
      tubeOpCoeff F_r C_r s_ref A a
        (y 0, pack3 (v_a y) (fderiv ℝ v_a y (planeDir 0)) (fderiv ℝ v_a y (planeDir 1)))
        (pack3 (X_rep y) (fderiv ℝ X_rep y (planeDir 0)) (fderiv ℝ X_rep y (planeDir 1))) := by
    have hξa' : ∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)),
        Dlog A (y 0) (F_a.liftMap y) (ξ_a y) = X_rep y := by
      filter_upwards [hξ_a, hXrep_ae] with y h1 h2; rw [h1, h2]
    exact tubeOpCoeff_ae_eq C_r C_a s_ref A a
      (fun y hy => (hHJ y (hsub42_orig hy)).1) (fun y hy => (hHJ y (hsub42_orig hy)).2.1)
      (fun y hy => ⟨hva_cl y hy, (hu y (hcl42_orig hy)).1⟩)
      (hva_C2.mono hsub42_orig) hXrep_C2 hw_a hξa'
  have hae_b' : ∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)),
      Dlog A (y 0) (F_b.liftMap y) (η_b y (planeDir 1)) =
      tubeOpCoeff F_r C_r s_ref A a
        (y 0, pack3 (v_b y) (fderiv ℝ v_b y (planeDir 0)) (fderiv ℝ v_b y (planeDir 1)))
        (pack3 (X_rep y) (fderiv ℝ X_rep y (planeDir 0)) (fderiv ℝ X_rep y (planeDir 1))) := by
    have hξb' : ∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)),
        Dlog A (y 0) (F_b.liftMap y) (ξ_b y) = X_rep y := by
      filter_upwards [hξ_b, hXrep_ae] with y h1 h2; rw [h1, h2]
    exact tubeOpCoeff_ae_eq C_r C_b s_ref A a
      (fun y hy => (hHJ y (hsub42_orig hy)).2.2.1) (fun y hy => (hHJ y (hsub42_orig hy)).2.2.2)
      (fun y hy => ⟨hvb_cl y hy, (hu y (hcl42_orig hy)).2⟩)
      (hvb_C2.mono hsub42_orig) hXrep_C2 hw_b hξb'
  have hpre8_neg : (fun y : PlaneCoord => y + -c) ⁻¹' ball z_ref (r_τ / 8) = ball !₂[τ, s₀] (r_τ / 8) := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm]
    have : y + -c - z_ref = y - !₂[τ, s₀] := by rw [← hz_eq]; abel
    rw [this]
  have hfderiv_shift : ∀ (f : PlaneCoord → Fin A.n → ℝ) (y : PlaneCoord),
      fderiv ℝ (fun w => f (w + c)) (y + -c) = fderiv ℝ f y := fun f y => by
    rw [fderiv_comp_add_right c, neg_add_cancel_right]
  have hae_diff : ∀ j : Fin A.n,
      (fun y => ((tubeOpCoeff F_r C_r s_ref A a ((y + -c) 0, fb (y + -c)) -
        tubeOpCoeff F_r C_r s_ref A a ((y + -c) 0, fa (y + -c))) (gX (y + -c))) j) =ᵐ[
          volume.restrict (ball !₂[τ, s₀] (r_τ / 8))]
      (fun y => (Dlog A (y 0) (F_b.liftMap y) (η_b y (planeDir 1)) -
        Dlog A (y 0) (F_a.liftMap y) (η_a y (planeDir 1))) j) := by
    intro j
    have ha8 := ae_restrict_of_ae_restrict_of_subset hsub84_orig hae_a'
    have hb8 := ae_restrict_of_ae_restrict_of_subset hsub84_orig hae_b'
    filter_upwards [ha8, hb8] with y hya hyb
    have hy0 : (y + -c) 0 = y 0 := by simp [c]
    have hfa_y : fa (y + -c) = pack3 (v_a y) (fderiv ℝ v_a y (planeDir 0)) (fderiv ℝ v_a y (planeDir 1)) := by
      simp only [fa, neg_add_cancel_right]; rw [hfderiv_shift v_a y]
    have hfb_y : fb (y + -c) = pack3 (v_b y) (fderiv ℝ v_b y (planeDir 0)) (fderiv ℝ v_b y (planeDir 1)) := by
      simp only [fb, neg_add_cancel_right]; rw [hfderiv_shift v_b y]
    have hgX_y : gX (y + -c) = pack3 (X_rep y) (fderiv ℝ X_rep y (planeDir 0)) (fderiv ℝ X_rep y (planeDir 1)) := by
      simp only [gX, Xs, neg_add_cancel_right]; rw [hfderiv_shift X_rep y]
    rw [hy0, hfa_y, hfb_y, hgX_y, hya, hyb]
    rfl
  refine ⟨fun j => ?_, ?_⟩
  · have hsh := sob_shift isOpen_ball (-c) (hdiff_s j)
    rw [hpre8_neg] at hsh
    obtain ⟨G, hG⟩ := hsh
    exact ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ (hae_diff j) _).1 (hG ab hab).1, (hG ab hab).2⟩⟩
  · have hsum_eq : ∀ j : Fin A.n,
        chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 8)) (k - 1) 2 (fun y =>
          (Dlog A (y 0) (F_b.liftMap y) (η_b y (planeDir 1)) -
           Dlog A (y 0) (F_a.liftMap y) (η_a y (planeDir 1))) j) =
        chartSobolevENorm (ball z_ref (r_τ / 8)) (k - 1) 2 (fun y =>
          ((tubeOpCoeff F_r C_r s_ref A a (y 0, fb y) -
            tubeOpCoeff F_r C_r s_ref A a (y 0, fa y)) (gX y)) j) := by
      intro j
      have h1 := FloerEndMap.Topo.enorm_congr (k := k - 1) (hae_diff j).symm
      have h2 := enorm_shift_ball isOpen_ball (-c) (hdiff_s j)
      rw [hpre8_neg] at h2
      exact h1.trans h2
    change (∑ j, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 8)) (k - 1) 2 (fun y =>
      (Dlog A (y 0) (F_b.liftMap y) (η_b y (planeDir 1)) -
       Dlog A (y 0) (F_a.liftMap y) (η_a y (planeDir 1))) j)) ≤ _
    simp_rw [hsum_eq]
    exact hdiff_bd

end CommutatorBound

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeOp

end

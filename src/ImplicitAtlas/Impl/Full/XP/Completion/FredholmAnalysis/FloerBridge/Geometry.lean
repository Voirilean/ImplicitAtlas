import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

/-!
# Geometry of an EL04 presentation of a Floer cylinder

Pardon, arXiv:1309.2370v6, C.4 (pp. 172–174): periodic lifts of the cylinder, the local smooth
inverses of the core lifts and the transport of null sets through them.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal Topology ContDiff Manifold

/-! ### Integer periods -/

def shift (n : ℤ) (y : PlaneCoord) : PlaneCoord := y + (n : ℝ) • planeDir 0

def fund (y : PlaneCoord) : PlaneCoord := shift (-⌊y 0⌋) y

@[simp] theorem shift_apply_zero (n : ℤ) (y : PlaneCoord) : shift n y 0 = y 0 + n := by
  show y 0 + (n : ℝ) * (planeDir 0 : PlaneCoord) 0 = y 0 + n
  simp [planeDir]

@[simp] theorem shift_apply_one (n : ℤ) (y : PlaneCoord) : shift n y 1 = y 1 := by
  show y 1 + (n : ℝ) * (planeDir 0 : PlaneCoord) 1 = y 1
  simp [planeDir]

theorem shift_shift (m n : ℤ) (y : PlaneCoord) : shift m (shift n y) = shift (m + n) y := by
  unfold shift
  push_cast
  rw [add_smul]
  abel

@[simp] theorem shift_zero_int (y : PlaneCoord) : shift 0 y = y := by simp [shift]

theorem shift_neg_shift (n : ℤ) (y : PlaneCoord) : shift (-n) (shift n y) = y := by
  rw [shift_shift, neg_add_cancel, shift_zero_int]

theorem shift_shift_neg (n : ℤ) (y : PlaneCoord) : shift n (shift (-n) y) = y := by
  rw [shift_shift, add_neg_cancel, shift_zero_int]

theorem shift_one_eq (y : PlaneCoord) : shift 1 y = y + planeDir 0 := by simp [shift]

theorem continuous_shift (n : ℤ) : Continuous (shift n) := continuous_id.add continuous_const

theorem contDiff_shift (n : ℤ) (r : ℕ) : ContDiff ℝ r (shift n) := contDiff_id.add contDiff_const

theorem fund_shift (n : ℤ) (y : PlaneCoord) : fund (shift n y) = fund y := by
  unfold fund
  rw [shift_shift]
  congr 1
  rw [shift_apply_zero, Int.floor_add_int]
  ring

theorem fund_add_period (y : PlaneCoord) : fund (y + planeDir 0) = fund y := by
  rw [← shift_one_eq, fund_shift]

@[simp] theorem fund_apply_one (y : PlaneCoord) : fund y 1 = y 1 := shift_apply_one _ _

theorem measurePreserving_shift (n : ℤ) : MeasurePreserving (shift n) volume volume :=
  measurePreserving_add_right volume _

theorem volume_shift_preimage {s : Set PlaneCoord} (hs : volume s = 0) (n : ℤ) :
    volume (shift n ⁻¹' s) = 0 :=
  (measurePreserving_shift n).quasiMeasurePreserving.preimage_null hs

theorem ae_shiftAll {P : PlaneCoord → Prop} (h : ∀ᵐ y : PlaneCoord, P y) :
    ∀ᵐ y : PlaneCoord, ∀ n : ℤ, P (shift n y) :=
  ae_all_iff.2 fun n => (measurePreserving_shift n).quasiMeasurePreserving.ae h

theorem ae_periodic_shift {α : Type*} {f : PlaneCoord → α} (h : IsPeriodicAE f) :
    ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (shift n y) = f y := by
  filter_upwards [ae_shiftAll h] with y hy n
  have step : ∀ k : ℤ, f (shift (k + 1) y) = f (shift k y) := by
    intro k
    have e : shift (k + 1) y = shift k y + planeDir 0 := by
      rw [← shift_one_eq, shift_shift, add_comm]
    rw [e]
    exact hy k
  induction n using Int.induction_on with
  | hz => rw [shift_zero_int]
  | hp i ih => rw [step, ih]
  | hn i ih =>
    rw [← step (-(i : ℤ) - 1), sub_add_cancel]
    exact ih

/-! ### The lifted cylinder -/

theorem liftMap_shift (X : FloerCylinderInput) (n : ℤ) (y : PlaneCoord) :
    X.liftMap (shift n y) = X.liftMap y := by
  have h := (Tube.outward_periodic X.map true).zsmul n y
  have e : shift n y = y + n • planeDir 0 := by rw [shift, Int.cast_smul_eq_zsmul]
  rw [e]
  exact h

theorem continuous_liftMap (X : FloerCylinderInput) : Continuous X.liftMap :=
  Tube.outward_cont X.map true

theorem reflectAt_apply_zero (b : Bool) (y : PlaneCoord) : reflectAt b y 0 = y 0 := by
  cases b with
  | true => rfl
  | false =>
    show y 0 - (2 * y 1) * (planeDir 1 : PlaneCoord) 0 = y 0
    simp [planeDir]

theorem reflectAt_apply_one (b : Bool) (y : PlaneCoord) :
    reflectAt b y 1 = if b then y 1 else -(y 1) := by
  cases b with
  | true => rfl
  | false =>
    show y 1 - (2 * y 1) * (planeDir 1 : PlaneCoord) 1 = -(y 1)
    simp [planeDir]
    ring

theorem reflect_reflect (b : Bool) (y : PlaneCoord) : reflectAt b (reflectAt b y) = y := by
  ext i
  fin_cases i
  · show reflectAt b (reflectAt b y) 0 = y 0
    rw [reflectAt_apply_zero, reflectAt_apply_zero]
  · show reflectAt b (reflectAt b y) 1 = y 1
    rw [reflectAt_apply_one, reflectAt_apply_one]
    cases b <;> simp

theorem liftMap_reflect (X : FloerCylinderInput) (b : Bool) (y : PlaneCoord) :
    X.liftMap (reflectAt b y) = X.map.outward b y := by
  show X.map.u (((reflectAt b y 0 : ℝ) : FloerTime),
    if true then reflectAt b y 1 else -(reflectAt b y 1)) = _
  rw [reflectAt_apply_zero, if_pos rfl, reflectAt_apply_one]
  rfl

/-! ### Patches -/

theorem exists_patch (X : FloerCylinderInput) (z : PlaneCoord) :
    ∃ P : FloerPatch X, z ∈ P.region ∧ P.base = X.liftMap z := by
  haveI := X.target.σ.finite
  haveI := X.target.σ.manifold
  set s : Set PlaneCoord := X.liftMap ⁻¹' (extChartAt X.target.I (X.liftMap z)).source with hs
  have hso : IsOpen s := (isOpen_extChartAt_source (I := X.target.I) _).preimage
    (continuous_liftMap X)
  have hzs : z ∈ s := mem_extChartAt_source (I := X.target.I) _
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hso z hzs
  have hcl : closure (Metric.ball z (r / 2)) ⊆ s :=
    (Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith))).trans hrs
  have hcpt : IsCompact (closure (Metric.ball z (r / 2))) :=
    (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  exact ⟨⟨X.liftMap z, Module.finrank ℝ X.target.E,
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm,
    Metric.ball z (r / 2), Metric.isOpen_ball, hcpt, fun y hy => hcl hy⟩,
    Metric.mem_ball_self (by linarith), rfl⟩

theorem exists_cover (X : FloerCylinderInput) (N : ℝ) :
    ∃ (m : ℕ) (patch : Fin m → FloerPatch X),
      {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ N} ⊆ ⋃ j, (patch j).region := by
  set K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ N} with hK
  have hKc : IsCompact K := by
    have himg : IsCompact ((fun p : ℝ × ℝ => Tube.pt p.1 p.2) '' (Icc 0 1 ×ˢ Icc (-N) N)) :=
      (isCompact_Icc.prod isCompact_Icc).image (by
        unfold Tube.pt
        exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
    have hclosed : IsClosed K :=
      (isClosed_le continuous_const Tube.cont0).inter
        ((isClosed_le Tube.cont0 continuous_const).inter
          (isClosed_le (continuous_abs.comp Tube.cont1) continuous_const))
    refine himg.of_isClosed_subset hclosed fun y hy => ?_
    refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.1 hy.2.2⟩, ?_⟩
    ext i
    fin_cases i
    · exact Tube.pt_zero _ _
    · exact Tube.pt_one _ _
  choose P hP _ using exists_patch X
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun z => (P z).region)
    (fun z => (P z).isOpen_region) (fun z _ => mem_iUnion.2 ⟨z, hP z⟩)
  refine ⟨t.card, fun j => P (t.equivFin.symm j).1, fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 (ht hy)
  obtain ⟨hzt, hyz⟩ := mem_iUnion.1 hz
  refine mem_iUnion.2 ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
  simpa using hyz

/-! ### Local smooth inverses of a lift modulo the period -/

structure LocalLift (lift : PlaneCoord → PlaneCoord) (U : Set PlaneCoord) where
  V : Set PlaneCoord
  f : PlaneCoord → PlaneCoord
  g : PlaneCoord → PlaneCoord
  isOpen_V : IsOpen V
  V_sub : V ⊆ U
  smooth_f : ∀ r : ℕ, ContDiffOn ℝ r f V
  isOpen_image : IsOpen (f '' V)
  smooth_g : ∀ r : ℕ, ContDiffOn ℝ r g (f '' V)
  left_inv : LeftInvOn g f V
  lift_eq : ∀ z ∈ V, ∃ m : ℤ, lift z = shift m (f z)

namespace LocalLift

variable {lift : PlaneCoord → PlaneCoord} {U : Set PlaneCoord} (L : LocalLift lift U)

theorem g_mem {y : PlaneCoord} (hy : y ∈ L.f '' L.V) : L.g y ∈ L.V := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [L.left_inv hz]
  exact hz

theorem f_g {y : PlaneCoord} (hy : y ∈ L.f '' L.V) : L.f (L.g y) = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [L.left_inv hz]

theorem lift_g {y : PlaneCoord} (hy : y ∈ L.f '' L.V) : ∃ m : ℤ, lift (L.g y) = shift m y := by
  obtain ⟨m, hm⟩ := L.lift_eq _ (L.g_mem hy)
  exact ⟨m, by rw [hm, L.f_g hy]⟩

theorem image_g : L.g '' (L.f '' L.V) = L.V := by
  rw [image_image]
  exact (image_congr fun z hz => L.left_inv hz).trans (image_id' _)

/-- The inverse branch is a smooth chart change (the hypothesis of the Sobolev pullback). -/
theorem chartInverse :
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse (L.f '' L.V) L.g := by
  refine ⟨?_, L.f, ?_, fun y hy => L.f_g hy⟩
  · rw [L.image_g]; exact L.isOpen_V
  · rw [L.image_g]; exact L.smooth_f

def restrict (W : Set PlaneCoord) (hW : IsOpen W) (W' : Set PlaneCoord) (hsub : W ∩ L.V ⊆ W') :
    LocalLift lift W' where
  V := W ∩ L.V
  f := L.f
  g := L.g
  isOpen_V := hW.inter L.isOpen_V
  V_sub := hsub
  smooth_f r := (L.smooth_f r).mono inter_subset_right
  isOpen_image := by
    have e : L.f '' (W ∩ L.V) = L.f '' L.V ∩ L.g ⁻¹' W := by
      ext y
      constructor
      · rintro ⟨z, ⟨hzW, hzV⟩, rfl⟩
        exact ⟨⟨z, hzV, rfl⟩, by rw [mem_preimage, L.left_inv hzV]; exact hzW⟩
      · rintro ⟨hy, hg⟩
        exact ⟨L.g y, ⟨hg, L.g_mem hy⟩, L.f_g hy⟩
    rw [e]
    exact (L.smooth_g 0).continuousOn.isOpen_inter_preimage L.isOpen_image hW
  smooth_g r := (L.smooth_g r).mono (image_subset _ inter_subset_right)
  left_inv := L.left_inv.mono inter_subset_right
  lift_eq z hz := L.lift_eq z hz.2

def translate (k : ℤ) : LocalLift lift U where
  V := L.V
  f z := shift k (L.f z)
  g w := L.g (shift (-k) w)
  isOpen_V := L.isOpen_V
  V_sub := L.V_sub
  smooth_f r := (contDiff_shift k r).comp_contDiffOn (L.smooth_f r)
  isOpen_image := by
    have e : (fun z => shift k (L.f z)) '' L.V = shift (-k) ⁻¹' (L.f '' L.V) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (shift_neg_shift k _).symm⟩
      · rintro ⟨z, hz, h⟩
        exact ⟨z, hz, by show shift k (L.f z) = y; rw [h, shift_shift_neg]⟩
    rw [e]
    exact L.isOpen_image.preimage (continuous_shift _)
  smooth_g r := by
    refine (L.smooth_g r).comp (contDiff_shift (-k) r).contDiffOn ?_
    rintro y ⟨z, hz, rfl⟩
    rw [shift_neg_shift]
    exact ⟨z, hz, rfl⟩
  left_inv z hz := by
    show L.g (shift (-k) (shift k (L.f z))) = z
    rw [shift_neg_shift]
    exact L.left_inv hz
  lift_eq z hz := by
    obtain ⟨m, hm⟩ := L.lift_eq z hz
    exact ⟨m - k, by rw [hm, shift_shift, sub_add_cancel]⟩

end LocalLift

section Smooth

variable {lift : PlaneCoord → PlaneCoord} {dlift : PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord)}
  {U : Set PlaneCoord}

/-- Every smooth branch has the recorded derivative: branches differ locally by a period. -/
theorem branch_fderiv (hs : IsSmoothLiftModPeriod U lift dlift) {y : PlaneCoord}
    {V : Set PlaneCoord} {f : PlaneCoord → PlaneCoord}
    (hf : IsLiftBranchModPeriod lift y V f) (hVU : V ⊆ U) {z : PlaneCoord} (hz : z ∈ V) :
    fderiv ℝ f z = dlift z := by
  obtain ⟨hVo, -, hsm, hmod⟩ := hf
  obtain ⟨V₂, f₂, ⟨hV₂, hz₂, hsm₂, hmod₂⟩, -, hd⟩ := hs z (hVU hz)
  rw [← hd]
  set d : PlaneCoord → PlaneCoord := fun w => f w - f₂ w with hdd
  have hW : V ∩ V₂ ∈ 𝓝 z := (hVo.inter hV₂).mem_nhds ⟨hz, hz₂⟩
  have hint : ∀ w ∈ V ∩ V₂, (∃ k : ℤ, d w 0 = k) ∧ d w 1 = 0 := by
    intro w hw
    obtain ⟨m, hm⟩ := hmod w hw.1
    obtain ⟨m₂, hm₂⟩ := hmod₂ w hw.2
    have e : d w = shift (m₂ - m) 0 := by
      have h1 : f w + (m : ℝ) • planeDir 0 = f₂ w + (m₂ : ℝ) • planeDir 0 := by
        rw [← hm, ← hm₂]
      show f w - f₂ w = 0 + ((m₂ - m : ℤ) : ℝ) • planeDir 0
      push_cast
      rw [sub_smul, zero_add]
      rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]
    rw [e]
    exact ⟨⟨m₂ - m, by rw [shift_apply_zero]; simp⟩, by rw [shift_apply_one]; rfl⟩
  have hcont : ContinuousAt (fun w => d w 0) z := by
    have h1 : ContinuousAt d z :=
      (hsm.continuousOn.continuousAt (hVo.mem_nhds hz)).sub
        (hsm₂.continuousOn.continuousAt (hV₂.mem_nhds hz₂))
    exact (Tube.cont0.continuousAt).comp h1
  have hnear : ∀ᶠ w in 𝓝 z, dist (d w 0) (d z 0) < 1 :=
    hcont.tendsto (Metric.ball_mem_nhds _ one_pos)
  have heq : f =ᶠ[𝓝 z] fun w => f₂ w + d z := by
    filter_upwards [hW, hnear] with w hw h1
    have e0 : d w 0 = d z 0 := by
      obtain ⟨k, hk⟩ := (hint w hw).1
      obtain ⟨l, hl⟩ := (hint z ⟨hz, hz₂⟩).1
      rw [hk, hl] at h1 ⊢
      rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at h1
      have : |k - l| < 1 := by exact_mod_cast h1
      have : k = l := by
        have := Int.abs_lt_one_iff.1 this
        omega
      rw [this]
    have e1 : d w 1 = d z 1 := by rw [(hint w hw).2, (hint z ⟨hz, hz₂⟩).2]
    have e : d w = d z := by
      ext i
      fin_cases i
      · exact e0
      · exact e1
    show f w = f₂ w + d z
    rw [← e]
    simp [hdd]
  rw [heq.fderiv_eq, fderiv_add_const]

theorem localLift_of_branch {V1 : Set PlaneCoord} {f : PlaneCoord → PlaneCoord}
    (hV1 : IsOpen V1) (hVU : V1 ⊆ U) (hsm : ContDiffOn ℝ ∞ f V1)
    (hmod : ∀ z ∈ V1, ∃ m : ℤ, lift z = f z + (m : ℝ) • planeDir 0)
    (hbij : ∀ z ∈ V1, Function.Bijective (fderiv ℝ f z)) {z0 : PlaneCoord} (hz1 : z0 ∈ V1) :
    ∃ L : LocalLift lift U, z0 ∈ L.V ∧ L.f = f := by
  have hat : ∀ z ∈ V1, ∀ r : ℕ, ContDiffAt ℝ r f z := fun z hz r =>
    (hsm.contDiffAt (hV1.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  have hder : ∀ z ∈ V1, ∃ e : PlaneCoord ≃L[ℝ] PlaneCoord,
      HasFDerivAt f (e : PlaneCoord →L[ℝ] PlaneCoord) z := by
    intro z hz
    let e : PlaneCoord ≃L[ℝ] PlaneCoord := (LinearEquiv.ofBijective
      (fderiv ℝ f z : PlaneCoord →ₗ[ℝ] PlaneCoord) (hbij z hz)).toContinuousLinearEquiv
    have ee : (e : PlaneCoord →L[ℝ] PlaneCoord) = fderiv ℝ f z :=
      ContinuousLinearMap.ext fun _ => rfl
    refine ⟨e, ?_⟩
    rw [ee]
    exact ((hat z hz 1).differentiableAt le_rfl).hasFDerivAt
  obtain ⟨e0, he0⟩ := hder z0 hz1
  have hstrict : HasStrictFDerivAt f (e0 : PlaneCoord →L[ℝ] PlaneCoord) z0 :=
    (hat z0 hz1 1).hasStrictFDerivAt' he0 le_rfl
  set φ := hstrict.toPartialHomeomorph f with hφ
  have hcoe : (φ : PlaneCoord → PlaneCoord) = f := hstrict.toPartialHomeomorph_coe
  set V := φ.source ∩ V1 with hV
  have hVo : IsOpen V := φ.open_source.inter hV1
  have hzV : z0 ∈ V := ⟨hstrict.mem_toPartialHomeomorph_source, hz1⟩
  have himg : IsOpen (f '' V) := by
    rw [← hcoe]
    exact φ.isOpen_image_of_subset_source hVo inter_subset_left
  have hli : LeftInvOn φ.symm f V := fun z hz => by
    rw [← hcoe]
    exact φ.left_inv hz.1
  have hsg : ∀ r : ℕ, ContDiffOn ℝ r φ.symm (f '' V) := by
    rintro r w ⟨z, hz, rfl⟩
    apply ContDiffAt.contDiffWithinAt
    have hzz : φ.symm (f z) = z := hli hz
    have hzt : f z ∈ φ.target := by
      rw [← hcoe]
      exact φ.map_source hz.1
    obtain ⟨e, he⟩ := hder z hz.2
    refine φ.contDiffAt_symm (f₀' := e) hzt ?_ ?_
    · rw [hzz, hcoe]; exact he
    · rw [hzz, hcoe]; exact hat z hz.2 r
  exact ⟨⟨V, f, φ.symm, hVo, inter_subset_right.trans hVU,
    fun r => fun z hz => (hat z hz.2 r).contDiffWithinAt, himg, hsg, hli,
    fun z hz => hmod z hz.2⟩, hzV, rfl⟩

theorem exists_localLift (hU : IsOpen U) (hs : IsSmoothLiftModPeriod U lift dlift)
    (hbij : ∀ y ∈ U, Function.Bijective (dlift y)) {z0 : PlaneCoord} (hz0 : z0 ∈ U) :
    ∃ L : LocalLift lift U, z0 ∈ L.V := by
  obtain ⟨V1, f, hbr, hVU, -⟩ := hs z0 hz0
  obtain ⟨hV1, hz1, hsm, hmod⟩ := hbr
  have hfd : ∀ z ∈ V1, Function.Bijective (fderiv ℝ f z) := fun z hz => by
    rw [branch_fderiv hs ⟨hV1, hz1, hsm, hmod⟩ hVU hz]
    exact hbij z (hVU hz)
  obtain ⟨L, hL, -⟩ := localLift_of_branch hV1 hVU hsm hmod hfd hz1
  exact ⟨L, hL⟩

/-- Countably many local inverses cover the domain. -/
theorem exists_countable_cover (hU : IsOpen U) (hs : IsSmoothLiftModPeriod U lift dlift)
    (hbij : ∀ y ∈ U, Function.Bijective (dlift y)) :
    ∃ T : Set (LocalLift lift U), T.Countable ∧ U ⊆ ⋃ L ∈ T, L.V := by
  have h : ∀ z : U, ∃ L : LocalLift lift U, (z : PlaneCoord) ∈ L.V := fun z =>
    exists_localLift hU hs hbij z.2
  choose L hL using h
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun z : U => (L z).V)
    (fun z => (L z).isOpen_V)
  refine ⟨L '' T, hT.image L, fun z hz => ?_⟩
  have hz' : z ∈ ⋃ i, (L i).V := mem_iUnion.2 ⟨⟨z, hz⟩, hL ⟨z, hz⟩⟩
  rw [← hTu] at hz'
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
  obtain ⟨hiT, hzi⟩ := mem_iUnion.1 hi
  exact mem_iUnion₂.2 ⟨L i, mem_image_of_mem L hiT, hzi⟩

/-- Statements valid a.e. on the plane pull back along the lift. -/
theorem ae_comp_lift (hU : IsOpen U) (hs : IsSmoothLiftModPeriod U lift dlift)
    (hbij : ∀ y ∈ U, Function.Bijective (dlift y)) {R : PlaneCoord → Prop}
    (hR : ∀ᵐ y : PlaneCoord, R y) :
    ∀ᵐ z ∂(volume.restrict U), ∀ m : ℤ, R (shift m (lift z)) := by
  rw [ae_restrict_iff' hU.measurableSet, ae_iff]
  obtain ⟨T, hT, hcov⟩ := exists_countable_cover hU hs hbij
  have hM : volume {y | ¬ R y} = 0 := ae_iff.1 hR
  have hsub : {z | ¬ (z ∈ U → ∀ m : ℤ, R (shift m (lift z)))} ⊆
      ⋃ L ∈ T, ⋃ m : ℤ, L.g '' (L.f '' L.V ∩ shift m ⁻¹' {y | ¬ R y}) := by
    intro z hz
    simp only [mem_setOf_eq, Classical.not_imp, not_forall] at hz
    obtain ⟨hzU, m, hm⟩ := hz
    obtain ⟨L, hLT, hzL⟩ := mem_iUnion₂.1 (hcov hzU)
    obtain ⟨k, hk⟩ := L.lift_eq z hzL
    refine mem_iUnion₂.2 ⟨L, hLT, mem_iUnion.2 ⟨m + k, L.f z, ⟨⟨z, hzL, rfl⟩, ?_⟩,
      L.left_inv hzL⟩⟩
    show ¬ R (shift (m + k) (L.f z))
    rw [← shift_shift, ← hk]
    exact hm
  refine measure_mono_null hsub ((measure_biUnion_null_iff hT).2 fun L _ =>
    measure_iUnion_null fun m => ?_)
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (measure_mono_null inter_subset_right (volume_shift_preimage hM m))
  exact ((L.smooth_g 1).differentiableOn le_rfl).mono inter_subset_left

/-- Statements valid a.e. on the domain of the lift push forward to the plane. -/
theorem ae_lift_image (hU : IsOpen U) (hs : IsSmoothLiftModPeriod U lift dlift)
    (hbij : ∀ y ∈ U, Function.Bijective (dlift y)) {Q : PlaneCoord → Prop}
    (hQ : ∀ᵐ z ∂(volume.restrict U), Q z) :
    ∀ᵐ y : PlaneCoord, ∀ z ∈ U, ∀ m : ℤ, y = shift m (lift z) → Q z := by
  rw [ae_restrict_iff' hU.measurableSet] at hQ
  have hN : volume {z | ¬ (z ∈ U → Q z)} = 0 := ae_iff.1 hQ
  set N : Set PlaneCoord := {z | ¬ (z ∈ U → Q z)} with hNd
  obtain ⟨T, hT, hcov⟩ := exists_countable_cover hU hs hbij
  rw [ae_iff]
  have hsub : {y | ¬ ∀ z ∈ U, ∀ m : ℤ, y = shift m (lift z) → Q z} ⊆
      ⋃ L ∈ T, ⋃ m : ℤ, shift (-m) ⁻¹' (L.f '' (N ∩ L.V)) := by
    intro y hy
    simp only [mem_setOf_eq, not_forall] at hy
    obtain ⟨z, hzU, m, hym, hQz⟩ := hy
    obtain ⟨L, hLT, hzL⟩ := mem_iUnion₂.1 (hcov hzU)
    obtain ⟨k, hk⟩ := L.lift_eq z hzL
    refine mem_iUnion₂.2 ⟨L, hLT, mem_iUnion.2 ⟨m + k, z, ⟨?_, hzL⟩, ?_⟩⟩
    · exact fun h => hQz (h hzU)
    · show L.f z = shift (-(m + k)) y
      rw [hym, hk, shift_shift m k, shift_neg_shift]
  refine measure_mono_null hsub ((measure_biUnion_null_iff hT).2 fun L _ =>
    measure_iUnion_null fun m => volume_shift_preimage ?_ _)
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (measure_mono_null inter_subset_left hN)
  exact ((L.smooth_f 1).differentiableOn le_rfl).mono inter_subset_right

end Smooth

/-- A local inverse of a smooth map with invertible derivative. -/
theorem exists_diffeoLift {U : Set PlaneCoord} {f : PlaneCoord → PlaneCoord} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ f z))
    {z0 : PlaneCoord} (hz0 : z0 ∈ U) : ∃ L : LocalLift f U, z0 ∈ L.V ∧ L.f = f :=
  localLift_of_branch hU Subset.rfl hf (fun z _ => ⟨0, by simp⟩) hbij hz0

/-! ### The end strips of a dictionary -/

section Ends

variable {X : FloerCylinderInput} {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : CylindricalEllipticData ι} (dict : FloerEL04Dictionary X D)

/-- The end `b` of the dictionary. -/
def endD (b : Bool) : CylindricalEnd ι D.S := D.endData (dict.endIdx b)

def reg (b : Bool) : CylinderRegion := (endD dict b).region

def sig (b : Bool) : ℝ := if b then (endD dict true).start else -(endD dict false).start

theorem reg_true : reg dict true = .positive (endD dict true).start := by
  unfold reg CylindricalEnd.region endD
  rw [dict.positive_end]
  rfl

theorem reg_false : reg dict false = .negative (endD dict false).start := by
  unfold reg CylindricalEnd.region endD
  rw [dict.negative_end]
  rfl

theorem mem_strip (b : Bool) (y : PlaneCoord) :
    y ∈ (reg dict b).strip ↔ sig dict b < reflectAt b y 1 := by
  cases b with
  | true =>
    rw [reg_true]
    exact Iff.rfl
  | false =>
    rw [reg_false, reflectAt_apply_one]
    show y 1 < (endD dict false).start ↔ -(endD dict false).start < -(y 1)
    exact neg_lt_neg_iff.symm

theorem distance_eq (b : Bool) (y : PlaneCoord) :
    (reg dict b).distance y = reflectAt b y 1 - sig dict b := by
  cases b with
  | true =>
    rw [reg_true]
    rfl
  | false =>
    rw [reg_false, reflectAt_apply_one]
    show (endD dict false).start - y 1 = -(y 1) - -(endD dict false).start
    ring

theorem strip_shift (b : Bool) (n : ℤ) (y : PlaneCoord) :
    shift n y ∈ (reg dict b).strip ↔ y ∈ (reg dict b).strip := by
  rw [mem_strip, mem_strip, reflectAt_apply_one, reflectAt_apply_one, shift_apply_one]

theorem distance_shift (r : CylinderRegion) (n : ℤ) (y : PlaneCoord) :
    r.distance (shift n y) = r.distance y :=
  r.distance_add_period y n

theorem strip_false_of_true {y : PlaneCoord} (h : y ∈ (reg dict true).strip) :
    y ∉ (reg dict false).strip :=
  Set.disjoint_left.1 dict.disjoint_strips h

theorem strip_unique {y : PlaneCoord} {b b' : Bool} (h : y ∈ (reg dict b).strip)
    (h' : y ∈ (reg dict b').strip) : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd h (strip_false_of_true dict h')
  · exact absurd h' (strip_false_of_true dict h)
  · rfl

theorem isOpen_reg_strip (b : Bool) : IsOpen (reg dict b).strip := (reg dict b).isOpen_strip

/-- The cut beyond which both ends are in the tubes and the complex structure is constant. -/
theorem exists_cut : ∃ N : ℝ, 0 ≤ N ∧ (∀ b, sig dict b + 1 ≤ N) ∧
    (∀ s, N ≤ s → X.path.J s = X.path.plus) ∧ (∀ s, s ≤ -N → X.path.J s = X.path.minus) := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 X.path.atMinus
  obtain ⟨c, hc⟩ := eventually_atTop.1 X.path.atPlus
  refine ⟨max 0 (max (sig dict true + 1) (max (sig dict false + 1) (max c (-a)))),
    le_max_left _ _, fun b => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · cases b
    · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    · exact le_max_of_le_right (le_max_left _ _)
  · refine (hc s (le_trans ?_ hs)).2
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · refine (ha s ?_).2
    have h : -a ≤ max 0 (max (sig dict true + 1) (max (sig dict false + 1) (max c (-a)))) :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    linarith

theorem inTube_cut {N : ℝ} (hN : ∀ b, sig dict b < N) (b : Bool) :
    X.map.inTube b (dict.tube b) N := by
  intro y hy
  have hmem : reflectAt b y ∈ (reg dict b).strip := by
    rw [mem_strip, reflect_reflect]
    exact lt_of_lt_of_le (hN b) hy
  have h := dict.inTube b _ hmem
  rwa [liftMap_reflect, reflectAt_apply_zero] at h

end Ends

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

end

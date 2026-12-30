import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchCoreStatements
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Basic

/-!
# Refutation of `SectionMatchAgreementAll` on `S¹`

Counterexample at `B = AddCircle (1 : ℝ)`, `n = 1`, `r = 0`, `d = 1`,
`E = Bundle.Trivial S¹ (VFC.Rn 0)`, `s = 0`, `ι = Fin 0`:
`SectionMatchAgreementAll` hardcodes the unadjusted class `D.z 1 rfl` (with `D.gen` fixed positively
by `Frame.proved` and `kappaIso` having sign `+1`), whereas `RegularCase.regularSign 1 0 = -1`
and `chainSign (-1) = +1`, yielding `-1 = +1` in `ℚ`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle Filter
open scoped Manifold ContDiff Topology TensorProduct BigOperators
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000

namespace SectionMatchAgreementRefutation

/-! ## Stage 1: Circle `S¹`, rank-0 bundle, 0-chart atlas, `regularSign 1 0 = -1`, and `FinitePolyhedron` -/

abbrev S1 : Type := AddCircle (1 : ℝ)

instance instFactOnePos : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

local instance (priority := high) instNormedAddCommGroupS1 : NormedAddCommGroup S1 :=
  inferInstanceAs (NormedAddCommGroup (AddCircle (1 : ℝ)))

local instance (priority := high) instMetricS1 : MetricSpace S1 :=
  instNormedAddCommGroupS1.toMetricSpace

local instance (priority := high) instT2S1 : T2Space S1 :=
  @T2Space.mk S1 _ fun x y hxy => by
    have hd : 0 < dist x y := dist_pos.mpr hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd),
      Metric.mem_ball_self (half_pos hd), Set.disjoint_left.mpr fun z hx hy => ?_⟩
    have h1 : dist x z < dist x y / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hx
    have h2 : dist z y < dist x y / 2 := Metric.mem_ball.mp hy
    linarith [dist_triangle x z y]

local instance (priority := high) instT1S1 : T1Space S1 :=
  @T2Space.t1Space S1 _ instT2S1

local instance (priority := high) instCompactS1 : CompactSpace S1 :=
  AddCircle.compactSpace (1 : ℝ)

local instance instSubsingletonRn0 : Subsingleton (VFC.Rn 0) :=
  ⟨fun a b => PiLp.ext fun i => Fin.elim0 i⟩

/-- Wrap a real number into `[-1/2, 1/2)`. -/
def wrapR (t : ℝ) : ℝ := t - ↑⌊t + (1 / 2 : ℝ)⌋

theorem wrapR_add_int (t : ℝ) (k : ℤ) : wrapR (t + k) = wrapR t := by
  unfold wrapR
  have h : ⌊t + (k : ℝ) + (1 / 2 : ℝ)⌋ = ⌊t + (1 / 2 : ℝ)⌋ + k := by
    rw [show t + (k : ℝ) + (1 / 2 : ℝ) = (t + (1 / 2 : ℝ)) + (k : ℝ) by ring]
    exact Int.floor_add_int _ _
  rw [h, Int.cast_add]
  ring

theorem wrapR_mem_Ico (t : ℝ) : wrapR t ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  unfold wrapR
  have h1 : (⌊t + (1 / 2 : ℝ)⌋ : ℝ) ≤ t + (1 / 2 : ℝ) := Int.floor_le _
  have h2 : t + (1 / 2 : ℝ) < (⌊t + (1 / 2 : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith

theorem wrapR_eq_of_abs_lt {t : ℝ} (ht : |t| < 1 / 2) : wrapR t = t := by
  unfold wrapR
  rw [abs_lt] at ht
  have hf : ⌊t + (1 / 2 : ℝ)⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hf, Int.cast_zero, sub_zero]

theorem wrapR_coe (t : ℝ) : ((wrapR t : ℝ) : S1) = (t : S1) := by
  unfold wrapR
  rw [QuotientAddGroup.eq]
  rw [show (-(t - ↑⌊t + (1 / 2 : ℝ)⌋) + t : ℝ) = ↑⌊t + (1 / 2 : ℝ)⌋ by ring]
  exact ⟨⌊t + (1 / 2 : ℝ)⌋, by simp⟩

/-- Wrapped coordinate on `S1 = AddCircle (1 : ℝ)` taking values in `[-1/2, 1/2)`. -/
def wrapS1 (x : S1) : ℝ :=
  Quotient.liftOn' x wrapR fun a b hab => by
    have h : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.leftRel_apply.mp hab
    obtain ⟨k, hk⟩ := h
    have hba : b = a + (k : ℝ) := by
      have : (k : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hk
      linarith
    rw [hba, wrapR_add_int]

@[simp]
theorem wrapS1_coe (t : ℝ) : wrapS1 (t : S1) = wrapR t := rfl

theorem wrapS1_zero : wrapS1 (0 : S1) = 0 := by
  change wrapS1 ((0 : ℝ) : S1) = 0
  rw [wrapS1_coe]
  exact wrapR_eq_of_abs_lt (by norm_num)

theorem wrapS1_mem_Ico (x : S1) : wrapS1 x ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) :=
  Quotient.inductionOn' x wrapR_mem_Ico

theorem coe_wrapS1 (x : S1) : ((wrapS1 x : ℝ) : S1) = x :=
  Quotient.inductionOn' x wrapR_coe

theorem wrapS1_eq_neg_half_iff (x : S1) :
    wrapS1 x = -(1 / 2 : ℝ) ↔ x = ((1 / 2 : ℝ) : S1) := by
  constructor
  · intro h
    have hc := coe_wrapS1 x
    rw [h] at hc
    rw [← hc, QuotientAddGroup.eq]
    refine ⟨1, ?_⟩
    norm_num
  · rintro rfl
    rw [wrapS1_coe]
    unfold wrapR
    have : ⌊(1 / 2 : ℝ) + (1 / 2 : ℝ)⌋ = 1 := by norm_num
    rw [this]
    norm_num

theorem abs_wrapS1_lt_half_iff (x : S1) :
    |wrapS1 x| < 1 / 2 ↔ x ≠ ((1 / 2 : ℝ) : S1) := by
  have hm := wrapS1_mem_Ico x
  rw [abs_lt]
  constructor
  · intro h hx
    have := (wrapS1_eq_neg_half_iff x).mpr hx
    linarith
  · intro hx
    refine ⟨lt_of_le_of_ne hm.1 fun he => hx ((wrapS1_eq_neg_half_iff x).mp he.symm), hm.2⟩

theorem continuousOn_wrapS1 :
    ContinuousOn wrapS1 {y : S1 | y ≠ ((1 / 2 : ℝ) : S1)} := by
  intro y hy
  have hlt : |wrapS1 y| < 1 / 2 := (abs_wrapS1_lt_half_iff y).mpr hy
  rw [abs_lt] at hlt
  set δ := min (1 / 2 - wrapS1 y) (wrapS1 y + 1 / 2) / 2
  have hδ : 0 < δ := half_pos (lt_min (by linarith) (by linarith))
  have hsub : Set.Ioo (wrapS1 y - δ) (wrapS1 y + δ) ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    intro t ht
    have h1 : δ ≤ (1 / 2 - wrapS1 y) / 2 := by
      exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (wrapS1 y + 1 / 2) / 2 := by
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    constructor <;> linarith [ht.1, ht.2]
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set η := min δ (ε / 2)
  have hη : 0 < η := lt_min hδ (half_pos hε)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηε : η ≤ ε / 2 := min_le_right _ _
  have hUopen : IsOpen ((↑· : ℝ → S1) '' Set.Ioo (wrapS1 y - η) (wrapS1 y + η)) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hyU : y ∈ (↑· : ℝ → S1) '' Set.Ioo (wrapS1 y - η) (wrapS1 y + η) :=
    ⟨wrapS1 y, ⟨by linarith, by linarith⟩, coe_wrapS1 y⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen y hyU
  refine ⟨r, hr, fun z hz => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hball hz
  have ht' : t ∈ Set.Ioo (wrapS1 y - δ) (wrapS1 y + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [wrapS1_coe, wrapR_eq_of_abs_lt (abs_lt.mpr (hsub ht'))]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- Translation chart on `S1` centered at `x`. -/
def s1Chart (x : S1) : PartialHomeomorph S1 (VFC.Rn 1) where
  toFun y := EuclideanSpace.single (0 : Fin 1) (wrapS1 (y - x))
  invFun v := x + ((v 0 : ℝ) : S1)
  source := {y : S1 | y ≠ x + ((1 / 2 : ℝ) : S1)}
  target := {v : VFC.Rn 1 | |v 0| < 1 / 2}
  map_source' y hy := by
    change |(EuclideanSpace.single (0 : Fin 1) (wrapS1 (y - x)) : VFC.Rn 1) 0| < 1 / 2
    simp only [EuclideanSpace.single_apply, ite_true]
    exact (abs_wrapS1_lt_half_iff (y - x)).mpr (fun h => hy (by
      calc y = x + (y - x) := (add_sub_cancel x y).symm
        _ = x + ((1 / 2 : ℝ) : S1) := by rw [h]))
  map_target' v hv := by
    change x + ((v 0 : ℝ) : S1) ≠ x + ((1 / 2 : ℝ) : S1)
    intro h
    have h1 : ((v 0 : ℝ) : S1) = ((1 / 2 : ℝ) : S1) := add_left_cancel h
    have h2 := (abs_wrapS1_lt_half_iff ((v 0 : ℝ) : S1)).mp
      (by rw [wrapS1_coe, wrapR_eq_of_abs_lt hv]; exact hv)
    exact h2 h1
  left_inv' y _ := by
    simp only [EuclideanSpace.single_apply, ite_true, coe_wrapS1, add_sub_cancel]
  right_inv' v hv := by
    ext i
    fin_cases i
    simp only [add_sub_cancel_left, wrapS1_coe, EuclideanSpace.single_apply, ite_true]
    exact wrapR_eq_of_abs_lt hv
  open_source := isOpen_compl_singleton
  open_target := isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
    continuous_const
  continuousOn_toFun := by
    have hsub : Continuous (fun y : S1 => y - x) := continuous_id.sub continuous_const
    have hmaps : Set.MapsTo (fun y : S1 => y - x) {y : S1 | y ≠ x + ((1 / 2 : ℝ) : S1)}
        {z : S1 | z ≠ ((1 / 2 : ℝ) : S1)} := by
      intro y hy hz
      apply hy
      have hz' : y - x = ((1 / 2 : ℝ) : S1) := hz
      calc y = x + (y - x) := (add_sub_cancel x y).symm
        _ = x + ((1 / 2 : ℝ) : S1) := by rw [hz']
    have hc : ContinuousOn (fun y : S1 => wrapS1 (y - x)) {y : S1 | y ≠ x + ((1 / 2 : ℝ) : S1)} :=
      continuousOn_wrapS1.comp hsub.continuousOn hmaps
    have hmk : Continuous (fun r : ℝ => (EuclideanSpace.single (0 : Fin 1) r : VFC.Rn 1)) := by
      have : (fun r : ℝ => (EuclideanSpace.single (0 : Fin 1) r : VFC.Rn 1)) =
          (EuclideanSpace.equiv (Fin 1) ℝ).symm ∘ (fun r => fun _ : Fin 1 => r) := by
        funext r
        ext i
        fin_cases i
        simp [EuclideanSpace.single_apply]
      rw [this]
      exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)
    exact hmk.continuousOn.comp hc (Set.mapsTo_univ _ _)
  continuousOn_invFun := by
    refine (continuous_const.add ?_).continuousOn
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

instance instChartedSpaceS1 : ChartedSpace (VFC.Rn 1) S1 where
  atlas := Set.range s1Chart
  chartAt := s1Chart
  mem_chart_source x := by
    change x ≠ x + ((1 / 2 : ℝ) : S1)
    intro h
    have h0 : (0 : S1) = ((1 / 2 : ℝ) : S1) :=
      add_left_cancel (show x + 0 = x + ((1 / 2 : ℝ) : S1) by simpa using h)
    have h1 := (wrapS1_eq_neg_half_iff 0).mpr h0
    rw [wrapS1_zero] at h1
    linarith
  chart_mem_atlas x := ⟨x, rfl⟩

/-- Every chart transition on `S1` is locally a translation, hence smooth with derivative `id`. -/
theorem s1Chart_trans_eventuallyEq (x y : S1) (v : VFC.Rn 1)
    (hv : v ∈ ((s1Chart x).symm.trans (s1Chart y)).source) :
    ∀ᶠ w in 𝓝 v, ((s1Chart x).symm.trans (s1Chart y)) w =
      w + EuclideanSpace.single (0 : Fin 1) (wrapS1 (x + ((v 0 : ℝ) : S1) - y) - v 0) := by
  have hv2 : x + ((v 0 : ℝ) : S1) ≠ y + ((1 / 2 : ℝ) : S1) := hv.2
  have hlt : |wrapS1 (x + ((v 0 : ℝ) : S1) - y)| < 1 / 2 := by
    rw [abs_wrapS1_lt_half_iff]
    intro h
    apply hv2
    calc x + ((v 0 : ℝ) : S1) = y + (x + ((v 0 : ℝ) : S1) - y) := (add_sub_cancel y _).symm
      _ = y + ((1 / 2 : ℝ) : S1) := by rw [h]
  set c := wrapS1 (x + ((v 0 : ℝ) : S1) - y)
  rw [abs_lt] at hlt
  set δ := min (1 / 2 - c) (c + 1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hopen : IsOpen {w : VFC.Rn 1 | |w 0 - v 0| < δ} :=
    isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub continuous_const))
      continuous_const
  filter_upwards [hopen.mem_nhds (by change |v 0 - v 0| < δ; simpa using hδ)] with w hw
  have hw' : |w 0 - v 0| < δ := hw
  have h1 : δ ≤ 1 / 2 - c := min_le_left _ _
  have h2 : δ ≤ c + 1 / 2 := min_le_right _ _
  have hwc : |c + (w 0 - v 0)| < 1 / 2 := by
    rw [abs_lt] at hw' ⊢
    constructor <;> linarith
  have hstep : x + ((w 0 : ℝ) : S1) - y = ((c + (w 0 - v 0) : ℝ) : S1) := by
    have hc : ((c : ℝ) : S1) = x + ((v 0 : ℝ) : S1) - y := coe_wrapS1 _
    rw [QuotientAddGroup.mk_add, hc, QuotientAddGroup.mk_sub]
    abel
  ext i
  fin_cases i
  change (EuclideanSpace.single (0 : Fin 1) (wrapS1 (x + ((w 0 : ℝ) : S1) - y)) : VFC.Rn 1) 0 =
    w 0 + (EuclideanSpace.single (0 : Fin 1) (c - v 0) : VFC.Rn 1) 0
  simp only [EuclideanSpace.single_apply, ite_true]
  rw [hstep, wrapS1_coe, wrapR_eq_of_abs_lt hwc]
  ring

theorem s1_hasGroupoid : HasGroupoid S1 (contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn 1)) where
  compatible := by
    rintro e₁ e₂ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨?_, ?_⟩
    · intro v hv
      have hv' : v ∈ ((s1Chart x).symm.trans (s1Chart y)).source := by
        simpa [modelWithCornersSelf_coe] using hv
      have hev := s1Chart_trans_eventuallyEq x y v hv'
      have hd : ContDiffAt ℝ ∞ (fun w : VFC.Rn 1 =>
          w + EuclideanSpace.single (0 : Fin 1) (wrapS1 (x + ((v 0 : ℝ) : S1) - y) - v 0)) v :=
        contDiffAt_id.add contDiffAt_const
      exact (hd.congr_of_eventuallyEq hev).contDiffWithinAt
    · intro v hv
      have hv' : v ∈ ((s1Chart y).symm.trans (s1Chart x)).source := by
        simpa [modelWithCornersSelf_coe] using hv
      have hev := s1Chart_trans_eventuallyEq y x v hv'
      have hd : ContDiffAt ℝ ∞ (fun w : VFC.Rn 1 =>
          w + EuclideanSpace.single (0 : Fin 1) (wrapS1 (y + ((v 0 : ℝ) : S1) - x) - v 0)) v :=
        contDiffAt_id.add contDiffAt_const
      exact (hd.congr_of_eventuallyEq hev).contDiffWithinAt

instance instIsManifoldS1 : IsManifold 𝓘(ℝ, VFC.Rn 1) ∞ S1 :=
  @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ s1_hasGroupoid

/-- Rank-0 trivial bundle over `S1`. -/
abbrev E0 : S1 → Type := Bundle.Trivial S1 (VFC.Rn 0)

def oB : ∀ x : S1, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn 1) x) (Fin 1) :=
  fun _ => (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation

def oE : ∀ x : S1, Orientation ℝ (E0 x) (Fin 0) :=
  fun _ => (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation

theorem fderiv_s1Chart_trans (x y : S1) (v : VFC.Rn 1)
    (hv : v ∈ ((s1Chart x).symm.trans (s1Chart y)).source) :
    fderiv ℝ ((s1Chart x).symm.trans (s1Chart y)) v = ContinuousLinearMap.id ℝ (VFC.Rn 1) := by
  have hev := s1Chart_trans_eventuallyEq x y v hv
  have h1 : HasFDerivAt (fun w : VFC.Rn 1 =>
      w + EuclideanSpace.single (0 : Fin 1) (wrapS1 (x + ((v 0 : ℝ) : S1) - y) - v 0))
      (ContinuousLinearMap.id ℝ (VFC.Rn 1)) v := by
    simpa using (hasFDerivAt_id v).add (hasFDerivAt_const _ v)
  exact (h1.congr_of_eventuallyEq hev).fderiv

theorem hor_S1 : VFC.orientedPair oB oE := by
  refine ⟨?_, VFC.coherent_trivial (B := S1) 0 (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation⟩
  intro b
  have hconst : ∀ x : ↥(trivializationAt (VFC.Rn 1) (TangentSpace 𝓘(ℝ, VFC.Rn 1)) b).baseSet,
      Orientation.map (Fin 1)
        ((trivializationAt (VFC.Rn 1) (TangentSpace 𝓘(ℝ, VFC.Rn 1)) b).continuousLinearEquivAt
          ℝ x.val x.property).toLinearEquiv
        (oB x.val) = (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := by
    intro x
    have hid : ((trivializationAt (VFC.Rn 1) (TangentSpace 𝓘(ℝ, VFC.Rn 1)) b).continuousLinearEquivAt
        ℝ x.val x.property).toLinearEquiv = LinearEquiv.refl ℝ (VFC.Rn 1) := by
      refine LinearEquiv.ext fun v => ?_
      have hx : x.val ∈ (chartAt (VFC.Rn 1) b).source := x.property
      have hsrc : chartAt (VFC.Rn 1) x.val x.val ∈
          ((chartAt (VFC.Rn 1) x.val).symm.trans (chartAt (VFC.Rn 1) b)).source := by
        refine ⟨(chartAt (VFC.Rn 1) x.val).map_source (mem_chart_source _ x.val), ?_⟩
        change (chartAt (VFC.Rn 1) x.val).symm (chartAt (VFC.Rn 1) x.val x.val) ∈
          (chartAt (VFC.Rn 1) b).source
        rw [(chartAt (VFC.Rn 1) x.val).left_inv (mem_chart_source _ x.val)]
        exact hx
      have hderiv : fderivWithin ℝ ((chartAt (VFC.Rn 1) x.val).symm.trans (chartAt (VFC.Rn 1) b))
          (Set.range 𝓘(ℝ, VFC.Rn 1)) (chartAt (VFC.Rn 1) x.val x.val) =
          ContinuousLinearMap.id ℝ (VFC.Rn 1) := by
        rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
        exact fderiv_s1Chart_trans x.val b _ hsrc
      change (tangentBundleCore 𝓘(ℝ, VFC.Rn 1) S1).coordChange
        ⟨chartAt (VFC.Rn 1) x.val, chart_mem_atlas _ _⟩
        ⟨chartAt (VFC.Rn 1) b, chart_mem_atlas _ _⟩ x.val v = v
      simp only [tangentBundleCore_coordChange, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, extChartAt]
      change fderivWithin ℝ ((chartAt (VFC.Rn 1) x.val).symm.trans (chartAt (VFC.Rn 1) b))
        (Set.range 𝓘(ℝ, VFC.Rn 1)) (chartAt (VFC.Rn 1) x.val x.val) v = v
      rw [hderiv]
      rfl
    rw [hid]
    unfold oB
    change (Orientation.map (Fin 1) (LinearEquiv.refl ℝ (VFC.Rn 1)))
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation =
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation
    rw [Orientation.map_refl]
    rfl
  have hfun : (fun x : ↥(trivializationAt (VFC.Rn 1) (TangentSpace 𝓘(ℝ, VFC.Rn 1)) b).baseSet =>
      Orientation.map (Fin 1)
        ((trivializationAt (VFC.Rn 1) (TangentSpace 𝓘(ℝ, VFC.Rn 1)) b).continuousLinearEquivAt
          ℝ x.val x.property).toLinearEquiv
        (oB x.val)) =
      Function.const _ (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := funext hconst
  rw [hfun]
  exact IsLocallyConstant.const _

/-- Zero section of `E0`. -/
def s0 : VFC.Sec 1 0 E0 := 0

theorem zeros_s0 : VFC.zeros s0 = Set.univ := by
  ext x
  simp [VFC.zeros, s0]

instance instCompactZerosS0 : CompactSpace ↥(VFC.zeros s0) := by
  rw [zeros_s0]
  exact isCompact_iff_compactSpace.mp isCompact_univ

theorem regular_s0 : VFC.regular s0 := by
  intro x _ y
  exact ⟨0, Subsingleton.elim _ _⟩

theorem sec_eq_zero (p : VFC.Sec 1 0 E0) : p = 0 :=
  ContMDiffSection.ext fun _ => PiLp.ext fun i => Fin.elim0 i

theorem localized_s0 (W : Set S1) (p : VFC.Sec 1 0 E0) : VFC.localized s0 p W := by
  obtain rfl : p = 0 := sec_eq_zero p
  refine ⟨?_, ?_, ?_⟩
  · have h : {x : S1 | (0 : VFC.Sec 1 0 E0) x ≠ 0} = ∅ := by ext x; simp
    rw [h, closure_empty]
    exact isCompact_empty
  · have h : {x : S1 | (0 : VFC.Sec 1 0 E0) x ≠ 0} = ∅ := by ext x; simp
    rw [h, closure_empty]
    exact Set.empty_subset W
  · rw [add_zero]
    exact regular_s0

theorem hpert_s0 : VFC.perturbations s0 := by
  constructor
  · intro W
    refine ⟨fun _ => 0, ?_, fun _ => localized_s0 W.val 0⟩
    intro b e K _ _ _ k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Filter.Eventually.of_forall fun _ u _ => ?_
    have h0 : iteratedFDeriv ℝ k (fun u : VFC.Rn 1 =>
        (trivializationAt (VFC.Rn 0) E0 e
          (TotalSpace.mk' (VFC.Rn 0) ((chartAt (VFC.Rn 1) b).symm u)
            ((0 : VFC.Sec 1 0 E0) ((chartAt (VFC.Rn 1) b).symm u)))).2) u = 0 :=
      ContinuousMultilinearMap.ext fun _ => PiLp.ext fun i => Fin.elim0 i
    change dist 0 (iteratedFDeriv ℝ k _ u) < ε
    rw [h0, dist_self]
    exact hε
  · intro W p q _ _
    obtain rfl : p = 0 := sec_eq_zero p
    obtain rfl : q = 0 := sec_eq_zero q
    refine ⟨fun _ => 0, ⟨1 / 4, by norm_num, by norm_num, fun _ _ => rfl, fun _ _ => rfl⟩,
      ?_, ⟨∅, isCompact_empty, Set.empty_subset W.val, fun _ _ _ => rfl⟩,
      fun _ _ _ _ y => ⟨0, Subsingleton.elim _ _⟩⟩
    have hmap : (fun z : ℝ × S1 => TotalSpace.mk' (VFC.Rn 0) z.2 ((0 : VFC.Sec 1 0 E0) z.2)) =
        (fun x : S1 => TotalSpace.mk' (VFC.Rn 0) x ((0 : VFC.Sec 1 0 E0) x)) ∘ Prod.snd := rfl
    rw [hmap]
    exact (0 : VFC.Sec 1 0 E0).contMDiff_toFun.comp contMDiff_snd

/-- The 0-chart section atlas on `S1` for `s0 = 0`. -/
def A0 : SectionDataAtlas s0 (Fin 0) where
  datum := Fin.elim0
  valid := by
    let D := toThickening (Fin.elim0 : Fin 0 → ThickeningDatum 𝓘(ℝ, VFC.Rn 1) 0 E0)
    refine ⟨sectionCompatible s0 D, ?_, ?_, ?_⟩
    · intro I
      have hreg : (sectionCharts s0 D).reg I = Set.univ := by
        ext p
        simp only [Set.mem_univ, iff_true]
        intro y
        exact ⟨0, Subsingleton.elim _ _⟩
      rw [hreg]
      exact isOpen_univ
    · intro I J y x _ _
      have hI : I = ∅ := Subsingleton.elim I ∅
      have hJ : J = ∅ := Subsingleton.elim J ∅
      subst hI hJ
      refine ⟨fun w => ⟨0, Subsingleton.elim _ _⟩, 1, by simp, ?_⟩
      let e0 : PartialHomeomorph ↥(thickSpace s0 D ∅) S1 :=
        ((sectionBase s0 D).symm.trans ((Homeomorph.setCongr zeros_s0).trans (Homeomorph.Set.univ S1))).toPartialHomeomorph
      let e1 : PartialHomeomorph S1 (VFC.Rn 1) := s1Chart y.val.1
      let e2 : PartialHomeomorph (VFC.Rn 1) (VFC.Rn 1 × Obs (fun a : Fin 0 => ((Fin.elim0 : Fin 0 → ThickeningDatum 𝓘(ℝ, VFC.Rn 1) 0 E0) a).dim) (∅ \ ∅)) :=
        ({ toFun := fun v => (v, fun a => Fin.elim0 a.val)
           invFun := Prod.fst
           left_inv := fun _ => rfl
           right_inv := fun p => Prod.ext rfl (funext fun a => Fin.elim0 a.val)
           continuous_toFun := continuous_id.prod_mk (continuous_pi fun a => Fin.elim0 a.val)
           continuous_invFun := continuous_fst } :
          VFC.Rn 1 ≃ₜ (VFC.Rn 1 × Obs (fun a : Fin 0 => ((Fin.elim0 : Fin 0 → ThickeningDatum 𝓘(ℝ, VFC.Rn 1) 0 E0) a).dim) (∅ \ ∅))).toPartialHomeomorph
      refine ⟨(e0.trans e1).trans e2, ?_, fun z _ a => Fin.elim0 a.val⟩
      refine ⟨⟨trivial, ?_⟩, trivial⟩
      change y.val.1 ∈ (s1Chart y.val.1).source
      exact mem_chart_source (VFC.Rn 1) y.val.1
    · intro x
      refine ⟨∅, x, fun y => ⟨0, Subsingleton.elim _ _⟩,
        (sectionCompatible s0 D).1 ∅ x x |>.mpr rfl⟩

instance instCompactBoundaryA0 : CompactSpace ↥A0.toGA.boundary := by
  have hbd : A0.toGA.boundary = ∅ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.boundary_eq_empty A0
  rw [hbd]
  exact isCompact_iff_compactSpace.mp isCompact_empty

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase in
/-- Explicit calculation `RegularCase.regularSign 1 0 = -1`. -/
theorem regularSign_one_zero : regularSign 1 0 = -1 := by
  unfold regularSign
  have hst : stairSign 1 = -1 := by
    unfold stairSign
    decide
  have hcr : crossSign 0 1 = 1 := by
    let l0 : HA.RelativeShuffleLeibniz ℚ :=
      ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz ℚ
    let nb : C(VFC.Rn (0 + 1), VFC.Rn 0 × VFC.Rn 1) :=
      ⟨normalBlocks 0 1, (normalBlocks 0 1).continuous⟩
    have heq := crossSign_eq ℚ 0 1 l0
    have hrep1 := modelCross_rep ℚ l0 0 1
    have hrep2 := joinedGamma_rep ℚ 0 1 nb (normalBlocks 0 1).isOpenEmbedding (normalBlocks_zero 0 1)
    have hchain : shuffleForm ℚ 0 1 (modelSimplex 0) (modelSimplex 1) =
        ImplicitAtlas.Full.HA.SmallChains.push ℚ 1 nb
          (ImplicitAtlas.Full.HA.SmallChains.single ℚ (modelSimplex 1) 1) := by
      unfold shuffleForm
      let p₀ : ImplicitAtlas.Full.HA.LatticePath 0 1 :=
        { pos := fun k => (0, k)
          start := rfl
          stop := rfl
          step := fun k => Or.inr ⟨rfl, by fin_cases k; rfl⟩ }
      have hp₀ : ∀ p : ImplicitAtlas.Full.HA.LatticePath 0 1, p = p₀ := by
        intro p
        have hpos : p.pos = p₀.pos := by
          funext k
          match k with
          | ⟨0, _⟩ => exact p.start
          | ⟨1, _⟩ => exact p.stop
        cases p
        simp only at hpos
        subst hpos
        rfl
      rw [Fintype.sum_eq_single p₀ (fun p hp => absurd (hp₀ p) hp)]
      have hinv : p₀.invCount = 0 := by
        unfold ImplicitAtlas.Full.HA.LatticePath.invCount
        simp [p₀]
      rw [show (-1 : ℚ) ^ (0 * 1 + p₀.invCount) = 1 by rw [hinv]; norm_num]
      rw [ImplicitAtlas.Full.HA.SmallChains.push_single]
      congr 1
      apply ContinuousMap.ext
      intro u
      apply Prod.ext
      · exact PiLp.ext fun i => Fin.elim0 i
      · apply PiLp.ext
        intro j
        fin_cases j
        have hpos : ∀ k : Fin 2, (p₀.pos k).2 = k := fun _ => rfl
        change (modelSimplex 1 ⟨fun j => ImplicitAtlas.Full.HA.pathBary p₀ (fun k => (p₀.pos k).2) j u, _⟩) 0 =
          ((normalBlocks 0 1) (modelSimplex 1 u)).2 0
        have hu : (⟨fun j => ImplicitAtlas.Full.HA.pathBary p₀ (fun k => (p₀.pos k).2) j u,
            ImplicitAtlas.Full.HA.pathBary_sum p₀ (fun k => (p₀.pos k).2) u⟩ :
            ImplicitAtlas.Full.HA.SmallChains.Pt 1) = u := by
          apply Subtype.ext
          funext j
          unfold ImplicitAtlas.Full.HA.pathBary
          simp only [hpos, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hu]
        rfl
    have hmod : ModBoundary ℚ {((0 : VFC.Rn 0), (0 : VFC.Rn 1))}ᶜ 1
        (shuffleForm ℚ 0 1 (modelSimplex 0) (modelSimplex 1) -
          (1 : ℚ) • ImplicitAtlas.Full.HA.SmallChains.push ℚ 1 nb
            (ImplicitAtlas.Full.HA.SmallChains.single ℚ (modelSimplex 1) 1)) := by
      rw [one_smul, hchain, sub_self]
      exact ⟨0, by rw [map_zero, sub_zero, map_zero]⟩
    have hmj : modelCross ℚ l0 0 1 =
        (1 : ℚ) • joinedGamma ℚ 0 1 nb (normalBlocks 0 1).isOpenEmbedding (normalBlocks_zero 0 1) :=
      (represented_smul_iff ℚ _ 1 _ _ _ _ hrep1 hrep2 1).mpr hmod
    have hval : ((crossSign 0 1).val : ℚ) = 1 :=
      (joinedGamma_basis ℚ 0 1 nb (normalBlocks 0 1).isOpenEmbedding (normalBlocks_zero 0 1)).1
        (heq.symm.trans hmj)
    have hint : (crossSign 0 1).val = 1 := by exact_mod_cast hval
    exact Units.ext hint
  rw [Nat.sub_zero, hst, hcr, mul_one]

/-- Admissible `SectionMatchChoice` on `S1`, directly from the completed `Data.proved` card. -/
def D0 : ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.SectionMatchChoice
    oB oE s0 A0 :=
  Classical.choice
    (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.proved
      S1 1 0 E0 oB oE (Fin 0) s0 A0 hor_S1 (by rw [zeros_s0]; exact isCompact_univ) hpert_s0)

/-- `S1` is a finite polyhedron (homeomorphic to the boundary of the standard 2-simplex). -/
abbrev Poly3Set : Set (Fin 3 → ℝ) :=
  {w : Fin 3 → ℝ | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ {i | w i ≠ 0} ∈ {A : Set (Fin 3) | A ≠ Set.univ}}

def poly3Coord (i : Fin 3) (x : S1) : ℝ :=
  max 0 (1 - 3 * ‖x - ((((i : ℕ) : ℝ) / 3 : ℝ) : S1)‖)

theorem norm_s1_eq_abs {t : ℝ} (ht : |t| ≤ 1 / 2) : ‖(t : S1)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num : (1 : ℝ) ≠ 0)).mpr (by simpa using ht)

theorem norm_s1_eq_abs_wrapS1 (x : S1) : ‖x‖ = |wrapS1 x| := by
  have hm := wrapS1_mem_Ico x
  have habs : |wrapS1 x| ≤ 1 / 2 := abs_le.mpr ⟨hm.1, hm.2.le⟩
  conv_lhs => rw [← coe_wrapS1 x]
  exact norm_s1_eq_abs habs

theorem poly3Coord_nonneg (i : Fin 3) (x : S1) : 0 ≤ poly3Coord i x := le_max_left _ _

theorem poly3Coord_eval_Ico {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (u ≤ 1 / 3 → poly3Coord 0 (u : S1) = 1 - 3 * u ∧ poly3Coord 1 (u : S1) = 3 * u ∧ poly3Coord 2 (u : S1) = 0) ∧
    (1 / 3 ≤ u → u ≤ 2 / 3 → poly3Coord 0 (u : S1) = 0 ∧ poly3Coord 1 (u : S1) = 2 - 3 * u ∧ poly3Coord 2 (u : S1) = 3 * u - 1) ∧
    (2 / 3 ≤ u → poly3Coord 0 (u : S1) = 3 * u - 2 ∧ poly3Coord 1 (u : S1) = 0 ∧ poly3Coord 2 (u : S1) = 3 - 3 * u) := by
  have hsub : ∀ a b : ℝ, ((a : S1) - (b : S1)) = ((a - b : ℝ) : S1) := fun a b => by
    rw [QuotientAddGroup.mk_sub]
  have hmod1 : ∀ a : ℝ, ((a : S1)) = ((a - 1 : ℝ) : S1) := fun a => by
    rw [QuotientAddGroup.eq]
    refine ⟨-1, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    ring
  have hmod1' : ∀ a : ℝ, ((a : S1)) = ((a + 1 : ℝ) : S1) := fun a => by
    rw [QuotientAddGroup.eq]
    refine ⟨1, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_one, one_mul]
    ring
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · have h0 : ‖(u : S1) - (((0 : ℝ) / 3 : ℝ) : S1)‖ = u := by
      rw [hsub, zero_div, sub_zero, norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg hu0]
    have h1 : ‖(u : S1) - (((1 : ℝ) / 3 : ℝ) : S1)‖ = 1 / 3 - u := by
      rw [hsub, norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]
      ring
    have h2 : 1 / 3 ≤ ‖(u : S1) - (((2 : ℝ) / 3 : ℝ) : S1)‖ := by
      rw [hsub]
      by_cases hu' : u ≤ 1 / 6
      · rw [hmod1' (u - 2 / 3), norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]
        linarith
      · rw [norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]
        linarith
    refine ⟨?_, ?_, ?_⟩ <;> simp only [poly3Coord, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    · rw [h0, max_eq_right (by linarith)]
    · rw [h1, max_eq_right (by linarith)]; ring
    · exact max_eq_left (by linarith)
  · have h0 : 1 / 3 ≤ ‖(u : S1) - (((0 : ℝ) / 3 : ℝ) : S1)‖ := by
      rw [hsub, zero_div, sub_zero]
      by_cases hu' : u ≤ 1 / 2
      · rw [norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg hu0]; linarith
      · rw [hmod1 u, norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]; linarith
    have h1' : ‖(u : S1) - (((1 : ℝ) / 3 : ℝ) : S1)‖ = u - 1 / 3 := by
      rw [hsub, norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]
    have h2' : ‖(u : S1) - (((2 : ℝ) / 3 : ℝ) : S1)‖ = 2 / 3 - u := by
      rw [hsub, norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]; ring
    refine ⟨?_, ?_, ?_⟩ <;> simp only [poly3Coord, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    · exact max_eq_left (by linarith)
    · rw [h1', max_eq_right (by linarith)]; ring
    · rw [h2', max_eq_right (by linarith)]; ring
  · have h0 : ‖(u : S1) - (((0 : ℝ) / 3 : ℝ) : S1)‖ = 1 - u := by
      rw [hsub, zero_div, sub_zero, hmod1 u, norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]; ring
    have h1 : 1 / 3 ≤ ‖(u : S1) - (((1 : ℝ) / 3 : ℝ) : S1)‖ := by
      rw [hsub]
      by_cases hu' : u ≤ 5 / 6
      · rw [norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]; linarith
      · rw [hmod1 (u - 1 / 3), norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]; linarith
    have h2 : ‖(u : S1) - (((2 : ℝ) / 3 : ℝ) : S1)‖ = u - 2 / 3 := by
      rw [hsub, norm_s1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [poly3Coord, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    · rw [h0, max_eq_right (by linarith)]; ring
    · exact max_eq_left (by linarith)
    · rw [h2, max_eq_right (by linarith)]; ring

theorem exists_rep_Ico (x : S1) : ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ (u : S1) = x := by
  refine Quotient.inductionOn' x fun t => ?_
  refine ⟨t - ↑⌊t⌋, sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t], ?_⟩
  rw [QuotientAddGroup.eq]
  refine ⟨⌊t⌋, ?_⟩
  simp only [zsmul_eq_mul, mul_one]
  ring

def poly3Fun (x : S1) : ↥Poly3Set :=
  ⟨fun i => poly3Coord i x, by
    obtain ⟨u, hu0, hu1, rfl⟩ := exists_rep_Ico x
    have hev := poly3Coord_eval_Ico hu0 hu1
    refine ⟨fun i => poly3Coord_nonneg i _, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      by_cases h1 : u ≤ 1 / 3
      · obtain ⟨e0, e1, e2⟩ := hev.1 h1; rw [e0, e1, e2]; ring
      · by_cases h2 : u ≤ 2 / 3
        · obtain ⟨e0, e1, e2⟩ := hev.2.1 (le_of_not_ge h1) h2; rw [e0, e1, e2]; ring
        · obtain ⟨e0, e1, e2⟩ := hev.2.2 (le_of_not_ge h2); rw [e0, e1, e2]; ring
    · intro h
      by_cases h1 : u ≤ 1 / 3
      · obtain ⟨_, _, e2⟩ := hev.1 h1
        have : (2 : Fin 3) ∈ ({i : Fin 3 | poly3Coord i (u : S1) ≠ 0} : Set (Fin 3)) := h ▸ Set.mem_univ _
        exact this e2
      · by_cases h2 : u ≤ 2 / 3
        · obtain ⟨e0, _, _⟩ := hev.2.1 (le_of_not_ge h1) h2
          have : (0 : Fin 3) ∈ ({i : Fin 3 | poly3Coord i (u : S1) ≠ 0} : Set (Fin 3)) := h ▸ Set.mem_univ _
          exact this e0
        · obtain ⟨_, e1, _⟩ := hev.2.2 (le_of_not_ge h2)
          have : (1 : Fin 3) ∈ ({i : Fin 3 | poly3Coord i (u : S1) ≠ 0} : Set (Fin 3)) := h ▸ Set.mem_univ _
          exact this e1⟩

def poly3Inv (w : ↥Poly3Set) : S1 :=
  if w.val 2 = 0 then ((w.val 1 / 3 : ℝ) : S1)
  else if w.val 0 = 0 then (((1 + w.val 2) / 3 : ℝ) : S1)
  else (((2 + w.val 0) / 3 : ℝ) : S1)

theorem poly3_left_inv (x : S1) : poly3Inv (poly3Fun x) = x := by
  obtain ⟨u, hu0, hu1, rfl⟩ := exists_rep_Ico x
  have hev := poly3Coord_eval_Ico hu0 hu1
  unfold poly3Inv poly3Fun
  dsimp only
  by_cases h1 : u ≤ 1 / 3
  · obtain ⟨e0, e1, e2⟩ := hev.1 h1
    rw [if_pos e2, e1]
    congr 1; ring
  · by_cases h2 : u ≤ 2 / 3
    · obtain ⟨e0, e1, e2⟩ := hev.2.1 (le_of_not_ge h1) h2
      have hne2 : poly3Coord 2 (u : S1) ≠ 0 := by rw [e2]; linarith
      rw [if_neg hne2, if_pos e0, e2]
      congr 1; ring
    · obtain ⟨e0, e1, e2⟩ := hev.2.2 (le_of_not_ge h2)
      have hne2 : poly3Coord 2 (u : S1) ≠ 0 := by rw [e2]; linarith
      have hne0 : poly3Coord 0 (u : S1) ≠ 0 := by rw [e0]; linarith
      rw [if_neg hne2, if_neg hne0, e0]
      congr 1; ring

theorem poly3_right_inv (w : ↥Poly3Set) : poly3Fun (poly3Inv w) = w := by
  rcases w with ⟨w, hw0, hwsum, hwF⟩
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hwsum
  have hzero : w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0 := by
    by_contra h
    push_neg at h
    apply hwF
    ext i
    fin_cases i <;> simp [h]
  apply Subtype.ext
  funext i
  unfold poly3Fun poly3Inv
  dsimp only
  by_cases h2 : w 2 = 0
  · rw [if_pos h2]
    have hev := (poly3Coord_eval_Ico (u := w 1 / 3) (by linarith [hw0 1]) (by linarith [hw0 0, hw0 1])).1
      (by linarith [hw0 0, hw0 1])
    match i with
    | ⟨0, _⟩ => change poly3Coord 0 _ = w 0; rw [hev.1]; linarith
    | ⟨1, _⟩ => change poly3Coord 1 _ = w 1; rw [hev.2.1]; ring
    | ⟨2, _⟩ => change poly3Coord 2 _ = w 2; rw [hev.2.2, h2]
  · rw [if_neg h2]
    by_cases h0 : w 0 = 0
    · rw [if_pos h0]
      have hev := (poly3Coord_eval_Ico (u := (1 + w 2) / 3) (by linarith [hw0 2]) (by linarith [hw0 1, hw0 2])).2.1
        (by linarith [hw0 2]) (by linarith [hw0 1, hw0 2])
      match i with
      | ⟨0, _⟩ => change poly3Coord 0 _ = w 0; rw [hev.1, h0]
      | ⟨1, _⟩ => change poly3Coord 1 _ = w 1; rw [hev.2.1]; linarith
      | ⟨2, _⟩ => change poly3Coord 2 _ = w 2; rw [hev.2.2]; ring
    · rw [if_neg h0]
      have h1 : w 1 = 0 := by rcases hzero with ha | hb | hc <;> first | exact absurd ha h0 | exact hb | exact absurd hc h2
      have hu1 : (2 + w 0) / 3 < 1 := by
        have hw2pos : 0 < w 2 := lt_of_le_of_ne (hw0 2) (Ne.symm h2)
        linarith
      have hev := (poly3Coord_eval_Ico (u := (2 + w 0) / 3) (by linarith [hw0 0]) hu1).2.2
        (by linarith [hw0 0])
      match i with
      | ⟨0, _⟩ => change poly3Coord 0 _ = w 0; rw [hev.1]; ring
      | ⟨1, _⟩ => change poly3Coord 1 _ = w 1; rw [hev.2.1, h1]
      | ⟨2, _⟩ => change poly3Coord 2 _ = w 2; rw [hev.2.2]; linarith

theorem hPolyS1 : FinitePolyhedron ↥(VFC.zeros s0) := by
  refine ⟨3, {A : Set (Fin 3) | A ≠ Set.univ}, ?_, ?_⟩
  · intro A hA D hDA hD
    exact hA (Set.eq_univ_of_subset hDA hD)
  · have hcont : Continuous poly3Fun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      exact continuous_const.max (continuous_const.sub (continuous_const.mul
        ((continuous_id.sub continuous_const).norm)))
    let hT2 : T2Space ↥Poly3Set := @T2Space.mk ↥Poly3Set _ fun x y hxy => by
      have hne : ∃ i : Fin 3, x.val i ≠ y.val i := by
        by_contra h
        push_neg at h
        exact hxy (Subtype.ext (funext h))
      obtain ⟨i, hi⟩ := hne
      have hd : 0 < |x.val i - y.val i| := abs_pos.mpr (sub_ne_zero.mpr hi)
      refine ⟨(fun z : ↥Poly3Set => z.val i) ⁻¹' Metric.ball (x.val i) (|x.val i - y.val i| / 2),
        (fun z : ↥Poly3Set => z.val i) ⁻¹' Metric.ball (y.val i) (|x.val i - y.val i| / 2),
        Metric.isOpen_ball.preimage ((continuous_apply i).comp continuous_subtype_val),
        Metric.isOpen_ball.preimage ((continuous_apply i).comp continuous_subtype_val),
        Metric.mem_ball_self (half_pos hd), Metric.mem_ball_self (half_pos hd),
        Set.disjoint_left.mpr fun z hzu hzv => ?_⟩
      have h1 : |z.val i - x.val i| < |x.val i - y.val i| / 2 := by simpa [Real.dist_eq] using hzu
      have h2 : |z.val i - y.val i| < |x.val i - y.val i| / 2 := by simpa [Real.dist_eq] using hzv
      have h3 : |x.val i - y.val i| ≤ |z.val i - x.val i| + |z.val i - y.val i| := by
        calc |x.val i - y.val i| = |(x.val i - z.val i) + (z.val i - y.val i)| := by ring_nf
          _ ≤ |x.val i - z.val i| + |z.val i - y.val i| := abs_add_le _ _
          _ = |z.val i - x.val i| + |z.val i - y.val i| := by rw [abs_sub_comm]
      linarith
    let eS1 : S1 ≃ₜ ↥Poly3Set :=
      @Continuous.homeoOfEquivCompactToT2 S1 ↥Poly3Set _ _ instCompactS1 hT2
        ⟨poly3Fun, poly3Inv, poly3_left_inv, poly3_right_inv⟩ hcont
    exact ⟨((Homeomorph.setCongr zeros_s0).trans (Homeomorph.Set.univ S1)).trans eS1⟩

/-! ## Stage 2: Fundamental 1-cycle `aS1`, 4-arc partition `P4`, and `Shadow.Matches` evaluation = +1 -/

abbrev Z0 : Type := ↥(VFC.zeros s0)

def mkZ0 (x : S1) : Z0 := ⟨x, by rw [zeros_s0]; trivial⟩

def mkZ0R (t : ℝ) : Z0 := mkZ0 (t : S1)

theorem mkZ0R_add_one (t : ℝ) : mkZ0R (t + 1) = mkZ0R t := by
  apply Subtype.ext
  change ((t + 1 : ℝ) : S1) = (t : S1)
  rw [QuotientAddGroup.eq]
  refine ⟨-1, ?_⟩
  simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  ring

theorem continuous_mkZ0R : Continuous mkZ0R :=
  (AddCircle.continuous_mk' (1 : ℝ)).subtype_mk _

/-- Real barycentric coordinate `i` of a point in the standard `d`-simplex. -/
def baryCoord {d : ℕ} (u : VFC.DeltaQ d) (i : Fin (d + 1)) : ℝ :=
  (u.val i : ℝ)

theorem continuous_baryCoord {d : ℕ} (i : Fin (d + 1)) : Continuous (fun u : VFC.DeltaQ d => baryCoord u i) :=
  NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

theorem baryCoord_nonneg {d : ℕ} (u : VFC.DeltaQ d) (i : Fin (d + 1)) : 0 ≤ baryCoord u i :=
  NNReal.coe_nonneg _

theorem baryCoord_sum_one (u : VFC.DeltaQ 1) : baryCoord u 0 + baryCoord u 1 = 1 := by
  have h : (∑ i : Fin 2, (u.val i : ℝ)) = 1 := by
    have hp := congrArg (fun x : NNReal => (x : ℝ)) u.property
    push_cast at hp
    exact hp
  rw [Fin.sum_univ_two] at h
  exact h

theorem baryCoord_le_one (u : VFC.DeltaQ 1) (i : Fin 2) : baryCoord u i ≤ 1 := by
  have hs := baryCoord_sum_one u
  fin_cases i
  · change baryCoord u 0 ≤ 1; linarith [baryCoord_nonneg u 0, baryCoord_nonneg u 1]
  · change baryCoord u 1 ≤ 1; linarith [baryCoord_nonneg u 0, baryCoord_nonneg u 1]

/-- Linear 1-simplex in `Z0` running from `a` to `b` in `ℝ/ℤ`. -/
def arcSimplex (a b : ℝ) : C(VFC.DeltaQ 1, Z0) where
  toFun u := mkZ0R (a + (b - a) * baryCoord u 1)
  continuous_toFun := continuous_mkZ0R.comp (continuous_const.add
    (continuous_const.mul (continuous_baryCoord (1 : Fin 2))))

/-- Linear 2-simplex in `Z0` with vertices `(a, b, c)` in `ℝ/ℤ`. -/
def triSimplex (a b c : ℝ) : C(VFC.DeltaQ 2, Z0) where
  toFun u := mkZ0R (a * baryCoord u 0 + b * baryCoord u 1 + c * baryCoord u 2)
  continuous_toFun := continuous_mkZ0R.comp
    (((continuous_const.mul (continuous_baryCoord (0 : Fin 3))).add
      (continuous_const.mul (continuous_baryCoord (1 : Fin 3)))).add
      (continuous_const.mul (continuous_baryCoord (2 : Fin 3))))

/-- Constant 0-simplex at `t ∈ ℝ/ℤ`. -/
def ptSimplex (t : ℝ) : C(VFC.DeltaQ 0, Z0) where
  toFun _ := mkZ0R t
  continuous_toFun := continuous_const

theorem baryCoord_faceMap_0_0 (u : VFC.DeltaQ 0) : baryCoord (VFC.faceMap 0 0 u) (1 : Fin 2) = 1 := by
  have hu : baryCoord u (0 : Fin 1) = 1 := by
    have hp : (∑ i : Fin 1, (u.val i : ℝ)) = 1 := by
      have h := congrArg (fun x : NNReal => (x : ℝ)) u.property
      push_cast at h
      exact h
    rw [Fin.sum_univ_one] at hp
    exact hp
  have h1 := VFC.faceMap_val 0 0 u 1
  have hfilt : Finset.univ.filter (fun s : Fin 1 => (0 : Fin 2).succAbove s = (1 : Fin 2)) =
      {(0 : Fin 1)} := by decide
  rw [hfilt, Finset.sum_singleton] at h1
  exact h1.trans hu

theorem baryCoord_faceMap_0_1 (u : VFC.DeltaQ 0) : baryCoord (VFC.faceMap 0 1 u) (1 : Fin 2) = 0 := by
  have h1 := VFC.faceMap_val 0 1 u 1
  have hfilt : Finset.univ.filter (fun s : Fin 1 => (1 : Fin 2).succAbove s = (1 : Fin 2)) =
      ∅ := by decide
  rw [hfilt, Finset.sum_empty] at h1
  exact h1

theorem arcSimplex_comp_face0 (a b : ℝ) :
    (arcSimplex a b).comp (VFC.faceMap 0 0) = ptSimplex b := by
  apply ContinuousMap.ext; intro u
  change mkZ0R (a + (b - a) * baryCoord (VFC.faceMap 0 0 u) 1) = mkZ0R b
  rw [baryCoord_faceMap_0_0]; congr 1; ring

theorem arcSimplex_comp_face1 (a b : ℝ) :
    (arcSimplex a b).comp (VFC.faceMap 0 1) = ptSimplex a := by
  apply ContinuousMap.ext; intro u
  change mkZ0R (a + (b - a) * baryCoord (VFC.faceMap 0 1 u) 1) = mkZ0R a
  rw [baryCoord_faceMap_0_1]; congr 1; ring

theorem d_arcSimplex (a b : ℝ) :
    (VFC.CQ Z0).d 1 0 (VFC.simplexChain (arcSimplex a b) 1) =
      VFC.simplexChain (ptSimplex b) 1 - VFC.simplexChain (ptSimplex a) 1 := by
  unfold VFC.simplexChain
  rw [VFC.d_single, Fin.sum_univ_two]
  have h0 : (arcSimplex a b).comp (VFC.faceMap 0 0) = ptSimplex b := arcSimplex_comp_face0 a b
  have h1 : (arcSimplex a b).comp (VFC.faceMap 0 1) = ptSimplex a := arcSimplex_comp_face1 a b
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_smul, sub_eq_add_neg]

theorem baryCoord_faceMap_1 (j : Fin 3) (i : Fin 3) (u : VFC.DeltaQ 1) :
    baryCoord (VFC.faceMap 1 j u) i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => j.succAbove k = i), baryCoord u k :=
  VFC.faceMap_val 1 j u i

theorem triSimplex_comp_face0 (a b c : ℝ) :
    (triSimplex a b c).comp (VFC.faceMap 1 0) = arcSimplex b c := by
  apply ContinuousMap.ext; intro u
  have h0 : baryCoord (VFC.faceMap 1 0 u) 0 = 0 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = ∅ by decide, Finset.sum_empty]
  have h1 : baryCoord (VFC.faceMap 1 0 u) 1 = baryCoord u 0 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = {(0 : Fin 2)} by decide, Finset.sum_singleton]
  have h2 : baryCoord (VFC.faceMap 1 0 u) 2 = baryCoord u 1 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = {(1 : Fin 2)} by decide, Finset.sum_singleton]
  change mkZ0R (a * baryCoord (VFC.faceMap 1 0 u) 0 + b * baryCoord (VFC.faceMap 1 0 u) 1 +
    c * baryCoord (VFC.faceMap 1 0 u) 2) = mkZ0R (b + (c - b) * baryCoord u 1)
  rw [h0, h1, h2]
  have hs : baryCoord u 0 = 1 - baryCoord u 1 := by linarith [baryCoord_sum_one u]
  rw [hs]; congr 1; ring

theorem triSimplex_comp_face1 (a b c : ℝ) :
    (triSimplex a b c).comp (VFC.faceMap 1 1) = arcSimplex a c := by
  apply ContinuousMap.ext; intro u
  have h0 : baryCoord (VFC.faceMap 1 1 u) 0 = baryCoord u 0 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = {(0 : Fin 2)} by decide, Finset.sum_singleton]
  have h1 : baryCoord (VFC.faceMap 1 1 u) 1 = 0 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = ∅ by decide, Finset.sum_empty]
  have h2 : baryCoord (VFC.faceMap 1 1 u) 2 = baryCoord u 1 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = {(1 : Fin 2)} by decide, Finset.sum_singleton]
  change mkZ0R (a * baryCoord (VFC.faceMap 1 1 u) 0 + b * baryCoord (VFC.faceMap 1 1 u) 1 +
    c * baryCoord (VFC.faceMap 1 1 u) 2) = mkZ0R (a + (c - a) * baryCoord u 1)
  rw [h0, h1, h2]
  have hs : baryCoord u 0 = 1 - baryCoord u 1 := by linarith [baryCoord_sum_one u]
  rw [hs]; congr 1; ring

theorem triSimplex_comp_face2 (a b c : ℝ) :
    (triSimplex a b c).comp (VFC.faceMap 1 2) = arcSimplex a b := by
  apply ContinuousMap.ext; intro u
  have h0 : baryCoord (VFC.faceMap 1 2 u) 0 = baryCoord u 0 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = {(0 : Fin 2)} by decide, Finset.sum_singleton]
  have h1 : baryCoord (VFC.faceMap 1 2 u) 1 = baryCoord u 1 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = {(1 : Fin 2)} by decide, Finset.sum_singleton]
  have h2 : baryCoord (VFC.faceMap 1 2 u) 2 = 0 := by
    rw [baryCoord_faceMap_1]; rw [show Finset.univ.filter _ = ∅ by decide, Finset.sum_empty]
  change mkZ0R (a * baryCoord (VFC.faceMap 1 2 u) 0 + b * baryCoord (VFC.faceMap 1 2 u) 1 +
    c * baryCoord (VFC.faceMap 1 2 u) 2) = mkZ0R (a + (b - a) * baryCoord u 1)
  rw [h0, h1, h2]
  have hs : baryCoord u 0 = 1 - baryCoord u 1 := by linarith [baryCoord_sum_one u]
  rw [hs]; congr 1; ring

theorem d_triSimplex (a b c : ℝ) :
    (VFC.CQ Z0).d 2 1 (VFC.simplexChain (triSimplex a b c) 1) =
      VFC.simplexChain (arcSimplex b c) 1 - VFC.simplexChain (arcSimplex a c) 1 +
        VFC.simplexChain (arcSimplex a b) 1 := by
  unfold VFC.simplexChain
  rw [VFC.d_single, Fin.sum_univ_three]
  have h0 := triSimplex_comp_face0 a b c
  have h1 := triSimplex_comp_face1 a b c
  have h2 := triSimplex_comp_face2 a b c
  rw [h0, h1, h2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_zsmul, neg_smul]
  rw [show (-1 : ℤ) ^ 2 = 1 by decide, one_zsmul]
  abel

/-- Explicit 4-arc fundamental 1-chain of `S1`. -/
def aS1Chain : (VFC.CQ Z0).X 1 :=
  VFC.simplexChain (arcSimplex 0 (1 / 4)) 1 +
  VFC.simplexChain (arcSimplex (1 / 4) (1 / 2)) 1 +
  VFC.simplexChain (arcSimplex (1 / 2) (3 / 4)) 1 +
  VFC.simplexChain (arcSimplex (3 / 4) 1) 1

theorem d_aS1Chain : (VFC.CQ Z0).d 1 0 aS1Chain = 0 := by
  unfold aS1Chain
  rw [map_add, map_add, map_add, d_arcSimplex, d_arcSimplex, d_arcSimplex, d_arcSimplex]
  have h10 : ptSimplex (1 : ℝ) = ptSimplex 0 := by
    apply ContinuousMap.ext; intro _; simpa using mkZ0R_add_one 0
  rw [h10]
  abel

theorem aS1_arrow_d :
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ↥((VFC.CQ Z0).X 1) aS1Chain) ≫
      (singularChainComplex ℚ Z0).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  change (VFC.CQ Z0).d 1 0 (q • aS1Chain) = 0
  rw [map_smul, d_aS1Chain, smul_zero]

/-- `aS1` as a cycle in `singularChainComplex ℚ Z0`. -/
def aS1 : (singularChainComplex ℚ Z0).cycles 1 :=
  ((singularChainComplex ℚ Z0).liftCycles
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ↥((VFC.CQ Z0).X 1) aS1Chain)) 0 (by simp)
    aS1_arrow_d).hom 1

theorem iCycles_aS1 : (singularChainComplex ℚ Z0).iCycles 1 aS1 = aS1Chain := by
  have h := ConcreteCategory.congr_hom
    ((singularChainComplex ℚ Z0).liftCycles_i
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ↥((VFC.CQ Z0).X 1) aS1Chain)) 0 (by simp)
      aS1_arrow_d)
    (1 : ℚ)
  exact h.trans (one_smul ℚ aS1Chain)

def cS1 : VFC.HQ 1 Z0 := (VFC.CQ Z0).homologyπ 1 aS1

/-- For any `a ≤ b`, if `x` does not lie on `[a, b]` mod 1, then `arcSimplex a b` lands in `{x}ᶜ`. -/
theorem arcSimplex_mem_punctured (x : Z0) (a b : ℝ) (hab : a ≤ b)
    (hmiss : ∀ t ∈ Set.Icc a b, mkZ0R t ≠ x) :
    ∃ u : (VFC.CQ ↥({x}ᶜ : Set Z0)).X 1,
      VFC.simplexChain (arcSimplex a b) 1 =
        VFC.onChains 1 ⟨Subtype.val, continuous_subtype_val⟩ u := by
  let σ' : C(VFC.DeltaQ 1, ↥({x}ᶜ : Set Z0)) :=
    ⟨fun u => ⟨arcSimplex a b u, hmiss (a + (b - a) * baryCoord u 1)
      ⟨by nlinarith [baryCoord_nonneg u 1], by nlinarith [baryCoord_le_one u 1]⟩⟩,
      (arcSimplex a b).continuous.subtype_mk _⟩
  refine ⟨Finsupp.single σ' 1, ?_⟩
  rw [VFC.onChains_single]
  rfl

/-- Translation chart on `Z0` centered at `x`. -/
def z0Chart (x : Z0) : PartialHomeomorph (VFC.Rn 1) Z0 :=
  (s1Chart x.val).symm.trans ((Homeomorph.Set.univ S1).symm.trans (Homeomorph.setCongr zeros_s0).symm).toPartialHomeomorph

theorem z0Chart_zero_mem (x : Z0) : (0 : VFC.Rn 1) ∈ (z0Chart x).source := by
  refine ⟨?_, trivial⟩
  change |(0 : VFC.Rn 1) 0| < 1 / 2
  norm_num

theorem z0Chart_zero (x : Z0) : z0Chart x 0 = x := by
  apply Subtype.ext
  change x.val + (((0 : VFC.Rn 1) 0 : ℝ) : S1) = x.val
  simp

theorem z0Chart_is_zeroChart (x : Z0) : VFC.zeroChart oB oE s0 x (z0Chart x) 1 := by
  refine ⟨z0Chart_zero_mem x, z0Chart_zero x, ?_, ?_⟩
  · have hcont : ContMDiffOn 𝓘(ℝ, VFC.Rn 1) 𝓘(ℝ, VFC.Rn 1) ∞ (s1Chart x.val).symm (s1Chart x.val).target :=
      contMDiffOn_chart_symm (H := VFC.Rn 1) (x := x.val)
    exact hcont.mono fun _ h => h.1
  · have hfd : fderiv ℝ (fun y : VFC.Rn 1 => chartAt (VFC.Rn 1) x.val (z0Chart x y).val) 0 =
        ContinuousLinearMap.id ℝ (VFC.Rn 1) := by
      have hev : (fun y : VFC.Rn 1 => chartAt (VFC.Rn 1) x.val (z0Chart x y).val) =ᶠ[𝓝 (0 : VFC.Rn 1)] id := by
        filter_upwards [(s1Chart x.val).open_target.mem_nhds (by change |(0 : VFC.Rn 1) 0| < 1 / 2; norm_num)]
          with y hy
        exact (s1Chart x.val).right_inv hy
      exact ((hasFDerivAt_id (0 : VFC.Rn 1)).congr_of_eventuallyEq hev).fderiv
    rw [hfd]
    refine ⟨Function.injective_id, ?_, rfl, (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis,
      fun j => Fin.elim0 j, (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis,
      fun j => Fin.elim0 j, fun i => ?_, ?_⟩
    · ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨v, rfl⟩⟩
    · fin_cases i
      apply PiLp.ext; intro k; fin_cases k
      dsimp only
      rw [OrthonormalBasis.coe_toBasis]
      change EuclideanSpace.basisFun (Fin 1) ℝ 0 0 =
        Fin.append (fun j : Fin 1 => (ContinuousLinearMap.id ℝ (VFC.Rn 1)) (EuclideanSpace.single j (1 : ℝ)))
          (fun j : Fin 0 => Fin.elim0 j) 0 0
      rw [EuclideanSpace.basisFun_apply]
      simp [Fin.append, Fin.addCases, EuclideanSpace.single_apply]
    · have hf1 : VFC.frameSign (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (oB x.val) = 1 := by
        unfold VFC.frameSign oB
        rw [if_pos rfl]
      have hf0 : VFC.frameSign (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis (VFC.fibreOrientation oE x.val) = 1 := by
        unfold VFC.frameSign VFC.fibreOrientation oE
        have heq : Orientation.map (Fin 0)
            ((trivializationAt (VFC.Rn 0) E0 x.val).continuousLinearEquivAt ℝ x.val
              (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn 0) E0 x.val)).toLinearEquiv
            (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation =
            (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation := by
          have hid : ((trivializationAt (VFC.Rn 0) E0 x.val).continuousLinearEquivAt ℝ x.val
              (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn 0) E0 x.val)).toLinearEquiv =
              LinearEquiv.refl ℝ (VFC.Rn 0) :=
            LinearEquiv.ext fun _ => PiLp.ext fun i => Fin.elim0 i
          rw [hid, Orientation.map_refl]; rfl
        rw [heq, if_pos rfl]
      rw [hf1, hf0, mul_one]

theorem atPoint_aS1Chain (x : Z0) : VFC.atPoint aS1Chain x (z0Chart x) 1 := by
  obtain ⟨u, hu0, hu1, hxu⟩ := exists_rep_Ico x.val
  have h2arcs : ∃ b₁ : (VFC.CQ Z0).X 2,
      aS1Chain = VFC.simplexChain (arcSimplex 0 (1 / 2)) 1 +
        VFC.simplexChain (arcSimplex (1 / 2) 1) 1 +
        (VFC.CQ Z0).d 2 1 b₁ := by
    refine ⟨VFC.simplexChain (triSimplex 0 (1 / 4) (1 / 2)) 1 +
        VFC.simplexChain (triSimplex (1 / 2) (3 / 4) 1) 1, ?_⟩
    unfold aS1Chain
    rw [map_add, d_triSimplex, d_triSimplex]
    abel
  obtain ⟨b₁, hb₁⟩ := h2arcs
  have hshift : ∃ b₂ : (VFC.CQ Z0).X 2,
      VFC.simplexChain (arcSimplex 0 (1 / 2)) 1 +
      VFC.simplexChain (arcSimplex (1 / 2) 1) 1 =
        VFC.simplexChain (arcSimplex (u - 1 / 4) (u + 1 / 4)) 1 +
        VFC.simplexChain (arcSimplex (u + 1 / 4) (u + 3 / 4)) 1 +
        (VFC.CQ Z0).d 2 1 b₂ := by
    have hper : ∀ a b : ℝ, arcSimplex (a + 1) (b + 1) = arcSimplex a b := by
      intro a b
      apply ContinuousMap.ext; intro w
      change mkZ0R ((a + 1) + ((b + 1) - (a + 1)) * baryCoord w 1) = mkZ0R (a + (b - a) * baryCoord w 1)
      rw [show (a + 1) + ((b + 1) - (a + 1)) * baryCoord w 1 = (a + (b - a) * baryCoord w 1) + 1 by ring]
      exact mkZ0R_add_one _
    refine ⟨VFC.simplexChain (triSimplex 0 (1 / 2) 1) 1 -
        VFC.simplexChain (triSimplex 0 (u + 1 / 4) 1) 1 +
        VFC.simplexChain (triSimplex (u - 1 / 4) 0 (u + 1 / 4)) 1 -
        VFC.simplexChain (triSimplex (u + 1 / 4) (u + 3 / 4) 1) 1, ?_⟩
    rw [map_sub, map_add, map_sub, d_triSimplex, d_triSimplex, d_triSimplex, d_triSimplex]
    have heq : arcSimplex (u + 3 / 4) 1 = arcSimplex (u - 1 / 4) 0 := by
      have hper1 := hper (u - 1 / 4) 0
      have h1' : (u - 1 / 4 : ℝ) + 1 = u + 3 / 4 := by ring
      have h2' : (0 : ℝ) + 1 = 1 := by ring
      rw [h1', h2'] at hper1
      exact hper1
    rw [heq]
    abel
  obtain ⟨b₂, hb₂⟩ := hshift
  refine ⟨1 / 2, by norm_num, arcSimplex (u - 1 / 4) (u + 1 / 4), ?_, ?_⟩
  · intro w
    have hbval : VFC.barySimplex (1 / 2 : ℝ) w (0 : Fin 1) =
        (1 / 2 : ℝ) * (baryCoord w 1 - 1 / ((1 : ℝ) + 1)) := by
      unfold VFC.barySimplex baryCoord
      simp
    refine ⟨?_, ?_⟩
    · refine ⟨?_, trivial⟩
      show |(VFC.barySimplex (1 / 2 : ℝ) w) (0 : Fin 1)| < 1 / 2
      rw [hbval, abs_lt]
      constructor <;> linarith [baryCoord_nonneg w 1, baryCoord_le_one w 1]
    · apply Subtype.ext
      show ((u - 1 / 4 + (u + 1 / 4 - (u - 1 / 4)) * baryCoord w 1 : ℝ) : S1) =
        x.val + (((VFC.barySimplex (1 / 2 : ℝ) w) (0 : Fin 1) : ℝ) : S1)
      rw [hbval, ← hxu, ← QuotientAddGroup.mk_add]
      congr 1; ring
  · have hmiss : ∀ t ∈ Set.Icc (u + 1 / 4) (u + 3 / 4), mkZ0R t ≠ x := by
      intro t ht htx
      have h1 : ((t : ℝ) : S1) = (u : S1) := (congrArg Subtype.val htx).trans hxu.symm
      rw [QuotientAddGroup.eq] at h1
      obtain ⟨k, hk⟩ := h1
      have htu : u - t = (k : ℝ) := by
        have : (k : ℝ) = -t + u := by simpa [zsmul_eq_mul] using hk
        linarith
      have h1' : -(3 / 4 : ℝ) ≤ (k : ℝ) := by linarith [ht.2]
      have h2' : (k : ℝ) ≤ -(1 / 4 : ℝ) := by linarith [ht.1]
      have hk0 : k < 0 := by exact_mod_cast (show (k : ℝ) < (0 : ℤ) by push_cast; linarith)
      have hk1 : -1 < k := by exact_mod_cast (show ((-1 : ℤ) : ℝ) < (k : ℝ) by push_cast; linarith)
      omega
    obtain ⟨u_punc, hu_punc⟩ := arcSimplex_mem_punctured x (u + 1 / 4) (u + 3 / 4) (by linarith) hmiss
    refine ⟨b₁ + b₂, u_punc, ?_⟩
    rw [hb₁, hb₂, map_add, ← hu_punc]
    abel

theorem fundamental_cS1 : VFC.fundamental oB oE s0 cS1 := by
  have hc0 : IsCompact (VFC.zeros s0) := by rw [zeros_s0]; exact isCompact_univ
  obtain ⟨hg, c_fund, hfund, _⟩ :=
    XT3PertGen.regular_fundamental oB oE hor_S1 s0 1 rfl hc0 regular_s0
  obtain ⟨z_fund, hz_rep, hz_at⟩ := hfund.2
  refine ⟨hg, aS1Chain, ⟨aS1, iCycles_aS1, rfl⟩, ?_⟩
  intro x φ a hφ
  haveI : SecondCountableTopology Z0 :=
    XT3PertGen.secondCountable_compact_subset (n := 1) hc0
  have h1 : VFC.atPoint z_fund x (z0Chart x) 1 := hz_at x (z0Chart x) 1 (z0Chart_is_zeroChart x)
  have h2 : VFC.atPoint aS1Chain x (z0Chart x) 1 := atPoint_aS1Chain x
  have hcong := (VFC.at_point_congruence 1 x (z0Chart x) 1 (z0Chart_zero_mem x) (z0Chart_zero x)
    z_fund aS1Chain h1).mp h2
  exact (VFC.at_point_congruence 1 x φ a hφ.1 hφ.2.1 z_fund aS1Chain (hz_at x φ a hφ)).mpr hcong

/-! ## Stage 2B: 4-arc partition `P4`, 1-cocycle `evalCocycle`, and `Shadow.projection` evaluation -/

/-- Fractional coordinate on `S1 = ℝ/ℤ` taking values in `[0, 1)`. -/
def fractS1 (x : S1) : ℝ :=
  wrapS1 (x - ((1 / 2 : ℝ) : S1)) + 1 / 2

theorem fractS1_mem_Ico (x : S1) : fractS1 x ∈ Set.Ico (0 : ℝ) 1 := by
  have h := wrapS1_mem_Ico (x - ((1 / 2 : ℝ) : S1))
  unfold fractS1
  constructor <;> linarith [h.1, h.2]

theorem coe_fractS1 (x : S1) : ((fractS1 x : ℝ) : S1) = x := by
  unfold fractS1
  rw [QuotientAddGroup.mk_add, coe_wrapS1]
  abel

theorem fractS1_coe_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    fractS1 (t : S1) = t := by
  unfold fractS1
  have hsub : ((t : ℝ) : S1) - ((1 / 2 : ℝ) : S1) = ((t - 1 / 2 : ℝ) : S1) := by
    rw [← QuotientAddGroup.mk_sub]
  rw [hsub, wrapS1_coe]
  unfold wrapR
  have hf : ⌊(t - 1 / 2) + 1 / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
  rw [hf, Int.cast_zero, sub_zero]
  ring

/-- Quarter-arc index of a point in `Z0`. -/
def arcIdx (x : Z0) : Fin 4 :=
  if fractS1 x.val < 1 / 4 then 0
  else if fractS1 x.val < 1 / 2 then 1
  else if fractS1 x.val < 3 / 4 then 2
  else 3

/-- The four quarter-arc pieces of `Z0`. -/
def arcPiece (i : Fin 4) : Set Z0 := {x : Z0 | arcIdx x = i}

theorem arcPiece_nonempty (i : Fin 4) : (arcPiece i).Nonempty := by
  fin_cases i
  · refine ⟨mkZ0R 0, ?_⟩
    show arcIdx (mkZ0R 0) = 0
    unfold arcIdx; rw [show fractS1 (mkZ0R 0).val = 0 from fractS1_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
    norm_num
  · refine ⟨mkZ0R (1 / 4), ?_⟩
    show arcIdx (mkZ0R (1 / 4)) = 1
    unfold arcIdx; rw [show fractS1 (mkZ0R (1 / 4)).val = 1 / 4 from fractS1_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
    norm_num
  · refine ⟨mkZ0R (1 / 2), ?_⟩
    show arcIdx (mkZ0R (1 / 2)) = 2
    unfold arcIdx; rw [show fractS1 (mkZ0R (1 / 2)).val = 1 / 2 from fractS1_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
    norm_num
  · refine ⟨mkZ0R (3 / 4), ?_⟩
    show arcIdx (mkZ0R (3 / 4)) = 3
    unfold arcIdx; rw [show fractS1 (mkZ0R (3 / 4)).val = 3 / 4 from fractS1_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
    norm_num

theorem arcPiece_injective : Function.Injective arcPiece := by
  intro i j hij
  obtain ⟨x, hx⟩ := arcPiece_nonempty i
  have hx' : x ∈ arcPiece j := hij ▸ hx
  exact hx.symm.trans hx'

section Stage2B
open scoped Classical

/-- 4-arc partition of `Z0`. -/
def P4 : Pieces Z0 where
  parts := Finset.univ.image arcPiece
  pairwiseDisjoint := by
    intro E hE F hF hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    refine Set.disjoint_left.mpr fun x hxi hxj => hne ?_
    have : i = j := hxi.symm.trans hxj
    rw [this]
  covers := fun x => ⟨arcPiece (arcIdx x), Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩

/-- The `i`-th vertex of `P4`. -/
def p4Vert (i : Fin 4) : ↥P4.parts :=
  ⟨arcPiece i, Finset.mem_image_of_mem arcPiece (Finset.mem_univ i)⟩

theorem p4Vert_val (i : Fin 4) : (p4Vert i).val = arcPiece i := rfl

theorem p4Vert_injective : Function.Injective p4Vert := fun _ _ h =>
  arcPiece_injective (congrArg Subtype.val h)

theorem p4Label_eq (x : Z0) : Shadow.label P4 x = p4Vert (arcIdx x) := by
  apply Subtype.ext
  have h1 := (P4.covers x).choose_spec
  by_contra hne
  exact Set.disjoint_left.mp (P4.pairwiseDisjoint h1.1 (p4Vert (arcIdx x)).2 hne) h1.2
    (show x ∈ arcPiece (arcIdx x) from rfl)

/-- Midpoint of the `i`-th quarter-arc on `S1`. -/
def arcCenter (i : Fin 4) : ℝ := (2 * (i : ℝ) + 1) / 8

theorem norm_sub_arcCenter_le_of_mem_arcPiece {i : Fin 4} {x : Z0} (hx : x ∈ arcPiece i) :
    ‖x.val - ((arcCenter i : ℝ) : S1)‖ ≤ 1 / 8 := by
  have hIco := fractS1_mem_Ico x.val
  have hdiff : x.val - ((arcCenter i : ℝ) : S1) = ((fractS1 x.val - arcCenter i : ℝ) : S1) := by
    nth_rw 1 [← coe_fractS1 x.val]
    rw [← QuotientAddGroup.mk_sub]
  rw [hdiff]
  have habs : |fractS1 x.val - arcCenter i| ≤ 1 / 8 := by
    change arcIdx x = i at hx
    unfold arcIdx at hx
    split_ifs at hx with h1 h2 h3
    · subst hx; rw [arcCenter, abs_le]; simp; constructor <;> linarith [hIco.1]
    · subst hx; rw [arcCenter, abs_le]; simp; constructor <;> linarith
    · subst hx; rw [arcCenter, abs_le]; simp; constructor <;> linarith
    · subst hx; rw [arcCenter, abs_le]; show -((1 : ℝ) / 8) ≤ _ ∧ _; change -(1 / 8 : ℝ) ≤ fractS1 x.val - (2 * ((3 : ℕ) : ℝ) + 1) / 8 ∧ fractS1 x.val - (2 * ((3 : ℕ) : ℝ) + 1) / 8 ≤ 1 / 8; norm_num; constructor <;> linarith [hIco.2]
  have hnorm : ‖((fractS1 x.val - arcCenter i : ℝ) : S1)‖ = |fractS1 x.val - arcCenter i| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]; linarith)
  rw [hnorm]
  exact habs

theorem norm_sub_arcCenter_le_of_mem_closure {i : Fin 4} {x : Z0} (hx : x ∈ closure (arcPiece i)) :
    ‖x.val - ((arcCenter i : ℝ) : S1)‖ ≤ 1 / 8 := by
  have hclosed : IsClosed {y : Z0 | ‖y.val - ((arcCenter i : ℝ) : S1)‖ ≤ 1 / 8} :=
    isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const
  exact closure_minimal (fun y hy => norm_sub_arcCenter_le_of_mem_arcPiece hy) hclosed hx

theorem closure_arcPiece_disjoint_02 : Disjoint (closure (arcPiece 0)) (closure (arcPiece 2)) := by
  refine Set.disjoint_left.mpr fun x hx0 hx2 => ?_
  have h0 := norm_sub_arcCenter_le_of_mem_closure hx0
  have h2 := norm_sub_arcCenter_le_of_mem_closure hx2
  have hdist : ‖((arcCenter 0 : ℝ) : S1) - ((arcCenter 2 : ℝ) : S1)‖ = 1 / 2 := by
    rw [← QuotientAddGroup.mk_sub]
    have hval : arcCenter 0 - arcCenter 2 = -(1 / 2 : ℝ) := by
      change (2 * ((0 : ℕ) : ℝ) + 1) / 8 - (2 * ((2 : ℕ) : ℝ) + 1) / 8 = -(1 / 2); norm_num
    rw [hval]
    have hn : ‖((-(1 / 2 : ℝ) : ℝ) : S1)‖ = |-(1 / 2 : ℝ)| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr
        (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1)])
    rw [hn, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri : ‖((arcCenter 0 : ℝ) : S1) - ((arcCenter 2 : ℝ) : S1)‖ ≤
      ‖x.val - ((arcCenter 0 : ℝ) : S1)‖ + ‖x.val - ((arcCenter 2 : ℝ) : S1)‖ := by
    have heq : ((arcCenter 0 : ℝ) : S1) - ((arcCenter 2 : ℝ) : S1) =
        -(x.val - ((arcCenter 0 : ℝ) : S1)) + (x.val - ((arcCenter 2 : ℝ) : S1)) := by abel
    rw [heq]
    have hle := norm_add_le (-(x.val - ((arcCenter 0 : ℝ) : S1))) (x.val - ((arcCenter 2 : ℝ) : S1))
    rw [norm_neg] at hle
    exact hle
  linarith

theorem closure_arcPiece_disjoint_13 : Disjoint (closure (arcPiece 1)) (closure (arcPiece 3)) := by
  refine Set.disjoint_left.mpr fun x hx1 hx3 => ?_
  have h1 := norm_sub_arcCenter_le_of_mem_closure hx1
  have h3 := norm_sub_arcCenter_le_of_mem_closure hx3
  have hdist : ‖((arcCenter 1 : ℝ) : S1) - ((arcCenter 3 : ℝ) : S1)‖ = 1 / 2 := by
    rw [← QuotientAddGroup.mk_sub]
    have hval : arcCenter 1 - arcCenter 3 = -(1 / 2 : ℝ) := by
      change (2 * ((1 : ℕ) : ℝ) + 1) / 8 - (2 * ((3 : ℕ) : ℝ) + 1) / 8 = -(1 / 2); norm_num
    rw [hval]
    have hn : ‖((-(1 / 2 : ℝ) : ℝ) : S1)‖ = |-(1 / 2 : ℝ)| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr
        (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1)])
    rw [hn, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri : ‖((arcCenter 1 : ℝ) : S1) - ((arcCenter 3 : ℝ) : S1)‖ ≤
      ‖x.val - ((arcCenter 1 : ℝ) : S1)‖ + ‖x.val - ((arcCenter 3 : ℝ) : S1)‖ := by
    have heq : ((arcCenter 1 : ℝ) : S1) - ((arcCenter 3 : ℝ) : S1) =
        -(x.val - ((arcCenter 1 : ℝ) : S1)) + (x.val - ((arcCenter 3 : ℝ) : S1)) := by abel
    rw [heq]
    have hle := norm_add_le (-(x.val - ((arcCenter 1 : ℝ) : S1))) (x.val - ((arcCenter 3 : ℝ) : S1))
    rw [norm_neg] at hle
    exact hle
  linarith

/-- Extract the index `i : Fin 4` of any vertex of `P4`. -/
def p4Idx (v : ↥P4.parts) : Fin 4 :=
  (Finset.mem_image.mp (show v.val ∈ Finset.univ.image arcPiece from v.2)).choose

theorem arcPiece_p4Idx (v : ↥P4.parts) : arcPiece (p4Idx v) = v.val :=
  (Finset.mem_image.mp (show v.val ∈ Finset.univ.image arcPiece from v.2)).choose_spec.2

theorem p4Idx_p4Vert (i : Fin 4) : p4Idx (p4Vert i) = i :=
  arcPiece_injective (arcPiece_p4Idx (p4Vert i))

/-- Coarse `Fin 4` index of any piece of a refinement `Q ≥ P4`. -/
def coarseIdx {Q : Pieces Z0} (hQP : P4 ≤ Q) (v : ↥Q.parts) : Fin 4 :=
  p4Idx (Pieces.coarseOf hQP v)

theorem subset_arcPiece_coarseIdx {Q : Pieces Z0} (hQP : P4 ≤ Q) (v : ↥Q.parts) :
    v.val ⊆ arcPiece (coarseIdx hQP v) := by
  rw [coarseIdx, arcPiece_p4Idx]
  exact Pieces.subset_coarseOf hQP v

theorem coarseIdx_refl (v : ↥P4.parts) : coarseIdx (le_refl P4) v = p4Idx v := by
  have hsub := subset_arcPiece_coarseIdx (le_refl P4) v
  obtain ⟨x, hx⟩ := arcPiece_nonempty (p4Idx v)
  have hxv : x ∈ v.val := arcPiece_p4Idx v ▸ hx
  have hxc : x ∈ arcPiece (coarseIdx (le_refl P4) v) := hsub hxv
  exact hxc.symm.trans hx

/-- Alternating 1-cocycle on `Fin 4` supported on the `(0, 1)` crossing. -/
def ω4 (i j : Fin 4) : ℚ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem ω4_skew (i j : Fin 4) : ω4 j i = -ω4 i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem ω4_self (i : Fin 4) : ω4 i i = 0 := by
  fin_cases i <;> decide

theorem ω4_cocycle_of_not_triple {i j k : Fin 4} (h : i = j ∨ j = k ∨ i = k) :
    ω4 j k - ω4 i k + ω4 i j = 0 := by
  rcases h with rfl | rfl | rfl
  · rw [ω4_self]; ring
  · rw [ω4_self]; ring
  · rw [ω4_self, ω4_skew j i]; ring

/-! Polymorphic `Finset` order helpers (avoids `Subtype.partialOrder` vs `nerveOrder` clashes). -/

private theorem finset_pair_min_max {α : Type} [LinearOrder α]
    {S : Finset α} {a b : α} (hS : ∀ x, x ∈ S ↔ x = a ∨ x = b) (hab : a < b) (hne : S.Nonempty) :
    S.min' hne = a ∧ S.max' hne = b := by
  constructor
  · apply le_antisymm
    · exact Finset.min'_le _ _ ((hS a).mpr (Or.inl rfl))
    · refine Finset.le_min' _ _ _ fun x hx => ?_
      rcases (hS x).mp hx with rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab
  · apply le_antisymm
    · refine Finset.max'_le _ _ _ fun x hx => ?_
      rcases (hS x).mp hx with rfl | rfl
      · exact le_of_lt hab
      · exact le_rfl
    · exact Finset.le_max' _ _ ((hS b).mpr (Or.inr rfl))

private theorem finset_card_two_decomp {α : Type} [LinearOrder α]
    {S : Finset α} (hcard : S.card = 2) :
    ∃ a b : α, a < b ∧ ∀ x, x ∈ S ↔ x = a ∨ x = b := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : S.min' hne < S.max' hne := by
    rcases lt_or_eq_of_le (Finset.min'_le _ _ (Finset.max'_mem S hne)) with hlt | heq
    · exact hlt
    · exfalso
      have hsub : S ⊆ {S.min' hne} := fun x hx => Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' _ x hx).trans (le_of_eq heq.symm)) (Finset.min'_le _ x hx))
      have := Finset.card_le_card hsub
      simp [hcard] at this
  have hsub : ({S.min' hne, S.max' hne} : Finset α) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.min'_mem _ _
    · exact Finset.max'_mem _ _
  have heq : S = {S.min' hne, S.max' hne} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (ne_of_lt hlt), hcard])).symm
  refine ⟨S.min' hne, S.max' hne, hlt, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [heq] at hx; simpa using hx
  · rcases hx with rfl | rfl
    · exact Finset.min'_mem _ _
    · exact Finset.max'_mem _ _

private theorem finset_card_three_decomp {α : Type} [LinearOrder α]
    {T : Finset α} (hcard : T.card = 3) :
    ∃ a b c : α, a < b ∧ b < c ∧
      (∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x = c) ∧
      (∀ x, x ∈ T.erase a ↔ x = b ∨ x = c) ∧
      (∀ x, x ∈ T.erase b ↔ x = a ∨ x = c) ∧
      (∀ x, x ∈ T.erase c ↔ x = a ∨ x = b) ∧
      faceSign ℚ T a = 1 ∧ faceSign ℚ T b = -1 ∧ faceSign ℚ T c = 1 := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  set a := T.min' hne
  set c := T.max' hne
  have haT : a ∈ T := Finset.min'_mem _ _
  have hcT : c ∈ T := Finset.max'_mem _ _
  have hac : a < c := by
    rcases lt_or_eq_of_le (Finset.min'_le _ c hcT) with hlt | heq
    · exact hlt
    · exfalso
      have hsub : T ⊆ {a} := fun x hx => Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' _ x hx).trans (le_of_eq heq.symm)) (Finset.min'_le _ x hx))
      have := Finset.card_le_card hsub
      simp [hcard] at this
  have hmid_card : ((T.erase a).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hac, hcT⟩),
      Finset.card_erase_of_mem haT, hcard]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hmid_card
  have hb_mem : b ∈ (T.erase a).erase c := by rw [hb_eq]; simp
  have hbc_ne : b ≠ c := (Finset.mem_erase.mp hb_mem).1
  have hba_ne : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).1
  have hbT : b ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).2
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le _ b hbT) hba_ne.symm
  have hbc : b < c := lt_of_le_of_ne (Finset.le_max' _ b hbT) hbc_ne
  have hT_mem : ∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x = c := fun x => by
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxc : x = c
        · exact Or.inr (Or.inr hxc)
        · have : x ∈ (T.erase a).erase c :=
            Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          rw [hb_eq, Finset.mem_singleton] at this
          exact Or.inr (Or.inl this)
    · rintro (rfl | rfl | rfl) <;> assumption
  refine ⟨a, b, c, hab, hbc, hT_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [Finset.mem_erase, hT_mem]
    constructor
    · rintro ⟨hne', rfl | rfl | rfl⟩
      · exact (hne' rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hba_ne, Or.inr (Or.inl rfl)⟩
      · exact ⟨ne_of_gt hac, Or.inr (Or.inr rfl)⟩
  · intro x; rw [Finset.mem_erase, hT_mem]
    constructor
    · rintro ⟨hne', rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (hne' rfl).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨ne_of_lt hab, Or.inl rfl⟩
      · exact ⟨ne_of_gt hbc, Or.inr (Or.inr rfl)⟩
  · intro x; rw [Finset.mem_erase, hT_mem]
    constructor
    · rintro ⟨hne', rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hne' rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨ne_of_lt hac, Or.inl rfl⟩
      · exact ⟨ne_of_lt hbc, Or.inr (Or.inl rfl)⟩
  · unfold faceSign
    have : T.filter (fun x => x < a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun x hx => not_lt_of_ge (Finset.min'_le _ x hx)
    rw [this, Finset.card_empty, pow_zero]
  · unfold faceSign
    have : T.filter (fun x => x < b) = {a} := by
      ext x; rw [Finset.mem_filter, Finset.mem_singleton, hT_mem]
      constructor
      · rintro ⟨rfl | rfl | rfl, hlt⟩
        · rfl
        · exact (lt_irrefl _ hlt).elim
        · exact (not_lt_of_gt hbc hlt).elim
      · rintro rfl; exact ⟨Or.inl rfl, hab⟩
    rw [this, Finset.card_singleton, pow_one]
  · unfold faceSign
    have : T.filter (fun x => x < c) = {a, b} := by
      ext x; rw [Finset.mem_filter, hT_mem]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hlt⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (lt_irrefl c hlt).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hac⟩
        · exact ⟨Or.inr (Or.inl rfl), hbc⟩
    rw [this, Finset.card_pair (ne_of_lt hab)]; norm_num

private theorem my_pullSign_pair {α β : Type} [LinearOrder α] [LinearOrder β]
    (f : α → β) {S : Finset α} {a b : α} (hS : ∀ x, x ∈ S ↔ x = a ∨ x = b)
    (hab : a < b) (hfab : f a ≠ f b) :
    (pullSign f S : ℚ) = if f a < f b then 1 else -1 := by
  unfold pullSign inversions
  have hfilt : (S ×ˢ S).filter (fun pq => pq.1 < pq.2 ∧ f pq.2 < f pq.1) =
      if f a < f b then ∅ else {(a, b)} := by
    split_ifs with hlt
    · rw [Finset.filter_eq_empty_iff]
      intro ⟨x, y⟩ hxy
      rw [Finset.mem_product, hS, hS] at hxy
      rintro ⟨hl1, hl2⟩
      dsimp only at hxy hl1 hl2
      rcases hxy.1 with rfl | rfl <;> rcases hxy.2 with rfl | rfl
      · exact lt_irrefl _ hl1
      · exact not_lt_of_gt hlt hl2
      · exact not_lt_of_gt hab hl1
      · exact lt_irrefl _ hl1
    · have hgt : f b < f a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hfab)
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq, hS]
      constructor
      · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hl1, hl2⟩
        · exact (lt_irrefl _ hl1).elim
        · exact ⟨rfl, rfl⟩
        · exact (not_lt_of_gt hab hl1).elim
        · exact (lt_irrefl _ hl1).elim
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hab, hgt⟩
  rw [hfilt]
  split_ifs <;> simp

/-- Value of `ω4` on an oriented 1-simplex `S : nerveFaces Q 1` under `nerveOrder Q`. -/
def edgeCocycle {Q : Pieces Z0} (hQP : P4 ≤ Q) (S : nerveFaces Q 1) : ℚ :=
  have hne : S.val.Nonempty := Finset.card_pos.mp (by rw [S.2.1]; omega)
  ω4 (coarseIdx hQP (@Finset.min' _ (nerveOrder Q) S.val hne))
     (coarseIdx hQP (@Finset.max' _ (nerveOrder Q) S.val hne))

/-- Evaluation of the 1-cocycle `ω4` on `NerveGroup ℚ Q 1`. -/
def evalCocycle (Q : Pieces Z0) (hQP : P4 ≤ Q) : NerveGroup ℚ Q 1 →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun S : nerveFaces Q 1 => edgeCocycle hQP S)

theorem edgeCocycle_pair {Q : Pieces Z0} (hQP : P4 ≤ Q) (S : nerveFaces Q 1)
    {a b : ↥Q.parts} (hS : ∀ x, x ∈ S.val ↔ x = a ∨ x = b) (hab : (nerveOrder Q).lt a b) :
    edgeCocycle hQP S = ω4 (coarseIdx hQP a) (coarseIdx hQP b) := by
  unfold edgeCocycle
  dsimp only
  have hmm := @finset_pair_min_max _ (nerveOrder Q) S.val a b hS hab
    (Finset.card_pos.mp (by rw [S.2.1]; omega))
  rw [hmm.1, hmm.2]

theorem edgeCocycle_pair_any {Q : Pieces Z0} (hQP : P4 ≤ Q) (S : nerveFaces Q 1)
    {a b : ↥Q.parts} (hS : ∀ x, x ∈ S.val ↔ x = a ∨ x = b) (hne : a ≠ b) :
    edgeCocycle hQP S =
      (if (nerveOrder Q).lt a b then (1 : ℚ) else -1) *
        ω4 (coarseIdx hQP a) (coarseIdx hQP b) := by
  rcases @lt_or_gt_of_ne _ (nerveOrder Q) a b hne with hab | hba
  · rw [if_pos hab, one_mul, edgeCocycle_pair hQP S hS hab]
  · rw [if_neg (@not_lt_of_gt _ (nerveOrder Q).toPreorder _ _ hba)]
    have hS' : ∀ x, x ∈ S.val ↔ x = b ∨ x = a := fun x => (hS x).trans or_comm
    rw [edgeCocycle_pair hQP S hS' hba, ω4_skew]
    ring

theorem evalCocycle_nerveBoundary (Q : Pieces Z0) (hQP : P4 ≤ Q) (e : NerveGroup ℚ Q 2) :
    evalCocycle Q hQP (nerveBoundary ℚ Q 1 e) = 0 := by
  have hlin : (evalCocycle Q hQP).comp (nerveBoundary ℚ Q 1) = 0 := by
    apply Finsupp.lhom_ext
    intro T r
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, nerveBoundary,
      Finsupp.linearCombination_single, map_smul, map_sum, evalCocycle, smul_eq_mul]
    suffices hsum : ∑ a : ↥T.val,
        @faceSign ℚ _ _ (nerveOrder Q) T.val a.val * edgeCocycle hQP (nerveDelete T a) = 0 by
      rw [hsum, mul_zero]
    obtain ⟨a, b, c, hab, hbc, hT_mem, hda, hdb, hdc, hfa, hfb, hfc⟩ :=
      @finset_card_three_decomp _ (nerveOrder Q) T.val T.2.1
    have haT : a ∈ T.val := (hT_mem a).mpr (Or.inl rfl)
    have hbT : b ∈ T.val := (hT_mem b).mpr (Or.inr (Or.inl rfl))
    have hcT : c ∈ T.val := (hT_mem c).mpr (Or.inr (Or.inr rfl))
    have hac : (nerveOrder Q).lt a c := @lt_trans _ (nerveOrder Q).toPreorder _ _ _ hab hbc
    have hne_ab : a ≠ b := @ne_of_lt _ (nerveOrder Q).toPreorder _ _ hab
    have hne_bc : b ≠ c := @ne_of_lt _ (nerveOrder Q).toPreorder _ _ hbc
    have hne_ac : a ≠ c := @ne_of_lt _ (nerveOrder Q).toPreorder _ _ hac
    have huniv : (Finset.univ : Finset ↥T.val) = {⟨a, haT⟩, ⟨b, hbT⟩, ⟨c, hcT⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact (hT_mem x).mp hx
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [hfa, hfb, hfc, edgeCocycle_pair hQP _ hda hbc, edgeCocycle_pair hQP _ hdb hac,
        edgeCocycle_pair hQP _ hdc hab]
      obtain ⟨x, hx⟩ := T.2.2
      have hxa : x ∈ closure (arcPiece (coarseIdx hQP a)) :=
        closure_mono (subset_arcPiece_coarseIdx hQP a) (hx a haT)
      have hxb : x ∈ closure (arcPiece (coarseIdx hQP b)) :=
        closure_mono (subset_arcPiece_coarseIdx hQP b) (hx b hbT)
      have hxc : x ∈ closure (arcPiece (coarseIdx hQP c)) :=
        closure_mono (subset_arcPiece_coarseIdx hQP c) (hx c hcT)
      have hnot : coarseIdx hQP a = coarseIdx hQP b ∨
          coarseIdx hQP b = coarseIdx hQP c ∨ coarseIdx hQP a = coarseIdx hQP c := by
        set ia := coarseIdx hQP a
        set ib := coarseIdx hQP b
        set ic := coarseIdx hQP c
        have hdisj : ∀ (u v : Fin 4), x ∈ closure (arcPiece u) → x ∈ closure (arcPiece v) →
            ¬((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) := by
          intro u v hu hv hbad
          rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Set.disjoint_left.mp closure_arcPiece_disjoint_02 hu hv
          · exact Set.disjoint_left.mp closure_arcPiece_disjoint_02 hv hu
          · exact Set.disjoint_left.mp closure_arcPiece_disjoint_13 hu hv
          · exact Set.disjoint_left.mp closure_arcPiece_disjoint_13 hv hu
        have hfin4 : ∀ (ia ib ic : Fin 4),
            ¬((ia = 0 ∧ ib = 2) ∨ (ia = 2 ∧ ib = 0) ∨ (ia = 1 ∧ ib = 3) ∨ (ia = 3 ∧ ib = 1)) →
            ¬((ib = 0 ∧ ic = 2) ∨ (ib = 2 ∧ ic = 0) ∨ (ib = 1 ∧ ic = 3) ∨ (ib = 3 ∧ ic = 1)) →
            ¬((ia = 0 ∧ ic = 2) ∨ (ia = 2 ∧ ic = 0) ∨ (ia = 1 ∧ ic = 3) ∨ (ia = 3 ∧ ic = 1)) →
            ia = ib ∨ ib = ic ∨ ia = ic := by decide
        exact hfin4 ia ib ic (hdisj ia ib hxa hxb) (hdisj ib ic hxb hxc) (hdisj ia ic hxa hxc)
      have hcoc := ω4_cocycle_of_not_triple hnot
      linarith
    · intro hmem; simp only [Finset.mem_singleton, Subtype.mk.injEq] at hmem; exact hne_bc hmem
    · intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hmem
      rcases hmem with h | h
      · exact hne_ab h
      · exact hne_ac h
  exact DFunLike.congr_fun hlin e

theorem evalCocycle_nerveMap (Q : Pieces Z0) (hQP : P4 ≤ Q) (y : NerveGroup ℚ Q 1) :
    evalCocycle P4 (le_refl P4) (SA.nerveMap ℚ (NerveArrow.refine hQP) 1 y) = evalCocycle Q hQP y := by
  have hlin : (evalCocycle P4 (le_refl P4)).comp (SA.nerveMap ℚ (NerveArrow.refine hQP) 1) =
      evalCocycle Q hQP := by
    apply Finsupp.lhom_ext
    intro S r
    simp only [LinearMap.comp_apply, SA.nerveMap, evalCocycle, Finsupp.linearCombination_single]
    obtain ⟨a, b, hab, hS_mem⟩ := @finset_card_two_decomp _ (nerveOrder Q) S.val S.2.1
    have haS : a ∈ S.val := (hS_mem a).mpr (Or.inl rfl)
    have hbS : b ∈ S.val := (hS_mem b).mpr (Or.inr rfl)
    have hne_ab : a ≠ b := @ne_of_lt _ (nerveOrder Q).toPreorder _ _ hab
    set fa := Pieces.coarseOf hQP a
    set fb := Pieces.coarseOf hQP b
    by_cases hfa : fa = fb
    · have hnotinj : ¬ Set.InjOn (NerveArrow.refine hQP).vertex S.val := fun hinj =>
        hne_ab (hinj haS hbS hfa)
      dsimp only
      rw [dif_neg hnotinj, smul_zero, map_zero, edgeCocycle_pair hQP S hS_mem hab]
      have hidx : coarseIdx hQP a = coarseIdx hQP b := congrArg p4Idx hfa
      rw [hidx, ω4_self, smul_zero]
    · have hinj : Set.InjOn (NerveArrow.refine hQP).vertex S.val := by
        intro x hx y hy hxy
        rcases (hS_mem x).mp hx with rfl | rfl <;> rcases (hS_mem y).mp hy with rfl | rfl
        · rfl
        · exact (hfa hxy).elim
        · exact (hfa hxy.symm).elim
        · rfl
      dsimp only
      rw [dif_pos hinj, Finsupp.smul_single, Finsupp.linearCombination_single]
      have himg : ∀ v, v ∈ ((NerveArrow.refine hQP).imageFace S hinj).val ↔ v = fa ∨ v = fb := by
        intro v
        change v ∈ (NerveArrow.refine hQP).imageSet S ↔ v = fa ∨ v = fb
        unfold NerveArrow.imageSet
        rw [@Finset.mem_image _ _ (@LinearOrder.decidableEq _ (nerveOrder P4))]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases (hS_mem w).mp hw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨a, haS, rfl⟩
          · exact ⟨b, hbS, rfl⟩
      have hpull := @my_pullSign_pair _ _ (nerveOrder Q) (nerveOrder P4)
        (NerveArrow.refine hQP).vertex S.val a b hS_mem hab hfa
      rw [edgeCocycle_pair_any (le_refl P4) _ himg hfa, hpull, edgeCocycle_pair hQP S hS_mem hab,
        coarseIdx_refl, coarseIdx_refl]
      change (r * (if (nerveOrder P4).lt fa fb then (1 : ℚ) else -1)) •
        ((if (nerveOrder P4).lt fa fb then (1 : ℚ) else -1) *
          ω4 (coarseIdx hQP a) (coarseIdx hQP b)) = r • ω4 (coarseIdx hQP a) (coarseIdx hQP b)
      simp only [smul_eq_mul]
      split_ifs <;> ring
  exact DFunLike.congr_fun hlin y

theorem mem_closure_arcPiece_of_Icc {i : Fin 4} {t : ℝ}
    (ht0 : (i : ℝ) / 4 ≤ t) (ht1 : t ≤ ((i : ℝ) + 1) / 4) :
    mkZ0R t ∈ closure (arcPiece i) := by
  by_cases hlt : t < ((i : ℝ) + 1) / 4
  · apply subset_closure
    show arcIdx (mkZ0R t) = i
    have hIco : t ∈ Set.Ico (0 : ℝ) 1 := by
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      have hi4 : ((i : ℝ) + 1) / 4 ≤ 1 := by
        have : (i : ℕ) ≤ 3 := Nat.le_of_lt_succ i.isLt
        have : (i : ℝ) ≤ 3 := by exact_mod_cast this
        linarith
      exact ⟨by linarith, lt_of_lt_of_le hlt hi4⟩
    unfold arcIdx
    rw [show fractS1 (mkZ0R t).val = t from fractS1_coe_of_mem_Ico hIco]
    fin_cases i
    · dsimp only; change (if t < 1 / 4 then (0 : Fin 4) else _) = 0
      rw [if_pos (by simpa using hlt)]
    · dsimp only; change (if t < 1 / 4 then (0 : Fin 4) else if t < 1 / 2 then 1 else _) = 1
      rw [if_neg (by simp at ht0; linarith), if_pos (by simp at hlt; linarith)]
    · dsimp only; change (if t < 1 / 4 then (0 : Fin 4) else if t < 1 / 2 then 1 else if t < 3 / 4 then 2 else 3) = 2
      rw [if_neg (by simp at ht0; linarith), if_neg (by simp at ht0; linarith), if_pos (by simp at hlt; linarith)]
    · dsimp only
      have ht0' : (3 : ℝ) / 4 ≤ t := by exact_mod_cast ht0
      change (if t < 1 / 4 then (0 : Fin 4) else if t < 1 / 2 then 1 else if t < 3 / 4 then 2 else 3) = 3
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  · have hteq : t = ((i : ℝ) + 1) / 4 := le_antisymm ht1 (not_lt.mp hlt)
    rw [hteq, Metric.mem_closure_iff]
    intro ε hε
    set δ := min (ε / 2) (1 / 8)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ 1 / 8 := min_le_right _ _
    refine ⟨mkZ0R (((i : ℝ) + 1) / 4 - δ), ?_, ?_⟩
    · show arcIdx (mkZ0R (((i : ℝ) + 1) / 4 - δ)) = i
      have hIco : ((i : ℝ) + 1) / 4 - δ ∈ Set.Ico (0 : ℝ) 1 := by
        have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
        have hi3 : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        exact ⟨by linarith, by linarith⟩
      unfold arcIdx
      rw [show fractS1 (mkZ0R (((i : ℝ) + 1) / 4 - δ)).val = ((i : ℝ) + 1) / 4 - δ from
        fractS1_coe_of_mem_Ico hIco]
      fin_cases i
      · dsimp only; simp only [Fin.val_zero, Nat.cast_zero]
        rw [if_pos (by linarith)]; rfl
      · dsimp only; simp only [Fin.val_one, Nat.cast_one]
        rw [if_neg (by linarith), if_pos (by linarith)]; rfl
      · dsimp only; simp only [Fin.val_two, Nat.cast_ofNat]
        rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]; rfl
      · dsimp only
        have h3 : ((⟨3, by decide⟩ : Fin 4) : ℝ) = 3 := by norm_num
        rw [h3, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; rfl
    · change dist (((((i : ℝ) + 1) / 4 : ℝ) : S1)) (((((i : ℝ) + 1) / 4 - δ : ℝ) : S1)) < ε
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub,
        show ((i : ℝ) + 1) / 4 - (((i : ℝ) + 1) / 4 - δ) = δ by ring]
      have hn : ‖((δ : ℝ) : S1)‖ = |δ| :=
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr
          (by rw [abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 1)]; linarith)
      rw [hn, abs_of_pos hδ]
      linarith

theorem arcIdx_mkZ0R_quarter_0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 4) :
    arcIdx (mkZ0R t) = 0 := by
  unfold arcIdx
  rw [show fractS1 (mkZ0R t).val = t from fractS1_coe_of_mem_Ico ⟨h0, by linarith⟩, if_pos h1]

theorem arcIdx_mkZ0R_quarter_1 {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t < 1 / 2) :
    arcIdx (mkZ0R t) = 1 := by
  unfold arcIdx
  rw [show fractS1 (mkZ0R t).val = t from fractS1_coe_of_mem_Ico ⟨by linarith, by linarith⟩,
    if_neg (by linarith), if_pos h1]

theorem arcIdx_mkZ0R_quarter_2 {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t < 3 / 4) :
    arcIdx (mkZ0R t) = 2 := by
  unfold arcIdx
  rw [show fractS1 (mkZ0R t).val = t from fractS1_coe_of_mem_Ico ⟨by linarith, by linarith⟩,
    if_neg (by linarith), if_neg (by linarith), if_pos h1]

theorem arcIdx_mkZ0R_quarter_3 {t : ℝ} (h0 : 3 / 4 ≤ t) (h1 : t < 1) :
    arcIdx (mkZ0R t) = 3 := by
  unfold arcIdx
  rw [show fractS1 (mkZ0R t).val = t from fractS1_coe_of_mem_Ico ⟨by linarith, h1⟩,
    if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]

theorem small_P4_aS1 : Shadow.Small P4 1 aS1 := by
  intro σ hσ
  have hmem : σ ∈ (aS1Chain : C(VFC.DeltaQ 1, Z0) →₀ ℚ).support := by
    simpa [Shadow.coefficients, iCycles_aS1] using hσ
  have hcases : σ = arcSimplex 0 (1 / 4) ∨ σ = arcSimplex (1 / 4) (1 / 2) ∨
      σ = arcSimplex (1 / 2) (3 / 4) ∨ σ = arcSimplex (3 / 4) 1 := by
    unfold aS1Chain VFC.simplexChain at hmem
    have h1 := Finset.mem_union.mp (Finsupp.support_add hmem)
    rcases h1 with h1 | h4
    · have h2 := Finset.mem_union.mp (Finsupp.support_add h1)
      rcases h2 with h2 | h3
      · have h3' := Finset.mem_union.mp (Finsupp.support_add h2)
        rcases h3' with ha | hb
        · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha))
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset hb)))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h3))))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h4))))
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨mkZ0R (1 / 4), fun t => ?_⟩
    rw [p4Label_eq, p4Vert_val]
    have ht0 : 0 ≤ baryCoord t 1 := baryCoord_nonneg t 1
    have ht1 : baryCoord t 1 ≤ 1 := baryCoord_le_one t 1
    have hval : arcSimplex 0 (1 / 4) t = mkZ0R ((1 / 4 : ℝ) * baryCoord t 1) := by
      show mkZ0R (0 + (1 / 4 - 0) * baryCoord t 1) = _; congr 1; ring
    change mkZ0R (1 / 4) ∈ closure (arcPiece (arcIdx (arcSimplex 0 (1 / 4) t)))
    rw [hval]
    by_cases hlt : baryCoord t 1 < 1
    · rw [arcIdx_mkZ0R_quarter_0 (by nlinarith) (by nlinarith)]
      exact mem_closure_arcPiece_of_Icc (i := 0) (by norm_num) (by norm_num)
    · have heq : baryCoord t 1 = 1 := le_antisymm ht1 (not_lt.mp hlt)
      rw [heq, mul_one, arcIdx_mkZ0R_quarter_1 (by norm_num) (by norm_num)]
      exact mem_closure_arcPiece_of_Icc (i := 1) (by norm_num) (by norm_num)
  · refine ⟨mkZ0R (1 / 2), fun t => ?_⟩
    rw [p4Label_eq, p4Vert_val]
    have ht0 : 0 ≤ baryCoord t 1 := baryCoord_nonneg t 1
    have ht1 : baryCoord t 1 ≤ 1 := baryCoord_le_one t 1
    have hval : arcSimplex (1 / 4) (1 / 2) t = mkZ0R (1 / 4 + (1 / 4 : ℝ) * baryCoord t 1) := by
      show mkZ0R (1 / 4 + (1 / 2 - 1 / 4) * baryCoord t 1) = _; congr 1; ring
    change mkZ0R (1 / 2) ∈ closure (arcPiece (arcIdx (arcSimplex (1 / 4) (1 / 2) t)))
    rw [hval]
    by_cases hlt : baryCoord t 1 < 1
    · rw [arcIdx_mkZ0R_quarter_1 (by nlinarith) (by nlinarith)]
      exact mem_closure_arcPiece_of_Icc (i := 1) (by norm_num) (by norm_num)
    · have heq : baryCoord t 1 = 1 := le_antisymm ht1 (not_lt.mp hlt)
      rw [heq, mul_one, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
        arcIdx_mkZ0R_quarter_2 (by norm_num) (by norm_num)]
      exact mem_closure_arcPiece_of_Icc (i := 2) (by norm_num) (by norm_num)
  · refine ⟨mkZ0R (3 / 4), fun t => ?_⟩
    rw [p4Label_eq, p4Vert_val]
    have ht0 : 0 ≤ baryCoord t 1 := baryCoord_nonneg t 1
    have ht1 : baryCoord t 1 ≤ 1 := baryCoord_le_one t 1
    have hval : arcSimplex (1 / 2) (3 / 4) t = mkZ0R (1 / 2 + (1 / 4 : ℝ) * baryCoord t 1) := by
      show mkZ0R (1 / 2 + (3 / 4 - 1 / 2) * baryCoord t 1) = _; congr 1; ring
    change mkZ0R (3 / 4) ∈ closure (arcPiece (arcIdx (arcSimplex (1 / 2) (3 / 4) t)))
    rw [hval]
    by_cases hlt : baryCoord t 1 < 1
    · rw [arcIdx_mkZ0R_quarter_2 (by nlinarith) (by nlinarith)]
      exact mem_closure_arcPiece_of_Icc (i := 2) (by norm_num) (by norm_num)
    · have heq : baryCoord t 1 = 1 := le_antisymm ht1 (not_lt.mp hlt)
      rw [heq, mul_one, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num,
        arcIdx_mkZ0R_quarter_3 (by norm_num) (by norm_num)]
      exact mem_closure_arcPiece_of_Icc (i := 3)
        (show ((3 : ℕ) : ℝ) / 4 ≤ 3 / 4 by norm_num)
        (show (3 / 4 : ℝ) ≤ (((3 : ℕ) : ℝ) + 1) / 4 by norm_num)
  · refine ⟨mkZ0R 1, fun t => ?_⟩
    rw [p4Label_eq, p4Vert_val]
    have ht0 : 0 ≤ baryCoord t 1 := baryCoord_nonneg t 1
    have ht1 : baryCoord t 1 ≤ 1 := baryCoord_le_one t 1
    have hval : arcSimplex (3 / 4) 1 t = mkZ0R (3 / 4 + (1 / 4 : ℝ) * baryCoord t 1) := by
      show mkZ0R (3 / 4 + (1 - 3 / 4) * baryCoord t 1) = _; congr 1; ring
    change mkZ0R 1 ∈ closure (arcPiece (arcIdx (arcSimplex (3 / 4) 1 t)))
    rw [hval]
    by_cases hlt : baryCoord t 1 < 1
    · rw [arcIdx_mkZ0R_quarter_3 (by nlinarith) (by nlinarith)]
      exact mem_closure_arcPiece_of_Icc (i := 3)
        (show ((3 : ℕ) : ℝ) / 4 ≤ 1 by norm_num)
        (show (1 : ℝ) ≤ (((3 : ℕ) : ℝ) + 1) / 4 by norm_num)
    · have heq : baryCoord t 1 = 1 := le_antisymm ht1 (not_lt.mp hlt)
      rw [heq, mul_one, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num]
      have h10 : mkZ0R 1 = mkZ0R 0 := by simpa using mkZ0R_add_one 0
      rw [h10, arcIdx_mkZ0R_quarter_0 (by norm_num) (by norm_num)]
      exact mem_closure_arcPiece_of_Icc (i := 0) (by norm_num) (by norm_num)

theorem evalCocycle_simplexImage_pair (σ : Shadow.Simplex Z0 1) (i j : Fin 4) (hij : i ≠ j)
    (h0 : arcIdx (σ (Shadow.vertex 1 0)) = i) (h1 : arcIdx (σ (Shadow.vertex 1 1)) = j)
    (hmeet : ∃ x : Z0, x ∈ closure (arcPiece i) ∧ x ∈ closure (arcPiece j)) :
    evalCocycle P4 (le_refl P4) (Shadow.simplexImage P4 1 σ) = ω4 i j := by
  let g : Fin 2 → ↥P4.parts := fun k => Shadow.label P4 (σ (Shadow.vertex 1 k))
  have hg0 : g 0 = p4Vert i := by simp only [g, p4Label_eq, h0]
  have hg1 : g 1 = p4Vert j := by simp only [g, p4Label_eq, h1]
  have hne : p4Vert i ≠ p4Vert j := fun h => hij (p4Vert_injective h)
  have hT_mem : ∀ v : ↥P4.parts, v ∈ Finset.univ.image g ↔ v = p4Vert i ∨ v = p4Vert j := by
    intro v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, _, rfl⟩
      fin_cases k
      · exact Or.inl hg0
      · exact Or.inr hg1
    · rintro (rfl | rfl)
      · exact ⟨0, Finset.mem_univ _, hg0⟩
      · exact ⟨1, Finset.mem_univ _, hg1⟩
  have hT_eq : Finset.univ.image g = {p4Vert i, p4Vert j} := by
    ext v; rw [hT_mem]; simp
  have hcond : (Finset.univ.image g).card = 1 + 1 ∧
      ∃ x : Z0, ∀ E ∈ Finset.univ.image g, x ∈ closure E.val := by
    refine ⟨by rw [hT_eq, Finset.card_pair hne], ?_⟩
    obtain ⟨x, hxi, hxj⟩ := hmeet
    refine ⟨x, fun E hE => ?_⟩
    rcases (hT_mem E).mp hE with rfl | rfl
    · exact hxi
    · exact hxj
  have hsim : Shadow.simplexImage P4 1 σ =
      Finsupp.single (⟨Finset.univ.image g, hcond⟩ : nerveFaces P4 1)
        (@pullSign (Fin 2) ↥P4.parts _ (nerveOrder P4) g Finset.univ : ℚ) := by
    unfold Shadow.simplexImage
    dsimp only
    exact dif_pos hcond
  rw [hsim]
  simp only [evalCocycle, Finsupp.linearCombination_single, smul_eq_mul]
  have huniv2 : ∀ k : Fin 2, k ∈ (Finset.univ : Finset (Fin 2)) ↔ k = 0 ∨ k = 1 := fun k => by
    fin_cases k <;> simp
  have hpull := @my_pullSign_pair (Fin 2) ↥P4.parts _ (nerveOrder P4) g Finset.univ 0 1 huniv2
    (by decide) (by rw [hg0, hg1]; exact hne)
  rw [hg0, hg1] at hpull
  rw [edgeCocycle_pair_any (le_refl P4) _ hT_mem hne, hpull, coarseIdx_refl, coarseIdx_refl,
    p4Idx_p4Vert, p4Idx_p4Vert]
  split_ifs <;> ring

theorem evalCocycle_nerveImage_aS1 :
    evalCocycle P4 (le_refl P4) (Shadow.nerveImage P4 1 aS1) = 1 := by
  have hv0 : baryCoord (Shadow.vertex 1 0) 1 = 0 := by
    show ((if (1 : Fin 2) = 0 then (1 : NNReal) else 0 : NNReal) : ℝ) = 0; simp
  have hv1 : baryCoord (Shadow.vertex 1 1) 1 = 1 := by
    show ((if (1 : Fin 2) = 1 then (1 : NNReal) else 0 : NNReal) : ℝ) = 1; simp
  have h1 : evalCocycle P4 (le_refl P4) (Shadow.simplexImage P4 1 (arcSimplex 0 (1 / 4))) = 1 := by
    rw [evalCocycle_simplexImage_pair (arcSimplex 0 (1 / 4)) 0 1 (by decide)
      (by show arcIdx (mkZ0R (0 + (1 / 4 - 0) * baryCoord (Shadow.vertex 1 0) 1)) = 0
          rw [hv0, mul_zero, add_zero]; exact arcIdx_mkZ0R_quarter_0 (by norm_num) (by norm_num))
      (by show arcIdx (mkZ0R (0 + (1 / 4 - 0) * baryCoord (Shadow.vertex 1 1) 1)) = 1
          rw [hv1, mul_one, zero_add]; exact arcIdx_mkZ0R_quarter_1 (by norm_num) (by norm_num))
      ⟨mkZ0R (1 / 4), mem_closure_arcPiece_of_Icc (i := 0) (by norm_num) (by norm_num),
        mem_closure_arcPiece_of_Icc (i := 1) (by norm_num) (by norm_num)⟩]
    decide
  have h2 : evalCocycle P4 (le_refl P4) (Shadow.simplexImage P4 1 (arcSimplex (1 / 4) (1 / 2))) = 0 := by
    rw [evalCocycle_simplexImage_pair (arcSimplex (1 / 4) (1 / 2)) 1 2 (by decide)
      (by show arcIdx (mkZ0R (1 / 4 + (1 / 2 - 1 / 4) * baryCoord (Shadow.vertex 1 0) 1)) = 1
          rw [hv0, mul_zero, add_zero]; exact arcIdx_mkZ0R_quarter_1 (by norm_num) (by norm_num))
      (by show arcIdx (mkZ0R (1 / 4 + (1 / 2 - 1 / 4) * baryCoord (Shadow.vertex 1 1) 1)) = 2
          rw [hv1, mul_one, show (1 / 4 : ℝ) + (1 / 2 - 1 / 4) = 1 / 2 by norm_num]
          exact arcIdx_mkZ0R_quarter_2 (by norm_num) (by norm_num))
      ⟨mkZ0R (1 / 2), mem_closure_arcPiece_of_Icc (i := 1) (by norm_num) (by norm_num),
        mem_closure_arcPiece_of_Icc (i := 2) (by norm_num) (by norm_num)⟩]
    decide
  have h3 : evalCocycle P4 (le_refl P4) (Shadow.simplexImage P4 1 (arcSimplex (1 / 2) (3 / 4))) = 0 := by
    rw [evalCocycle_simplexImage_pair (arcSimplex (1 / 2) (3 / 4)) 2 3 (by decide)
      (by show arcIdx (mkZ0R (1 / 2 + (3 / 4 - 1 / 2) * baryCoord (Shadow.vertex 1 0) 1)) = 2
          rw [hv0, mul_zero, add_zero]; exact arcIdx_mkZ0R_quarter_2 (by norm_num) (by norm_num))
      (by show arcIdx (mkZ0R (1 / 2 + (3 / 4 - 1 / 2) * baryCoord (Shadow.vertex 1 1) 1)) = 3
          rw [hv1, mul_one, show (1 / 2 : ℝ) + (3 / 4 - 1 / 2) = 3 / 4 by norm_num]
          exact arcIdx_mkZ0R_quarter_3 (by norm_num) (by norm_num))
      ⟨mkZ0R (3 / 4), mem_closure_arcPiece_of_Icc (i := 2) (by norm_num) (by norm_num),
        mem_closure_arcPiece_of_Icc (i := 3)
          (show ((3 : ℕ) : ℝ) / 4 ≤ 3 / 4 by norm_num)
          (show (3 / 4 : ℝ) ≤ (((3 : ℕ) : ℝ) + 1) / 4 by norm_num)⟩]
    decide
  have h4 : evalCocycle P4 (le_refl P4) (Shadow.simplexImage P4 1 (arcSimplex (3 / 4) 1)) = 0 := by
    rw [evalCocycle_simplexImage_pair (arcSimplex (3 / 4) 1) 3 0 (by decide)
      (by show arcIdx (mkZ0R (3 / 4 + (1 - 3 / 4) * baryCoord (Shadow.vertex 1 0) 1)) = 3
          rw [hv0, mul_zero, add_zero]; exact arcIdx_mkZ0R_quarter_3 (by norm_num) (by norm_num))
      (by show arcIdx (mkZ0R (3 / 4 + (1 - 3 / 4) * baryCoord (Shadow.vertex 1 1) 1)) = 0
          rw [hv1, mul_one, show (3 / 4 : ℝ) + (1 - 3 / 4) = 1 by norm_num,
            show mkZ0R 1 = mkZ0R 0 by simpa using mkZ0R_add_one 0]
          exact arcIdx_mkZ0R_quarter_0 (by norm_num) (by norm_num))
      ⟨mkZ0R 1, mem_closure_arcPiece_of_Icc (i := 3)
          (show ((3 : ℕ) : ℝ) / 4 ≤ 1 by norm_num)
          (show (1 : ℝ) ≤ (((3 : ℕ) : ℝ) + 1) / 4 by norm_num),
        by rw [show mkZ0R 1 = mkZ0R 0 by simpa using mkZ0R_add_one 0]
           exact mem_closure_arcPiece_of_Icc (i := 0) (by norm_num) (by norm_num)⟩]
    decide
  unfold Shadow.nerveImage Shadow.coefficients
  rw [iCycles_aS1]
  unfold aS1Chain VFC.simplexChain
  simp only [map_add, Finsupp.linearCombination_single, one_smul]
  rw [h1, h2, h3, h4]
  norm_num

/-- From `Shadow.Matches 1 (D0.z 1 rfl) cS1`, every cycle `b` representing `D0.z 1 rfl` has
`evalCocycle Q hQP (Shadow.projection Q 1 b) = 1` on every refinement `Q ≥ P4`. -/
theorem evalCocycle_projection_eq_one
    (hMatch : Shadow.Matches 1 (D0.z 1 rfl) cS1)
    (b : (derivedLimit (nerveSystem ℚ Z0)).cycles (-(1 : ℤ)))
    (hb : (derivedLimit (nerveSystem ℚ Z0)).homologyπ (-(1 : ℤ)) b = D0.z 1 rfl)
    (Q : Pieces Z0) (hQP : P4 ≤ Q) :
    evalCocycle Q hQP (Shadow.projection Q 1 b) = 1 := by
  have hP4 : evalCocycle P4 (le_refl P4) (Shadow.projection P4 1 b) = 1 := by
    obtain ⟨e, he⟩ := (hMatch P4).2 aS1 rfl small_P4_aS1 b hb
    have hsub := congrArg (evalCocycle P4 (le_refl P4)) he
    rw [map_sub, evalCocycle_nerveBoundary, evalCocycle_nerveImage_aS1] at hsub
    linarith
  set x := (derivedLimit (nerveSystem ℚ Z0)).iCycles (-(1 : ℤ)) b
  have hdx : (derivedLimit (nerveSystem ℚ Z0)).d (-(1 : ℤ)) 0 x = 0 := by
    have h := ConcreteCategory.congr_hom
      ((derivedLimit (nerveSystem ℚ Z0)).iCycles_d (-(1 : ℤ)) 0) b
    exact h.trans rfl
  let σ : Fin 2 →o Pieces Z0 :=
    { toFun := fun k => if k = 0 then P4 else Q
      monotone' := fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact hQP
        · exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hij |>.elim
        · exact le_rfl }
  have hsucc := derivedLimit_d_succ (nerveSystem ℚ Z0) (-(1 : ℤ)) x 0 σ
  have hzero : (derivedLimit (nerveSystem ℚ Z0)).d (-(1 : ℤ)) (-(1 : ℤ) + 1) x (0 + 1) σ = 0 := by
    have h0 : (derivedLimit (nerveSystem ℚ Z0)).d (-(1 : ℤ)) (-(1 : ℤ) + 1) x = 0 := hdx
    rw [h0]; rfl
  rw [hzero] at hsucc
  have hf0 : faceChain σ 0 = OrderHom.const (Fin 1) Q := by
    ext k; fin_cases k; rfl
  have hf1 : faceChain σ 1 = OrderHom.const (Fin 1) P4 := by
    ext k; fin_cases k; rfl
  let yP4 : ((nerveSystem ℚ Z0).obj P4).X (-(1 : ℤ)) := x 0 (OrderHom.const (Fin 1) P4)
  let yQ : ((nerveSystem ℚ Z0).obj Q).X (-(1 : ℤ)) := x 0 (OrderHom.const (Fin 1) Q)
  let y1 : ((nerveSystem ℚ Z0).obj P4).X (-(2 : ℤ)) := x 1 σ
  have hsum :
      -(((nerveSystem ℚ Z0).obj P4).d (-(2 : ℤ)) (-(1 : ℤ)) y1) +
        (((nerveSystem ℚ Z0).step hQP).f (-(1 : ℤ)) yQ - yP4) = 0 := by
    have hstep_congr : ∀ {τ₁ τ₂ : Fin 1 →o Pieces Z0} (_ : τ₁ = τ₂)
        (h1 : P4 ≤ τ₁ 0) (h2 : P4 ≤ τ₂ 0),
        ((nerveSystem ℚ Z0).step h1).f (-(1 : ℤ)) (x 0 τ₁) =
          ((nerveSystem ℚ Z0).step h2).f (-(1 : ℤ)) (x 0 τ₂) := by
      rintro _ _ rfl _ _; rfl
    have hcast_eq :
        (0 : ((nerveSystem ℚ Z0).obj (σ 0)).X (-(1 : ℤ))) =
        (-1 : ℚ) ^ (1 : ℕ) • ((nerveSystem ℚ Z0).obj (σ 0)).d (-(2 : ℤ)) (-(1 : ℤ)) (x 1 σ) +
          ∑ k : Fin 2, (-1 : ℚ) ^ (k : ℕ) •
            (((nerveSystem ℚ Z0).step (σ.mono (Fin.le_def.2 (Nat.zero_le (k.succAbove 0)) :
              (0 : Fin 2) ≤ k.succAbove 0))).f (-(1 : ℤ))
              (show ((nerveSystem ℚ Z0).obj (σ (k.succAbove 0))).X (-(1 : ℤ)) from
                x 0 (faceChain σ k))) := hsucc
    rw [Fin.sum_univ_two] at hcast_eq
    have hterm0 : (((nerveSystem ℚ Z0).step (σ.mono (Fin.le_def.2 (Nat.zero_le ((0 : Fin 2).succAbove 0)) :
        (0 : Fin 2) ≤ (0 : Fin 2).succAbove 0))).f (-(1 : ℤ))
        (show ((nerveSystem ℚ Z0).obj (σ ((0 : Fin 2).succAbove 0))).X (-(1 : ℤ)) from
          x 0 (faceChain σ 0))) =
        ((nerveSystem ℚ Z0).step hQP).f (-(1 : ℤ)) yQ :=
      hstep_congr hf0 _ hQP
    have hterm1 : (((nerveSystem ℚ Z0).step (σ.mono (Fin.le_def.2 (Nat.zero_le ((1 : Fin 2).succAbove 0)) :
        (0 : Fin 2) ≤ (1 : Fin 2).succAbove 0))).f (-(1 : ℤ))
        (show ((nerveSystem ℚ Z0).obj (σ ((1 : Fin 2).succAbove 0))).X (-(1 : ℤ)) from
          x 0 (faceChain σ 1))) = yP4 := by
      refine (hstep_congr hf1 _ (le_refl P4)).trans ?_
      change ((nerveSystem ℚ Z0).step (le_refl P4)).f (-(1 : ℤ)) yP4 = yP4
      rw [(nerveSystem ℚ Z0).step_id P4]; rfl
    change (0 : ((nerveSystem ℚ Z0).obj P4).X (-(1 : ℤ))) =
        (-1 : ℚ) ^ (1 : ℕ) • ((nerveSystem ℚ Z0).obj P4).d (-(2 : ℤ)) (-(1 : ℤ)) y1 +
          ((-1 : ℚ) ^ (0 : ℕ) • _ + (-1 : ℚ) ^ (1 : ℕ) • _) at hcast_eq
    rw [hterm0, hterm1] at hcast_eq
    simp only [pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg] at hcast_eq
    exact hcast_eq.symm
  have hev := congrArg (fun u => evalCocycle P4 (le_refl P4) (nerveBasis ℚ Z0 P4 1 u)) hsum
  simp only [map_zero, map_add, map_sub, map_neg] at hev
  have hd_zero : evalCocycle P4 (le_refl P4)
      (nerveBasis ℚ Z0 P4 1 (((nerveSystem ℚ Z0).obj P4).d (-(2 : ℤ)) (-(1 : ℤ)) y1)) = 0 :=
    (congrArg (evalCocycle P4 (le_refl P4)) (nerveCoordinates_d ℚ P4 1 y1)).trans
      (evalCocycle_nerveBoundary P4 (le_refl P4) _)
  have hstep_eval : evalCocycle P4 (le_refl P4)
      (nerveBasis ℚ Z0 P4 1 (((nerveSystem ℚ Z0).step hQP).f (-(1 : ℤ)) yQ)) =
      evalCocycle Q hQP (Shadow.projection Q 1 b) :=
    (congrArg (evalCocycle P4 (le_refl P4)) (nerveBasis_step ℚ hQP 1 yQ)).trans
      (evalCocycle_nerveMap Q hQP _)
  have hp4_eval : evalCocycle P4 (le_refl P4) (nerveBasis ℚ Z0 P4 1 yP4) = 1 := hP4
  rw [hd_zero, hstep_eval, hp4_eval, neg_zero, zero_add] at hev
  linarith

end Stage2B

end SectionMatchAgreementRefutation

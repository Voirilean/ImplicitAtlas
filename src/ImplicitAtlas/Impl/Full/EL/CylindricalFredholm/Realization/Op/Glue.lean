import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Ends
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakPullback.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Banach.Basic

/-!
# Compatibility of the images on chart overlaps and collars

The naturality hypotheses on the operators are applied to global smooth test sections, which gives
the transformation law of the first order jets.  Together with the chain rule for weak derivatives
this shows that the images of a section agree on the punctured overlaps and on the collars.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op

open MeasureTheory Set Filter Matrix
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakMultiplier weakPullback
  HasSmoothChartInverse)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (gluedTopology continuousOn_chart_symm t2Space_glued)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (unitMultiIndex unitMultiIndex_mem unit_weakDeriv)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (change_mem deriv_restrict)
open scoped ENNReal Topology ContDiff

set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## General tools -/

theorem ae_restrict_of_locally {S : Set PlaneCoord} (hS : IsOpen S) {p : PlaneCoord → Prop}
    (h : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᵐ y ∂volume.restrict V, p y) :
    ∀ᵐ y ∂volume.restrict S, p y := by
  choose V hVo hxV hVp using h
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : S => V x.1 x.2)
    (fun x => hVo x.1 x.2)
  have hsub : S ⊆ ⋃ x ∈ T, V x.1 x.2 := by
    rw [hU]
    exact fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV x hx⟩
  have h2 : ∀ᵐ y ∂volume.restrict (⋃ x ∈ T, V x.1 x.2), p y :=
    (ae_restrict_biUnion_iff (fun x : S => V x.1 x.2) hT p).2 fun x _ => hVp x.1 x.2
  exact h2.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))

theorem weakFinSum {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord} {α : Type*}
    (s : Finset α) (f g : α → PlaneCoord → ℝ) (h : ∀ j ∈ s, chartWeakDeriv U v (f j) (g j)) :
    chartWeakDeriv U v (fun x => ∑ j ∈ s, f j x) (fun x => ∑ j ∈ s, g j x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using weakConst U v 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact weakAdd hU (h a (Finset.mem_cons_self _ _))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem sobolev_memLp {W : Set PlaneCoord} (hW : IsOpen W) {k : ℕ} (hk : 0 < k)
    {f : PlaneCoord → ι → ℝ} (h : IsChartSobolevVec W k 2 f) {g : Fin 2 → PlaneCoord → ι → ℝ}
    (hg : ∀ d i, chartWeakDeriv W (planeDir d) (fun y => f y i) (fun y => g d y i)) (i : ι) :
    Memℒp (fun y => f y i) 2 (volume.restrict W) ∧
      ∀ d, Memℒp (fun y => g d y i) 2 (volume.restrict W) := by
  obtain ⟨G, hG⟩ := h i
  refine ⟨?_, fun d => ?_⟩
  · have h0 := hG (0, 0) (extMemIdx k)
    have e : (fun y => f y i) =ᵐ[volume.restrict W] G (0, 0) := h0.1
    exact h0.2.ae_eq e.symm
  · have h1 := unit_weakDeriv hk hG d
    have e := weakWordUnique_ae W hW [planeDir d] _ _ _ _ EventuallyEq.rfl
      ⟨_, EventuallyEq.rfl, hg d i⟩ ⟨_, EventuallyEq.rfl, h1⟩
    exact ((hG (unitMultiIndex d) (unitMultiIndex_mem hk d)).2).ae_eq e.symm
where
  extMemIdx (k : ℕ) : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extMem_idx.mpr
      (Nat.zero_le _)

theorem exists_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    (y : E) {r : ℝ} (hr : 0 < r) : ∃ χ : E → ℝ, (∀ m : ℕ, ContDiff ℝ m χ) ∧
      (∀ z ∈ Metric.closedBall y (r / 2), χ z = 1) ∧
      ∀ z ∉ Metric.closedBall y r, χ z = 0 := by
  let f : ContDiffBump y := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨f, fun m => f.contDiff, fun z hz => f.one_of_mem_closedBall hz, fun z hz => ?_⟩
  refine f.zero_of_le_dist ?_
  rw [Metric.mem_closedBall, not_le] at hz
  exact hz.le

theorem continuousOn_applySmooth (P : ChartFirstOrder ι) {U V : Set PlaneCoord} (hU : IsOpen U)
    (hP : P.SmoothEllipticOn V) (hUV : U ⊆ V) (u : PlaneCoord → ι → ℝ)
    (hu : ∀ m : ℕ, ContDiffOn ℝ m u U) : ContinuousOn (fun x => P.applySmooth u x) U := by
  have hd : ContinuousOn (fun x => fderiv ℝ u x) U :=
    (hu 1).continuousOn_fderiv_of_isOpen hU le_rfl
  refine continuousOn_pi.2 fun i => ?_
  have e : (fun x => P.applySmooth u x i) = fun x =>
      (∑ d : Fin 2, ∑ j, P.A x d i j * fderiv ℝ u x (planeDir d) j) + ∑ j, P.B x i j * u x j := by
    funext x
    simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.add_apply, Finset.sum_apply]
    rfl
  rw [e]
  refine ContinuousOn.add (continuousOn_finset_sum _ fun d _ =>
    continuousOn_finset_sum _ fun j _ => ?_) (continuousOn_finset_sum _ fun j _ => ?_)
  · refine ContinuousOn.mul ((hP.1 d i j 0).continuousOn.mono hUV) ?_
    exact (continuous_apply j).comp_continuousOn (hd.clm_apply continuousOn_const)
  · exact ((hP.2.1 i j 0).continuousOn.mono hUV).mul
      ((continuous_apply j).comp_continuousOn (hu 0).continuousOn)

/-! ## Jets under a change of coordinates and of frame -/

/-- The first jet of `(M v) ∘ σ` at `z`, where `y = σ z` and `(v, dv)` is the jet of `v` at `y`. -/
def pushJet (σ : PlaneCoord → PlaneCoord) (M : PlaneCoord → Matrix ι ι ℝ) (z y : PlaneCoord)
    (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) : Fin 2 → ι → ℝ :=
  fun d i => ∑ d' : Fin 2, (fderiv ℝ σ z (planeDir d)) d' *
    ∑ j, (fderiv ℝ (fun w => M w i j) y (planeDir d') * v j + M y i j * dv d' j)

theorem plane_apply (L : PlaneCoord →L[ℝ] ℝ) (u : PlaneCoord) :
    L u = ∑ d : Fin 2, u d * L (planeDir d) := by
  have e : u = u 0 • planeDir 0 + u 1 • planeDir 1 := by
    ext c
    fin_cases c <;> simp [planeDir]
  conv_lhs => rw [e]
  rw [map_add, _root_.map_smul, _root_.map_smul, Fin.sum_univ_two]
  rfl

theorem fderiv_push {M : PlaneCoord → Matrix ι ι ℝ} {vh : PlaneCoord → ι → ℝ}
    {σ : PlaneCoord → PlaneCoord} {z y : PlaneCoord}
    (hσ : DifferentiableAt ℝ σ z) (hz : σ z = y)
    (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) y)
    (hv : ∀ i, DifferentiableAt ℝ (fun w => vh w i) y)
    (S : PlaneCoord → ι → ℝ) (hS : S =ᶠ[𝓝 z] fun u => M (σ u) *ᵥ vh (σ u)) (d : Fin 2) :
    fderiv ℝ S z (planeDir d) =
      pushJet σ M z y (vh y) (fun d' i => fderiv ℝ (fun w => vh w i) y (planeDir d')) d := by
  have hcomp : ∀ i, HasFDerivAt (fun u => (M (σ u) *ᵥ vh (σ u)) i)
      ((∑ j, (M y i j • fderiv ℝ (fun w => vh w j) y +
        vh y j • fderiv ℝ (fun w => M w i j) y)).comp (fderiv ℝ σ z)) z := by
    intro i
    have h1 : HasFDerivAt (fun w => ∑ j, M w i j * vh w j)
        (∑ j, (M y i j • fderiv ℝ (fun w => vh w j) y +
          vh y j • fderiv ℝ (fun w => M w i j) y)) y :=
      HasFDerivAt.sum fun j _ => (hM i j).hasFDerivAt.mul (hv j).hasFDerivAt
    rw [← hz] at h1
    have h2 := h1.comp z hσ.hasFDerivAt
    rw [hz] at h2
    exact h2
  rw [hS.fderiv_eq, (hasFDerivAt_pi.2 hcomp).fderiv]
  funext i
  show (∑ j, (M y i j • fderiv ℝ (fun w => vh w j) y +
      vh y j • fderiv ℝ (fun w => M w i j) y)) (fderiv ℝ σ z (planeDir d)) = _
  rw [plane_apply]
  refine Finset.sum_congr rfl fun d' _ => ?_
  congr 1
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Inversion of the chain rule for the two partial derivatives. -/
theorem jet_invert (L : PlaneCoord →L[ℝ] PlaneCoord) (w : PlaneCoord) (d : Fin 2)
    (hid : L w = planeDir d) (g R : Fin 2 → ℝ)
    (h : ∀ d', ∑ c : Fin 2, (L (planeDir d')) c * g c = R d') :
    g d = ∑ d' : Fin 2, w d' * R d' := by
  have e : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by
    ext c
    fin_cases c <;> simp [planeDir]
  have hc : ∀ c : Fin 2, w 0 * (L (planeDir 0)) c + w 1 * (L (planeDir 1)) c =
      (planeDir d) c := by
    intro c
    have h1 := hid
    rw [e, map_add, _root_.map_smul, _root_.map_smul] at h1
    have h' := congrArg (fun v : PlaneCoord => v c) h1
    simpa using h'
  have hd : g d = (planeDir d) 0 * g 0 + (planeDir d) 1 * g 1 := by
    fin_cases d <;> simp [planeDir]
  have h0 := hc 0
  have h1 := hc 1
  rw [Fin.sum_univ_two, ← h 0, ← h 1]
  simp only [Fin.sum_univ_two]
  rw [hd, ← h0, ← h1]
  ring

theorem transport_local {W W' V V' : Set PlaneCoord} (hW : IsOpen W) (hW' : IsOpen W')
    (hV : IsOpen V) (hV' : IsOpen V') {τ σ : PlaneCoord → PlaneCoord}
    (hτ : ∀ r : ℕ, ContDiffOn ℝ r τ W) (hσ : ∀ r : ℕ, ContDiffOn ℝ r σ W')
    (hτm : MapsTo τ W W') (hσm : MapsTo σ W' W)
    (hστ : ∀ y ∈ W, σ (τ y) = y) (hτσ : ∀ z ∈ W', τ (σ z) = z)
    (hVc : IsChartRelCompact V W) (hV'c : IsChartRelCompact V' W')
    (hVV' : MapsTo τ (closure V) V')
    (M : PlaneCoord → Matrix ι ι ℝ) (hM : ∀ i j, SmoothOnAll W (fun y => M y i j))
    (ua ub : PlaneCoord → ι → ℝ) (dua dub : Fin 2 → PlaneCoord → ι → ℝ)
    (ha : ∀ d i, chartWeakDeriv W (planeDir d) (fun y => ua y i) (fun y => dua d y i))
    (hb : ∀ d i, chartWeakDeriv W' (planeDir d) (fun z => ub z i) (fun z => dub d z i))
    (hL : ∀ i, Memℒp (fun z => ub z i) 2 (volume.restrict V') ∧
      ∀ d, Memℒp (fun z => dub d z i) 2 (volume.restrict V'))
    (hub : ∀ᵐ y ∂volume.restrict W, ub (τ y) = M y *ᵥ ua y) :
    ∀ᵐ x ∂volume.restrict V, ub (τ x) = M x *ᵥ ua x ∧
      (fun d => dub d (τ x)) = pushJet σ M (τ x) x (ua x) (fun d => dua d x) := by
  have hVW : V ⊆ W := subset_closure.trans hVc.2
  have hV'W : V' ⊆ W' := subset_closure.trans hV'c.2
  have himg : τ '' W = W' :=
    Subset.antisymm hτm.image_subset fun z hz => ⟨σ z, hσm hz, hτσ z hz⟩
  have hinv : HasSmoothChartInverse W τ :=
    ⟨by rw [himg]; exact hW', σ, fun r => by rw [himg]; exact hσ r, fun x hx => hστ x hx⟩
  have hpull : ∀ (i : ι) (v : PlaneCoord), chartWeakDeriv V v (fun x => ub (τ x) i)
      (fun x => ∑ d : Fin 2, ((fderiv ℝ τ x) v) d * dub d (τ x) i) := by
    intro i v
    exact weakPullback W W' hW hW' τ hτ hτm hinv V hV hVc V' hV' hV'c hVV' 2 exponent_two
      (fun z => ub z i) (fun d z => dub d z i) (hL i).1
      (fun d => ⟨deriv_restrict hV' hW' hV'W (hb d i), (hL i).2 d⟩) v
  have hlin : ∀ (i : ι) (d' : Fin 2), chartWeakDeriv V (planeDir d')
      (fun x => ∑ j, M x i j * ua x j)
      (fun x => ∑ j, (M x i j * dua d' x j +
        ua x j * fderiv ℝ (fun w => M w i j) x (planeDir d'))) := by
    intro i d'
    refine weakFinSum hV Finset.univ _ _ fun j _ => ?_
    exact weakMultiplier V hV (planeDir d') (fun x => M x i j) _ _
      (fun m => (hM i j m).mono hVW) (deriv_restrict hV hW hVW (ha d' j))
  have hubV : ∀ᵐ x ∂volume.restrict V, ub (τ x) = M x *ᵥ ua x :=
    hub.filter_mono (ae_mono (Measure.restrict_mono hVW le_rfl))
  have heq : ∀ i, (fun x => ub (τ x) i) =ᵐ[volume.restrict V] fun x => ∑ j, M x i j * ua x j := by
    intro i
    refine hubV.mono fun x hx => ?_
    show ub (τ x) i = _
    rw [hx]
    rfl
  have huniq : ∀ i d', ∀ᵐ x ∂volume.restrict V,
      ∑ d : Fin 2, ((fderiv ℝ τ x) (planeDir d')) d * dub d (τ x) i =
        ∑ j, (M x i j * dua d' x j + ua x j * fderiv ℝ (fun w => M w i j) x (planeDir d')) := by
    intro i d'
    have h1 : chartWeakDerivWord V [planeDir d'] (fun x => ub (τ x) i)
        (fun x => ∑ d : Fin 2, ((fderiv ℝ τ x) (planeDir d')) d * dub d (τ x) i) :=
      ⟨_, EventuallyEq.rfl, hpull i (planeDir d')⟩
    have h2 : chartWeakDerivWord V [planeDir d'] (fun x => ∑ j, M x i j * ua x j)
        (fun x => ∑ j, (M x i j * dua d' x j +
          ua x j * fderiv ℝ (fun w => M w i j) x (planeDir d'))) :=
      ⟨_, EventuallyEq.rfl, hlin i d'⟩
    exact weakWordUnique_ae V hV _ _ _ _ _ (heq i) h1 h2
  have hall : ∀ᵐ x ∂volume.restrict V, ∀ i d',
      ∑ d : Fin 2, ((fderiv ℝ τ x) (planeDir d')) d * dub d (τ x) i =
        ∑ j, (M x i j * dua d' x j + ua x j * fderiv ℝ (fun w => M w i j) x (planeDir d')) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun d' => huniq i d'
  filter_upwards [hall, hubV, ae_restrict_mem hV.measurableSet] with x hx hux hxV
  refine ⟨hux, ?_⟩
  have hxW := hVW hxV
  funext d i
  have hτd : DifferentiableAt ℝ τ x :=
    ((hτ 1).contDiffAt (hW.mem_nhds hxW)).differentiableAt le_rfl
  have hσd : DifferentiableAt ℝ σ (τ x) :=
    ((hσ 1).contDiffAt (hW'.mem_nhds (hτm hxW))).differentiableAt le_rfl
  have hid : fderiv ℝ τ x (fderiv ℝ σ (τ x) (planeDir d)) = planeDir d := by
    have h1 : (τ ∘ σ) =ᶠ[𝓝 (τ x)] id := by
      filter_upwards [hW'.mem_nhds (hτm hxW)] with z hz using hτσ z hz
    have h2 : HasFDerivAt (τ ∘ σ) ((fderiv ℝ τ x).comp (fderiv ℝ σ (τ x))) (τ x) := by
      have h3 : HasFDerivAt τ (fderiv ℝ τ x) (σ (τ x)) := by
        rw [hστ x hxW]
        exact hτd.hasFDerivAt
      exact h3.comp (τ x) hσd.hasFDerivAt
    have h4 := (h2.congr_of_eventuallyEq h1.symm).unique (hasFDerivAt_id (τ x))
    exact DFunLike.congr_fun h4 (planeDir d)
  show dub d (τ x) i = ∑ d' : Fin 2, (fderiv ℝ σ (τ x) (planeDir d)) d' *
    ∑ j, (fderiv ℝ (fun w => M w i j) x (planeDir d') * ua x j + M x i j * dua d' x j)
  refine jet_invert (fderiv ℝ τ x) _ d hid (fun c => dub c (τ x) i)
    (fun d' => ∑ j, (fderiv ℝ (fun w => M w i j) x (planeDir d') * ua x j +
      M x i j * dua d' x j)) fun d' => ?_
  rw [hx i d']
  exact Finset.sum_congr rfl fun j _ => by ring

/-- If the jet transformation law holds, then weak solutions transform accordingly. -/
theorem transport {W W' : Set PlaneCoord} (hW : IsOpen W) (hW' : IsOpen W')
    {τ σ : PlaneCoord → PlaneCoord}
    (hτ : ∀ r : ℕ, ContDiffOn ℝ r τ W) (hσ : ∀ r : ℕ, ContDiffOn ℝ r σ W')
    (hτm : MapsTo τ W W') (hσm : MapsTo σ W' W)
    (hστ : ∀ y ∈ W, σ (τ y) = y) (hτσ : ∀ z ∈ W', τ (σ z) = z)
    (M N : PlaneCoord → Matrix ι ι ℝ) (hM : ∀ i j, SmoothOnAll W (fun y => M y i j))
    (Pa Pb : ChartFirstOrder ι)
    (H : ∀ y ∈ W, ∀ (v : ι → ℝ) (dv : Fin 2 → ι → ℝ),
      Pb.onJet (τ y) (M y *ᵥ v) (pushJet σ M (τ y) y v dv) = N y *ᵥ Pa.onJet y v dv)
    (ua ub : PlaneCoord → ι → ℝ) (dua dub : Fin 2 → PlaneCoord → ι → ℝ)
    (ha : ∀ d i, chartWeakDeriv W (planeDir d) (fun y => ua y i) (fun y => dua d y i))
    (hb : ∀ d i, chartWeakDeriv W' (planeDir d) (fun z => ub z i) (fun z => dub d z i))
    (hbL : ∀ z ∈ W', ∃ V', IsOpen V' ∧ z ∈ V' ∧ V' ⊆ W' ∧ ∀ i,
      Memℒp (fun z => ub z i) 2 (volume.restrict V') ∧
        ∀ d, Memℒp (fun z => dub d z i) 2 (volume.restrict V'))
    (hub : ∀ᵐ y ∂volume.restrict W, ub (τ y) = M y *ᵥ ua y) :
    ∀ᵐ y ∂volume.restrict W,
      Pb.onJet (τ y) (ub (τ y)) (fun d => dub d (τ y)) =
        N y *ᵥ Pa.onJet y (ua y) (fun d => dua d y) := by
  have hloc : ∀ᵐ y ∂volume.restrict W, ub (τ y) = M y *ᵥ ua y ∧
      (fun d => dub d (τ y)) = pushJet σ M (τ y) y (ua y) (fun d => dua d y) := by
    refine ae_restrict_of_locally hW fun y0 hy0 => ?_
    obtain ⟨V0, hV0o, hzV0, hV0W, hV0⟩ := hbL _ (hτm hy0)
    obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.1 hV0o _ hzV0
    obtain ⟨V', hV'⟩ : ∃ V' : Set PlaneCoord, V' = Metric.ball (τ y0) (r1 / 2) := ⟨_, rfl⟩
    have hV'o : IsOpen V' := hV' ▸ Metric.isOpen_ball
    have hcl' : closure V' ⊆ V0 := by
      rw [hV']
      exact Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball (by linarith)).trans hb1)
    have hcc' : IsCompact (closure V') := by
      rw [hV']
      exact Metric.isBounded_ball.isCompact_closure
    have hzV' : τ y0 ∈ V' := by
      rw [hV']
      exact Metric.mem_ball_self (by linarith)
    have hopen : IsOpen (W ∩ τ ⁻¹' V') := (hτ 0).continuousOn.isOpen_inter_preimage hW hV'o
    obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.1 hopen y0 ⟨hy0, hzV'⟩
    obtain ⟨V, hV⟩ : ∃ V : Set PlaneCoord, V = Metric.ball y0 (r2 / 2) := ⟨_, rfl⟩
    have hVo : IsOpen V := hV ▸ Metric.isOpen_ball
    have hclV : closure V ⊆ W ∩ τ ⁻¹' V' := by
      rw [hV]
      exact Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball (by linarith)).trans hb2)
    have hccV : IsCompact (closure V) := by
      rw [hV]
      exact Metric.isBounded_ball.isCompact_closure
    have hyV : y0 ∈ V := by
      rw [hV]
      exact Metric.mem_ball_self (by linarith)
    have hle : volume.restrict V' ≤ volume.restrict V0 :=
      Measure.restrict_mono (subset_closure.trans hcl') le_rfl
    have hc1 : IsChartRelCompact V W := ⟨hccV, fun x hx => (hclV hx).1⟩
    have hc2 : IsChartRelCompact V' W' := ⟨hcc', hcl'.trans hV0W⟩
    have hmap : MapsTo τ (closure V) V' := fun x hx => (hclV hx).2
    have hL : ∀ i, Memℒp (fun z => ub z i) 2 (volume.restrict V') ∧
        ∀ d, Memℒp (fun z => dub d z i) 2 (volume.restrict V') := fun i =>
      ⟨(hV0 i).1.mono_measure hle, fun d => ((hV0 i).2 d).mono_measure hle⟩
    exact ⟨V, hVo, hyV, transport_local hW hW' hVo hV'o hτ hσ hτm hσm hστ hτσ hc1 hc2 hmap
      M hM ua ub dua dub ha hb hL hub⟩
  filter_upwards [hloc, ae_restrict_mem hW.measurableSet] with x hx hxW
  rw [hx.1, hx.2]
  exact H x hxW (ua x) (fun d => dua d x)

/-! ## Test jets -/

def affineJet (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) : PlaneCoord → ι → ℝ :=
  fun w i => v i + ∑ d : Fin 2, (w d - y d) * dv d i

theorem affineJet_smooth (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) (i : ι) (m : ℕ) :
    ContDiff ℝ m (fun w => affineJet y v dv w i) :=
  contDiff_const.add (ContDiff.sum fun d _ =>
    (((EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const).mul
      contDiff_const)

theorem affineJet_self (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) :
    affineJet y v dv y = v := by
  funext i
  simp [affineJet]

theorem affineJet_deriv (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) :
    (fun d' i => fderiv ℝ (fun w => affineJet y v dv w i) y (planeDir d')) = dv := by
  funext d' i
  have h : HasFDerivAt (fun w => affineJet y v dv w i)
      (∑ d : Fin 2, dv d i • (EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ)) y :=
    (HasFDerivAt.sum fun d _ =>
      (((EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).hasFDerivAt.sub_const (y d)).mul_const
        (dv d i))).const_add (v i)
  rw [h.fderiv, ContinuousLinearMap.sum_apply, Fin.sum_univ_two]
  fin_cases d' <;> simp [planeDir]

def perJet (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) : PlaneCoord → ι → ℝ :=
  fun z i => v i + dv 0 i / (2 * Real.pi) * Real.sin (2 * Real.pi * (z 0 - y 0)) +
    dv 1 i * (z 1 - y 1)

theorem perJet_smooth (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) (i : ι) (m : ℕ) :
    ContDiff ℝ m (fun w => perJet y v dv w i) := by
  have h0 : ContDiff ℝ m (fun w : PlaneCoord => w 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ m (fun w : PlaneCoord => w 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul (h0.sub contDiff_const))))).add
    (contDiff_const.mul (h1.sub contDiff_const))

theorem perJet_self (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) :
    perJet y v dv y = v := by
  funext i
  simp [perJet]

theorem perJet_periodic (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) (z : PlaneCoord)
    (m : ℤ) : perJet y v dv (z + (m : ℝ) • planeDir 0) = perJet y v dv z := by
  funext i
  have h0 : (z + (m : ℝ) • planeDir 0) 0 = z 0 + m := by simp [planeDir]
  have h1 : (z + (m : ℝ) • planeDir 0) 1 = z 1 := by simp [planeDir]
  unfold perJet
  rw [h0, h1]
  have e : 2 * Real.pi * (z 0 + m - y 0) = 2 * Real.pi * (z 0 - y 0) + m * (2 * Real.pi) := by
    ring
  rw [e, Real.sin_add_int_mul_two_pi]

theorem perJet_deriv (y : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) (d' : Fin 2) (i : ι) :
    fderiv ℝ (fun w => perJet y v dv w i) y (planeDir d') = dv d' i := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt (x := y)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt (x := y)
  have hs := ((h0.sub_const (y 0)).const_mul (2 * Real.pi)).sin
  have h := ((hs.const_mul (dv 0 i / (2 * Real.pi))).const_add (v i)).add
    ((h1.sub_const (y 1)).const_mul (dv 1 i))
  have h' : HasFDerivAt (fun w => perJet y v dv w i) _ y := h
  rw [h'.fderiv]
  have e : (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y - y 0 = 0 := sub_self _
  rw [e, mul_zero, Real.cos_zero, one_smul]
  have hp : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ hp]
  fin_cases d' <;> simp [planeDir]

/-! ## Overlaps of the core charts -/

section

variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (hD : D.Admissible k δb δm)

theorem overlap_target {a b : D.A} {y : PlaneCoord} (h : y ∈ D.S.overlap a b) :
    y ∈ (D.S.chart a).target ∧ (D.S.chart a).symm y ∈ (D.S.chart b).source := by
  unfold ChartSystem.overlap at h
  rw [PartialEquiv.trans_source] at h
  exact ⟨h.1, h.2⟩

theorem overlap_punctured {a b : D.A} {y : PlaneCoord} (h : y ∈ D.puncturedOverlap a b) :
    y ∈ D.puncturedTarget a :=
  ⟨(overlap_target h.1).1, h.2⟩

theorem change_punctured {a b : D.A} {y : PlaneCoord} (h : y ∈ D.puncturedOverlap a b) :
    D.S.change a b y ∈ D.puncturedOverlap b a := by
  refine ⟨(change_mem D.S a b h.1).1, ?_⟩
  have e : (D.S.chart b).symm (D.S.change a b y) = (D.S.chart a).symm y :=
    (D.S.chart b).left_inv (overlap_target h.1).2
  rw [e]
  exact h.2

include hD in
theorem isOpen_puncturedOverlap (a b : D.A) : IsOpen (D.puncturedOverlap a b) := by
  have e : D.puncturedOverlap a b = D.S.overlap a b ∩ D.puncturedTarget a := by
    ext y
    exact ⟨fun h => ⟨h.1, overlap_punctured h⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]
  exact (hD.openOverlaps a b).inter (isOpen_punctured hD a)

open Classical in
/-- The section given in the frame of the chart `a` by `h`, extended by zero. -/
def chartSection (D : CylindricalEllipticData ι) (a : D.A) (T : BundleCocycle D.S ι)
    (h : PlaneCoord → ι → ℝ) : SectionFamily D.A ι :=
  fun c z => if (D.S.chart c).symm z ∈ (D.S.chart a).source then
    T.trans a c ((D.S.chart c).symm z) *ᵥ h (D.S.chart a ((D.S.chart c).symm z)) else 0

include hD in
theorem chartSection_compatible (a : D.A) (T : BundleCocycle D.S ι) (h : PlaneCoord → ι → ℝ) :
    D.IsPuncturedCompatible T (chartSection D a T h) := by
  intro c c'
  refine ae_restrict_of_forall_mem (isOpen_puncturedOverlap hD c c').measurableSet fun z hz => ?_
  have hzo := overlap_target hz.1
  have hxc : (D.S.chart c).symm z ∈ (D.S.chart c).source := (D.S.chart c).map_target hzo.1
  have e : (D.S.chart c').symm (D.S.chart c' ((D.S.chart c).symm z)) = (D.S.chart c).symm z :=
    (D.S.chart c').left_inv hzo.2
  unfold chartSection
  rw [e]
  split
  · rename_i ha
    rw [mulVec_mulVec, T.trans_comp a c c' _ ha hxc hzo.2]
  · rw [mulVec_zero]

include hD in
theorem chartSection_smooth (a : D.A) {T : BundleCocycle D.S ι} (hT : T.IsSmooth)
    {h : PlaneCoord → ι → ℝ} (hh : ∀ i (m : ℕ), ContDiff ℝ m (fun w => h w i))
    {y : PlaneCoord} {r : ℝ} (hsub : Metric.closedBall y r ⊆ (D.S.chart a).target)
    (h0 : ∀ w ∉ Metric.closedBall y r, h w = 0) (c : D.A) (m : ℕ) :
    ContDiffOn ℝ m (chartSection D a T h c) (D.puncturedTarget c) := by
  refine ContDiffOn.mono (s := (D.S.chart c).target) (fun z hz => ?_) fun z hz => hz.1
  refine ContDiffAt.contDiffWithinAt ?_
  letI := gluedTopology D.S
  have : T2Space D.Surf := t2Space_glued D.S hD.openOverlaps hD.smoothAtlas hD.separatedAtlas
  set K := (D.S.chart a).symm '' Metric.closedBall y r with hK
  have hKc : IsCompact K := (isCompact_closedBall y r).image_of_continuousOn
    ((continuousOn_chart_symm D.S a).mono hsub)
  by_cases hzK : (D.S.chart c).symm z ∈ K
  · have hza : (D.S.chart c).symm z ∈ (D.S.chart a).source := by
      obtain ⟨w, hw, e⟩ := hzK
      rw [← e]
      exact (D.S.chart a).map_target (hsub hw)
    have hzo : z ∈ D.S.overlap c a := by
      unfold ChartSystem.overlap
      rw [PartialEquiv.trans_source]
      exact ⟨hz, hza⟩
    have hφ : ContDiffAt ℝ m (D.S.change c a) z :=
      (hD.smoothAtlas m c a).contDiffAt ((hD.openOverlaps c a).mem_nhds hzo)
    refine ContDiffAt.congr_of_eventuallyEq (f := fun z' =>
      T.trans a c ((D.S.chart a).symm (D.S.change c a z')) *ᵥ h (D.S.change c a z')) ?_ ?_
    · refine contDiffAt_pi.2 fun i => ?_
      show ContDiffAt ℝ m (fun z' => ∑ j,
        T.trans a c ((D.S.chart a).symm (D.S.change c a z')) i j * h (D.S.change c a z') j) z
      refine ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ ((hh j m).contDiffAt.comp z hφ)
      have h1 := (hT m a c).contDiffAt
        ((hD.openOverlaps a c).mem_nhds (change_mem D.S c a hzo).1)
      exact (contDiffAt_pi.1 (contDiffAt_pi.1 h1 i) j).comp z hφ
    · filter_upwards [(hD.openOverlaps c a).mem_nhds hzo] with z' hz'
      have hz'a := (overlap_target hz').2
      have e : (D.S.chart a).symm (D.S.change c a z') = (D.S.chart c).symm z' :=
        (D.S.chart a).left_inv hz'a
      unfold chartSection
      rw [if_pos hz'a, e]
      rfl
  · have hopen : IsOpen ((D.S.chart c).target ∩ (D.S.chart c).symm ⁻¹' Kᶜ) :=
      (continuousOn_chart_symm D.S c).isOpen_inter_preimage (D.S.isOpen_target c)
        hKc.isClosed.isOpen_compl
    refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ι → ℝ)) contDiffAt_const ?_
    filter_upwards [hopen.mem_nhds ⟨hz, hzK⟩] with z' hz'
    unfold chartSection
    split
    · rename_i hz'a
      have hh0 : h (D.S.chart a ((D.S.chart c).symm z')) = 0 :=
        h0 _ fun hmem => hz'.2 ⟨_, hmem, (D.S.chart a).left_inv hz'a⟩
      rw [hh0, mulVec_zero]
    · rfl

include hD in
theorem core_natural (a b : D.A) {y : PlaneCoord} (hy : y ∈ D.puncturedOverlap a b)
    (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) :
    (D.op b).onJet (D.S.change a b y) (D.src.trans a b ((D.S.chart a).symm y) *ᵥ v)
      (pushJet (D.S.change b a) (fun w => D.src.trans a b ((D.S.chart a).symm w))
        (D.S.change a b y) y v dv) =
    D.tgt.trans a b ((D.S.chart a).symm y) *ᵥ (D.op a).onJet y v dv := by
  have hO : IsOpen (D.puncturedOverlap a b) := isOpen_puncturedOverlap hD a b
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hy)
  obtain ⟨χ, hχs, hχ1, hχ0⟩ := exists_bump y hr
  obtain ⟨hf, hfdef⟩ : ∃ hf : PlaneCoord → ι → ℝ,
      hf = fun w i => χ w * affineJet y v dv w i := ⟨_, rfl⟩
  have hfs : ∀ i (m : ℕ), ContDiff ℝ m (fun w => hf w i) := fun i m => by
    rw [hfdef]
    exact (hχs m).mul (affineJet_smooth y v dv i m)
  have hf0 : ∀ w ∉ Metric.closedBall y r, hf w = 0 := fun w hw => by
    rw [hfdef]
    funext i
    show χ w * _ = 0
    rw [hχ0 w hw, zero_mul]
  have hf1 : ∀ w ∈ Metric.closedBall y (r / 2), hf w = affineJet y v dv w := fun w hw => by
    rw [hfdef]
    funext i
    show χ w * _ = _
    rw [hχ1 w hw, one_mul]
  have hsub : Metric.closedBall y r ⊆ (D.S.chart a).target := fun w hw =>
    (overlap_target (hb hw).1).1
  obtain ⟨S, hS⟩ : ∃ S, S = chartSection D a D.src hf := ⟨_, rfl⟩
  have hcomp : D.IsPuncturedCompatible D.src S := by
    rw [hS]
    exact chartSection_compatible hD a D.src hf
  have hsm : ∀ c (m : ℕ), ContDiffOn ℝ m (S c) (D.puncturedTarget c) := fun c m => by
    rw [hS]
    exact chartSection_smooth hD a hD.smoothSrc hfs hsub hf0 c m
  have hnat := hD.natural S hcomp hsm a b
  have hW0O : Metric.ball y (r / 2) ⊆ D.puncturedOverlap a b :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hb
  have hcL : ContinuousOn (fun z => (D.op b).applySmooth (S b) (D.S.change a b z))
      (Metric.ball y (r / 2)) := by
    refine (continuousOn_applySmooth (D.op b) (isOpen_punctured hD b) (hD.core_elliptic b)
      (fun w hw => hw.1) (S b) (hsm b)).comp
      ((hD.smoothAtlas 0 a b).continuousOn.mono fun z hz => (hW0O hz).1) fun z hz => ?_
    exact overlap_punctured (change_punctured (hW0O hz))
  have hcR : ContinuousOn (fun z => D.tgt.trans a b ((D.S.chart a).symm z) *ᵥ
      (D.op a).applySmooth (S a) z) (Metric.ball y (r / 2)) := by
    refine continuousOn_pi.2 fun i => ?_
    show ContinuousOn (fun z => ∑ j, D.tgt.trans a b ((D.S.chart a).symm z) i j *
      (D.op a).applySmooth (S a) z j) _
    refine continuousOn_finset_sum _ fun j _ => ContinuousOn.mul ?_ ?_
    · have h := (hD.smoothTgt 0 a b).continuousOn
      exact ((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn h)).mono fun z hz => (hW0O hz).1
    · exact (continuous_apply j).comp_continuousOn
        ((continuousOn_applySmooth (D.op a) (isOpen_punctured hD a) (hD.core_elliptic a)
          (fun w hw => hw.1) (S a) (hsm a)).mono fun z hz => overlap_punctured (hW0O hz))
  have hae : (fun z => (D.op b).applySmooth (S b) (D.S.change a b z))
      =ᵐ[volume.restrict (Metric.ball y (r / 2))] fun z =>
        D.tgt.trans a b ((D.S.chart a).symm z) *ᵥ (D.op a).applySmooth (S a) z :=
    ae_restrict_of_ae_restrict_of_subset hW0O hnat
  have hyW : y ∈ Metric.ball y (r / 2) := Metric.mem_ball_self (by linarith)
  have hmain := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hcL hcR hyW
  simp only at hmain
  have hSa : S a =ᶠ[𝓝 y] affineJet y v dv := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hyW] with z hz
    have hzt := (overlap_target (hW0O hz).1).1
    have hzs : (D.S.chart a).symm z ∈ (D.S.chart a).source := (D.S.chart a).map_target hzt
    rw [hS]
    unfold chartSection
    rw [if_pos hzs, D.src.trans_self a _ hzs, one_mulVec, (D.S.chart a).right_inv hzt]
    exact hf1 z (Metric.ball_subset_closedBall hz)
  have hSay : S a y = v := by
    rw [hSa.self_of_nhds]
    exact affineJet_self y v dv
  have hSad : (fun d => fderiv ℝ (S a) y (planeDir d)) = dv := by
    funext d
    have e : fderiv ℝ (affineJet y v dv) y = ContinuousLinearMap.pi fun i =>
        fderiv ℝ (fun w => affineJet y v dv w i) y :=
      fderiv_pi fun i => ((affineJet_smooth y v dv i 1).differentiable le_rfl).differentiableAt
    rw [hSa.fderiv_eq, e]
    funext i
    exact congrFun (congrFun (affineJet_deriv y v dv) d) i
  have hτy := change_mem D.S a b hy.1
  have hV : IsOpen (D.S.overlap b a ∩ D.S.change b a ⁻¹' Metric.ball y (r / 2)) :=
    (hD.smoothAtlas 0 b a).continuousOn.isOpen_inter_preimage (hD.openOverlaps b a)
      Metric.isOpen_ball
  have hτV : D.S.change a b y ∈
      D.S.overlap b a ∩ D.S.change b a ⁻¹' Metric.ball y (r / 2) :=
    ⟨hτy.1, by rw [mem_preimage, hτy.2]; exact hyW⟩
  have hSb : S b =ᶠ[𝓝 (D.S.change a b y)] fun u =>
      D.src.trans a b ((D.S.chart a).symm (D.S.change b a u)) *ᵥ
        affineJet y v dv (D.S.change b a u) := by
    filter_upwards [hV.mem_nhds hτV] with u hu
    have hut := overlap_target hu.1
    have hσ : (D.S.chart a).symm (D.S.change b a u) = (D.S.chart b).symm u :=
      (D.S.chart a).left_inv hut.2
    rw [hS]
    unfold chartSection
    rw [if_pos hut.2, hσ]
    exact congrArg _ (hf1 _ (Metric.ball_subset_closedBall hu.2))
  have hσd : DifferentiableAt ℝ (D.S.change b a) (D.S.change a b y) :=
    ((hD.smoothAtlas 1 b a).contDiffAt ((hD.openOverlaps b a).mem_nhds hτy.1)).differentiableAt
      le_rfl
  have hMd : ∀ i j, DifferentiableAt ℝ (fun w => D.src.trans a b ((D.S.chart a).symm w) i j) y :=
    fun i j => (contDiffAt_pi.1 (contDiffAt_pi.1
      ((hD.smoothSrc 1 a b).contDiffAt ((hD.openOverlaps a b).mem_nhds hy.1)) i) j).differentiableAt
      le_rfl
  have hSby : S b (D.S.change a b y) = D.src.trans a b ((D.S.chart a).symm y) *ᵥ v := by
    have h := hSb.self_of_nhds
    simp only [hτy.2, affineJet_self] at h
    exact h
  have hSbd : (fun d => fderiv ℝ (S b) (D.S.change a b y) (planeDir d)) =
      pushJet (D.S.change b a) (fun w => D.src.trans a b ((D.S.chart a).symm w))
        (D.S.change a b y) y v dv := by
    funext d
    have h := fderiv_push (M := fun w => D.src.trans a b ((D.S.chart a).symm w))
      (vh := affineJet y v dv) hσd hτy.2 hMd
      (fun i => ((affineJet_smooth y v dv i 1).differentiable le_rfl).differentiableAt)
      (S b) hSb d
    rw [affineJet_self, affineJet_deriv] at h
    exact h
  unfold ChartFirstOrder.applySmooth at hmain
  rw [hSby, hSbd, hSay, hSad] at hmain
  exact hmain

/-! ## Collars -/

include hD in
theorem collar_punctured (e : D.E) {y : PlaneCoord} (hy : y ∈ (D.endData e).collar) :
    (D.endData e).change y ∈ D.puncturedTarget (D.endData e).chartIdx := by
  refine ⟨(D.endData e).change_mem y hy, fun h => ?_⟩
  obtain ⟨e', he'⟩ := mem_iUnion.1 h
  by_cases hee : e' = e
  · subst hee
    obtain ⟨z, hz, hzy⟩ := he'
    obtain ⟨w, ε, -, hε, -, hrest⟩ := (hD.ends e').collar_gluing
    obtain ⟨hcol, -, -, -, -, -, -, -, -, -, -, hexc, -⟩ := hrest
    have hy' : y ∈ (D.endData e').region.collarStrip w := hcol ▸ hy
    have hzt := (D.endData e').excised_sub hz
    have e1 : z = (D.endData e').change y := by
      have h' := congrArg (D.S.chart (D.endData e').chartIdx) hzy
      rwa [(D.S.chart _).right_inv hzt,
        (D.S.chart _).right_inv ((D.endData e').change_mem y hy)] at h'
    have hext := CylinderRegion.collarStrip_subset_extCollarStrip (D.endData e').region hε hy'
    exact absurd ((hexc y hext).1 (e1 ▸ hz)) (not_le.2 hy'.2)
  · have h1 : (D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y) ∈
        (D.endData e).filledDiscSurf := ⟨_, Or.inr ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨z, hz, hzy⟩ := he'
    have h2 : (D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y) ∈
        (D.endData e').filledDiscSurf := ⟨z, Or.inl hz, hzy⟩
    exact Set.disjoint_left.1 (hD.ends_disjoint (Ne.symm hee)) h1 h2

theorem local_inverse {f : PlaneCoord → PlaneCoord} {U : Set PlaneCoord} (hU : IsOpen U)
    (hf : ∀ m : ℕ, ContDiffOn ℝ m f U) (hb : ∀ y ∈ U, Function.Bijective (fderiv ℝ f y))
    {y0 : PlaneCoord} (hy0 : y0 ∈ U) :
    ∃ W W' : Set PlaneCoord, ∃ σ : PlaneCoord → PlaneCoord, IsOpen W ∧ IsOpen W' ∧ y0 ∈ W ∧
      W ⊆ U ∧ (∀ r : ℕ, ContDiffOn ℝ r σ W') ∧ MapsTo f W W' ∧ MapsTo σ W' W ∧
      (∀ y ∈ W, σ (f y) = y) ∧ (∀ z ∈ W', f (σ z) = z) := by
  have heq : ∀ y ∈ U, ∃ e : PlaneCoord ≃L[ℝ] PlaneCoord,
      (e : PlaneCoord →L[ℝ] PlaneCoord) = fderiv ℝ f y := by
    intro y hy
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ f y).toLinearMap (hb y hy)).toContinuousLinearEquiv,
      ?_⟩
    ext1 x
    rfl
  have hfd : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    ((hf 1).contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
  obtain ⟨e0, he0⟩ := heq y0 hy0
  have h1 : HasFDerivAt f (e0 : PlaneCoord →L[ℝ] PlaneCoord) y0 := by
    rw [he0]
    exact (hfd y0 hy0).hasFDerivAt
  have hc : ContDiffAt ℝ (1 : ℕ) f y0 := (hf 1).contDiffAt (hU.mem_nhds hy0)
  have h1n : (1 : WithTop ℕ∞) ≤ ((1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast le_refl (1 : ℕ)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : PartialHomeomorph PlaneCoord PlaneCoord,
      Φ = hc.toPartialHomeomorph f h1 (by exact_mod_cast le_refl (1 : ℕ)) := ⟨_, rfl⟩
  have hcoe : (Φ : PlaneCoord → PlaneCoord) = f := by
    rw [hΦ]
    rfl
  have hmem : y0 ∈ Φ.source := by
    rw [hΦ]
    exact hc.mem_toPartialHomeomorph_source h1 (by exact_mod_cast le_refl (1 : ℕ))
  have hl : ∀ y ∈ Φ.source, Φ.symm (f y) = y := fun y hy => by
    have h := Φ.left_inv hy
    rwa [hcoe] at h
  have hr : ∀ z ∈ Φ.target, f (Φ.symm z) = z := fun z hz => by
    have h := Φ.right_inv hz
    rwa [hcoe] at h
  have hs : ∀ y ∈ Φ.source, f y ∈ Φ.target := fun y hy => by
    have h := Φ.map_source hy
    rwa [hcoe] at h
  refine ⟨Φ.source ∩ U, Φ.target ∩ Φ.symm ⁻¹' (Φ.source ∩ U), Φ.symm, Φ.open_source.inter hU,
    Φ.isOpen_inter_preimage_symm (Φ.open_source.inter hU), ⟨hmem, hy0⟩, inter_subset_right,
    ?_, ?_, fun z hz => hz.2, fun y hy => hl y hy.1, fun z hz => hr z hz.1⟩
  · intro r z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hy := hz.2.2
    obtain ⟨e, he⟩ := heq _ hy
    refine Φ.contDiffAt_symm (f₀' := e) hz.1 ?_ ?_
    · rw [hcoe, he]
      exact (hfd _ hy).hasFDerivAt
    · rw [hcoe]
      exact (hf r).contDiffAt (hU.mem_nhds hy)
  · intro y hy
    refine ⟨hs y hy.1, ?_⟩
    rw [mem_preimage, hl y hy.1]
    exact hy

include hD in
theorem collar_natural (e : D.E) {W' : Set PlaneCoord} (hW' : IsOpen W')
    {σ : PlaneCoord → PlaneCoord} {y : PlaneCoord} (hy : y ∈ (D.endData e).collar)
    (hyW : (D.endData e).change y ∈ W')
    (hσ : ∀ r : ℕ, ContDiffOn ℝ r σ W') (hσy : σ ((D.endData e).change y) = y)
    (hσc : ∀ z ∈ W', (D.endData e).change (σ z) = z)
    (hσm : ∀ z ∈ W', σ z ∈ (D.endData e).collar) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) :
    (D.op (D.endData e).chartIdx).onJet ((D.endData e).change y)
      ((D.endData e).srcFrame y *ᵥ v)
      (pushJet σ (D.endData e).srcFrame ((D.endData e).change y) y v dv) =
    (D.endData e).tgtFrame y *ᵥ (D.endData e).op.onJet y v dv := by
  classical
  obtain ⟨w, ε, -, hε, -, hrest⟩ := (hD.ends e).collar_gluing
  obtain ⟨hcol, -, hsmooth, hbij, hper, hsf, -, -, -, hsp, -, -, -⟩ := hrest
  have hglue := hD.glue_natural e
  set en := D.endData e with hen
  have hcolext : en.collar ⊆ en.region.extCollarStrip w ε := by
    rw [hcol]
    exact CylinderRegion.collarStrip_subset_extCollarStrip en.region hε
  have hinv : ∀ z ∈ en.collar, ∀ t : ℝ, z + t • planeDir 0 ∈ en.collar := fun z hz t => by
    rw [hcol] at hz ⊢
    exact ⟨by rw [CylinderRegion.distance_add_period]; exact hz.1,
      by rw [CylinderRegion.distance_add_period]; exact hz.2⟩
  obtain ⟨s0, hs0, hdist, -⟩ := region_affine en.direction en.start
  have hdist' : ∀ z, en.region.distance z = s0 * (z 1 - en.start) := hdist
  have hds : ∀ m : ℕ, ContDiff ℝ m (fun z => en.region.distance z) := fun m => by
    have e1 : (fun z => en.region.distance z) = fun z : PlaneCoord =>
        s0 * ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) z - en.start) :=
      funext hdist'
    rw [e1]
    exact contDiff_const.mul
      (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const)
  have hy' : 0 < en.region.distance y ∧ en.region.distance y < w := by
    have h := hy
    rw [hcol] at h
    exact h
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = en.region.distance y := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ t0 / 2 ∧ ρ ≤ (w - t0) / 2 := by
    refine ⟨min t0 (w - t0) / 2, ?_, ?_, ?_⟩
    · have h1 : 0 < t0 := ht0 ▸ hy'.1
      have h2 : 0 < w - t0 := by rw [ht0]; linarith [hy'.2]
      exact half_pos (lt_min h1 h2)
    · exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    · exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  obtain ⟨ψ, hψs, hψ1, hψ0⟩ := exists_bump t0 hρ
  obtain ⟨se, hsedef⟩ : ∃ se : PlaneCoord → ι → ℝ,
      se = fun z i => ψ (en.region.distance z) * perJet y v dv z i := ⟨_, rfl⟩
  have hse1 : ∀ i (m : ℕ), ContDiff ℝ m (fun z => se z i) := fun i m => by
    rw [hsedef]
    exact ((hψs m).comp (hds m)).mul (perJet_smooth y v dv i m)
  have hse : ∀ m : ℕ, ContDiff ℝ m se := fun m => contDiff_pi.2 fun i => hse1 i m
  have hsep : ∀ z (m : ℤ), se (z + (m : ℝ) • planeDir 0) = se z := fun z m => by
    funext i
    rw [hsedef]
    show ψ _ * _ = ψ _ * _
    rw [CylinderRegion.distance_add_period, perJet_periodic]
  have hsenear : se =ᶠ[𝓝 y] perJet y v dv := by
    have ho : IsOpen {z | en.region.distance z ∈ Metric.ball t0 (ρ / 2)} :=
      Metric.isOpen_ball.preimage en.region.continuous_distance
    have hm : y ∈ {z | en.region.distance z ∈ Metric.ball t0 (ρ / 2)} := by
      show en.region.distance y ∈ Metric.ball t0 (ρ / 2)
      rw [← ht0]
      exact Metric.mem_ball_self (half_pos hρ)
    filter_upwards [ho.mem_nhds hm] with z hz
    funext i
    rw [hsedef]
    show ψ _ * _ = _
    rw [hψ1 _ (Metric.ball_subset_closedBall hz), one_mul]
  have hsey : se y = v := by
    rw [hsenear.self_of_nhds]
    exact perJet_self y v dv
  obtain ⟨sc, hscdef⟩ : ∃ sc : PlaneCoord → ι → ℝ, sc = fun u =>
      if h : ∃ y' ∈ en.collar, en.change y' = u then en.srcFrame h.choose *ᵥ se h.choose
      else 0 := ⟨_, rfl⟩
  have hFp : ∀ z ∈ en.collar, ∀ m : ℤ,
      en.srcFrame (z + (m : ℝ) • planeDir 0) = en.srcFrame z := by
    intro z hz m
    have hp : Function.Periodic (fun t : ℝ => en.srcFrame (z + t • planeDir 0)) 1 := fun t => by
      have h := hsp (z + t • planeDir 0) (hcolext (hinv z hz t))
      show en.srcFrame (z + (t + 1) • planeDir 0) = _
      rw [add_smul, one_smul, ← add_assoc]
      exact h
    have h := hp.int_mul m 0
    simpa using h
  have key : ∀ y' ∈ en.collar, sc (en.change y') = en.srcFrame y' *ᵥ se y' := by
    intro y' hy'
    have hex : ∃ y'' ∈ en.collar, en.change y'' = en.change y' := ⟨y', hy', rfl⟩
    have e1 : sc (en.change y') = en.srcFrame hex.choose *ᵥ se hex.choose := by
      rw [hscdef]
      exact dif_pos hex
    have hch := hex.choose_spec
    obtain ⟨m, hm⟩ := (hper _ (hcolext hch.1) _ (hcolext hy')).1 hch.2
    rw [e1, hm, hFp y' hy', hsep]
  obtain ⟨Kc, hKcdef⟩ : ∃ Kc : Set PlaneCoord, Kc =
      {z | en.region.distance z ∈ Metric.closedBall t0 ρ ∧ z 0 ∈ Icc (0 : ℝ) 1} := ⟨_, rfl⟩
  have hKcol : Kc ⊆ en.collar := by
    intro z hz
    rw [hKcdef] at hz
    rw [hcol]
    have h := hz.1
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h
    have h1 : 0 < t0 := ht0 ▸ hy'.1
    have h2 : t0 < w := ht0 ▸ hy'.2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hKcc : IsCompact Kc := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [hKcdef]
      have h0c : Continuous fun z : PlaneCoord => z 0 :=
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      exact (Metric.isClosed_ball.preimage en.region.continuous_distance).inter
        (isClosed_Icc.preimage h0c)
    · refine (Metric.isBounded_closedBall (x := (0 : PlaneCoord))
        (r := 1 + (|en.start| + (t0 + ρ)))).subset fun z hz => ?_
      rw [hKcdef] at hz
      obtain ⟨hz1, hz0⟩ := hz
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hdist'] at hz1
      have h1 : 0 < t0 := ht0 ▸ hy'.1
      have hpos : 0 ≤ s0 * (z 1 - en.start) := by linarith [hz1.1]
      have e1 : |z 1 - en.start| = s0 * (z 1 - en.start) := by
        rw [← abs_of_nonneg hpos, abs_mul]
        rcases hs0 with h | h <;> simp [h]
      have h3 : |z 1| ≤ |en.start| + (t0 + ρ) := by
        have h4 := abs_sub_abs_le_abs_sub (z 1) en.start
        have h5 : |z 1 - en.start| ≤ t0 + ρ := by rw [e1]; linarith [hz1.2]
        linarith
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have h4 : 0 ≤ |en.start| + (t0 + ρ) := le_trans (abs_nonneg _) h3
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
      have h5 : z 0 ^ 2 ≤ 1 := by nlinarith [hz0.1, hz0.2]
      have h6 : |z 1| ^ 2 ≤ (|en.start| + (t0 + ρ)) ^ 2 := pow_le_pow_left (abs_nonneg _) h3 2
      nlinarith
  have hzero : ∀ z ∉ en.change '' Kc, sc z = 0 := by
    intro z hz
    by_cases hex : ∃ y' ∈ en.collar, en.change y' = z
    · obtain ⟨y', hy1, rfl⟩ := hex
      have h0 : se y' = 0 := by
        funext i
        rw [hsedef]
        show ψ _ * _ = 0
        by_cases hψ : ψ (en.region.distance y') = 0
        · rw [hψ, zero_mul]
        exfalso
        have hmemρ : en.region.distance y' ∈ Metric.closedBall t0 ρ := by
          by_contra h
          exact hψ (hψ0 _ h)
        set y'' := y' + ((-⌊y' 0⌋ : ℤ) : ℝ) • planeDir 0 with hy''
        have h00 : y'' 0 = Int.fract (y' 0) := by
          simp [hy'', planeDir, Int.fract, sub_eq_add_neg]
        have hy''K : y'' ∈ Kc := by
          rw [hKcdef]
          refine ⟨?_, ?_⟩
          · show en.region.distance y'' ∈ _
            rw [hy'', CylinderRegion.distance_add_period]
            exact hmemρ
          · rw [h00]
            exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        have hch : en.change y'' = en.change y' :=
          (hper _ (hcolext (hKcol hy''K)) _ (hcolext hy1)).2 ⟨_, hy''⟩
        exact hz ⟨y'', hy''K, hch⟩
      rw [key y' hy1, h0, mulVec_zero]
    · rw [hscdef]
      exact dif_neg hex
  have hsc : ∀ m : ℕ, ContDiff ℝ m sc := by
    intro m
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    by_cases hu : u ∈ en.change '' en.collar
    · obtain ⟨y1, hy1, rfl⟩ := hu
      obtain ⟨W1, W1', σ1, -, hW1', hy1W, hW1c, hσ1, hm1, hm1', -, hinv1⟩ :=
        local_inverse en.isOpen_collar (f := en.change) (fun m => (hsmooth m).mono hcolext)
          (fun z hz => hbij z (hcolext hz)) hy1
      have hev : sc =ᶠ[𝓝 (en.change y1)] fun u => en.srcFrame (σ1 u) *ᵥ se (σ1 u) := by
        filter_upwards [hW1'.mem_nhds (hm1 hy1W)] with u hu
        have h := key (σ1 u) (hW1c (hm1' hu))
        rwa [hinv1 u hu] at h
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hσa : ContDiffAt ℝ m σ1 (en.change y1) :=
        (hσ1 m).contDiffAt (hW1'.mem_nhds (hm1 hy1W))
      have hσy1 : σ1 (en.change y1) ∈ en.collar := hW1c (hm1' (hm1 hy1W))
      refine contDiffAt_pi.2 fun i => ?_
      show ContDiffAt ℝ m (fun u => ∑ j, en.srcFrame (σ1 u) i j * se (σ1 u) j) (en.change y1)
      refine ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ ((hse1 j m).contDiffAt.comp _ hσa)
      have h1 := (hsf m).contDiffAt
        ((en.region.isOpen_extCollarStrip w ε).mem_nhds (hcolext hσy1))
      exact (contDiffAt_pi.1 (contDiffAt_pi.1 h1 i) j).comp _ hσa
    · have hK : IsCompact (en.change '' Kc) :=
        hKcc.image_of_continuousOn ((hsmooth 0).continuousOn.mono (hKcol.trans hcolext))
      have huK : u ∉ en.change '' Kc := fun h => hu (image_subset _ hKcol h)
      refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ι → ℝ)) contDiffAt_const ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds huK] with z hz
      exact hzero z hz
  have hmain := hglue sc se (fun m => (hsc m).contDiffOn) (fun m => (hse m).contDiffOn) key y hy
  have hsed : (fun d' i => fderiv ℝ (fun w => se w i) y (planeDir d')) = dv := by
    funext d' i
    have h : (fun w => se w i) =ᶠ[𝓝 y] fun w => perJet y v dv w i :=
      hsenear.mono fun w hw => congrFun hw i
    rw [h.fderiv_eq]
    exact perJet_deriv y v dv d' i
  have hsev : (fun d => fderiv ℝ se y (planeDir d)) = dv := by
    funext d
    have e1 : fderiv ℝ se y = ContinuousLinearMap.pi fun i => fderiv ℝ (fun w => se w i) y :=
      fderiv_pi fun i => ((hse1 i 1).differentiable le_rfl).differentiableAt
    rw [e1]
    funext i
    exact congrFun (congrFun hsed d) i
  have hscy : sc (en.change y) = en.srcFrame y *ᵥ v := by
    rw [key y hy, hsey]
  have hscd : (fun d => fderiv ℝ sc (en.change y) (planeDir d)) =
      pushJet σ en.srcFrame (en.change y) y v dv := by
    funext d
    have hσd : DifferentiableAt ℝ σ (en.change y) :=
      ((hσ 1).contDiffAt (hW'.mem_nhds hyW)).differentiableAt le_rfl
    have hMd : ∀ i j, DifferentiableAt ℝ (fun w => en.srcFrame w i j) y := fun i j =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 ((hsf 1).contDiffAt
        ((en.region.isOpen_extCollarStrip w ε).mem_nhds (hcolext hy))) i) j).differentiableAt
        le_rfl
    have hev : sc =ᶠ[𝓝 (en.change y)] fun u => en.srcFrame (σ u) *ᵥ se (σ u) := by
      filter_upwards [hW'.mem_nhds hyW] with u hu
      have h := key (σ u) (hσm u hu)
      rwa [hσc u hu] at h
    have h := fderiv_push (M := en.srcFrame) (vh := se) hσd hσy hMd
      (fun i => ((hse1 i 1).differentiable le_rfl).differentiableAt) sc hev d
    rw [hsey, hsed] at h
    exact h
  unfold ChartFirstOrder.applySmooth at hmain
  rw [hscy, hscd, hsey, hsev] at hmain
  exact hmain

/-! ## Compatibility of the images -/

include hD in
theorem punctured_memLp {s : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection D.src k 2 s)
    {du : D.A → Fin 2 → PlaneCoord → ι → ℝ}
    (hdu : ∀ a d i, chartWeakDeriv (D.puncturedTarget a) (planeDir d) (fun y => s a y i)
      (fun y => du a d y i)) (b : D.A) {O : Set PlaneCoord} (hO : IsOpen O)
    (hOb : O ⊆ D.puncturedTarget b) {z : PlaneCoord} (hz : z ∈ O) :
    ∃ V', IsOpen V' ∧ z ∈ V' ∧ V' ⊆ O ∧ ∀ i,
      Memℒp (fun z => s b z i) 2 (volume.restrict V') ∧
        ∀ d, Memℒp (fun z => du b d z i) 2 (volume.restrict V') := by
  obtain ⟨W1, hW1, hzW, hW1U, hW⟩ := local_section hD hs b (hOb hz)
  refine ⟨W1 ∩ O, hW1.inter hO, ⟨hzW, hz⟩, inter_subset_right, fun i => ?_⟩
  have h := sobolev_memLp hW1 (order_pos hD) hW (g := du b)
    (fun d i => deriv_restrict hW1 (isOpen_punctured hD b) hW1U (hdu b d i)) i
  have hle : volume.restrict (W1 ∩ O) ≤ volume.restrict W1 :=
    Measure.restrict_mono inter_subset_left le_rfl
  exact ⟨h.1.mono_measure hle, fun d => (h.2 d).mono_measure hle⟩

include hD in
theorem core_compat {s : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection D.src k 2 s)
    {du : D.A → Fin 2 → PlaneCoord → ι → ℝ}
    (hdu : ∀ a d i, chartWeakDeriv (D.puncturedTarget a) (planeDir d) (fun y => s a y i)
      (fun y => du a d y i)) :
    D.IsPuncturedCompatible D.tgt
      (fun a y => (D.op a).onJet y (s a y) (fun d => du a d y)) := by
  intro a b
  have hWo := isOpen_puncturedOverlap hD a b
  have hW'o := isOpen_puncturedOverlap hD b a
  have hW : D.puncturedOverlap a b ⊆ D.puncturedTarget a := fun y hy => overlap_punctured hy
  have hW' : D.puncturedOverlap b a ⊆ D.puncturedTarget b := fun y hy => overlap_punctured hy
  exact transport hWo hW'o (τ := D.S.change a b) (σ := D.S.change b a)
    (fun r => (hD.smoothAtlas r a b).mono fun y hy => hy.1)
    (fun r => (hD.smoothAtlas r b a).mono fun y hy => hy.1)
    (fun y hy => change_punctured hy) (fun y hy => change_punctured hy)
    (fun y hy => (change_mem D.S a b hy.1).2) (fun z hz => (change_mem D.S b a hz.1).2)
    (fun w => D.src.trans a b ((D.S.chart a).symm w))
    (fun w => D.tgt.trans a b ((D.S.chart a).symm w))
    (fun i j m => (contDiffOn_pi.1 (contDiffOn_pi.1 (hD.smoothSrc m a b) i) j).mono
      fun y hy => hy.1)
    (D.op a) (D.op b) (fun y hy v dv => core_natural hD a b hy v dv)
    (s a) (s b) (du a) (du b)
    (fun d i => deriv_restrict hWo (isOpen_punctured hD a) hW (hdu a d i))
    (fun d i => deriv_restrict hW'o (isOpen_punctured hD b) hW' (hdu b d i))
    (fun z hz => punctured_memLp hD hs hdu b hW'o hW' hz)
    (hs.1 a b)

include hD in
theorem collar_compat {s : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection D.src k 2 s)
    {du : D.A → Fin 2 → PlaneCoord → ι → ℝ}
    (hdu : ∀ a d i, chartWeakDeriv (D.puncturedTarget a) (planeDir d) (fun y => s a y i)
      (fun y => du a d y i)) (e : D.E) (u : PlaneCoord → ι → ℝ)
    (ue : Fin 2 → PlaneCoord → ι → ℝ)
    (hue : ∀ d i, chartWeakDeriv (D.endData e).region.strip (planeDir d) (fun y => u y i)
      (fun y => ue d y i))
    (hcol : ∀ᵐ y ∂volume.restrict (D.endData e).collar,
      s (D.endData e).chartIdx ((D.endData e).change y) = (D.endData e).srcFrame y *ᵥ u y) :
    ∀ᵐ y ∂volume.restrict (D.endData e).collar,
      (D.op (D.endData e).chartIdx).onJet ((D.endData e).change y)
        (s (D.endData e).chartIdx ((D.endData e).change y))
        (fun d => du (D.endData e).chartIdx d ((D.endData e).change y)) =
      (D.endData e).tgtFrame y *ᵥ (D.endData e).op.onJet y (u y) (fun d => ue d y) := by
  refine ae_restrict_of_locally (D.endData e).isOpen_collar fun y0 hy0 => ?_
  obtain ⟨w, ε, -, hε, -, hrest⟩ := (hD.ends e).collar_gluing
  obtain ⟨hc, -, hsmooth, hbij, -, hsf, -, -, -, -, -, -, -⟩ := hrest
  have hcolext : (D.endData e).collar ⊆ (D.endData e).region.extCollarStrip w ε := by
    rw [hc]
    exact CylinderRegion.collarStrip_subset_extCollarStrip _ hε
  obtain ⟨W, W', σ, hWo, hW'o, hy0W, hWc, hσ, hm, hm', hσf, hfσ⟩ :=
    local_inverse (D.endData e).isOpen_collar (f := (D.endData e).change)
      (fun m => (hsmooth m).mono hcolext) (fun z hz => hbij z (hcolext hz)) hy0
  have hW'p : W' ⊆ D.puncturedTarget (D.endData e).chartIdx := by
    intro z hz
    rw [← hfσ z hz]
    exact collar_punctured hD e (hWc (hm' hz))
  have hWs : W ⊆ (D.endData e).region.strip := hWc.trans (D.endData e).collar_sub
  have hsopen : IsOpen (D.endData e).region.strip := (D.endData e).region.isOpen_strip
  refine ⟨W, hWo, hy0W, ?_⟩
  exact transport hWo hW'o (τ := (D.endData e).change) (σ := σ)
    (fun r => (hsmooth r).mono (hWc.trans hcolext)) hσ hm hm' hσf hfσ
    (D.endData e).srcFrame (D.endData e).tgtFrame
    (fun i j m => (contDiffOn_pi.1 (contDiffOn_pi.1 (hsf m) i) j).mono (hWc.trans hcolext))
    (D.endData e).op (D.op (D.endData e).chartIdx)
    (fun y hy v dv => collar_natural hD e hW'o (hWc hy) (hm hy) hσ (hσf y hy) hfσ
      (fun z hz => hWc (hm' hz)) v dv)
    u (s (D.endData e).chartIdx) ue (du (D.endData e).chartIdx)
    (fun d i => deriv_restrict hWo hsopen hWs (hue d i))
    (fun d i => deriv_restrict hW'o (isOpen_punctured hD _) hW'p (hdu _ d i))
    (fun z hz => punctured_memLp hD hs hdu _ hW'o hW'p hz)
    (hcol.filter_mono (ae_mono (Measure.restrict_mono hWc le_rfl)))

end

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op

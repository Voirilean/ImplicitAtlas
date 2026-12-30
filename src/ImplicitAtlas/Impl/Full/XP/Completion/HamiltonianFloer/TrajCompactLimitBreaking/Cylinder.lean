import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Univalent
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core

/-- Local coordinate inversion for the cylinder cover. -/
theorem analytic_inverse {g f : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hi : Set.InjOn g U)
    (hf : ∀ z ∈ U, f (g z) = z) {x : ℂ} (hx : x ∈ U) :
    AnalyticAt ℂ f (g x) ∧ g '' U ∈ 𝓝 (g x) := by
  have hmap : ∀ z ∈ U, Filter.map g (𝓝 z) = 𝓝 (g z) := by
    intro z hz
    have hd := hg.differentiableAt (ho.mem_nhds hz)
    have hs := ((hg.analyticAt (ho.mem_nhds hz)).contDiffAt
      (n := 1)).hasStrictDerivAt' hd.hasDerivAt le_rfl
    exact hs.map_nhds_eq (deriv_ne_zero_of_injOn ho hz hg hi)
  have hmem : ∀ z ∈ U, g '' U ∈ 𝓝 (g z) := by
    intro z hz
    rw [← hmap z hz]
    exact image_mem_map (ho.mem_nhds hz)
  have hdf : DifferentiableOn ℂ f (g '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    have hc : ContinuousAt f (g z) := by
      unfold ContinuousAt
      rw [← hmap z hz, hf z hz, tendsto_map'_iff]
      exact tendsto_id.congr' ((ho.eventually_mem hz).mono fun _ he => (hf _ he).symm)
    have hd : HasDerivAt g (deriv g z) (f (g z)) := by
      rw [hf z hz]
      exact (hg.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have hfg : ∀ᶠ y in 𝓝 (g z), g (f y) = y := by
      filter_upwards [hmem z hz] with y hy
      obtain ⟨w, hw, rfl⟩ := hy
      rw [hf w hw]
    exact (HasDerivAt.of_local_left_inverse hc hd
      (deriv_ne_zero_of_injOn ho hz hg hi) hfg).differentiableAt.differentiableWithinAt
  exact ⟨hdf.analyticAt (hmem x hx), hmem x hx⟩

section
variable {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k)
def mainZ (x : AN.RiemannSphere) := (T.cylinder i (T.main i) x).coord
def mainOpen := AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i)
def mainInv (z : ℂ) := ((T.mainEquiv i).symm (AN.Cylinder.ofC z)).val
def liftC (w : ℂ) := ((T.mainEquiv i).symm ((w.im : AN.AngleCircle), w.re)).val

theorem isOpen_mainOpen : IsOpen (mainOpen T i) := by
  simp only [mainOpen, AN.cylinderDomain, if_pos rfl]
  exact ((Set.finite_singleton _).insert _).isClosed.isOpen_compl

theorem mem_mainOpen (x : AN.RiemannSphere) :
    x ∈ mainOpen T i ↔ x ≠ T.negEnd i ∧ x ≠ T.posEnd i := by
  simp [mainOpen, AN.cylinderDomain]

theorem mainInv_left {x : AN.RiemannSphere} (hx : x ∈ mainOpen T i) :
    mainInv T i (mainZ T i x) = x := by
  unfold mainInv mainZ
  rw [AN.Cylinder.ofC_coord]
  exact congrArg Subtype.val ((T.mainEquiv i).symm_apply_apply ⟨x, (mem_mainOpen T i x).mp hx⟩)

theorem liftC_cyl (w : ℂ) :
    T.cylinder i (T.main i) (liftC T i w) = ((w.im : AN.AngleCircle), w.re) :=
  (T.mainEquiv i).apply_symm_apply _

theorem liftC_exp (w : ℂ) : mainZ T i (liftC T i w) = Complex.exp w := by
  unfold mainZ
  rw [liftC_cyl, AN.Cylinder.coord_mk, Complex.re_add_im]

theorem liftC_mem (w : ℂ) : liftC T i w ∈ mainOpen T i :=
  (mem_mainOpen T i _).mpr ((T.mainEquiv i).symm _).property

theorem liftC_analytic (w : ℂ) :
    ContinuousAt (liftC T i) w ∧
      AnalyticAt ℂ ((chartAt ℂ (liftC T i w)) ∘ (liftC T i)) w := by
  let e := chartAt ℂ (liftC T i w)
  let U := e.target ∩ e.symm ⁻¹' mainOpen T i
  have ho : IsOpen U := e.symm.isOpen_inter_preimage (isOpen_mainOpen T i)
  have hmem : liftC T i w ∈ e.source := mem_chart_source _ _
  have hw : e (liftC T i w) ∈ U :=
    ⟨e.map_source hmem, by rw [Set.mem_preimage, e.left_inv hmem]; exact liftC_mem T i w⟩
  let g := mainZ T i ∘ e.symm
  have hd : DifferentiableOn ℂ g U := by
    intro z hz
    have hc : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainZ T i) (e.symm z) :=
      (T.cylinder_holomorphic i _ (T.main_piece i)).mdifferentiableAt
        ((isOpen_mainOpen T i).mem_nhds hz.2)
    have he : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := 1) (x := liftC T i w)).mdifferentiableOn
        le_rfl).mdifferentiableAt (e.open_target.mem_nhds hz.1)
    exact (hc.comp z he).differentiableAt.differentiableWithinAt
  have hinv : ∀ z ∈ U, (e ∘ mainInv T i) (g z) = z := by
    intro z hz
    simp only [g, Function.comp_apply, mainInv_left T i hz.2, e.right_inv hz.1]
  have hi : Set.InjOn g U := Set.LeftInvOn.injOn hinv
  have hg : g (e (liftC T i w)) = Complex.exp w := by
    simp only [g, Function.comp_apply, e.left_inv hmem, liftC_exp]
  obtain ⟨ha, hn⟩ := analytic_inverse ho hd hi hinv hw
  rw [hg] at ha hn
  have heq : mainInv T i ∘ Complex.exp = liftC T i := by
    funext z
    exact (congrArg (mainInv T i) (liftC_exp T i z).symm).trans (mainInv_left T i (liftC_mem T i z))
  have hc : ContinuousAt (mainInv T i) (Complex.exp w) := by
    have hsrc : mainInv T i (Complex.exp w) ∈ e.source := by
      rw [← liftC_exp T i w, mainInv_left T i (liftC_mem T i w)]
      exact hmem
    have hen : ∀ᶠ z in 𝓝 (Complex.exp w), mainInv T i z ∈ e.source := by
      filter_upwards [hn] with z hz
      obtain ⟨v, hv, rfl⟩ := hz
      rw [show g v = mainZ T i (e.symm v) from rfl, mainInv_left T i hv.2]
      exact e.map_target hv.1
    have he : ContinuousAt e.symm ((e ∘ mainInv T i) (Complex.exp w)) :=
      e.continuousAt_symm (e.map_source hsrc)
    have hh := he.comp ha.continuousAt
    exact hh.congr (hen.mono fun z hz => e.left_inv hz)
  change _ ∧ AnalyticAt ℂ (e ∘ liftC T i) w
  rw [← heq]
  exact ⟨hc.comp Complex.continuous_exp.continuousAt, ha.comp (analyticAt_id.cexp)⟩
end

section
variable {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k)

theorem liftC_smooth (w : ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (liftC T i) w := by
  obtain ⟨hc, ha⟩ := liftC_analytic T i w
  refine contMDiffAt_iff.mpr ⟨hc, ?_⟩
  exact ((ha.contDiffAt (n := ∞)).restrict_scalars ℝ).contDiffWithinAt

theorem liftC_dI (w : ℂ) :
    let d : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftC T i) w
    d Complex.I = Complex.I * d 1 := by
  have hd := (liftC_smooth T i w).mdifferentiableAt (by simp)
  have he := (liftC_analytic T i w).2.differentiableAt.hasDerivAt.complexToReal_fderiv.fderiv
  dsimp only
  unfold mfderiv
  rw [if_pos hd]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ (chartAt ℂ (liftC T i w) ∘ liftC T i) w Complex.I =
    Complex.I * fderiv ℝ (chartAt ℂ (liftC T i w) ∘ liftC T i) w (1:ℂ)
  rw [he]
  change _ * Complex.I = Complex.I * (_ * (1:ℂ))
  rw [mul_one, mul_comm]

theorem liftC_differential (w : ℂ) :
    cylinderDifferential T i (T.main i) (liftC T i w)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftC T i) w (1 : ℂ)) = (0,1) := by
  have hd := (liftC_smooth T i w).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainZ T i) (liftC T i w) :=
    (T.cylinder_holomorphic i _ (T.main_piece i)).mdifferentiableAt
      ((isOpen_mainOpen T i).mem_nhds (liftC_mem T i w))
  have hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mainZ T i) (liftC T i w) := by
    refine (mdifferentiableAt_iff _ _).mpr ⟨hc.continuousAt, ?_⟩
    have h := ((mdifferentiableAt_iff _ _).mp hc).2
    simp only [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at h ⊢
    exact h.restrictScalars ℝ
  have he : mainZ T i ∘ liftC T i = Complex.exp := funext (liftC_exp T i)
  have hcomp := mfderiv_comp w hr hd
  rw [he, mfderiv_eq_fderiv, (Complex.hasDerivAt_exp w).complexToReal_fderiv.fderiv] at hcomp
  have h1 := congrArg (fun L => L (1 : ℂ)) hcomp.symm
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mainZ T i) (liftC T i w)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftC T i) w (1 : ℂ)) = Complex.exp w := by
    exact h1.trans (show Complex.exp w * (1:ℂ) = Complex.exp w from mul_one _)
  unfold cylinderDifferential
  have hz := liftC_exp T i w
  unfold mainZ at hz h2
  simp only [h2, hz, div_self (Complex.exp_ne_zero _), Complex.one_im, Complex.one_re]
end


variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}


theorem rescaledPath {k : ℕ} (p : AN.FloerMorsePath n k) (i : Fin k) :
    IsRescaledMorsePath 1 (p.line i) :=
  ⟨zero_le_one, le_rfl, p.smooth i, fun s j => by simpa only [one_mul] using p.flow i s j⟩

theorem main_equation {k : ℕ} (T : AN.FloerCylinderTree k) (p : AN.FloerMorsePath n k)
    (u : Fin k → T.Branch → AN.RiemannSphere → X)
    (hu : ∀ i c, T.pieceOf c = i → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (u i c)
      (AN.cylinderDomain T.main T.negEnd T.posEnd i c))
    (heq : UncappedFloerEquation σ T p u) (i : Fin k) (V : Set ℂ) :
    IsRescaledFloerOn σ (p.line i) 0 1
      (fun w => T.mainCylinderMap u i ((w.im : AN.AngleCircle), w.re)) V := by
  have hs : ∀ w, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (u i (T.main i)) (liftC T i w) :=
    fun w => (hu i _ (T.main_piece i)).contMDiffAt
      ((isOpen_mainOpen T i).mem_nhds (liftC_mem T i w))
  refine ⟨fun w _ => ((hs w).comp w (liftC_smooth T i w)).contMDiffWithinAt, ?_⟩
  intro w _
  let d := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (liftC T i) w
  have he := congrArg Prod.fst (heq i (T.main i) (T.main_piece i) _ (liftC_mem T i w) (d (1:ℂ)))
  have ht : AN.unitCircleToAngle.symm (w.im : AN.AngleCircle) =
      ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    apply AN.unitCircleToAngle.injective
    rw [AN.unitCircleToAngle.apply_symm_apply, AN.unitCircleToAngle_mk,
      mul_div_cancel₀ _ (by positivity : (2:ℝ) * Real.pi ≠ 0)]
  dsimp only [d] at he
  rw [liftC_cyl, liftC_differential] at he
  simp only [floerJ, cylinderJ, cylinderA, zero_smul, one_smul, sub_zero, ht] at he
  have hd := mfderiv_comp w ((hs w).mdifferentiableAt (by simp))
    ((liftC_smooth T i w).mdifferentiableAt (by simp))
  have hf : (fun w : ℂ => T.mainCylinderMap u i ((w.im : AN.AngleCircle), w.re)) =
      u i (T.main i) ∘ liftC T i := rfl
  rw [hf, hd]
  simp only [ContinuousLinearMap.comp_apply, one_mul, zero_add]
  exact he.trans (congrArg (fun z : ℂ => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
    (u i (T.main i)) (liftC T i w) z) (liftC_dI T i w).symm)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end


import ImplicitAtlas.Impl.Full.DM.Deformation.NodeNormalForm.Basic
import Mathlib

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

private def mapF (q : ℂ × ℂ) : ℂ × ℂ := (q.1, q.2 + q.1 / q.2)

private theorem analyticF (q : ℂ × ℂ) (hz : q.2 ≠ 0) :
    AnalyticAt ℂ mapF q := by
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) q := analyticAt_fst
  have hb : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) q := analyticAt_snd
  exact ha.prod (hb.add (ha.div hb hz))

private def lin (q : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (q.2⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ) +
      (1 - q.1 / q.2^2) • (ContinuousLinearMap.snd ℂ ℂ ℂ))

private theorem lin_apply (q u : ℂ × ℂ) :
    lin q u = (u.1, q.2⁻¹ * u.1 + (1 - q.1 / q.2^2) * u.2) := by
  simp [lin]

private theorem derivF (q : ℂ × ℂ) (hz : q.2 ≠ 0) :
    HasFDerivAt mapF (lin q) q := by
  have ha : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) q := hasFDerivAt_fst
  have hb : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ ℂ) q := hasFDerivAt_snd
  have hi := (hasFDerivAt_inv hz).comp q hb
  have h := ha.prod (hb.add (ha.mul hi))
  have heq : lin q =
    (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ +
        (q.1 • (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(q.2^2)⁻¹)).comp
          (ContinuousLinearMap.snd ℂ ℂ ℂ) +
          q.2⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [lin_apply]
    apply Prod.ext
    · rfl
    · simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, div_eq_mul_inv]
      ring
  rw [heq]
  simpa only [mapF, div_eq_mul_inv, Function.comp_def] using h

private theorem invertibleF (q : ℂ × ℂ) (hz : q.2 ≠ 0)
    (hn : 1 - q.1 / q.2^2 ≠ 0) :
    ∃ i : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt mapF (i : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) q := by
  have hinj : Function.Injective (lin q) := by
    rintro ⟨a,c⟩ ⟨b,d⟩ heq
    rw [lin_apply, lin_apply, Prod.mk.injEq] at heq
    obtain ⟨h1,h2⟩ := heq
    change a = b at h1
    subst b
    simp only [Prod.mk.injEq, true_and]
    apply mul_left_cancel₀ hn
    exact add_left_cancel h2
  have hsurj : Function.Surjective (lin q) := by
    rintro ⟨x,y⟩
    let b : ℂ := 1 - q.1/q.2^2
    refine ⟨(x, (y - q.2⁻¹*x)/b), ?_⟩
    rw [lin_apply, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    change q.2⁻¹*x + b*((y - q.2⁻¹*x)/b) = y
    rw [mul_comm b, div_mul_cancel₀ _ hn]
    ring
  let i : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.ofBijective (lin q) (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨i, ?_⟩
  change HasFDerivAt mapF (lin q) q
  exact derivF q hz

/-- Uniformly small Schiffer parameters give an actual biholomorphism of the open annulus. -/
theorem schifferAnnulus :
  ∀ (r R : ℝ), 0 < r → r < R →
  ∃ δ : ℝ, 0 < δ ∧
    let D : Set (ℂ × ℂ) := {q | ‖q.1‖ < δ ∧ r < ‖q.2‖ ∧ ‖q.2‖ < R}
    ∃ c : PartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      c.source = D ∧ (∀ q ∈ D, c q = (q.1, q.2 + q.1 / q.2)) ∧
      ContDiffOn ℂ ω c D ∧ ContDiffOn ℂ ω c.symm c.target := by
  intro r R hr hR
  refine ⟨r^2, sq_pos_of_pos hr, ?_⟩
  let D : Set (ℂ × ℂ) := {q | ‖q.1‖ < r^2 ∧ r < ‖q.2‖ ∧ ‖q.2‖ < R}
  change ∃ c : PartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), c.source = D ∧ _ ∧ _ ∧ _
  have hD : IsOpen D := by
    exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hnz : ∀ q ∈ D, q.2 ≠ 0 := by
    intro q hq
    exact norm_pos_iff.mp (hr.trans hq.2.1)
  have ha : ∀ q ∈ D, AnalyticAt ℂ mapF q := fun q hq => analyticF q (hnz q hq)
  have hlin : ∀ q ∈ D, ∃ i : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt mapF (i : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) q := by
    intro q hq
    refine invertibleF q (hnz q hq) ?_
    intro h
    have heq : q.1 = q.2^2 := by
      have h' : q.1 / q.2^2 = 1 := by linear_combination -h
      exact (div_eq_iff (pow_ne_zero _ (hnz q hq))).mp h' |>.trans (one_mul _)
    have hnorm := congrArg norm heq
    rw [norm_pow] at hnorm
    have hlt := hq.1
    have hgt := hq.2.1
    nlinarith [sq_nonneg (‖q.2‖ - r)]
  have hInj : InjOn mapF D := by
    rintro ⟨t,z⟩ ha' ⟨u,w⟩ hb' h
    have hz : z ≠ 0 := hnz (t,z) ha'
    have hw : w ≠ 0 := hnz (u,w) hb'
    have htu : t=u := congrArg Prod.fst h
    subst u
    by_cases hzw : z=w
    · rw [hzw]
    have heq : z + t/z = w + t/w := congrArg Prod.snd h
    field_simp [hz,hw] at heq
    have hp : (z-w)*(z*w-t)=0 := by linear_combination heq
    have he : z*w=t := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hzw))
    have hnorm := congrArg norm he
    rw [norm_mul] at hnorm
    have hl : ‖z‖ * ‖w‖ > r*r := mul_lt_mul'' ha'.2.1 hb'.2.1 hr.le hr.le
    have hu := ha'.1
    change ‖t‖ < r^2 at hu
    nlinarith
  have hopen : ∀ S : Set (ℂ × ℂ), IsOpen S → S ⊆ D → IsOpen (mapF '' S) := by
    intro S hS hSD
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := hlin x (hSD hx)
    obtain ⟨e,he,heq,heh⟩ := exists_biholo (ha x (hSD hx)) i hi
    simpa [heq] using e.image_mem_nhds he (hS.mem_nhds hx)
  have hres : IsOpenMap (D.restrict mapF) := by
    intro s hs
    have hvs : IsOpen ((Subtype.val : D → ℂ × ℂ) '' s) := hD.isOpenMap_subtype_val _ hs
    have hsub : (Subtype.val : D → ℂ × ℂ) '' s ⊆ D := by rintro y ⟨x,hx,rfl⟩; exact x.2
    change IsOpen ((mapF ∘ Subtype.val) '' s)
    rw [Set.image_comp]
    exact hopen _ hvs hsub
  let e : PartialEquiv (ℂ × ℂ) (ℂ × ℂ) :=
    Set.BijOn.toPartialEquiv mapF D (mapF '' D) hInj.bijOn_image
  have hcont : ContDiffOn ℂ ω mapF D := hD.contDiffOn_iff.mpr
    (fun x hx => (ha x hx).contDiffAt)
  let c := PartialHomeomorph.ofContinuousOpenRestrict e hcont.continuousOn hres hD
  refine ⟨c, rfl, fun q hq => rfl, hcont, ?_⟩
  refine c.open_target.contDiffOn_iff.mpr ?_
  intro y hy
  have hx : c.symm y ∈ D := c.map_target hy
  obtain ⟨i,hi⟩ := hlin (c.symm y) hx
  exact (c.analyticAt_symm hy (ha _ hx) hi.fderiv).contDiffAt
def schifferCentralPoint {g n : ℕ} (A : StableMarked g n) (F : CurveFamilyData g n)
    (b : F.B) (e : MarkedCurve.Iso (F.obj b).val A.val) (x : A.val.curve.N) : F.T :=
  ((F.geom.norm b).ν (F.norm b (e.lift.symm x))).val

/-- The real Schiffer coordinate gluing data, including exact transition identity in the total space.
This is coordinate and topology input; it contains neither lift extraction nor any KS conclusion. -/
structure SchifferAtlas {g n : ℕ} (A : StableMarked g n)
    (p : Fin (3*g+n-3) → A.val.curve.N) (F : CurveFamilyData g n)
    (b : F.B) (e : MarkedCurve.Iso (F.obj b).val A.val) where
  outerDomain : Set A.val.curve.N
  innerDomain : Fin (3*g+n-3) → Set A.val.curve.N
  outer_open : IsOpen outerDomain
  inner_open : ∀ i, IsOpen (innerDomain i)
  center_mem : ∀ i, p i ∈ innerDomain i
  center_not_outer : ∀ i, p i ∉ outerDomain
  inner_pairwise : Pairwise (fun i j => Disjoint (innerDomain i) (innerDomain j))
  inner_chart_source : ∀ i, innerDomain i ⊆ (chartAt ℂ (p i)).source
  cover : ∀ x, x ∈ outerDomain ∨ ∃ i, x ∈ innerDomain i
  marked_outer : ∀ x j, A.val.curve.ν x = A.val.mark j → x ∈ outerDomain
  outerOpen : Set F.T
  innerOpen : Fin (3*g+n-3) → Set F.T
  outerOpen_open : IsOpen outerOpen
  innerOpen_open : ∀ i, IsOpen (innerOpen i)
  outerMap : F.T → A.val.curve.N
  innerMap : Fin (3*g+n-3) → F.T → ℂ
  outer_hol : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω outerMap outerOpen
  inner_hol : ∀ i, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (innerMap i) (innerOpen i)
  outer_central : ∀ x ∈ outerDomain,
    schifferCentralPoint A F b e x ∈ outerOpen ∧ outerMap (schifferCentralPoint A F b e x) = x
  inner_central : ∀ i x, x ∈ innerDomain i →
    schifferCentralPoint A F b e x ∈ innerOpen i ∧
      innerMap i (schifferCentralPoint A F b e x) =
        chartAt ℂ (p i) x - chartAt ℂ (p i) (p i)
  paramOpen : Set F.B
  param_open : IsOpen paramOpen
  param_mem : b ∈ paramOpen
  parameter : F.B → BaseModel g n
  param_hol : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω parameter paramOpen
  param_zero : parameter b = 0
  param_deriv : mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) parameter b =
    ContinuousLinearMap.id ℂ (BaseModel g n)
  overlap_chart : ∀ i y, y ∈ outerOpen → y ∈ innerOpen i →
    outerMap y ∈ (chartAt ℂ (p i)).source
  overlap_nonzero : ∀ i y, y ∈ outerOpen → y ∈ innerOpen i → innerMap i y ≠ 0
  transition : ∀ i y, y ∈ outerOpen → y ∈ innerOpen i →
    chartAt ℂ (p i) (outerMap y) - chartAt ℂ (p i) (p i) =
      innerMap i y + parameter (F.F.proj y) i / innerMap i y
  marks_fixed : ∀ j, ∀ᶠ y in 𝓝 b,
    outerMap (F.F.mark j y) = outerMap (F.F.mark j b)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

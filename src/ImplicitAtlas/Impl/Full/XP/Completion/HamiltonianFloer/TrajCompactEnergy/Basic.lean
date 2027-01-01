import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGap.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.MorseFlow
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cylinder
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Bubble
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergySplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.Chartwise

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergy.Basic

/-! ### 1. Scaling diffeomorphism on `AN.RiemannSphere` -/

def sphereScale (c : ℂ) : AN.RiemannSphere → AN.RiemannSphere :=
  fun x => OnePoint.rec (C := fun _ => AN.RiemannSphere) OnePoint.infty
    (fun z => OnePoint.some (c * z)) x

lemma sphereScale_infty (c : ℂ) : sphereScale c OnePoint.infty = OnePoint.infty := rfl
lemma sphereScale_coe (c z : ℂ) : sphereScale c (OnePoint.some z) = OnePoint.some (c * z) := rfl

lemma continuous_sphereScale {c : ℂ} (hc : c ≠ 0) : Continuous (sphereScale c) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    have h : Tendsto (fun w : ℂ => c * w) (coclosedCompact ℂ) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact]
      exact (Homeomorph.mulLeft₀ c hc).map_cocompact.le
    exact OnePoint.tendsto_coe_infty.comp h
  | coe z =>
    refine OnePoint.continuousAt_coe.2 ?_
    exact (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)).continuousAt

lemma contMDiff_sphereScale {c : ℂ} (hc : c ≠ 0) (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n (sphereScale c) := by
  refine contMDiff_sphere_iff.2 ⟨continuous_sphereScale hc, ?_, ?_, ?_, ?_⟩
  · intro w _
    exact contDiffAt_const.mul contDiffAt_id
  · intro w hw
    have h : c * w ≠ 0 := fun h => hw (by rw [sphereScale_coe, h])
    simp only [toC_inv]
    exact (contDiffAt_const.mul contDiffAt_id).inv h
  · intro w hw
    have h0 : w ≠ 0 := by
      intro h
      apply hw
      rw [AN.RiemannSphere.inv_coe, if_pos h, sphereScale_infty]
    have e : (fun v : ℂ => AN.RiemannSphere.toC (sphereScale c (AN.RiemannSphere.inv (OnePoint.some v))))
        =ᶠ[𝓝 w] fun v => c * v⁻¹ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with v hv
      rw [AN.RiemannSphere.inv_coe, if_neg (show v ≠ 0 from hv), sphereScale_coe]
      rfl
    exact (contDiffAt_const.mul (contDiffAt_inv ℂ h0)).congr_of_eventuallyEq e
  · intro w _
    have e : (fun v : ℂ => AN.RiemannSphere.toC
        (AN.RiemannSphere.inv (sphereScale c (AN.RiemannSphere.inv (OnePoint.some v)))))
        = fun v => c⁻¹ * v := by
      funext v
      by_cases hv : v = 0
      · subst hv
        simp [AN.RiemannSphere.inv_coe, sphereScale_infty]
      · rw [AN.RiemannSphere.inv_coe, if_neg hv, sphereScale_coe,
          AN.RiemannSphere.inv_coe, if_neg (mul_ne_zero hc (inv_ne_zero hv))]
        simp [mul_inv_rev, mul_comm]
    rw [e]
    exact contDiffAt_const.mul contDiffAt_id

def scaleDiffeo (c : ℂ) (hc : c ≠ 0) :
    AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere where
  toFun := sphereScale c
  invFun := sphereScale c⁻¹
  left_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (c⁻¹ * (c * z)) = OnePoint.some z
      rw [inv_mul_cancel_left₀ hc]
  right_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (c * (c⁻¹ * z)) = OnePoint.some z
      rw [mul_inv_cancel_left₀ hc]
  contMDiff_toFun := contMDiff_sphereScale hc ω
  contMDiff_invFun := contMDiff_sphereScale (inv_ne_zero hc) ω

/-- Infinite family of biholomorphisms of `RiemannSphere` fixing any two given points `a, b`. -/
lemma exists_inf_aut_fixing_two (a b : AN.RiemannSphere) :
    ∃ φ : ℕ → (AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere),
      (∀ m, φ m a = a ∧ φ m b = b) ∧
      Function.Injective (fun m => (φ m : AN.RiemannSphere → AN.RiemannSphere)) := by
  obtain ⟨ψ, hψ⟩ := sphere_move_to_infty a
  by_cases hab : b = a
  · subst hab
    refine ⟨fun m => (ψ.trans (translateDiffeo (m : ℂ))).trans ψ.symm, ?_, ?_⟩
    · intro m
      have h : ((ψ.trans (translateDiffeo (m : ℂ))).trans ψ.symm) b = b := by
        show ψ.symm (translateDiffeo (m : ℂ) (ψ b)) = b
        rw [hψ, translateDiffeo_infty, ← hψ, ψ.symm_apply_apply]
      exact ⟨h, h⟩
    · intro m₁ m₂ h
      have h0 := congrFun h (ψ.symm (OnePoint.some 0))
      change ψ.symm (translateDiffeo (m₁ : ℂ) (ψ (ψ.symm (OnePoint.some 0)))) =
        ψ.symm (translateDiffeo (m₂ : ℂ) (ψ (ψ.symm (OnePoint.some 0)))) at h0
      rw [ψ.apply_symm_apply] at h0
      have h1 := ψ.symm.injective h0
      rw [translateDiffeo_coe, translateDiffeo_coe] at h1
      have h2 := OnePoint.coe_injective h1
      have h3 : ((m₁ : ℂ)) = (m₂ : ℂ) := by linear_combination -h2
      exact_mod_cast h3
  · have hbne : ψ b ≠ OnePoint.infty := fun h => hab (ψ.injective (h.trans hψ.symm))
    obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.1 hbne
    let χ := ψ.trans (translateDiffeo t)
    have hχa : χ a = OnePoint.infty := by
      show translateDiffeo t (ψ a) = OnePoint.infty
      rw [hψ, translateDiffeo_infty]
    have hχb : χ b = OnePoint.some 0 := by
      show translateDiffeo t (ψ b) = OnePoint.some 0
      rw [← ht, translateDiffeo_self]
    refine ⟨fun m => (χ.trans (scaleDiffeo ((m + 1 : ℕ) : ℂ)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))).trans χ.symm, ?_, ?_⟩
    · intro m
      constructor
      · show χ.symm (sphereScale ((m + 1 : ℕ) : ℂ) (χ a)) = a
        rw [hχa, sphereScale_infty, ← hχa, χ.symm_apply_apply]
      · show χ.symm (sphereScale ((m + 1 : ℕ) : ℂ) (χ b)) = b
        rw [hχb, sphereScale_coe, mul_zero, ← hχb, χ.symm_apply_apply]
    · intro m₁ m₂ h
      have h0 := congrFun h (χ.symm (OnePoint.some 1))
      change χ.symm (sphereScale ((m₁ + 1 : ℕ) : ℂ) (χ (χ.symm (OnePoint.some 1)))) =
        χ.symm (sphereScale ((m₂ + 1 : ℕ) : ℂ) (χ (χ.symm (OnePoint.some 1)))) at h0
      rw [χ.apply_symm_apply] at h0
      have h1 := χ.symm.injective h0
      rw [sphereScale_coe, sphereScale_coe, mul_one, mul_one] at h1
      have h2 := OnePoint.coe_injective h1
      have h3 : m₁ + 1 = m₂ + 1 := by exact_mod_cast h2
      omega

/-! ### 2. Cylinder translation biholomorphism on a main branch -/

section MainShift

variable {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k)

def mainShiftFun (r : ℝ) (x : AN.RiemannSphere) : AN.RiemannSphere :=
  if x ≠ T.negEnd i ∧ x ≠ T.posEnd i then
    ((T.mainEquiv i).symm ((T.cylinder i (T.main i) x).1, (T.cylinder i (T.main i) x).2 + r)).1
  else x

lemma mainShiftFun_negEnd (r : ℝ) : mainShiftFun T i r (T.negEnd i) = T.negEnd i := by
  unfold mainShiftFun; rw [if_neg (by simp)]

lemma mainShiftFun_posEnd (r : ℝ) : mainShiftFun T i r (T.posEnd i) = T.posEnd i := by
  unfold mainShiftFun; rw [if_neg (by simp)]

lemma mainShiftFun_mem_mainOpen (r : ℝ) {x : AN.RiemannSphere}
    (hx : x ≠ T.negEnd i ∧ x ≠ T.posEnd i) :
    mainShiftFun T i r x ≠ T.negEnd i ∧ mainShiftFun T i r x ≠ T.posEnd i := by
  unfold mainShiftFun; rw [if_pos hx]; exact ((T.mainEquiv i).symm _).2

lemma mainShiftFun_cylinder (r : ℝ) {x : AN.RiemannSphere}
    (hx : x ≠ T.negEnd i ∧ x ≠ T.posEnd i) :
    T.cylinder i (T.main i) (mainShiftFun T i r x) =
      ((T.cylinder i (T.main i) x).1, (T.cylinder i (T.main i) x).2 + r) := by
  unfold mainShiftFun; rw [if_pos hx]; exact (T.mainEquiv i).apply_symm_apply _

lemma mainShiftFun_comp (r₁ r₂ : ℝ) (x : AN.RiemannSphere) :
    mainShiftFun T i r₁ (mainShiftFun T i r₂ x) = mainShiftFun T i (r₁ + r₂) x := by
  by_cases hx : x ≠ T.negEnd i ∧ x ≠ T.posEnd i
  · have hx' := mainShiftFun_mem_mainOpen T i r₂ hx
    have hc := mainShiftFun_cylinder T i r₂ hx
    have h1 : mainShiftFun T i r₁ (mainShiftFun T i r₂ x) =
        ((T.mainEquiv i).symm ((T.cylinder i (T.main i) (mainShiftFun T i r₂ x)).1,
          (T.cylinder i (T.main i) (mainShiftFun T i r₂ x)).2 + r₁)).1 := by
      rw [mainShiftFun, if_pos hx']
    have h2 : mainShiftFun T i (r₁ + r₂) x =
        ((T.mainEquiv i).symm ((T.cylinder i (T.main i) x).1,
          (T.cylinder i (T.main i) x).2 + (r₁ + r₂))).1 := by
      rw [mainShiftFun, if_pos hx]
    rw [h1, hc, h2]; congr 2; ring
  · have h2 : mainShiftFun T i r₂ x = x := by rw [mainShiftFun, if_neg hx]
    rw [h2, mainShiftFun, if_neg hx, mainShiftFun, if_neg hx]

lemma mainShiftFun_zero (x : AN.RiemannSphere) : mainShiftFun T i 0 x = x := by
  by_cases hx : x ≠ T.negEnd i ∧ x ≠ T.posEnd i
  · unfold mainShiftFun
    rw [if_pos hx, add_zero]
    exact congrArg Subtype.val ((T.mainEquiv i).symm_apply_apply ⟨x, hx⟩)
  · unfold mainShiftFun; rw [if_neg hx]

def mainShiftEquiv (r : ℝ) : AN.RiemannSphere ≃ AN.RiemannSphere where
  toFun := mainShiftFun T i r
  invFun := mainShiftFun T i (-r)
  left_inv x := by rw [mainShiftFun_comp, neg_add_cancel, mainShiftFun_zero]
  right_inv x := by rw [mainShiftFun_comp, add_neg_cancel, mainShiftFun_zero]

lemma mainShiftFun_eq_mainInv (r : ℝ) {x : AN.RiemannSphere} (hx : x ∈ mainOpen T i) :
    mainShiftFun T i r x = mainInv T i ((Real.exp r : ℂ) * mainZ T i x) := by
  have hx' := (mem_mainOpen T i x).mp hx
  have h1 : (T.cylinder i (T.main i) (mainShiftFun T i r x)).coord =
      (Real.exp r : ℂ) * mainZ T i x := by
    rw [mainShiftFun_cylinder T i r hx']
    simp only [AN.Cylinder.coord, mainZ, Real.exp_add, Complex.ofReal_mul]
    ring
  have h2 := mainInv_left T i ((mem_mainOpen T i _).mpr (mainShiftFun_mem_mainOpen T i r hx'))
  rw [← h2]
  congr 1

lemma mainInv_mdiffAt {z : ℂ} (hz : z ≠ 0) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainInv T i) z := by
  obtain ⟨p, hp⟩ := AN.Cylinder.exists_coord_eq hz
  let w : ℂ := (p.2 : ℂ) + (Quotient.out p.1 : ℝ) * Complex.I
  have hw_exp : Complex.exp w = z := by
    rw [← hp]
    have hq : ((Quotient.out p.1 : ℝ) : AN.AngleCircle) = p.1 := Quotient.out_eq p.1
    have h1 := AN.Cylinder.coord_mk (Quotient.out p.1) p.2
    rw [hq] at h1
    exact h1.symm
  obtain ⟨hc, ha⟩ := liftC_analytic T i w
  have heq : mainInv T i ∘ Complex.exp = liftC T i := by
    funext u
    exact (congrArg (mainInv T i) (liftC_exp T i u).symm).trans (mainInv_left T i (liftC_mem T i u))
  let g : ℂ → ℂ := fun z' => w + Complex.log (z' * z⁻¹)
  have h1_slit : z * z⁻¹ ∈ Complex.slitPlane := by
    rw [mul_inv_cancel₀ hz]
    exact Or.inl zero_lt_one
  have hg_val : g z = w := by simp [g, mul_inv_cancel₀ hz]
  have hg_diff : DifferentiableAt ℂ g z := by
    have h1 : HasDerivAt (fun z' : ℂ => z' * z⁻¹) (1 * z⁻¹) z :=
      (hasDerivAt_id z).mul_const z⁻¹
    have h2 : HasDerivAt Complex.log (z * z⁻¹)⁻¹ (z * z⁻¹) :=
      Complex.hasDerivAt_log h1_slit
    have hcomp : DifferentiableAt ℂ (fun z' : ℂ => Complex.log (z' * z⁻¹)) z := by
      have h3 := (h2.comp z h1).differentiableAt
      exact h3
    exact (differentiableAt_const _).add hcomp
  have hev : mainInv T i =ᶠ[𝓝 z] liftC T i ∘ g := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with z' hz'
    have hmul_ne : z' * z⁻¹ ≠ 0 := mul_ne_zero hz' (inv_ne_zero hz)
    have hexp_g : Complex.exp (g z') = z' := by
      simp only [g, Complex.exp_add, hw_exp, Complex.exp_log hmul_ne]
      exact mul_div_cancel₀ z' hz
    calc mainInv T i z' = mainInv T i (Complex.exp (g z')) := by rw [hexp_g]
      _ = liftC T i (g z') := congrFun heq (g z')
  have hcont : ContinuousAt (mainInv T i) z := by
    have hc' : ContinuousAt (liftC T i ∘ g) z := by
      refine ContinuousAt.comp (g := liftC T i) ?_ hg_diff.continuousAt
      rwa [hg_val]
    exact hc'.congr hev.symm
  have hval : mainInv T i z = liftC T i w := by
    rw [← hw_exp]; exact congrFun heq w
  have hdiff_chart : DifferentiableAt ℂ (chartAt ℂ (liftC T i w) ∘ mainInv T i) z := by
    have hcomp : DifferentiableAt ℂ ((chartAt ℂ (liftC T i w) ∘ liftC T i) ∘ g) z := by
      refine DifferentiableAt.comp z ?_ hg_diff
      rw [hg_val]
      exact ha.differentiableAt
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z' hz'
    simp only [Function.comp_apply, hz']
  rw [mdifferentiableAt_iff]
  refine ⟨hcont, ?_⟩
  unfold writtenInExtChartAt
  rw [hval]
  simpa [extChartAt, PartialHomeomorph.extend] using hdiff_chart.differentiableWithinAt

lemma mainShiftFun_mdiff_mainOpen (r : ℝ) {x : AN.RiemannSphere} (hx : x ∈ mainOpen T i) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainShiftFun T i r) x := by
  have hZ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainZ T i) x :=
    (T.cylinder_holomorphic i _ (T.main_piece i)).mdifferentiableAt
      ((isOpen_mainOpen T i).mem_nhds hx)
  have hne : (Real.exp r : ℂ) * mainZ T i x ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Real.exp_pos r).ne') (AN.Cylinder.coord_ne_zero _)
  have hInv := mainInv_mdiffAt T i hne
  have hmul : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℂ => (Real.exp r : ℂ) * z) (mainZ T i x) :=
    (differentiableAt_const _ |>.mul differentiableAt_id).mdifferentiableAt
  have hcomp := hInv.comp x (hmul.comp x hZ)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_mainOpen T i).mem_nhds hx] with y hy
  exact mainShiftFun_eq_mainInv T i r hy

lemma continuousAt_cyl_snd {y : AN.RiemannSphere} (hy : y ∈ mainOpen T i) :
    ContinuousAt (fun x => (T.cylinder i (T.main i) x).2) y := by
  have hZ : ContinuousAt (mainZ T i) y :=
    ((T.cylinder_holomorphic i _ (T.main_piece i)).mdifferentiableAt
      ((isOpen_mainOpen T i).mem_nhds hy)).continuousAt
  have hnorm : ContinuousAt (fun x => ‖mainZ T i x‖) y :=
    continuous_norm.continuousAt.comp hZ
  have hlog : ContinuousAt (fun x => Real.log ‖mainZ T i x‖) y :=
    ContinuousAt.comp (g := Real.log)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (AN.Cylinder.coord_ne_zero _))) hnorm
  refine hlog.congr (Filter.Eventually.of_forall fun x => ?_)
  change Real.log ‖(T.cylinder i (T.main i) x).coord‖ = (T.cylinder i (T.main i) x).2
  rw [AN.Cylinder.norm_coord, Real.log_exp]

lemma tendsto_negEnd_of_atBot {f : Filter AN.RiemannSphere}
    (hf : Tendsto (fun x => (T.cylinder i (T.main i) x).2) f atBot)
    (hopen : ∀ᶠ x in f, x ∈ mainOpen T i) :
    Tendsto id f (𝓝 (T.negEnd i)) := by
  rw [tendsto_iff_eventually]
  intro U hU
  obtain ⟨V, hVU, hVopen, hVmem⟩ := mem_nhds_iff.mp hU
  suffices h : ∀ᶠ x in f, x ∈ V from h.mono fun _ hx => hVU hx
  by_contra hnot
  have hne : Filter.NeBot (f ⊓ 𝓟 Vᶜ) := by
    rw [Filter.neBot_iff]
    intro hbot
    apply hnot
    exact Filter.eventually_iff_exists_mem.mpr (by
      have := Filter.inf_principal_eq_bot.mp hbot
      exact ⟨V, by simpa using this, fun _ hx => hx⟩)
  have hcomp : IsCompact (Vᶜ : Set AN.RiemannSphere) := hVopen.isClosed_compl.isCompact
  obtain ⟨y, hyVc, hcl⟩ := hcomp.exists_clusterPt (f := f ⊓ 𝓟 Vᶜ) inf_le_right
  have hcl_f : ClusterPt y f := hcl.mono inf_le_left
  have hy_neg : y ≠ T.negEnd i := fun h => hyVc (h ▸ hVmem)
  by_cases hy_pos : y = T.posEnd i
  · subst hy_pos
    have hne' : Filter.NeBot (f ⊓ 𝓝[≠] (T.posEnd i)) := by
      have h1 : f ⊓ 𝓝[≠] (T.posEnd i) = f ⊓ 𝓝 (T.posEnd i) := by
        rw [nhdsWithin, ← inf_assoc, inf_eq_left]
        exact Filter.le_principal_iff.mpr
          (Filter.mem_inf_of_left (hopen.mono fun x hx => ((mem_mainOpen T i x).mp hx).2))
      rw [h1]
      exact hcl_f.neBot.mono (by rw [inf_comm])
    have hpos := (T.cylinder_tendsto_pos i).eventually (eventually_gt_atTop (0 : ℝ))
    have hneg := hf.eventually (eventually_lt_atBot (0 : ℝ))
    have hboth : ∀ᶠ x in f ⊓ 𝓝[≠] (T.posEnd i),
        (T.cylinder i (T.main i) x).2 < 0 ∧ 0 < (T.cylinder i (T.main i) x).2 :=
      (hneg.filter_mono inf_le_left).and (hpos.filter_mono inf_le_right)
    obtain ⟨x, hx1, hx2⟩ := hboth.exists
    linarith
  · have hy_open : y ∈ mainOpen T i := (mem_mainOpen T i y).mpr ⟨hy_neg, hy_pos⟩
    have hcont := continuousAt_cyl_snd T i hy_open
    have hnear : ∀ᶠ x in 𝓝 y, (T.cylinder i (T.main i) y).2 - 1 < (T.cylinder i (T.main i) x).2 :=
      hcont.eventually (Ioi_mem_nhds (by linarith))
    have hfar : ∀ᶠ x in f, (T.cylinder i (T.main i) x).2 < (T.cylinder i (T.main i) y).2 - 1 :=
      hf.eventually (eventually_lt_atBot _)
    have hboth : ∀ᶠ x in 𝓝 y ⊓ f,
        (T.cylinder i (T.main i) y).2 - 1 < (T.cylinder i (T.main i) x).2 ∧
        (T.cylinder i (T.main i) x).2 < (T.cylinder i (T.main i) y).2 - 1 :=
      (hnear.filter_mono inf_le_left).and (hfar.filter_mono inf_le_right)
    haveI : Filter.NeBot (𝓝 y ⊓ f) := hcl_f
    obtain ⟨x, hx1, hx2⟩ := hboth.exists
    linarith

lemma tendsto_posEnd_of_atTop {f : Filter AN.RiemannSphere}
    (hf : Tendsto (fun x => (T.cylinder i (T.main i) x).2) f atTop)
    (hopen : ∀ᶠ x in f, x ∈ mainOpen T i) :
    Tendsto id f (𝓝 (T.posEnd i)) := by
  rw [tendsto_iff_eventually]
  intro U hU
  obtain ⟨V, hVU, hVopen, hVmem⟩ := mem_nhds_iff.mp hU
  suffices h : ∀ᶠ x in f, x ∈ V from h.mono fun _ hx => hVU hx
  by_contra hnot
  have hne : Filter.NeBot (f ⊓ 𝓟 Vᶜ) := by
    rw [Filter.neBot_iff]
    intro hbot
    apply hnot
    exact Filter.eventually_iff_exists_mem.mpr (by
      have := Filter.inf_principal_eq_bot.mp hbot
      exact ⟨V, by simpa using this, fun _ hx => hx⟩)
  have hcomp : IsCompact (Vᶜ : Set AN.RiemannSphere) := hVopen.isClosed_compl.isCompact
  obtain ⟨y, hyVc, hcl⟩ := hcomp.exists_clusterPt (f := f ⊓ 𝓟 Vᶜ) inf_le_right
  have hcl_f : ClusterPt y f := hcl.mono inf_le_left
  have hy_pos : y ≠ T.posEnd i := fun h => hyVc (h ▸ hVmem)
  by_cases hy_neg : y = T.negEnd i
  · subst hy_neg
    have hne' : Filter.NeBot (f ⊓ 𝓝[≠] (T.negEnd i)) := by
      have h1 : f ⊓ 𝓝[≠] (T.negEnd i) = f ⊓ 𝓝 (T.negEnd i) := by
        rw [nhdsWithin, ← inf_assoc, inf_eq_left]
        exact Filter.le_principal_iff.mpr
          (Filter.mem_inf_of_left (hopen.mono fun x hx => ((mem_mainOpen T i x).mp hx).1))
      rw [h1]
      exact hcl_f.neBot.mono (by rw [inf_comm])
    have hneg := (T.cylinder_tendsto_neg i).eventually (eventually_lt_atBot (0 : ℝ))
    have hpos := hf.eventually (eventually_gt_atTop (0 : ℝ))
    have hboth : ∀ᶠ x in f ⊓ 𝓝[≠] (T.negEnd i),
        0 < (T.cylinder i (T.main i) x).2 ∧ (T.cylinder i (T.main i) x).2 < 0 :=
      (hpos.filter_mono inf_le_left).and (hneg.filter_mono inf_le_right)
    obtain ⟨x, hx1, hx2⟩ := hboth.exists
    linarith
  · have hy_open : y ∈ mainOpen T i := (mem_mainOpen T i y).mpr ⟨hy_neg, hy_pos⟩
    have hcont := continuousAt_cyl_snd T i hy_open
    have hnear : ∀ᶠ x in 𝓝 y, (T.cylinder i (T.main i) x).2 < (T.cylinder i (T.main i) y).2 + 1 :=
      hcont.eventually (Iio_mem_nhds (by linarith))
    have hfar : ∀ᶠ x in f, (T.cylinder i (T.main i) y).2 + 1 < (T.cylinder i (T.main i) x).2 :=
      hf.eventually (eventually_gt_atTop _)
    have hboth : ∀ᶠ x in 𝓝 y ⊓ f,
        (T.cylinder i (T.main i) x).2 < (T.cylinder i (T.main i) y).2 + 1 ∧
        (T.cylinder i (T.main i) y).2 + 1 < (T.cylinder i (T.main i) x).2 :=
      (hnear.filter_mono inf_le_left).and (hfar.filter_mono inf_le_right)
    haveI : Filter.NeBot (𝓝 y ⊓ f) := hcl_f
    obtain ⟨x, hx1, hx2⟩ := hboth.exists
    linarith

lemma mainShiftFun_continuousAt_negEnd (r : ℝ) :
    ContinuousAt (mainShiftFun T i r) (T.negEnd i) := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, mainShiftFun_negEnd]
  have hopen_ev : ∀ᶠ x in 𝓝[≠] (T.negEnd i), x ∈ mainOpen T i := by
    have hne : ∀ᶠ x in 𝓝 (T.negEnd i), x ≠ T.posEnd i :=
      isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne] with x hx1 hx2
    exact (mem_mainOpen T i x).mpr ⟨hx1, hx2⟩
  have hbot : Tendsto (fun x => (T.cylinder i (T.main i) (mainShiftFun T i r x)).2)
      (𝓝[≠] (T.negEnd i)) atBot := by
    have h1 : Tendsto (fun x => (T.cylinder i (T.main i) x).2 + r) (𝓝[≠] (T.negEnd i)) atBot :=
      (Filter.tendsto_atBot_add_const_right _ r (T.cylinder_tendsto_neg i))
    refine h1.congr' (hopen_ev.mono fun x hx => ?_)
    dsimp only
    rw [mainShiftFun_cylinder T i r ((mem_mainOpen T i x).mp hx)]
  have hopen' : ∀ᶠ y in Filter.map (mainShiftFun T i r) (𝓝[≠] (T.negEnd i)), y ∈ mainOpen T i := by
    rw [eventually_map]
    exact hopen_ev.mono fun x hx => (mem_mainOpen T i _).mpr (mainShiftFun_mem_mainOpen T i r ((mem_mainOpen T i x).mp hx))
  exact tendsto_negEnd_of_atBot T i (by rwa [tendsto_map'_iff]) hopen'

lemma mainShiftFun_continuousAt_posEnd (r : ℝ) :
    ContinuousAt (mainShiftFun T i r) (T.posEnd i) := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, mainShiftFun_posEnd]
  have hopen_ev : ∀ᶠ x in 𝓝[≠] (T.posEnd i), x ∈ mainOpen T i := by
    have hne : ∀ᶠ x in 𝓝 (T.posEnd i), x ≠ T.negEnd i :=
      isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i).symm
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne] with x hx1 hx2
    exact (mem_mainOpen T i x).mpr ⟨hx2, hx1⟩
  have htop : Tendsto (fun x => (T.cylinder i (T.main i) (mainShiftFun T i r x)).2)
      (𝓝[≠] (T.posEnd i)) atTop := by
    have h1 : Tendsto (fun x => (T.cylinder i (T.main i) x).2 + r) (𝓝[≠] (T.posEnd i)) atTop :=
      (Filter.tendsto_atTop_add_const_right _ r (T.cylinder_tendsto_pos i))
    refine h1.congr' (hopen_ev.mono fun x hx => ?_)
    dsimp only
    rw [mainShiftFun_cylinder T i r ((mem_mainOpen T i x).mp hx)]
  have hopen' : ∀ᶠ y in Filter.map (mainShiftFun T i r) (𝓝[≠] (T.posEnd i)), y ∈ mainOpen T i := by
    rw [eventually_map]
    exact hopen_ev.mono fun x hx => (mem_mainOpen T i _).mpr (mainShiftFun_mem_mainOpen T i r ((mem_mainOpen T i x).mp hx))
  exact tendsto_posEnd_of_atTop T i (by rwa [tendsto_map'_iff]) hopen'

lemma mainShiftFun_mdiffAt_end (r : ℝ) (p : AN.RiemannSphere)
    (hp_fix : mainShiftFun T i r p = p)
    (hp_cont : ContinuousAt (mainShiftFun T i r) p)
    (hp_punct : ∀ᶠ x in 𝓝[≠] p, x ∈ mainOpen T i) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainShiftFun T i r) p := by
  rw [mdifferentiableAt_iff]
  refine ⟨hp_cont, ?_⟩
  let e := chartAt ℂ p
  let z₀ := e p
  have hz₀ : e.symm z₀ = p := e.left_inv (mem_chart_source _ p)
  let g : ℂ → ℂ := fun w => e (mainShiftFun T i r (e.symm w))
  have hg_cont : ContinuousAt g z₀ := by
    have h1 : ContinuousAt e.symm z₀ := e.continuousAt_symm (e.map_source (mem_chart_source _ p))
    have h2 : ContinuousAt (mainShiftFun T i r) (e.symm z₀) := by rwa [hz₀]
    have h3 : ContinuousAt e (mainShiftFun T i r (e.symm z₀)) := by
      rw [hz₀, hp_fix]
      exact e.continuousAt (mem_chart_source _ p)
    have h21 : ContinuousAt (fun w => mainShiftFun T i r (e.symm w)) z₀ := h2.comp h1
    exact ContinuousAt.comp (g := e) (f := fun w => mainShiftFun T i r (e.symm w)) h3 h21
  have hU_mem : e.target ∩ e.symm ⁻¹' (e.source ∩ mainShiftFun T i r ⁻¹' e.source) ∈ 𝓝 z₀ := by
    have h1 : e.target ∈ 𝓝 z₀ := e.open_target.mem_nhds (e.map_source (mem_chart_source _ p))
    have h2 : e.source ∩ mainShiftFun T i r ⁻¹' e.source ∈ 𝓝 p :=
      Filter.inter_mem (e.open_source.mem_nhds (mem_chart_source _ p))
        (hp_cont.preimage_mem_nhds (by rw [hp_fix]; exact e.open_source.mem_nhds (mem_chart_source _ p)))
    have h3 : e.symm ⁻¹' (e.source ∩ mainShiftFun T i r ⁻¹' e.source) ∈ 𝓝 z₀ := by
      have hc : ContinuousAt e.symm z₀ := e.continuousAt_symm (e.map_source (mem_chart_source _ p))
      exact hc.preimage_mem_nhds (by rwa [hz₀])
    exact Filter.inter_mem h1 h3
  have hp_open : ∀ᶠ w in 𝓝[≠] z₀, e.symm w ∈ mainOpen T i := by
    have hmap : Tendsto e.symm (𝓝[≠] z₀) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt e.symm z₀ := e.continuousAt_symm (e.map_source (mem_chart_source _ p))
        have hct : Tendsto e.symm (𝓝 z₀) (𝓝 p) := by
          have := hc.tendsto
          rwa [hz₀] at this
        exact hct.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source (mem_chart_source _ p)))] with w hw1 hw2
        intro heq
        apply hw1
        have := congrArg e heq
        rwa [e.right_inv hw2] at this
    exact hmap.eventually hp_punct
  obtain ⟨U, hU_nhds, hU_open, hU_sub⟩ : ∃ U : Set ℂ, z₀ ∈ U ∧ IsOpen U ∧
      U ⊆ e.target ∩ e.symm ⁻¹' (e.source ∩ mainShiftFun T i r ⁻¹' e.source) ∧
      ∀ w ∈ U \ {z₀}, e.symm w ∈ mainOpen T i := by
    rw [eventually_nhdsWithin_iff] at hp_open
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp (Filter.inter_mem hU_mem hp_open)
    exact ⟨V, hV_mem, hV_open, fun w hw => (hV_sub hw).1, fun w hw => (hV_sub hw.1).2 hw.2⟩
  have hg_diffOn : DifferentiableOn ℂ g (U \ {z₀}) := by
    intro w hw
    have hopen_w : e.symm w ∈ mainOpen T i := hU_sub.2 w hw
    have hmem_t : w ∈ e.target := (hU_sub.1 hw.1).1
    have hmem_s : mainShiftFun T i r (e.symm w) ∈ e.source := (hU_sub.1 hw.1).2.2
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm w :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := 1) (x := p)).mdifferentiableOn le_rfl).mdifferentiableAt
        (e.open_target.mem_nhds hmem_t)
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainShiftFun T i r) (e.symm w) :=
      mainShiftFun_mdiff_mainOpen T i r hopen_w
    have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e (mainShiftFun T i r (e.symm w)) :=
      ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := 1) (x := p)).mdifferentiableOn le_rfl).mdifferentiableAt
        (e.open_source.mem_nhds hmem_s)
    exact (h3.comp w (h2.comp w h1)).differentiableAt.differentiableWithinAt
  have hg_diffAt : DifferentiableAt ℂ g z₀ := by
    have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU_open.mem_nhds hU_nhds)).mp
      ⟨hg_diffOn, hg_cont⟩
    exact h.differentiableAt (hU_open.mem_nhds hU_nhds)
  simpa [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend, g, e, z₀, hp_fix] using
    hg_diffAt.differentiableWithinAt

lemma mainShiftFun_mdiff (r : ℝ) : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainShiftFun T i r) := by
  intro x
  by_cases hx1 : x = T.negEnd i
  · subst hx1
    refine mainShiftFun_mdiffAt_end T i r (T.negEnd i) (mainShiftFun_negEnd T i r)
      (mainShiftFun_continuousAt_negEnd T i r) ?_
    have hne : ∀ᶠ y in 𝓝 (T.negEnd i), y ≠ T.posEnd i :=
      isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne] with y hy1 hy2
    exact (mem_mainOpen T i y).mpr ⟨hy1, hy2⟩
  · by_cases hx2 : x = T.posEnd i
    · subst hx2
      refine mainShiftFun_mdiffAt_end T i r (T.posEnd i) (mainShiftFun_posEnd T i r)
        (mainShiftFun_continuousAt_posEnd T i r) ?_
      have hne : ∀ᶠ y in 𝓝 (T.posEnd i), y ≠ T.negEnd i :=
        isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i).symm
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne] with y hy1 hy2
      exact (mem_mainOpen T i y).mpr ⟨hy2, hy1⟩
    · exact mainShiftFun_mdiff_mainOpen T i r ((mem_mainOpen T i x).mpr ⟨hx1, hx2⟩)

end MainShift

/-! ### 3. Constant-Morse main cylinder satisfies `cylinderGap` -/

section Combinatorial

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

lemma morseLine_const_of_vertex_eq {k : ℕ} (L : AN.FloerMorsePath n k) (i : Fin k)
    (hv : L.vertex i.castSucc = L.vertex i.succ) (s : ℝ) :
    L.line i s = AN.FloerSimplex.vertex (L.vertex i.castSucc) := by
  apply Subtype.ext
  funext j
  have h := floerMorsePath_between_vertices L i s j
  rw [← hv] at h
  exact le_antisymm h.2 h.1

omit [FiniteDimensional ℝ E] in
lemma mainPieceFloerEnergyOn_univ {k : ℕ} (a : FloerTrajectoryData σ γm γp k) (i : Fin k) :
    mainPieceFloerEnergyOn σ a i Set.univ =
      AN.floerEnergy σ (a.line.line i)
        (fun q : ℝ × ℝ => a.tree.mainCylinderMap a.building.map i ((q.1 : AN.AngleCircle), q.2)) := by
  unfold mainPieceFloerEnergyOn AN.floerEnergy
  congr 1

lemma cylinderGap_of_const_morse_main {k : ℕ} (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (hv : a.line.vertex i.castSucc = a.line.vertex i.succ)
    (hnc : ∃ t s₁ s₂, a.tree.mainCylinderMap a.building.map i (t, s₁) ≠
      a.tree.mainCylinderMap a.building.map i (t, s₂))
    {δ : ℝ}
    (hgap : ∀ (v : Fin (n + 1)) (γ₀ γ₁ : UncappedOrbit σ v) (u : AN.Cylinder → X),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ) →
      (∀ t s : ℝ,
        let x := u ((t : AN.AngleCircle), s)
        let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ)
        let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ)
        (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x vs +
          (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
            (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x = vt) →
      AN.TendstoLoopUniformly u γ₀.angleLoop atBot →
      AN.TendstoLoopUniformly u γ₁.angleLoop atTop →
      AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ⊤ →
      (∃ t s₁ s₂, u (t, s₁) ≠ u (t, s₂)) →
      ENNReal.ofReal δ ≤ AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2))) :
    ENNReal.ofReal δ ≤ mainPieceFloerEnergyOn σ a.toData i Set.univ := by
  let v := a.line.vertex i.castSucc
  have hline : a.line.line i = fun _ => AN.FloerSimplex.vertex v :=
    funext (morseLine_const_of_vertex_eq a.line i hv)
  let u : AN.Cylinder → X := a.tree.mainCylinderMap a.building.map i
  let F : ℂ → X := fun w => u ((w.im : AN.AngleCircle), w.re)
  have hres : IsRescaledFloerOn σ (a.line.line i) 0 1 F Set.univ :=
    main_equation a.tree a.line a.building.map a.building.map_smooth a.equation i Set.univ
  have hF_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ F := contMDiffOn_univ.mp hres.1
  let γ₀ : UncappedOrbit σ v :=
    ⟨(a.building.orbit i.castSucc).loop, (a.building.orbit i.castSucc).smooth,
     (a.building.orbit i.castSucc).ode⟩
  let o₁ : σ.Orbit v := cast (congrArg σ.Orbit hv.symm) (a.building.orbit i.succ)
  let γ₁ : UncappedOrbit σ v := ⟨o₁.loop, o₁.smooth, o₁.ode⟩
  have hγ₁_loop : γ₁.angleLoop = (a.building.orbit i.succ).angleLoop := by
    have : ∀ (v₁ v₂ : Fin (n + 1)) (h : v₁ = v₂) (o : σ.Orbit v₂),
        (cast (congrArg σ.Orbit h.symm) o).angleLoop = o.angleLoop := by
      rintro v₁ _ rfl o; rfl
    exact this v (a.line.vertex i.succ) hv (a.building.orbit i.succ)
  have hsmooth_ofC : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ) := by
    intro z hz
    have hz' : z ≠ 0 := hz
    obtain ⟨p, hp⟩ := AN.Cylinder.exists_coord_eq hz'
    let w : ℂ := (p.2 : ℂ) + (Quotient.out p.1 : ℝ) * Complex.I
    have hw_exp : Complex.exp w = z := by
      rw [← hp]
      have hq : ((Quotient.out p.1 : ℝ) : AN.AngleCircle) = p.1 := Quotient.out_eq p.1
      have h1 := AN.Cylinder.coord_mk (Quotient.out p.1) p.2
      rw [hq] at h1
      exact h1.symm
    let g : ℂ → ℂ := fun z' => w + Complex.log (z' * z⁻¹)
    have h1_slit : z * z⁻¹ ∈ Complex.slitPlane := by
      rw [mul_inv_cancel₀ hz']
      exact Or.inl zero_lt_one
    have hg_diff : ContDiffAt ℝ ∞ g z := by
      have hlog_diffOn : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
        fun u hu => (Complex.hasDerivAt_log hu).differentiableAt.differentiableWithinAt
      have hlog : ContDiffAt ℂ ∞ Complex.log (z * z⁻¹) :=
        (hlog_diffOn.analyticAt (Complex.isOpen_slitPlane.mem_nhds h1_slit)).contDiffAt
      have hmul : ContDiffAt ℂ ∞ (fun z' : ℂ => z' * z⁻¹) z :=
        contDiffAt_id.mul contDiffAt_const
      exact (contDiffAt_const.add (hlog.comp z hmul)).restrict_scalars ℝ
    have hg_mdiff : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z := hg_diff.contMDiffAt
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (F ∘ g) z := (hF_smooth (g z)).comp z hg_mdiff
    have hev : (fun z' : ℂ => u (AN.Cylinder.ofC z')) =ᶠ[𝓝 z] F ∘ g := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz'] with z' hz''
      have hmul_ne : z' * z⁻¹ ≠ 0 := mul_ne_zero hz'' (inv_ne_zero hz')
      have hexp_g : Complex.exp (g z') = z' := by
        simp only [g, Complex.exp_add, hw_exp, Complex.exp_log hmul_ne]
        exact mul_div_cancel₀ z' hz'
      have hofC : AN.Cylinder.ofC z' = (((g z').im : AN.AngleCircle), (g z').re) := by
        have hc : (AN.Cylinder.coord (((g z').im : AN.AngleCircle), (g z').re)) = Complex.exp (g z') := by
          rw [AN.Cylinder.coord_mk, Complex.re_add_im]
        calc AN.Cylinder.ofC z' = AN.Cylinder.ofC (Complex.exp (g z')) := by rw [hexp_g]
          _ = AN.Cylinder.ofC (AN.Cylinder.coord (((g z').im : AN.AngleCircle), (g z').re)) := by rw [hc]
          _ = (((g z').im : AN.AngleCircle), (g z').re) := AN.Cylinder.ofC_coord _
      simp only [Function.comp_apply, F, hofC]
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hpde : ∀ t s : ℝ,
      let x := u ((t : AN.AngleCircle), s)
      let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ)
      let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ)
      (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x vs +
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x = vt := by
    intro t s
    let w : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hw_re : w.re = s := by simp [w]
    have hw_im : w.im = t := by simp [w]
    have hF_eq := hres.2 w trivial
    rw [hw_re, hw_im, hline, zero_add, one_mul] at hF_eq
    have hs_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (1 : ℂ) := by
      let φ : ℝ → ℂ := fun s' => (s' : ℂ) + (t : ℂ) * Complex.I
      have hφ : (fun s' : ℝ => u ((t : AN.AngleCircle), s')) = F ∘ φ := by
        funext s'; simp [F, φ]
      have hφ_deriv : HasDerivAt φ (1 : ℂ) s := by
        simpa [φ] using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
      have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) φ s :=
        hφ_deriv.differentiableAt.mdifferentiableAt
      have hF_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (φ s) :=
        (hF_smooth (φ s)).mdifferentiableAt (by simp)
      rw [hφ, mfderiv_comp s hF_mdiff hφ_mdiff]
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) φ s (1 : ℝ)) = _
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) φ s (1 : ℝ) = (1 : ℂ) := by
        rw [mfderiv_eq_fderiv, hφ_deriv.hasFDerivAt.fderiv]
        exact one_smul ℝ (1 : ℂ)
      rw [h1]
    have ht_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w Complex.I := by
      let ψ : ℝ → ℂ := fun t' => (s : ℂ) + (t' : ℂ) * Complex.I
      have hψ : (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) = F ∘ ψ := by
        funext t'; simp [F, ψ]
      have hψ_deriv : HasDerivAt ψ Complex.I t := by
        have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) (1 * Complex.I) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        simpa [ψ, one_mul] using h1.const_add (s : ℂ)
      have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ψ t :=
        hψ_deriv.differentiableAt.mdifferentiableAt
      have hF_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (ψ t) :=
        (hF_smooth (ψ t)).mdifferentiableAt (by simp)
      rw [hψ, mfderiv_comp t hF_mdiff hψ_mdiff]
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ψ t (1 : ℝ)) = _
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ψ t (1 : ℝ) = Complex.I := by
        rw [mfderiv_eq_fderiv, hψ_deriv.hasFDerivAt.fderiv]
        exact one_smul ℝ Complex.I
      rw [h1]
    have hFw : F w = u ((t : AN.AngleCircle), s) := by simp [F, hw_re, hw_im]
    dsimp only
    rw [hs_eq, ht_eq]
    rw [hFw] at hF_eq
    exact hF_eq
  rw [mainPieceFloerEnergyOn_univ]
  change ENNReal.ofReal δ ≤ AN.floerEnergy σ (a.line.line i) (fun q => u ((q.1 : AN.AngleCircle), q.2))
  rw [hline]
  refine hgap v γ₀ γ₁ u hsmooth_ofC hpde (a.building.asymptotic_neg i) ?_ ?_ hnc
  · rw [hγ₁_loop]; exact a.building.asymptotic_pos i
  · have hf := a.building.finite_energy i; rwa [hline] at hf

/-! ### 4. Stability implications for constant bubbles and trivial main pieces -/

lemma bubble_deg_ge_three_of_const {k : ℕ} (a : FloerTrajectory σ γm γp k)
    (hstab : a.IsStable) (c : a.tree.Branch) (hc : c ≠ a.tree.main (a.tree.pieceOf c))
    (hconst : ∀ x y : AN.RiemannSphere,
      a.building.map (a.tree.pieceOf c) c x = a.building.map (a.tree.pieceOf c) c y) :
    3 ≤ (Finset.univ.filter (fun p : Fin a.tree.nBubble × Fin 2 =>
      (a.tree.bubbleNode p.1 p.2).1 = c)).card := by
  by_contra hlt
  push_neg at hlt
  let S : Finset (Fin a.tree.nBubble × Fin 2) :=
    Finset.univ.filter (fun p => (a.tree.bubbleNode p.1 p.2).1 = c)
  let pts : Finset AN.RiemannSphere := S.image (fun p => (a.tree.bubbleNode p.1 p.2).2)
  have hpts_card : pts.card ≤ 2 := (Finset.card_image_le).trans (Nat.lt_succ_iff.mp hlt)
  obtain ⟨p₁, p₂, hcov⟩ : ∃ p₁ p₂ : AN.RiemannSphere, ∀ x ∈ pts, x = p₁ ∨ x = p₂ := by
    have hcases : pts.card = 0 ∨ pts.card = 1 ∨ pts.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero] at h0
      exact ⟨OnePoint.infty, OnePoint.infty, by simp [h0]⟩
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      exact ⟨x, x, by simp [hx]⟩
    · obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp h2
      exact ⟨x, y, by simp [hxy]⟩
  obtain ⟨φ, hφ_fix, hφ_inj⟩ := exists_inf_aut_fixing_two p₁ p₂
  have hc_ne_main : ∀ j : Fin k, a.tree.main j ≠ c := by
    intro j h
    apply hc
    have hj : a.tree.pieceOf c = j := by rw [← h, a.tree.main_piece]
    rw [hj, h]
  let mkAut : ℕ → FloerTrajectory.Aut a := fun m =>
    { branch := Equiv.refl _
      mob := fun b => if b = c then (φ m).toEquiv else Equiv.refl _
      shift := fun _ => 0
      piece_eq := fun _ => rfl
      main_eq := fun _ => rfl
      mob_holomorphic := fun b => by
        dsimp only; split_ifs
        · exact (φ m).contMDiff_toFun.mdifferentiable (by simp)
        · exact mdifferentiable_id
      mob_symm_holomorphic := fun b => by
        dsimp only; split_ifs
        · exact (φ m).contMDiff_invFun.mdifferentiable (by simp)
        · exact mdifferentiable_id
      negEnd_eq := fun j => by
        dsimp only; rw [if_neg (hc_ne_main j)]; rfl
      posEnd_eq := fun j => by
        dsimp only; rw [if_neg (hc_ne_main j)]; rfl
      glue := fun x y hxy => by
        have key : ∀ x y : a.tree.Preimage, a.tree.GlueRel x y →
            a.tree.GlueRel (preimageMap (Equiv.refl _)
              (fun b => if b = c then (φ m).toEquiv else Equiv.refl _) x)
              (preimageMap (Equiv.refl _)
              (fun b => if b = c then (φ m).toEquiv else Equiv.refl _) y) := by
          intro x y hxy
          have hfix_node : ∀ (nd : Fin a.tree.nBubble) (s : Fin 2),
              preimageMap (Equiv.refl _) (fun b => if b = c then (φ m).toEquiv else Equiv.refl _)
                (a.tree.bubbleNode nd s) = a.tree.bubbleNode nd s := by
            intro nd s
            unfold preimageMap
            refine Prod.ext rfl ?_
            dsimp only [Equiv.refl_apply]
            split_ifs with hb
            · have hmem : (a.tree.bubbleNode nd s).2 ∈ pts :=
                Finset.mem_image.mpr ⟨(nd, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
              rcases hcov _ hmem with h1 | h2
              · rw [h1]; exact (hφ_fix m).1
              · rw [h2]; exact (hφ_fix m).2
            · rfl
          rcases hxy with ⟨nd, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
          · rw [hfix_node nd 0, hfix_node nd 1]; exact Or.inl ⟨nd, rfl, rfl⟩
          · refine Or.inr ⟨j, hj, ?_, ?_⟩
            · unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [AN.FloerCylinderTree.posPoint, Equiv.refl_apply]
              rw [if_neg (hc_ne_main j)]; rfl
            · unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [AN.FloerCylinderTree.negPoint, Equiv.refl_apply]
              rw [if_neg (hc_ne_main ⟨j.val + 1, hj⟩)]; rfl
        first
        | exact key x y hxy
        | exact Or.imp (key x y) (key y x) hxy
      glue_symm := fun x y hxy => by
        have key : ∀ x y : a.tree.Preimage,
            a.tree.GlueRel (preimageMap (Equiv.refl _)
              (fun b => if b = c then (φ m).toEquiv else Equiv.refl _) x)
              (preimageMap (Equiv.refl _)
              (fun b => if b = c then (φ m).toEquiv else Equiv.refl _) y) →
            a.tree.GlueRel x y := by
          intro x y hxy
          have hmob_inj : ∀ b, Function.Injective (fun z => (if b = c then (φ m).toEquiv else Equiv.refl _) z) := by
            intro b; split_ifs
            · exact (φ m).toEquiv.injective
            · exact (Equiv.refl _).injective
          have hfix_node : ∀ (nd : Fin a.tree.nBubble) (s : Fin 2),
              preimageMap (Equiv.refl _) (fun b => if b = c then (φ m).toEquiv else Equiv.refl _)
                (a.tree.bubbleNode nd s) = a.tree.bubbleNode nd s := by
            intro nd s
            unfold preimageMap
            refine Prod.ext rfl ?_
            dsimp only [Equiv.refl_apply]
            split_ifs with hb
            · have hmem : (a.tree.bubbleNode nd s).2 ∈ pts :=
                Finset.mem_image.mpr ⟨(nd, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
              rcases hcov _ hmem with h1 | h2
              · rw [h1]; exact (hφ_fix m).1
              · rw [h2]; exact (hφ_fix m).2
            · rfl
          have hpre_inj : Function.Injective (preimageMap (Equiv.refl _)
              (fun b => if b = c then (φ m).toEquiv else Equiv.refl _)) := by
            intro u v huv
            dsimp only [preimageMap, Equiv.refl_apply] at huv
            have h1 : u.1 = v.1 := (Prod.mk.inj huv).1
            have h2 := (Prod.mk.inj huv).2
            apply Prod.ext h1
            cases u; cases v; dsimp only at h1 h2; subst h1
            exact hmob_inj _ h2
          rcases hxy with ⟨nd, hx, hy⟩ | ⟨j, hj, hx, hy⟩
          · exact Or.inl ⟨nd, hpre_inj (hx.trans (hfix_node nd 0).symm),
              hpre_inj (hy.trans (hfix_node nd 1).symm)⟩
          · have hpos : preimageMap (Equiv.refl _)
                (fun b => if b = c then (φ m).toEquiv else Equiv.refl _) (a.tree.posPoint j) =
                a.tree.posPoint j := by
              unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [AN.FloerCylinderTree.posPoint, Equiv.refl_apply]
              rw [if_neg (hc_ne_main j)]; rfl
            have hneg : preimageMap (Equiv.refl _)
                (fun b => if b = c then (φ m).toEquiv else Equiv.refl _) (a.tree.negPoint ⟨j.val + 1, hj⟩) =
                a.tree.negPoint ⟨j.val + 1, hj⟩ := by
              unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [AN.FloerCylinderTree.negPoint, Equiv.refl_apply]
              rw [if_neg (hc_ne_main ⟨j.val + 1, hj⟩)]; rfl
            exact Or.inr ⟨j, hj, hpre_inj (hx.trans hpos.symm), hpre_inj (hy.trans hneg.symm)⟩
        first
        | exact key x y hxy
        | exact Or.imp (key x y) (key y x) hxy
      cylinder_eq := fun i b hb x _ => by
        dsimp only [Equiv.refl_apply]
        rw [add_zero]
        split_ifs with hbc
        · subst hbc
          have hci : b ≠ a.tree.main i := by rwa [← hb]
          change a.tree.cylinder i b ((φ m) x) = _
          rw [bubble_coord a.tree i b hb hci ((φ m) x) x]
        · rfl
      line_rel := fun _ _ => by simp
      vertex_rel := fun _ => rfl
      map_eq := fun i b hb x _ => by
        dsimp only [Equiv.refl_apply]
        split_ifs with hbc
        · subst hbc; subst hb
          exact hconst ((φ m) x) x
        · rfl
      orbit_rel := fun _ => HEq.rfl }
  have hmk_inj : Function.Injective mkAut := by
    intro m₁ m₂ h
    apply hφ_inj
    funext x
    have hmob := congrFun (congrArg (fun (e : FloerTrajectory.Aut a) => (e.mob c : AN.RiemannSphere → AN.RiemannSphere)) h) x
    simpa [mkAut] using hmob
  haveI : Finite (FloerTrajectory.Aut a) := hstab
  haveI : Finite ℕ := Finite.of_injective mkAut hmk_inj
  exact not_finite ℕ

lemma exists_bubble_node_of_const_main {k : ℕ} (a : FloerTrajectory σ γm γp k)
    (hstab : a.IsStable) (i : Fin k)
    (hv : a.line.vertex i.castSucc = a.line.vertex i.succ)
    (hconst_s : ∀ t s₁ s₂, a.tree.mainCylinderMap a.building.map i (t, s₁) =
      a.tree.mainCylinderMap a.building.map i (t, s₂)) :
    ∃ nd : Fin a.tree.nBubble, a.tree.pieceOf (a.tree.bubbleNode nd 0).1 = i := by
  by_contra hnobub
  push_neg at hnobub
  have hline : ∀ s, a.line.line i s = AN.FloerSimplex.vertex (a.line.vertex i.castSucc) :=
    morseLine_const_of_vertex_eq a.line i hv
  have hno_bub_branch : ∀ c : a.tree.Branch, a.tree.pieceOf c = i → c = a.tree.main i := by
    intro c hc
    have hcard := a.tree.piece_card i
    have hzero : (Finset.univ.filter fun nd : Fin a.tree.nBubble =>
        a.tree.pieceOf (a.tree.bubbleNode nd 0).1 = i).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro nd _; exact hnobub nd
    rw [hzero, zero_add] at hcard
    have hcard1 : (Finset.univ.filter fun b : a.tree.Branch => a.tree.pieceOf b = i).card = 1 :=
      hcard.symm
    obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hcard1
    have hc_mem : c ∈ Finset.univ.filter (fun b : a.tree.Branch => a.tree.pieceOf b = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have hm_mem : a.tree.main i ∈ Finset.univ.filter (fun b : a.tree.Branch => a.tree.pieceOf b = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.tree.main_piece i⟩
    rw [hb₀, Finset.mem_singleton] at hc_mem hm_mem
    exact hc_mem.trans hm_mem.symm
  have hnd_ne : ∀ (nd : Fin a.tree.nBubble) (s : Fin 2), (a.tree.bubbleNode nd s).1 ≠ a.tree.main i := by
    intro nd s h
    have hp : a.tree.pieceOf (a.tree.bubbleNode nd s).1 = i := by rw [h, a.tree.main_piece]
    fin_cases s
    · exact hnobub nd hp
    · change a.tree.pieceOf (a.tree.bubbleNode nd 1).1 = i at hp
      rw [← a.tree.bubbleNode_piece nd] at hp
      exact hnobub nd hp
  let mkAut : ℝ → FloerTrajectory.Aut a := fun r =>
    { branch := Equiv.refl _
      mob := fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _
      shift := fun j => if j = i then r else 0
      piece_eq := fun _ => rfl
      main_eq := fun _ => rfl
      mob_holomorphic := fun b => by
        dsimp only; split_ifs
        · exact mainShiftFun_mdiff a.tree i r
        · exact mdifferentiable_id
      mob_symm_holomorphic := fun b => by
        dsimp only; split_ifs
        · exact mainShiftFun_mdiff a.tree i (-r)
        · exact mdifferentiable_id
      negEnd_eq := fun j => by
        dsimp only; split_ifs with hj
        · rw [a.tree.main_injective hj]
          exact mainShiftFun_negEnd a.tree i r
        · rfl
      posEnd_eq := fun j => by
        dsimp only; split_ifs with hj
        · rw [a.tree.main_injective hj]
          exact mainShiftFun_posEnd a.tree i r
        · rfl
      glue := fun x y hxy => by
        have key : ∀ x y : a.tree.Preimage, a.tree.GlueRel x y →
            a.tree.GlueRel (preimageMap (Equiv.refl _)
              (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _) x)
              (preimageMap (Equiv.refl _)
              (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _) y) := by
          intro x y hxy
          rcases hxy with ⟨nd, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
          · refine Or.inl ⟨nd, ?_, ?_⟩
            · unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [Equiv.refl_apply]
              rw [if_neg (hnd_ne nd 0)]; rfl
            · unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [Equiv.refl_apply]
              rw [if_neg (hnd_ne nd 1)]; rfl
          · refine Or.inr ⟨j, hj, ?_, ?_⟩
            · unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [AN.FloerCylinderTree.posPoint, Equiv.refl_apply]
              split_ifs with hji
              · rw [a.tree.main_injective hji]
                exact mainShiftFun_posEnd a.tree i r
              · rfl
            · unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [AN.FloerCylinderTree.negPoint, Equiv.refl_apply]
              split_ifs with hji
              · rw [a.tree.main_injective hji]
                exact mainShiftFun_negEnd a.tree i r
              · rfl
        first
        | exact key x y hxy
        | exact Or.imp (key x y) (key y x) hxy
      glue_symm := fun x y hxy => by
        have key : ∀ x y : a.tree.Preimage,
            a.tree.GlueRel (preimageMap (Equiv.refl _)
              (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _) x)
              (preimageMap (Equiv.refl _)
              (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _) y) →
            a.tree.GlueRel x y := by
          intro x y hxy
          have hmob_inj : ∀ b, Function.Injective (fun z =>
              (if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _) z) := by
            intro b; split_ifs
            · exact (mainShiftEquiv a.tree i r).injective
            · exact (Equiv.refl _).injective
          have hpre_inj : Function.Injective (preimageMap (Equiv.refl _)
              (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _)) := by
            intro u v huv
            dsimp only [preimageMap, Equiv.refl_apply] at huv
            have h1 : u.1 = v.1 := (Prod.mk.inj huv).1
            have h2 := (Prod.mk.inj huv).2
            apply Prod.ext h1
            cases u; cases v; dsimp only at h1 h2; subst h1
            exact hmob_inj _ h2
          rcases hxy with ⟨nd, hx, hy⟩ | ⟨j, hj, hx, hy⟩
          · have h0 : preimageMap (Equiv.refl _)
                (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _)
                (a.tree.bubbleNode nd 0) = a.tree.bubbleNode nd 0 := by
              unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [Equiv.refl_apply]
              rw [if_neg (hnd_ne nd 0)]; rfl
            have h1 : preimageMap (Equiv.refl _)
                (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _)
                (a.tree.bubbleNode nd 1) = a.tree.bubbleNode nd 1 := by
              unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [Equiv.refl_apply]
              rw [if_neg (hnd_ne nd 1)]; rfl
            exact Or.inl ⟨nd, hpre_inj (hx.trans h0.symm), hpre_inj (hy.trans h1.symm)⟩
          · have hpos : preimageMap (Equiv.refl _)
                (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _)
                (a.tree.posPoint j) = a.tree.posPoint j := by
              unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [AN.FloerCylinderTree.posPoint, Equiv.refl_apply]
              split_ifs with hji
              · rw [a.tree.main_injective hji]
                exact mainShiftFun_posEnd a.tree i r
              · rfl
            have hneg : preimageMap (Equiv.refl _)
                (fun b => if b = a.tree.main i then mainShiftEquiv a.tree i r else Equiv.refl _)
                (a.tree.negPoint ⟨j.val + 1, hj⟩) = a.tree.negPoint ⟨j.val + 1, hj⟩ := by
              unfold preimageMap; refine Prod.ext rfl ?_
              dsimp only [AN.FloerCylinderTree.negPoint, Equiv.refl_apply]
              split_ifs with hji
              · rw [a.tree.main_injective hji]
                exact mainShiftFun_negEnd a.tree i r
              · rfl
            exact Or.inr ⟨j, hj, hpre_inj (hx.trans hpos.symm), hpre_inj (hy.trans hneg.symm)⟩
        first
        | exact key x y hxy
        | exact Or.imp (key x y) (key y x) hxy
      cylinder_eq := fun j b hb x hx => by
        dsimp only [Equiv.refl_apply]
        by_cases hji : j = i
        · subst hji
          have hbm : b = a.tree.main j := hno_bub_branch b hb
          subst hbm
          rw [if_pos rfl, if_pos rfl]
          have hx' : x ≠ a.tree.negEnd j ∧ x ≠ a.tree.posEnd j := by
            rw [AN.cylinderDomain, if_pos rfl] at hx
            exact ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
          exact mainShiftFun_cylinder a.tree j r hx'
        · have hbm : b ≠ a.tree.main i := fun h => hji (by rw [← hb, h, a.tree.main_piece])
          rw [if_neg hbm, if_neg hji, add_zero]; rfl
      line_rel := fun j s => by
        dsimp only
        split_ifs with hji
        · subst hji; rw [hline s, hline (s + r)]
        · rw [add_zero]
      vertex_rel := fun _ => rfl
      map_eq := fun j b hb x hx => by
        dsimp only [Equiv.refl_apply]
        by_cases hji : j = i
        · subst hji
          have hbm : b = a.tree.main j := hno_bub_branch b hb
          subst hbm
          rw [if_pos rfl]
          have hx' : x ≠ a.tree.negEnd j ∧ x ≠ a.tree.posEnd j := by
            rw [AN.cylinderDomain, if_pos rfl] at hx
            exact ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
          have hxm := mainShiftFun_mem_mainOpen a.tree j r hx'
          have hcyl := mainShiftFun_cylinder a.tree j r hx'
          have hleft : a.building.map j (a.tree.main j) (mainShiftFun a.tree j r x) =
              a.tree.mainCylinderMap a.building.map j (a.tree.cylinder j (a.tree.main j) (mainShiftFun a.tree j r x)) := by
            unfold AN.FloerCylinderTree.mainCylinderMap
            congr 1
            exact (congrArg Subtype.val ((a.tree.mainEquiv j).symm_apply_apply ⟨mainShiftFun a.tree j r x, hxm⟩)).symm
          have hright : a.building.map j (a.tree.main j) x =
              a.tree.mainCylinderMap a.building.map j (a.tree.cylinder j (a.tree.main j) x) := by
            unfold AN.FloerCylinderTree.mainCylinderMap
            congr 1
            exact (congrArg Subtype.val ((a.tree.mainEquiv j).symm_apply_apply ⟨x, hx'⟩)).symm
          change a.building.map j (a.tree.main j) (mainShiftFun a.tree j r x) = _
          rw [hleft, hright, hcyl]
          exact hconst_s (a.tree.cylinder j (a.tree.main j) x).1
            ((a.tree.cylinder j (a.tree.main j) x).2 + r) (a.tree.cylinder j (a.tree.main j) x).2
        · have hbm : b ≠ a.tree.main i := fun h => hji (by rw [← hb, h, a.tree.main_piece])
          rw [if_neg hbm]; rfl
      orbit_rel := fun _ => HEq.rfl }
  have hmk_inj : Function.Injective mkAut := by
    intro r₁ r₂ h
    have hs := congrArg (fun (e : FloerTrajectory.Aut a) => e.shift i) h
    simpa [mkAut] using hs
  haveI : Finite (FloerTrajectory.Aut a) := hstab
  haveI : Finite ℝ := Finite.of_injective mkAut hmk_inj
  exact not_finite ℝ

/-! ### 5. Degree counting and `combinatorialBound` -/

lemma bubble_deg_ge_one {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k)
    (c : T.Branch) (hc_piece : T.pieceOf c = i) (hc_ne : c ≠ T.main i) :
    1 ≤ (Finset.univ.filter (fun p : Fin T.nBubble × Fin 2 => (T.bubbleNode p.1 p.2).1 = c)).card := by
  have hconn := T.piece_connected i
  have hreach := hconn ⟨c, hc_piece⟩ ⟨T.main i, T.main_piece i⟩
  obtain ⟨w⟩ := hreach
  cases w with
  | nil => exact absurd rfl hc_ne
  | cons hadj _ =>
    rcases hadj with ⟨_, ⟨nd, h0, h1⟩ | ⟨nd, h0, h1⟩⟩
    · exact Finset.card_pos.mpr ⟨(nd, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    · exact Finset.card_pos.mpr ⟨(nd, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩

lemma card_le_floor_of_ennreal_bound {α : Type*} (S : Finset α) (f : α → ℝ≥0∞)
    {δ : ℝ} (hδ : 0 < δ) {Emax : ℝ≥0}
    (hlow : ∀ x ∈ S, ENNReal.ofReal δ ≤ f x)
    (hsum : ∑ x ∈ S, f x ≤ (Emax : ℝ≥0∞)) :
    S.card ≤ Nat.floor ((Emax : ℝ) / δ) := by
  have h1 : (S.card : ℝ≥0∞) * ENNReal.ofReal δ ≤ (Emax : ℝ≥0∞) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal δ
        = ∑ _x ∈ S, ENNReal.ofReal δ := by simp
      _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum hlow
      _ ≤ (Emax : ℝ≥0∞) := hsum
  have h2 : ENNReal.ofReal ((S.card : ℝ) * δ) ≤ ENNReal.ofReal (Emax : ℝ) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
    exact h1
  have h3 : (S.card : ℝ) * δ ≤ (Emax : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg Emax)).mp h2
  exact Nat.le_floor ((le_div_iff₀ hδ).mpr h3)

lemma morse_strict_count_le {k : ℕ} (L : AN.FloerMorsePath n k) :
    (Finset.univ.filter (fun i : Fin k => L.vertex i.castSucc < L.vertex i.succ)).card ≤ n := by
  have hstep : ∀ i : Fin k,
      (if L.vertex i.castSucc < L.vertex i.succ then 1 else 0) ≤
        (L.vertex i.succ).val - (L.vertex i.castSucc).val := by
    intro i
    split_ifs with h
    · have : (L.vertex i.castSucc).val < (L.vertex i.succ).val := h
      omega
    · exact Nat.zero_le _
  have hsum : (Finset.univ.filter (fun i : Fin k => L.vertex i.castSucc < L.vertex i.succ)).card ≤
      ∑ i : Fin k, ((L.vertex i.succ).val - (L.vertex i.castSucc).val) := by
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun i _ => hstep i
  have hteles : ∑ i : Fin k, ((L.vertex i.succ).val - (L.vertex i.castSucc).val) =
      (L.vertex (Fin.last k)).val - (L.vertex 0).val := by
    have haux : ∀ m : ℕ, ∀ (v : Fin (m + 1) → ℕ), Monotone v →
        ∑ i : Fin m, (v i.succ - v i.castSucc) = v (Fin.last m) - v 0 := by
      intro m
      induction m with
      | zero => intro v _; simp
      | succ m ih =>
        intro v hv
        rw [Fin.sum_univ_castSucc]
        have h1 := ih (fun j => v j.castSucc) (fun a b hab => hv hab)
        dsimp only at h1
        rw [Fin.castSucc_zero] at h1
        have hle1 : v 0 ≤ v (Fin.last m).castSucc := hv (Fin.zero_le _)
        have hle2 : v (Fin.last m).castSucc ≤ v (Fin.last (m + 1)) := hv (Fin.le_last _)
        change (∑ i : Fin m, (v i.succ.castSucc - v i.castSucc.castSucc)) +
            (v (Fin.last (m + 1)) - v (Fin.last m).castSucc) = v (Fin.last (m + 1)) - v 0
        rw [h1]
        omega
    exact haux k (fun j => (L.vertex j).val) (fun a b hab => L.ordered hab)
  rw [hteles, L.last, L.first] at hsum
  simpa using hsum

private noncomputable def cfilter {α : Type*} (s : Finset α) (p : α → Prop) : Finset α :=
  @Finset.filter α p (fun _ => Classical.propDecidable _) s

private lemma mem_cfilter {α : Type*} {s : Finset α} {p : α → Prop} {a : α} :
    a ∈ cfilter s p ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (fun _ => Classical.propDecidable _) s a

private lemma cfilter_subset {α : Type*} (s : Finset α) (p : α → Prop) :
    cfilter s p ⊆ s :=
  @Finset.filter_subset α p (fun _ => Classical.propDecidable _) s

theorem combinatorialBound_of_energy_gaps
    (hE : ∃ Emax : ℝ≥0, ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k),
      floerTotalEnergy σ a.toData ≤ Emax)
    (hBub : ∃ δ : ℝ, 0 < δ ∧ ∀ (p : AN.FloerSimplex n) (u : AN.RiemannSphere → X),
      GW.IsHolomorphicOnNormalization (tameJAt σ p) AN.riemannSphereSurface id u →
      (∃ x y : AN.RiemannSphere, u x ≠ u y) →
      ENNReal.ofReal δ ≤ GW.surfaceEnergy (tameJAt σ p) AN.riemannSphereSurface u Set.univ)
    (hCyl : ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Fin (n + 1)) (γ₀ γ₁ : UncappedOrbit σ v)
      (u : AN.Cylinder → X),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ) →
      (∀ t s : ℝ,
        let x := u ((t : AN.AngleCircle), s)
        let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ)
        let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ)
        (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x vs +
          (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
            (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x = vt) →
      AN.TendstoLoopUniformly u γ₀.angleLoop atBot →
      AN.TendstoLoopUniformly u γ₁.angleLoop atTop →
      AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ⊤ →
      (∃ t s₁ s₂, u (t, s₁) ≠ u (t, s₂)) →
      ENNReal.ofReal δ ≤ AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2))) :
    ∃ Kmax Bmax : ℕ, ∀ (a : StableTrajectory σ γm γp),
      a.1.1 ≤ Kmax ∧ a.1.2.tree.nBranch ≤ Bmax := by
  obtain ⟨Emax, hEmax⟩ := hE
  obtain ⟨δb, hδb_pos, hδb⟩ := hBub
  obtain ⟨δc, hδc_pos, hδc⟩ := hCyl
  let Nb := Nat.floor ((Emax : ℝ) / δb)
  let Nc := Nat.floor ((Emax : ℝ) / δc)
  refine ⟨n + Nc + Nb, (n + Nc + Nb) + 2 * Nb, ?_⟩
  rintro ⟨⟨k, t⟩, hstab⟩
  dsimp only
  let B_all := Finset.univ.filter (fun c : t.tree.Branch => c ≠ t.tree.main (t.tree.pieceOf c))
  let B_nc := cfilter B_all (fun c => ∃ x y, t.building.map (t.tree.pieceOf c) c x ≠
    t.building.map (t.tree.pieceOf c) c y)
  have hBnc_card : B_nc.card ≤ Nb := by
    refine card_le_floor_of_ennreal_bound B_nc (fun c => bubbleBranchEnergyOn σ t.toData c Set.univ)
      hδb_pos ?_ ?_
    · intro c hc
      have hmem := mem_cfilter.mp hc
      have hne := (Finset.mem_filter.mp hmem.1).2
      exact hδb _ _ (bubble_hol t c hne) hmem.2
    · calc ∑ c ∈ B_nc, bubbleBranchEnergyOn σ t.toData c Set.univ
          ≤ ∑ c ∈ B_all, bubbleBranchEnergyOn σ t.toData c Set.univ :=
            Finset.sum_le_sum_of_subset (cfilter_subset _ _)
        _ ≤ floerTotalEnergy σ t.toData := le_add_self
        _ ≤ Emax := hEmax k t
  let P_cyl := cfilter (Finset.univ : Finset (Fin k)) (fun i : Fin k =>
    t.line.vertex i.castSucc = t.line.vertex i.succ ∧
    ∃ tr s₁ s₂, t.tree.mainCylinderMap t.building.map i (tr, s₁) ≠
      t.tree.mainCylinderMap t.building.map i (tr, s₂))
  have hPcyl_card : P_cyl.card ≤ Nc := by
    refine card_le_floor_of_ennreal_bound P_cyl (fun i => mainPieceFloerEnergyOn σ t.toData i Set.univ)
      hδc_pos ?_ ?_
    · intro i hi
      have hmem := (mem_cfilter.mp hi).2
      exact cylinderGap_of_const_morse_main t i hmem.1 hmem.2 hδc
    · calc ∑ i ∈ P_cyl, mainPieceFloerEnergyOn σ t.toData i Set.univ
          ≤ ∑ i : Fin k, mainPieceFloerEnergyOn σ t.toData i Set.univ :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ ≤ floerTotalEnergy σ t.toData := le_self_add
        _ ≤ Emax := hEmax k t
  let P_morse := Finset.univ.filter (fun i : Fin k => t.line.vertex i.castSucc < t.line.vertex i.succ)
  have hPmorse_card : P_morse.card ≤ n := morse_strict_count_le t.line
  let B_i (i : Fin k) := Finset.univ.filter (fun c : t.tree.Branch =>
    t.tree.pieceOf c = i ∧ c ≠ t.tree.main i)
  let B_i_nc (i : Fin k) := cfilter (B_i i) (fun c => ∃ x y, t.building.map i c x ≠ t.building.map i c y)
  let B_i_c (i : Fin k) := cfilter (B_i i) (fun c => ∀ x y, t.building.map i c x = t.building.map i c y)
  let N_i (i : Fin k) := Finset.univ.filter (fun nd : Fin t.tree.nBubble =>
    t.tree.pieceOf (t.tree.bubbleNode nd 0).1 = i)
  have hpiece_count : ∀ i : Fin k, (B_i_c i).card ≤ (B_i_nc i).card ∧
      (B_i i).card = (B_i_nc i).card + (B_i_c i).card ∧
      (N_i i).card = (B_i i).card := by
    intro i
    let C_i := Finset.univ.filter (fun c : t.tree.Branch => t.tree.pieceOf c = i)
    have hCi_eq : C_i = insert (t.tree.main i) (B_i i) := by
      ext c; simp only [C_i, B_i, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases hm : c = t.tree.main i; exact Or.inl hm; exact Or.inr ⟨h, hm⟩
      · rintro (rfl | ⟨h, _⟩); exact t.tree.main_piece i; exact h
    have hmain_not_mem : t.tree.main i ∉ B_i i := by simp [B_i]
    have hCi_card : C_i.card = (B_i i).card + 1 := by
      rw [hCi_eq, Finset.card_insert_of_not_mem hmain_not_mem]
    have hNi_card : (N_i i).card = (B_i i).card := by
      have := t.tree.piece_card i
      change (N_i i).card + 1 = C_i.card at this
      omega
    have hBi_split : (B_i i).card = (B_i_nc i).card + (B_i_c i).card := by
      have hdisj : Disjoint (B_i_nc i) (B_i_c i) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        obtain ⟨x, y, hne⟩ := (mem_cfilter.mp h1).2
        exact hne ((mem_cfilter.mp h2).2 x y)
      have hunion : B_i i = B_i_nc i ∪ B_i_c i := by
        ext c; simp only [B_i_nc, B_i_c, Finset.mem_union, mem_cfilter]
        constructor
        · intro hc
          rcases Classical.em (∀ x y, t.building.map i c x = t.building.map i c y) with h | h
          · exact Or.inr ⟨hc, h⟩
          · push_neg at h; exact Or.inl ⟨hc, h⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    let deg (c : t.tree.Branch) := (Finset.univ.filter (fun p : Fin t.tree.nBubble × Fin 2 =>
      (t.tree.bubbleNode p.1 p.2).1 = c)).card
    have hdeg_sum : ∑ c ∈ C_i, deg c = 2 * (N_i i).card := by
      have hmaps : ∀ p ∈ N_i i ×ˢ (Finset.univ : Finset (Fin 2)),
          (t.tree.bubbleNode p.1 p.2).1 ∈ C_i := by
        intro p hp
        have hp1 : t.tree.pieceOf (t.tree.bubbleNode p.1 0).1 = i :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases p with ⟨nd, s⟩; fin_cases s
        · exact hp1
        · change t.tree.pieceOf (t.tree.bubbleNode nd 1).1 = i
          rw [← t.tree.bubbleNode_piece nd]; exact hp1
      have hcard_eq : (N_i i ×ˢ (Finset.univ : Finset (Fin 2))).card =
          ∑ c ∈ C_i, (Finset.filter (fun p => (t.tree.bubbleNode p.1 p.2).1 = c)
            (N_i i ×ˢ (Finset.univ : Finset (Fin 2)))).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      have hfib : ∀ c ∈ C_i,
          (Finset.filter (fun p => (t.tree.bubbleNode p.1 p.2).1 = c)
            (N_i i ×ˢ (Finset.univ : Finset (Fin 2)))) =
          Finset.univ.filter (fun p : Fin t.tree.nBubble × Fin 2 =>
            (t.tree.bubbleNode p.1 p.2).1 = c) := by
        intro c hc
        have hci : t.tree.pieceOf c = i := (Finset.mem_filter.mp hc).2
        ext ⟨nd, s⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
          N_i]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          fin_cases s
          · change (t.tree.bubbleNode nd 0).1 = c at h
            rw [h, hci]
          · change (t.tree.bubbleNode nd 1).1 = c at h
            rw [t.tree.bubbleNode_piece nd, h, hci]
      rw [Finset.card_product, Finset.card_fin, mul_comm] at hcard_eq
      rw [hcard_eq]
      exact Finset.sum_congr rfl fun c hc => congrArg Finset.card (hfib c hc).symm
    have hlow : (B_i_nc i).card + 3 * (B_i_c i).card ≤ ∑ c ∈ C_i, deg c := by
      have h1 : ∑ c ∈ B_i i, deg c ≤ ∑ c ∈ C_i, deg c := by
        refine Finset.sum_le_sum_of_subset ?_
        rw [hCi_eq]; exact Finset.subset_insert _ _
      have hdisj : Disjoint (B_i_nc i) (B_i_c i) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        obtain ⟨x, y, hne⟩ := (mem_cfilter.mp h1).2
        exact hne ((mem_cfilter.mp h2).2 x y)
      have hunion : B_i i = B_i_nc i ∪ B_i_c i := by
        ext c; simp only [B_i_nc, B_i_c, Finset.mem_union, mem_cfilter]
        constructor
        · intro hc
          rcases Classical.em (∀ x y, t.building.map i c x = t.building.map i c y) with h | h
          · exact Or.inr ⟨hc, h⟩
          · push_neg at h; exact Or.inl ⟨hc, h⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      have h2 : ∑ c ∈ B_i_nc i, 1 ≤ ∑ c ∈ B_i_nc i, deg c := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hc' := (Finset.mem_filter.mp (mem_cfilter.mp hc).1).2
        exact bubble_deg_ge_one t.tree i c hc'.1 hc'.2
      have h3 : ∑ c ∈ B_i_c i, 3 ≤ ∑ c ∈ B_i_c i, deg c := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hmem := mem_cfilter.mp hc
        have hc' := (Finset.mem_filter.mp hmem.1).2
        have hpc : t.tree.pieceOf c = i := hc'.1
        have hconst : ∀ x y, t.building.map (t.tree.pieceOf c) c x =
            t.building.map (t.tree.pieceOf c) c y := by
          rw [hpc]; exact hmem.2
        exact bubble_deg_ge_three_of_const t hstab c (by rw [hpc]; exact hc'.2) hconst
      rw [hunion, Finset.sum_union hdisj] at h1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2 h3
      linarith
    rw [hdeg_sum, hNi_card, hBi_split] at hlow
    exact ⟨by linarith, hBi_split, hNi_card⟩
  have hBnc_sum : ∑ i : Fin k, (B_i_nc i).card = B_nc.card := by
    have hcard_eq := Finset.card_eq_sum_card_fiberwise (f := t.tree.pieceOf) (s := B_nc)
      (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
    ext c
    simp only [B_i_nc, B_i, B_nc, B_all, Finset.mem_filter, mem_cfilter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hpc, hne⟩, hnc⟩
      refine ⟨⟨by rwa [hpc], by rwa [hpc]⟩, hpc⟩
    · rintro ⟨⟨hne, hnc⟩, hpc⟩
      refine ⟨⟨hpc, by rwa [← hpc]⟩, by rwa [← hpc]⟩
  let P_bub := Finset.univ.filter (fun i : Fin k => ∃ nd : Fin t.tree.nBubble,
    t.tree.pieceOf (t.tree.bubbleNode nd 0).1 = i)
  have hPbub_card : P_bub.card ≤ Nb := by
    have h1 : ∀ i ∈ P_bub, 1 ≤ (B_i_nc i).card := by
      intro i hi
      obtain ⟨nd, hnd⟩ := (Finset.mem_filter.mp hi).2
      have hNi_pos : 1 ≤ (N_i i).card :=
        Finset.card_pos.mpr ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩
      obtain ⟨hc1, hc2, hc3⟩ := hpiece_count i
      omega
    have h2 : P_bub.card ≤ ∑ i ∈ P_bub, (B_i_nc i).card := by
      simpa using Finset.sum_le_sum h1
    have h3 : ∑ i ∈ P_bub, (B_i_nc i).card ≤ ∑ i : Fin k, (B_i_nc i).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hk_le : k ≤ n + Nc + Nb := by
    have hcov : (Finset.univ : Finset (Fin k)) ⊆ P_morse ∪ P_cyl ∪ P_bub := by
      intro i _
      simp only [Finset.mem_union, P_morse, P_cyl, P_bub, Finset.mem_filter, mem_cfilter,
        Finset.mem_univ, true_and]
      by_cases hm : t.line.vertex i.castSucc < t.line.vertex i.succ
      · exact Or.inl (Or.inl hm)
      · have hv : t.line.vertex i.castSucc = t.line.vertex i.succ :=
          le_antisymm (t.line.ordered (Fin.castSucc_le_succ i)) (not_lt.mp hm)
        rcases Classical.em (∃ tr s₁ s₂, t.tree.mainCylinderMap t.building.map i (tr, s₁) ≠
            t.tree.mainCylinderMap t.building.map i (tr, s₂)) with hc | hc
        · exact Or.inl (Or.inr ⟨hv, hc⟩)
        · push_neg at hc
          exact Or.inr (exists_bubble_node_of_const_main t hstab i hv hc)
    have hcard := Finset.card_le_card hcov
    rw [Finset.card_fin] at hcard
    have hu1 := Finset.card_union_le (P_morse ∪ P_cyl) P_bub
    have hu2 := Finset.card_union_le P_morse P_cyl
    omega
  have hB_le : t.tree.nBranch ≤ (n + Nc + Nb) + 2 * Nb := by
    have hbr : t.tree.nBranch = ∑ i : Fin k, ((B_i i).card + 1) := by
      have hcard_eq := Finset.card_eq_sum_card_fiberwise (f := t.tree.pieceOf)
        (s := (Finset.univ : Finset t.tree.Branch)) (t := (Finset.univ : Finset (Fin k)))
        (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_fin] at hcard_eq
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hCi_eq : Finset.univ.filter (fun c : t.tree.Branch => t.tree.pieceOf c = i) =
          insert (t.tree.main i) (B_i i) := by
        ext c; simp only [B_i, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hm : c = t.tree.main i; exact Or.inl hm; exact Or.inr ⟨h, hm⟩
        · rintro (rfl | ⟨h, _⟩); exact t.tree.main_piece i; exact h
      rw [hCi_eq, Finset.card_insert_of_not_mem (by simp [B_i])]
    have hsum_Bi : ∑ i : Fin k, (B_i i).card ≤ 2 * B_nc.card := by
      rw [← hBnc_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨hc1, hc2, _⟩ := hpiece_count i
      linarith
    rw [hbr, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    linarith
  exact ⟨hk_le, hB_le⟩

end Combinatorial

theorem proved : ImplicitAtlas.Full.HF.TrajCompactSplit.TrajCompactEnergyStep := by
  intro hCont hCap hNeck E _ _ _ X _ _ M n σ γm γp
  have hE := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.Basic.proved
    hCont hCap hNeck E X M n σ γm γp
  have hBub := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.Basic.proved
    hCont hCap hNeck E X M n σ γm γp
  have hCyl := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGap.Basic.proved
    hCont hCap hNeck E X M n σ γm γp
  exact ⟨hE, hBub, hCyl, combinatorialBound_of_energy_gaps hE hBub hCyl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergy.Basic

import ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Chart

/-! A holomorphic map on an annulus in the cylinder coordinates `z = exp (s + t i)`. -/

noncomputable section
open Set Metric Filter MeasureTheory
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.GW
open scoped ContDiff Manifold Topology Real ENNReal

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)

/-- The cylinder coordinate. -/
def cexp (p : ℝ × ℝ) : ℂ := Complex.exp (p.1 + p.2 * Complex.I)

theorem norm_cexp (p : ℝ × ℝ) : ‖cexp p‖ = Real.exp p.1 := by
  rw [cexp, Complex.norm_eq_abs, Complex.abs_exp]
  simp

theorem contDiff_cexp : ContDiff ℝ ∞ cexp := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact Complex.contDiff_exp.comp h

theorem cexp_period (s t : ℝ) : cexp (s, t + 2 * π) = cexp (s, t) := by
  have h : ((s : ℂ) + ((t + 2 * π : ℝ) : ℂ) * Complex.I) =
      ((s : ℂ) + (t : ℂ) * Complex.I) + 2 * π * Complex.I := by
    push_cast
    ring
  simp only [cexp]
  rw [h, Complex.exp_periodic]

theorem hasDerivAt_cexp_fst (s t : ℝ) : HasDerivAt (fun x => cexp (x, t)) (cexp (s, t)) s := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) 1 s := by
    have h := Complex.ofRealCLM.hasDerivAt (x := s)
    exact h.add_const _
  have h2 := (Complex.hasDerivAt_exp ((s : ℂ) + (t : ℂ) * Complex.I)).comp s h1
  rw [mul_one] at h2
  exact h2

theorem hasDerivAt_cexp_snd (s t : ℝ) :
    HasDerivAt (fun x => cexp (s, x)) (Complex.I * cexp (s, t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => (s : ℂ) + (x : ℂ) * Complex.I) Complex.I t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (s : ℂ)
    simpa using h
  have h2 := (Complex.hasDerivAt_exp ((s : ℂ) + (t : ℂ) * Complex.I)).comp t h1
  rw [mul_comm] at h2
  exact h2

theorem fderiv_cexp_fst (p : ℝ × ℝ) : fderiv ℝ cexp p (1, 0) = cexp p := by
  have hc : HasFDerivAt cexp (fderiv ℝ cexp p) (p.1, p.2) :=
    ((contDiff_cexp.differentiable (by norm_num)) p).hasFDerivAt
  have hl : HasDerivAt (fun x : ℝ => ((x, p.2) : ℝ × ℝ)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prod (hasDerivAt_const p.1 p.2)
  have h := hc.comp_hasDerivAt p.1 hl
  exact h.unique (hasDerivAt_cexp_fst p.1 p.2)

theorem fderiv_cexp_snd (p : ℝ × ℝ) : fderiv ℝ cexp p (0, 1) = Complex.I * cexp p := by
  have hc : HasFDerivAt cexp (fderiv ℝ cexp p) (p.1, p.2) :=
    ((contDiff_cexp.differentiable (by norm_num)) p).hasFDerivAt
  have hl : HasDerivAt (fun x : ℝ => ((p.1, x) : ℝ × ℝ)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prod (hasDerivAt_id p.2)
  have h := hc.comp_hasDerivAt p.2 hl
  exact h.unique (hasDerivAt_cexp_snd p.1 p.2)

/-- The energy density in cylinder coordinates. -/
def cylDensity (u : ℂ → X) (p : ℝ × ℝ) : ℝ :=
  Real.exp p.1 ^ 2 * energyDensity J u (cexp p)

/-- The derivative of a holomorphic map as a linear map from the plane. -/
def dmap (u : ℂ → X) (z : ℂ) : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z

section Holo

variable {J} {u : ℂ → X} {U : Set ℂ}

theorem dmap_I_mul (h : HolomorphicOn J u U) {z : ℂ} (hz : z ∈ U) (a : ℂ) :
    dmap (E := E) u z (Complex.I * a) = J.ac.endo (u z) (dmap (E := E) u z a) := by
  have hI : dmap (E := E) u z Complex.I = J.ac.endo (u z) (dmap (E := E) u z 1) := h.2 z hz
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have hIa : Complex.I * a = a.re • Complex.I - a.im • (1 : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im a]
    rw [Complex.real_smul, Complex.real_smul, mul_one]
    linear_combination (a.im : ℂ) * Complex.I_mul_I
  have h1 : dmap (E := E) u z (a.re • Complex.I - a.im • (1 : ℂ)) =
      a.re • dmap (E := E) u z Complex.I - a.im • dmap (E := E) u z 1 := by
    rw [map_sub, _root_.map_smul, _root_.map_smul]
  have h2 : dmap (E := E) u z a =
      a.re • dmap (E := E) u z 1 + a.im • dmap (E := E) u z Complex.I := by
    conv_lhs => rw [ha]
    rw [map_add, _root_.map_smul, _root_.map_smul]
  have h3 : J.ac.endo (u z) (dmap (E := E) u z a) =
      a.re • J.ac.endo (u z) (dmap (E := E) u z 1) +
        a.im • J.ac.endo (u z) (dmap (E := E) u z Complex.I) := by
    rw [h2]
    erw [map_add, _root_.map_smul, _root_.map_smul]
  have h4 : J.ac.endo (u z) (dmap (E := E) u z Complex.I) = -dmap (E := E) u z 1 := by
    rw [hI]
    exact J.ac.sq (u z) (dmap (E := E) u z 1)
  rw [hIa, h1, h3, h4, hI, smul_neg, ← sub_eq_add_neg]

theorem contMDiffAt_holo (h : HolomorphicOn J u U) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u z :=
  h.1.contMDiffAt (hU.mem_nhds hz)

theorem contMDiffAt_cyl (h : HolomorphicOn J u U) (hU : IsOpen U) {p : ℝ × ℝ} (hp : cexp p ∈ U) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (u ∘ cexp) p :=
  (contMDiffAt_holo h hU hp).comp p contDiff_cexp.contMDiff.contMDiffAt

theorem mdifferentiableAt_cyl (h : HolomorphicOn J u U) (hU : IsOpen U) {p : ℝ × ℝ}
    (hp : cexp p ∈ U) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p :=
  (contMDiffAt_cyl h hU hp).mdifferentiableAt (by norm_num)

theorem mfderiv_cyl (h : HolomorphicOn J u U) (hU : IsOpen U) {p : ℝ × ℝ} (hp : cexp p ∈ U)
    (c : ℝ × ℝ) : (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p c) =
      dmap (E := E) u (cexp p) (fderiv ℝ cexp p c) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (cexp p) :=
    (contMDiffAt_holo h hU hp).mdifferentiableAt (by norm_num)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) cexp p :=
    (contDiff_cexp.contMDiff.contMDiffAt).mdifferentiableAt (by norm_num)
  rw [mfderiv_comp p h1 h2]
  rw [mfderiv_eq_fderiv]
  rfl

theorem mfderiv_cyl_fst (h : HolomorphicOn J u U) (hU : IsOpen U) {p : ℝ × ℝ} (hp : cexp p ∈ U) :
    (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p (1, 0)) =
      dmap (E := E) u (cexp p) (cexp p) := by
  rw [mfderiv_cyl h hU hp, fderiv_cexp_fst]

theorem mfderiv_cyl_snd (h : HolomorphicOn J u U) (hU : IsOpen U) {p : ℝ × ℝ} (hp : cexp p ∈ U) :
    (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p (0, 1)) =
      J.ac.endo (u (cexp p))
        (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p (1, 0)) := by
  rw [mfderiv_cyl h hU hp, fderiv_cexp_snd, dmap_I_mul h hp, mfderiv_cyl_fst h hU hp]

/-- The pull-back of the symplectic form is the energy density. -/
theorem mpull_cyl (h : HolomorphicOn J u U) (hU : IsOpen U) {p : ℝ × ℝ} (hp : cexp p ∈ U) :
    mpull M.symp (u ∘ cexp) (1, 0) (0, 1) p = cylDensity J u p := by
  have e1 := mfderiv_cyl_fst h hU hp
  have e2 := mfderiv_cyl_snd h hU hp
  set z := cexp p with hz
  set x := u z with hx
  set D := dmap (E := E) u z with hD
  let w : ℂ := z
  let X₁ : E := D 1
  let Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := M.symp.omega x
  let Jx : E →L[ℝ] E := J.ac.endo x
  have hDz : D z = w.re • X₁ + w.im • Jx X₁ := by
    have hw : z = w.re • (1 : ℂ) + w.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    have hI : D Complex.I = Jx X₁ := h.2 z hp
    conv_lhs => rw [hw]
    rw [map_add, _root_.map_smul, _root_.map_smul, hI]
  have hJJ : Jx (Jx X₁) = -X₁ := J.ac.sq x X₁
  have hJDz : Jx (D z) = w.re • Jx X₁ - w.im • X₁ := by
    rw [hDz, map_add, _root_.map_smul, _root_.map_smul, hJJ, smul_neg, ← sub_eq_add_neg]
  have hskew : ∀ a b : E, Ω a b = -Ω b a := fun a b => M.symp.skew x a b
  have hself : ∀ a : E, Ω a a = 0 := fun a => by
    have := hskew a a
    linarith
  have hn : Real.exp p.1 ^ 2 = w.re * w.re + w.im * w.im := by
    have h1 : ‖w‖ = Real.exp p.1 := norm_cexp p
    rw [← h1, Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  have key : Ω (D z) (Jx (D z)) = (w.re * w.re + w.im * w.im) * Ω X₁ (Jx X₁) := by
    rw [hJDz, hDz]
    simp only [map_add, map_sub, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [hself X₁, hself (Jx X₁), hskew (Jx X₁) X₁]
    ring
  have hcomp : (u ∘ cexp) p = x := rfl
  have goal : Ω (D z) (Jx (D z)) = cylDensity J u p := by
    rw [key, ← hn]
    rfl
  have : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  have : FiniteDimensional ℝ E := M.symp.finite
  refine (omega_congr_point M.symp hcomp _ _).trans ?_
  refine Eq.trans ?_ goal
  have e2' : (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p (0, 1)) = Jx (D z) := by
    rw [e2, e1]
    rfl
  exact congrArg₂ (fun a b : E => Ω a b) e1 e2'

theorem cylDensity_nonneg (hpos : ∀ x (v : E), v ≠ 0 → 0 < M.symp.omega x v (J.ac.endo x v))
    (u : ℂ → X) (p : ℝ × ℝ) : 0 ≤ cylDensity J u p := by
  refine mul_nonneg (sq_nonneg _) ?_
  unfold energyDensity
  by_cases h0 : (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (cexp p) (1 : ℂ)) = 0
  · have h0' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (cexp p) (1 : ℂ) = 0 := h0
    rw [h0']
    simp
  · exact (hpos _ _ h0).le

end Holo

/-- The open annulus. -/
def annulus (r R : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R}

theorem isOpen_annulus (r R : ℝ) : IsOpen (annulus r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem annulus_mono {r r' R R' : ℝ} (hr : r ≤ r') (hR : R' ≤ R) :
    annulus r' R' ⊆ annulus r R :=
  fun _ hz => ⟨hr.trans_lt hz.1, hz.2.trans_le hR⟩

/-- Polar coordinates with a logarithmic radius. -/
theorem lintegral_annulus {a b : ℝ} (g : ℂ → ℝ≥0∞)
    (hg : ContinuousOn g (annulus (Real.exp a) (Real.exp b))) :
    ∫⁻ z in annulus (Real.exp a) (Real.exp b), g z =
      ∫⁻ p in Ioo a b ×ˢ Ioo (-π) π, ENNReal.ofReal (Real.exp p.1 ^ 2) * g (cexp p) := by
  set A := annulus (Real.exp a) (Real.exp b) with hA
  have hAm : MeasurableSet A := (isOpen_annulus _ _).measurableSet
  -- polar coordinates
  have hpol : ∀ q : ℝ × ℝ, 0 < q.1 →
      Complex.polarCoord.symm q = (q.1 : ℂ) * (Real.cos q.2 + Real.sin q.2 * Complex.I) := by
    intro q _
    rw [Complex.polarCoord_symm_apply]
  have hnorm : ∀ q : ℝ × ℝ, 0 < q.1 → ‖Complex.polarCoord.symm q‖ = q.1 := by
    intro q hq
    rw [Complex.norm_eq_abs, Complex.polarCoord_symm_abs, abs_of_pos hq]
  set G : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal q.1 * g (Complex.polarCoord.symm q) with hG
  set Rec : Set (ℝ × ℝ) := Ioo (Real.exp a) (Real.exp b) ×ˢ Ioo (-π) π with hRec
  have hRm : MeasurableSet Rec := measurableSet_Ioo.prod measurableSet_Ioo
  have h1 : ∫⁻ z in A, g z = ∫⁻ q in Rec, G q := by
    rw [← lintegral_indicator hAm, ← Complex.lintegral_comp_polarCoord_symm]
    have hsub : Rec ⊆ polarCoord.target := by
      intro q hq
      rw [polarCoord_target]
      exact ⟨(Real.exp_pos a).trans hq.1.1, hq.2⟩
    have e : ∀ q ∈ polarCoord.target,
        ENNReal.ofReal q.1 • A.indicator g (Complex.polarCoord.symm q) = Rec.indicator G q := by
      intro q hq
      rw [polarCoord_target] at hq
      have hq1 : 0 < q.1 := hq.1
      by_cases hm : q ∈ Rec
      · have hz : Complex.polarCoord.symm q ∈ A := by
          show Real.exp a < ‖_‖ ∧ ‖_‖ < Real.exp b
          rw [hnorm q hq1]
          exact hm.1
        rw [indicator_of_mem hm, indicator_of_mem hz]
        rfl
      · have hz : Complex.polarCoord.symm q ∉ A := fun hz => by
          have h : Real.exp a < ‖Complex.polarCoord.symm q‖ ∧
              ‖Complex.polarCoord.symm q‖ < Real.exp b := hz
          rw [hnorm q hq1] at h
          exact hm ⟨h, hq.2⟩
        rw [indicator_of_not_mem hm, indicator_of_not_mem hz, smul_zero]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet
      (Eventually.of_forall e), setLIntegral_indicator hRm, inter_eq_self_of_subset_left hsub]
  -- Fubini
  have hGc : ContinuousOn G Rec := by
    have hsymm : Continuous fun q : ℝ × ℝ => Complex.polarCoord.symm q := by
      have e : (fun q : ℝ × ℝ => Complex.polarCoord.symm q) =
          fun q => (q.1 : ℂ) * (Real.cos q.2 + Real.sin q.2 * Complex.I) := by
        funext q
        rw [Complex.polarCoord_symm_apply]
      rw [e]
      exact (Complex.continuous_ofReal.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
            continuous_const))
    have hmaps : MapsTo (fun q : ℝ × ℝ => Complex.polarCoord.symm q) Rec A := by
      intro q hq
      have hq1 : 0 < q.1 := (Real.exp_pos a).trans hq.1.1
      show Real.exp a < ‖_‖ ∧ ‖_‖ < Real.exp b
      rw [hnorm q hq1]
      exact hq.1
    have hgc := hg.comp hsymm.continuousOn hmaps
    refine ContinuousOn.ennreal_mul (ENNReal.continuous_ofReal.comp continuous_fst).continuousOn
      hgc (fun q hq => Or.inl ?_) (fun q _ => Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.ofReal_pos.2 ((Real.exp_pos a).trans hq.1.1)).ne'
  have hHc : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp p.1 ^ 2) * g (cexp p))
      (Ioo a b ×ˢ Ioo (-π) π) := by
    have hmaps : MapsTo cexp (Ioo a b ×ˢ Ioo (-π) π) A := by
      intro p hp
      show Real.exp a < ‖cexp p‖ ∧ ‖cexp p‖ < Real.exp b
      rw [norm_cexp]
      exact ⟨Real.exp_lt_exp.2 hp.1.1, Real.exp_lt_exp.2 hp.1.2⟩
    refine ContinuousOn.ennreal_mul (ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp continuous_fst).pow 2)).continuousOn
      (hg.comp contDiff_cexp.continuous.continuousOn hmaps) (fun p _ => Or.inl ?_)
      (fun p _ => Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.ofReal_pos.2 (pow_pos (Real.exp_pos _) 2)).ne'
  have hsplit : ∀ (S T : Set ℝ) (F : ℝ × ℝ → ℝ≥0∞), MeasurableSet S → MeasurableSet T →
      ContinuousOn F (S ×ˢ T) → ∫⁻ q in S ×ˢ T, F q = ∫⁻ x in S, ∫⁻ y in T, F (x, y) := by
    intro S T F hS hT hF
    have h := hF.aemeasurable (μ := volume) (hS.prod hT)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h ⊢
    exact lintegral_prod _ h
  rw [h1, hRec, hsplit _ _ G measurableSet_Ioo measurableSet_Ioo hGc,
    hsplit _ _ _ measurableSet_Ioo measurableSet_Ioo hHc]
  -- substitute `ρ = exp s`
  have himg : Real.exp '' Ioo a b = Ioo (Real.exp a) (Real.exp b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.exp_lt_exp.2 hx.1, Real.exp_lt_exp.2 hx.2⟩
    · intro hy
      have hy0 : 0 < y := (Real.exp_pos a).trans hy.1
      refine ⟨Real.log y, ⟨?_, ?_⟩, Real.exp_log hy0⟩
      · exact (Real.lt_log_iff_exp_lt hy0).2 hy.1
      · exact (Real.log_lt_iff_lt_exp hy0).2 hy.2
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo
    (f' := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x))
    (fun x _ => (Real.hasDerivAt_exp x).hasFDerivAt.hasFDerivWithinAt)
    Real.exp_injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo (Eventually.of_forall fun s _ => ?_)
  have hdet : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp s)).det = Real.exp s := by
    simp [ContinuousLinearMap.det]
  rw [hdet, abs_of_pos (Real.exp_pos s), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo (Eventually.of_forall fun t _ => ?_)
  have hz : Complex.polarCoord.symm (Real.exp s, t) = cexp (s, t) := by
    rw [Complex.polarCoord_symm_apply, cexp, Complex.exp_add, Complex.exp_mul_I]
    push_cast
    ring
  show ENNReal.ofReal (Real.exp s) * (ENNReal.ofReal (Real.exp s) *
    g (Complex.polarCoord.symm (Real.exp s, t))) = ENNReal.ofReal (Real.exp s ^ 2) * g (cexp (s, t))
  rw [hz, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos s).le, pow_two]

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

end

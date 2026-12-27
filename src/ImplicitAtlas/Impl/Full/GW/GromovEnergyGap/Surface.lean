import Mathlib
import ImplicitAtlas.Specs.Full.AN.NodalFamily

/-! Integration of conformal densities on a compact Riemann surface, and Green's identity. -/

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Surface

open ImplicitAtlas.Full

/-! ### Flat identities on the plane -/

def lap (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ g) w 1 1 + fderiv ℝ (fderiv ℝ g) w Complex.I Complex.I

def grad (g k : ℂ → ℝ) (w : ℂ) : ℝ :=
  fderiv ℝ g w 1 * fderiv ℝ k w 1 + fderiv ℝ g w Complex.I * fderiv ℝ k w Complex.I

theorem conf_bilin (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) (a : ℂ) :
    B a a + B (a * Complex.I) (a * Complex.I) =
      Complex.normSq a * (B 1 1 + B Complex.I Complex.I) := by
  have h1 : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : a * Complex.I = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp
  have e1 : B a a = B (a.re • (1 : ℂ) + a.im • Complex.I) (a.re • (1 : ℂ) + a.im • Complex.I) := by
    rw [← h1]
  rw [e1, h2, Complex.normSq_apply]
  simp only [map_add, _root_.map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul, hB Complex.I 1]
  ring

theorem conf_clm (φ ψ : ℂ →L[ℝ] ℝ) (a : ℂ) :
    φ a * ψ a + φ (a * Complex.I) * ψ (a * Complex.I) =
      Complex.normSq a * (φ 1 * ψ 1 + φ Complex.I * ψ Complex.I) := by
  have h1 : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : a * Complex.I = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp
  have e1 : φ a * ψ a = φ (a.re • (1 : ℂ) + a.im • Complex.I) *
      ψ (a.re • (1 : ℂ) + a.im • Complex.I) := by
    rw [← h1]
  rw [e1, h2, Complex.normSq_apply]
  simp only [map_add, _root_.map_smul, smul_eq_mul]
  ring

theorem conf_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℂ →L[ℝ] H) (a : ℂ) :
    ‖L a‖ ^ 2 + ‖L (a * Complex.I)‖ ^ 2 =
      Complex.normSq a * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
  have h := conf_bilin ((innerSL ℝ).bilinearComp L L) (fun x y => by
    simp only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply]
    exact real_inner_comm _ _) a
  simpa only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply,
    real_inner_self_eq_norm_sq] using h

theorem hasFDerivAt_real {τ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ τ w) :
    HasFDerivAt τ (ContinuousLinearMap.mul ℝ ℂ (deriv τ w)) w := by
  have h' := (h.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  refine h'.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [mul_comm]

theorem fderiv_comp_holo {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {g : ℂ → H}
    {τ : ℂ → ℂ} {w : ℂ} (hg : DifferentiableAt ℝ g (τ w)) (hτ : DifferentiableAt ℂ τ w)
    (v : ℂ) : fderiv ℝ (g ∘ τ) w v = fderiv ℝ g (τ w) (deriv τ w * v) := by
  rw [(hg.hasFDerivAt.comp w (hasFDerivAt_real hτ)).fderiv]
  rfl

theorem lap_comp {G : ℂ → ℝ} {τ : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) {w : ℂ} (hw : w ∈ V)
    (hτ : DifferentiableOn ℂ τ V) (hG : ContDiffAt ℝ 2 G (τ w)) :
    lap (G ∘ τ) w = Complex.normSq (deriv τ w) * lap G (τ w) := by
  have hτ' : DifferentiableOn ℂ (deriv τ) V := (hτ.analyticOnNhd hV).deriv.differentiableOn
  have hτw : DifferentiableAt ℂ τ w := hτ.differentiableAt (hV.mem_nhds hw)
  have hG1 : ∀ᶠ y in 𝓝 (τ w), ContDiffAt ℝ 2 G y := hG.eventually (by simp)
  have heq : fderiv ℝ (G ∘ τ) =ᶠ[𝓝 w]
      fun x => (fderiv ℝ G (τ x)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv τ x)) := by
    filter_upwards [hV.mem_nhds hw, hτw.continuousAt.eventually hG1] with x hx hGx
    have hτx : DifferentiableAt ℂ τ x := hτ.differentiableAt (hV.mem_nhds hx)
    exact ((hGx.differentiableAt (by norm_num)).hasFDerivAt.comp x (hasFDerivAt_real hτx)).fderiv
  have hdG : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (τ w)) (τ w) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have h1 := hdG.comp w (hasFDerivAt_real hτw)
  have h2 : HasFDerivAt (fun x => ContinuousLinearMap.mul ℝ ℂ (deriv τ x))
      ((ContinuousLinearMap.mul ℝ ℂ).comp
        (ContinuousLinearMap.mul ℝ ℂ (deriv (deriv τ) w))) w :=
    (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp w
      (hasFDerivAt_real (hτ'.differentiableAt (hV.mem_nhds hw)))
  have hD := h1.clm_comp h2
  have hsym : ∀ x y, fderiv ℝ (fderiv ℝ G) (τ w) x y = fderiv ℝ (fderiv ℝ G) (τ w) y x :=
    second_derivative_symmetric_of_eventually (f := G) (f' := fderiv ℝ G)
      (hG1.mono fun y hy => (hy.differentiableAt (by norm_num)).hasFDerivAt) hdG
  have hfin : fderiv ℝ (fderiv ℝ (G ∘ τ)) w = _ := heq.fderiv_eq.trans hD.fderiv
  unfold lap
  rw [hfin]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', Function.comp_apply, mul_one]
  have hI : deriv (deriv τ) w * Complex.I * Complex.I = -deriv (deriv τ) w := by
    rw [mul_assoc, Complex.I_mul_I]; ring
  rw [hI, map_neg]
  have key := conf_bilin (fderiv ℝ (fderiv ℝ G) (τ w)) hsym (deriv τ w)
  rw [← key]
  ring

/-! ### Green's identity for compactly supported data -/

theorem integral_fderiv_apply_zero (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (v : ℂ) : ∫ w, fderiv ℝ φ w v = 0 := by
  have hi : Integrable (fun w => fderiv ℝ φ w v) :=
    ((hφ.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h0 : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun _ : ℂ => (1 : ℝ)) (g := φ) (by simp) (by simpa using hi) (by simpa using h0)
    (differentiable_const _) (hφ.differentiable le_rfl)
  simpa using h

theorem flat_dir (T : Set ℂ) (hT : IsOpen T) (g F : ℂ → ℝ) (hg : ContDiffOn ℝ ∞ g T)
    (hF : ContDiffOn ℝ ∞ F T) (K : Set ℂ) (hK : IsCompact K) (hKT : K ⊆ T)
    (hgK : ∀ w ∈ T, w ∉ K → g w = 0) (v : ℂ) :
    ∃ φ : ℂ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∀ w ∈ T, fderiv ℝ φ w v =
        fderiv ℝ g w v * fderiv ℝ F w v + g w * fderiv ℝ (fderiv ℝ F) w v v) ∧
      (∀ w ∉ T, fderiv ℝ φ w v = 0) := by
  classical
  set φ : ℂ → ℝ := fun w => if w ∈ T then g w * fderiv ℝ F w v else 0 with hφ
  have hFd : ContDiffOn ℝ ∞ (fderiv ℝ F) T := hF.fderiv_of_isOpen hT (by simp)
  have hzero : ∀ w ∉ K, φ w = 0 := by
    intro w hw
    by_cases h : w ∈ T
    · simp [hφ, h, hgK w h hw]
    · simp [hφ, h]
  have hzeroev : ∀ w ∉ K, φ =ᶠ[𝓝 w] fun _ => 0 := by
    intro w hw
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with x hx
    exact hzero x hx
  have hTev : ∀ w ∈ T, φ =ᶠ[𝓝 w] fun x => g x * fderiv ℝ F x v := by
    intro w hw
    filter_upwards [hT.mem_nhds hw] with x hx
    simp [hφ, hx]
  have hsmooth : ContDiff ℝ 1 φ := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ T
    · have h1 : ContDiffAt ℝ ∞ (fun x => g x * fderiv ℝ F x v) w :=
        (hg.contDiffAt (hT.mem_nhds hw)).mul
          ((hFd.contDiffAt (hT.mem_nhds hw)).clm_apply contDiffAt_const)
      exact (h1.congr_of_eventuallyEq (hTev w hw)).of_le (by exact_mod_cast le_top)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzeroev w fun h => hw (hKT h))
  refine ⟨φ, hsmooth, HasCompactSupport.intro hK hzero, ?_, ?_⟩
  · intro w hw
    rw [(hTev w hw).fderiv_eq]
    have hgd : DifferentiableAt ℝ g w :=
      (hg.contDiffAt (hT.mem_nhds hw)).differentiableAt (by simp)
    have hFdd : DifferentiableAt ℝ (fderiv ℝ F) w :=
      (hFd.contDiffAt (hT.mem_nhds hw)).differentiableAt (by simp)
    have h2 := hgd.hasFDerivAt.mul
      (hFdd.hasFDerivAt.clm_apply (hasFDerivAt_const v w))
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  · intro w hw
    rw [(hzeroev w fun h => hw (hKT h)).fderiv_eq]
    simp

theorem flat_green (T : Set ℂ) (hT : IsOpen T) (g F : ℂ → ℝ) (hg : ContDiffOn ℝ ∞ g T)
    (hF : ContDiffOn ℝ ∞ F T) (K : Set ℂ) (hK : IsCompact K) (hKT : K ⊆ T)
    (hgK : ∀ w ∈ T, w ∉ K → g w = 0) :
    ∫ w in T, (g w * lap F w + grad g F w) = 0 := by
  obtain ⟨φ, hφ, hφc, hφT, hφ0⟩ := flat_dir T hT g F hg hF K hK hKT hgK 1
  obtain ⟨ψ, hψ, hψc, hψT, hψ0⟩ := flat_dir T hT g F hg hF K hK hKT hgK Complex.I
  have hi1 : Integrable (fun w => fderiv ℝ φ w 1) :=
    ((hφ.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ 1)
  have hi2 : Integrable (fun w => fderiv ℝ ψ w Complex.I) :=
    ((hψ.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hψc.fderiv_apply ℝ Complex.I)
  have hsum : ∫ w, (fderiv ℝ φ w 1 + fderiv ℝ ψ w Complex.I) = 0 := by
    rw [integral_add hi1 hi2, integral_fderiv_apply_zero φ hφ hφc,
      integral_fderiv_apply_zero ψ hψ hψc, add_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T)
    (fun w hw => by rw [hφ0 w hw, hψ0 w hw, add_zero])] at hsum
  rw [← hsum]
  refine setIntegral_congr_fun hT.measurableSet fun w hw => ?_
  simp only [hφT w hw, hψT w hw, lap, grad]
  ring

/-! ### Atlases made of closed coordinate discs -/

structure Atlas (S : AN.NormalizingSurface) where
  n : ℕ
  p : Fin n → S.carrier
  inj : Function.Injective p
  r : Fin n → ℝ
  r_pos : ∀ i, 0 < r i
  ball_sub : ∀ i, Metric.closedBall (chartAt ℂ (p i) (p i)) (r i) ⊆ (chartAt ℂ (p i)).target
  cover : ∀ z : S.carrier, ∃ i, z ∈ (chartAt ℂ (p i)).source ∧
    chartAt ℂ (p i) z ∈ Metric.ball (chartAt ℂ (p i) (p i)) (r i)

theorem exists_atlas (S : AN.NormalizingSurface) (z₀ : S.carrier) :
    ∃ (A : Atlas S) (k : Fin A.n), A.p k = z₀ := by
  classical
  have hr : ∀ z : S.carrier, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt ℂ z z) r ⊆ (chartAt ℂ z).target := by
    intro z
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z))
    exact ⟨r, hr, h⟩
  choose r hr0 hrt using hr
  have hopen : ∀ z : S.carrier, IsOpen ((chartAt ℂ z).source ∩
      chartAt ℂ z ⁻¹' Metric.ball (chartAt ℂ z z) (r z)) := fun z =>
    (chartAt ℂ z).isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen (fun z _ =>
    mem_iUnion.2 ⟨z, mem_chart_source ℂ z, Metric.mem_ball_self (hr0 z)⟩)
  set t' := insert z₀ t with ht'
  refine ⟨⟨t'.card, fun i => (t'.equivFin.symm i : S.carrier), ?_,
    fun i => r (t'.equivFin.symm i : S.carrier), fun i => hr0 _, fun i => hrt _, ?_⟩,
    t'.equivFin ⟨z₀, Finset.mem_insert_self _ _⟩, ?_⟩
  · intro i j h
    exact t'.equivFin.symm.injective (Subtype.ext h)
  · intro z
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    refine ⟨t'.equivFin ⟨y, Finset.mem_insert_of_mem hy⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hz
  · simp

namespace Atlas

variable {S : AN.NormalizingSurface} (A : Atlas S)

abbrev c (i : Fin A.n) : PartialHomeomorph S.carrier ℂ := chartAt ℂ (A.p i)

def B (i : Fin A.n) : Set ℂ := Metric.closedBall (A.c i (A.p i)) (A.r i)

def K (i : Fin A.n) : Set S.carrier := (A.c i).symm '' A.B i

def Q (i : Fin A.n) : Set ℂ :=
  A.B i \ ⋃ j : Fin A.n, ⋃ _ : j < i, (A.B i ∩ (A.c i).symm ⁻¹' A.K j)

theorem B_sub (i : Fin A.n) : A.B i ⊆ (A.c i).target := A.ball_sub i

theorem B_compact (i : Fin A.n) : IsCompact (A.B i) := isCompact_closedBall _ _

theorem Q_sub (i : Fin A.n) : A.Q i ⊆ A.B i := diff_subset

theorem Q_target (i : Fin A.n) : A.Q i ⊆ (A.c i).target := (A.Q_sub i).trans (A.B_sub i)

theorem K_closed (i : Fin A.n) : IsClosed (A.K i) :=
  ((A.B_compact i).image_of_continuousOn
    ((A.c i).continuousOn_symm.mono (A.B_sub i))).isClosed

theorem Q_meas (i : Fin A.n) : MeasurableSet (A.Q i) := by
  refine (A.B_compact i).isClosed.measurableSet.diff ?_
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
  exact (((A.c i).continuousOn_symm.mono (A.B_sub i)).preimage_isClosed_of_isClosed
    (A.B_compact i).isClosed (A.K_closed j)).measurableSet

theorem exists_piece (z : S.carrier) : ∃ i, ∃ w ∈ A.Q i, (A.c i).symm w = z := by
  classical
  have hne : (Finset.univ.filter fun i => z ∈ A.K i).Nonempty := by
    obtain ⟨i, hs, hb⟩ := A.cover z
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, A.c i z,
      Metric.ball_subset_closedBall hb, (A.c i).left_inv hs⟩⟩
  set i := (Finset.univ.filter fun i => z ∈ A.K i).min' hne with hi
  have hzi : z ∈ A.K i := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  obtain ⟨w, hw, hwz⟩ := hzi
  refine ⟨i, w, ⟨hw, ?_⟩, hwz⟩
  intro h
  simp only [mem_iUnion] at h
  obtain ⟨j, hj, _, hjK⟩ := h
  rw [mem_preimage, hwz] at hjK
  have : i ≤ j := Finset.min'_le (Finset.univ.filter fun i => z ∈ A.K i) j
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjK⟩)
  exact absurd hj (not_lt.2 this)

theorem piece_unique {i j : Fin A.n} {w w' : ℂ} (hw : w ∈ A.Q i) (hw' : w' ∈ A.Q j)
    (h : (A.c i).symm w = (A.c j).symm w') : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · refine absurd ?_ hw'.2
    simp only [mem_iUnion]
    exact ⟨i, hij, hw'.1, w, hw.1, h⟩
  · exact hij
  · refine absurd ?_ hw.2
    simp only [mem_iUnion]
    exact ⟨j, hij, hw.1, w', hw'.1, h.symm⟩

def tr (i j : Fin A.n) (w : ℂ) : ℂ := A.c j ((A.c i).symm w)

def W (i j : Fin A.n) : Set ℂ := (A.c i).target ∩ (A.c i).symm ⁻¹' (A.c j).source

theorem W_open (i j : Fin A.n) : IsOpen (A.W i j) :=
  (A.c i).isOpen_inter_preimage_symm (A.c j).open_source

theorem tr_diff (i j : Fin A.n) : DifferentiableOn ℂ (A.tr i j) (A.W i j) := by
  haveI : IsManifold 𝓘(ℂ, ℂ) 1 S.carrier := IsManifold.of_le (n := ω) le_top
  have h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (A.tr i j) (A.W i j) :=
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := A.p j)).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := A.p i)).mono inter_subset_left)
      (fun w hw => hw.2)
  exact (contMDiffOn_iff_contDiffOn.1 h).differentiableOn le_rfl

def Conf (d : Fin A.n → ℂ → ℝ) : Prop :=
  ∀ i j, ∀ w ∈ A.W i j, d i w = Complex.normSq (deriv (A.tr i j) w) * d j (A.tr i j w)

def I (d : Fin A.n → ℂ → ℝ) : ℝ := ∑ i, ∫ w in A.Q i, d i w

def Cont (d : Fin A.n → ℂ → ℝ) : Prop := ∀ i, ContinuousOn (d i) (A.c i).target

theorem integrable_Q {d : Fin A.n → ℂ → ℝ} (hd : A.Cont d) (i : Fin A.n) :
    IntegrableOn (d i) (A.Q i) :=
  (((hd i).mono (A.B_sub i)).integrableOn_compact (A.B_compact i)).mono_set (A.Q_sub i)

theorem sum_over {d : Fin A.n → ℂ → ℝ} (hd : A.Conf d) (k : Fin A.n) (D : Set ℂ)
    (hD : IsOpen D) (hDt : D ⊆ (A.c k).target) (hint : IntegrableOn (d k) D) :
    ∑ i, ∫ w in A.Q i ∩ (A.W i k ∩ A.tr i k ⁻¹' D), d i w = ∫ v in D, d k v := by
  set V : Fin A.n → Set ℂ := fun i => A.Q i ∩ (A.W i k ∩ A.tr i k ⁻¹' D) with hV
  have hVm : ∀ i, MeasurableSet (V i) := fun i =>
    (A.Q_meas i).inter (((A.tr_diff i k).continuousOn.isOpen_inter_preimage
      (A.W_open i k) hD).measurableSet)
  have hVW : ∀ i, V i ⊆ A.W i k := fun i w hw => hw.2.1
  have hinj : ∀ i, InjOn (A.tr i k) (V i) := by
    intro i w hw w' hw' h
    have h1 : (A.c i).symm w = (A.c i).symm w' :=
      (A.c k).injOn (hVW i hw).2 (hVW i hw').2 h
    exact (A.c i).symm.injOn (hVW i hw).1 (hVW i hw').1 h1
  have hder : ∀ i, ∀ w ∈ V i, HasFDerivWithinAt (A.tr i k)
      (ContinuousLinearMap.mul ℝ ℂ (deriv (A.tr i k) w)) (V i) w := by
    intro i w hw
    exact (hasFDerivAt_real ((A.tr_diff i k).differentiableAt
      ((A.W_open i k).mem_nhds (hVW i hw)))).hasFDerivWithinAt
  have hdet : ∀ a : ℂ, (ContinuousLinearMap.mul ℝ ℂ a).det = Complex.normSq a := by
    intro a
    have h : ((ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        Algebra.lmul ℝ ℂ a := LinearMap.ext fun x => rfl
    change LinearMap.det ((ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = _
    rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  have hcv : ∀ i, ∫ v in A.tr i k '' V i, d k v = ∫ w in V i, d i w := by
    intro i
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (hVm i) (hder i) (hinj i)]
    refine setIntegral_congr_fun (hVm i) fun w hw => ?_
    dsimp only
    rw [hdet, abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul, hd i k w (hVW i hw)]
  have himm : ∀ i, MeasurableSet (A.tr i k '' V i) := fun i =>
    (hVm i).image_of_continuousOn_injOn ((A.tr_diff i k).continuousOn.mono (hVW i)) (hinj i)
  have hsymm : ∀ i, ∀ w ∈ V i, (A.c i).symm w = (A.c k).symm (A.tr i k w) := fun i w hw =>
    ((A.c k).left_inv (hVW i hw).2).symm
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin A.n)), A.tr i k '' V i) = D := by
    refine Subset.antisymm ?_ fun v hv => ?_
    · simp only [iUnion_subset_iff]
      rintro i _ _ ⟨w, hw, rfl⟩
      exact hw.2.2
    · obtain ⟨i, w, hw, hwz⟩ := A.exists_piece ((A.c k).symm v)
      have htr : A.tr i k w = v := by
        unfold tr
        rw [hwz, (A.c k).right_inv (hDt hv)]
      refine mem_iUnion₂.2 ⟨i, Finset.mem_univ _, w, ⟨hw, ⟨A.Q_target i hw, ?_⟩, ?_⟩, htr⟩
      · rw [mem_preimage, hwz]
        exact (A.c k).map_target (hDt hv)
      · rw [mem_preimage, htr]
        exact hv
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin A.n)))
      (Function.onFun Disjoint fun i => A.tr i k '' V i) := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 ?_
    rintro v ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
    exact hij (A.piece_unique hw.1 hw'.1
      (by rw [hsymm i w hw, hsymm j w' hw', h]))
  have hsub : ∀ i, A.tr i k '' V i ⊆ D := by
    rintro i _ ⟨w, hw, rfl⟩
    exact hw.2.2
  have hb := integral_finset_biUnion (μ := volume) (f := d k) Finset.univ
    (fun i _ => himm i) hdisj (fun i _ => hint.mono_set (hsub i))
  rw [hU] at hb
  rw [hb]
  exact Finset.sum_congr rfl fun i _ => (hcv i).symm

theorem I_eq_chart {d : Fin A.n → ℂ → ℝ} (hd : A.Conf d) (hc : A.Cont d) (k : Fin A.n)
    (K : Set S.carrier) (hK : IsCompact K) (hKk : K ⊆ (A.c k).source)
    (hs : ∀ i, ∀ w ∈ (A.c i).target, (A.c i).symm w ∉ K → d i w = 0) :
    A.I d = ∫ v in (A.c k).target, d k v := by
  have hKi : IsCompact (A.c k '' K) := hK.image_of_continuousOn ((A.c k).continuousOn.mono hKk)
  have hKt : A.c k '' K ⊆ (A.c k).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (A.c k).map_source (hKk hz)
  have hint : IntegrableOn (d k) (A.c k).target := by
    refine (((hc k).mono hKt).integrableOn_compact hKi).of_forall_diff_eq_zero
      (A.c k).open_target.measurableSet fun v hv => ?_
    refine hs k v hv.1 fun h => hv.2 ⟨(A.c k).symm v, h, (A.c k).right_inv hv.1⟩
  rw [← A.sum_over hd k _ (A.c k).open_target Subset.rfl hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (A.Q_meas i) inter_subset_left
    fun w hw => ?_
  refine hs i w (A.Q_target i hw.1) fun h => hw.2 ⟨hw.1, ⟨A.Q_target i hw.1, hKk h⟩, ?_⟩
  exact (A.c k).map_source (hKk h)

theorem chart_le_I {d : Fin A.n → ℂ → ℝ} (hd : A.Conf d) (hc : A.Cont d)
    (hpos : ∀ i, ∀ w ∈ (A.c i).target, 0 ≤ d i w) (k : Fin A.n) (D : Set ℂ)
    (hD : IsOpen D) (hDt : D ⊆ (A.c k).target) (hint : IntegrableOn (d k) D) :
    ∫ v in D, d k v ≤ A.I d := by
  rw [← A.sum_over hd k D hD hDt hint]
  refine Finset.sum_le_sum fun i _ => ?_
  refine setIntegral_mono_set (A.integrable_Q hc i) ?_
    (HasSubset.Subset.eventuallyLE inter_subset_left)
  refine (ae_restrict_iff' (A.Q_meas i)).2 (Eventually.of_forall fun w hw => ?_)
  exact hpos i w (A.Q_target i hw)

theorem I_add {d d' : Fin A.n → ℂ → ℝ} (hc : A.Cont d) (hc' : A.Cont d') :
    A.I (fun i w => d i w + d' i w) = A.I d + A.I d' := by
  unfold I
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    integral_add (A.integrable_Q hc i) (A.integrable_Q hc' i)

theorem I_sum {ι : Type} (s : Finset ι) (d : ι → Fin A.n → ℂ → ℝ) (hc : ∀ a ∈ s, A.Cont (d a)) :
    A.I (fun i w => ∑ a ∈ s, d a i w) = ∑ a ∈ s, A.I (d a) := by
  unfold I
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finset_sum s fun a ha => A.integrable_Q (hc a ha) i

theorem I_congr {d d' : Fin A.n → ℂ → ℝ} (h : ∀ i, ∀ w ∈ (A.c i).target, d i w = d' i w) :
    A.I d = A.I d' :=
  Finset.sum_congr rfl fun i _ =>
    setIntegral_congr_fun (A.Q_meas i) fun w hw => h i w (A.Q_target i hw)

theorem I_smul (a : ℝ) (d : Fin A.n → ℂ → ℝ) :
    A.I (fun i w => a * d i w) = a * A.I d := by
  unfold I
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => integral_mul_left a _

theorem I_mono {d d' : Fin A.n → ℂ → ℝ} (hc : A.Cont d) (hc' : A.Cont d')
    (h : ∀ i, ∀ w ∈ (A.c i).target, d i w ≤ d' i w) : A.I d ≤ A.I d' :=
  Finset.sum_le_sum fun i _ =>
    setIntegral_mono_on (A.integrable_Q hc i) (A.integrable_Q hc' i) (A.Q_meas i)
      fun w hw => h i w (A.Q_target i hw)

/-! ### Green's identity on the surface -/

theorem chart_smooth (g : S.carrier → ℝ) (O : Set S.carrier)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g O) (i : Fin A.n) :
    ContDiffOn ℝ ∞ (g ∘ (A.c i).symm) ((A.c i).target ∩ (A.c i).symm ⁻¹' O) :=
  contMDiffOn_iff_contDiffOn.1
    (hg.comp ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := A.p i)).mono inter_subset_left)
      (fun _ hw => hw.2))

theorem vanish_near (g : S.carrier → ℝ) (i : Fin A.n) {w : ℂ} (hw : w ∈ (A.c i).target)
    (h : (A.c i).symm w ∉ tsupport g) : g ∘ (A.c i).symm =ᶠ[𝓝 w] fun _ => 0 := by
  have ho : IsOpen ((A.c i).target ∩ (A.c i).symm ⁻¹' (tsupport g)ᶜ) :=
    (A.c i).isOpen_inter_preimage_symm (isClosed_tsupport g).isOpen_compl
  filter_upwards [ho.mem_nhds ⟨hw, h⟩] with x hx
  show g ((A.c i).symm x) = 0
  exact image_eq_zero_of_nmem_tsupport hx.2

theorem glue_cont {d : ℂ → ℝ} (g : S.carrier → ℝ) (O : Set S.carrier) (hO : IsOpen O)
    (hsup : tsupport g ⊆ O) (i : Fin A.n)
    (hd : ContinuousOn d ((A.c i).target ∩ (A.c i).symm ⁻¹' O))
    (h0 : ∀ w ∈ (A.c i).target, (A.c i).symm w ∉ tsupport g → d w = 0) :
    ContinuousOn d (A.c i).target := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : (A.c i).symm w ∈ O
  · exact hd.continuousAt (((A.c i).isOpen_inter_preimage_symm hO).mem_nhds ⟨hw, h⟩)
  · have ho : IsOpen ((A.c i).target ∩ (A.c i).symm ⁻¹' (tsupport g)ᶜ) :=
      (A.c i).isOpen_inter_preimage_symm (isClosed_tsupport g).isOpen_compl
    have hev : d =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [ho.mem_nhds ⟨hw, fun hh => h (hsup hh)⟩] with x hx
      exact h0 x hx.1 hx.2
    exact continuousAt_const.congr hev.symm

theorem green (h F : S.carrier → ℝ) (O : Set S.carrier) (hO : IsOpen O)
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F O)
    (hsup : tsupport h ⊆ O) :
    A.Cont (fun i w => h ((A.c i).symm w) * lap (F ∘ (A.c i).symm) w) ∧
      A.Cont (fun i w => grad (h ∘ (A.c i).symm) (F ∘ (A.c i).symm) w) ∧
      A.I (fun i w => h ((A.c i).symm w) * lap (F ∘ (A.c i).symm) w) +
        A.I (fun i w => grad (h ∘ (A.c i).symm) (F ∘ (A.c i).symm) w) = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun i => (A.c i).source) (fun i => (A.c i).open_source) (fun z _ => by
      obtain ⟨i, hi, _⟩ := A.cover z
      exact mem_iUnion.2 ⟨i, hi⟩)
  set d1 : Fin A.n → ℂ → ℝ := fun i w => h ((A.c i).symm w) * lap (F ∘ (A.c i).symm) w with hd1
  set d2 : Fin A.n → ℂ → ℝ := fun i w => grad (h ∘ (A.c i).symm) (F ∘ (A.c i).symm) w with hd2
  set e : Fin A.n → Fin A.n → ℂ → ℝ := fun k i w =>
    h ((A.c i).symm w) * grad (ρ k ∘ (A.c i).symm) (F ∘ (A.c i).symm) w with he
  -- smoothness in charts
  have hρs : ∀ k i, ContDiffOn ℝ ∞ (ρ k ∘ (A.c i).symm) (A.c i).target := by
    intro k i
    have := A.chart_smooth (ρ k) univ ((ρ k).contMDiff.contMDiffOn) i
    simpa using this
  have hhs : ∀ i, ContDiffOn ℝ ∞ (h ∘ (A.c i).symm) (A.c i).target := by
    intro i
    have := A.chart_smooth h univ hh.contMDiffOn i
    simpa using this
  have hTo : ∀ i, IsOpen ((A.c i).target ∩ (A.c i).symm ⁻¹' O) := fun i =>
    (A.c i).isOpen_inter_preimage_symm hO
  have hFs : ∀ i, ContDiffOn ℝ ∞ (F ∘ (A.c i).symm) ((A.c i).target ∩ (A.c i).symm ⁻¹' O) :=
    fun i => A.chart_smooth F O hF i
  have hFd : ∀ i, ContDiffOn ℝ ∞ (fderiv ℝ (F ∘ (A.c i).symm))
      ((A.c i).target ∩ (A.c i).symm ⁻¹' O) := fun i =>
    (hFs i).fderiv_of_isOpen (hTo i) (by simp)
  have hFdd : ∀ i, ContinuousOn (fderiv ℝ (fderiv ℝ (F ∘ (A.c i).symm)))
      ((A.c i).target ∩ (A.c i).symm ⁻¹' O) := fun i =>
    (hFd i).continuousOn_fderiv_of_isOpen (hTo i) (by exact_mod_cast le_top)
  have hgc : ∀ (g : S.carrier → ℝ) i, ContDiffOn ℝ ∞ (g ∘ (A.c i).symm) (A.c i).target →
      ContinuousOn (fun w => grad (g ∘ (A.c i).symm) (F ∘ (A.c i).symm) w)
        ((A.c i).target ∩ (A.c i).symm ⁻¹' O) := by
    intro g i hg
    have h1 : ContinuousOn (fderiv ℝ (g ∘ (A.c i).symm))
        ((A.c i).target ∩ (A.c i).symm ⁻¹' O) :=
      (hg.continuousOn_fderiv_of_isOpen (A.c i).open_target (by exact_mod_cast le_top)).mono
        inter_subset_left
    have h2 := (hFd i).continuousOn
    exact ((h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const)).add
      ((h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const))
  -- vanishing off the support of h
  have hh0 : ∀ i, ∀ w ∈ (A.c i).target, (A.c i).symm w ∉ tsupport h →
      h ((A.c i).symm w) = 0 ∧ fderiv ℝ (h ∘ (A.c i).symm) w = 0 := by
    intro i w hw hn
    refine ⟨image_eq_zero_of_nmem_tsupport hn, ?_⟩
    rw [(A.vanish_near h i hw hn).fderiv_eq]
    simp
  have d1c : A.Cont d1 := by
    intro i
    refine A.glue_cont h O hO hsup i ?_ (fun w hw hn => by simp [hd1, (hh0 i w hw hn).1])
    refine ((hhs i).continuousOn.mono inter_subset_left).mul ?_
    exact (((hFdd i).clm_apply continuousOn_const).clm_apply continuousOn_const).add
      (((hFdd i).clm_apply continuousOn_const).clm_apply continuousOn_const)
  have d2c : A.Cont d2 := by
    intro i
    exact A.glue_cont h O hO hsup i (hgc h i (hhs i))
      (fun w hw hn => by simp [hd2, grad, (hh0 i w hw hn).2])
  have ec : ∀ k, A.Cont (e k) := by
    intro k i
    refine A.glue_cont h O hO hsup i ?_ (fun w hw hn => by simp [he, (hh0 i w hw hn).1])
    exact ((hhs i).continuousOn.mono inter_subset_left).mul (hgc (ρ k) i (hρs k i))
  -- conformality
  have htr : ∀ (g : S.carrier → ℝ) (i j : Fin A.n), ∀ w ∈ A.W i j,
      g ∘ (A.c i).symm =ᶠ[𝓝 w] (g ∘ (A.c j).symm) ∘ A.tr i j := by
    intro g i j w hw
    filter_upwards [(A.W_open i j).mem_nhds hw] with x hx
    simp only [Function.comp_apply, tr, (A.c j).left_inv hx.2]
  have hzW : ∀ i j, ∀ w ∈ A.W i j, A.tr i j w ∈ (A.c j).target ∧
      (A.c j).symm (A.tr i j w) = (A.c i).symm w := fun i j w hw =>
    ⟨(A.c j).map_source hw.2, (A.c j).left_inv hw.2⟩
  have hFat : ∀ i, ∀ w ∈ (A.c i).target, (A.c i).symm w ∈ O →
      ContDiffAt ℝ ∞ (F ∘ (A.c i).symm) w := fun i w hw hO' =>
    (hFs i).contDiffAt ((hTo i).mem_nhds ⟨hw, hO'⟩)
  have hgrad : ∀ (g : S.carrier → ℝ), (∀ i, ContDiffOn ℝ ∞ (g ∘ (A.c i).symm) (A.c i).target) →
      ∀ i j, ∀ w ∈ A.W i j, (A.c i).symm w ∈ O →
      grad (g ∘ (A.c i).symm) (F ∘ (A.c i).symm) w =
        Complex.normSq (deriv (A.tr i j) w) *
          grad (g ∘ (A.c j).symm) (F ∘ (A.c j).symm) (A.tr i j w) := by
    intro g hg i j w hw hwO
    obtain ⟨ht, hs⟩ := hzW i j w hw
    have hτ : DifferentiableAt ℂ (A.tr i j) w :=
      (A.tr_diff i j).differentiableAt ((A.W_open i j).mem_nhds hw)
    have hgd : DifferentiableAt ℝ (g ∘ (A.c j).symm) (A.tr i j w) :=
      ((hg j).contDiffAt ((A.c j).open_target.mem_nhds ht)).differentiableAt (by simp)
    have hFd' : DifferentiableAt ℝ (F ∘ (A.c j).symm) (A.tr i j w) :=
      (hFat j _ ht (by rw [hs]; exact hwO)).differentiableAt (by simp)
    unfold grad
    rw [(htr g i j w hw).fderiv_eq, (htr F i j w hw).fderiv_eq]
    simp only [fderiv_comp_holo hgd hτ, fderiv_comp_holo hFd' hτ, mul_one]
    exact conf_clm _ _ _
  have d1conf : A.Conf d1 := by
    intro i j w hw
    obtain ⟨ht, hs⟩ := hzW i j w hw
    by_cases hn : (A.c i).symm w ∈ tsupport h
    · have hwO := hsup hn
      have hτ : DifferentiableAt ℂ (A.tr i j) w :=
        (A.tr_diff i j).differentiableAt ((A.W_open i j).mem_nhds hw)
      have hG : ContDiffAt ℝ 2 (F ∘ (A.c j).symm) (A.tr i j w) :=
        (hFat j _ ht (by rw [hs]; exact hwO)).of_le
          (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
      have hl : lap (F ∘ (A.c i).symm) w = lap ((F ∘ (A.c j).symm) ∘ A.tr i j) w := by
        unfold lap
        rw [(htr F i j w hw).fderiv.fderiv_eq]
      simp only [hd1, hs]
      rw [hl, lap_comp (A.W_open i j) hw (A.tr_diff i j) hG]
      ring
    · simp only [hd1, hs, image_eq_zero_of_nmem_tsupport hn, zero_mul, mul_zero]
  have d2conf : A.Conf d2 := by
    intro i j w hw
    obtain ⟨ht, hs⟩ := hzW i j w hw
    by_cases hn : (A.c i).symm w ∈ tsupport h
    · exact hgrad h hhs i j w hw (hsup hn)
    · have h1 := (hh0 i w hw.1 hn).2
      have h2 := (hh0 j _ ht (by rw [hs]; exact hn)).2
      simp [hd2, grad, h1, h2]
  have econf : ∀ k, A.Conf (e k) := by
    intro k i j w hw
    obtain ⟨ht, hs⟩ := hzW i j w hw
    by_cases hn : (A.c i).symm w ∈ tsupport h
    · simp only [he, hs]
      rw [hgrad (ρ k) (hρs k) i j w hw (hsup hn)]
      ring
    · simp only [he, hs, image_eq_zero_of_nmem_tsupport hn, zero_mul, mul_zero]
  -- localization
  have hρK : ∀ k, IsCompact (tsupport (ρ k)) := fun k => (isClosed_tsupport _).isCompact
  have mulconf : ∀ (g : S.carrier → ℝ) (d : Fin A.n → ℂ → ℝ), A.Conf d →
      A.Conf (fun i w => g ((A.c i).symm w) * d i w) := by
    intro g d hd i j w hw
    simp only [(hzW i j w hw).2]
    rw [hd i j w hw]
    ring
  have mulcont : ∀ (k : Fin A.n) (d : Fin A.n → ℂ → ℝ), A.Cont d →
      A.Cont (fun i w => ρ k ((A.c i).symm w) * d i w) := fun k d hd i =>
    (hρs k i).continuousOn.mul (hd i)
  have hsum1 : ∀ z : S.carrier, ∑ k, ρ k z = 1 := fun z => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ z)
  have split : ∀ d : Fin A.n → ℂ → ℝ, A.Cont d →
      A.I d = ∑ k, A.I (fun i w => ρ k ((A.c i).symm w) * d i w) := by
    intro d hd
    rw [← A.I_sum Finset.univ _ (fun k _ => mulcont k d hd)]
    refine A.I_congr fun i w _ => ?_
    rw [← Finset.sum_mul, hsum1, one_mul]
  have local_k : ∀ k, A.I (fun i w => ρ k ((A.c i).symm w) * d1 i w) +
      A.I (fun i w => ρ k ((A.c i).symm w) * d2 i w) = -A.I (e k) := by
    intro k
    have eK : A.I (e k) = ∫ v in (A.c k).target, e k k v := by
      refine A.I_eq_chart (econf k) (ec k) k (tsupport (ρ k)) (hρK k) (hρ k) fun i w hw hn => ?_
      have : fderiv ℝ (ρ k ∘ (A.c i).symm) w = 0 := by
        rw [(A.vanish_near (ρ k) i hw hn).fderiv_eq]
        simp
      simp [he, grad, this]
    have s1 : ∀ d : Fin A.n → ℂ → ℝ, A.Conf d → A.Cont d →
        A.I (fun i w => ρ k ((A.c i).symm w) * d i w) =
          ∫ v in (A.c k).target, ρ k ((A.c k).symm v) * d k v := by
      intro d hd hc
      refine A.I_eq_chart (mulconf (ρ k) d hd) (mulcont k d hc) k (tsupport (ρ k)) (hρK k) (hρ k)
        fun i w _ hn => ?_
      simp only [image_eq_zero_of_nmem_tsupport hn, zero_mul]
    rw [s1 d1 d1conf d1c, s1 d2 d2conf d2c, eK]
    -- integrability on the chart of the localized terms
    have hKt : A.c k '' tsupport (ρ k) ⊆ (A.c k).target := by
      rintro _ ⟨z, hz, rfl⟩
      exact (A.c k).map_source (hρ k hz)
    have hKi : IsCompact (A.c k '' tsupport (ρ k)) :=
      (hρK k).image_of_continuousOn ((A.c k).continuousOn.mono (hρ k))
    have hzero : ∀ v ∈ (A.c k).target, v ∉ A.c k '' tsupport (ρ k) →
        (A.c k).symm v ∉ tsupport (ρ k) := fun v hv hn h' =>
      hn ⟨_, h', (A.c k).right_inv hv⟩
    have integ : ∀ f : ℂ → ℝ, ContinuousOn f (A.c k).target →
        (∀ v ∈ (A.c k).target, (A.c k).symm v ∉ tsupport (ρ k) → f v = 0) →
        IntegrableOn f (A.c k).target := by
      intro f hf hf0
      exact ((hf.mono hKt).integrableOn_compact hKi).of_forall_diff_eq_zero
        (A.c k).open_target.measurableSet fun v hv => hf0 v hv.1 (hzero v hv.1 hv.2)
    have i1 := integ (fun v => ρ k ((A.c k).symm v) * d1 k v) (mulcont k d1 d1c k)
      (fun v _ hn => by simp only [image_eq_zero_of_nmem_tsupport hn, zero_mul])
    have i2 := integ (fun v => ρ k ((A.c k).symm v) * d2 k v) (mulcont k d2 d2c k)
      (fun v _ hn => by simp only [image_eq_zero_of_nmem_tsupport hn, zero_mul])
    have i3 := integ (e k k) (ec k k) (fun v hv hn => by
      have : fderiv ℝ (ρ k ∘ (A.c k).symm) v = 0 := by
        rw [(A.vanish_near (ρ k) k hv hn).fderiv_eq]
        simp
      simp [he, grad, this])
    -- flat Green identity
    have hg : ContDiffOn ℝ ∞ (fun v => ρ k ((A.c k).symm v) * h ((A.c k).symm v))
        ((A.c k).target ∩ (A.c k).symm ⁻¹' O) :=
      ((hρs k k).mul (hhs k)).mono inter_subset_left
    have hKK : IsCompact (A.c k '' (tsupport (ρ k) ∩ tsupport h)) :=
      ((hρK k).inter_right (isClosed_tsupport h)).image_of_continuousOn
        ((A.c k).continuousOn.mono (inter_subset_left.trans (hρ k)))
    have hKKT : A.c k '' (tsupport (ρ k) ∩ tsupport h) ⊆
        (A.c k).target ∩ (A.c k).symm ⁻¹' O := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(A.c k).map_source (hρ k hz.1), ?_⟩
      rw [mem_preimage, (A.c k).left_inv (hρ k hz.1)]
      exact hsup hz.2
    have G := flat_green _ (hTo k) _ (F ∘ (A.c k).symm) hg (hFs k) _ hKK hKKT (fun v hv hn => by
      by_cases h1 : (A.c k).symm v ∈ tsupport (ρ k)
      · have h2 : (A.c k).symm v ∉ tsupport h := fun h2 =>
          hn ⟨_, ⟨h1, h2⟩, (A.c k).right_inv hv.1⟩
        rw [image_eq_zero_of_nmem_tsupport h2, mul_zero]
      · rw [image_eq_zero_of_nmem_tsupport h1, zero_mul])
    have G' : ∫ v in (A.c k).target,
        (ρ k ((A.c k).symm v) * d1 k v + ρ k ((A.c k).symm v) * d2 k v + e k k v) = 0 := by
      rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (A.c k).open_target.measurableSet
        (inter_subset_left (t := (A.c k).symm ⁻¹' O))]
      · rw [← G]
        refine setIntegral_congr_fun (hTo k).measurableSet fun v hv => ?_
        have hρd : DifferentiableAt ℝ (ρ k ∘ (A.c k).symm) v :=
          ((hρs k k).contDiffAt ((A.c k).open_target.mem_nhds hv.1)).differentiableAt (by simp)
        have hhd : DifferentiableAt ℝ (h ∘ (A.c k).symm) v :=
          ((hhs k).contDiffAt ((A.c k).open_target.mem_nhds hv.1)).differentiableAt (by simp)
        have hmul : fderiv ℝ (fun v => ρ k ((A.c k).symm v) * h ((A.c k).symm v)) v =
            ρ k ((A.c k).symm v) • fderiv ℝ (h ∘ (A.c k).symm) v +
              h ((A.c k).symm v) • fderiv ℝ (ρ k ∘ (A.c k).symm) v :=
          (hρd.hasFDerivAt.mul hhd.hasFDerivAt).fderiv
        simp only [hd1, hd2, he, grad, hmul, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
        ring
      · intro v hv
        have hn : (A.c k).symm v ∉ tsupport h := fun h' => hv.2 ⟨hv.1, hsup h'⟩
        obtain ⟨h1, h2⟩ := hh0 k v hv.1 hn
        simp [hd1, hd2, he, grad, h1, h2]
    have i12 : IntegrableOn (fun v => ρ k ((A.c k).symm v) * d1 k v +
        ρ k ((A.c k).symm v) * d2 k v) (A.c k).target := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2] at G'
    linarith
  have esum : ∑ k, A.I (e k) = 0 := by
    rw [← A.I_sum Finset.univ e (fun k _ => ec k)]
    have : A.I (fun i w => ∑ k, e k i w) = A.I (fun _ _ => 0) := by
      refine A.I_congr fun i w hw => ?_
      have hd : ∀ v : ℂ, ∑ k, fderiv ℝ (ρ k ∘ (A.c i).symm) w v = 0 := by
        intro v
        have h1 : HasFDerivAt (fun x => ∑ k, ρ k ((A.c i).symm x))
            (∑ k, fderiv ℝ (ρ k ∘ (A.c i).symm) w) w :=
          HasFDerivAt.sum fun k _ => (((hρs k i).contDiffAt
            ((A.c i).open_target.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
        have h2 : (fun x => ∑ k, ρ k ((A.c i).symm x)) = fun _ => (1 : ℝ) :=
          funext fun x => hsum1 _
        rw [h2] at h1
        have h3 := h1.unique (hasFDerivAt_const (1 : ℝ) w)
        have h4 := DFunLike.congr_fun h3 v
        simpa using h4
      simp only [he, grad]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hd 1, hd Complex.I]
      ring
    rw [this]
    simp [Atlas.I]
  refine ⟨d1c, d2c, ?_⟩
  rw [split d1 d1c, split d2 d2c, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun k _ => local_k k), Finset.sum_neg_distrib, esum, neg_zero]

end Atlas

end ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Surface

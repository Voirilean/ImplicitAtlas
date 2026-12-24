import ImplicitAtlas.Specs.Full.DM.RigidifiedNeighborhood
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Existence of rigidifications (Pardon Def. 9.1.3)

Every marked nodal curve admits finitely many further marks which no nontrivial
automorphism fixes. Pardon uses this without proof. The proof given here is
direct: by a length–area estimate, a holomorphic automorphism of the
normalization fixing a sufficiently dense finite set is close to the identity
in coordinates, and a Cauchy estimate then shows that it is the identity.
No compactness of families, uniformization or genus theory is used.
-/

noncomputable section
open Set Metric MeasureTheory Complex ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open scoped Manifold ContDiff Topology ENNReal Real

namespace ImplicitAtlas.Full.DM.Impl.TerminalAnalysis

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N]

/-- A finite atlas by coordinate discs of radius four whose unit discs cover. -/
structure DiscAtlas (N : Type) [TopologicalSpace N] [ChartedSpace ℂ N] where
  /-- The index set of the discs. -/
  J : Type
  /-- There are finitely many discs. -/
  [instFintype : Fintype J]
  /-- The coordinate disc. -/
  ψ : J → ℂ → N
  κ : J → N → ℂ
  κψ : ∀ j, ∀ w ∈ ball (0:ℂ) 4, κ j (ψ j w) = w
  cont : ∀ j, ContinuousOn (ψ j) (ball 0 4)
  openImage : ∀ j (U : Set ℂ), IsOpen U → U ⊆ ball 0 4 → IsOpen (ψ j '' U)
  holo : ∀ f : N → N, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f → ∀ i j (w : ℂ), w ∈ ball (0:ℂ) 4 →
    f (ψ i w) ∈ ψ j '' ball 0 4 → DifferentiableAt ℂ (fun z => κ j (f (ψ i z))) w
  cover : ∀ x : N, ∃ j, ∃ w ∈ ball (0:ℂ) 1, ψ j w = x

attribute [instance] DiscAtlas.instFintype

theorem exists_discAtlas : Nonempty (DiscAtlas N) := by
  have h : ∀ x : N, ∃ ρ : ℝ, 0 < ρ ∧
      closedBall (chartAt ℂ x x) (4 * ρ) ⊆ (chartAt ℂ x).target := by
    intro x
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartAt ℂ x).open_target _ (mem_chart_target ℂ x)
    exact ⟨r / 5, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose ρ hρ hsub using h
  have hρ0 : ∀ x, (ρ x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hρ x).ne'
  let P : N → ℂ → N := fun x w => (chartAt ℂ x).symm (chartAt ℂ x x + ρ x * w)
  have hmem : ∀ x, ∀ w ∈ ball (0:ℂ) 4, chartAt ℂ x x + ρ x * w ∈ (chartAt ℂ x).target := by
    intro x w hw
    apply hsub x
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hρ x).le, mul_comm]
    rw [mem_ball_zero_iff] at hw
    exact mul_le_mul_of_nonneg_right hw.le (hρ x).le
  have himg : ∀ x (U : Set ℂ), IsOpen U → U ⊆ ball 0 4 → IsOpen (P x '' U) := by
    intro x U hU hUs
    have e : P x '' U =
        (chartAt ℂ x).symm '' ((fun w => chartAt ℂ x x + ρ x * w) '' U) := by
      rw [image_image]
    rw [e]
    refine (chartAt ℂ x).symm.isOpen_image_of_subset_source ?_ ?_
    · have ho : IsOpenMap (fun w : ℂ => chartAt ℂ x x + ρ x * w) :=
        (isOpenMap_add_left _).comp (Homeomorph.mulLeft₀ _ (hρ0 x)).isOpenMap
      exact ho U hU
    · rintro z ⟨w, hw, rfl⟩
      exact hmem x w (hUs hw)
  have hx : ∀ x, x ∈ P x '' ball 0 1 := fun x =>
    ⟨0, mem_ball_self one_pos, by simp [P, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => P x '' ball 0 1)
    (fun x => himg x _ isOpen_ball (ball_subset_ball (by norm_num)))
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨{
    J := t
    ψ := fun j => P j.1
    κ := fun j y => (chartAt ℂ j.1 y - chartAt ℂ j.1 j.1) / ρ j.1
    κψ := fun j w hw => ?_
    cont := fun j => ?_
    openImage := fun j => himg j.1
    holo := fun f hf i j w hw hfw => ?_
    cover := fun x => ?_ }⟩
  · simp only [P]
    rw [(chartAt ℂ j.1).right_inv (hmem _ w hw), add_sub_cancel_left,
      mul_div_cancel_left₀ _ (hρ0 _)]
  · exact (chartAt ℂ j.1).continuousOn_symm.comp (Continuous.continuousOn (by fun_prop))
      (fun w hw => hmem _ w hw)
  · have hsrc : P i.1 w ∈ (chartAt ℂ i.1).source := (chartAt ℂ i.1).map_target (hmem _ w hw)
    have htgt : f (P i.1 w) ∈ (chartAt ℂ j.1).source := by
      obtain ⟨z, hz, e⟩ := hfw
      rw [← e]
      exact (chartAt ℂ j.1).map_target (hmem _ z hz)
    have h2 := ((contMDiffAt_iff_of_mem_source (x := i.1) (y := j.1) hsrc htgt).mp
      (hf (P i.1 w))).2
    simp only [mfld_simps] at h2
    rw [contDiffWithinAt_univ, (chartAt ℂ i.1).right_inv (hmem _ w hw)] at h2
    have h3 : DifferentiableAt ℂ (chartAt ℂ j.1 ∘ f ∘ (chartAt ℂ i.1).symm)
        (chartAt ℂ i.1 i.1 + ρ i.1 * w) := h2.differentiableAt le_top
    exact ((h3.comp w ((differentiableAt_const _).add
      (differentiableAt_id.const_mul _))).sub_const _).div_const _
  · obtain ⟨y, hy, w, hw, e⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨⟨y, hy⟩, w, hw, e⟩

namespace DiscAtlas

variable (A : DiscAtlas N)

theorem injOn (j : A.J) : InjOn (A.ψ j) (ball 0 4) := fun a ha b hb h => by
  rw [← A.κψ j a ha, h, A.κψ j b hb]

theorem eq_ψ_κ {j : A.J} {x : N} (h : x ∈ A.ψ j '' ball 0 4) :
    A.κ j x ∈ ball (0:ℂ) 4 ∧ A.ψ j (A.κ j x) = x := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [A.κψ j w hw]
  exact ⟨hw, rfl⟩

theorem isOpen_dom (A : DiscAtlas N) {f : N → N} (hf : Continuous f) (i j : A.J) :
    IsOpen (ball (0:ℂ) 4 ∩ (fun w => f (A.ψ i w)) ⁻¹' (A.ψ j '' ball 0 4)) :=
  (hf.comp_continuousOn (A.cont i)).isOpen_inter_preimage isOpen_ball
    (A.openImage j _ isOpen_ball Subset.rfl)

theorem isCompact_image (j : A.J) {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ ball 0 4) :
    IsCompact (A.ψ j '' K) :=
  hK.image_of_continuousOn ((A.cont j).mono h)

theorem isPreconnected_image (j : A.J) {K : Set ℂ} (hK : IsPreconnected K) (h : K ⊆ ball 0 4) :
    IsPreconnected (A.ψ j '' K) :=
  hK.image _ ((A.cont j).mono h)

/-- Transition maps are uniformly Lipschitz near points of overlap. -/
theorem transition : ∃ δ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ (i j : A.J) (w1 w2 : ℂ), ‖w1‖ ≤ 3 →
    ‖w2 - w1‖ ≤ δ → A.ψ i w1 ∈ A.ψ j '' closedBall 0 3 →
    A.ψ i w2 ∈ A.ψ j '' ball 0 4 ∧
      ‖A.κ j (A.ψ i w2) - A.κ j (A.ψ i w1)‖ ≤ C * ‖w2 - w1‖ := by
  have h34 : closedBall (0:ℂ) 3 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have hpair : ∀ p : A.J × A.J, ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (w1 w2 : ℂ), ‖w1‖ ≤ 3 →
      ‖w2 - w1‖ ≤ δ → A.ψ p.1 w1 ∈ A.ψ p.2 '' closedBall 0 3 →
      A.ψ p.1 w2 ∈ A.ψ p.2 '' ball 0 4 ∧
        ‖A.κ p.2 (A.ψ p.1 w2) - A.κ p.2 (A.ψ p.1 w1)‖ ≤ C * ‖w2 - w1‖ := by
    rintro ⟨i, j⟩
    set O := ball (0:ℂ) 4 ∩ (fun w => A.ψ i w) ⁻¹' (A.ψ j '' ball 0 4) with hOdef
    have hO : IsOpen O := A.isOpen_dom continuous_id i j
    set T := closedBall (0:ℂ) 3 ∩ A.ψ i ⁻¹' (A.ψ j '' closedBall 0 3) with hTdef
    have hTc : IsCompact T := by
      refine (isCompact_closedBall (0:ℂ) 3).of_isClosed_subset ?_ inter_subset_left
      exact ((A.cont i).mono h34).preimage_isClosed_of_isClosed Metric.isClosed_ball
        (A.isCompact_image j (isCompact_closedBall _ _) h34).isClosed
    have hTO : T ⊆ O := fun w hw => ⟨h34 hw.1, image_mono h34 hw.2⟩
    obtain ⟨δ, hδ, hsub⟩ := hTc.exists_cthickening_subset_open hO hTO
    have hd : DifferentiableOn ℂ (fun w => A.κ j (A.ψ i w)) O := fun w hw =>
      (A.holo id contMDiff_id i j w hw.1 hw.2).differentiableWithinAt
    obtain ⟨C, hC⟩ := (hTc.cthickening (r := δ)).exists_bound_of_continuousOn
      ((hd.analyticOnNhd hO).deriv.continuousOn.mono hsub)
    refine ⟨δ, hδ, max C 0, le_max_right _ _, fun w1 w2 h1 h2 h3 => ?_⟩
    have hw1 : w1 ∈ T := ⟨mem_closedBall_zero_iff.mpr h1, h3⟩
    have hball : closedBall w1 δ ⊆ cthickening δ T := closedBall_subset_cthickening hw1 δ
    have hw2 : w2 ∈ closedBall w1 δ := by rwa [mem_closedBall, dist_eq_norm]
    refine ⟨(hsub (hball hw2)).2, ?_⟩
    exact (convex_closedBall w1 δ).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hd x (hsub (hball hx))).differentiableAt (hO.mem_nhds (hsub (hball hx))))
      (fun x hx => (hC x (hball hx)).trans (le_max_left _ _))
      (mem_closedBall_self hδ.le) hw2
  choose δ hδ C hC H using hpair
  have hpos : (0:ℝ) < 1 + ∑ p, 1 / δ p :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => (one_div_pos.mpr (hδ p)).le)
  refine ⟨1 / (1 + ∑ p, 1 / δ p), one_div_pos.mpr hpos, 1 + ∑ p, C p,
    le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hC p), fun i j w1 w2 h1 h2 h3 => ?_⟩
  have hle : 1 / (1 + ∑ p, 1 / δ p) ≤ δ (i, j) := by
    rw [div_le_iff₀ hpos]
    have hs : 1 / δ (i, j) ≤ ∑ p, 1 / δ p :=
      Finset.single_le_sum (f := fun p => 1 / δ p)
        (fun p _ => (one_div_pos.mpr (hδ p)).le) (Finset.mem_univ (i, j))
    have := mul_le_mul_of_nonneg_left (hs.trans (le_add_of_nonneg_left zero_le_one)) (hδ (i, j)).le
    rwa [mul_one_div_cancel (hδ (i, j)).ne'] at this
  obtain ⟨hm, hb⟩ := H (i, j) w1 w2 h1 (h2.trans hle) h3
  refine ⟨hm, hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have : C (i, j) ≤ ∑ p, C p :=
    Finset.single_le_sum (f := C) (fun p _ => hC p) (Finset.mem_univ (i, j))
  linarith

/-! ### The length–area estimate -/

variable (φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N) (j : A.J) (a : ℂ)

/-- The local representative in chart `i`, in logarithmic coordinates about `a`. -/
def rep (i : A.J) (z : ℂ) : ℂ := A.κ i (φ (A.ψ j (a + exp z)))

/-- Where the local representative is defined. -/
def dom (i : A.J) : Set ℂ :=
  {z | a + exp z ∈ ball (0:ℂ) 4 ∧ φ (A.ψ j (a + exp z)) ∈ A.ψ i '' ball 0 4}

/-- The sum over charts of the squared derivatives. -/
def density (z : ℂ) : ℝ≥0∞ :=
  ∑ i, (A.dom φ j a i).indicator (fun u => ENNReal.ofReal (‖deriv (A.rep φ j a i) u‖ ^ 2)) z

theorem isOpen_dom_exp (i : A.J) : IsOpen (A.dom φ j a i) :=
  (A.isOpen_dom φ.continuous j i).preimage (continuous_const.add continuous_exp)

theorem differentiableOn_rep (i : A.J) : DifferentiableOn ℂ (A.rep φ j a i) (A.dom φ j a i) := by
  intro z hz
  have h := A.holo φ φ.contMDiff j i _ hz.1 hz.2
  exact (h.comp z ((differentiableAt_const a).add differentiableAt_exp)).differentiableWithinAt

theorem measurable_density : Measurable (A.density φ j a) :=
  Finset.measurable_sum _ fun i _ =>
    (((measurable_deriv _).norm.pow_const 2).ennreal_ofReal).indicator
      (A.isOpen_dom_exp φ j a i).measurableSet

theorem det_mul_complex (c : ℂ) :
    (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c)).det = Complex.normSq c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply]

/-- The area of the image of a strip is bounded independently of the automorphism. -/
theorem lintegral_density_le (s1 s2 : ℝ) :
    ∫⁻ z in {z : ℂ | z.re ∈ Ioo s1 s2 ∧ z.im ∈ Ioo (-π) π}, A.density φ j a z ≤
      Fintype.card A.J * volume (ball (0:ℂ) 4) := by
  set R := {z : ℂ | z.re ∈ Ioo s1 s2 ∧ z.im ∈ Ioo (-π) π} with hR
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hi : ∀ i, ∫⁻ z in R, (A.dom φ j a i).indicator
      (fun u => ENNReal.ofReal (‖deriv (A.rep φ j a i) u‖ ^ 2)) z ≤ volume (ball (0:ℂ) 4) := by
    intro i
    have hE := A.isOpen_dom_exp φ j a i
    rw [lintegral_indicator hE.measurableSet, Measure.restrict_restrict hE.measurableSet]
    set E := A.dom φ j a i ∩ R with hEdef
    have hEo : IsOpen E := hE.inter hRo
    have hinj : InjOn (A.rep φ j a i) E := by
      intro z hz z' hz' h
      have e1 := (A.eq_ψ_κ hz.1.2).2
      have e2 := (A.eq_ψ_κ hz'.1.2).2
      have h' : φ (A.ψ j (a + exp z)) = φ (A.ψ j (a + exp z')) := by
        rw [← e1, ← e2]
        exact congrArg (A.ψ i) h
      have h'' := A.injOn j hz.1.1 hz'.1.1 (φ.injective h')
      exact exp_inj_of_neg_pi_lt_of_le_pi hz.2.2.1 hz.2.2.2.le hz'.2.2.1 hz'.2.2.2.le
        (add_left_cancel h'')
    have hderiv : ∀ z ∈ E, HasFDerivWithinAt (A.rep φ j a i)
        (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (A.rep φ j a i) z))) E z := by
      intro z hz
      have hd := ((A.differentiableOn_rep φ j a i) z hz.1).differentiableAt (hE.mem_nhds hz.1)
      exact (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hcv := lintegral_abs_det_fderiv_eq_addHaar_image volume hEo.measurableSet hderiv hinj
    have habs : ∀ c : ℂ, |Complex.normSq c| = ‖c‖ ^ 2 := fun c => by
      rw [_root_.abs_of_nonneg (Complex.normSq_nonneg c), Complex.normSq_eq_abs,
        Complex.norm_eq_abs]
    simp only [det_mul_complex, habs] at hcv
    rw [hcv]
    refine measure_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (A.eq_ψ_κ hz.1.2).1
  unfold density
  rw [lintegral_finset_sum _ fun i _ => (((measurable_deriv _).norm.pow_const 2).ennreal_ofReal).indicator
    (A.isOpen_dom_exp φ j a i).measurableSet]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Some circle about `a` has a short image. -/
theorem exists_short_circle (s1 s2 ε : ℝ) (hε : 0 < ε)
    (hL : (Fintype.card A.J : ℝ≥0∞) * volume (ball (0:ℂ) 4) <
      ENNReal.ofReal (ε ^ 2 * (s2 - s1))) :
    ∃ s ∈ Ioo s1 s2,
      ∫⁻ θ in Ioo (-π) π, A.density φ j a ((s:ℂ) + (θ:ℂ) * I) ≤ ENNReal.ofReal (ε ^ 2) := by
  by_contra h
  push_neg at h
  apply absurd (A.lintegral_density_le φ j a s1 s2) (not_le.mpr ?_)
  refine lt_of_lt_of_le hL ?_
  have hF : ∫⁻ z in {z : ℂ | z.re ∈ Ioo s1 s2 ∧ z.im ∈ Ioo (-π) π}, A.density φ j a z =
      ∫⁻ s in Ioo s1 s2, ∫⁻ θ in Ioo (-π) π, A.density φ j a ((s:ℂ) + (θ:ℂ) * I) := by
    have hm := (A.measurable_density φ j a)
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← hmp.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹'
        {z : ℂ | z.re ∈ Ioo s1 s2 ∧ z.im ∈ Ioo (-π) π} = Ioo s1 s2 ×ˢ Ioo (-π) π := by
      ext p
      rfl
    have he : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1:ℂ) + (p.2:ℂ) * I := by
      intro p
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
    rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simp only [he]
    have hm2 : Measurable fun p : ℝ × ℝ => A.density φ j a ((p.1:ℂ) + (p.2:ℂ) * I) :=
      hm.comp (by fun_prop)
    exact lintegral_prod _ hm2.aemeasurable
  rw [hF]
  have hc : ∫⁻ _ in Ioo s1 s2, ENNReal.ofReal (ε ^ 2) = ENNReal.ofReal (ε ^ 2 * (s2 - s1)) := by
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  rw [← hc]
  exact setLIntegral_mono' measurableSet_Ioo fun s hs => (h s hs).le

/-- A circle with short image lies in a small coordinate disc. -/
theorem loop_mem (s ε : ℝ) (hε : 0 < ε) (hε1 : 4 * ε ≤ 1)
    (hball : ∀ θ : ℝ, a + exp ((s:ℂ) + (θ:ℂ) * I) ∈ ball (0:ℂ) 4)
    (hI : ∫⁻ θ in Ioo (-π) π, A.density φ j a ((s:ℂ) + (θ:ℂ) * I) ≤ ENNReal.ofReal (ε ^ 2))
    (i : A.J) (z0 : ℂ) (hz0 : z0 ∈ ball (0:ℂ) 1)
    (h0 : φ (A.ψ j (a + exp ((s:ℂ) + ((0:ℝ):ℂ) * I))) = A.ψ i z0) :
    ∀ θ ∈ Icc (-π) π,
      φ (A.ψ j (a + exp ((s:ℂ) + (θ:ℂ) * I))) ∈ A.ψ i '' closedBall z0 (4 * ε) := by
  set γ : ℝ → N := fun θ => φ (A.ψ j (a + exp ((s:ℂ) + (θ:ℂ) * I))) with hγ
  have hγc : Continuous γ :=
    φ.continuous.comp ((A.cont j).comp_continuous (by fun_prop) hball)
  set K := A.ψ i '' closedBall z0 (4 * ε) with hKdef
  have hz04 : closedBall z0 (4 * ε) ⊆ ball (0:ℂ) 4 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff] at hz0 ⊢
    have := norm_le_norm_add_norm_sub' w z0
    linarith
  have hKc : IsClosed K := (A.isCompact_image i (isCompact_closedBall _ _) hz04).isClosed
  have hKV : K ⊆ A.ψ i '' ball 0 4 := image_mono hz04
  have hz04' : z0 ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hz0
  have hγ0 : γ 0 = A.ψ i z0 := h0
  have hπ : π < 3.15 := Real.pi_lt_d2
  have key : ∀ t ∈ Ioo (-π) π, (∀ u ∈ uIcc 0 t, γ u ∈ A.ψ i '' ball 0 4) → γ t ∈ K := by
    intro t ht hV
    set g := A.rep φ j a i with hg
    set d : ℝ → ℂ := fun u => deriv g ((s:ℂ) + (u:ℂ) * I) with hd
    have hdom : ∀ u ∈ uIcc 0 t, (s:ℂ) + (u:ℂ) * I ∈ A.dom φ j a i := fun u hu =>
      ⟨hball u, hV u hu⟩
    have hder : ∀ u ∈ uIcc 0 t, HasDerivAt (fun v : ℝ => g ((s:ℂ) + (v:ℂ) * I)) (d u * I) u := by
      intro u hu
      have h1 := (((A.differentiableOn_rep φ j a i) _ (hdom u hu)).differentiableAt
        ((A.isOpen_dom_exp φ j a i).mem_nhds (hdom u hu))).hasDerivAt
      have h2 : HasDerivAt (fun v : ℂ => (s:ℂ) + v * I) I (u:ℂ) := by
        simpa using ((hasDerivAt_id (u:ℂ)).mul_const I).const_add (s:ℂ)
      exact (h1.comp (u:ℂ) h2).comp_ofReal
    have hdc : ContinuousOn d (uIcc 0 t) := by
      refine (((A.differentiableOn_rep φ j a i).analyticOnNhd
        (A.isOpen_dom_exp φ j a i)).deriv.continuousOn).comp
        (Continuous.continuousOn (by fun_prop)) hdom
    have hint : ∫ u in (0:ℝ)..t, d u * I = g ((s:ℂ) + (t:ℂ) * I) - g ((s:ℂ) + ((0:ℝ):ℂ) * I) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((hdc.mul continuousOn_const).intervalIntegrable)
    have hsub : uIoc (0:ℝ) t ⊆ Ioo (-π) π := by
      intro u hu
      have hπ0 := Real.pi_pos
      rcases le_total 0 t with h | h
      · rw [uIoc_of_le h] at hu
        exact ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 ht.2⟩
      · rw [uIoc_of_ge h] at hu
        exact ⟨lt_trans ht.1 hu.1, by linarith [hu.2]⟩
    have hi1 : IntegrableOn (fun u => ‖d u‖) (uIoc 0 t) :=
      (hdc.norm.integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
    have hi2 : IntegrableOn (fun u => ‖d u‖ ^ 2) (uIoc 0 t) :=
      ((hdc.norm.pow 2).integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
    have hsq : ∫ u in uIoc 0 t, ‖d u‖ ^ 2 ≤ ε ^ 2 := by
      have h1 : ENNReal.ofReal (∫ u in uIoc 0 t, ‖d u‖ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun u => by positivity)]
        refine le_trans (setLIntegral_mono' measurableSet_uIoc fun u hu => ?_)
          (le_trans (lintegral_mono_set hsub) hI)
        have hm : (s:ℂ) + (u:ℂ) * I ∈ A.dom φ j a i := hdom u (uIoc_subset_uIcc hu)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))
        rw [indicator_of_mem hm]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hbound : ‖g ((s:ℂ) + (t:ℂ) * I) - g ((s:ℂ) + ((0:ℝ):ℂ) * I)‖ ≤ 4 * ε := by
      rw [← hint]
      refine intervalIntegral.norm_integral_le_integral_norm_Ioc.trans ?_
      have hle : ∫ u in uIoc 0 t, ‖d u * I‖ ≤
          ∫ u in uIoc 0 t, (‖d u‖ ^ 2 / (2 * ε) + ε / 2) := by
        simp only [norm_mul, Complex.norm_I, mul_one]
        refine setIntegral_mono_on hi1 ((hi2.div_const _).add (integrableOn_const.mpr
          (Or.inr measure_Ioc_lt_top))) measurableSet_uIoc fun u _ => ?_
        have h2 : 0 ≤ (‖d u‖ - ε) ^ 2 / (2 * ε) := by positivity
        have h3 : (‖d u‖ - ε) ^ 2 / (2 * ε) = ‖d u‖ ^ 2 / (2 * ε) + ε / 2 - ‖d u‖ := by
          field_simp
          ring
        linarith
      refine hle.trans ?_
      have hvol : (volume (uIoc (0:ℝ) t)).toReal = |t| := by
        rw [uIoc, Real.volume_Ioc, max_sub_min_eq_abs, sub_zero,
          ENNReal.toReal_ofReal (abs_nonneg _)]
      rw [integral_add (hi2.div_const _) (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)),
        integral_div, setIntegral_const, hvol, smul_eq_mul]
      have htπ : |t| ≤ 3.15 := by
        rw [abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h4 : (∫ u in uIoc 0 t, ‖d u‖ ^ 2) / (2 * ε) ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hsq]
      have h5 : |t| * (ε / 2) ≤ 3.15 * (ε / 2) := by
        exact mul_le_mul_of_nonneg_right htπ (by positivity)
      linarith
    obtain ⟨w, hw, e⟩ := hV t right_mem_uIcc
    have hgt : g ((s:ℂ) + (t:ℂ) * I) = w := by
      show A.κ i (γ t) = w
      rw [← e, A.κψ i w hw]
    have hg0 : g ((s:ℂ) + ((0:ℝ):ℂ) * I) = z0 := by
      show A.κ i (γ 0) = z0
      rw [hγ0, A.κψ i z0 hz04']
    rw [hgt, hg0] at hbound
    exact ⟨w, by rwa [mem_closedBall, dist_eq_norm], e⟩
  have hV : ∀ t ∈ Ioo (-π) π, ∀ u ∈ uIcc 0 t, γ u ∈ A.ψ i '' ball 0 4 := by
    intro t ht u0 hu0
    by_contra hbad
    set Bad := uIcc 0 t ∩ γ ⁻¹' (A.ψ i '' ball 0 4)ᶜ with hBad
    have hBc : IsCompact Bad := isCompact_uIcc.inter_right
      ((A.openImage i _ isOpen_ball Subset.rfl).isClosed_compl.preimage hγc)
    obtain ⟨m, hm, hmin⟩ := hBc.exists_isMinOn ⟨u0, hu0, hbad⟩ continuous_abs.continuousOn
    have h0V : γ 0 ∈ A.ψ i '' ball 0 4 := ⟨z0, hz04', hγ0.symm⟩
    have hm0 : m ≠ 0 := fun h => hm.2 (h ▸ h0V)
    have htI : uIcc 0 t ⊆ Ioo (-π) π :=
      ordConnected_Ioo.uIcc_subset ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ ht
    have hbefore : ∀ u ∈ uIcc 0 m, |u| < |m| → γ u ∈ K := by
      intro u hu hlt
      have hut : uIcc 0 u ⊆ uIcc 0 t :=
        uIcc_subset_uIcc left_mem_uIcc (uIcc_subset_uIcc left_mem_uIcc hm.1 hu)
      refine key u (htI (hut right_mem_uIcc)) fun v hv => ?_
      by_contra hvb
      have h1 : |m| ≤ |v| := hmin ⟨hut hv, hvb⟩
      have h2 : |v| ≤ |u| := by
        have := abs_sub_left_of_mem_uIcc hv
        simpa using this
      exact absurd (lt_of_le_of_lt h2 hlt) (not_lt.mpr h1)
    have hmK : γ m ∈ K := by
      have hsubK : ∀ S : Set ℝ, S ⊆ γ ⁻¹' K → m ∈ closure S → γ m ∈ K := fun S hS hc =>
        closure_minimal hS (hKc.preimage hγc) hc
      rcases lt_or_gt_of_ne hm0 with h | h
      · refine hsubK (Ioc m 0) (fun u hu => hbefore u ?_ ?_) ?_
        · rw [uIcc_of_ge h.le]
          exact ⟨hu.1.le, hu.2⟩
        · rw [abs_of_nonpos hu.2, abs_of_neg h]
          linarith [hu.1]
        · rw [closure_Ioc h.ne]
          exact left_mem_Icc.mpr h.le
      · refine hsubK (Ico 0 m) (fun u hu => hbefore u ?_ ?_) ?_
        · rw [uIcc_of_le h.le]
          exact ⟨hu.1, hu.2.le⟩
        · rw [_root_.abs_of_nonneg hu.1, abs_of_pos h]
          exact hu.2
        · rw [closure_Ico h.ne]
          exact right_mem_Icc.mpr h.le
    exact hm.2 (hKV hmK)
  intro θ hθ
  have hIoo : Ioo (-π) π ⊆ γ ⁻¹' K := fun t ht => key t ht (hV t ht)
  have hcl := closure_minimal hIoo (hKc.preimage hγc)
  rw [closure_Ioo (by linarith [Real.pi_pos] : -π ≠ π)] at hcl
  exact hcl hθ

/-! ### Connectivity and the contraction step -/

/-- A component stays connected after removing a small closed coordinate disc. -/
theorem isPreconnected_diff_disc (i : A.J) (z0 : ℂ) (hz0 : z0 ∈ ball (0:ℂ) 1) (η : ℝ)
    (hη0 : 0 ≤ η) (hη : η < 1 / 2) :
    IsPreconnected (connectedComponent (A.ψ i z0) \ A.ψ i '' closedBall z0 η) := by
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ℂ N
  set K := connectedComponent (A.ψ i z0) with hK
  set B := A.ψ i '' closedBall z0 η with hB
  have hn : ∀ w : ℂ, ‖w - z0‖ < 1 / 2 → w ∈ ball (0:ℂ) 4 := by
    intro w hw
    rw [mem_ball_zero_iff] at hz0 ⊢
    have := norm_le_norm_add_norm_sub' w z0
    linarith
  have h12 : ball z0 (1/2) ⊆ ball (0:ℂ) 4 := fun w hw =>
    hn w (by rwa [mem_ball, dist_eq_norm] at hw)
  have hη4 : closedBall z0 η ⊆ ball (0:ℂ) 4 := (closedBall_subset_ball hη).trans h12
  have hz04 : z0 ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hz0
  have hK4 : A.ψ i '' ball 0 4 ⊆ K :=
    (A.isPreconnected_image i (convex_ball _ _).isPreconnected Subset.rfl).subset_connectedComponent
      ⟨z0, hz04, rfl⟩
  set ann := ball z0 (1/2) \ closedBall z0 η with hann
  have hannc : IsPreconnected ann := by
    have e : ann = (fun p : ℝ × ℝ => z0 + (p.1:ℂ) * exp ((p.2:ℂ) * I)) '' (Ioo η (1/2) ×ˢ univ) := by
      ext w
      constructor
      · rintro ⟨h1, h2⟩
        rw [mem_ball, dist_eq_norm] at h1
        rw [mem_closedBall, dist_eq_norm, not_le] at h2
        refine ⟨(‖w - z0‖, arg (w - z0)), ⟨⟨h2, h1⟩, mem_univ _⟩, ?_⟩
        show z0 + (‖w - z0‖:ℂ) * exp ((arg (w - z0):ℂ) * I) = w
        rw [Complex.norm_eq_abs, abs_mul_exp_arg_mul_I]
        ring
      · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
        have hr0 : 0 ≤ r := hη0.trans hr.1.le
        have hnorm : ‖z0 + (r:ℂ) * exp ((θ:ℂ) * I) - z0‖ = r := by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            Complex.norm_eq_abs, abs_exp_ofReal_mul_I, mul_one]
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, hnorm]
          exact hr.2
        · rw [mem_closedBall, dist_eq_norm, hnorm, not_le]
          exact hr.1
    rw [e]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
      (Continuous.continuousOn (by fun_prop))
  set Ann := A.ψ i '' ann with hAnn
  have hannsub : ann ⊆ ball (0:ℂ) 4 := diff_subset.trans h12
  have hAnnc : IsPreconnected Ann := A.isPreconnected_image i hannc hannsub
  have hAnnW : Ann ⊆ K \ B := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hK4 ⟨w, hannsub hw, rfl⟩, ?_⟩
    rintro ⟨v, hv, e⟩
    exact hw.2 (A.injOn i (hη4 hv) (hannsub hw) e ▸ hv)
  have hBc : IsClosed B := (A.isCompact_image i (isCompact_closedBall _ _) hη4).isClosed
  have hWo : IsOpen (K \ B) := isOpen_connectedComponent.sdiff hBc
  set m : ℝ := (η + 1/2) / 2 with hm
  have hbase : A.ψ i (z0 + (m:ℂ)) ∈ Ann := by
    have hm0 : 0 ≤ m := by rw [hm]; positivity
    have hnorm : ‖z0 + (m:ℂ) - z0‖ = m := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hm0]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball, dist_eq_norm, hnorm, hm]
      linarith
    · rw [mem_closedBall, dist_eq_norm, hnorm, not_le, hm]
      linarith
  refine isPreconnected_of_forall (A.ψ i (z0 + (m:ℂ))) fun y hy => ?_
  set C := connectedComponentIn (K \ B) y with hC
  have hCW : C ⊆ K \ B := connectedComponentIn_subset _ _
  have hyC : y ∈ C := mem_connectedComponentIn hy
  have hmeet : (C ∩ Ann).Nonempty := by
    by_contra h
    have hCo : IsOpen C := hWo.connectedComponentIn
    rcases (closure C ∩ B).eq_empty_or_nonempty with he | ⟨x, hxC, hxB⟩
    · have hclW : closure C ⊆ K \ B := by
        intro x hx
        refine ⟨closure_minimal (hCW.trans diff_subset) isClosed_connectedComponent hx, fun hxB => ?_⟩
        exact (he ▸ (⟨hx, hxB⟩ : x ∈ closure C ∩ B) : x ∈ (∅ : Set N))
      have hcc : IsClosed C := closure_subset_iff_isClosed.mp
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure hyC) hclW)
      have hKC : K ⊆ C := isPreconnected_connectedComponent.subset_isClopen ⟨hcc, hCo⟩
        ⟨y, hy.1, hyC⟩
      have hz0B : A.ψ i z0 ∈ B := ⟨z0, mem_closedBall_self hη0, rfl⟩
      exact (hCW (hKC mem_connectedComponent)).2 hz0B
    · obtain ⟨w, hw, rfl⟩ := hxB
      have hU : IsOpen (A.ψ i '' ball z0 (1/2)) := A.openImage i _ isOpen_ball h12
      have hxU : A.ψ i w ∈ A.ψ i '' ball z0 (1/2) := ⟨w, closedBall_subset_ball hη hw, rfl⟩
      obtain ⟨z, ⟨w', hw', rfl⟩, hzC⟩ := mem_closure_iff.mp hxC _ hU hxU
      refine h ⟨_, hzC, w', ⟨hw', fun hc => ?_⟩, rfl⟩
      exact (hCW hzC).2 ⟨w', hc, rfl⟩
  exact ⟨C ∪ Ann, union_subset hCW hAnnW, Or.inr hbase, Or.inl hyC,
    IsPreconnected.union' hmeet isPreconnected_connectedComponentIn hAnnc⟩

/-- Automorphisms fixing a dense enough set are uniformly close to the identity. -/
theorem near_id (τ : ℝ) (hτ : 0 < τ) : ∃ ε > (0:ℝ),
    ∀ φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N,
      (∀ j, ∀ a ∈ closedBall (0:ℂ) 2, ∃ b ∈ ball a ε, φ (A.ψ j b) = A.ψ j b) →
      ∀ j, ∀ a ∈ closedBall (0:ℂ) 2,
        φ (A.ψ j a) ∈ A.ψ j '' ball 0 4 ∧ ‖A.κ j (φ (A.ψ j a)) - a‖ ≤ τ := by
  obtain ⟨δ, hδ, C, hC, htr⟩ := A.transition
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  set η : ℝ := min (1/16) (min (δ/2) (τ / (4 * C))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη16 : η ≤ 1/16 := min_le_left _ _
  have hηδ : η ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hητ : η ≤ τ / (4 * C) := (min_le_right _ _).trans (min_le_right _ _)
  set r2 : ℝ := min (1/16) (min (δ/2) (min (1 / (16 * C)) (τ/2))) with hr2
  have hr20 : 0 < r2 :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hr16 : r2 ≤ 1/16 := min_le_left _ _
  have hrδ : r2 ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrC : r2 ≤ 1 / (16 * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrτ : r2 ≤ τ/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set ε0 : ℝ := η / 4 with hε0
  have hε00 : 0 < ε0 := by positivity
  set T : ℝ≥0∞ := (Fintype.card A.J : ℝ≥0∞) * volume (ball (0:ℂ) 4) with hT
  have hTtop : T ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  set s2 : ℝ := Real.log r2 with hs2
  set s1 : ℝ := s2 - (T.toReal + 1) / ε0 ^ 2 with hs1
  have hs12 : s1 < s2 := by
    have : 0 < (T.toReal + 1) / ε0 ^ 2 := div_pos (by positivity) (by positivity)
    exact sub_lt_self s2 this
  set r1 : ℝ := Real.exp s1 with hr1
  have hr10 : 0 < r1 := Real.exp_pos _
  have hr12 : r1 < r2 := by
    rw [hr1, ← Real.exp_log hr20]
    exact Real.exp_lt_exp.mpr hs12
  refine ⟨r1, hr10, fun φ hF j a ha => ?_⟩
  have ha2 : ‖a‖ ≤ 2 := mem_closedBall_zero_iff.mp ha
  have hL : T < ENNReal.ofReal (ε0 ^ 2 * (s2 - s1)) := by
    have e : ε0 ^ 2 * (s2 - s1) = T.toReal + 1 := by
      rw [hs1]
      field_simp
    rw [e]
    conv_lhs => rw [← ENNReal.ofReal_toReal hTtop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  obtain ⟨s, hs, hI⟩ := A.exists_short_circle φ j a s1 s2 ε0 hε00 hL
  set r : ℝ := Real.exp s with hr
  have hr1r : r1 < r := Real.exp_lt_exp.mpr hs.1
  have hrr2 : r < r2 := by
    rw [hr, ← Real.exp_log hr20]
    exact Real.exp_lt_exp.mpr hs.2
  have hr0 : 0 < r := Real.exp_pos _
  have hcirc : ∀ θ : ℝ, a + exp ((s:ℂ) + (θ:ℂ) * I) ∈ ball (0:ℂ) 4 := by
    intro θ
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    have e : ‖exp ((s:ℂ) + (θ:ℂ) * I)‖ = r := by
      rw [Complex.norm_eq_abs, abs_exp]
      simp [hr]
    rw [e]
    linarith
  obtain ⟨i, z0, hz0, h0⟩ := A.cover (φ (A.ψ j (a + exp ((s:ℂ) + ((0:ℝ):ℂ) * I))))
  have h4ε : 4 * ε0 = η := by rw [hε0]; ring
  have hloop := A.loop_mem φ j a s ε0 hε00 (by rw [h4ε]; linarith) hcirc hI i z0 hz0 h0.symm
  rw [h4ε] at hloop
  have hz01 : ‖z0‖ < 1 := mem_ball_zero_iff.mp hz0
  have hz04 : z0 ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hz0
  have hηb : closedBall z0 η ⊆ ball (0:ℂ) 4 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w z0
    linarith
  have har : closedBall a r ⊆ ball (0:ℂ) 4 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w a
    linarith
  set B := A.ψ i '' closedBall z0 η with hB
  set K := connectedComponent (A.ψ i z0) with hK
  have hK4 : A.ψ i '' ball 0 4 ⊆ K :=
    (A.isPreconnected_image i (convex_ball _ _).isPreconnected Subset.rfl).subset_connectedComponent
      ⟨z0, hz04, rfl⟩
  have hBK : B ⊆ K := (image_mono hηb).trans hK4
  have hsph : ∀ w ∈ sphere a r, φ (A.ψ j w) ∈ B := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have h := hloop (arg (w - a)) ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
    have e : a + exp ((s:ℂ) + (arg (w - a) : ℂ) * I) = w := by
      have e1 : exp (s:ℂ) = (Complex.abs (w - a) : ℂ) := by
        rw [← Complex.ofReal_exp, ← Complex.norm_eq_abs, hw]
      rw [exp_add, e1, abs_mul_exp_arg_mul_I]
      ring
    rwa [e] at h
  set O := φ '' (A.ψ j '' ball a r) with hO
  have hOo : IsOpen O := φ.toHomeomorph.isOpenMap _
    (A.openImage j _ isOpen_ball (ball_subset_closedBall.trans har))
  have hcl : closure O ⊆ O ∪ B := by
    have hc : IsClosed (φ '' (A.ψ j '' closedBall a r)) :=
      ((A.isCompact_image j (isCompact_closedBall _ _) har).image φ.continuous).isClosed
    refine (closure_minimal (image_mono (image_mono ball_subset_closedBall)) hc).trans ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [← ball_union_sphere] at hw
    rcases hw with hw | hw
    · exact Or.inl ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    · exact Or.inr (hsph w hw)
  have hOK : O ⊆ K := by
    have hc : IsPreconnected (φ '' (A.ψ j '' closedBall a r)) :=
      (A.isPreconnected_image j (convex_closedBall _ _).isPreconnected har).image _
        φ.continuous.continuousOn
    have hw : a + (r:ℂ) ∈ sphere a r := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    have hmem : φ (A.ψ j (a + (r:ℂ))) ∈ K := hBK (hsph _ hw)
    have h := hc.subset_connectedComponent
      (x := φ (A.ψ j (a + (r:ℂ)))) ⟨_, ⟨_, sphere_subset_closedBall hw, rfl⟩, rfl⟩
    rw [← connectedComponent_eq hmem] at h
    exact (image_mono (image_mono ball_subset_closedBall)).trans h
  have hOB : O ⊆ B := by
    have hdisj : ¬ ((K \ B) ∩ O).Nonempty := by
      intro hne
      have hsub : K \ B ⊆ O :=
        (A.isPreconnected_diff_disc i z0 hz0 η hη0.le (by linarith)).subset_of_closure_inter_subset
          hOo hne fun x hx => (hcl hx.1).resolve_right hx.2.2
      have hpt : ∀ c : ℂ, ‖c‖ ≤ 1/2 → ∃ b : ℂ, ‖b - c‖ < r1 ∧ ‖b‖ < 1 ∧
          φ (A.ψ i b) = A.ψ i b := by
        intro c hc
        obtain ⟨b, hb, hfix⟩ := hF i c (mem_closedBall_zero_iff.mpr (by linarith))
        rw [mem_ball, dist_eq_norm] at hb
        refine ⟨b, hb, ?_, hfix⟩
        have := norm_le_norm_add_norm_sub' b c
        linarith
      obtain ⟨b0, hb0, hn0, hf0⟩ := hpt 0 (by norm_num)
      obtain ⟨b1, hb1, hn1, hf1⟩ := hpt (1/2) (by norm_num)
      obtain ⟨b2, hb2, hn2, hf2⟩ := hpt (-(1/2)) (by norm_num)
      have h14 : ∀ b : ℂ, ‖b‖ < 1 → b ∈ ball (0:ℂ) 4 := fun b hb =>
        mem_ball_zero_iff.mpr (by linarith)
      have far : ∀ (c c' b b' : ℂ), 1/2 ≤ ‖c - c'‖ → ‖b - c‖ < r1 → ‖b' - c'‖ < r1 →
          3/8 ≤ ‖b - b'‖ := by
        intro c c' b b' hcc h h'
        have e : c - c' = (b - b') - (b - c) + (b' - c') := by ring
        have h3 := norm_add_le ((b - b') - (b - c)) (b' - c')
        have h4 := norm_sub_le (b - b') (b - c)
        rw [← e] at h3
        linarith
      have sepB : ∀ b b' : ℂ, ‖b‖ < 1 → ‖b'‖ < 1 → 3/8 ≤ ‖b - b'‖ →
          A.ψ i b ∈ B → A.ψ i b' ∈ B → False := by
        intro b b' hb hb' hfar h h'
        obtain ⟨v, hv, e⟩ := h
        obtain ⟨v', hv', e'⟩ := h'
        rw [A.injOn i (hηb hv) (h14 b hb) e] at hv
        rw [A.injOn i (hηb hv') (h14 b' hb') e'] at hv'
        rw [mem_closedBall, dist_eq_norm] at hv hv'
        have := norm_sub_le_norm_sub_add_norm_sub b z0 b'
        rw [norm_sub_rev z0 b'] at this
        linarith
      have sepP : ∀ b b' : ℂ, ‖b‖ < 1 → ‖b'‖ < 1 → 3/8 ≤ ‖b - b'‖ →
          A.ψ i b ∈ A.ψ j '' closedBall a r → A.ψ i b' ∈ A.ψ j '' closedBall a r → False := by
        intro b b' hb hb' hfar h h'
        obtain ⟨u, hu, e⟩ := h
        obtain ⟨u', hu', e'⟩ := h'
        rw [mem_closedBall, dist_eq_norm] at hu hu'
        have hu3 : ‖u‖ ≤ 3 := by
          have := norm_le_norm_add_norm_sub' u a
          linarith
        have huu : ‖u' - u‖ ≤ 2 * r := by
          have := norm_sub_le_norm_sub_add_norm_sub u' a u
          rw [norm_sub_rev a u] at this
          linarith
        have hmem : A.ψ j u ∈ A.ψ i '' closedBall 0 3 :=
          ⟨b, mem_closedBall_zero_iff.mpr (by linarith), e.symm⟩
        have h := (htr j i u u' hu3 (by linarith) hmem).2
        rw [e, e', A.κψ i b (h14 b hb), A.κψ i b' (h14 b' hb'), norm_sub_rev] at h
        have h8 : C * ‖u' - u‖ ≤ 1/8 := by
          have h9 : C * ‖u' - u‖ ≤ C * (2 * (1 / (16 * C))) :=
            mul_le_mul_of_nonneg_left (by linarith) hC0.le
          have h10 : C * (2 * (1 / (16 * C))) = 1/8 := by
            field_simp
            ring
          linarith
        linarith
      have f01 := far 0 (1/2) b0 b1 (by norm_num) hb0 hb1
      have f02 := far 0 (-(1/2)) b0 b2 (by norm_num) hb0 hb2
      have f12 := far (1/2) (-(1/2)) b1 b2 (by norm_num) hb1 hb2
      have out : ∀ b : ℂ, ‖b‖ < 1 → φ (A.ψ i b) = A.ψ i b → A.ψ i b ∉ B →
          A.ψ i b ∉ A.ψ j '' closedBall a r → False := by
        intro b hb hfix hB' hP
        have hq : A.ψ i b ∈ O := hsub ⟨hK4 ⟨b, h14 b hb, rfl⟩, hB'⟩
        obtain ⟨y, ⟨w, hw, rfl⟩, e⟩ := hq
        have e2 : A.ψ j w = A.ψ i b := φ.injective (e.trans hfix.symm)
        exact hP ⟨w, ball_subset_closedBall hw, e2⟩
      have c0 : A.ψ i b0 ∈ B ∨ A.ψ i b0 ∈ A.ψ j '' closedBall a r := by
        by_contra h
        rw [not_or] at h
        exact out b0 hn0 hf0 h.1 h.2
      have c1 : A.ψ i b1 ∈ B ∨ A.ψ i b1 ∈ A.ψ j '' closedBall a r := by
        by_contra h
        rw [not_or] at h
        exact out b1 hn1 hf1 h.1 h.2
      have c2 : A.ψ i b2 ∈ B ∨ A.ψ i b2 ∈ A.ψ j '' closedBall a r := by
        by_contra h
        rw [not_or] at h
        exact out b2 hn2 hf2 h.1 h.2
      rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
      all_goals first
        | exact sepB b0 b1 hn0 hn1 f01 c0 c1
        | exact sepB b0 b2 hn0 hn2 f02 c0 c2
        | exact sepB b1 b2 hn1 hn2 f12 c1 c2
        | exact sepP b0 b1 hn0 hn1 f01 c0 c1
        | exact sepP b0 b2 hn0 hn2 f02 c0 c2
        | exact sepP b1 b2 hn1 hn2 f12 c1 c2
    intro y hy
    by_contra hyB
    exact hdisj ⟨y, ⟨hOK hy, hyB⟩, hy⟩
  obtain ⟨b, hb, hfix⟩ := hF j a ha
  have hbr : b ∈ ball a r := ball_subset_ball hr1r.le hb
  rw [mem_ball, dist_eq_norm] at hb
  have hq : A.ψ j b ∈ B := hOB ⟨_, ⟨b, hbr, rfl⟩, hfix⟩
  have hp : φ (A.ψ j a) ∈ B := hOB ⟨_, ⟨a, mem_ball_self hr0, rfl⟩, rfl⟩
  obtain ⟨w1, hw1, e1⟩ := hq
  obtain ⟨w2, hw2, e2⟩ := hp
  rw [mem_closedBall, dist_eq_norm] at hw1 hw2
  have hb3 : ‖b‖ ≤ 3 := by
    have := norm_le_norm_add_norm_sub' b a
    linarith
  have hw13 : ‖w1‖ ≤ 3 := by
    have := norm_le_norm_add_norm_sub' w1 z0
    linarith
  have hw21 : ‖w2 - w1‖ ≤ 2 * η := by
    have := norm_sub_le_norm_sub_add_norm_sub w2 z0 w1
    rw [norm_sub_rev z0 w1] at this
    linarith
  have h := htr i j w1 w2 hw13 (by linarith)
    ⟨b, mem_closedBall_zero_iff.mpr hb3, e1.symm⟩
  rw [e2, e1, A.κψ j b (mem_ball_zero_iff.mpr (by linarith))] at h
  refine ⟨h.1, ?_⟩
  have h2 : C * ‖w2 - w1‖ ≤ τ/2 := by
    have h3 : C * ‖w2 - w1‖ ≤ C * (2 * (τ / (4 * C))) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0.le
    have h4 : C * (2 * (τ / (4 * C))) = τ/2 := by
      field_simp
      ring
    linarith
  have h5 := norm_sub_le_norm_sub_add_norm_sub (A.κ j (φ (A.ψ j a))) b a
  linarith [h.2]

/-- Automorphisms fixing a dense enough set are the identity. -/
theorem eq_id_of_dense : ∃ ε > (0:ℝ), ∀ φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N,
    (∀ j, ∀ a ∈ closedBall (0:ℂ) 2, ∃ b ∈ ball a ε, φ (A.ψ j b) = A.ψ j b) →
    ∀ x, φ x = x := by
  obtain ⟨δ, hδ, C, hC, htr⟩ := A.transition
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  set τ : ℝ := min δ 1 with hτ
  have hτ0 : 0 < τ := lt_min hδ one_pos
  obtain ⟨ε1, hε1, hnear⟩ := A.near_id τ hτ0
  set ε : ℝ := min ε1 (min (1/4) (1 / (8 * C))) with hε
  have hε0 : 0 < ε := lt_min hε1 (lt_min (by norm_num) (by positivity))
  have hε4 : ε ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, fun φ hF => ?_⟩
  have hn := hnear φ fun j a ha => by
    obtain ⟨b, hb, h⟩ := hF j a ha
    exact ⟨b, ball_subset_ball (min_le_left _ _) hb, h⟩
  set g : A.J → ℂ → ℂ := fun j w => A.κ j (φ (A.ψ j w)) - w with hg
  have step : ∀ M : ℝ, 0 ≤ M → M ≤ τ → (∀ i, ∀ w ∈ ball (0:ℂ) 1, ‖g i w‖ ≤ M) →
      ∀ j, ∀ w ∈ ball (0:ℂ) 1, ‖g j w‖ ≤ M/2 := by
    intro M hM0 hMτ hM j w hw
    have hcl : ∀ z ∈ closedBall (0:ℂ) (3/2), ‖g j z‖ ≤ C * M := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      obtain ⟨i, w', hw', e⟩ := A.cover (A.ψ j z)
      have hw'1 : ‖w'‖ < 1 := mem_ball_zero_iff.mp hw'
      have h1 := (hn i w' (mem_closedBall_zero_iff.mpr (by linarith))).1
      have e2 := (A.eq_ψ_κ h1).2
      have hgi : ‖A.κ i (φ (A.ψ i w')) - w'‖ ≤ M := hM i w' hw'
      have h := (htr i j w' (A.κ i (φ (A.ψ i w'))) (by linarith)
        (hgi.trans (hMτ.trans (min_le_left _ _)))
        ⟨z, mem_closedBall_zero_iff.mpr (by linarith), e.symm⟩).2
      have hgi' : ‖A.κ i (φ (A.ψ j z)) - w'‖ ≤ M := by
        rw [← e]; exact hgi
      rw [e2, e, A.κψ j z (mem_ball_zero_iff.mpr (by linarith))] at h
      exact h.trans (mul_le_mul_of_nonneg_left hgi' hC0.le)
    have hd : DifferentiableOn ℂ (g j) (ball 0 2) := by
      intro z hz
      have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.mp hz
      have h1 := (hn j z (mem_closedBall_zero_iff.mpr hz2.le)).1
      have h2 := A.holo φ φ.contMDiff j j z (mem_ball_zero_iff.mpr (by linarith)) h1
      exact (h2.sub differentiableAt_id).differentiableWithinAt
    have h54 : ∀ z ∈ closedBall (0:ℂ) (5/4), ‖deriv (g j) z‖ ≤ C * M / (1/4) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hsub : closedBall z (1/4) ⊆ ball (0:ℂ) 2 := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm] at hu
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' u z
        linarith
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
        ⟨hd.mono (ball_subset_closedBall.trans hsub), ?_⟩ fun u hu => hcl u ?_
      · rw [closure_ball z (by norm_num : (1/4 : ℝ) ≠ 0)]
        exact hd.continuousOn.mono hsub
      · rw [mem_sphere, dist_eq_norm] at hu
        rw [mem_closedBall_zero_iff]
        have := norm_le_norm_add_norm_sub' u z
        linarith
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    obtain ⟨b, hb, hfix⟩ := hF j w (mem_closedBall_zero_iff.mpr (by linarith))
    rw [mem_ball, dist_eq_norm] at hb
    have hb54 : ‖b‖ ≤ 5/4 := by
      have := norm_le_norm_add_norm_sub' b w
      linarith
    have hgb : g j b = 0 := by
      simp only [hg]
      rw [hfix, A.κψ j b (mem_ball_zero_iff.mpr (by linarith)), sub_self]
    have hlip := (convex_closedBall (0:ℂ) (5/4)).norm_image_sub_le_of_norm_deriv_le
      (f := g j) (C := C * M / (1/4))
      (fun x hx => by
        have hx2 : x ∈ ball (0:ℂ) 2 := closedBall_subset_ball (by norm_num) hx
        exact (hd x hx2).differentiableAt (isOpen_ball.mem_nhds hx2))
      h54 (x := b) (y := w) (mem_closedBall_zero_iff.mpr hb54)
      (mem_closedBall_zero_iff.mpr (by linarith))
    rw [hgb, sub_zero, norm_sub_rev w b] at hlip
    refine hlip.trans ?_
    have h8 : C * M / (1/4) * ‖b - w‖ ≤ C * M / (1/4) * (1 / (8 * C)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : C * M / (1/4) * (1 / (8 * C)) = M/2 := by
      field_simp
      ring
    linarith
  have hgeo : ∀ n : ℕ, ∀ j, ∀ w ∈ ball (0:ℂ) 1, ‖g j w‖ ≤ τ * (1/2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro j w hw
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      simpa [hg] using (hn j w (mem_closedBall_zero_iff.mpr (by linarith))).2
    | succ n ih =>
      intro j w hw
      have hpow : ((1:ℝ)/2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h := step (τ * (1/2) ^ n) (by positivity)
        (mul_le_of_le_one_right hτ0.le hpow) ih j w hw
      refine h.trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  intro x
  obtain ⟨j, w, hw, rfl⟩ := A.cover x
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzero : g j w = 0 := by
    by_contra h
    have hpos : 0 < ‖g j w‖ := norm_pos_iff.mpr h
    obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (div_pos hpos hτ0) (by norm_num : (1:ℝ)/2 < 1)
    have h1 := hgeo n j w hw
    rw [lt_div_iff₀ hτ0, mul_comm] at hn'
    linarith
  have h1 := (hn j w (mem_closedBall_zero_iff.mpr (by linarith))).1
  have e := (A.eq_ψ_κ h1).2
  rw [sub_eq_zero.mp hzero] at e
  exact e.symm

end DiscAtlas

/-- Finitely many points outside a given finite set pin down every automorphism. -/
theorem exists_finite_rigid (B : Set N) (hB : B.Finite) :
    ∃ F : Set N, F.Finite ∧ Disjoint F B ∧
      ∀ φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N, (∀ x ∈ F, φ x = x) → ∀ x, φ x = x := by
  obtain ⟨A⟩ := exists_discAtlas (N := N)
  obtain ⟨ε, hε, h⟩ := A.eq_id_of_dense
  set ε' : ℝ := min ε 1 / 2 with hε'
  have hε'0 : 0 < ε' := by
    have : 0 < min ε 1 := lt_min hε one_pos
    positivity
  obtain ⟨t, ht2, htf, hcov⟩ := finite_approx_of_totallyBounded
    (isCompact_closedBall (0:ℂ) 2).totallyBounded ε' hε'0
  have hchoose : ∀ (j : A.J) (c : t), ∃ b : ℂ, b ∈ ball (c:ℂ) ε' ∧ A.ψ j b ∉ B := by
    intro j c
    have hsub : ball (c:ℂ) ε' ⊆ ball 0 4 := by
      intro u hu
      have hc := mem_closedBall_zero_iff.mp (ht2 c.2)
      rw [mem_ball, dist_eq_norm] at hu
      rw [mem_ball_zero_iff]
      have h1 := norm_le_norm_add_norm_sub' u (c:ℂ)
      have h2 : ε' ≤ 1/2 := by
        have := min_le_right ε 1
        rw [hε']
        linarith
      linarith
    have hinf : (A.ψ j '' ball (c:ℂ) ε').Infinite :=
      (infinite_of_mem_nhds (c:ℂ) (ball_mem_nhds _ hε'0)).image ((A.injOn j).mono hsub)
    obtain ⟨y, ⟨b, hb, rfl⟩, hy⟩ := (hinf.diff hB).nonempty
    exact ⟨b, hb, hy⟩
  choose b hb hbB using hchoose
  haveI : Finite t := htf
  refine ⟨range fun p : A.J × t => A.ψ p.1 (b p.1 p.2), finite_range _, ?_, fun φ hφ => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩
    exact hbB p.1 p.2
  · refine h φ fun j a ha => ?_
    obtain ⟨c, hc, hac⟩ := mem_iUnion₂.mp (hcov ha)
    refine ⟨b j ⟨c, hc⟩, ?_, hφ _ ⟨(j, ⟨c, hc⟩), rfl⟩⟩
    have h1 := hb j ⟨c, hc⟩
    rw [mem_ball] at h1 hac ⊢
    have h2 := dist_triangle (b j ⟨c, hc⟩) c a
    rw [dist_comm c a] at h2
    have h3 : ε' + ε' ≤ ε := by
      have := min_le_left ε 1
      rw [hε']
      linarith
    change dist (b j ⟨c, hc⟩) c < ε' at h1
    linarith

/-- **Def. 9.1.3**: every marked nodal curve admits a rigidification. -/
theorem rigidificationExistence :
    ∀ (g n : ℕ) (C : MarkedCurve g n), Nonempty (Rigidification C) := by
  intro g n Γ
  haveI : IsManifold 𝓘(ℂ, ℂ) ω Γ.curve.N := Γ.curve.instManifoldN
  set B : Set Γ.curve.N := Γ.curve.branchPoints ∪ Γ.curve.ν ⁻¹' range Γ.mark with hBdef
  have hbranch : Γ.curve.branchPoints.Finite := by
    have hsub : Γ.curve.branchPoints ⊆ ⋃ c ∈ Γ.curve.nodes, Γ.curve.ν ⁻¹' {c} := by
      rintro x ⟨y, hne, he⟩
      exact mem_iUnion₂.mpr ⟨Γ.curve.ν x, ⟨x, y, hne, rfl, he.symm⟩, rfl⟩
    refine (Set.Finite.biUnion Γ.curve.nodes_finite fun c hc => ?_).subset hsub
    exact Set.finite_of_ncard_ne_zero (by rw [Γ.curve.fibre_ncard_of_mem_nodes hc]; decide)
  have hmarks : (Γ.curve.ν ⁻¹' range Γ.mark).Finite := by
    have e : Γ.curve.ν ⁻¹' range Γ.mark = ⋃ i, Γ.curve.ν ⁻¹' {Γ.mark i} := by
      ext x
      simp [eq_comm]
    rw [e]
    exact finite_iUnion fun i =>
      Set.finite_of_ncard_ne_zero (by rw [Γ.mark_fibre_ncard i]; decide)
  obtain ⟨F, hF, hdisj, hrig⟩ := exists_finite_rigid B (hbranch.union hmarks)
  haveI : Fintype F := hF.fintype
  set ℓ := Fintype.card F with hℓ
  let f : Fin ℓ → Γ.curve.N := fun k => ((Fintype.equivFin F).symm k : Γ.curve.N)
  have hfB : ∀ k, f k ∉ B := fun k =>
    disjoint_left.mp hdisj ((Fintype.equivFin F).symm k).2
  have hf_inj : Function.Injective f := fun k k' h =>
    (Fintype.equivFin F).symm.injective (Subtype.ext h)
  have hone : ∀ k x, Γ.curve.ν x = Γ.curve.ν (f k) → x = f k := by
    intro k x h
    by_contra hne
    exact hfB k (Or.inl ⟨x, Ne.symm hne, h.symm⟩)
  let y : Fin ℓ → Γ.curve.C := fun k => Γ.curve.ν (f k)
  have hy_inj : Function.Injective y := fun k k' h => hf_inj (hone k' (f k) h)
  have hy_mark : ∀ i k, Γ.mark i ≠ y k := fun i k h => hfB k (Or.inr ⟨i, h⟩)
  have hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm) := by
    refine ⟨(Γ.legal.1.sum_elim hy_inj hy_mark).comp finSumFinEquiv.symm.injective, fun i => ?_⟩
    rintro ⟨u, v, huv, hu, hv⟩
    simp only [Function.comp_apply] at hu hv
    rcases h : finSumFinEquiv.symm i with i' | k
    · rw [h] at hu hv
      exact Γ.legal.2 i' ⟨u, v, huv, hu, hv⟩
    · rw [h] at hu hv
      exact huv ((hone k u hu).trans (hone k v hv).symm)
  refine ⟨⟨ℓ, y, hy, ⟨fun σ τ => ?_⟩⟩⟩
  have key : ∀ σ : automorphismGroup (markedRelation g (n + ℓ)) (addMarks Γ ℓ y hy),
      ∀ c : Γ.curve.C, σ.1 c = c := by
    intro σ c
    obtain ⟨e, he⟩ := Set.mem_range.1 σ.2.1
    have hfix : ∀ x ∈ F, e.lift x = x := by
      intro x hx
      obtain ⟨k, hk⟩ : ∃ k, f k = x :=
        ⟨Fintype.equivFin F ⟨x, hx⟩, by simp [f]⟩
      have hm := σ.2.2 (finSumFinEquiv (Sum.inr k))
      have hmk : (addMarks Γ ℓ y hy).mark (finSumFinEquiv (Sum.inr k)) = y k :=
        addMarks_new Γ ℓ y hy k
      change σ.1 ((addMarks Γ ℓ y hy).mark (finSumFinEquiv (Sum.inr k))) =
        (addMarks Γ ℓ y hy).mark (finSumFinEquiv (Sum.inr k)) at hm
      rw [hmk, ← he] at hm
      have h2 : Γ.curve.ν (e.lift (f k)) = Γ.curve.ν (f k) := (e.hom_ν (f k)).symm.trans hm
      rw [← hk]
      exact hone k _ h2
    have hid := hrig e.lift hfix
    obtain ⟨x, rfl⟩ := Γ.curve.ν_surjective c
    have h3 : e.hom (Γ.curve.ν x) = Γ.curve.ν x := by
      refine (e.hom_ν x).trans ?_
      exact congrArg Γ.curve.ν (hid x)
    rw [← he]
    exact h3
  exact Subtype.ext (Equiv.ext fun c => (key σ c).trans (key τ c).symm)

end ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
end

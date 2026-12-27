import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
import ImplicitAtlas.Specs.Full.GW.GromovRegularitySteps
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Basic

/-!
# Regularity at a puncture: passage to a chart

The energy bound becomes a derivative bound in the chart at `u 0`, because the taming
form is uniformly positive on a compact neighbourhood.  The two analytic steps of
`GromovRegularitySteps` then give smoothness at the origin.
-/

noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Basic

open Set Filter Metric ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_comp_scale (f : ℂ → F) (s : ℝ) (z : ℂ) (hf : DifferentiableAt ℝ f (s • z)) :
    fderiv ℝ (fun x => f (s • x)) z = s • fderiv ℝ f (s • z) := by
  have h : HasFDerivAt (fun x => f (s • x))
      ((fderiv ℝ f (s • z)).comp (s • ContinuousLinearMap.id ℝ ℂ)) z :=
    hf.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul s)
  rw [h.fderiv]
  ext a
  simp

theorem norm_le_of_apply (L : ℂ →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C) (h1 : ‖L 1‖ ≤ C)
    (C' : ℝ) (hC' : 0 ≤ C') (hI : ‖L Complex.I‖ ≤ C') : ‖L‖ ≤ C + C' := by
  refine L.opNorm_le_bound (by positivity) fun a => ?_
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have hL : L a = a.re • L 1 + a.im • L Complex.I := by
    conv_lhs => rw [ha]
    rw [map_add, L.map_smul, L.map_smul]
  rw [hL]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_comm C]
    exact mul_le_mul (Complex.abs_re_le_abs a) h1 (norm_nonneg _) (norm_nonneg _)
  · rw [mul_comm C']
    exact mul_le_mul (Complex.abs_im_le_abs a) hI (norm_nonneg _) (norm_nonneg _)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X]

theorem omega_congr (M : ClosedSymplectic E X) {x y : X} (h : x = y) (a b : E) :
    M.symp.omega x a b = M.symp.omega y a b := by
  subst h
  rfl

theorem endo_congr {M : ClosedSymplectic E X} (J : TameJ M) {x y : X} (h : x = y) (a : E) :
    (J.ac.endo x a : E) = J.ac.endo y a := by
  subst h
  rfl

set_option maxHeartbeats 1000000 in
theorem reduce (hA : PunctureRegularityC1) (hB : C1SolutionSmooth)
    (M : ClosedSymplectic E X) (J : TameJ M)
    (u : ℂ → X) (hu : ContinuousOn u (ball 0 1)) (hol : HolomorphicOn J u (ball 0 1 \ {0}))
    (hdec : ∃ K α ρ : ℝ, 0 < α ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → energyDensity J u z ≤ K * ‖z‖ ^ (α - 2)) :
    HolomorphicOn J u (ball 0 1) := by
  haveI := M.symp.manifold
  haveI : FiniteDimensional ℝ E := M.symp.finite
  obtain ⟨K, α, ρ, hα, hρ, hρ1, hK⟩ := hdec
  obtain ⟨p, hp⟩ : ∃ p, p = u 0 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = extChartAt 𝓘(ℝ, E) p := ⟨_, rfl⟩
  have hVo : IsOpen φ.target := hφ ▸ isOpen_extChartAt_target p
  have hSo : IsOpen φ.source := hφ ▸ isOpen_extChartAt_source p
  have hsrc : φ.source = (chartAt E p).source := by rw [hφ, extChartAt_source]
  have hps : p ∈ φ.source := hφ ▸ mem_extChartAt_source p
  have hcφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [hsrc, hφ]
    exact contMDiffOn_extChartAt
  have hcψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target := by
    rw [hφ]
    exact contMDiffOn_extChartAt_symm p
  have hdφ : ∀ x ∈ φ.source, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := fun x hx =>
    (hcφ.contMDiffAt (hSo.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdψ : ∀ y ∈ φ.target, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y := fun y hy =>
    (hcψ.contMDiffAt (hVo.mem_nhds hy)).mdifferentiableAt (by simp)
  obtain ⟨D, hD⟩ : ∃ D : X → (E →L[ℝ] E), ∀ x, D x = chartD p x := ⟨_, fun _ => rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : E → (E →L[ℝ] E),
      ∀ y, D' y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y := ⟨_, fun _ => rfl⟩
  have hDval : ∀ x, D x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := fun x => by
    rw [hD, hφ]
    rfl
  -- the two chart derivatives are inverse to each other
  have hDD' : ∀ y ∈ φ.target, ∀ w : E, D (φ.symm y) (D' y w) = w := by
    intro y hy w
    have hev : (φ ∘ φ.symm) =ᶠ[𝓝 y] id := by
      filter_upwards [hVo.mem_nhds hy] with z hz
      exact φ.right_inv hz
    have h1 := mfderiv_comp y (hdφ _ (φ.map_target hy)) (hdψ y hy)
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    have h2 := DFunLike.congr_fun h1 w
    rw [hDval, hD']
    exact h2.symm
  have hD'D : ∀ x ∈ φ.source, ∀ w : E, D' (φ x) (D x w) = w := by
    intro x hx w
    have hev : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := by
      filter_upwards [hSo.mem_nhds hx] with z hz
      exact φ.left_inv hz
    have hy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) := hdψ _ (φ.map_source hx)
    have h1 := mfderiv_comp x hy (hdφ x hx)
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    have h2 := DFunLike.congr_fun h1 w
    rw [hDval, hD']
    exact h2.symm
  obtain ⟨A, hAdef⟩ : ∃ A : E → (E →L[ℝ] E), A = chartRep J.ac.endo p := ⟨_, rfl⟩
  have hAs : ContDiffOn ℝ ∞ A φ.target := by
    rw [hAdef, hφ]
    exact contDiffOn_chartRep J.ac.endo J.smooth p
  have hAap : ∀ y (w : E), A y w = D (φ.symm y) (J.ac.endo (φ.symm y) (D' y w)) := by
    intro y w
    rw [hAdef, hD, hD', hφ]
    rfl
  have hD'A : ∀ y ∈ φ.target, ∀ w : E, D' y (A y w) = J.ac.endo (φ.symm y) (D' y w) := by
    intro y hy w
    have h := hD'D (φ.symm y) (φ.map_target hy) (J.ac.endo (φ.symm y) (D' y w))
    rw [φ.right_inv hy] at h
    rw [hAap]
    exact h
  have hsq : ∀ y ∈ φ.target, ∀ w : E, A y (A y w) = -w := by
    intro y hy w
    rw [hAap y (A y w), hD'A y hy w]
    have h : (J.ac.endo (φ.symm y) (J.ac.endo (φ.symm y) (D' y w)) : E) = -(D' y w) :=
      J.ac.sq (φ.symm y) (D' y w)
    rw [h, map_neg, hDD' y hy w]
  -- a compact coordinate neighbourhood of `u 0`
  obtain ⟨δ, hδ, hδV⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hVo.mem_nhds (φ.map_source hps))
  -- uniform positivity of the taming form
  obtain ⟨Bf, hBf⟩ : ∃ Bf : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ y a b,
      Bf y a b = AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y a b := by
    refine ⟨fun y => LinearMap.compl₁₂ (M.symp.omega ((extChartAt 𝓘(ℝ, E) p).symm y))
      (show E →ₗ[ℝ] E from (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (extChartAt 𝓘(ℝ, E) p).target y).toLinearMap)
      (show E →ₗ[ℝ] E from (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (extChartAt 𝓘(ℝ, E) p).target y).toLinearMap), fun y a b => rfl⟩
  have hBom : ∀ y ∈ φ.target, ∀ a b : E,
      Bf y a b = M.symp.omega (φ.symm y) (D' y a) (D' y b) := by
    intro y hy a b
    rw [hBf]
    unfold AN.chartTwoForm
    subst hφ
    simp only
    rw [mfderivWithin_of_isOpen hVo hy, ← hD']
    rfl
  have hBc : ∀ a b : E, ContinuousOn (fun y => Bf y a b) φ.target := by
    intro a b
    have h := (M.symp.smooth p a b).continuousOn
    rw [← hφ] at h
    exact h.congr fun y _ => hBf y a b
  obtain ⟨n, bs⟩ : ∃ n, Nonempty (Basis (Fin n) ℝ E) :=
    ⟨_, ⟨Module.finBasis ℝ E⟩⟩
  obtain ⟨bs⟩ := bs
  have hexp : ∀ y (a b : E), Bf y a b =
      ∑ i, ∑ j, bs.repr a i * (bs.repr b j * Bf y (bs i) (bs j)) := by
    intro y a b
    have h1 : Bf y a b = ∑ i, bs.repr a i * Bf y (bs i) b := by
      conv_lhs => rw [← bs.sum_repr a]
      rw [map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h2 : ∀ i, Bf y (bs i) b = ∑ j, bs.repr b j * Bf y (bs i) (bs j) := fun i => by
      conv_lhs => rw [← bs.sum_repr b]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [h2, Finset.mul_sum]
  have hAc : ContinuousOn A (closedBall (φ p) δ) := hAs.continuousOn.mono hδV
  obtain ⟨c, hc, hpos⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ closedBall (φ p) δ, ∀ w : E,
      c * ‖w‖ ^ 2 ≤ Bf y w (A y w) := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · refine ⟨1, one_pos, fun y _ w => ?_⟩
      rw [Subsingleton.elim w 0]
      simp
    set S : Set (E × E) := closedBall (φ p) δ ×ˢ sphere 0 1 with hS
    have hSc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hSne : S.Nonempty := by
      obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
      exact ⟨(φ p, e), mem_closedBall_self hδ.le, by simpa using he⟩
    have hfc : ContinuousOn (fun q : E × E => Bf q.1 q.2 (A q.1 q.2)) S := by
      have hb : ContinuousOn (fun q : E × E => A q.1 q.2) S :=
        (hAc.comp continuous_fst.continuousOn fun q hq => hq.1).clm_apply
          continuous_snd.continuousOn
      have hco : ∀ i : Fin n, Continuous fun w : E => bs.repr w i := fun i =>
        (bs.coord i).continuous_of_finiteDimensional
      have h : ContinuousOn (fun q : E × E => ∑ i, ∑ j, bs.repr q.2 i *
          (bs.repr (A q.1 q.2) j * Bf q.1 (bs i) (bs j))) S := by
        refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
        refine ((hco i).comp continuous_snd).continuousOn.mul
          (((hco j).comp_continuousOn hb).mul ?_)
        exact ((hBc (bs i) (bs j)).mono hδV).comp continuous_fst.continuousOn fun q hq => hq.1
      exact h.congr fun q _ => hexp _ _ _
    obtain ⟨q, hq, hmin⟩ := hSc.exists_isMinOn hSne hfc
    have hqV : q.1 ∈ φ.target := hδV hq.1
    have hqpos : 0 < Bf q.1 q.2 (A q.1 q.2) := by
      rw [hBom q.1 hqV, hD'A q.1 hqV]
      refine M.symp.omega (φ.symm q.1) |>.map_zero₂ 0 |> fun _ => J.tame _ _ fun h0 => ?_
      have hq2 : q.2 = 0 := by
        rw [← hDD' q.1 hqV q.2, show D' q.1 q.2 = 0 from h0, map_zero]
      have h1 : ‖q.2‖ = 1 := by simpa using hq.2
      rw [hq2, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨_, hqpos, fun y hy w => ?_⟩
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hmem : (y, ‖w‖⁻¹ • w) ∈ S := by
      refine ⟨hy, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
    have h := hmin hmem
    simp only [mem_setOf_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    calc Bf q.1 q.2 (A q.1 q.2) * ‖w‖ ^ 2
        ≤ (‖w‖⁻¹ * (‖w‖⁻¹ * Bf y w (A y w))) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = Bf y w (A y w) := by
          rw [show ‖w‖⁻¹ * (‖w‖⁻¹ * Bf y w (A y w)) * ‖w‖ ^ 2 =
              (‖w‖⁻¹ * ‖w‖) ^ 2 * Bf y w (A y w) by ring,
            inv_mul_cancel₀ hw'.ne', one_pow, one_mul]
  obtain ⟨N, hN⟩ := (isCompact_closedBall (φ p) δ).exists_bound_of_continuousOn hAc
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN _ (mem_closedBall_self hδ.le))
  -- the disc on which everything is read in the chart
  have hu0 : ContinuousAt u 0 := hu.continuousAt (ball_mem_nhds 0 one_pos)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), u z ∈ φ.source ∧ φ (u z) ∈ closedBall (φ p) δ := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), u z ∈ φ.source :=
      hu0.preimage_mem_nhds (hSo.mem_nhds (hp ▸ hps))
    have h2 : ContinuousAt (fun z => φ (u z)) 0 := by
      refine ContinuousAt.comp ?_ hu0
      rw [← hp]
      exact hφ ▸ continuousAt_extChartAt p
    have h3 : closedBall (φ p) δ ∈ 𝓝 (φ (u 0)) := by
      rw [← hp]
      exact closedBall_mem_nhds _ hδ
    exact h1.and (h2 h3)
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨s, hs, hsε, hsρ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ ε ∧ s ≤ ρ :=
    ⟨min ε ρ, lt_min hε hρ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ → E, ∀ z, v z = φ (u z) := ⟨_, fun _ => rfl⟩
  have hsrcv : ∀ z ∈ ball (0 : ℂ) s, u z ∈ φ.source ∧ v z ∈ closedBall (φ p) δ := by
    intro z hz
    rw [hv]
    exact hεb z (ball_subset_ball hsε hz)
  have hs1 : ball (0 : ℂ) s ⊆ ball 0 1 := ball_subset_ball (hsρ.trans hρ1.le)
  have hsp : IsOpen (ball (0 : ℂ) s \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hvs : ContDiffOn ℝ ∞ v (ball (0 : ℂ) s \ {0}) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (hcφ.comp (hol.1.mono fun z hz => ⟨hs1 hz.1, hz.2⟩)
      fun z hz => (hsrcv z hz.1).1).congr fun z _ => ?_
    exact hv z
  have hdu : ∀ z ∈ ball (0 : ℂ) s \ {0}, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z := by
    intro z hz
    have ho : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    exact (hol.1.contMDiffAt (ho.mem_nhds ⟨hs1 hz.1, hz.2⟩)).mdifferentiableAt (by simp)
  have hdv : ∀ z ∈ ball (0 : ℂ) s \ {0}, ∀ a : ℂ,
      fderiv ℝ v z a = D (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z a) := by
    intro z hz a
    have h1 := mfderiv_comp z (hdφ _ (hsrcv z hz.1).1) (hdu z hz)
    have h2 : (φ ∘ u) = v := funext fun x => (hv x).symm
    rw [h2, mfderiv_eq_fderiv] at h1
    have h3 := DFunLike.congr_fun h1 a
    rw [hDval]
    exact h3
  have hdu' : ∀ z ∈ ball (0 : ℂ) s \ {0}, ∀ a : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z a : E) = D' (v z) (fderiv ℝ v z a) := by
    intro z hz a
    rw [hdv z hz a, hv]
    exact (hD'D _ (hsrcv z hz.1).1 _).symm
  have hψv : ∀ z ∈ ball (0 : ℂ) s, φ.symm (v z) = u z := fun z hz => by
    rw [hv]
    exact φ.left_inv (hsrcv z hz).1
  have heq : ∀ z ∈ ball (0 : ℂ) s \ {0},
      fderiv ℝ v z Complex.I = A (v z) (fderiv ℝ v z 1) := by
    intro z hz
    have hJ := hol.2 z ⟨hs1 hz.1, hz.2⟩
    rw [hdv z hz Complex.I, hAap, hψv z hz.1, ← hdu' z hz 1]
    exact congrArg (D (u z)) hJ
  have hbound : ∀ z ∈ ball (0 : ℂ) s \ {0},
      ‖fderiv ℝ v z‖ ≤ (Real.sqrt (max K 0 / c) * (1 + N)) * ‖z‖ ^ (α / 2 - 1) := by
    intro z hz
    have hz0 : z ≠ 0 := by simpa using hz.2
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hzs : ‖z‖ < s := by simpa using hz.1
    have hvK : v z ∈ closedBall (φ p) δ := (hsrcv z hz.1).2
    have hvV : v z ∈ φ.target := hδV hvK
    have hE : energyDensity J u z = Bf (v z) (fderiv ℝ v z 1) (A (v z) (fderiv ℝ v z 1)) := by
      rw [hBom _ hvV, hD'A _ hvV, ← hdu' z hz 1]
      unfold energyDensity
      rw [omega_congr M (hψv z hz.1), endo_congr J (hψv z hz.1)]
    have h1 : c * ‖fderiv ℝ v z 1‖ ^ 2 ≤ max K 0 * ‖z‖ ^ (α - 2) := by
      refine (hpos _ hvK _).trans ?_
      rw [← hE]
      refine (hK z hz0 (hzs.trans_le hsρ)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hpow : ‖z‖ ^ (α - 2) = (‖z‖ ^ (α / 2 - 1)) ^ 2 := by
      rw [← Real.rpow_natCast (‖z‖ ^ (α / 2 - 1)) 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring
    have h2 : ‖fderiv ℝ v z 1‖ ≤ Real.sqrt (max K 0 / c) * ‖z‖ ^ (α / 2 - 1) := by
      have h3 : ‖fderiv ℝ v z 1‖ ^ 2 ≤
          (Real.sqrt (max K 0 / c) * ‖z‖ ^ (α / 2 - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (le_max_right _ _) hc.le), ← hpow, div_mul_eq_mul_div,
          le_div_iff₀ hc, mul_comm]
        exact h1
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) h3
    have h4 : ‖fderiv ℝ v z Complex.I‖ ≤ N * ‖fderiv ℝ v z 1‖ := by
      rw [heq z hz]
      exact ((A (v z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hN _ hvK) (norm_nonneg _))
    have h5 := norm_le_of_apply (fderiv ℝ v z) _ (norm_nonneg _) le_rfl
      (N * ‖fderiv ℝ v z 1‖) (mul_nonneg hN0 (norm_nonneg _)) h4
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + N by linarith)
    nlinarith [h6]
  -- rescale to the unit disc and apply the first step
  obtain ⟨w, hw⟩ : ∃ w : ℂ → E, w = fun z => v (s • z) := ⟨_, rfl⟩
  have hsm : ∀ z ∈ ball (0 : ℂ) 1, s • z ∈ ball (0 : ℂ) s := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs hz
  have hsm0 : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, s • z ∈ ball (0 : ℂ) s \ {0} := by
    intro z hz
    refine ⟨hsm z hz.1, ?_⟩
    simp only [mem_singleton_iff, smul_eq_zero, hs.ne', false_or]
    exact hz.2
  have hdvs : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℝ v (s • z) := fun z hz =>
    (hvs.contDiffAt (hsp.mem_nhds (hsm0 z hz))).differentiableAt (by simp)
  have hdw : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, fderiv ℝ w z = s • fderiv ℝ v (s • z) := by
    intro z hz
    rw [hw]
    exact fderiv_comp_scale v s z (hdvs z hz)
  have hvc : ContinuousOn v (ball 0 s) := by
    refine (hcφ.continuousOn.comp (hu.mono hs1) fun z hz => (hsrcv z hz).1).congr fun z _ => ?_
    exact hv z
  have hwc : ContinuousOn w (ball 0 1) := by
    rw [hw]
    exact hvc.comp (continuous_const_smul s).continuousOn hsm
  have hwm : MapsTo w (ball 0 1) φ.target := by
    intro z hz
    rw [hw]
    exact hδV (hsrcv _ (hsm z hz)).2
  have hws : ContDiffOn ℝ ∞ w (ball 0 1 \ {0}) := by
    rw [hw]
    exact hvs.comp (contDiff_const_smul s).contDiffOn hsm0
  have hweq : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, fderiv ℝ w z Complex.I = A (w z) (fderiv ℝ w z 1) := by
    intro z hz
    have hwz : w z = v (s • z) := by rw [hw]
    rw [hdw z hz, hwz]
    simp only [ContinuousLinearMap.smul_apply, map_smul]
    rw [heq _ (hsm0 z hz)]
  have hwb : ∃ C β : ℝ, 0 < β ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      ‖fderiv ℝ w z‖ ≤ C * ‖z‖ ^ (β - 1) := by
    refine ⟨s * ((Real.sqrt (max K 0 / c) * (1 + N)) * s ^ (α / 2 - 1)), α / 2, half_pos hα,
      fun z hz => ?_⟩
    rw [hdw z hz]
    refine (norm_smul_le s (fderiv ℝ v (s • z))).trans ?_
    rw [Real.norm_of_nonneg hs.le]
    have h := hbound _ (hsm0 z hz)
    rw [norm_smul, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le (norm_nonneg _)] at h
    have h' := mul_le_mul_of_nonneg_left h hs.le
    refine h'.trans_eq ?_
    ring
  obtain ⟨r, hr, hC1⟩ := hA E A φ.target hVo hAs hsq w hwc hwm hws hweq hwb
  -- rescale again and apply the second step
  obtain ⟨t, ht, htr, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ t ≤ 1 :=
    ⟨min r 1, lt_min hr one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : ℂ → E, w₂ = fun z => w (t • z) := ⟨_, rfl⟩
  have htm : ∀ z ∈ ball (0 : ℂ) 1, t • z ∈ ball (0 : ℂ) r ∧ t • z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h : ‖t • z‖ < t := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_lt_of_lt_one_right ht hz
    exact ⟨mem_ball_zero_iff.2 (h.trans_le htr), mem_ball_zero_iff.2 (h.trans_le ht1)⟩
  have hw₂1 : ContDiffOn ℝ 1 w₂ (ball 0 1) := by
    rw [hw₂]
    exact hC1.comp (contDiff_const_smul t).contDiffOn fun z hz => (htm z hz).1
  have hw₂m : MapsTo w₂ (ball 0 1) φ.target := by
    intro z hz
    rw [hw₂]
    exact hwm (htm z hz).2
  have hw₂p : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      fderiv ℝ w₂ z Complex.I = A (w₂ z) (fderiv ℝ w₂ z 1) := by
    intro z hz
    have htz : t • z ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨(htm z hz.1).2, ?_⟩
      simp only [mem_singleton_iff, smul_eq_zero, ht.ne', false_or]
      exact hz.2
    have hd : DifferentiableAt ℝ w (t • z) :=
      (hC1.contDiffAt (isOpen_ball.mem_nhds (htm z hz.1).1)).differentiableAt le_rfl
    have h1 : fderiv ℝ w₂ z = t • fderiv ℝ w (t • z) := by
      rw [hw₂]
      exact fderiv_comp_scale w t z hd
    have h2 : w₂ z = w (t • z) := by rw [hw₂]
    rw [h1, h2]
    simp only [ContinuousLinearMap.smul_apply, map_smul]
    rw [hweq _ htz]
  have hw₂e : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ w₂ z Complex.I = A (w₂ z) (fderiv ℝ w₂ z 1) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    swap
    · exact hw₂p z ⟨hz, hz0⟩
    have hfd : ContinuousOn (fderiv ℝ w₂) (ball 0 1) :=
      hw₂1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have hl : ContinuousAt (fun z => fderiv ℝ w₂ z Complex.I) 0 :=
      (hfd.clm_apply continuousOn_const).continuousAt (ball_mem_nhds _ one_pos)
    have hrr : ContinuousAt (fun z => A (w₂ z) (fderiv ℝ w₂ z 1)) 0 :=
      ((hAs.continuousOn.comp hw₂1.continuousOn hw₂m).clm_apply
        (hfd.clm_apply continuousOn_const)).continuousAt (ball_mem_nhds _ one_pos)
    have hee : (fun z => fderiv ℝ w₂ z Complex.I) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z => A (w₂ z) (fderiv ℝ w₂ z 1) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with y hy0 hy1
      exact hw₂p y ⟨hy1, hy0⟩
    exact tendsto_nhds_unique_of_eventuallyEq (hl.tendsto.mono_left nhdsWithin_le_nhds)
      (hrr.tendsto.mono_left nhdsWithin_le_nhds) hee
  obtain ⟨r₂, hr₂, hsm₂⟩ := hB E A φ.target hVo hAs hsq w₂ hw₂m hw₂1 hw₂e
  -- back to `v`, then to `u`
  obtain ⟨q, hq, hqr, hq1⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ r₂ ∧ q ≤ 1 :=
    ⟨min r₂ 1, lt_min hr₂ one_pos, min_le_left _ _, min_le_right _ _⟩
  have hst : 0 < s * t := mul_pos hs ht
  have hR : 0 < s * t * q := mul_pos hst hq
  have hRs : ball (0 : ℂ) (s * t * q) ⊆ ball 0 s := by
    refine ball_subset_ball ?_
    have : s * t * q ≤ s * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht1 hs.le) hq1 hq.le (by positivity)
    simpa using this
  have hvw : ∀ z, v z = w₂ ((s * t)⁻¹ • z) := by
    intro z
    rw [hw₂, hw]
    simp only [smul_smul]
    rw [show s * (t * (s * t)⁻¹) = 1 by field_simp, one_smul]
  have hinv : ∀ z ∈ ball (0 : ℂ) (s * t * q), (s * t)⁻¹ • z ∈ ball (0 : ℂ) q := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hst.le, inv_mul_lt_iff₀ hst]
    exact hz
  have hvR : ContDiffOn ℝ ∞ v (ball (0 : ℂ) (s * t * q)) := by
    refine ContDiffOn.congr ?_ fun z _ => hvw z
    exact (hsm₂.mono (ball_subset_ball hqr)).comp (contDiff_const_smul (s * t)⁻¹).contDiffOn hinv
  have huR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u (ball (0 : ℂ) (s * t * q)) := by
    refine (hcψ.comp hvR.contMDiffOn fun z hz => ?_).congr fun z hz => ?_
    · exact hδV (hsrcv z (hRs hz)).2
    · exact (hψv z (hRs hz)).symm
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u (ball 0 1) := by
    refine contMDiffOn_of_locally_contMDiffOn fun z hz => ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨_, isOpen_ball, mem_ball_self hR, huR.mono inter_subset_right⟩
    · refine ⟨{0}ᶜ, isClosed_singleton.isOpen_compl, hz0, hol.1.mono ?_⟩
      exact fun y hy => ⟨hy.1, hy.2⟩
  refine ⟨hsmooth, fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  swap
  · exact hol.2 z ⟨hz, hz0⟩
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have hv0d : DifferentiableAt ℝ v 0 :=
    (hvR.contDiffAt (ball_mem_nhds _ hR)).differentiableAt (by simp)
  have hv0 : fderiv ℝ v 0 Complex.I = A (v 0) (fderiv ℝ v 0 1) := by
    have h := hw₂e 0 (mem_ball_self one_pos)
    have hs0 : (s * t) • (0 : ℂ) = 0 := smul_zero _
    have h1 : w₂ = fun z => v ((s * t) • z) := by
      funext z
      rw [hw₂, hw]
      simp only [smul_smul]
    have h2 : fderiv ℝ w₂ 0 = (s * t) • fderiv ℝ v 0 := by
      rw [h1, fderiv_comp_scale v (s * t) 0 (by rw [hs0]; exact hv0d), hs0]
    have h3 : w₂ 0 = v 0 := by
      rw [h1]
      simp only [smul_zero]
    rw [h2, h3] at h
    simp only [ContinuousLinearMap.smul_apply, map_smul] at h
    exact smul_right_injective E hst.ne' h
  have hv0V : v 0 ∈ φ.target := hδV (hsrcv 0 h0s).2
  have hmf : ∀ a : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u 0 a : E) = D' (v 0) (fderiv ℝ v 0 a) := by
    intro a
    have hee : u =ᶠ[𝓝 (0 : ℂ)] (φ.symm ∘ v) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hs] with y hy
      exact (hψv y hy).symm
    have h1 := mfderiv_comp (0 : ℂ) (hdψ _ hv0V) hv0d.mdifferentiableAt
    rw [← hee.mfderiv_eq, mfderiv_eq_fderiv] at h1
    have h2 := DFunLike.congr_fun h1 a
    rw [hD']
    exact h2
  have hgoal : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u 0 Complex.I : E) =
      J.ac.endo (u 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u 0 (1 : ℂ)) := by
    rw [hmf Complex.I, hv0, hD'A _ hv0V, ← hmf 1]
    exact endo_congr J (hψv 0 h0s) _
  exact hgoal

/-- Regularity at the puncture (McDuff–Salamon, Theorem 4.1.2, second step). -/
theorem proved : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
    GromovInteriorFacts J → GromovAnnulusDecay J →
    ∀ u : ℂ → X, ContinuousOn u (Metric.ball 0 1) → HolomorphicOn J u (Metric.ball 0 1 \ {0}) →
    (∃ K α ρ : ℝ, 0 < α ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → energyDensity J u z ≤ K * ‖z‖ ^ (α - 2)) →
    HolomorphicOn J u (Metric.ball 0 1) :=
  fun M J _ _ u hu hol hdec => reduce C1.Basic.proved Smooth.Basic.proved M J u hu hol hdec

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Basic

import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart.Basic
import Mathlib

/-!
# Limits of fibrewise injective holomorphic discs

Deligne–Mumford 1969, §1; Arbarello–Cornalba–Griffiths II, Ch. XI.  Rescalings of injective
holomorphic discs in the smooth parts of nearby fibres which converge to a non-constant entire
map have a limit in the smooth part of the central fibre; the limit is injective and its values
on a marked point are approximated by points where the discs hit the same mark.  The proof is
Hurwitz's theorem in the fibre coordinate (smooth points) and in the two node coordinates.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.FibreLimit

/-- Hurwitz: if holomorphic `F k` converge uniformly to a holomorphic `H` which is not constant
near `ζ₀`, then values close to `H ζ₀` are attained by `F k` close to `ζ₀`. -/
private lemma exists_preimage {H : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {ζ₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hH : DifferentiableOn ℂ H (ball ζ₀ R))
    (hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball ζ₀ R))
    (hconv : ∀ r < R, TendstoUniformlyOn F H atTop (closedBall ζ₀ r))
    (ha : Tendsto a atTop (𝓝 (H ζ₀))) (hnc : ¬ ∀ᶠ z in 𝓝 ζ₀, H z = H ζ₀) :
    ∀ r > 0, ∀ᶠ k in atTop, ∃ z ∈ closedBall ζ₀ r, F k z = a k := by
  intro r hr
  have hHa : AnalyticAt ℂ (fun z => H z - H ζ₀) ζ₀ :=
    (hH.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR))).sub analyticAt_const
  have hne : ∀ᶠ z in 𝓝[≠] ζ₀, H z - H ζ₀ ≠ 0 := by
    rcases hHa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (h.mono fun z hz => sub_eq_zero.1 hz) hnc
    · exact h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
  obtain ⟨δ, hδ, hδne⟩ := hne
  set r' := min r (min (δ / 2) (R / 2)) with hr'
  have hr'0 : 0 < r' := lt_min hr (lt_min (by positivity) (by positivity))
  have hr'R : r' < R := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hr'δ : r' < δ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hsub : closedBall ζ₀ r' ⊆ ball ζ₀ R := closedBall_subset_ball hr'R
  have hcont : ContinuousOn (fun z => ‖H z - H ζ₀‖) (sphere ζ₀ r') :=
    ((hH.continuousOn.mono (sphere_subset_closedBall.trans hsub)).sub
      continuousOn_const).norm
  have hsne : (sphere ζ₀ r').Nonempty := NormedSpace.sphere_nonempty.2 hr'0.le
  obtain ⟨s, hs, hsmin⟩ := (isCompact_sphere ζ₀ r').exists_isMinOn hsne hcont
  set ε := ‖H s - H ζ₀‖ with hε
  have hε0 : 0 < ε := by
    rw [hε, norm_pos_iff]
    refine hδne ?_ ?_
    · rw [mem_sphere.1 hs]; exact hr'δ
    · intro h
      rw [h, mem_sphere, dist_self] at hs
      exact hr'0.ne hs
  have hu := Metric.tendstoUniformlyOn_iff.1 (hconv r' hr'R) (ε / 8) (by positivity)
  have hau := Metric.tendsto_nhds.1 ha (ε / 8) (by positivity)
  filter_upwards [hu, hau, hF] with k hk hak hFk
  have hcl : DiffContOnCl ℂ (F k) (ball ζ₀ r') :=
    (hFk.mono hsub).diffContOnCl_ball subset_rfl
  have hc : dist (H ζ₀) (F k ζ₀) < ε / 8 := hk ζ₀ (mem_closedBall_self hr'0.le)
  have hsph : ∀ z ∈ sphere ζ₀ r', 3 * ε / 4 ≤ ‖F k z - F k ζ₀‖ := by
    intro z hz
    have h1 : ε ≤ ‖H z - H ζ₀‖ := hsmin hz
    have h2 := hk z (sphere_subset_closedBall hz)
    rw [← dist_eq_norm] at h1 ⊢
    have h3 := dist_triangle4 (H z) (F k z) (F k ζ₀) (H ζ₀)
    rw [dist_comm (F k ζ₀)] at h3
    linarith
  have hfreq : ∃ᶠ z in 𝓝 ζ₀, F k z ≠ F k ζ₀ := by
    intro hcontra
    have hev : (fun z => F k z) =ᶠ[𝓝 ζ₀] fun _ => F k ζ₀ :=
      hcontra.mono fun z hz => not_not.1 hz
    have heq : EqOn (F k) (fun _ => F k ζ₀) (ball ζ₀ R) :=
      (hFk.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_ball ζ₀ R).isPreconnected (mem_ball_self hR) hev
    have h1 := hsph s hs
    rw [heq (hsub (sphere_subset_closedBall hs)), sub_self, norm_zero] at h1
    linarith
  have himg := hcl.ball_subset_image_closedBall hr'0 hsph hfreq
  have hmem : a k ∈ ball (F k ζ₀) (3 * ε / 4 / 2) := by
    rw [mem_ball]
    have h1 := dist_triangle (a k) (H ζ₀) (F k ζ₀)
    linarith
  obtain ⟨z, hz, hzk⟩ := himg hmem
  exact ⟨z, closedBall_subset_closedBall (min_le_left _ _) hz, hzk⟩

/-- Continuous convergence is locally uniform after composing with a continuous function. -/
private lemma unif {M : Type*} [TopologicalSpace M] {g : ℕ → ℂ → M} {h : ℂ → M}
    (hh : Continuous h)
    (hconv : ∀ (ζ : ℂ) (ζs : ℕ → ℂ), Tendsto ζs atTop (𝓝 ζ) →
      Tendsto (fun k => g k (ζs k)) atTop (𝓝 (h ζ)))
    {O : Set M} (hO : IsOpen O) {φ : M → ℂ} (hφ : ContinuousOn φ O) {K : Set ℂ}
    (hK : IsCompact K) (hKO : MapsTo h K O) :
    (∀ᶠ k in atTop, MapsTo (g k) K O) ∧
      TendstoUniformlyOn (fun k z => φ (g k z)) (fun z => φ (h z)) atTop K := by
  have key : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ K, g k z ∈ O ∧ dist (φ (h z)) (φ (g k z)) < ε := by
    intro ε hε
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨κ, hκ, hbad⟩ := extraction_of_frequently_atTop hcon
    simp only [not_forall, exists_prop] at hbad
    choose z hzK hz using hbad
    obtain ⟨z₀, hz₀, ψ, hψ, hlim⟩ := hK.tendsto_subseq hzK
    set N : ℕ → ℕ := fun j => κ (ψ j) with hN
    have hNm : StrictMono N := hκ.comp hψ
    set ζs : ℕ → ℂ := Function.extend N (fun j => z (ψ j)) (fun _ => z₀) with hζs
    have hζsN : ∀ j, ζs (N j) = z (ψ j) := fun j => hNm.injective.extend_apply _ _ _
    have hζ : Tendsto ζs atTop (𝓝 z₀) := by
      rw [_root_.tendsto_nhds]
      intro U hU hzU
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlim.eventually (hU.mem_nhds hzU))
      refine eventually_atTop.2 ⟨N J, fun k hk => ?_⟩
      by_cases hr : ∃ j, N j = k
      · obtain ⟨j, rfl⟩ := hr
        show ζs (N j) ∈ U
        rw [hζsN]
        exact hJ j (hNm.le_iff_le.1 hk)
      · show ζs k ∈ U
        rw [hζs, Function.extend_apply' _ _ _ hr]
        exact hzU
    have hg : Tendsto (fun j => g (N j) (z (ψ j))) atTop (𝓝 (h z₀)) := by
      have := (hconv z₀ ζs hζ).comp hNm.tendsto_atTop
      refine this.congr fun j => ?_
      simp only [Function.comp, hζsN]
    have hOz : h z₀ ∈ O := hKO hz₀
    have h1 : Tendsto (fun j => φ (g (N j) (z (ψ j)))) atTop (𝓝 (φ (h z₀))) :=
      (hφ.continuousAt (hO.mem_nhds hOz)).tendsto.comp hg
    have h2 : Tendsto (fun j => φ (h (z (ψ j)))) atTop (𝓝 (φ (h z₀))) :=
      (hφ.continuousAt (hO.mem_nhds hOz)).tendsto.comp ((hh.tendsto z₀).comp hlim)
    have h3 : Tendsto (fun j => dist (φ (h (z (ψ j)))) (φ (g (N j) (z (ψ j))))) atTop (𝓝 0) := by
      have := h2.dist h1
      rwa [dist_self] at this
    obtain ⟨j, hj1, hj2⟩ :=
      ((hg.eventually (hO.mem_nhds hOz)).and (h3.eventually (gt_mem_nhds hε))).exists
    exact hz (ψ j) ⟨hj1, hj2⟩
  refine ⟨(key 1 one_pos).mono fun k hk z hz => (hk z hz).1, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε => (key ε hε).mono fun k hk z hz => (hk z hz).2

/-- A holomorphic map from the plane which is constant near one point is constant. -/
private lemma eq_const_of_eventually {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] {h : ℂ → M} (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω h) {p : M}
    {ζ₀ : ℂ} (hev : ∀ᶠ z in 𝓝 ζ₀, h z = p) : ∀ z, h z = p := by
  set S : Set ℂ := {ζ | ∀ᶠ z in 𝓝 ζ, h z = p} with hS
  have hSo : IsOpen S := isOpen_setOf_eventually_nhds
  have hSc : IsClosed S := by
    refine isClosed_of_closure_subset fun ζ hζ => ?_
    have hp : h ζ = p := by
      have hcl : IsClosed {z | h z = p} := isClosed_eq hh.continuous continuous_const
      refine hcl.closure_subset_iff.2 (fun z hz => ?_) hζ
      have hz' : ∀ᶠ y in 𝓝 z, h y = p := hz
      exact hz'.self_of_nhds
    set e := chartAt E p with he
    set W := h ⁻¹' e.source with hW
    have hWo : IsOpen W := e.open_source.preimage hh.continuous
    have hζW : ζ ∈ W := by
      rw [hW, mem_preimage, hp]
      exact mem_chart_source E p
    have hd : DifferentiableOn ℂ (e ∘ h) W := by
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (e ∘ h) W :=
        (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := p)).comp hh.contMDiffOn (fun z hz => hz)
      exact (contMDiffOn_iff_contDiffOn.1 h1).differentiableOn le_top
    have han : AnalyticAt ℂ (e ∘ h) ζ := (hd.analyticOnNhd hWo) ζ hζW
    have hfreq : ∃ᶠ z in 𝓝[≠] ζ, (e ∘ h) z = e p := by
      by_cases hζS : ζ ∈ S
      · exact (Eventually.filter_mono nhdsWithin_le_nhds
          ((show ∀ᶠ y in 𝓝 ζ, h y = p from hζS).mono fun y hy => by rw [Function.comp, hy])).frequently
      · have h2 : ∃ᶠ z in 𝓝[≠] ζ, z ∈ S := by
          rw [frequently_nhdsWithin_iff]
          refine (mem_closure_iff_frequently.1 hζ).mono fun z hz => ⟨hz, ?_⟩
          intro hzζ
          rw [mem_singleton_iff] at hzζ
          exact hζS (hzζ ▸ hz)
        refine h2.mono fun z hz => ?_
        have hz' : ∀ᶠ y in 𝓝 z, h y = p := hz
        rw [Function.comp, hz'.self_of_nhds]
    have heq : ∀ᶠ z in 𝓝 ζ, (e ∘ h) z = e p :=
      (han.frequently_eq_iff_eventually_eq analyticAt_const).1 hfreq
    show ∀ᶠ z in 𝓝 ζ, h z = p
    filter_upwards [heq, hWo.mem_nhds hζW] with z hz hzW
    exact e.injOn hzW (mem_chart_source E p) hz
  have hSu : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨ζ₀, hev⟩
  intro z
  have : z ∈ S := hSu ▸ mem_univ z
  have hz' : ∀ᶠ y in 𝓝 z, h y = p := this
  exact hz'.self_of_nhds

/-- For a complex differentiable map the real derivative is surjective only if the complex one
is. -/
private lemma surjective_complex {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) (x : M)
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x)
    (hs : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x) := by
  have hc := h.hasMFDerivAt
  set L : E →L[ℂ] F := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x with hL
  have hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x (L.restrictScalars ℝ) := by
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      Set.range_id] at h2 ⊢
    exact h2.restrictScalars ℝ
  rw [hr.mfderiv] at hs
  exact hs

/-- Points found arbitrarily close to `ζ` can be chosen as a sequence converging to `ζ`. -/
private lemma exists_seq (P : ℕ → ℂ → Prop) (ζ : ℂ)
    (h : ∀ r > 0, ∀ᶠ k in atTop, ∃ z ∈ closedBall ζ r, P k z) :
    ∃ ζs : ℕ → ℂ, Tendsto ζs atTop (𝓝 ζ) ∧ ∀ᶠ k in atTop, P k (ζs k) := by
  classical
  set d : ℕ → ℝ := fun k => sInf ((fun z => dist z ζ) '' {z | P k z}) with hd
  have hbdd : ∀ k, BddBelow ((fun z => dist z ζ) '' {z | P k z}) := fun k =>
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact dist_nonneg⟩
  have hex : ∀ k, (∃ z, P k z) → ∃ z, P k z ∧ dist z ζ < d k + 1 / (k + 1) := by
    intro k ⟨z, hz⟩
    obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_csInf_lt
      (s := (fun z => dist z ζ) '' {z | P k z}) ⟨_, z, hz, rfl⟩
      (show d k < d k + 1 / (k + 1) by
        have : (0 : ℝ) < 1 / (k + 1) := by positivity
        linarith)
    exact ⟨u, hu, hy⟩
  set ζs : ℕ → ℂ := fun k => if hk : ∃ z, P k z then (hex k hk).choose else ζ with hζs
  have hP : ∀ᶠ k in atTop, P k (ζs k) := by
    filter_upwards [h 1 one_pos] with k ⟨z, _, hz⟩
    have hk : ∃ z, P k z := ⟨z, hz⟩
    simp only [hζs, dif_pos hk]
    exact (hex k hk).choose_spec.1
  refine ⟨ζs, ?_, hP⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / (k + 1) < ε / 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h (ε / 2) (by positivity), h1] with k ⟨z, hz, hPz⟩ hk1
  have hk : ∃ z, P k z := ⟨z, hPz⟩
  have hdk : d k ≤ ε / 2 := (csInf_le (hbdd k) ⟨z, hPz, rfl⟩).trans hz
  simp only [hζs, dif_pos hk]
  have := (hex k hk).choose_spec.2
  linarith

/-- **Limits of fibrewise injective discs.** -/
theorem fibre_disk_limit :
    ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (c : ℕ → F.B), Tendsto c atTop (𝓝 b) →
    ∀ (f : ℕ → ℂ → F.T),
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (f k) (ball (0 : ℂ) 4)) →
    (∀ k, InjOn (f k) (ball (0 : ℂ) 4)) →
    (∀ k, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (f k w) = c k ∧
      f k w ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
    ∀ (w : ℕ → ℂ) (w₀ : ℂ) (ρ : ℕ → ℝ) (h : ℂ → F.T), ‖w₀‖ ≤ 2 → Tendsto w atTop (𝓝 w₀) →
      (∀ k, 0 < ρ k) → Tendsto ρ atTop (𝓝 0) → ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω h →
      (∃ ζ₁ ζ₂, h ζ₁ ≠ h ζ₂) →
      (∀ (ζ : ℂ) (ζs : ℕ → ℂ), Tendsto ζs atTop (𝓝 ζ) →
        Tendsto (fun k => f k (w k + (ρ k : ℂ) * ζs k)) atTop (𝓝 (h ζ))) →
    (∀ ζ, F.F.proj (h ζ) = b ∧ h ζ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) ∧
      Function.Injective h ∧
      (∀ (ζ : ℂ) (i : Fin n), h ζ = F.F.mark i b → ∃ ζs : ℕ → ℂ, Tendsto ζs atTop (𝓝 ζ) ∧
        ∀ᶠ k in atTop, f k (w k + (ρ k : ℂ) * ζs k) = F.F.mark i (c k)) := by
  intro g n F b c hc f hf hfinj hfib w w₀ ρ h hw₀ hw hρ hρ0 hh hnc hconv
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  letI : IsManifold 𝓘(ℂ, BaseModel g n) ω F.B := F.analyticB
  haveI : T2Space F.B := F.geom.base_hausdorff
  haveI : T2Space F.T := F.geom.total_hausdorff
  set G : ℕ → ℂ → F.T := fun k ζ => f k (w k + (ρ k : ℂ) * ζ) with hG
  -- the rescaled discs are eventually defined on every ball
  have hdom : ∀ R : ℝ, ∀ᶠ k in atTop, MapsTo (fun ζ => w k + (ρ k : ℂ) * ζ)
      (closedBall 0 R) (ball (0 : ℂ) 4) := by
    intro R
    have h1 : ∀ᶠ k in atTop, ‖w k‖ < 3 :=
      (hw.norm).eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ k in atTop, ρ k * |R| < 1 := by
      have := hρ0.mul_const |R|
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [h1, h2] with k hk1 hk2 ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    rw [mem_ball_zero_iff]
    have h3 : ‖(ρ k : ℂ) * ζ‖ ≤ ρ k * |R| := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ k).le]
      exact mul_le_mul_of_nonneg_left (hζ.trans (le_abs_self R)) (hρ k).le
    have h4 := norm_add_le (w k) ((ρ k : ℂ) * ζ)
    linarith
  have hGhol : ∀ R : ℝ, ∀ᶠ k in atTop,
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (G k) (ball 0 R) := by
    intro R
    filter_upwards [hdom R] with k hk
    have ha : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun ζ => w k + (ρ k : ℂ) * ζ) :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
    exact (hf k).comp ha.contMDiffOn (fun ζ hζ => hk (ball_subset_closedBall hζ))
  have hGinj : ∀ R : ℝ, ∀ᶠ k in atTop, InjOn (G k) (closedBall 0 R) := by
    intro R
    filter_upwards [hdom R] with k hk ζ hζ ζ' hζ' he
    have h1 := hfinj k (hk hζ) (hk hζ') he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hρ k).ne') (add_left_cancel h1)
  have hGfib : ∀ R : ℝ, ∀ᶠ k in atTop, ∀ ζ ∈ closedBall (0 : ℂ) R, F.F.proj (G k ζ) = c k ∧
      G k ζ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    intro R
    filter_upwards [hdom R] with k hk ζ hζ
    exact hfib k _ (hk hζ)
  have hlim : ∀ ζ, Tendsto (fun k => G k ζ) atTop (𝓝 (h ζ)) := fun ζ =>
    hconv ζ (fun _ => ζ) tendsto_const_nhds
  have hproj : ∀ ζ, F.F.proj (h ζ) = b := by
    intro ζ
    have h1 : Tendsto (fun k => F.F.proj (G k ζ)) atTop (𝓝 (F.F.proj (h ζ))) :=
      (F.F.proj_continuous.tendsto _).comp (hlim ζ)
    have h2 : Tendsto (fun k => F.F.proj (G k ζ)) atTop (𝓝 b) := by
      refine hc.congr' ?_
      filter_upwards [hGfib ‖ζ‖] with k hk
      exact ((hk ζ (mem_closedBall_zero_iff.2 le_rfl)).1).symm
    exact tendsto_nhds_unique h1 h2
  -- holomorphic functions of the discs near a point
  have near : ∀ (ζ₀ : ℂ) (O : Set F.T), IsOpen O → h ζ₀ ∈ O →
      ∃ R > 0, MapsTo h (ball ζ₀ (2 * R)) O ∧ ∀ (φ : F.T → ℂ),
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ O →
        DifferentiableOn ℂ (fun ζ => φ (h ζ)) (ball ζ₀ R) ∧
        (∀ᶠ k in atTop, MapsTo (G k) (closedBall ζ₀ R) O ∧
          DifferentiableOn ℂ (fun ζ => φ (G k ζ)) (ball ζ₀ R)) ∧
        TendstoUniformlyOn (fun k ζ => φ (G k ζ)) (fun ζ => φ (h ζ)) atTop (closedBall ζ₀ R) := by
    intro ζ₀ O hO hζO
    obtain ⟨S, hS, hSO⟩ := Metric.isOpen_iff.1 (hO.preimage hh.continuous) ζ₀ hζO
    refine ⟨S / 2, by positivity, fun ζ hζ => hSO ?_, fun φ hφ => ?_⟩
    · rw [show 2 * (S / 2) = S by ring] at hζ
      exact hζ
    have hKO : MapsTo h (closedBall ζ₀ (S / 2)) O := fun ζ hζ =>
      hSO (closedBall_subset_ball (by linarith) hζ)
    obtain ⟨hmaps, hu⟩ := unif hh.continuous (g := G) hconv hO hφ.continuousOn
      (isCompact_closedBall ζ₀ (S / 2)) hKO
    refine ⟨?_, ?_, hu⟩
    · have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun ζ => φ (h ζ)) (ball ζ₀ (S / 2)) :=
        hφ.comp hh.contMDiffOn (fun ζ hζ => hKO (ball_subset_closedBall hζ))
      exact (contMDiffOn_iff_contDiffOn.1 h1).differentiableOn le_top
    · have hsub : ball ζ₀ (S / 2) ⊆ ball (0 : ℂ) (‖ζ₀‖ + S) := by
        intro ζ hζ
        rw [mem_ball_zero_iff]
        rw [mem_ball, dist_eq_norm] at hζ
        have := norm_le_norm_add_norm_sub' ζ ζ₀
        linarith
      filter_upwards [hmaps, hGhol (‖ζ₀‖ + S)] with k hk hhol
      refine ⟨hk, ?_⟩
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun ζ => φ (G k ζ)) (ball ζ₀ (S / 2)) :=
        hφ.comp (hhol.mono hsub) (fun ζ hζ => hk (ball_subset_closedBall hζ))
      exact (contMDiffOn_iff_contDiffOn.1 h1).differentiableOn le_top
  have hball : ∀ (ζ₀ : ℂ) (R : ℝ), closedBall ζ₀ R ⊆ closedBall (0 : ℂ) (‖ζ₀‖ + R) := by
    intro ζ₀ R ζ hζ
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hζ
    have := norm_le_norm_add_norm_sub' ζ ζ₀
    linarith
  have hnotconst : ∀ p : F.T, ∀ ζ₀ : ℂ, ¬ ∀ᶠ z in 𝓝 ζ₀, h z = p := by
    intro p ζ₀ hev
    have hall := eq_const_of_eventually (E := TotalModel g n) hh hev
    obtain ⟨ζ₁, ζ₂, hne⟩ := hnc
    exact hne ((hall ζ₁).trans (hall ζ₂).symm)
  -- the limit avoids the nodes
  have hsmooth : ∀ ζ, h ζ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    intro ζ₀
    by_contra hns
    obtain ⟨O, V, X, Y, τ, δ, hOo, -, hpO, -, hX, hY, -, hXp, hYp, hOprop, hinj, hsm, -⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart.exists_node_coordinates
        g n F (h ζ₀) hns
    obtain ⟨R, hR, hRO, hfun⟩ := near ζ₀ O hOo hpO
    obtain ⟨hXh, hXG, hXu⟩ := hfun X hX
    obtain ⟨hYh, hYG, hYu⟩ := hfun Y hY
    have hmem : ζ₀ ∈ ball ζ₀ R := mem_ball_self hR
    have hpre : IsPreconnected (ball ζ₀ R) := (convex_ball ζ₀ R).isPreconnected
    -- each coordinate of a disc is zero or zero free
    have dich : ∀ᶠ k in atTop,
        (∀ z ∈ ball ζ₀ R, X (G k z) = 0 ∨ Y (G k z) = 0 →
          (∀ y ∈ ball ζ₀ R, X (G k y) = 0) ∨ (∀ y ∈ ball ζ₀ R, Y (G k y) = 0)) := by
      filter_upwards [hXG, hYG, hGfib (‖ζ₀‖ + R)] with k hXk hYk hfk z hz hzero
      have hOk : ∀ y ∈ ball ζ₀ R, G k y ∈ O := fun y hy => hXk.1 (ball_subset_closedBall hy)
      have hprod : ∀ y ∈ ball ζ₀ R, X (G k y) * Y (G k y) = τ (c k) := by
        intro y hy
        rw [(hOprop _ (hOk y hy)).2.2.2,
          (hfk y (hball ζ₀ R (ball_subset_closedBall hy))).1]
      have hτ : τ (c k) = 0 := by
        rw [← hprod z hz]
        rcases hzero with h0 | h0 <;> simp [h0]
      by_cases hXall : ∀ y ∈ ball ζ₀ R, X (G k y) = 0
      · exact Or.inl hXall
      right
      push_neg at hXall
      obtain ⟨z₁, hz₁, hXz₁⟩ := hXall
      have hXc : ContinuousAt (fun y => X (G k y)) z₁ :=
        (hXk.2.continuousOn).continuousAt (isOpen_ball.mem_nhds hz₁)
      have hYev : (fun y => Y (G k y)) =ᶠ[𝓝 z₁] 0 := by
        filter_upwards [hXc.eventually_ne hXz₁, isOpen_ball.mem_nhds hz₁] with y hy hyb
        have := hprod y hyb
        rw [hτ] at this
        exact (mul_eq_zero.1 this).resolve_left hy
      exact (hYk.2.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hpre hz₁ hYev
    -- hence both coordinates of the limit vanish near `ζ₀`
    have vanish : ∀ (A B : F.T → ℂ), A (h ζ₀) = 0 →
        DifferentiableOn ℂ (fun ζ => A (h ζ)) (ball ζ₀ R) →
        (∀ᶠ k in atTop, MapsTo (G k) (closedBall ζ₀ R) O ∧
          DifferentiableOn ℂ (fun ζ => A (G k ζ)) (ball ζ₀ R)) →
        TendstoUniformlyOn (fun k ζ => A (G k ζ)) (fun ζ => A (h ζ)) atTop (closedBall ζ₀ R) →
        (∀ᶠ k in atTop, ∀ z ∈ ball ζ₀ R, A (G k z) = 0 → ∀ y ∈ ball ζ₀ R, A (G k y) = 0 ∨
          ∀ u ∈ ball ζ₀ R, A (G k u) ≠ 0) →
        ∀ᶠ z in 𝓝 ζ₀, A (h z) = 0 := by
      intro A B hA0 hAh hAG hAu hd
      by_contra hcon
      have hpre' := exists_preimage (H := fun ζ => A (h ζ)) (F := fun k ζ => A (G k ζ))
        (a := fun _ => 0) (ζ₀ := ζ₀) hR hAh (hAG.mono fun k hk => hk.2)
        (fun r hr => hAu.mono (closedBall_subset_closedBall hr.le))
        (show Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (A (h ζ₀))) by
          rw [hA0]; exact tendsto_const_nhds)
        (show ¬ ∀ᶠ z in 𝓝 ζ₀, A (h z) = A (h ζ₀) by rw [hA0]; exact hcon)
        (R / 2) (by positivity)
      have hzero : ∀ᶠ k in atTop, ∀ y ∈ ball ζ₀ R, A (G k y) = 0 := by
        filter_upwards [hpre', hd] with k ⟨z, hz, hzk⟩ hk y hy
        have hzb : z ∈ ball ζ₀ R := closedBall_subset_ball (by linarith) hz
        rcases hk z hzb hzk y hy with h0 | h0
        · exact h0
        · exact absurd hzk (h0 z hzb)
      apply hcon
      filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
      have h1 := hAu.tendsto_at (ball_subset_closedBall hy)
      exact tendsto_nhds_unique h1
        (tendsto_const_nhds.congr' (hzero.mono fun k hk => (hk y hy).symm))
    have hzeroXY : ∀ (A B : F.T → ℂ), (∀ᶠ k in atTop,
        (∀ z ∈ ball ζ₀ R, A (G k z) = 0 ∨ B (G k z) = 0 →
          (∀ y ∈ ball ζ₀ R, A (G k y) = 0) ∨ (∀ y ∈ ball ζ₀ R, B (G k y) = 0))) →
        (∀ᶠ k in atTop, ∀ y ∈ ball ζ₀ R, ¬ (A (G k y) = 0 ∧ B (G k y) = 0)) →
        ∀ᶠ k in atTop, ∀ z ∈ ball ζ₀ R, A (G k z) = 0 → ∀ y ∈ ball ζ₀ R, A (G k y) = 0 ∨
          ∀ u ∈ ball ζ₀ R, A (G k u) ≠ 0 := by
      intro A B hd hnb
      filter_upwards [hd, hnb] with k hk hk' z hz hz0 y hy
      rcases hk z hz (Or.inl hz0) with h0 | h0
      · exact Or.inl (h0 y hy)
      · exact absurd ⟨hz0, h0 z hz⟩ (hk' z hz)
    have hnotboth : ∀ᶠ k in atTop, ∀ y ∈ ball ζ₀ R, ¬ (X (G k y) = 0 ∧ Y (G k y) = 0) := by
      filter_upwards [hXG, hGfib (‖ζ₀‖ + R)] with k hXk hfk y hy hboth
      exact (hsm _ (hXk.1 (ball_subset_closedBall hy))).2 hboth
        (hfk y (hball ζ₀ R (ball_subset_closedBall hy))).2
    have hXev := vanish X Y hXp hXh hXG hXu (hzeroXY X Y dich hnotboth)
    have hYev := vanish Y X hYp hYh hYG hYu (hzeroXY Y X
      (dich.mono fun k hk z hz hz0 => (hk z hz hz0.symm).symm)
      (hnotboth.mono fun k hk y hy hb => hk y hy hb.symm))
    refine hnotconst (h ζ₀) ζ₀ ?_
    filter_upwards [hXev, hYev, isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 2 * R))]
      with z hz1 hz2 hz3
    refine hinj _ (hRO hz3) _ hpO ?_ (by rw [hz1, hXp]) (by rw [hz2, hYp])
    rw [hproj, hproj]
  -- fibre coordinates at smooth points of the central fibre
  have chart : ∀ p : F.T, F.F.proj p = b →
      p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      ∃ (O : Set F.T) (z : F.T → ℂ), IsOpen O ∧ p ∈ O ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω z O ∧
        ∀ x ∈ O, ∀ x' ∈ O, F.F.proj x = F.F.proj x' → z x = z x' → x = x' := by
    intro p hp hs
    have hsurj := surjective_complex (E := TotalModel g n) (F := BaseModel g n) F.F.proj p
      (F.hol.mdifferentiableAt le_top) hs
    obtain ⟨Φ, δ, -, hpΦ, -, hΦ, -, hΦp, -⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.exists_point_chart
        F b p hp hsurj
    refine ⟨Φ.source, fun x => (Φ x).2, Φ.open_source, hpΦ, ?_, fun x hx x' hx' he hz => ?_⟩
    · exact (ContinuousLinearMap.snd ℂ (BaseModel g n) ℂ).contMDiff.comp_contMDiffOn hΦ
    · refine Φ.injOn hx hx' (Prod.ext ?_ hz)
      rw [(hΦp x hx).2, (hΦp x' hx').2, he]
  -- the limit is nowhere locally constant in the fibre coordinate
  have hznc : ∀ (O : Set F.T) (z : F.T → ℂ), IsOpen O →
      (∀ x ∈ O, ∀ x' ∈ O, F.F.proj x = F.F.proj x' → z x = z x' → x = x') →
      ∀ ζ₀, h ζ₀ ∈ O → ¬ ∀ᶠ ζ in 𝓝 ζ₀, z (h ζ) = z (h ζ₀) := by
    intro O z hO hz ζ₀ hζ₀ hev
    refine hnotconst (h ζ₀) ζ₀ ?_
    filter_upwards [hev, (hO.preimage hh.continuous).mem_nhds hζ₀] with ζ hζ hζO
    exact hz _ hζO _ hζ₀ (by rw [hproj, hproj]) hζ
  refine ⟨fun ζ => ⟨hproj ζ, hsmooth ζ⟩, ?_, ?_⟩
  · intro ζ₁ ζ₂ he
    by_contra hne
    obtain ⟨O, z, hO, hpO, hz, hzinj⟩ := chart (h ζ₁) (hproj ζ₁) (hsmooth ζ₁)
    have hpO2 : h ζ₂ ∈ O := he ▸ hpO
    obtain ⟨R₁, hR₁, -, hfun₁⟩ := near ζ₁ O hO hpO
    obtain ⟨R₂, hR₂, -, hfun₂⟩ := near ζ₂ O hO hpO2
    obtain ⟨-, hG₁, hu₁⟩ := hfun₁ z hz
    obtain ⟨hh₂, hG₂, hu₂⟩ := hfun₂ z hz
    have hd : 0 < dist ζ₁ ζ₂ := dist_pos.2 hne
    set r := min (dist ζ₁ ζ₂ / 3) (R₂ / 2) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    have ha : Tendsto (fun k => z (G k ζ₁)) atTop (𝓝 (z (h ζ₂))) := by
      rw [← he]
      exact hu₁.tendsto_at (mem_closedBall_self hR₁.le)
    have hpre := exists_preimage (H := fun ζ => z (h ζ)) (F := fun k ζ => z (G k ζ))
      (a := fun k => z (G k ζ₁)) (ζ₀ := ζ₂) hR₂ hh₂ (hG₂.mono fun k hk => hk.2)
      (fun r hr => hu₂.mono (closedBall_subset_closedBall hr.le)) ha
      (hznc O z hO hzinj ζ₂ hpO2) r hr0
    set S := ‖ζ₁‖ + ‖ζ₂‖ + R₂ with hS
    have hb1 : ζ₁ ∈ closedBall (0 : ℂ) S := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_nonneg ζ₂]
    obtain ⟨k, ⟨y, hy, hyk⟩, hk1, hk2, hkfib, hkinj⟩ :=
      (hpre.and (hG₁.and (hG₂.and ((hGfib S).and (hGinj S))))).exists
    have hyR : y ∈ closedBall ζ₂ R₂ :=
      closedBall_subset_closedBall ((min_le_right _ _).trans (by linarith)) hy
    have hyS : y ∈ closedBall (0 : ℂ) S :=
      closedBall_subset_closedBall (by linarith [norm_nonneg ζ₁]) (hball ζ₂ R₂ hyR)
    have heq : G k y = G k ζ₁ := by
      refine hzinj _ (hk2.1 hyR) _ (hk1.1 (mem_closedBall_self hR₁.le)) ?_ hyk
      rw [(hkfib y hyS).1, (hkfib ζ₁ hb1).1]
    have hyz : y = ζ₁ := hkinj hyS hb1 heq
    rw [hyz, mem_closedBall] at hy
    have : r ≤ dist ζ₁ ζ₂ / 3 := min_le_left _ _
    linarith
  · intro ζ₀ i hmark
    have hps : F.F.mark i b ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) :=
      F.geom.marked_smooth i b
    obtain ⟨O, z, hO, hpO, hz, hzinj⟩ := chart (F.F.mark i b) (F.F.mark_section i b) hps
    have hζO : h ζ₀ ∈ O := hmark ▸ hpO
    obtain ⟨R, hR, -, hfun⟩ := near ζ₀ O hO hζO
    obtain ⟨hhz, hGz, huz⟩ := hfun z hz
    have hmk : Tendsto (fun k => F.F.mark i (c k)) atTop (𝓝 (F.F.mark i b)) :=
      ((F.F.mark_continuous i).tendsto b).comp hc
    have ha : Tendsto (fun k => z (F.F.mark i (c k))) atTop (𝓝 (z (h ζ₀))) := by
      rw [hmark]
      exact ((hz.continuousOn.continuousAt (hO.mem_nhds hpO)).tendsto).comp hmk
    have hpre := exists_preimage (H := fun ζ => z (h ζ)) (F := fun k ζ => z (G k ζ))
      (a := fun k => z (F.F.mark i (c k))) (ζ₀ := ζ₀) hR hhz (hGz.mono fun k hk => hk.2)
      (fun r hr => huz.mono (closedBall_subset_closedBall hr.le)) ha
      (hznc O z hO hzinj ζ₀ hζO)
    refine exists_seq (fun k ζ => G k ζ = F.F.mark i (c k)) ζ₀ fun r hr => ?_
    filter_upwards [hpre (min r R) (lt_min hr hR), hGz, hmk.eventually (hO.mem_nhds hpO),
      hGfib (‖ζ₀‖ + R)] with k ⟨y, hy, hyk⟩ hk hkm hkfib
    have hyR : y ∈ closedBall ζ₀ R := closedBall_subset_closedBall (min_le_right _ _) hy
    refine ⟨y, closedBall_subset_closedBall (min_le_left _ _) hy, ?_⟩
    refine hzinj _ (hk.1 hyR) _ hkm ?_ hyk
    rw [(hkfib y (hball ζ₀ R hyR)).1, F.F.mark_section]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.FibreLimit

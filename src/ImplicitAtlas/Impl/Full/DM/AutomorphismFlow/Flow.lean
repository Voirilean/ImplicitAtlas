import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.VectorField
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.LocalFlow

/-!
# Integrating a holomorphic vector field on a compact Riemann surface

A holomorphic vector field given in the discs of an atlas has a global
holomorphic flow in complex time.
-/

noncomputable section
open Set Metric Complex Filter ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N]

/-- An integral curve of the vector field. -/
def IsSol (A : HoloAtlas N) {S : Finset N} (F : AtlasField A.toDiscAtlas S)
    (γ : ℂ → N) (Ω : Set ℂ) : Prop :=
  ∀ t ∈ Ω, ContinuousAt γ t ∧ ∃ j, γ t ∈ A.ψ j '' ball (0:ℂ) (3/2) ∧
    HasDerivAt (fun u => A.κ j (γ u)) (F.V j (A.κ j (γ t))) t

variable (A : HoloAtlas N) {S : Finset N} (F : AtlasField A.toDiscAtlas S)

lemma chart_change (γ : ℂ → N) (t : ℂ) (hc : ContinuousAt γ t) (j l : A.J)
    (hj : γ t ∈ A.ψ j '' ball (0:ℂ) (7/4)) (hl : γ t ∈ A.ψ l '' ball (0:ℂ) (7/4))
    (hd : HasDerivAt (fun u => A.κ j (γ u)) (F.V j (A.κ j (γ t))) t) :
    HasDerivAt (fun u => A.κ l (γ u)) (F.V l (A.κ l (γ t))) t := by
  have h74 : ball (0:ℂ) (7/4) ⊆ ball (0:ℂ) 4 := ball_subset_ball (by norm_num)
  obtain ⟨w, hw, ew⟩ := hj
  obtain ⟨z, hz, ez⟩ := hl
  have kw : A.κ j (γ t) = w := by rw [← ew, A.κψ j w (h74 hw)]
  have kz : A.κ l (γ t) = z := by rw [← ez, A.κψ l z (h74 hz)]
  have hT : DifferentiableAt ℂ (fun u => A.κ l (A.ψ j u)) w :=
    A.holo id contMDiff_id j l w (h74 hw) ⟨z, h74 hz, by rw [ez, id, ew]⟩
  have hcomp := F.compat j l w z hw hz (by rw [ew, ez])
  have e : (fun u => A.κ l (γ u)) =ᶠ[𝓝 t] (fun u => A.κ l (A.ψ j u)) ∘ fun u => A.κ j (γ u) := by
    have ho : IsOpen (A.ψ j '' ball (0:ℂ) (7/4)) := A.openImage j _ isOpen_ball h74
    filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds ⟨w, hw, ew⟩)] with u hu
    have h := (A.toDiscAtlas.eq_ψ_κ (image_mono h74 hu)).2
    simp only [Function.comp_apply]
    rw [h]
  rw [kw] at hd
  have hT' : HasDerivAt (fun u => A.κ l (A.ψ j u)) (deriv (fun u => A.κ l (A.ψ j u)) w)
      (A.κ j (γ t)) := by
    rw [kw]
    exact hT.hasDerivAt
  have h := (hT'.comp t hd).congr_of_eventuallyEq e
  rw [kz, hcomp]
  exact h

lemma sol_local_unique (Ω : Set ℂ) (hΩ : IsOpen Ω) (γ1 γ2 : ℂ → N) (h1 : IsSol A F γ1 Ω)
    (h2 : IsSol A F γ2 Ω) (t : ℂ) (ht : t ∈ Ω) (e : γ1 t = γ2 t) : γ1 =ᶠ[𝓝 t] γ2 := by
  have h32 : ball (0:ℂ) (3/2) ⊆ ball (0:ℂ) (7/4) := ball_subset_ball (by norm_num)
  have h324 : ball (0:ℂ) (3/2) ⊆ ball (0:ℂ) 4 := ball_subset_ball (by norm_num)
  obtain ⟨hc1, j, hj, -⟩ := h1 t ht
  have hc2 := (h2 t ht).1
  have ho : IsOpen (A.ψ j '' ball (0:ℂ) (3/2)) := A.openImage j _ isOpen_ball h324
  have hev : ∀ᶠ u in 𝓝 t, u ∈ Ω ∧ γ1 u ∈ A.ψ j '' ball (0:ℂ) (3/2) ∧
      γ2 u ∈ A.ψ j '' ball (0:ℂ) (3/2) := by
    filter_upwards [hΩ.mem_nhds ht, hc1.preimage_mem_nhds (ho.mem_nhds hj),
      hc2.preimage_mem_nhds (ho.mem_nhds (e ▸ hj))] with u a b c using ⟨a, b, c⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max F.C 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ le_max_right _ _
  -- the field is Lipschitz on the disc of radius three halves
  have hlip : ∀ x ∈ closedBall (0:ℂ) (3/2), ∀ y ∈ closedBall (0:ℂ) (3/2),
      ‖F.V j y - F.V j x‖ ≤ 8 * C * ‖y - x‖ := by
    intro x hx y hy
    have hd : ∀ z ∈ closedBall (0:ℂ) (3/2), ‖deriv (F.V j) z‖ ≤ 8 * C := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hsub : closedBall z (1/8) ⊆ ball (0:ℂ) (7/4) := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm] at hu
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' u z
        linarith
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1/8)
        (f := F.V j) (C := C) (by norm_num) ⟨(F.diff j).mono (ball_subset_closedBall.trans hsub), by
          rw [closure_ball z (by norm_num : (1/8 : ℝ) ≠ 0)]
          exact (F.diff j).continuousOn.mono hsub⟩ (fun u hu =>
            (F.bound j u (hsub (sphere_subset_closedBall hu))).trans (hC ▸ le_max_left _ _))
      calc ‖deriv (F.V j) z‖ ≤ C / (1/8) := h
        _ = 8 * C := by ring
    have h74 : closedBall (0:ℂ) (3/2) ⊆ ball (0:ℂ) (7/4) := closedBall_subset_ball (by norm_num)
    exact (convex_closedBall (0:ℂ) (3/2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (F.diff j).differentiableAt (isOpen_ball.mem_nhds (h74 hz))) hd hx hy
  have hsol : ∀ γ : ℂ → N, IsSol A F γ Ω → (∀ u ∈ ball t ρ, γ u ∈ A.ψ j '' ball (0:ℂ) (3/2)) →
      ∀ u ∈ ball t ρ, A.κ j (γ u) ∈ ball (0:ℂ) (3/2) ∧ γ u = A.ψ j (A.κ j (γ u)) ∧
        HasDerivAt (fun v => A.κ j (γ v)) (F.V j (A.κ j (γ u))) u := by
    intro γ hγ hin u hu
    obtain ⟨hc, l, hl, hd⟩ := hγ u (hρsub u hu).1
    obtain ⟨w, hw, ew⟩ := hin u hu
    have kw : A.κ j (γ u) = w := by rw [← ew, A.κψ j w (h324 hw)]
    refine ⟨kw ▸ hw, by rw [kw, ew], ?_⟩
    exact chart_change A F γ u hc l j (image_mono h32 hl) (image_mono h32 (hin u hu)) hd
  have s1 := hsol γ1 h1 (fun u hu => (hρsub u hu).2.1)
  have s2 := hsol γ2 h2 (fun u hu => (hρsub u hu).2.2)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (ρ/2) (1 / (2 * (8 * C + 1))) := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ lt_min (by positivity) (by positivity)
  have hrρ : closedBall t r ⊆ ball t ρ :=
    closedBall_subset_ball (lt_of_le_of_lt (hrdef ▸ min_le_left _ _) (by linarith))
  have hrC : 8 * C * r ≤ 1/2 := by
    have h : r ≤ 1 / (2 * (8 * C + 1)) := hrdef ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℂ → ℂ, D = fun u => A.κ j (γ1 u) - A.κ j (γ2 u) := ⟨_, rfl⟩
  have hDd : ∀ u ∈ closedBall t r, HasDerivAt D
      (F.V j (A.κ j (γ1 u)) - F.V j (A.κ j (γ2 u))) u := fun u hu => by
    rw [hDdef]
    exact (s1 u (hrρ hu)).2.2.sub (s2 u (hrρ hu)).2.2
  have hDc : ContinuousOn (fun u => ‖D u‖) (closedBall t r) := fun u hu =>
    (hDd u hu).continuousAt.norm.continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall t r).exists_isMaxOn
    ⟨t, mem_closedBall_self hr.le⟩ hDc
  have hD0 : D t = 0 := by rw [hDdef]; dsimp only; rw [e, sub_self]
  have hbound : ∀ u ∈ closedBall t r, ‖deriv D u‖ ≤ 8 * C * ‖D m‖ := by
    intro u hu
    rw [(hDd u hu).deriv]
    have h32c : ∀ z ∈ ball (0:ℂ) (3/2), z ∈ closedBall (0:ℂ) (3/2) := fun z hz =>
      ball_subset_closedBall hz
    refine (hlip _ (h32c _ (s2 u (hrρ hu)).1) _ (h32c _ (s1 u (hrρ hu)).1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hmax hu
    rw [hDdef] at this ⊢
    exact this
  have hz : ‖D m‖ = 0 := by
    have h := (convex_closedBall t r).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hDd u hu).differentiableAt) hbound (mem_closedBall_self hr.le) hm
    rw [hD0, sub_zero] at h
    have h2 : ‖m - t‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hm
    have h3 : 8 * C * ‖D m‖ * ‖m - t‖ ≤ (8 * C * r) * ‖D m‖ := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * C * ‖D m‖ by positivity)
      linarith
    have h4 := mul_le_mul_of_nonneg_right hrC (norm_nonneg (D m))
    have := norm_nonneg (D m)
    linarith
  filter_upwards [closedBall_mem_nhds t hr] with u hu
  have h0 : D u = 0 := by
    have := hmax hu
    change ‖D u‖ ≤ ‖D m‖ at this
    rw [hz] at this
    exact norm_le_zero_iff.mp this
  rw [hDdef, sub_eq_zero] at h0
  rw [(s1 u (hrρ hu)).2.1, (s2 u (hrρ hu)).2.1, h0]

lemma sol_unique (Ω : Set ℂ) (hΩ : IsOpen Ω) (hpc : IsPreconnected Ω) (γ1 γ2 : ℂ → N)
    (h1 : IsSol A F γ1 Ω) (h2 : IsSol A F γ2 Ω) (t0 : ℂ) (ht0 : t0 ∈ Ω) (e : γ1 t0 = γ2 t0) :
    EqOn γ1 γ2 Ω := by
  obtain ⟨U1, hU1⟩ : ∃ U : Set ℂ, U = {t | t ∈ Ω ∧ γ1 =ᶠ[𝓝 t] γ2} := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U : Set ℂ, U = {t | t ∈ Ω ∧ γ1 t ≠ γ2 t} := ⟨_, rfl⟩
  have o1 : IsOpen U1 := by
    rw [hU1]
    exact hΩ.inter isOpen_setOf_eventually_nhds
  have o2 : IsOpen U2 := by
    rw [hU2, isOpen_iff_mem_nhds]
    rintro t ⟨ht, hne⟩
    obtain ⟨V1, V2, o1, o2, m1, m2, hd⟩ := t2_separation hne
    filter_upwards [hΩ.mem_nhds ht, (h1 t ht).1.preimage_mem_nhds (o1.mem_nhds m1),
      (h2 t ht).1.preimage_mem_nhds (o2.mem_nhds m2)] with u a b c
    exact ⟨a, fun h => disjoint_left.mp hd b (by rw [h]; exact c)⟩
  have hd : Disjoint U1 U2 := by
    rw [disjoint_left, hU1, hU2]
    rintro t ⟨-, h⟩ ⟨-, hne⟩
    exact hne h.self_of_nhds
  have hcov : Ω ⊆ U1 ∪ U2 := by
    intro t ht
    by_cases h : γ1 t = γ2 t
    · rw [hU1]
      exact Or.inl ⟨ht, sol_local_unique A F Ω hΩ γ1 γ2 h1 h2 t ht h⟩
    · rw [hU2]
      exact Or.inr ⟨ht, h⟩
  have hsub : Ω ⊆ U1 := by
    refine hpc.subset_left_of_subset_union o1 o2 hd hcov ⟨t0, ht0, ?_⟩
    rw [hU1]
    exact ⟨ht0, sol_local_unique A F Ω hΩ γ1 γ2 h1 h2 t0 ht0 e⟩
  intro t ht
  have h := hsub ht
  rw [hU1] at h
  exact h.2.self_of_nhds

lemma isSol_mono {γ : ℂ → N} {Ω Ω' : Set ℂ} (h : IsSol A F γ Ω) (hs : Ω' ⊆ Ω) :
    IsSol A F γ Ω' := fun t ht => h t (hs ht)

lemma isSol_shift {γ : ℂ → N} {Ω Ω' : Set ℂ} (h : IsSol A F γ Ω) (b : ℂ)
    (hs : ∀ t ∈ Ω', t + b ∈ Ω) : IsSol A F (fun t => γ (t + b)) Ω' := by
  intro t ht
  obtain ⟨hc, j, hj, hd⟩ := h _ (hs t ht)
  refine ⟨?_, j, hj, hd.comp_add_const t b⟩
  exact ContinuousAt.comp (g := γ) (f := fun u => u + b) hc
    (continuous_id.add continuous_const).continuousAt

include A F in
/-- A holomorphic vector field integrates to a holomorphic flow. -/
theorem flow_of_field : ∃ Φ : ℂ → N → N,
    Continuous (fun p : ℂ × N => Φ p.1 p.2) ∧
    (∀ t, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t)) ∧
    (∀ x, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t => Φ t x)) ∧
    (∀ x, Φ 0 x = x) ∧ (∀ a b x, Φ (a + b) x = Φ a (Φ b x)) ∧
    (∀ t, ∀ s ∈ S, Φ t s = s) ∧ ∃ t x, Φ t x ≠ x := by
  classical
  have h1384 : ball (0:ℂ) (11/8) ⊆ ball (0:ℂ) 4 := ball_subset_ball (by norm_num)
  have h13874 : ball (0:ℂ) (11/8) ⊆ ball (0:ℂ) (7/4) := ball_subset_ball (by norm_num)
  have h113 : ball (0:ℂ) 1 ⊆ ball (0:ℂ) (11/8) := ball_subset_ball (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max F.C 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ le_max_right _ _
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (1 / (8 * (C + 1))) (1 / (4 * (8 * C + 1))) := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min (by positivity) (by positivity)
  have hεC : ε * C ≤ 1/8 := by
    have h : ε ≤ 1 / (8 * (C + 1)) := hεdef ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hεL : ε * (2 * (8 * C)) ≤ 1/2 := by
    have h : ε ≤ 1 / (4 * (8 * C + 1)) := hεdef ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have h32 : closedBall (0:ℂ) (3/2) ⊆ ball (0:ℂ) (7/4) := closedBall_subset_ball (by norm_num)
  have hVb : ∀ j, ∀ z ∈ closedBall (0:ℂ) (3/2), ‖F.V j z‖ ≤ C := fun j z hz =>
    (F.bound j z (h32 hz)).trans (hC ▸ le_max_left _ _)
  have hVL : ∀ j, ∀ x ∈ closedBall (0:ℂ) (3/2), ∀ y ∈ closedBall (0:ℂ) (3/2),
      ‖F.V j y - F.V j x‖ ≤ 8 * C * ‖y - x‖ := by
    intro j x hx y hy
    have hd : ∀ z ∈ closedBall (0:ℂ) (3/2), ‖deriv (F.V j) z‖ ≤ 8 * C := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hsub : closedBall z (1/8) ⊆ ball (0:ℂ) (7/4) := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm] at hu
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' u z
        linarith
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1/8)
        (f := F.V j) (C := C) (by norm_num) ⟨(F.diff j).mono (ball_subset_closedBall.trans hsub), by
          rw [closure_ball z (by norm_num : (1/8 : ℝ) ≠ 0)]
          exact (F.diff j).continuousOn.mono hsub⟩ (fun u hu =>
            (F.bound j u (hsub (sphere_subset_closedBall hu))).trans (hC ▸ le_max_left _ _))
      calc ‖deriv (F.V j) z‖ ≤ C / (1/8) := h
        _ = 8 * C := by ring
    exact (convex_closedBall (0:ℂ) (3/2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (F.diff j).differentiableAt (isOpen_ball.mem_nhds (h32 hz))) hd hx hy
  choose Z hZc hZ0 hZn hZd hZh using fun j =>
    exists_localFlow (F.V j) C (8 * C) ε hC0 (by positivity) hε hεC hεL (F.diff j) (hVb j) (hVL j)
  have hZin : ∀ j t, ∀ w ∈ ball (0:ℂ) (11/8), Z j t w ∈ ball (0:ℂ) (3/2) := by
    intro j t w hw
    rw [mem_ball_zero_iff] at hw ⊢
    have := norm_le_norm_add_norm_sub' (Z j t w) w
    have := hZn j t w
    linarith
  have hZin4 : ∀ j t, ∀ w ∈ ball (0:ℂ) (11/8), Z j t w ∈ ball (0:ℂ) 4 := fun j t w hw =>
    ball_subset_ball (by norm_num) (hZin j t w hw)
  have hψc : ∀ j, ∀ w ∈ ball (0:ℂ) 4, ContinuousAt (A.ψ j) w := fun j w hw =>
    (A.cont j).continuousAt (isOpen_ball.mem_nhds hw)
  -- local solutions
  have hsol : ∀ j, ∀ w ∈ ball (0:ℂ) (11/8),
      IsSol A F (fun t => A.ψ j (Z j t w)) (ball (0:ℂ) ε) := by
    intro j w hw t ht
    have hcZ : Continuous (fun u => Z j u w) :=
      (hZc j).comp (continuous_id.prod_mk continuous_const)
    have ek : (fun u => A.κ j (A.ψ j (Z j u w))) = fun u => Z j u w :=
      funext fun u => A.κψ j _ (hZin4 j u w hw)
    refine ⟨ContinuousAt.comp (g := A.ψ j) (f := fun u => Z j u w)
      (hψc j _ (hZin4 j t w hw)) hcZ.continuousAt, j, ⟨_, hZin j t w hw, rfl⟩, ?_⟩
    rw [ek, A.κψ j _ (hZin4 j t w hw)]
    exact hZd j w hw t ht
  have hchoose : ∀ x : N, ∃ p : A.J × ℂ, p.2 ∈ ball (0:ℂ) 1 ∧ A.ψ p.1 p.2 = x := by
    intro x
    obtain ⟨j, w, hw, e⟩ := A.cover x
    exact ⟨(j, w), hw, e⟩
  choose p hp1 hpx using hchoose
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → N → N, φ = fun t x => A.ψ (p x).1 (Z (p x).1 t (p x).2) :=
    ⟨_, rfl⟩
  have hφ0 : ∀ x, φ 0 x = x := fun x => by rw [hφdef]; dsimp only; rw [hZ0, hpx]
  have h0ε : (0:ℂ) ∈ ball (0:ℂ) ε := mem_ball_self hε
  have hball : IsPreconnected (ball (0:ℂ) ε) := (convex_ball _ _).isPreconnected
  have hφsol : ∀ x, IsSol A F (fun t => φ t x) (ball (0:ℂ) ε) := fun x => by
    rw [hφdef]
    exact hsol (p x).1 (p x).2 (h113 (hp1 x))
  have hφeq : ∀ x j, ∀ w ∈ ball (0:ℂ) (11/8), A.ψ j w = x → ∀ t ∈ ball (0:ℂ) ε,
      φ t x = A.ψ j (Z j t w) := by
    intro x j w hw e t ht
    refine sol_unique A F _ isOpen_ball hball _ _ (hφsol x) (hsol j w hw) 0 h0ε ?_ ht
    dsimp only
    rw [hφ0, hZ0, e]
  have hsmall : ∀ t : ℂ, ‖t‖ < ε/2 → t ∈ ball (0:ℂ) ε := fun t ht =>
    mem_ball_zero_iff.mpr (by linarith)
  have hgroup : ∀ a b : ℂ, ‖a‖ < ε/2 → ‖b‖ < ε/2 → ∀ x, φ (a + b) x = φ a (φ b x) := by
    intro a b ha hb x
    have hsub : ball (0:ℂ) (ε/2) ⊆ ball (0:ℂ) ε := ball_subset_ball (by linarith)
    have s1 : IsSol A F (fun t => φ (t + b) x) (ball (0:ℂ) (ε/2)) := by
      refine isSol_shift A F (γ := fun t => φ t x) (hφsol x) b fun t ht => ?_
      rw [mem_ball_zero_iff] at ht ⊢
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    have s2 := isSol_mono A F (hφsol (φ b x)) hsub
    have h := sol_unique A F _ isOpen_ball (convex_ball _ _).isPreconnected _ _ s1 s2 0
      (mem_ball_self (by positivity)) (by rw [zero_add, hφ0])
    exact h (mem_ball_zero_iff.mpr ha)
  have hiter : ∀ (k : ℕ) (h : ℂ), ‖(k:ℂ) * h‖ < ε/2 → ∀ x, φ ((k:ℂ) * h) x = (φ h)^[k] x := by
    intro k
    induction k with
    | zero =>
      intro h _ x
      rw [Nat.cast_zero, zero_mul, hφ0]
      rfl
    | succ k ih =>
      intro h hk x
      have hn : ∀ m : ℕ, ‖(m:ℂ) * h‖ = m * ‖h‖ := fun m => by
        rw [norm_mul, Complex.norm_natCast]
      rw [hn] at hk
      push_cast at hk
      have h1 : (k:ℝ) * ‖h‖ ≤ (k+1) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h2 : ‖h‖ ≤ (k+1) * ‖h‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by linarith [k.cast_nonneg (α := ℝ)])
      have hkh : ‖(k:ℂ) * h‖ < ε/2 := by rw [hn]; linarith
      have e : ((k+1 : ℕ) : ℂ) * h = h + (k:ℂ) * h := by push_cast; ring
      rw [e, hgroup h _ (by linarith) hkh, ih h hkh, Function.iterate_succ_apply']
  -- the global flow
  have hindep : ∀ (t : ℂ) (n m : ℕ), 0 < n → 0 < m → ‖t / n‖ < ε/2 → ‖t / m‖ < ε/2 →
      ∀ x, (φ (t / n))^[n] x = (φ (t / m))^[m] x := by
    intro t n m hn hm htn htm x
    have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmc : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have e1 : (m:ℂ) * (t / (n * m)) = t / n := by field_simp; ring
    have e2 : (n:ℂ) * (t / (n * m)) = t / m := by field_simp; ring
    have f1 : φ (t / n) = (φ (t / (n * m)))^[m] := funext fun y => by
      rw [← e1]
      exact hiter m _ (by rw [e1]; exact htn) y
    have f2 : φ (t / m) = (φ (t / (n * m)))^[n] := funext fun y => by
      rw [← e2]
      exact hiter n _ (by rw [e2]; exact htm) y
    rw [f1, f2, ← Function.iterate_mul, ← Function.iterate_mul, Nat.mul_comm m n]
  obtain ⟨M, hMdef⟩ : ∃ M : ℂ → ℕ, M = fun t => ⌊4 * ‖t‖ / ε⌋₊ + 1 := ⟨_, rfl⟩
  have hM0 : ∀ t, 0 < M t := fun t => by rw [hMdef]; exact Nat.succ_pos _
  have hquot : ∀ (t : ℂ) (n : ℕ), 4 * ‖t‖ / ε < n → ‖t / n‖ < ε/4 := by
    intro t n h
    have hn : (0:ℝ) < n := lt_of_le_of_lt (by positivity) h
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hn]
    rw [div_lt_iff₀ hε] at h
    linarith
  have hMq : ∀ t, ‖t / M t‖ < ε/4 := fun t => by
    refine hquot t _ ?_
    rw [hMdef]
    push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℂ → N → N, Φ = fun t => (φ (t / M t))^[M t] := ⟨_, rfl⟩
  have hΦ : ∀ (t : ℂ) (n : ℕ), 0 < n → ‖t / n‖ < ε/2 → ∀ x, Φ t x = (φ (t / n))^[n] x := by
    intro t n hn htn x
    rw [hΦdef]
    exact hindep t _ n (hM0 t) hn ((hMq t).trans (by linarith)) htn x
  have hΦsmall : ∀ t : ℂ, ‖t‖ < ε/2 → ∀ x, Φ t x = φ t x := by
    intro t ht x
    have h := hΦ t 1 one_pos (by rwa [Nat.cast_one, div_one]) x
    rwa [Nat.cast_one, div_one] at h
  have hgroupΦ : ∀ a b x, Φ (a + b) x = Φ a (Φ b x) := by
    intro a b x
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * (‖a‖ + ‖b‖) / ε)
    have hn0 : 0 < n := by
      have : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
      exact_mod_cast this
    have hle : ∀ c : ℂ, ‖c‖ ≤ ‖a‖ + ‖b‖ → ‖c / n‖ < ε/4 := fun c hc =>
      hquot c n (lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hε.le) hn)
    have ha := hle a (le_add_of_nonneg_right (norm_nonneg _))
    have hb := hle b (le_add_of_nonneg_left (norm_nonneg _))
    have hab := hle (a + b) (norm_add_le _ _)
    have ha' : ‖a / n‖ < ε/2 := ha.trans (by linarith)
    have hb' : ‖b / n‖ < ε/2 := hb.trans (by linarith)
    have hcomp : φ ((a + b) / n) = φ (a / n) ∘ φ (b / n) := funext fun y => by
      rw [add_div]
      exact hgroup _ _ ha' hb' y
    have hcomm : Function.Commute (φ (a / n)) (φ (b / n)) := fun y => by
      rw [← hgroup _ _ ha' hb', add_comm, hgroup _ _ hb' ha']
    rw [hΦ (a + b) n hn0 (hab.trans (by linarith)), hΦ b n hn0 hb', hΦ a n hn0 ha', hcomp,
      hcomm.comp_iterate]
    rfl
  -- regularity of the local flow
  have hUx : ∀ x, IsOpen (A.ψ (p x).1 '' ball (0:ℂ) (11/8)) ∧
      x ∈ A.ψ (p x).1 '' ball (0:ℂ) (11/8) := fun x =>
    ⟨A.openImage _ _ isOpen_ball h1384, ⟨_, h113 (hp1 x), hpx x⟩⟩
  have hφchart : ∀ x, ∀ y ∈ A.ψ (p x).1 '' ball (0:ℂ) (11/8), ∀ t ∈ ball (0:ℂ) ε,
      φ t y = A.ψ (p x).1 (Z (p x).1 t (A.κ (p x).1 y)) := by
    intro x y hy t ht
    have h := A.toDiscAtlas.eq_ψ_κ (image_mono h1384 hy)
    obtain ⟨w, hw, rfl⟩ := hy
    rw [A.κψ _ w (h1384 hw)]
    exact hφeq _ _ w hw rfl t ht
  have hφsm : ∀ t ∈ ball (0:ℂ) ε, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (φ t) := by
    intro t ht x
    obtain ⟨hUo, hxU⟩ := hUx x
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A.κ (p x).1) (A.ψ (p x).1 '' ball (0:ℂ) (11/8)) :=
      (A.κ_smooth _).mono (image_mono h1384)
    have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Z (p x).1 t) (ball (0:ℂ) (11/8)) :=
      (((hZh _ t ht).analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
        ).contMDiffOn
    have h3 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun y => A.ψ (p x).1 (Z (p x).1 t (A.κ (p x).1 y))) (A.ψ (p x).1 '' ball (0:ℂ) (11/8)) := by
      refine (A.ψ_smooth (p x).1).comp (h2.comp h1 fun y hy => ?_) fun y hy => ?_
      · obtain ⟨w, hw, rfl⟩ := hy
        rw [mem_preimage, A.κψ _ w (h1384 hw)]
        exact hw
      · obtain ⟨w, hw, rfl⟩ := hy
        rw [mem_preimage]
        simp only [Function.comp_apply, A.κψ _ w (h1384 hw)]
        exact hZin4 _ t w hw
    exact (h3.congr fun y hy => hφchart x y hy t ht).contMDiffAt (hUo.mem_nhds hxU)
  have hφcont : ContinuousOn (fun q : ℂ × N => φ q.1 q.2) (ball (0:ℂ) ε ×ˢ univ) := by
    rintro ⟨t0, x⟩ ⟨ht0, -⟩
    obtain ⟨hUo, hxU⟩ := hUx x
    have hnhds : ball (0:ℂ) ε ×ˢ (A.ψ (p x).1 '' ball (0:ℂ) (11/8)) ∈ 𝓝 (t0, x) :=
      (isOpen_ball.prod hUo).mem_nhds ⟨ht0, hxU⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hκ : ContinuousAt (A.κ (p x).1) x :=
      ((A.κ_smooth (p x).1).continuousOn.mono (image_mono h1384)).continuousAt (hUo.mem_nhds hxU)
    have hk : A.κ (p x).1 x ∈ ball (0:ℂ) (11/8) := by
      obtain ⟨w, hw, e⟩ := hxU
      have h := A.κψ (p x).1 w (h1384 hw)
      rw [e] at h
      rw [h]
      exact hw
    have hZq : ContinuousAt (fun q : ℂ × N => Z (p x).1 q.1 (A.κ (p x).1 q.2)) (t0, x) :=
      ContinuousAt.comp (g := fun q : ℂ × ℂ => Z (p x).1 q.1 q.2)
        (f := fun q : ℂ × N => (q.1, A.κ (p x).1 q.2)) (hZc _).continuousAt
        (continuousAt_fst.prod (ContinuousAt.comp (g := A.κ (p x).1) (f := Prod.snd)
          (x := (t0, x)) hκ continuousAt_snd))
    have h : ContinuousAt (fun q : ℂ × N => A.ψ (p x).1 (Z (p x).1 q.1 (A.κ (p x).1 q.2)))
        (t0, x) :=
      ContinuousAt.comp (g := A.ψ (p x).1)
        (f := fun q : ℂ × N => Z (p x).1 q.1 (A.κ (p x).1 q.2)) (x := (t0, x))
        (hψc _ _ (hZin4 _ t0 _ hk)) hZq
    refine h.congr ?_
    filter_upwards [hnhds] with q hq
    exact (hφchart x q.2 hq.2 q.1 hq.1).symm
  refine ⟨Φ, ?_, ?_, ?_, ?_, hgroupΦ, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun ⟨t0, x0⟩ => ?_
    obtain ⟨n, hndef⟩ : ∃ n, n = M t0 := ⟨_, rfl⟩
    have hn0 : 0 < n := hndef ▸ hM0 t0
    obtain ⟨W, hWdef⟩ : ∃ W : Set ℂ, W = {t : ℂ | ‖t / (n:ℂ)‖ < ε/2} := ⟨_, rfl⟩
    have hWo : IsOpen W := by
      rw [hWdef]
      exact isOpen_lt (continuous_norm.comp (continuous_id.div_const _)) continuous_const
    have ht0 : t0 ∈ W := by
      rw [hWdef]
      exact (hndef ▸ hMq t0).trans (by linarith)
    have hit : ∀ k : ℕ, ContinuousOn (fun q : ℂ × N => (φ (q.1 / n))^[k] q.2) (W ×ˢ univ) := by
      intro k
      induction k with
      | zero => exact continuousOn_snd
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        refine hφcont.comp ((continuousOn_fst.div_const _).prod ih) fun q hq => ⟨?_, mem_univ _⟩
        rw [hWdef] at hq
        exact hsmall _ hq.1
    have h := (hit n).continuousAt ((hWo.prod isOpen_univ).mem_nhds
      (show (t0, x0) ∈ W ×ˢ univ from ⟨ht0, mem_univ _⟩))
    refine h.congr ?_
    filter_upwards [(hWo.prod isOpen_univ).mem_nhds
      (show (t0, x0) ∈ W ×ˢ univ from ⟨ht0, mem_univ _⟩)] with q hq
    rw [hWdef] at hq
    exact (hΦ q.1 n hn0 hq.1 q.2).symm
  · intro t
    have h : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (φ (t / M t)) :=
      hφsm _ (hsmall _ ((hMq t).trans (by linarith)))
    have hit : ∀ k : ℕ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ((φ (t / M t))^[k]) := by
      intro k
      induction k with
      | zero => exact contMDiff_id
      | succ k ih =>
        rw [Function.iterate_succ]
        exact ih.comp h
    rw [hΦdef]
    exact hit (M t)
  · intro x t0
    obtain ⟨y, hy⟩ : ∃ y, y = Φ t0 x := ⟨_, rfl⟩
    have hr : 0 < ε/2 := by positivity
    have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun s => Z (p y).1 s (p y).2) (ball (0:ℂ) ε) := by
      have hd : DifferentiableOn ℂ (fun s => Z (p y).1 s (p y).2) (ball (0:ℂ) ε) := fun s hs =>
        (hZd _ _ (h113 (hp1 y)) s hs).differentiableAt.differentiableWithinAt
      exact ((hd.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
        ).contMDiffOn
    have h3 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun s => A.ψ (p y).1 (Z (p y).1 s (p y).2))
        (ball (0:ℂ) ε) :=
      (A.ψ_smooth (p y).1).comp h2 fun s _ => hZin4 _ s _ (h113 (hp1 y))
    have hsub : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t : ℂ => t - t0) :=
      (contDiff_id.sub contDiff_const).contMDiff
    have h4 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun t => A.ψ (p y).1 (Z (p y).1 (t - t0) (p y).2)) (ball t0 (ε/2)) := by
      refine h3.comp hsub.contMDiffOn fun t ht => ?_
      rw [mem_preimage, mem_ball_zero_iff, ← dist_eq_norm]
      exact lt_trans (mem_ball.mp ht) (by linarith)
    refine (h4.congr fun t ht => ?_).contMDiffAt (ball_mem_nhds t0 hr)
    have hs : ‖t - t0‖ < ε/2 := by
      rw [← dist_eq_norm]
      exact mem_ball.mp ht
    calc Φ t x = Φ ((t - t0) + t0) x := by rw [sub_add_cancel]
      _ = Φ (t - t0) y := by rw [hgroupΦ, hy]
      _ = φ (t - t0) y := hΦsmall _ hs _
      _ = A.ψ (p y).1 (Z (p y).1 (t - t0) (p y).2) := by rw [hφdef]
  · intro x
    rw [hΦsmall 0 (by rw [norm_zero]; positivity), hφ0]
  · intro t s hs
    have hfix : ∀ u ∈ ball (0:ℂ) ε, φ u s = s := by
      have hw := hp1 s
      have hw4 : (p s).2 ∈ ball (0:ℂ) 4 := h1384 (h113 hw)
      have hk : A.κ (p s).1 s = (p s).2 := by
        have h := A.κψ (p s).1 (p s).2 hw4
        rw [hpx s] at h
        exact h
      have hc : IsSol A F (fun _ => s) (ball (0:ℂ) ε) := by
        intro u _
        refine ⟨continuousAt_const, (p s).1,
          ⟨_, ball_subset_ball (by norm_num) hw, hpx s⟩, ?_⟩
        have h0 : F.V (p s).1 (p s).2 = 0 :=
          F.fixed _ _ (h13874 (h113 hw)) (by rw [hpx s]; exact hs)
        rw [hk, h0]
        exact hasDerivAt_const u _
      exact fun u hu => sol_unique A F _ isOpen_ball hball _ _ (hφsol s) hc 0 h0ε (hφ0 s) hu
    rw [hΦdef]
    exact Function.iterate_fixed (hfix _ (hsmall _ ((hMq t).trans (by linarith)))) _
  · obtain ⟨j, w, hw, hne⟩ := F.ne
    have hw1 : w ∈ ball (0:ℂ) (11/8) := closedBall_subset_ball (by norm_num) hw
    obtain ⟨t, ht, htw⟩ : ∃ t ∈ ball (0:ℂ) (ε/2), Z j t w ≠ w := by
      by_contra h
      push_neg at h
      have e : (fun t => Z j t w) =ᶠ[𝓝 0] fun _ => w := by
        filter_upwards [ball_mem_nhds (0:ℂ) (by positivity : 0 < ε/2)] with t ht using h t ht
      have h1 := hZd j w hw1 0 h0ε
      have h2 : HasDerivAt (fun t => Z j t w) 0 0 := (hasDerivAt_const 0 w).congr_of_eventuallyEq e
      have h3 := h1.unique h2
      rw [hZ0] at h3
      exact hne h3
    have htn : ‖t‖ < ε/2 := mem_ball_zero_iff.mp ht
    refine ⟨t, A.ψ j w, fun h => htw ?_⟩
    rw [hΦsmall t htn, hφeq _ j w hw1 rfl t (hsmall _ htn)] at h
    exact A.toDiscAtlas.injOn j (hZin4 j t w hw1) (h1384 hw1) h

end ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

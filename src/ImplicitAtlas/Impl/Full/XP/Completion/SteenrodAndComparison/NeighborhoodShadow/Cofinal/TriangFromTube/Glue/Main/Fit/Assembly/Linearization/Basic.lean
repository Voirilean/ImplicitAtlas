import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization.Stability
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Linearizing a good map in one chart on a fine thick subdivision -/

open scoped Classical Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Specs.Full.XP.TrfFitting

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization

set_option maxHeartbeats 2000000 in
theorem proved : ThickSubdivision → Linearize := by
  intro hthick B _ _ _ _ n _ _ V _ F g h C hC hCg e he K hK hKe
  -- the radius and the cutoff
  obtain ⟨r0, hr0, hr0e⟩ := hK.exists_cthickening_subset_open e.open_target hKe
  set r : ℝ := r0 / 5 with hrdef
  have hr : 0 < r := by positivity
  have h5r : Metric.cthickening (5 * r) K ⊆ e.target := by
    have : 5 * r = r0 := by rw [hrdef]; ring
    rw [this]; exact hr0e
  have hsub : ∀ a b : ℝ, a ≤ b → Metric.cthickening a K ⊆ Metric.cthickening b K :=
    fun a b hab => Metric.cthickening_mono hab K
  have htg : ∀ a : ℝ, a ≤ 5 * r → Metric.cthickening a K ⊆ e.target :=
    fun a ha => (hsub a _ ha).trans h5r
  have hcomp : ∀ a : ℝ, a ≤ 5 * r → IsCompact (e.symm '' Metric.cthickening a K) := by
    intro a ha
    have hk : IsCompact (Metric.cthickening a K) := hK.cthickening
    exact hk.image_of_continuousOn (e.continuousOn_symm.mono (htg a ha))
  have hmemimg : ∀ (a : ℝ), a ≤ 5 * r → ∀ b : B,
      (b ∈ e.symm '' Metric.cthickening a K ↔ b ∈ e.source ∧ e b ∈ Metric.cthickening a K) := by
    intro a ha b
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e.map_target (htg a ha hv), by rwa [e.right_inv (htg a ha hv)]⟩
    · rintro ⟨hb, hv⟩
      exact ⟨e b, hv, e.left_inv hb⟩
  have hφ : ∃ φ : VFC.Rn n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ v, 0 ≤ φ v ∧ φ v ≤ 1) ∧
      (∀ v ∈ Metric.cthickening (2 * r) K, φ v = 1) ∧
      (∀ v, φ v ≠ 0 → v ∈ Metric.cthickening (3 * r) K) := by
    have hdis : Disjoint (Metric.thickening (3 * r) K)ᶜ (Metric.cthickening (2 * r) K) := by
      rw [Set.disjoint_compl_left_iff_subset]
      exact Metric.cthickening_subset_thickening' (by linarith) (by linarith) K
    obtain ⟨f, hf0, hf1, hf01⟩ := exists_smooth_zero_one_of_isClosed
      𝓘(ℝ, VFC.Rn n) Metric.isOpen_thickening.isClosed_compl Metric.isClosed_cthickening
      hdis
    have hsupp : ∀ v, f v ≠ 0 → v ∈ Metric.cthickening (3 * r) K := by
      intro v hv
      by_contra hcon
      refine hv (hf0 (show v ∈ (Metric.thickening (3 * r) K)ᶜ from fun hv' => ?_))
      exact hcon (Metric.thickening_subset_cthickening _ _ hv')
    refine ⟨f, f.contMDiff.contDiff, ?_, fun v => hf01 v, fun v hv => hf1 hv, hsupp⟩
    have h3 : IsCompact (Metric.cthickening (3 * r) K) := hK.cthickening
    exact HasCompactSupport.intro h3 fun v hv => by_contra fun h => hv (hsupp v h)
  obtain ⟨φ, hφs, hφc, hφ01, hφ1, hφsupp⟩ := hφ
  obtain ⟨Lφ, hLφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφs (by simp)
  -- the thickness constant
  obtain ⟨κ, hκsub⟩ := hthick V F h.complex
  -- the chart expressions of `g` on the faces
  have hΦ : ∀ A : F, ∃ Φ : (V → ℝ) → B, ∀ x ∈ face (A : Finset V),
      ContMDiffAt 𝓘(ℝ, V → ℝ) 𝓘(ℝ, VFC.Rn n) 1 Φ x ∧ Φ x = g x := fun A => h.smooth A A.2
  choose Φ hΦ using hΦ
  set Ψ : F → (V → ℝ) → VFC.Rn n := fun A x => e (Φ A x) with hΨ
  have hemax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, VFC.Rn n) ∞ B := IsManifold.subset_maximalAtlas he
  set P : F → Set (V → ℝ) :=
    fun A => face (A : Finset V) ∩ g ⁻¹' (e.symm '' Metric.cthickening (3 * r) K) with hPdef
  have hPc : ∀ A : F, IsCompact (P A) := by
    intro A
    refine (face_isCompact (A : Finset V)).of_isClosed_subset ?_ Set.inter_subset_left
    exact (good_continuousOn_face h A.2).preimage_isClosed_of_isClosed (face_isClosed _)
      (hcomp _ (by linarith)).isClosed
  have hPsrc : ∀ A : F, ∀ x ∈ P A, g x ∈ e.source ∧ e (g x) ∈ Metric.cthickening (3 * r) K :=
    fun A x hx => (hmemimg _ (by linarith) _).1 hx.2
  have hΨd : ∀ A : F, ∀ x ∈ P A, ContDiffAt ℝ 1 (Ψ A) x := by
    intro A x hx
    have h1 := (hΦ A x hx.1).1
    have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) 1 e (Φ A x) := by
      rw [(hΦ A x hx.1).2]
      exact ((contMDiffOn_of_mem_maximalAtlas hemax).contMDiffAt
        (e.open_source.mem_nhds (hPsrc A x hx).1)).of_le (mod_cast le_top)
    exact (h2.comp x h1).contDiffAt
  -- a bound for the derivatives
  have hMA : ∀ A : F, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ P A, ‖fderiv ℝ (Ψ A) x‖ ≤ M := by
    intro A
    have h1 : ContinuousOn (fun x => fderiv ℝ (Ψ A) x) (P A) := fun x hx =>
      ((hΨd A x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (hPc A).exists_bound_of_continuousOn h1
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  choose MA hMA0 hMA using hMA
  set M : ℝ := ∑ A : F, MA A with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun A _ => hMA0 A
  have hM : ∀ A : F, ∀ x ∈ P A, ‖fderiv ℝ (Ψ A) x‖ ≤ M := fun A x hx =>
    (hMA A x hx).trans (Finset.single_le_sum (fun A _ => hMA0 A) (Finset.mem_univ A))
  -- the size of the perturbation
  obtain ⟨η, hη, hηr, hstab⟩ := stability h C hC hCg e he K hK r hr h5r
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set C0 : ℝ := Lφ * (M + 1) + |κ| + 1 with hC0
  have hC01 : 1 ≤ C0 := by
    have h1 : (0 : ℝ) ≤ Lφ * (M + 1) := mul_nonneg Lφ.2 (by linarith)
    have h2 := abs_nonneg κ
    linarith
  set ε : ℝ := min 1 (η / (2 * C0 * N + 1)) with hεdef
  have hden : 0 < 2 * C0 * N + 1 := by
    have : 0 ≤ 2 * C0 * N := mul_nonneg (by linarith) hN0
    linarith
  have hε : 0 < ε := lt_min one_pos (div_pos hη hden)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεN : 2 * (C0 * ε) * N ≤ η := by
    have h1 : ε ≤ η / (2 * C0 * N + 1) := min_le_right _ _
    rw [le_div_iff₀ hden] at h1
    nlinarith
  -- the fineness
  have hδ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ε * δ ≤ η ∧
      (∀ A : F, ∀ x ∈ P A, ∀ y ∈ face (A : Finset V), dist y x < δ →
        g y ∈ e.source ∧ dist (e (g y)) (e (g x)) < r) ∧
      (∀ A : F, ∀ x ∈ P A, ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ (Ψ A) y ∧
        ‖fderiv ℝ (Ψ A) y - fderiv ℝ (Ψ A) x‖ ≤ ε) := by
    have q1 : ∀ A : F, ∃ δ > (0 : ℝ), ∀ x ∈ P A, ∀ y ∈ face (A : Finset V), dist y x < δ →
        g y ∈ e.source ∧ dist (e (g y)) (e (g x)) < r := by
      intro A
      have hgA := good_continuousOn_face h A.2
      have h1 : ∀ x : P A, ∃ ρ > (0 : ℝ), ∀ y ∈ face (A : Finset V), dist y x < ρ →
          g y ∈ e.source ∧ dist (e (g y)) (e (g x)) < r / 2 := by
        intro x
        have hxs := (hPsrc A x x.2).1
        have h2 : ∀ᶠ y in 𝓝[face (A : Finset V)] (x : V → ℝ),
            g y ∈ e.source ∧ dist (e (g y)) (e (g x)) < r / 2 := by
          have h3 : ∀ᶠ b in 𝓝 (g x), b ∈ e.source ∧ dist (e b) (e (g x)) < r / 2 :=
            Filter.Eventually.and (e.open_source.mem_nhds hxs)
              (Metric.tendsto_nhds.1 (e.continuousAt hxs) _ (half_pos hr))
          exact (hgA x x.2.1).eventually h3
        obtain ⟨ρ, hρ, h4⟩ := Metric.mem_nhdsWithin_iff.1 h2
        exact ⟨ρ, hρ, fun y hy hyx => h4 ⟨Metric.mem_ball.2 hyx, hy⟩⟩
      choose ρ hρ H using h1
      obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (hPc A)
        (c := fun x : P A => Metric.ball (x : V → ℝ) (ρ x)) (fun _ => Metric.isOpen_ball)
        (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ _)⟩)
      refine ⟨δ, hδ, fun x hx y hy hyx => ?_⟩
      obtain ⟨i, hi⟩ := hL x hx
      have hx' := Metric.mem_ball.1 (hi (Metric.mem_ball_self hδ))
      have hy' := Metric.mem_ball.1 (hi (Metric.mem_ball.2 hyx))
      have a := H i x hx.1 hx'
      have b := H i y hy hy'
      refine ⟨b.1, ?_⟩
      have := dist_triangle_right (e (g y)) (e (g x)) (e (g i))
      linarith [a.2, b.2]
    have q2 : ∀ A : F, ∃ δ > (0 : ℝ), ∀ x ∈ P A, ∀ y ∈ Metric.ball x δ,
        DifferentiableAt ℝ (Ψ A) y ∧ ‖fderiv ℝ (Ψ A) y - fderiv ℝ (Ψ A) x‖ ≤ ε :=
      fun A => uniform_fderiv (Ψ A) (P A) (hPc A) (hΨd A) ε hε
    have mono : ∀ (Q : ℝ → Prop), (∃ δ > (0 : ℝ), Q δ) → (∀ a b : ℝ, a ≤ b → Q b → Q a) →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q δ := by
      rintro Q ⟨δ, hδ, hQ⟩ hm
      filter_upwards [Ioo_mem_nhdsWithin_Ioi (Set.left_mem_Ico.2 hδ)] with a ha
      exact hm a δ ha.2.le hQ
    have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ A : F, ∀ x ∈ P A, ∀ y ∈ face (A : Finset V),
        dist y x < δ → g y ∈ e.source ∧ dist (e (g y)) (e (g x)) < r := by
      rw [Filter.eventually_all]
      intro A
      exact mono _ (q1 A) fun a b hab hb x hx y hy hyx => hb x hx y hy (hyx.trans_le hab)
    have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ A : F, ∀ x ∈ P A, ∀ y ∈ Metric.ball x δ,
        DifferentiableAt ℝ (Ψ A) y ∧ ‖fderiv ℝ (Ψ A) y - fderiv ℝ (Ψ A) x‖ ≤ ε := by
      rw [Filter.eventually_all]
      intro A
      exact mono _ (q2 A) fun a b hab hb x hx y hy =>
        hb x hx y (Metric.ball_subset_ball hab hy)
    have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ min 1 (η / ε) :=
      mono (fun δ => δ ≤ min 1 (η / ε)) ⟨_, lt_min one_pos (div_pos hη hε), le_rfl⟩
        fun a b hab hb => hab.trans hb
    obtain ⟨δ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((e1.and e2).and e3).and
      (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioi (0 : ℝ))).exists
    refine ⟨δ, h4, h3.trans (min_le_left _ _), ?_, h1, h2⟩
    have h5 := h3.trans (min_le_right _ _)
    rw [le_div_iff₀ hε] at h5
    linarith
  obtain ⟨δ, hδ0, hδ1, hεδ, hQ1, hQ2⟩ := hδ
  -- the subdivision
  obtain ⟨W, hW, G, q, hGc, hbij, hcar, hfine, hthk⟩ := hκsub (δ / 2) (half_pos hδ0)
  set lq : (W → ℝ) → (V → ℝ) := lin q with hlq
  have hlqc : Continuous lq := by
    rw [hlq]
    exact continuous_finset_sum _ fun w _ => (continuous_apply w).smul continuous_const
  set p : W → VFC.Rn n := fun w => e (g (q w)) with hp
  set S : (W → ℝ) → VFC.Rn n := lin p with hS
  have hScd : ContDiff ℝ 1 S := by
    rw [hS]
    exact ContDiff.sum fun w _ => (contDiff_apply ℝ ℝ w).smul contDiff_const
  set H : (W → ℝ) → B := fun t => g (lq t) with hH
  set D : (W → ℝ) → VFC.Rn n :=
    fun t => if H t ∈ e.source then φ (e (H t)) • (S t - e (H t)) else 0 with hD
  set g' : (W → ℝ) → B := fun t => if H t ∈ e.source then e.symm (e (H t) + D t) else H t with hg'
  have hface : ∀ Bf ∈ G, ∃ A : F, (∀ w ∈ Bf, q w ∈ face (A : Finset V)) ∧
      ∀ t ∈ face Bf, lq t ∈ face (A : Finset V) := by
    intro Bf hBf
    obtain ⟨A, hA, h1⟩ := hcar Bf hBf
    exact ⟨⟨A, hA⟩, h1, fun t ht => lin_mem_of_convex (face_convex A) q ht h1⟩
  -- estimates on the faces which meet the support of the cutoff
  have hmain : ∀ Bf ∈ G, ∀ t0 ∈ face Bf, H t0 ∈ e.symm '' Metric.cthickening (3 * r) K →
      (∀ t ∈ face Bf, H t ∈ e.source ∧ dist (e (H t)) (e (H t0)) < r ∧
        ‖S t - e (H t)‖ ≤ ε * δ) ∧
      (∀ t ∈ face Bf, ∀ t' ∈ face Bf, ‖D t - D t'‖ ≤ C0 * ε * dist (lq t) (lq t')) := by
    intro Bf hBf t0 ht0 hH0
    obtain ⟨A, hqA, hlA⟩ := hface Bf hBf
    set x0 := lq t0 with hx0
    have hx0P : x0 ∈ P A := ⟨hlA t0 ht0, hH0⟩
    have hqq : ∀ w ∈ Bf, ∀ w' ∈ Bf, ‖q w' - q w‖ ≤ δ / 2 := by
      intro w hw w' hw'
      rw [← dist_eq_norm]
      exact hfine Bf hBf w' hw' w hw
    have hqx0 : ∀ w ∈ Bf, dist (q w) x0 ≤ δ / 2 := by
      intro w hw
      rw [dist_comm, dist_eq_norm]
      exact norm_lin_sub_le q ht0 (q w) _ fun w' hw' => hqq w hw w' hw'
    have hxx0 : ∀ t ∈ face Bf, lq t ∈ Metric.closedBall x0 (δ / 2) := fun t ht =>
      lin_mem_of_convex (convex_closedBall x0 (δ / 2)) q ht fun w hw =>
        Metric.mem_closedBall.2 (hqx0 w hw)
    have hball : ∀ x : V → ℝ, dist x x0 ≤ δ / 2 → x ∈ Metric.ball x0 δ := fun x hx =>
      Metric.mem_ball.2 (by linarith)
    have hqx : ∀ t ∈ face Bf, ∀ w ∈ Bf, ‖q w - lq t‖ ≤ δ := by
      intro t ht w hw
      rw [← dist_eq_norm, dist_comm, dist_eq_norm]
      refine (norm_lin_sub_le q ht (q w) (δ / 2) fun w' hw' => hqq w hw w' hw').trans ?_
      linarith
    have hsrc : ∀ x ∈ face (A : Finset V), dist x x0 ≤ δ / 2 →
        g x ∈ e.source ∧ dist (e (g x)) (e (g x0)) < r := fun x hx hd =>
      hQ1 A x0 hx0P x hx (by linarith)
    have hΨg : ∀ x ∈ face (A : Finset V), Ψ A x = e (g x) := by
      intro x hx
      simp only [hΨ, (hΦ A x hx).2]
    set Dv := fderiv ℝ (Ψ A) x0 with hDv
    set R : (V → ℝ) → VFC.Rn n := fun y => Ψ A y - Dv y with hR
    have hRlip : ∀ y ∈ Metric.ball x0 δ, ∀ y' ∈ Metric.ball x0 δ,
        ‖R y - R y'‖ ≤ ε * ‖y - y'‖ := by
      intro y hy y' hy'
      have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := Ψ A)
        (s := Metric.ball x0 δ) (φ := Dv) (C := ε) (fun z hz => (hQ2 A x0 hx0P z hz).1)
        (fun z hz => (hQ2 A x0 hx0P z hz).2) (convex_ball x0 δ) hy' hy
      have e1 : R y - R y' = Ψ A y - Ψ A y' - Dv (y - y') := by
        simp only [hR, map_sub]
        abel
      rw [e1]
      exact h1
    have hΨlip : ∀ y ∈ Metric.ball x0 δ, ∀ y' ∈ Metric.ball x0 δ,
        ‖Ψ A y - Ψ A y'‖ ≤ (M + 1) * ‖y - y'‖ := by
      intro y hy y' hy'
      have e1 : Ψ A y - Ψ A y' = (R y - R y') + Dv (y - y') := by
        simp only [hR, map_sub]
        abel
      have h1 := hRlip y hy y' hy'
      have h2 : ‖Dv (y - y')‖ ≤ M * ‖y - y'‖ :=
        (Dv.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM A x0 hx0P) (norm_nonneg _))
      have h3 : ε * ‖y - y'‖ ≤ 1 * ‖y - y'‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg _)
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith
    set u : W → VFC.Rn n := fun w => R (q w) with hu
    have hqball : ∀ w ∈ Bf, q w ∈ Metric.ball x0 δ := fun w hw => hball _ (hqx0 w hw)
    have hxball : ∀ t ∈ face Bf, lq t ∈ Metric.ball x0 δ := fun t ht =>
      hball _ (Metric.mem_closedBall.1 (hxx0 t ht))
    have hHsrc : ∀ t ∈ face Bf, H t ∈ e.source ∧ dist (e (H t)) (e (H t0)) < r := fun t ht =>
      hsrc _ (hlA t ht) (Metric.mem_closedBall.1 (hxx0 t ht))
    have hHΨ : ∀ t ∈ face Bf, e (H t) = Ψ A (lq t) := fun t ht => (hΨg _ (hlA t ht)).symm
    have hE : ∀ t ∈ face Bf, S t - e (H t) = lin u t - R (lq t) := by
      intro t ht
      have h1 : S t = lin u t + Dv (lq t) := by
        have h2 : Dv (lq t) = ∑ w, t w • Dv (q w) := by
          rw [hlq]
          simp only [lin, map_sum, map_smul]
        rw [h2, hS]
        simp only [lin]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← smul_add]
        by_cases hw : t w = 0
        · simp [hw]
        · have hwB := ht.2.2 w hw
          have h3 : p w = u w + Dv (q w) := by
            simp only [hu, hR, sub_add_cancel]
            exact (hΨg _ (hqA w hwB)).symm
          rw [h3]
      rw [h1, hHΨ t ht]
      simp only [hR]
      abel
    have hEn : ∀ t ∈ face Bf, ‖S t - e (H t)‖ ≤ ε * δ := by
      intro t ht
      rw [hE t ht]
      refine norm_lin_sub_le u ht (R (lq t)) _ fun w hw => ?_
      exact (hRlip _ (hqball w hw) _ (hxball t ht)).trans
        (mul_le_mul_of_nonneg_left (hqx t ht w hw) hε.le)
    refine ⟨fun t ht => ⟨(hHsrc t ht).1, (hHsrc t ht).2, hEn t ht⟩, fun t ht t' ht' => ?_⟩
    have hd0 : (0 : ℝ) ≤ dist (lq t) (lq t') := dist_nonneg
    have h1 : ‖lin u t - lin u t'‖ ≤ |κ| * ε * dist (lq t) (lq t') := by
      refine norm_lin_le_of_thick q Bf κ (hthk Bf hBf) u ε hε.le (fun w hw w' hw' => ?_) ht ht'
      rw [dist_eq_norm]
      exact hRlip _ (hqball w hw) _ (hqball w' hw')
    have h2 : ‖R (lq t) - R (lq t')‖ ≤ ε * dist (lq t) (lq t') := by
      rw [dist_eq_norm]
      exact hRlip _ (hxball t ht) _ (hxball t' ht')
    have h3 : ‖(S t - e (H t)) - (S t' - e (H t'))‖ ≤ (|κ| + 1) * ε * dist (lq t) (lq t') := by
      rw [hE t ht, hE t' ht']
      have e1 : lin u t - R (lq t) - (lin u t' - R (lq t'))
          = (lin u t - lin u t') - (R (lq t) - R (lq t')) := by abel
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      have e2 : (|κ| + 1) * ε * dist (lq t) (lq t')
          = |κ| * ε * dist (lq t) (lq t') + ε * dist (lq t) (lq t') := by ring
      rw [e2]
      exact add_le_add h1 h2
    have h4 : dist (e (H t)) (e (H t')) ≤ (M + 1) * dist (lq t) (lq t') := by
      rw [hHΨ t ht, hHΨ t' ht', dist_eq_norm, dist_eq_norm]
      exact hΨlip _ (hxball t ht) _ (hxball t' ht')
    have hDt : ∀ s ∈ face Bf, D s = φ (e (H s)) • (S s - e (H s)) := by
      intro s hs
      simp only [hD, if_pos (hHsrc s hs).1]
    rw [hDt t ht, hDt t' ht']
    set a := e (H t) with ha
    set a' := e (H t') with ha'
    set E := S t - a with hEa
    set E' := S t' - a' with hEa'
    have e1 : ∀ (α β : ℝ) (X Y : VFC.Rn n), α • X - β • Y = (α - β) • X + β • (X - Y) := by
      intro α β X Y
      rw [sub_smul, smul_sub]
      abel
    rw [e1 (φ a) (φ a') E E']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h5 : ‖φ a - φ a'‖ ≤ Lφ * ((M + 1) * dist (lq t) (lq t')) := by
      rw [← dist_eq_norm]
      exact (hLφ.dist_le_mul a a').trans (mul_le_mul_of_nonneg_left h4 Lφ.2)
    have h6 : ‖E‖ ≤ ε := by
      refine (hEn t ht).trans ?_
      have := mul_le_mul_of_nonneg_left hδ1 hε.le
      linarith
    have h7 : ‖φ a'‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 a').1]
      exact (hφ01 a').2
    have h8 : ‖φ a - φ a'‖ * ‖E‖ ≤ (Lφ * ((M + 1) * dist (lq t) (lq t'))) * ε :=
      mul_le_mul h5 h6 (norm_nonneg _)
        (mul_nonneg Lφ.2 (mul_nonneg (by linarith) hd0))
    have h9 : ‖φ a'‖ * ‖E - E'‖ ≤ 1 * ((|κ| + 1) * ε * dist (lq t) (lq t')) :=
      mul_le_mul h7 h3 (norm_nonneg _) zero_le_one
    have e2 : C0 * ε * dist (lq t) (lq t')
        = (Lφ * ((M + 1) * dist (lq t) (lq t'))) * ε
          + 1 * ((|κ| + 1) * ε * dist (lq t) (lq t')) := by
      rw [hC0]; ring
    rw [e2]
    exact add_le_add h8 h9
  -- the estimates on all faces
  have hDface : ∀ Bf ∈ G, (∀ t ∈ face Bf, ‖D t‖ ≤ ε * δ) ∧
      (∀ t ∈ face Bf, ∀ t' ∈ face Bf, ‖D t - D t'‖ ≤ C0 * ε * dist (lq t) (lq t')) := by
    intro Bf hBf
    by_cases hmeet : ∃ t0 ∈ face Bf, H t0 ∈ e.symm '' Metric.cthickening (3 * r) K
    · obtain ⟨t0, ht0, hH0⟩ := hmeet
      obtain ⟨h1, h2⟩ := hmain Bf hBf t0 ht0 hH0
      refine ⟨fun t ht => ?_, h2⟩
      simp only [hD, if_pos (h1 t ht).1]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ01 _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ01 _).2).trans (h1 t ht).2.2
    · have h0 : ∀ t ∈ face Bf, D t = 0 := by
        intro t ht
        by_cases hs : H t ∈ e.source
        · have h1 : φ (e (H t)) = 0 := by
            by_contra h1
            exact hmeet ⟨t, ht, (hmemimg _ (by linarith) _).2 ⟨hs, hφsupp _ h1⟩⟩
          simp only [hD, if_pos hs, h1, zero_smul]
        · simp only [hD, if_neg hs]
      refine ⟨fun t ht => ?_, fun t ht t' ht' => ?_⟩
      · rw [h0 t ht, norm_zero]; exact mul_nonneg hε.le hδ0.le
      · rw [h0 t ht, h0 t' ht', sub_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (by linarith) hε.le) dist_nonneg
  -- transport to the original complex
  set inv : (V → ℝ) → (W → ℝ) := Function.invFunOn lq (real G) with hinvdef
  have hinvmem : ∀ x ∈ real F, inv x ∈ real G ∧ lq (inv x) = x := by
    intro x hx
    obtain ⟨t, ht, htx⟩ := hbij.surjOn hx
    exact ⟨Function.invFunOn_mem ⟨t, ht, htx⟩, Function.invFunOn_eq ⟨t, ht, htx⟩⟩
  have hinvl : ∀ t ∈ real G, inv (lq t) = t := by
    intro t ht
    have h1 := hinvmem _ (hbij.mapsTo ht)
    exact hbij.injOn h1.1 ht h1.2
  set Δ : (V → ℝ) → VFC.Rn n := fun x => D (inv x) with hΔdef
  have hcov : real F ⊆ ⋃ Bf : G, lq '' face (Bf : Finset W) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hbij.surjOn hx
    obtain ⟨Bf, hBf, htB⟩ := mem_real.1 ht
    exact Set.mem_iUnion.2 ⟨⟨Bf, hBf⟩, t, htB, rfl⟩
  have hPcl : ∀ Bf : G, IsClosed (lq '' face (Bf : Finset W)) := fun Bf =>
    ((face_isCompact (Bf : Finset W)).image hlqc).isClosed
  have hΔn : ∀ x ∈ real F, ‖Δ x‖ ≤ η := by
    intro x hx
    obtain ⟨Bf, hBf, htB⟩ := mem_real.1 (hinvmem x hx).1
    exact ((hDface Bf hBf).1 _ htB).trans hεδ
  have hΔL : ∀ y ∈ real F, ∀ z ∈ real F, N * dist y z < 2 → ‖Δ y - Δ z‖ ≤ η * dist y z := by
    intro y hy z hz hclose
    have h1 := dist_le_of_cover_real (F := F) Δ (C0 * ε) (mul_nonneg (by linarith) hε.le)
      (fun Bf : G => lq '' face (Bf : Finset W)) hPcl hcov (fun Bf => ?_) hy hz hclose
    · rw [← dist_eq_norm]
      exact h1.trans (mul_le_mul_of_nonneg_right hεN dist_nonneg)
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
      have h2 := hinvl t (face_subset_real Bf.2 ht)
      have h3 := hinvl t' (face_subset_real Bf.2 ht')
      simp only [hΔdef, h2, h3]
      rw [dist_eq_norm]
      exact (hDface Bf Bf.2).2 t ht t' ht'
  have hΔs : ∀ x ∈ real F, Δ x ≠ 0 → g x ∈ e.source ∧ e (g x) ∈ Metric.cthickening (3 * r) K := by
    intro x hx h0
    have h1 := (hinvmem x hx).2
    have h2 : H (inv x) = g x := by simp only [hH, h1]
    by_cases hs : H (inv x) ∈ e.source
    · refine ⟨h2 ▸ hs, hφsupp _ fun h3 => h0 ?_⟩
      rw [h2] at hs
      simp only [hΔdef, hD, h2, if_pos hs, h3, zero_smul]
    · refine absurd ?_ h0
      simp only [hΔdef, hD, if_neg hs]
  obtain ⟨hinj, hlower, hcovC⟩ := hstab Δ hΔn hΔL hΔs
  have hgg : ∀ t ∈ real G, g' t = pert g e Δ (lq t) := by
    intro t ht
    have h1 := hinvl t ht
    have h2 : Δ (lq t) = D t := by simp only [hΔdef, h1]
    simp only [hg', pert, hH, h2]
  -- inverse Lipschitz estimate of the subdivision map
  have hqne : ∀ Bf ∈ G, ∀ w ∈ Bf, ∀ w' ∈ Bf, w ≠ w' → 0 < dist (q w) (q w') := by
    intro Bf hBf w hw w' hw' hne
    rw [dist_pos]
    intro heq
    have h1 : (Pi.single w 1 : W → ℝ) ∈ real G := face_subset_real hBf (single_mem_face hw)
    have h2 : (Pi.single w' 1 : W → ℝ) ∈ real G := face_subset_real hBf (single_mem_face hw')
    have h3 := hbij.injOn h1 h2 (by rw [hlq, lin_single, lin_single, heq])
    have h4 := congrFun h3 w
    simp [hne] at h4
  set ηq : ℝ := ∑ a : W, ∑ b : W, (dist (q a) (q b))⁻¹ with hηq
  have hηq0 : 0 ≤ ηq :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => inv_nonneg.2 dist_nonneg
  have hinvface : ∀ Bf ∈ G, ∀ t ∈ face Bf, ∀ t' ∈ face Bf,
      dist t t' ≤ |κ| * ηq * dist (lq t) (lq t') := by
    intro Bf hBf t ht t' ht'
    have h0 : 0 ≤ |κ| * ηq * dist (lq t) (lq t') :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hηq0) dist_nonneg
    rw [dist_pi_le_iff h0]
    intro w0
    set u : W → ℝ := Pi.single w0 1 with hu
    have hlu : ∀ s : W → ℝ, lin u s = s w0 := by
      intro s
      simp only [lin, smul_eq_mul, hu]
      rw [Finset.sum_eq_single w0]
      · simp
      · intro v _ hv
        simp [hv]
      · simp
    have h1 := hthk Bf hBf t ht t' ht' u ηq hηq0 fun w hw w' hw' => by
      by_cases hww : w = w'
      · subst hww
        simp
      have hpos := hqne Bf hBf w hw w' hw' hww
      have hb : |u w - u w'| ≤ 1 := by
        have a1 : 0 ≤ u w ∧ u w ≤ 1 := by
          rw [hu]
          rcases eq_or_ne w w0 with rfl | hv
          · simp
          · simp [hv]
        have a2 : 0 ≤ u w' ∧ u w' ≤ 1 := by
          rw [hu]
          rcases eq_or_ne w' w0 with rfl | hv
          · simp
          · simp [hv]
        rw [abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      refine hb.trans ?_
      have h2 : (dist (q w) (q w'))⁻¹ ≤ ηq := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun a => ∑ b : W, (dist (q a) (q b))⁻¹)
          (fun a _ => Finset.sum_nonneg fun b _ => inv_nonneg.2 dist_nonneg) (Finset.mem_univ w))
        exact Finset.single_le_sum (f := fun b => (dist (q w) (q b))⁻¹)
          (fun b _ => inv_nonneg.2 dist_nonneg) (Finset.mem_univ w')
      have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at h3
    rw [hlu, hlu] at h1
    rw [Real.dist_eq]
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self κ) hηq0) dist_nonneg
  set Λ : ℝ := 2 * (|κ| * ηq) * N + 1 with hΛ
  have hΛ0 : 0 < Λ := by
    have : 0 ≤ 2 * (|κ| * ηq) * N :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) hηq0)) hN0
    linarith
  have hinvlip : ∀ y ∈ real F, ∀ z ∈ real F, N * dist y z < 2 →
      dist (inv y) (inv z) ≤ Λ * dist y z := by
    intro y hy z hz hclose
    have h1 := dist_le_of_cover_real (F := F) inv (|κ| * ηq) (mul_nonneg (abs_nonneg _) hηq0)
      (fun Bf : G => lq '' face (Bf : Finset W)) hPcl hcov (fun Bf => ?_) hy hz hclose
    · refine h1.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      rw [hΛ]
      linarith
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
      rw [hinvl t (face_subset_real Bf.2 ht), hinvl t' (face_subset_real Bf.2 ht')]
      exact hinvface Bf Bf.2 t ht t' ht'
  -- the simplices on which the new map is linear
  set G1 : Finset (Finset W) := G.filter fun Bf =>
    ∀ t ∈ face Bf, H t ∈ e.source ∧ e (H t) ∈ Metric.cthickening (2 * r) K with hG1
  have hG1mem : ∀ Bf, Bf ∈ G1 ↔ Bf ∈ G ∧
      ∀ t ∈ face Bf, H t ∈ e.source ∧ e (H t) ∈ Metric.cthickening (2 * r) K := by
    intro Bf
    rw [hG1, Finset.mem_filter]
  have himg : g' '' real G = pert g e Δ '' real F := by
    rw [← hbij.image_eq, Set.image_image]
    exact Set.image_congr hgg
  refine ⟨W, hW, G, g', p, G1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hGc, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      rw [hgg a ha, hgg b hb] at hab
      exact hbij.injOn ha hb (hinj (hbij.mapsTo ha) (hbij.mapsTo hb) hab)
    · intro Bf hBf
      obtain ⟨A, hqA, hlA⟩ := hface Bf hBf
      set Hs : (W → ℝ) → B := fun t => Φ A (lq t) with hHs
      set Φ' : (W → ℝ) → B := fun t => if Hs t ∈ e.source then
        e.symm (e (Hs t) + φ (e (Hs t)) • (S t - e (Hs t))) else Hs t with hΦ'
      have hHsH : ∀ t ∈ face Bf, Hs t = H t := fun t ht => (hΦ A _ (hlA t ht)).2
      have hΦg : ∀ t ∈ face Bf, Φ' t = g' t := by
        intro t ht
        simp only [hΦ', hg', hHsH t ht, hD]
        split_ifs <;> rfl
      refine ⟨Φ', fun x hx => ⟨?_, hΦg x hx⟩⟩
      have hlqm : ContMDiffAt 𝓘(ℝ, W → ℝ) 𝓘(ℝ, V → ℝ) 1 lq x := by
        refine (ContDiff.contDiffAt ?_).contMDiffAt
        rw [hlq]
        exact ContDiff.sum fun w _ => (contDiff_apply ℝ ℝ w).smul contDiff_const
      have hHsm : ContMDiffAt 𝓘(ℝ, W → ℝ) 𝓘(ℝ, VFC.Rn n) 1 Hs x :=
        ((hΦ A _ (hlA x hx)).1).comp x hlqm
      by_cases hx3 : H x ∈ e.symm '' Metric.cthickening (3 * r) K
      · obtain ⟨hxs, hxK⟩ := (hmemimg _ (by linarith) _).1 hx3
        have hHsx : Hs x ∈ e.source := by rw [hHsH x hx]; exact hxs
        set ic : (W → ℝ) → VFC.Rn n :=
          fun t => e (Hs t) + φ (e (Hs t)) • (S t - e (Hs t)) with hic
        have heH : ContDiffAt ℝ 1 (fun t => e (Hs t)) x := by
          have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) 1 e (Hs x) :=
            ((contMDiffOn_of_mem_maximalAtlas hemax).contMDiffAt
              (e.open_source.mem_nhds hHsx)).of_le (mod_cast le_top)
          exact (h2.comp x hHsm).contDiffAt
        have hicd : ContDiffAt ℝ 1 ic x :=
          heH.add (((hφs.of_le (mod_cast le_top)).contDiffAt.comp x heH).smul
            (hScd.contDiffAt.sub heH))
        have hicx : ic x = e (H x) + D x := by
          simp only [hic, hHsH x hx, hD, if_pos hxs]
        have hictar : ic x ∈ e.target := by
          rw [hicx]
          refine htg (4 * r) (by linarith) ?_
          have h3 : e (H x) + D x ∈ Metric.cthickening r (Metric.cthickening (3 * r) K) :=
            Metric.mem_cthickening_of_dist_le _ _ _ _ hxK
              (by simpa [dist_eq_norm] using (((hDface Bf hBf).1 x hx).trans hεδ).trans hηr)
          have h4 := Metric.cthickening_cthickening_subset (hr.le)
            (by positivity : (0 : ℝ) ≤ 3 * r) K h3
          have e4 : r + 3 * r = 4 * r := by ring
          rwa [e4] at h4
        have hsm : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) 1 e.symm (ic x) :=
          ((contMDiffOn_symm_of_mem_maximalAtlas hemax).contMDiffAt
            (e.open_target.mem_nhds hictar)).of_le (mod_cast le_top)
        have hcomp' : ContMDiffAt 𝓘(ℝ, W → ℝ) 𝓘(ℝ, VFC.Rn n) 1 (fun t => e.symm (ic t)) x :=
          hsm.comp x hicd.contMDiffAt
        refine hcomp'.congr_of_eventuallyEq ?_
        have hev : ∀ᶠ t in 𝓝 x, Hs t ∈ e.source :=
          hHsm.continuousAt.eventually_mem (e.open_source.mem_nhds hHsx)
        filter_upwards [hev] with t ht
        simp only [hΦ', if_pos ht, hic]
      · have hx3' : Hs x ∉ e.symm '' Metric.cthickening (3 * r) K := by rwa [hHsH x hx]
        refine hHsm.congr_of_eventuallyEq ?_
        have hev : ∀ᶠ t in 𝓝 x, Hs t ∉ e.symm '' Metric.cthickening (3 * r) K :=
          hHsm.continuousAt.eventually_mem
            ((hcomp _ (by linarith)).isClosed.isOpen_compl.mem_nhds hx3')
        filter_upwards [hev] with t ht
        simp only [hΦ']
        split_ifs with hs
        · have h1 : φ (e (Hs t)) = 0 := by
            by_contra h1
            exact ht ((hmemimg _ (by linarith) _).2 ⟨hs, hφsupp _ h1⟩)
          rw [h1, zero_smul, add_zero, e.left_inv hs]
        · rfl
    · intro x hx e' he' hxe'
      have hx' := hbij.mapsTo hx
      rw [hgg x hx] at hxe'
      obtain ⟨c, hc, s, hs, Hl⟩ := hlower _ hx' e' he' hxe'
      set s1 : ℝ := min s (1 / (N + 1)) with hs1
      have hs1pos : 0 < s1 := lt_min hs (one_div_pos.2 (by linarith))
      obtain ⟨s2, hs2, hs2'⟩ := Metric.continuousAt_iff.1 hlqc.continuousAt
        (s1 / 2) (half_pos hs1pos)
      refine ⟨c / Λ, div_pos hc hΛ0, s2, hs2, fun y hy z hz hyx hzx => ?_⟩
      have h1 := hs2' hyx
      have h2 := hs2' hzx
      have m1 : s1 ≤ s := min_le_left _ _
      have m2 : s1 ≤ 1 / (N + 1) := min_le_right _ _
      obtain ⟨a1, a2, a3⟩ := Hl (lq y) (hbij.mapsTo hy) (lq z) (hbij.mapsTo hz)
        (by linarith) (by linarith)
      rw [hgg y hy, hgg z hz]
      refine ⟨a1, a2, ?_⟩
      have hyz : dist (lq y) (lq z) < s1 := by
        have := dist_triangle_right (lq y) (lq z) (lq x)
        linarith
      have hcl : N * dist (lq y) (lq z) < 2 := by
        have h3 : dist (lq y) (lq z) < 1 / (N + 1) := hyz.trans_le m2
        rw [lt_div_iff₀ (by linarith)] at h3
        have h4 : (0 : ℝ) ≤ dist (lq y) (lq z) := dist_nonneg
        nlinarith
      have h5 := hinvlip _ (hbij.mapsTo hy) _ (hbij.mapsTo hz) hcl
      rw [hinvl y hy, hinvl z hz] at h5
      refine le_trans ?_ a3
      rw [div_mul_eq_mul_div, div_le_iff₀ hΛ0]
      have h6 := mul_le_mul_of_nonneg_left h5 hc.le
      linarith
  · rw [himg]
    exact hcovC
  · intro A hA A' hA'
    rw [hG1mem] at hA ⊢
    refine ⟨hGc A hA.1 A' hA', fun t ht => hA.2 t ⟨ht.1, ht.2.1, fun v hv => hA' (ht.2.2 v hv)⟩⟩
  · intro Bf hBf
    exact ((hG1mem Bf).1 hBf).1
  · intro x hx
    obtain ⟨Bf, hBf, hxB⟩ := mem_real.1 hx
    obtain ⟨hBG, hall⟩ := (hG1mem Bf).1 hBf
    obtain ⟨hxs, hxK⟩ := hall x hxB
    have h1 : D x = S x - e (H x) := by
      simp only [hD, if_pos hxs, hφ1 _ hxK, one_smul]
    have h2 : e (H x) + D x = S x := by rw [h1, add_sub_cancel]
    have h3 : S x ∈ e.target := by
      rw [← h2]
      refine htg (3 * r) (by linarith) ?_
      have h4 : e (H x) + D x ∈ Metric.cthickening r (Metric.cthickening (2 * r) K) :=
        Metric.mem_cthickening_of_dist_le _ _ _ _ hxK
          (by simpa [dist_eq_norm] using (((hDface Bf hBG).1 x hxB).trans hεδ).trans hηr)
      have h5 := Metric.cthickening_cthickening_subset (hr.le)
        (by positivity : (0 : ℝ) ≤ 2 * r) K h4
      have e4 : r + 2 * r = 3 * r := by ring
      rwa [e4] at h5
    have h6 : g' x = e.symm (S x) := by
      simp only [hg', if_pos hxs, h2]
    rw [h6]
    exact ⟨e.map_target h3, e.right_inv h3⟩
  · rintro Bf hBf ⟨x, hxB, hxs, hxK⟩
    rw [hG1mem]
    refine ⟨hBf, ?_⟩
    have hxr : x ∈ real G := face_subset_real hBf hxB
    have hsx : H x ∈ e.source := by
      by_contra hcon
      simp only [hg', if_neg hcon] at hxs
      exact hcon hxs
    have h1 : g' x = e.symm (e (H x) + D x) := by simp only [hg', if_pos hsx]
    have hDx : ‖D x‖ ≤ r := (((hDface Bf hBf).1 x hxB).trans hεδ).trans hηr
    have hsum : e (H x) + D x ∈ e.target := by
      by_cases h0 : D x = 0
      · rw [h0, add_zero]
        exact e.map_source hsx
      have h2 : φ (e (H x)) ≠ 0 := by
        intro h2
        exact h0 (by simp only [hD, if_pos hsx, h2, zero_smul])
      refine htg (4 * r) (by linarith) ?_
      have h3 : e (H x) + D x ∈ Metric.cthickening r (Metric.cthickening (3 * r) K) :=
        Metric.mem_cthickening_of_dist_le _ _ _ _ (hφsupp _ h2) (by simpa [dist_eq_norm] using hDx)
      have h4 := Metric.cthickening_cthickening_subset (hr.le)
        (by positivity : (0 : ℝ) ≤ 3 * r) K h3
      have e4 : r + 3 * r = 4 * r := by ring
      rwa [e4] at h4
    rw [h1, e.right_inv hsum] at hxK
    have hK1 : e (H x) ∈ Metric.cthickening r K :=
      Metric.mem_cthickening_of_dist_le _ _ _ _ hxK (by simpa [dist_eq_norm] using hDx)
    have hx3 : H x ∈ e.symm '' Metric.cthickening (3 * r) K :=
      (hmemimg _ (by linarith) _).2 ⟨hsx, hsub _ _ (by linarith) hK1⟩
    intro t ht
    obtain ⟨a1, a2, _⟩ := (hmain Bf hBf x hxB hx3).1 t ht
    refine ⟨a1, ?_⟩
    have h3 : e (H t) ∈ Metric.cthickening r (Metric.cthickening r K) :=
      Metric.mem_cthickening_of_dist_le _ _ _ _ hK1 a2.le
    have h4 := Metric.cthickening_cthickening_subset (hr.le) (hr.le) K h3
    have e4 : r + r = 2 * r := by ring
    rwa [e4] at h4

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization

end

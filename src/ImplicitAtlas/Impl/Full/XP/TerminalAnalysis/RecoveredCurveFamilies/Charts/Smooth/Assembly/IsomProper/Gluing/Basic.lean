import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.NormalLimit.Basic

/-!
# Gluing the local limits of fibre isomorphisms

Deligne–Mumford, *The irreducibility of the space of curves of given genus*, §1, Theorem (1.11):
the isomorphism functor of two families of stable curves is proper.  Here the local holomorphic
limits of a sequence of isomorphisms between nearby fibres are glued to an automorphism of the
central fibre.

The only geometric input beyond the normal family theorem is that points of nearby fibres which
converge to a point of a parametrised disc of the central fibre lie in the same disc, with
converging parameters.  Everything else follows from the uniqueness of limits.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter Set

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Gluing

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
  (exists_product_chart)

/-- A holomorphic function on a disc which is small at the centre and bounded away from zero on
the boundary circle has a zero. -/
theorem exists_zero_of_small_centre {f : ℂ → ℂ} {w₀ : ℂ} {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hc : ContinuousOn f (closedBall w₀ ε)) (hd : DifferentiableOn ℂ f (ball w₀ ε))
    (hsphere : ∀ w ∈ sphere w₀ ε, μ ≤ ‖f w‖) (hcentre : ‖f w₀‖ < μ) :
    ∃ w ∈ closedBall w₀ ε, f w = 0 := by
  by_contra h
  push_neg at h
  have hinv : DiffContOnCl ℂ (fun w => (f w)⁻¹) (ball w₀ ε) := by
    refine ⟨hd.inv fun w hw => h w (ball_subset_closedBall hw), ?_⟩
    rw [closure_ball _ hε.ne']
    exact hc.inv₀ h
  have h1 : ‖(f w₀)⁻¹‖ ≤ μ⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv ?_
      (subset_closure (mem_ball_self hε))
    intro z hz
    rw [frontier_ball _ hε.ne'] at hz
    rw [norm_inv]
    exact (inv_le_inv₀ (lt_of_lt_of_le hμ (hsphere z hz)) hμ).2 (hsphere z hz)
  rw [norm_inv] at h1
  have h2 : 0 < ‖f w₀‖ := norm_pos_iff.2 (h w₀ (mem_closedBall_self hε.le))
  exact absurd ((inv_le_inv₀ h2 hμ).1 h1) (not_le.2 hcentre)

variable {g n : ℕ}

/-- A fibre isomorphism, read on the total space, sends a realised point to the realisation of
its image. -/
theorem realisedIso_realise (F : CurveFamilyData g n) (a c : F.B)
    (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val) (x : (F.obj a).val.curve.C) :
    NormalLimit.realisedIso g n F a c e (F.realise a x).val = (F.realise c (e.hom x)).val := by
  unfold NormalLimit.realisedIso
  rw [dif_pos (F.realise a x).property, Subtype.coe_eta, Homeomorph.symm_apply_apply]

/-- **Lifting to a disc.**  Points of nearby fibres which converge to a point of a parametrised
disc of the central fibre lie eventually in that disc, with converging parameters. -/
theorem lift_disc (hg : stableRange g n) (F : CurveFamilyData g n)
    (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
    {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T} (hV₀ : IsOpen V₀) (hbV₀ : b ∈ V₀)
    (hΨ : ∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀))
    (hA : ∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
      ∀ j, ∀ w ∈ ball (0 : ℂ) 4,
        (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a)
    (j : Fin m) (w₀ : ℂ) (hw₀ : ‖w₀‖ < 1)
    (a : ℕ → F.B) (ha : Tendsto a atTop (𝓝 b)) (y : ℕ → F.T) (hya : ∀ k, F.F.proj (y k) = a k)
    (hy : Tendsto y atTop (𝓝 (Ψ j w₀ b))) :
    ∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 w₀) ∧ ∀ᶠ k in atTop, Ψ j (w k) (a k) = y k := by
  letI := F.geom.total_hausdorff
  letI := F.geom.base_hausdorff
  have hproj : ∀ c ∈ V₀, ∀ i, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ i w c) = c := by
    intro c hc i w hw
    obtain ⟨A, σ, hAσ⟩ := hA c hc
    have h := hAσ (σ.symm i) w hw
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    exact (F.realise c _).property
  have hw₀4 : w₀ ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
  -- A product chart of the total space at the limit point.
  obtain ⟨r, V, W, φ, ψ, -, -, -, hWo, hxW, -, hφ, -, -, hleft, hφx, -, -⟩ :=
    exists_product_chart g n hg F b (hn b) (Ψ j w₀ b) (hproj b hbV₀ j w₀ hw₀4)
  have hΨat : ContinuousAt (fun q : ℂ × F.B => Ψ j q.1 q.2) (w₀, b) :=
    (hΨ j).continuousAt ((isOpen_ball.prod hV₀).mem_nhds ⟨hw₀4, hbV₀⟩)
  have hpre : (fun q : ℂ × F.B => Ψ j q.1 q.2) ⁻¹' W ∈ 𝓝 (w₀, b) :=
    hΨat.preimage_mem_nhds (hWo.mem_nhds hxW)
  obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨δ₀, hδ₀, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  set δ : ℝ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hV₁ : V₀ ∩ N ∈ 𝓝 b := inter_mem (hV₀.mem_nhds hbV₀) hN
  have hbN : b ∈ V₀ ∩ N := mem_of_mem_nhds hV₁
  have h4 : ∀ w ∈ closedBall w₀ δ, w ∈ ball (0 : ℂ) 4 := by
    intro w hw
    have h1 := norm_le_norm_add_norm_sub' w w₀
    have h2 := mem_closedBall_iff_norm.1 hw
    have h3 : δ ≤ 1 := min_le_right _ _
    rw [mem_ball_zero_iff]
    linarith
  have hmemW : ∀ c ∈ V₀ ∩ N, ∀ w ∈ closedBall w₀ δ, Ψ j w c ∈ W := fun c hc w hw =>
    hUN (show (w, c) ∈ U ×ˢ N from
      ⟨hδU (closedBall_subset_closedBall (min_le_left _ _) hw), hc.2⟩)
  -- The fibre coordinate of the disc is holomorphic and univalent.
  have hdiff : ∀ c ∈ V₀ ∩ N, DifferentiableOn ℂ (fun w => φ (Ψ j w c)) (ball w₀ δ) := by
    intro c hc
    obtain ⟨A, σ, hAσ⟩ := hA c hc.1
    have hsub4 : ball w₀ δ ⊆ ball (0 : ℂ) 4 := fun w hw => h4 w (ball_subset_closedBall hw)
    have heq : ∀ w ∈ ball (0 : ℂ) 4, fibreMap F c (A.ψ (σ.symm j) w) = Ψ j w c := by
      intro w hw
      have h := hAσ (σ.symm j) w hw
      rwa [Equiv.apply_symm_apply] at h
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun w => fibreMap F c (A.ψ (σ.symm j) w)) (ball w₀ δ) :=
      (contMDiff_fibreMap F c).comp_contMDiffOn ((A.ψ_smooth (σ.symm j)).mono hsub4)
    have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun w => φ (fibreMap F c (A.ψ (σ.symm j) w))) (ball w₀ δ) :=
      hφ.comp h1 fun w hw => by
        change fibreMap F c (A.ψ (σ.symm j) w) ∈ W
        rw [heq w (hsub4 hw)]
        exact hmemW c hc w (ball_subset_closedBall hw)
    refine ((contMDiffOn_iff_contDiffOn.1 h2).differentiableOn le_top).congr fun w hw => ?_
    rw [heq w (hsub4 hw)]
  have hkey : ∀ c ∈ V₀ ∩ N, ∀ w ∈ closedBall w₀ δ, ψ (φ (Ψ j w c)) c = Ψ j w c := by
    intro c hc w hw
    have h := (hleft _ (hmemW c hc w hw)).2
    rwa [hproj c hc.1 j w (h4 w hw)] at h
  have hinj : ∀ c ∈ V₀ ∩ N, ∀ w₁ ∈ closedBall w₀ δ, ∀ w₂ ∈ closedBall w₀ δ,
      φ (Ψ j w₁ c) = φ (Ψ j w₂ c) → w₁ = w₂ := by
    intro c hc w₁ hw₁ w₂ hw₂ h
    have h3 : Ψ j w₁ c = Ψ j w₂ c := by
      rw [← hkey c hc w₁ hw₁, ← hkey c hc w₂ hw₂, h]
    obtain ⟨A, σ, hAσ⟩ := hA c hc.1
    have e1 := hAσ (σ.symm j) w₁ (h4 w₁ hw₁)
    have e2 := hAσ (σ.symm j) w₂ (h4 w₂ hw₂)
    rw [Equiv.apply_symm_apply] at e1 e2
    have h5 : A.ψ (σ.symm j) w₁ = A.ψ (σ.symm j) w₂ := by
      apply injective_fibreMap F c (hn c)
      unfold fibreMap
      rw [e1, e2, h3]
    have h6 := congrArg (A.κ (σ.symm j)) h5
    rwa [A.κψ _ _ (h4 w₁ hw₁), A.κψ _ _ (h4 w₂ hw₂)] at h6
  have hcont : ContinuousOn (fun q : ℂ × F.B => φ (Ψ j q.1 q.2))
      (closedBall w₀ δ ×ˢ (V₀ ∩ N)) :=
    hφ.continuousOn.comp ((hΨ j).mono (prod_mono (fun w hw => h4 w hw) inter_subset_left))
      (fun q hq => hmemW q.2 hq.2 q.1 hq.1)
  have hfat : ∀ w ∈ ball w₀ δ, ContinuousAt (fun q : ℂ × F.B => φ (Ψ j q.1 q.2)) (w, b) :=
    fun w hw => hcont.continuousAt (prod_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall) hV₁)
  have hu : Tendsto (fun k => φ (y k)) atTop (𝓝 0) := by
    rw [← hφx]
    exact (hφ.continuousOn.continuousAt (hWo.mem_nhds hxW)).tendsto.comp hy
  have hev : ∀ᶠ k in atTop, y k ∈ W ∧ a k ∈ V₀ ∩ N :=
    (hy.eventually (hWo.mem_nhds hxW)).and (ha.eventually hV₁)
  -- The nearby fibres take the value of the coordinate near the centre.
  have hzero : ∀ ε, 0 < ε → ε ≤ δ / 2 →
      ∀ᶠ k in atTop, ∃ w ∈ closedBall w₀ ε, φ (Ψ j w (a k)) = φ (y k) := by
    intro ε hε hεδ
    have hsub : closedBall w₀ ε ⊆ ball w₀ δ := closedBall_subset_ball (by linarith)
    have hfb : ContinuousOn (fun w => φ (Ψ j w b)) (sphere w₀ ε) := by
      intro w hw
      have hw' := hsub (sphere_subset_closedBall hw)
      have hT : Tendsto (fun v : ℂ => (v, b)) (𝓝 w) (𝓝 (w, b)) :=
        (Continuous.prod_mk continuous_id (continuous_const (y := b))).tendsto w
      have h : ContinuousAt (fun v => φ (Ψ j v b)) w := (hfat w hw').tendsto.comp hT
      exact h.continuousWithinAt
    have hne : (sphere w₀ ε).Nonempty := NormedSpace.sphere_nonempty.2 hε.le
    obtain ⟨w₁, hw₁, hmin⟩ := (isCompact_sphere w₀ ε).exists_isMinOn hne hfb.norm
    set μ : ℝ := ‖φ (Ψ j w₁ b)‖ with hμ
    have hμ0 : 0 < μ := by
      refine norm_pos_iff.2 fun h => ?_
      have hw₁' := ball_subset_closedBall (hsub (sphere_subset_closedBall hw₁))
      have h' := hinj b hbN w₁ hw₁' w₀ (mem_closedBall_self hδ.le) (h.trans hφx.symm)
      rw [h', mem_sphere, dist_self] at hw₁
      exact hε.ne hw₁
    have hclose : ∀ᶠ c in 𝓝 b, ∀ w ∈ sphere w₀ ε,
        ‖φ (Ψ j w c) - φ (Ψ j w b)‖ < μ / 4 := by
      refine (isCompact_sphere w₀ ε).eventually_forall_of_forall_eventually fun w hw => ?_
      have hw' := hsub (sphere_subset_closedBall hw)
      have h1 : ContinuousAt (fun z : F.B × ℂ => φ (Ψ j z.2 z.1) - φ (Ψ j z.2 b)) (b, w) := by
        refine ContinuousAt.sub ?_ ?_
        · have hT : Tendsto (fun z : F.B × ℂ => (z.2, z.1)) (𝓝 (b, w)) (𝓝 (w, b)) :=
            (Continuous.prod_mk continuous_snd continuous_fst).tendsto (b, w)
          exact (hfat w hw').tendsto.comp hT
        · have hT : Tendsto (fun z : F.B × ℂ => (z.2, b)) (𝓝 (b, w)) (𝓝 (w, b)) :=
            (Continuous.prod_mk continuous_snd (continuous_const (y := b))).tendsto (b, w)
          exact (hfat w hw').tendsto.comp hT
      refine h1.norm.eventually (gt_mem_nhds ?_)
      show ‖φ (Ψ j w b) - φ (Ψ j w b)‖ < μ / 4
      rw [sub_self, norm_zero]
      linarith
    have hcentre : ∀ᶠ c in 𝓝 b, ‖φ (Ψ j w₀ c)‖ < μ / 4 := by
      have hT : Tendsto (fun c : F.B => (w₀, c)) (𝓝 b) (𝓝 (w₀, b)) :=
        (Continuous.prod_mk (continuous_const (y := w₀)) continuous_id).tendsto b
      have h1 : ContinuousAt (fun c => φ (Ψ j w₀ c)) b :=
        (hfat w₀ (mem_ball_self hδ)).tendsto.comp hT
      refine h1.norm.eventually (gt_mem_nhds ?_)
      show ‖φ (Ψ j w₀ b)‖ < μ / 4
      rw [hφx, norm_zero]
      linarith
    have husmall : ∀ᶠ k in atTop, ‖φ (y k)‖ < μ / 4 := by
      refine hu.norm.eventually (gt_mem_nhds ?_)
      rw [norm_zero]
      linarith
    filter_upwards [ha.eventually hclose, ha.eventually hcentre, husmall, hev] with k h1 h2 h3 h5
    have hcf : ContinuousOn (fun w => φ (Ψ j w (a k)) - φ (y k)) (closedBall w₀ ε) :=
      ContinuousOn.sub (hcont.comp
        (Continuous.prod_mk continuous_id (continuous_const (y := a k))).continuousOn
        (fun w hw => ⟨ball_subset_closedBall (hsub hw), h5.2⟩)) continuousOn_const
    have hdf : DifferentiableOn ℂ (fun w => φ (Ψ j w (a k)) - φ (y k)) (ball w₀ ε) :=
      ((hdiff (a k) h5.2).mono (ball_subset_closedBall.trans hsub)).sub_const _
    have hsph : ∀ w ∈ sphere w₀ ε, μ / 2 ≤ ‖φ (Ψ j w (a k)) - φ (y k)‖ := by
      intro w hw
      have h6 : μ ≤ ‖φ (Ψ j w b)‖ := hmin hw
      have h7 := h1 w hw
      have t1 := norm_le_norm_add_norm_sub' (φ (Ψ j w b)) (φ (Ψ j w (a k)))
      have t2 := norm_le_norm_add_norm_sub' (φ (Ψ j w (a k))) (φ (y k))
      rw [norm_sub_rev] at t1
      linarith
    have hcen : ‖φ (Ψ j w₀ (a k)) - φ (y k)‖ < μ / 2 :=
      lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
    obtain ⟨w, hw, h⟩ := exists_zero_of_small_centre hε (by linarith) hcf hdf hsph hcen
    exact ⟨w, hw, sub_eq_zero.1 h⟩
  refine ⟨fun k => if h : ∃ w ∈ closedBall w₀ (δ / 2), φ (Ψ j w (a k)) = φ (y k) then
    h.choose else w₀, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    have hε : 0 < min (η / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    filter_upwards [hzero _ hε (min_le_right _ _), hev] with k hk hk'
    obtain ⟨w, hw, h⟩ := hk
    have hw2 : w ∈ closedBall w₀ (δ / 2) := closedBall_subset_closedBall (min_le_right _ _) hw
    have hex : ∃ w ∈ closedBall w₀ (δ / 2), φ (Ψ j w (a k)) = φ (y k) := ⟨w, hw2, h⟩
    have hsmall : closedBall w₀ (δ / 2) ⊆ closedBall w₀ δ :=
      closedBall_subset_closedBall (by linarith)
    have heq : hex.choose = w :=
      hinj (a k) hk'.2 _ (hsmall hex.choose_spec.1) _ (hsmall hw2)
        (hex.choose_spec.2.trans h.symm)
    rw [dif_pos hex, heq]
    exact lt_of_le_of_lt (mem_closedBall.1 hw)
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  · filter_upwards [hzero (δ / 2) (by linarith) le_rfl, hev] with k hex hk
    rw [dif_pos hex]
    have hw := hex.choose_spec
    have hwδ : hex.choose ∈ closedBall w₀ δ :=
      closedBall_subset_closedBall (by linarith) hw.1
    have k1 := hkey (a k) hk.2 _ hwδ
    rw [hw.2] at k1
    have k2 := (hleft (y k) hk.1).2
    rw [hya] at k2
    exact k1.symm.trans k2

/-- The limit of a sequence of fibre maps at a point of the central fibre: the images of any
sequence of fibre points converging to it converge to one point of the central fibre. -/
theorem exists_limit_point (hg : stableRange g n) (F : CurveFamilyData g n)
    (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
    {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T} (hV₀ : IsOpen V₀) (hbV₀ : b ∈ V₀)
    (hΨ : ∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀))
    (hA : ∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
      ∀ j, ∀ w ∈ ball (0 : ℂ) 4,
        (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a)
    (a : ℕ → F.B) (ha : Tendsto a atTop (𝓝 b)) (S : ℕ → F.T → F.T) (ρ : ℝ) (hρ : 0 < ρ)
    (hS : ∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 → ∃ (i : Fin m) (h : ℂ → ℂ),
      DifferentiableOn ℂ h (ball a₀ ρ) ∧ (∀ w ∈ ball a₀ ρ, ‖h w‖ ≤ 2) ∧
      ∀ (w : ℕ → ℂ) (w₁ : ℂ), Tendsto w atTop (𝓝 w₁) → w₁ ∈ ball a₀ ρ →
        Tendsto (fun k => S k (Ψ j (w k) (a k))) atTop (𝓝 (Ψ i (h w₁) b)))
    (p : F.T) (hp : F.F.proj p = b) :
    ∃ q, F.F.proj q = b ∧ ∀ y : ℕ → F.T, (∀ k, F.F.proj (y k) = a k) →
      Tendsto y atTop (𝓝 p) → Tendsto (fun k => S k (y k)) atTop (𝓝 q) := by
  obtain ⟨A, σ, hAσ⟩ := hA b hbV₀
  obtain ⟨z, hz⟩ := exists_fibreMap_eq F b p hp
  obtain ⟨j₀, w₀, hw₀, hψ⟩ := A.cover z
  have hw₀1 : ‖w₀‖ < 1 := mem_ball_zero_iff.1 hw₀
  have hw₀4 : w₀ ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
  have hpΨ : Ψ (σ j₀) w₀ b = p := by
    rw [← hAσ j₀ w₀ hw₀4, hψ]
    exact hz
  obtain ⟨i, h, -, hb, hmv⟩ := hS (σ j₀) w₀ (by linarith)
  refine ⟨Ψ i (h w₀) b, ?_, fun y hya hy => ?_⟩
  · have h4 : h w₀ ∈ ball (0 : ℂ) 4 := by
      rw [mem_ball_zero_iff]
      linarith [hb w₀ (mem_ball_self hρ)]
    have e := hAσ (σ.symm i) (h w₀) h4
    rw [Equiv.apply_symm_apply] at e
    rw [← e]
    exact (F.realise b _).property
  · rw [← hpΨ] at hy
    obtain ⟨w, hw, hΨw⟩ := lift_disc hg F hn b hV₀ hbV₀ hΨ hA (σ j₀) w₀ hw₀1 a ha y hya hy
    refine (hmv w w₀ hw (mem_ball_self hρ)).congr' ?_
    filter_upwards [hΨw] with k hk
    rw [hk]

theorem isom_limit :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n)
      (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
      {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T},
      IsOpen V₀ → b ∈ V₀ →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀)) →
      (∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
        ∀ j, ∀ w ∈ ball (0 : ℂ) 4, (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a) →
      ∀ (a c : ℕ → F.B), (∀ k, a k ∈ V₀) → (∀ k, c k ∈ V₀) →
        Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
        ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val,
          ∀ (x₀ : (F.obj b).val.curve.C) (x : (k : ℕ) → (F.obj (a (φ k))).val.curve.C),
            Tendsto (fun k => ((F.realise (a (φ k)) (x k)).val : F.T)) atTop (𝓝 ((F.realise b x₀).val)) →
            Tendsto (fun k => ((F.realise (c (φ k)) ((e (φ k)).hom (x k))).val : F.T))
              atTop (𝓝 ((F.realise b (γ.hom x₀)).val)) := by
  intro g n hg F hn b V₀ m Ψ hV₀ hbV₀ hΨ hA a c haV hcV hab hcb e
  obtain ⟨ρ, φ, hρ, -, hφ, hfwd, hbwd⟩ :=
    NormalLimit.normal_family_limit g n hg F hn b hV₀ hbV₀ hΨ hA a c haV hcV hab hcb e
  letI := F.geom.total_hausdorff
  letI := F.geom.base_hausdorff
  have ha' : Tendsto (fun k => a (φ k)) atTop (𝓝 b) := hab.comp hφ.tendsto_atTop
  have hc' : Tendsto (fun k => c (φ k)) atTop (𝓝 b) := hcb.comp hφ.tendsto_atTop
  set S : ℕ → F.T → F.T :=
    fun k => NormalLimit.realisedIso g n F (a (φ k)) (c (φ k)) (e (φ k)) with hSdef
  set T : ℕ → F.T → F.T :=
    fun k => NormalLimit.realisedIso g n F (c (φ k)) (a (φ k)) (e (φ k)).symm with hTdef
  have hS : ∀ k x, S k (F.realise (a (φ k)) x).val = (F.realise (c (φ k)) ((e (φ k)).hom x)).val :=
    fun k x => realisedIso_realise F _ _ _ x
  have hT : ∀ k x, T k (F.realise (c (φ k)) x).val =
      (F.realise (a (φ k)) ((e (φ k)).hom.symm x)).val :=
    fun k x => realisedIso_realise F _ _ _ x
  have hfib : ∀ (d : F.B) (y : F.T), F.F.proj y = d → ∃ x, (F.realise d x).val = y := by
    intro d y hy
    refine ⟨(F.realise d).symm ⟨y, hy⟩, ?_⟩
    rw [Homeomorph.apply_symm_apply]
  have hpr : ∀ (d : F.B) x, F.F.proj (F.realise d x).val = d := fun d x => (F.realise d x).property
  have hST : ∀ k y, F.F.proj y = a (φ k) → F.F.proj (S k y) = c (φ k) ∧ T k (S k y) = y := by
    intro k y hy
    obtain ⟨x, rfl⟩ := hfib _ y hy
    rw [hS, hT, Equiv.symm_apply_apply]
    exact ⟨hpr _ _, rfl⟩
  have hTS : ∀ k y, F.F.proj y = c (φ k) → F.F.proj (T k y) = a (φ k) ∧ S k (T k y) = y := by
    intro k y hy
    obtain ⟨x, rfl⟩ := hfib _ y hy
    rw [hT, hS, Equiv.apply_symm_apply]
    exact ⟨hpr _ _, rfl⟩
  -- The limit maps on the central fibre.
  choose G hGb hG using fun (p : F.T) (hp : F.F.proj p = b) =>
    exists_limit_point hg F hn b hV₀ hbV₀ hΨ hA (fun k => a (φ k)) ha' S ρ hρ hfwd p hp
  choose H hHb hH using fun (p : F.T) (hp : F.F.proj p = b) =>
    exists_limit_point hg F hn b hV₀ hbV₀ hΨ hA (fun k => c (φ k)) hc' T ρ hρ hbwd p hp
  have hGc : ∀ p q (hp : F.F.proj p = b) (hq : F.F.proj q = b), p = q → G p hp = G q hq := by
    intro p q hp hq h
    subst h
    rfl
  have hHc : ∀ p q (hp : F.F.proj p = b) (hq : F.F.proj q = b), p = q → H p hp = H q hq := by
    intro p q hp hq h
    subst h
    rfl
  obtain ⟨A, σ, hAσ⟩ := hA b hbV₀
  have h14 : ∀ w : ℂ, ‖w‖ < 4 → w ∈ ball (0 : ℂ) 4 := fun w hw => mem_ball_zero_iff.2 hw
  have happ : ∀ d : ℕ → F.B, (∀ k, d k ∈ V₀) → Tendsto d atTop (𝓝 b) → ∀ p, F.F.proj p = b →
      ∃ y : ℕ → F.T, (∀ k, F.F.proj (y k) = d k) ∧ Tendsto y atTop (𝓝 p) := by
    intro d hd hdb p hp
    obtain ⟨z, hz⟩ := exists_fibreMap_eq F b p hp
    obtain ⟨j₀, w₀, hw₀, hψ⟩ := A.cover z
    have hw₀4 : w₀ ∈ ball (0 : ℂ) 4 :=
      h14 w₀ (by linarith [mem_ball_zero_iff.1 hw₀])
    have hpΨ : Ψ (σ j₀) w₀ b = p := by
      rw [← hAσ j₀ w₀ hw₀4, hψ]
      exact hz
    refine ⟨fun k => Ψ (σ j₀) w₀ (d k), fun k => ?_, ?_⟩
    · obtain ⟨A', σ', hAσ'⟩ := hA (d k) (hd k)
      have e' := hAσ' (σ'.symm (σ j₀)) w₀ hw₀4
      rw [Equiv.apply_symm_apply] at e'
      show F.F.proj (Ψ (σ j₀) w₀ (d k)) = d k
      rw [← e']
      exact hpr _ _
    · rw [← hpΨ]
      have h1 : ContinuousAt (fun q : ℂ × F.B => Ψ (σ j₀) q.1 q.2) (w₀, b) :=
        (hΨ _).continuousAt ((isOpen_ball.prod hV₀).mem_nhds ⟨hw₀4, hbV₀⟩)
      exact h1.tendsto.comp (tendsto_const_nhds.prod_mk_nhds hdb)
  have hHG : ∀ p (hp : F.F.proj p = b), H (G p hp) (hGb p hp) = p := by
    intro p hp
    obtain ⟨y, hya, hy⟩ := happ (fun k => a (φ k)) (fun k => haV _) ha' p hp
    have h1 := hG p hp y hya hy
    have h2 := hH (G p hp) (hGb p hp) (fun k => S k (y k)) (fun k => (hST k (y k) (hya k)).1) h1
    have h3 : (fun k => T k (S k (y k))) = y := funext fun k => (hST k (y k) (hya k)).2
    rw [h3] at h2
    exact tendsto_nhds_unique h2 hy
  have hGH : ∀ p (hp : F.F.proj p = b), G (H p hp) (hHb p hp) = p := by
    intro p hp
    obtain ⟨y, hya, hy⟩ := happ (fun k => c (φ k)) (fun k => hcV _) hc' p hp
    have h1 := hH p hp y hya hy
    have h2 := hG (H p hp) (hHb p hp) (fun k => T k (y k)) (fun k => (hTS k (y k) (hya k)).1) h1
    have h3 : (fun k => S k (T k (y k))) = y := funext fun k => (hTS k (y k) (hya k)).2
    rw [h3] at h2
    exact tendsto_nhds_unique h2 hy
  -- The lifts to the normalization.
  have : Nonempty (F.obj b).val.curve.N := by
    haveI := (F.obj b).val.curve.connected
    obtain ⟨c0⟩ := (inferInstance : Nonempty (F.obj b).val.curve.C)
    obtain ⟨z, -⟩ := (F.obj b).val.curve.ν_surjective c0
    exact ⟨z⟩
  have hιb : ∀ z : (F.obj b).val.curve.N, F.F.proj (fibreMap F b z) = b := proj_fibreMap F b
  set Gt : (F.obj b).val.curve.N → (F.obj b).val.curve.N :=
    fun z => Function.invFun (fibreMap F b) (G (fibreMap F b z) (hιb z)) with hGtdef
  set Ht : (F.obj b).val.curve.N → (F.obj b).val.curve.N :=
    fun z => Function.invFun (fibreMap F b) (H (fibreMap F b z) (hιb z)) with hHtdef
  have hGt : ∀ z, fibreMap F b (Gt z) = G (fibreMap F b z) (hιb z) := fun z =>
    Function.invFun_eq (exists_fibreMap_eq F b _ (hGb _ _))
  have hHt : ∀ z, fibreMap F b (Ht z) = H (fibreMap F b z) (hιb z) := fun z =>
    Function.invFun_eq (exists_fibreMap_eq F b _ (hHb _ _))
  have hinjb := injective_fibreMap F b (hn b)
  have hleft : ∀ z, Ht (Gt z) = z := by
    intro z
    apply hinjb
    rw [hHt, hHc _ _ (hιb _) (hGb _ (hιb z)) (hGt z), hHG]
  have hright : ∀ z, Gt (Ht z) = z := by
    intro z
    apply hinjb
    rw [hGt, hGc _ _ (hιb _) (hHb _ (hιb z)) (hHt z), hGH]
  -- Holomorphy of a lift, from the local data of the normal family.
  have hsmooth : ∀ (d : ℕ → F.B), (∀ k, d k ∈ V₀) → Tendsto d atTop (𝓝 b) →
      ∀ (R : ℕ → F.T → F.T) (Q : (p : F.T) → F.F.proj p = b → F.T),
      (∀ p (hp : F.F.proj p = b) (y : ℕ → F.T), (∀ k, F.F.proj (y k) = d k) →
        Tendsto y atTop (𝓝 p) → Tendsto (fun k => R k (y k)) atTop (𝓝 (Q p hp))) →
      (∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 → ∃ (i : Fin m) (h : ℂ → ℂ),
        DifferentiableOn ℂ h (ball a₀ ρ) ∧ (∀ w ∈ ball a₀ ρ, ‖h w‖ ≤ 2) ∧
        ∀ (w : ℕ → ℂ) (w₁ : ℂ), Tendsto w atTop (𝓝 w₁) → w₁ ∈ ball a₀ ρ →
          Tendsto (fun k => R k (Ψ j (w k) (d k))) atTop (𝓝 (Ψ i (h w₁) b))) →
      ∀ Qt : (F.obj b).val.curve.N → (F.obj b).val.curve.N,
      (∀ z, fibreMap F b (Qt z) = Q (fibreMap F b z) (hιb z)) →
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Qt := by
    intro d hd hdb R Q hQ hR Qt hQt z
    obtain ⟨j₀, w₀, hw₀, hψ⟩ := A.cover z
    have hw₀1 : ‖w₀‖ < 1 := mem_ball_zero_iff.1 hw₀
    obtain ⟨i, h, hhd, hhb, hmv⟩ := hR (σ j₀) w₀ (by linarith)
    set ρ' : ℝ := min ρ 1 with hρ'
    have hρ'0 : 0 < ρ' := lt_min hρ one_pos
    have hρρ : ball w₀ ρ' ⊆ ball w₀ ρ := ball_subset_ball (min_le_left _ _)
    have h4 : ball w₀ ρ' ⊆ ball (0 : ℂ) 4 := by
      intro w hw
      have h1 := norm_le_norm_add_norm_sub' w w₀
      have h2 := mem_ball_iff_norm.1 hw
      have h3 : ρ' ≤ 1 := min_le_right _ _
      exact h14 w (by linarith)
    have hh4 : ∀ w ∈ ball w₀ ρ', h w ∈ ball (0 : ℂ) 4 := fun w hw =>
      h14 _ (by linarith [hhb w (hρρ hw)])
    have hQψ : ∀ w ∈ ball w₀ ρ', Qt (A.ψ j₀ w) = A.ψ (σ.symm i) (h w) := by
      intro w hw
      have hι1 : fibreMap F b (A.ψ j₀ w) = Ψ (σ j₀) w b := hAσ j₀ w (h4 hw)
      have hι2 : fibreMap F b (A.ψ (σ.symm i) (h w)) = Ψ i (h w) b := by
        have e' := hAσ (σ.symm i) (h w) (hh4 w hw)
        rwa [Equiv.apply_symm_apply] at e'
      apply hinjb
      rw [hQt, hι2]
      have hy : Tendsto (fun k => Ψ (σ j₀) w (d k)) atTop (𝓝 (fibreMap F b (A.ψ j₀ w))) := by
        rw [hι1]
        have h1 : ContinuousAt (fun q : ℂ × F.B => Ψ (σ j₀) q.1 q.2) (w, b) :=
          (hΨ _).continuousAt ((isOpen_ball.prod hV₀).mem_nhds ⟨h4 hw, hbV₀⟩)
        exact h1.tendsto.comp (tendsto_const_nhds.prod_mk_nhds hdb)
      have hyd : ∀ k, F.F.proj (Ψ (σ j₀) w (d k)) = d k := by
        intro k
        obtain ⟨A', σ', hAσ'⟩ := hA (d k) (hd k)
        have e' := hAσ' (σ'.symm (σ j₀)) w (h4 hw)
        rw [Equiv.apply_symm_apply] at e'
        rw [← e']
        exact hpr _ _
      exact tendsto_nhds_unique (hQ _ (hιb _) _ hyd hy)
        (hmv (fun _ => w) w tendsto_const_nhds (hρρ hw))
    set O : Set (F.obj b).val.curve.N := A.ψ j₀ '' ball w₀ ρ' with hO
    have hOo : IsOpen O := A.openImage j₀ _ isOpen_ball h4
    have hzO : z ∈ O := ⟨w₀, mem_ball_self hρ'0, hψ⟩
    have hκ : ∀ u ∈ O, A.κ j₀ u ∈ ball w₀ ρ' ∧ A.ψ j₀ (A.κ j₀ u) = u := by
      rintro u ⟨w, hw, rfl⟩
      rw [A.κψ j₀ w (h4 hw)]
      exact ⟨hw, rfl⟩
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A.κ j₀) O :=
      (A.κ_smooth j₀).mono (image_subset _ h4)
    have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h (ball w₀ ρ') :=
      contMDiffOn_iff_contDiffOn.2
        (((hhd.mono hρρ).analyticOnNhd isOpen_ball).analyticOn.contDiffOn
          isOpen_ball.uniqueDiffOn)
    have h3 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun u => h (A.κ j₀ u)) O :=
      h2.comp h1 fun u hu => (hκ u hu).1
    have h5 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun u => A.ψ (σ.symm i) (h (A.κ j₀ u))) O :=
      (A.ψ_smooth (σ.symm i)).comp h3 fun u hu => hh4 _ (hκ u hu).1
    have h6 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Qt O := by
      refine h5.congr fun u hu => ?_
      conv_lhs => rw [← (hκ u hu).2]
      exact hQψ _ (hκ u hu).1
    exact h6.contMDiffAt (hOo.mem_nhds hzO)
  have hGs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Gt :=
    hsmooth (fun k => a (φ k)) (fun k => haV _) ha' S G hG hfwd Gt hGt
  have hHs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ht :=
    hsmooth (fun k => c (φ k)) (fun k => hcV _) hc' T H hH hbwd Ht hHt
  let lift : (F.obj b).val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (F.obj b).val.curve.N :=
    { toFun := Gt, invFun := Ht, left_inv := hleft, right_inv := hright,
      contMDiff_toFun := hGs, contMDiff_invFun := hHs }
  -- The automorphism of the curve.
  let hom : (F.obj b).val.curve.C ≃ (F.obj b).val.curve.C :=
    { toFun := fun x => (F.realise b).symm ⟨G (F.realise b x).val (hpr b x), hGb _ _⟩
      invFun := fun x => (F.realise b).symm ⟨H (F.realise b x).val (hpr b x), hHb _ _⟩
      left_inv := fun x => by
        apply (F.realise b).injective
        apply Subtype.ext
        rw [Homeomorph.apply_symm_apply]
        change H (F.realise b ((F.realise b).symm ⟨G (F.realise b x).val (hpr b x), hGb _ _⟩)).val _
          = (F.realise b x).val
        rw [hHc _ (G (F.realise b x).val (hpr b x)) _ (hGb _ _)
          (by rw [Homeomorph.apply_symm_apply]), hHG]
      right_inv := fun x => by
        apply (F.realise b).injective
        apply Subtype.ext
        rw [Homeomorph.apply_symm_apply]
        change G (F.realise b ((F.realise b).symm ⟨H (F.realise b x).val (hpr b x), hHb _ _⟩)).val _
          = (F.realise b x).val
        rw [hGc _ (H (F.realise b x).val (hpr b x)) _ (hHb _ _)
          (by rw [Homeomorph.apply_symm_apply]), hGH] }
  have hhom : ∀ x, (F.realise b (hom x)).val = G (F.realise b x).val (hpr b x) := by
    intro x
    change (F.realise b ((F.realise b).symm ⟨G (F.realise b x).val (hpr b x), hGb _ _⟩)).val = _
    rw [Homeomorph.apply_symm_apply]
  have hmark : ∀ i : Fin n, hom ((F.obj b).val.mark i) = (F.obj b).val.mark i := by
    intro i
    apply (F.realise b).injective
    apply Subtype.ext
    rw [hhom]
    have hsec : Continuous (F.F.mark i) := (F.sections i).continuous
    have hmp : ∀ d : F.B, F.F.proj (F.F.mark i d) = d := by
      intro d
      rw [← F.mark d i]
      exact hpr _ _
    have hb : F.F.proj (F.F.mark i b) = b := hmp b
    have h1 := hG (F.F.mark i b) hb (fun k => F.F.mark i (a (φ k))) (fun k => hmp _)
      ((hsec.tendsto b).comp ha')
    have h2 : (fun k => S k (F.F.mark i (a (φ k)))) = fun k => F.F.mark i (c (φ k)) := by
      funext k
      rw [← F.mark (a (φ k)) i, hS, (e (φ k)).hom_mark, F.mark]
    rw [h2] at h1
    have h3 : G (F.F.mark i b) hb = F.F.mark i b :=
      tendsto_nhds_unique h1 ((hsec.tendsto b).comp hc')
    rw [hGc _ _ (hpr b _) hb (F.mark b i), h3, F.mark]
  have hν : ∀ z, hom ((F.obj b).val.curve.ν z) = (F.obj b).val.curve.ν (lift z) := by
    intro z
    apply (F.realise b).injective
    apply Subtype.ext
    rw [hhom]
    exact (hGt z).symm
  refine ⟨φ, hφ, ⟨lift, hom, hν, hmark⟩, fun x₀ x hx => ?_⟩
  have h1 := hG (F.realise b x₀).val (hpr b x₀) (fun k => (F.realise (a (φ k)) (x k)).val)
    (fun k => hpr _ _) hx
  have h2 : (fun k => S k (F.realise (a (φ k)) (x k)).val) =
      fun k => (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val :=
    funext fun k => hS k (x k)
  rw [h2, ← hhom] at h1
  exact h1

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Gluing

end

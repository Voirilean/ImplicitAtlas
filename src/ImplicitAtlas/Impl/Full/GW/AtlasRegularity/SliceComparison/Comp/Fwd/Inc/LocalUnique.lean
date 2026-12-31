import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalC1
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Analytic

/-!
# Local Uniqueness of Divisor Intersections Near Each Central Crossing

Applies `SliceTrivialAut.Analytic.unique_zero_of_C1` to the `C¹`-converging local chart maps
from `LocalC1` composed with the local defining equation of `(α i).D.toCodimTwoSubmanifold`,
producing an open neighborhood `W_loc ⊆ S.P.T` of `(S.center.pts (S.index ⟨i, j⟩)).1` in which
every `D_i`-intersection of a nearby solution `t` equals `t.val.pts (S.index ⟨i, j⟩)`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL (BallModel)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalC1

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalUnique

set_option maxHeartbeats 1200000

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

/-- For each `(i, j)`, there is an open neighborhood `W_loc ⊆ S.P.T` of the central intersection
point `(S.center.pts (S.index ⟨i, j⟩)).1` such that for all solutions `t` near `⟨S.center, h⟩`,
the only point of `S.P.F.fibre t.val.base` in `W_loc` mapping into `(α i).D.carrier` is
`t.val.pts (S.index ⟨i, j⟩)`. -/
theorem exists_local_unique_nhd (hol : atlas.Holomorphic) (h : S.center.IsModuliPoint S.input)
    (i : ι) (j : Fin (α i).r) :
    ∃ W_loc : Set S.P.T, IsOpen W_loc ∧ (S.center.pts (S.index ⟨i, j⟩)).1 ∈ W_loc ∧
      ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
        ∀ q : S.P.F.fibre t.val.base, q.1 ∈ W_loc → t.val.map q ∈ (α i).D.carrier →
          q = t.val.pts (S.index ⟨i, j⟩) := by
  classical
  haveI := J.ac.manifold; haveI := J.ac.finite
  let x₀ : S.P.T := (S.center.pts (S.index ⟨i, j⟩)).1
  let y₀ : X := S.center.map (S.center.pts (S.index ⟨i, j⟩))
  obtain ⟨hm_dim, c, r₀, r₁, Vb, W₀, φ₀, ψ₀, u, hy₀W, hy₀χ, hr₁, h2r₁, hVb, hsVb, hW₀, hx₀W₀,
      hφ₀_cont, hφ₀_0, hψ₀_0, hW₀_prop, hψ₀_prop, ⟨h0_lift, hh0_lift⟩, hu0_sm, hu0_in,
      hu_ev, hu_c0, hu_c1⟩ := exists_local_c1 S hol h i j
  have hr₀ : 0 < r₀ := by linarith
  let z₀ : a.domain.curve.C := ((S.enumerate i).symm j).1
  have hz₀_pt : S.P.realise S.s (S.iso.hom z₀) = S.center.pts (S.index ⟨i, j⟩) := by
    dsimp only [Slice.center]; rw [S.index.symm_apply_apply]
  have hy₀_eq : y₀ = a.u z₀ := by
    dsimp only [y₀]; rw [← hz₀_pt]; exact Persist.center_map S z₀
  have hz₀_car : a.u z₀ ∈ (α i).D.carrier := ((S.enumerate i).symm j).2
  have hz₀_int : y₀ ∈ (α i).D.toCodimTwoSubmanifold.interior := by
    rw [hy₀_eq]
    refine ⟨hz₀_car, fun hbd => ?_⟩
    have h1 : z₀ ∈ a.u ⁻¹' (α i).D.bdry := hbd
    rw [(a.incident i).2.1] at h1; exact h1
  -- Local defining equation `H = p ∘ cd ∘ c.ψ : BallModel hm_dim → ℝ × ℝ`
  obtain ⟨cd, hcd, hxsrc, p, -, hnsurj, htan, hcase⟩ :=
    (α i).D.toCodimTwoSubmanifold.localModel y₀ hz₀_int.1
  rcases hcase with ⟨-, hmem⟩ | ⟨hb, -⟩
  swap
  · exact absurd hb hz₀_int.2
  have hcds : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ cd cd.source := contMDiffOn_of_mem_maximalAtlas hcd
  let H : BallModel hm_dim → ℝ × ℝ := fun y => p (cd (c.ψ y))
  let O : Set (BallModel hm_dim) := ball 0 2 ∩ c.ψ ⁻¹' cd.source
  have hO : IsOpen O := c.ψ_smooth.continuousOn.isOpen_inter_preimage isOpen_ball cd.open_source
  have hH : ContDiffOn ℝ ∞ H O :=
    p.contDiff.comp_contDiffOn
      (hcds.comp (c.ψ_smooth.mono inter_subset_left) fun y hy => hy.2).contDiffOn
  have h0O : (0 : BallModel hm_dim) ∈ O :=
    ⟨mem_ball_self (by norm_num), by show c.ψ 0 ∈ cd.source; rw [← hy₀χ, c.ψχ _ hy₀W]; exact hxsrc⟩
  obtain ⟨ρ₁, hρ₁, hρ₁O⟩ := Metric.isOpen_iff.mp hO 0 h0O
  let ρ₀ := ρ₁ / 2
  have hρ₀ : 0 < ρ₀ := by positivity
  have hρ₀O : closedBall (0 : BallModel hm_dim) ρ₀ ⊆ O :=
    (closedBall_subset_ball (half_lt_self hρ₁)).trans hρ₁O
  -- Shrink disc radius `ρ ≤ 1 / 4` so `u₀` maps `closedBall 0 ρ` into `ball 0 (ρ₀ / 2)`
  have hu0_0 : u ⟨S.center, h⟩ 0 = 0 := by
    obtain ⟨hmem, _, hu, _⟩ := hu0_in 0 (mem_closedBall_self zero_le_one)
    rw [hu]
    have hpt : (⟨ψ₀ (r₁ • (0 : ℂ)) S.s, hmem⟩ : S.P.F.fibre S.s) =
        S.center.pts (S.index ⟨i, j⟩) := Subtype.ext (by simp [hψ₀_0, x₀])
    rw [hpt]; exact hy₀χ
  have hu0_c0 : ContinuousAt (u ⟨S.center, h⟩) 0 :=
    hu0_sm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  obtain ⟨ρ₂, hρ₂, hρ₂u⟩ := Metric.continuousAt_iff.mp hu0_c0 (ρ₀ / 2) (half_pos hρ₀)
  let ρ : ℝ := min (1 / 4) (ρ₂ / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le4 : ρ ≤ 1 / 4 := min_le_left _ _
  have hρ_sub1 : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (by linarith)
  have hρ_sub2 : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) (1 / 2) := closedBall_subset_ball (by linarith)
  have hu0_in_ρ₀ : ∀ w ∈ closedBall (0 : ℂ) ρ, u ⟨S.center, h⟩ w ∈ ball (0 : BallModel hm_dim) (ρ₀ / 2) := by
    intro w hw
    have hw2 : dist w 0 < ρ₂ := by
      rw [mem_closedBall_zero_iff] at hw; rw [dist_zero_right]
      linarith [min_le_right (1 / 4) (ρ₂ / 2)]
    rw [mem_ball_zero_iff]; have h1 := hρ₂u hw2; rwa [hu0_0, dist_zero_right] at h1
  have hu_in_ρ₀ : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      ∀ w ∈ closedBall (0 : ℂ) ρ, u t w ∈ closedBall (0 : BallModel hm_dim) ρ₀ := by
    filter_upwards [hu_c0 (ρ₀ / 2) (half_pos hρ₀)] with t ht w hw
    have h1 := ht w (closedBall_subset_closedBall (by linarith) hw)
    have h2 : ‖u ⟨S.center, h⟩ w‖ < ρ₀ / 2 := mem_ball_zero_iff.1 (hu0_in_ρ₀ w hw)
    have h3 := norm_le_norm_add_norm_sub' (u t w) (u ⟨S.center, h⟩ w)
    rw [mem_closedBall_zero_iff]; linarith
  -- Composed defining maps `F t = H ∘ u t`
  let F : S.Solutions → ℂ → ℝ × ℝ := fun t w => H (u t w)
  let F₀ : ℂ → ℝ × ℝ := F ⟨S.center, h⟩
  have hHd : ∀ y ∈ closedBall (0 : BallModel hm_dim) ρ₀, DifferentiableAt ℝ H y := fun y hy =>
    (hH.contDiffAt (hO.mem_nhds (hρ₀O hy))).differentiableAt (by simp)
  have hF₀s : ContDiffOn ℝ ∞ F₀ (ball (0 : ℂ) ρ) :=
    hH.comp (hu0_sm.mono (ball_subset_ball (by linarith))) fun w hw =>
      hρ₀O (ball_subset_closedBall (ball_subset_ball (by linarith) (hu0_in_ρ₀ w (ball_subset_closedBall hw))))
  have hF₀d : ∀ w ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℝ F₀ w := fun w hw =>
    (hHd _ (ball_subset_closedBall (ball_subset_ball (by linarith) (hu0_in_ρ₀ w hw)))).comp w
      ((hu0_sm.contDiffAt (isOpen_ball.mem_nhds (hρ_sub1 hw))).differentiableAt (by simp))
  have hF₀c : ContinuousAt (fderiv ℝ F₀) 0 :=
    (hF₀s.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hFd : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      ∀ w ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℝ (F t) w := by
    filter_upwards [hu_ev, hu_in_ρ₀] with t ⟨_, hsm, _⟩ hρt w hw
    exact (hHd _ (hρt w hw)).comp w
      ((hsm.contDiffAt (isOpen_ball.mem_nhds (hρ_sub1 hw))).differentiableAt (by simp))
  have hF₀_0 : F₀ 0 = 0 := by
    dsimp only [F₀, F, H]; rw [hu0_0, ← hy₀χ, c.ψχ _ hy₀W]
    exact (hmem y₀ hxsrc).1.mp hz₀_int.1
  -- Surjectivity of `fderiv ℝ F₀ 0` from transversality of `a` at `z₀`
  have hsur : Function.Surjective (fderiv ℝ F₀ 0) := by
    let v : ℂ → X := fun w => c.ψ (u ⟨S.center, h⟩ w)
    let N0 := S.P.geom.norm S.s
    let w0 : N0.surface.carrier → X := fun p => S.center.map (N0.ν p)
    have hcs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ w0 := h.choose_spec.1
    let g0 : ℂ → N0.surface.carrier := fun w => h0_lift (r₁ • w)
    have hv_eq : ∀ w ∈ ball (0 : ℂ) 1, v w = w0 (g0 w) := by
      intro w hw
      obtain ⟨hmem, hW, hu, _⟩ := hu0_in w (ball_subset_closedBall hw)
      dsimp only [v]; rw [hu, c.ψχ _ hW]
      have hrad : r₁ • w ∈ ball (0 : ℂ) r₀ := by
        rw [mem_ball_zero_iff] at hw ⊢; rw [norm_smul, Real.norm_of_nonneg hr₁.le]; nlinarith
      exact congrArg S.center.map (Subtype.ext (hh0_lift _ hrad).1.symm)
    have hv0 : v 0 = y₀ := by dsimp only [v]; rw [hu0_0, ← hy₀χ, c.ψχ _ hy₀W]
    have hg0_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g0 0 := by
      have hm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w' : ℂ => r₁ • w') (0 : ℂ) :=
        ((contDiff_const (c := (r₁ : ℂ)).mul contDiff_id).contDiffAt.contMDiffAt).congr_of_eventuallyEq
          (Eventually.of_forall fun w' => Complex.real_smul)
      exact (by simpa using (hh0_lift 0 (mem_ball_self hr₀)).2.1 :
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h0_lift (r₁ • (0 : ℂ))).comp (0 : ℂ) hm
    have hg0_ne : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g0 0 (1 : ℂ) ≠ 0 := by
      have hm : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w' : ℂ => r₁ • w') 0
          ((r₁ : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
        have h1 : HasFDerivAt (fun w' : ℂ => (r₁ : ℂ) * w')
            ((r₁ : ℂ) • ContinuousLinearMap.id ℂ ℂ) 0 := by
          simpa using (hasFDerivAt_id (0 : ℂ)).const_mul (r₁ : ℂ)
        exact (h1.hasMFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun w' => Complex.real_smul)
      have hcomp : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g0 0 =
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h0_lift 0).comp
            (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w' : ℂ => r₁ • w') 0) := by
        have h0 : (fun w' : ℂ => r₁ • w') 0 = 0 := smul_zero r₁
        have hdh : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h0_lift ((fun w' : ℂ => r₁ • w') 0) := by
          rw [h0]; exact (hh0_lift 0 (mem_ball_self hr₀)).2.1.mdifferentiableAt (by simp)
        have h1 := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (I'' := 𝓘(ℂ, ℂ)) (0 : ℂ)
          (g := h0_lift) (f := fun w' : ℂ => r₁ • w') hdh hm.mdifferentiableAt
        rw [h0] at h1; exact h1
      have hval : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g0 0 (1 : ℂ) =
          (r₁ : ℂ) • mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h0_lift 0 (1 : ℂ) := by
        rw [hcomp, hm.mfderiv]
        change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h0_lift 0) ((r₁ : ℂ) • (1 : ℂ)) = _
        exact map_smul (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h0_lift 0) (r₁ : ℂ) (1 : ℂ)
      rw [hval]
      exact smul_ne_zero (Complex.ofReal_ne_zero.2 hr₁.ne') (hh0_lift 0 (mem_ball_self hr₀)).2.2
    have htrv : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0).toLinearMap ⊔
        (α i).D.tangent y₀ = ⊤ := by
      have htr := (a.incident i).2.2.1 z₀ hz₀_car
      have htot := (normalDerivative_surjective_iff (α i).D a.domain a.u z₀).1 htr.2
      have hle : (show Submodule ℝ V from LinearMap.range (curveDerivative (V := V) a.domain a.u z₀)) ≤
          LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0).toLinearMap := by
        rintro y ⟨q, rfl⟩
        let f : a.domain.curve.N → N0.surface.carrier := fun p => S.P.norm S.s (S.iso.lift p)
        have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f :=
          contMDiff_real_of_complex ((S.P.norm S.s).contMDiff.comp S.iso.lift.contMDiff)
        have hfac : a.u ∘ a.domain.curve.ν = w0 ∘ f := by
          funext p; dsimp only [Function.comp_def, w0, f]
          have h1 : N0.ν (S.P.norm S.s (S.iso.lift p)) =
              S.P.realise S.s (S.iso.hom (a.domain.curve.ν p)) := by
            rw [← S.P.descent]; exact congrArg (S.P.realise S.s) (S.iso.hom_ν p).symm
          rw [h1, Persist.center_map]
        let b : a.domain.curve.N := S.iso.lift.symm ((S.P.norm S.s).symm (g0 0))
        have hfb : f b = g0 0 := by simp [f, b]
        have hbz : a.domain.curve.ν b = z₀ := by
          have h1 : N0.ν (g0 0) = S.P.realise S.s (S.iso.hom z₀) := by
            rw [hz₀_pt]; exact Subtype.ext (by simpa [g0, x₀] using (hh0_lift 0 (mem_ball_self hr₀)).1.trans hψ₀_0)
          have h2 : N0.ν (g0 0) = S.P.realise S.s (S.iso.hom (a.domain.curve.ν b)) := by
            rw [← hfb]; dsimp only [f]; rw [← S.P.descent]
            exact congrArg (S.P.realise S.s) (S.iso.hom_ν b).symm
          exact S.iso.hom.injective ((S.P.realise S.s).injective (h2.symm.trans h1))
        have hbr : branchAt a.domain z₀ = b := branchAt_unique a.domain z₀ htr.1 b hbz
        have hw0d : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w0 (g0 0) :=
          (hcs (g0 0)).mdifferentiableAt (by simp)
        let a' : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f b (show ℂ from q)
        obtain ⟨c_w, hc_w⟩ := (Lift.range_mfderiv_comp N0.surface w0 g0 hw0d hg0_hol hg0_ne
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w0 (g0 0) a')).2 ⟨a', rfl⟩
        refine ⟨c_w, ?_⟩
        have hev : v =ᶠ[𝓝 (0 : ℂ)] (w0 ∘ g0) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hv_eq
        have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 c_w : V) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (w0 ∘ g0) 0 c_w :=
          DFunLike.congr_fun hev.mfderiv_eq c_w
        have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (w0 ∘ f) b (show ℂ from q) : V) =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w0 (g0 0) a' := by
          rw [mfderiv_comp b (hfb.symm ▸ hw0d) ((hf b).mdifferentiableAt (by simp)), ← hfb]; rfl
        change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 c_w : V) = _
        rw [h1, hc_w, ← h2, ← hfac, ← hbr]
        exact (Persist.curveDerivative_apply a.domain a.u z₀ (show ℂ from q)).symm
      rw [hy₀_eq]; exact top_le_iff.1 (htot.ge.trans (sup_le_sup hle le_rfl))
    have hvd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 :=
      ((c.ψ_smooth.contMDiffAt (isOpen_ball.mem_nhds (by rw [hu0_0]; exact mem_ball_self (by norm_num)))).comp
        0 (hu0_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contMDiffAt).mdifferentiableAt (by simp)
    have hcdd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) cd y₀ :=
      (hcds.contMDiffAt (cd.open_source.mem_nhds hxsrc)).mdifferentiableAt (by simp)
    have hcomp : DifferentiableAt ℝ (cd ∘ v) 0 :=
      mdifferentiableAt_iff_differentiableAt.mp ((hv0.symm ▸ hcdd).comp 0 hvd)
    have hder : ∀ w : ℂ, fderiv ℝ F₀ 0 w =
        p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd (v 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 w)) := by
      intro w
      have h1 : fderiv ℝ F₀ 0 = p.comp (fderiv ℝ (cd ∘ v) 0) :=
        (p.hasFDerivAt.comp 0 hcomp.hasFDerivAt).fderiv
      have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (cd ∘ v) 0 w =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd (v 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 w) := by
        rw [mfderiv_comp 0 (hv0.symm ▸ hcdd) hvd]; rfl
      rw [mfderiv_eq_fderiv] at h2; rw [h1]; exact congrArg p h2
    intro target
    obtain ⟨v_t, hv_t⟩ := hnsurj target
    have hmem_top : v_t ∈ LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0).toLinearMap ⊔
        (α i).D.tangent y₀ := by rw [htrv]; trivial
    obtain ⟨b_v, ⟨w, hw⟩, τ, hτ, hbτ⟩ := Submodule.mem_sup.mp hmem_top
    have hw' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 w : V) = b_v := hw
    refine ⟨w, ?_⟩
    calc fderiv ℝ F₀ 0 w
        = p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd (v 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 w)) := hder w
      _ = p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd y₀ b_v) := by
          rw [hv0]; exact congrArg (fun x : V => p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd y₀ x)) hw'
      _ = p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd y₀ b_v) + p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd y₀ τ) := by
          rw [htan] at hτ
          have hτ0 : p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd y₀ τ) = 0 := LinearMap.mem_ker.mp hτ
          rw [hτ0, add_zero]
      _ = p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cd y₀ (b_v + τ)) := by rw [map_add, map_add]
      _ = target := by rw [hbτ]; exact hv_t
  -- `C⁰` at `0` and `C¹` on `closedBall 0 ρ` for `F t`
  have hc0F : ∀ a' : ℝ, 0 < a' → ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions), ‖F t 0‖ ≤ a' := by
    intro a' ha'
    obtain ⟨d, hd, hdH⟩ := Metric.continuousAt_iff.mp
      (hHd 0 (mem_closedBall_self hρ₀.le)).continuousAt a' ha'
    filter_upwards [hu_c0 d hd] with t ht
    have h1 := hdH (by simpa [dist_eq_norm, hu0_0] using ht 0 (mem_closedBall_self zero_le_one))
    have h2 : H 0 = 0 := by simpa [F₀, F, hu0_0] using hF₀_0
    rw [h2, dist_zero_right] at h1; exact h1.le
  have hc1F : ∀ d : ℝ, 0 < d → ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      ∀ w ∈ closedBall (0 : ℂ) ρ, ‖fderiv ℝ (F t) w - fderiv ℝ F₀ w‖ ≤ d := by
    intro d hd
    have hDH : ContinuousOn (fderiv ℝ H) (closedBall 0 ρ₀) :=
      (hH.continuousOn_fderiv_of_isOpen hO (by simp)).mono hρ₀O
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : BallModel hm_dim) ρ₀).exists_bound_of_continuousOn hDH
    have hDu0 : ContinuousOn (fderiv ℝ (u ⟨S.center, h⟩)) (closedBall (0 : ℂ) ρ) :=
      (hu0_sm.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hρ_sub1
    obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hDu0
    have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (mem_closedBall_self hρ₀.le))
    have hM20 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 (mem_closedBall_self hρ.le))
    obtain ⟨θ, hθ, hθH⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0 : BallModel hm_dim) ρ₀).uniformContinuousOn_of_continuous hDH)
      (d / (2 * (M2 + 1))) (by positivity)
    filter_upwards [hu_ev, hu_in_ρ₀, hu_c0 (θ / 2) (half_pos hθ),
      hu_c1 (min 1 (d / (2 * (M1 + 1)))) (lt_min one_pos (by positivity))]
      with t ⟨_, hsm, _⟩ hρt h0t h1t w hw
    have hdF : fderiv ℝ (F t) w = (fderiv ℝ H (u t w)).comp (fderiv ℝ (u t) w) :=
      fderiv_comp w (hHd _ (hρt w hw)) ((hsm.contDiffAt (isOpen_ball.mem_nhds (hρ_sub1 hw))).differentiableAt (by simp))
    have hdF0 : fderiv ℝ F₀ w = (fderiv ℝ H (u ⟨S.center, h⟩ w)).comp (fderiv ℝ (u ⟨S.center, h⟩) w) :=
      fderiv_comp w (hHd _ (ball_subset_closedBall (ball_subset_ball (by linarith) (hu0_in_ρ₀ w hw))))
        ((hu0_sm.contDiffAt (isOpen_ball.mem_nhds (hρ_sub1 hw))).differentiableAt (by simp))
    have hsplit : fderiv ℝ (F t) w - fderiv ℝ F₀ w =
        (fderiv ℝ H (u t w) - fderiv ℝ H (u ⟨S.center, h⟩ w)).comp (fderiv ℝ (u t) w) +
          (fderiv ℝ H (u ⟨S.center, h⟩ w)).comp (fderiv ℝ (u t) w - fderiv ℝ (u ⟨S.center, h⟩) w) := by
      rw [hdF, hdF0, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    have h1 : ‖fderiv ℝ H (u t w) - fderiv ℝ H (u ⟨S.center, h⟩ w)‖ ≤ d / (2 * (M2 + 1)) := by
      rw [← dist_eq_norm]
      refine (hθH _ (hρt w hw) _ (ball_subset_closedBall (ball_subset_ball (by linarith) (hu0_in_ρ₀ w hw))) ?_).le
      rw [dist_eq_norm]; linarith [h0t w (closedBall_subset_closedBall (by linarith) hw)]
    have h1b := (h1t w (hρ_sub2 hw)).le
    have h4 : ‖fderiv ℝ (u t) w‖ ≤ M2 + 1 := by
      have := norm_le_norm_add_norm_sub' (fderiv ℝ (u t) w) (fderiv ℝ (u ⟨S.center, h⟩) w)
      linarith [hM2 w hw, h1b.trans (min_le_left _ _)]
    have h5 : ‖fderiv ℝ H (u ⟨S.center, h⟩ w)‖ ≤ M1 :=
      hM1 _ (ball_subset_closedBall (ball_subset_ball (by linarith) (hu0_in_ρ₀ w hw)))
    rw [hsplit]; refine (norm_add_le _ _).trans ?_
    have h6 : ‖(fderiv ℝ H (u t w) - fderiv ℝ H (u ⟨S.center, h⟩ w)).comp (fderiv ℝ (u t) w)‖ ≤ d / 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul h1 h4 (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring))
    have h7 : ‖(fderiv ℝ H (u ⟨S.center, h⟩ w)).comp (fderiv ℝ (u t) w - fderiv ℝ (u ⟨S.center, h⟩) w)‖ ≤ d / 2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul h5 (h1b.trans (min_le_right _ _)) (norm_nonneg _) hM10).trans ?_)
      have h8 : M1 * (d / (2 * (M1 + 1))) = d / 2 * (M1 / (M1 + 1)) := by field_simp; ring
      rw [h8]; exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    linarith
  -- Apply `unique_zero_of_C1` and convert to uniqueness in `W_loc = W₀ ∩ φ₀ ⁻¹' ball 0 (r₁ * δ)`
  obtain ⟨δ, hδ, hδρ, huniq, _⟩ :=
    Analytic.unique_zero_of_C1 (𝓝 (⟨S.center, h⟩ : S.Solutions)) F F₀ hρ hF₀d hF₀c hsur hFd hc0F hc1F
  let W_loc : Set S.P.T := W₀ ∩ φ₀ ⁻¹' ball (0 : ℂ) (r₁ * δ)
  have hW_loc_o : IsOpen W_loc := hφ₀_cont.isOpen_inter_preimage hW₀ isOpen_ball
  have hx₀_loc : x₀ ∈ W_loc :=
    ⟨hx₀W₀, by rw [mem_preimage, hφ₀_0]; exact mem_ball_self (by positivity)⟩
  have hpt_ev : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions), (t.val.pts (S.index ⟨i, j⟩)).1 ∈ W_loc :=
    (((continuous_apply (S.index ⟨i, j⟩)).comp
      ((AN.GWTuple.continuous_pts S.input).comp continuous_subtype_val)).continuousAt).eventually
      (hW_loc_o.mem_nhds hx₀_loc)
  refine ⟨W_loc, hW_loc_o, hx₀_loc, ?_⟩
  filter_upwards [hu_ev, hu_in_ρ₀, huniq, hpt_ev] with t ⟨htVb, _, htw⟩ hρt ⟨w_u, _, hw_uniq⟩ hpt_loc
  have hto_zero : ∀ q : S.P.F.fibre t.val.base, q.1 ∈ W_loc → t.val.map q ∈ (α i).D.carrier →
      r₁⁻¹ • φ₀ q.1 ∈ closedBall (0 : ℂ) δ ∧ F t (r₁⁻¹ • φ₀ q.1) = 0 := by
    intro q hq hqD
    have hw_ball : r₁⁻¹ • φ₀ q.1 ∈ closedBall (0 : ℂ) δ := by
      have h1 : ‖φ₀ q.1‖ < r₁ * δ := mem_ball_zero_iff.1 hq.2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₁.le)]
      have h2 : r₁⁻¹ * ‖φ₀ q.1‖ < δ := by
        rw [inv_mul_lt_iff₀ hr₁]; linarith
      exact h2.le
    refine ⟨hw_ball, ?_⟩
    have hw1 : r₁⁻¹ • φ₀ q.1 ∈ closedBall (0 : ℂ) 1 :=
      closedBall_subset_closedBall (hδρ.trans (by linarith)) hw_ball
    obtain ⟨hfmem, hW, hu⟩ := htw _ hw1
    have hq_eq : (⟨ψ₀ (r₁ • (r₁⁻¹ • φ₀ q.1)) t.val.base, hfmem⟩ : S.P.F.fibre t.val.base) = q := by
      apply Subtype.ext; dsimp only
      rw [smul_smul, mul_inv_cancel₀ hr₁.ne', one_smul]
      exact (congrArg (ψ₀ (φ₀ q.1)) q.2.symm).trans (hW₀_prop q.1 hq.1).2.2
    have hsrc : t.val.map q ∈ cd.source := by
      have h1 := (hρ₀O (hρt _ (closedBall_subset_closedBall hδρ hw_ball))).2
      rw [mem_preimage, hu, c.ψχ _ hW, hq_eq] at h1; exact h1
    dsimp only [F, H]; rw [hu, c.ψχ _ hW, hq_eq]
    exact (hmem (t.val.map q) hsrc).1.mp hqD
  intro q hq hqD
  have hpt_D : t.val.map (t.val.pts (S.index ⟨i, j⟩)) ∈ (α i).D.carrier := by
    have h1 := t.property.2.2.2.2.1 (S.index ⟨i, j⟩)
    have hDi : S.input.Dpt (S.index ⟨i, j⟩) = (α i).D.toCodimTwoSubmanifold := by
      change (α (S.index.symm (S.index ⟨i, j⟩)).1).D.toCodimTwoSubmanifold = _
      rw [S.index.symm_apply_apply]
    rw [hDi] at h1
    exact h1.1
  have h1 := hw_uniq _ (hto_zero q hq hqD)
  have h2 := hw_uniq _ (hto_zero (t.val.pts (S.index ⟨i, j⟩)) hpt_loc hpt_D)
  have hφ_eq : φ₀ q.1 = φ₀ (t.val.pts (S.index ⟨i, j⟩)).1 :=
    smul_right_injective ℂ (inv_ne_zero hr₁.ne') (h1.trans h2.symm)
  have hq2 : S.P.F.proj q.1 = t.val.base := q.2
  have hpt2 : S.P.F.proj (t.val.pts (S.index ⟨i, j⟩)).1 = t.val.base := (t.val.pts (S.index ⟨i, j⟩)).2
  apply Subtype.ext
  calc q.1 = ψ₀ (φ₀ q.1) (S.P.F.proj q.1) := (hW₀_prop q.1 hq.1).2.2.symm
    _ = ψ₀ (φ₀ (t.val.pts (S.index ⟨i, j⟩)).1) (S.P.F.proj (t.val.pts (S.index ⟨i, j⟩)).1) := by rw [hφ_eq, hq2, hpt2]
    _ = (t.val.pts (S.index ⟨i, j⟩)).1 := (hW₀_prop _ hpt_loc.1).2.2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalUnique

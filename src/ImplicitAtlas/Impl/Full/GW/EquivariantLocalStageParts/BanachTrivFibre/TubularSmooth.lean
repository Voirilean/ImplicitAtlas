import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv.Tubular

/-!
# Smooth (`C^∞`) local inverse, implicit function, and tubular retraction

Upgrades the `C¹` implicit function and tubular retraction from `Implicit.lean` and `Tubular.lean`
to `C^∞` (`ContDiffOn ℝ ∞` / `ContMDiffOn ... ∞`) on open neighborhoods.
-/

noncomputable section
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Topology
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv

namespace ImplicitAtlas.Impl.Full.GW.EquivariantLocalStageParts.BanachTrivFibre

/-- If `f : E → F` is `C^∞` on an open set `S ∋ x₀` and has an invertible derivative `e₀` at `x₀`,
then on a smaller open neighborhood `U ⊆ S` of `x₀`, the local inverse of `f` is `C^∞` on `f '' U`. -/
theorem contDiffOn_symm_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {S : Set E} {x₀ : E} {e₀ : E ≃L[ℝ] F}
    (hS : IsOpen S) (hx₀ : x₀ ∈ S)
    (hf : ContDiffOn ℝ ∞ f S)
    (hfd₀ : HasStrictFDerivAt f (e₀ : E →L[ℝ] F) x₀) :
    ∃ (U : Set E), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ S ∧
      U ⊆ (hfd₀.toPartialHomeomorph f).source ∧
      ContDiffOn ℝ ∞ (hfd₀.toPartialHomeomorph f).symm ((hfd₀.toPartialHomeomorph f) '' U) := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  let H := hfd₀.toPartialHomeomorph f
  have hf_at₀ : ContDiffAt ℝ ∞ f x₀ := hf.contDiffAt (hS.mem_nhds hx₀)
  have hderiv_cont : ContinuousAt (fderiv ℝ f) x₀ :=
    (hf_at₀.fderiv_right (m := 1) (by
      change (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)).continuousAt
  let compCLM : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E F E (e₀.symm : F →L[ℝ] E)
  have hcomp_cont : ContinuousAt (fun x => compCLM (fderiv ℝ f x)) x₀ :=
    compCLM.continuous.continuousAt.comp hderiv_cont
  have hcomp_x₀ : compCLM (fderiv ℝ f x₀) = 1 := by
    rw [hfd₀.hasFDerivAt.fderiv]
    ext v
    simp [compCLM]
  have hunit_nhds : ∀ᶠ x in 𝓝 x₀, IsUnit (compCLM (fderiv ℝ f x)) := by
    have hlt : ∀ᶠ x in 𝓝 x₀, ‖(1 : E →L[ℝ] E) - compCLM (fderiv ℝ f x)‖ < 1 := by
      have hsub : ContinuousAt (fun x => ‖(1 : E →L[ℝ] E) - compCLM (fderiv ℝ f x)‖) x₀ :=
        (continuous_const.sub continuous_id).norm.continuousAt.comp hcomp_cont
      have h0 : ‖(1 : E →L[ℝ] E) - compCLM (fderiv ℝ f x₀)‖ < 1 := by
        simp [hcomp_x₀]
      exact hsub.eventually (gt_mem_nhds h0)
    refine hlt.mono fun x hx => ?_
    refine ⟨Units.oneSub (1 - compCLM (fderiv ℝ f x)) hx, ?_⟩
    simp [Units.oneSub]
  obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := mem_nhds_iff.mp hunit_nhds
  let U : Set E := S ∩ H.source ∩ W
  have hU_open : IsOpen U := (hS.inter H.open_source).inter hW_open
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀, hfd₀.mem_toPartialHomeomorph_source⟩, hx₀W⟩
  refine ⟨U, hU_open, hx₀U, fun _ h => h.1.1, fun _ h => h.1.2, ?_⟩
  rintro y ⟨x, hxU, rfl⟩
  have hxS : x ∈ S := hxU.1.1
  have hxH : x ∈ H.source := hxU.1.2
  have hxW : x ∈ W := hxU.2
  have hf_at : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hS.mem_nhds hxS)
  obtain ⟨u, hu⟩ := hW_sub hxW
  let Lx : E →L[ℝ] F := fderiv ℝ f x
  let Linv : F →L[ℝ] E := (u.inv : E →L[ℝ] E).comp (e₀.symm : F →L[ℝ] E)
  have hleft : ∀ v : E, Linv (Lx v) = v := fun v => by
    change (u.inv : E →L[ℝ] E) (compCLM Lx v) = v
    rw [← hu]
    exact congrArg (fun T : E →L[ℝ] E => T v) u.inv_mul
  have hright : ∀ w : F, Lx (Linv w) = w := fun w => by
    have h1 : compCLM Lx (Linv w) = (e₀.symm : F →L[ℝ] E) w := by
      change (compCLM Lx) ((u.inv : E →L[ℝ] E) ((e₀.symm : F →L[ℝ] E) w)) = _
      rw [← hu]
      exact congrArg (fun T : E →L[ℝ] E => T ((e₀.symm : F →L[ℝ] E) w)) u.mul_inv
    exact e₀.symm.injective h1
  let ex : E ≃L[ℝ] F :=
    { Lx with
      invFun := Linv
      left_inv := hleft
      right_inv := hright
      continuous_invFun := Linv.continuous }
  have hfd_x : HasStrictFDerivAt f (ex : E →L[ℝ] F) x := by
    have h1 := hf_at.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    simpa [ex, Lx] using h1
  let Hx := hfd_x.toPartialHomeomorph f
  have hHx_symm : ContDiffAt ℝ ∞ Hx.symm (f x) :=
    hf_at.to_localInverse hfd_x.hasFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hev : H.symm =ᶠ[𝓝 (f x)] Hx.symm := by
    let O : Set E := H.source ∩ Hx.source
    have hO_open : IsOpen O := H.open_source.inter Hx.open_source
    have hxO : x ∈ O := ⟨hxH, hfd_x.mem_toPartialHomeomorph_source⟩
    have hImg_open : IsOpen (Hx '' O) :=
      Hx.isOpen_image_of_subset_source hO_open inter_subset_right
    have hfx_mem : f x ∈ Hx '' O := ⟨x, hxO, rfl⟩
    filter_upwards [hImg_open.mem_nhds hfx_mem] with y hy
    rcases hy with ⟨x', hx'O, rfl⟩
    change H.symm (f x') = Hx.symm (f x')
    have h1 : H.symm (H x') = x' := H.left_inv hx'O.1
    have h2 : Hx.symm (Hx x') = x' := Hx.left_inv hx'O.2
    exact h1.trans h2.symm
  exact (hHx_symm.congr_of_eventuallyEq hev).contDiffWithinAt

/-- `C^∞` parameter-preserving implicit function theorem on an open neighborhood. -/
theorem implicit_disc_smooth {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (G : E × ℂ → F) (S : Set (E × ℂ)) (x : E) (z : ℂ)
    (hS : IsOpen S) (hxz : (x, z) ∈ S) (h0 : G (x, z) = 0)
    (hG : ContDiffOn ℝ ∞ G S)
    (hd : Function.Bijective (fderiv ℝ (fun w => G (x, w)) z)) :
    ∃ (U : Set E) (t : E → ℂ),
      IsOpen U ∧ x ∈ U ∧ t x = z ∧ ContDiffOn ℝ ∞ t U ∧
      (∀ᶠ v in 𝓝 x, G (v, t v) = 0) ∧
      ∀ᶠ p in 𝓝 (x, z), G p = 0 → p.2 = t p.1 := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  have hG_at : ContDiffAt ℝ ∞ G (x, z) := hG.contDiffAt (hS.mem_nhds hxz)
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  let L := fderiv ℝ G (x, z)
  let A := (ContinuousLinearMap.fst ℝ E ℂ).prod L
  let Φ : E × ℂ → E × F := fun p => (p.1, G p)
  have hs : HasStrictFDerivAt Φ A (x, z) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ)).prod (hG_at.hasStrictFDerivAt h1le)
  have hL : L.comp (ContinuousLinearMap.inr ℝ E ℂ) = fderiv ℝ (fun w => G (x, w)) z :=
    ((hG_at.hasStrictFDerivAt h1le).hasFDerivAt.comp z
      ((hasFDerivAt_const x z).prod (hasFDerivAt_id z))).fderiv.symm
  have hinj : Function.Injective A := by
    intro p q he
    have h1 : p.1 = q.1 := congrArg (fun v : E × F => v.1) he
    have h2 : L p = L q := congrArg (fun v : E × F => v.2) he
    have hpq : ContinuousLinearMap.inr ℝ E ℂ (p.2 - q.2) = p - q :=
      Prod.ext (by change 0 = p.1 - q.1; rw [h1, sub_self]) rfl
    refine Prod.ext h1 (sub_eq_zero.mp (hd.1 ?_))
    rw [← hL, map_zero, ContinuousLinearMap.comp_apply, hpq, map_sub, h2, sub_self]
  have hsurj : Function.Surjective A := by
    rintro ⟨v, y⟩
    obtain ⟨w, hw⟩ := hd.2 (y - L (v, 0))
    rw [← hL, ContinuousLinearMap.comp_apply] at hw
    refine ⟨(v, w), Prod.ext rfl ?_⟩
    change L (v, w) = y
    have hsplit : (v, w) = (v, (0 : ℂ)) + ContinuousLinearMap.inr ℝ E ℂ w := by ext <;> simp
    rw [hsplit, map_add, hw, add_sub_cancel]
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have hdΦ : HasStrictFDerivAt Φ e.toContinuousLinearMap (x, z) := hs
  let H := hdΦ.toPartialHomeomorph Φ
  have hΦ_on : ContDiffOn ℝ ∞ Φ S := contDiffOn_fst.prod hG
  obtain ⟨W, hW_open, hxzW, _, hW_src, hH_symm_on⟩ :=
    contDiffOn_symm_of_contDiffOn hS hxz hΦ_on hdΦ
  have hImg_open : IsOpen (H '' W) := H.isOpen_image_of_subset_source hW_open hW_src
  have heq : H (x, z) = (x, 0) := Prod.ext rfl h0
  have hx0_mem : (x, (0 : F)) ∈ H '' W := ⟨(x, z), hxzW, heq⟩
  have hleft : H.symm (x, 0) = (x, z) := by
    rw [← heq, H.left_inv (hW_src hxzW)]
  let U : Set E := (fun v : E => (v, (0 : F))) ⁻¹' (H '' W)
  have hU_open : IsOpen U :=
    hImg_open.preimage (continuous_id.prod_mk continuous_const)
  have hxU : x ∈ U := hx0_mem
  let t : E → ℂ := fun v => (H.symm (v, 0)).2
  have ht_smooth : ContDiffOn ℝ ∞ t U :=
    contDiffOn_snd.comp (hH_symm_on.comp (contDiffOn_id.prod contDiffOn_const) (fun _ hv => hv))
      (fun _ _ => mem_univ _)
  refine ⟨U, t, hU_open, hxU, congrArg Prod.snd hleft, ht_smooth, ?_, ?_⟩
  · have ht : (x, (0 : F)) ∈ H.target := heq ▸ H.map_source (hW_src hxzW)
    have hv : Tendsto (fun v : E => (v, (0 : F))) (𝓝 x) (𝓝 (x, 0)) :=
      tendsto_id.prod_mk_nhds tendsto_const_nhds
    filter_upwards [hv.eventually (H.open_target.eventually_mem ht)] with v hv'
    have h1 : (H.symm (v, 0)).1 = v := congrArg Prod.fst (H.right_inv hv')
    have h2 : G (H.symm (v, 0)) = 0 := congrArg Prod.snd (H.right_inv hv')
    exact (congrArg G (show (v, (H.symm (v, 0)).2) = H.symm (v, 0) from Prod.ext h1.symm rfl)).trans h2
  · filter_upwards [H.open_source.mem_nhds (hW_src hxzW)] with p hp
    intro hg
    have h : H p = (p.1, 0) := Prod.ext rfl hg
    exact congrArg Prod.snd ((H.left_inv hp).symm.trans (congrArg H.symm h))

/-- `C^∞` tubular retraction onto a compact Riemann surface embedded in Euclidean space. -/
theorem exists_tubular_retraction_smooth {N : Type}
    [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] [Nonempty N] :
    ∃ (K : ℕ) (ι : N → EuclideanSpace ℝ (Fin K))
      (V : Set (EuclideanSpace ℝ (Fin K))) (R : EuclideanSpace ℝ (Fin K) → N),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) ∞ ι ∧
      IsOpen V ∧
      (∀ z : N, ι z ∈ V) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) 𝓘(ℝ, ℂ) ∞ R V ∧
      (∀ z : N, R (ι z) = z) := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ N := isManifold_real_of_complex
  obtain ⟨K, ι, hι_smooth, hι_inj, hι_imm⟩ := exists_smooth_embedding (N := N)
  let E := EuclideanSpace ℝ (Fin K)
  have hι_cont : Continuous ι := hι_smooth.continuous
  have hmin : ∀ y : E, ∃ z : N, ∀ w : N, ‖y - ι z‖ ≤ ‖y - ι w‖ := fun y => by
    obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_const.sub hι_cont).norm.continuousOn
    exact ⟨z, fun w => hz (mem_univ w)⟩
  choose R hR using hmin
  have hR_idem : ∀ z : N, R (ι z) = z := fun z => by
    have hle := hR (ι z) z
    rw [sub_self, norm_zero] at hle
    have h0 : ‖ι z - ι (R (ι z))‖ = 0 := le_antisymm hle (norm_nonneg _)
    exact (hι_inj (sub_eq_zero.mp (norm_eq_zero.mp h0))).symm
  have hR_tendsto : ∀ z₀ : N, Tendsto R (𝓝 (ι z₀)) (𝓝 z₀) := by
    intro z₀
    rw [tendsto_nhds]
    intro U hUo hz₀U
    have hKc : IsCompact (ι '' Uᶜ) := hUo.isClosed_compl.isCompact.image hι_cont
    have hnot : ι z₀ ∉ ι '' Uᶜ := by
      rintro ⟨w, hw, hweq⟩
      exact hw (hι_inj hweq ▸ hz₀U)
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ w ∉ U, δ ≤ ‖ι z₀ - ι w‖ := by
      by_cases hUc : (ι '' Uᶜ).Nonempty
      · obtain ⟨q, hq, hqmin⟩ := hKc.exists_isMinOn hUc
          (continuous_const.sub continuous_id).norm.continuousOn
        have hpos : 0 < ‖ι z₀ - q‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hnot (h ▸ hq)))
        exact ⟨‖ι z₀ - q‖, hpos, fun w hw => hqmin ⟨w, hw, rfl⟩⟩
      · exact ⟨1, zero_lt_one, fun w hw => (hUc ⟨ι w, ⟨w, hw, rfl⟩⟩).elim⟩
    filter_upwards [Metric.ball_mem_nhds (ι z₀) (half_pos hδpos)] with y hy
    by_contra hnotU
    have h1 : ‖y - ι (R y)‖ ≤ ‖y - ι z₀‖ := hR y z₀
    have h2 : ‖y - ι z₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h3 : ‖ι z₀ - ι (R y)‖ < δ := by
      calc ‖ι z₀ - ι (R y)‖ = ‖(ι z₀ - y) + (y - ι (R y))‖ := by abel_nf
        _ ≤ ‖ι z₀ - y‖ + ‖y - ι (R y)‖ := norm_add_le _ _
        _ = ‖y - ι z₀‖ + ‖y - ι (R y)‖ := by rw [norm_sub_rev]
        _ < δ / 2 + δ / 2 := by linarith
        _ = δ := add_halves δ
    exact not_lt.mpr (hδ (R y) hnotU) h3
  have hR_local : ∀ z₀ : N, ∃ W : Set E, IsOpen W ∧ ι z₀ ∈ W ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ R W := by
    intro z₀
    let φ := chartAt ℂ z₀
    let w₀ : ℂ := φ z₀
    have hw₀ : w₀ ∈ φ.target := φ.map_source (mem_chart_source ℂ z₀)
    let ψ : ℂ → E := fun w => ι (φ.symm w)
    have hψ_smooth_on : ContDiffOn ℝ ∞ ψ φ.target := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target :=
        contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)
      have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ψ φ.target :=
        (hι_smooth.contMDiffOn (s := univ)).comp h1 (Set.mapsTo_univ _ _)
      exact contMDiffOn_iff_contDiffOn.mp h2
    have hψ_smooth : ContDiffAt ℝ ∞ ψ w₀ := hψ_smooth_on.contDiffAt (φ.open_target.mem_nhds hw₀)
    have hψ_w₀ : ψ w₀ = ι z₀ := congrArg ι (φ.left_inv (mem_chart_source ℂ z₀))
    have hψ_inj : Function.Injective (fderiv ℝ ψ w₀) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm w₀ :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
          (φ.open_target.mem_nhds hw₀)
      have h1' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w₀ :=
        h1.mdifferentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι (φ.symm w₀) :=
        hι_smooth.mdifferentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) (φ.symm w₀)
      have hcomp : fderiv ℝ ψ w₀ =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι (φ.symm w₀)).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w₀) := by
        rw [← mfderiv_eq_fderiv]
        exact mfderiv_comp w₀ h2 h1'
      have hsymm_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w₀) := by
        have hφ_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm w₀) := by
          have hs : φ.symm w₀ ∈ φ.source := φ.map_target hw₀
          exact ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := z₀)).mdifferentiableOn
            (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
            (φ.symm w₀) hs).mdifferentiableAt (φ.open_source.mem_nhds hs)
        have hid : (φ ∘ φ.symm) =ᶠ[𝓝 w₀] id := by
          filter_upwards [φ.open_target.mem_nhds hw₀] with y hy
          exact φ.right_inv hy
        have hleft : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ φ.symm) w₀ =
            ContinuousLinearMap.id ℝ ℂ := by
          rw [hid.mfderiv_eq, mfderiv_id]
          rfl
        intro a b hab
        have := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm w₀)) hab
        have hc : ∀ v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm w₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w₀ v) = v := fun v => by
          have h' := congrArg (fun f => f v) (mfderiv_comp w₀ hφ_diff h1')
          rw [hleft] at h'
          exact h'.symm
        simpa [hc] using this
      rw [hcomp]
      exact (hι_imm (φ.symm w₀)).comp hsymm_inj
    let e₁ : ℂ := 1
    let e₂ : ℂ := Complex.I
    let v₁ : ℂ → E := fun w => fderiv ℝ ψ w e₁
    let v₂ : ℂ → E := fun w => fderiv ℝ ψ w e₂
    have hv_smooth_on : ContDiffOn ℝ ∞ (fderiv ℝ ψ) φ.target := by
      have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ ψ φ.target) φ.target :=
        hψ_smooth_on.fderivWithin φ.open_target.uniqueDiffOn (m := ∞) (by simp)
      refine hfd.congr fun w hw => ?_
      exact (fderivWithin_of_isOpen φ.open_target hw).symm
    have hv₁_smooth_on : ContDiffOn ℝ ∞ v₁ φ.target :=
      (ContinuousLinearMap.apply ℝ E e₁).contDiff.contDiffOn.comp hv_smooth_on (fun _ _ => mem_univ _)
    have hv₂_smooth_on : ContDiffOn ℝ ∞ v₂ φ.target :=
      (ContinuousLinearMap.apply ℝ E e₂).contDiff.contDiffOn.comp hv_smooth_on (fun _ _ => mem_univ _)
    have hv₁_smooth : ContDiffAt ℝ ∞ v₁ w₀ := hv₁_smooth_on.contDiffAt (φ.open_target.mem_nhds hw₀)
    have hv₂_smooth : ContDiffAt ℝ ∞ v₂ w₀ := hv₂_smooth_on.contDiffAt (φ.open_target.mem_nhds hw₀)
    let toC : ℝ × ℝ →L[ℝ] ℂ :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (1 : ℂ)) +
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I)
    let G : E × ℂ → ℂ := fun p =>
      toC (@inner ℝ E _ (p.1 - ψ p.2) (v₁ p.2), @inner ℝ E _ (p.1 - ψ p.2) (v₂ p.2))
    let S_G : Set (E × ℂ) := Set.univ ×ˢ φ.target
    have hSG_open : IsOpen S_G := isOpen_univ.prod φ.open_target
    have hxz_SG : (ι z₀, w₀) ∈ S_G := ⟨mem_univ _, hw₀⟩
    have hG0 : G (ι z₀, w₀) = 0 := by
      simp [G, hψ_w₀, sub_self, inner_zero_left]
    have hG_smooth_on : ContDiffOn ℝ ∞ G S_G := by
      have hdiff : ContDiffOn ℝ ∞ (fun p : E × ℂ => p.1 - ψ p.2) S_G :=
        contDiffOn_fst.sub (hψ_smooth_on.comp contDiffOn_snd (fun _ h => h.2))
      have h1 : ContDiffOn ℝ ∞ (fun p : E × ℂ => @inner ℝ E _ (p.1 - ψ p.2) (v₁ p.2)) S_G :=
        hdiff.inner ℝ (hv₁_smooth_on.comp contDiffOn_snd (fun _ h => h.2))
      have h2 : ContDiffOn ℝ ∞ (fun p : E × ℂ => @inner ℝ E _ (p.1 - ψ p.2) (v₂ p.2)) S_G :=
        hdiff.inner ℝ (hv₂_smooth_on.comp contDiffOn_snd (fun _ h => h.2))
      exact toC.contDiff.contDiffOn.comp (h1.prod h2) (fun _ _ => mem_univ _)
    have hG_bij : Function.Bijective (fderiv ℝ (fun w => G (ι z₀, w)) w₀) := by
      have hdψ : HasFDerivAt (fun w => ι z₀ - ψ w) (-(fderiv ℝ ψ w₀)) w₀ := by
        simpa using (hasFDerivAt_const (ι z₀) w₀).sub
          (hψ_smooth.differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hd1 : HasFDerivAt v₁ (fderiv ℝ v₁ w₀) w₀ :=
        (hv₁_smooth.differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hd2 : HasFDerivAt v₂ (fderiv ℝ v₂ w₀) w₀ :=
        (hv₂_smooth.differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hi1 : HasFDerivAt (fun w => @inner ℝ E _ (ι z₀ - ψ w) (v₁ w))
          (innerSL ℝ (v₁ w₀) |>.comp (-(fderiv ℝ ψ w₀))) w₀ := by
        have h := hdψ.inner ℝ hd1
        convert h using 1
        ext u
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          innerSL_apply, fderivInnerCLM_apply, hψ_w₀, sub_self, inner_zero_left, zero_add]
        rw [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, real_inner_comm]
      have hi2 : HasFDerivAt (fun w => @inner ℝ E _ (ι z₀ - ψ w) (v₂ w))
          (innerSL ℝ (v₂ w₀) |>.comp (-(fderiv ℝ ψ w₀))) w₀ := by
        have h := hdψ.inner ℝ hd2
        convert h using 1
        ext u
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          innerSL_apply, fderivInnerCLM_apply, hψ_w₀, sub_self, inner_zero_left, zero_add]
        rw [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, real_inner_comm]
      have hG_fd : HasFDerivAt (fun w => G (ι z₀, w))
          (toC.comp ((innerSL ℝ (v₁ w₀) |>.comp (-(fderiv ℝ ψ w₀))).prod
            (innerSL ℝ (v₂ w₀) |>.comp (-(fderiv ℝ ψ w₀))))) w₀ :=
        toC.hasFDerivAt.comp w₀ (hi1.prod hi2)
      have hinj : Function.Injective (fderiv ℝ (fun w => G (ι z₀, w)) w₀) := by
        rw [hG_fd.fderiv]
        intro a b hab
        have hsub : (toC.comp ((innerSL ℝ (v₁ w₀) |>.comp (-(fderiv ℝ ψ w₀))).prod
            (innerSL ℝ (v₂ w₀) |>.comp (-(fderiv ℝ ψ w₀))))) (a - b) = 0 := by
          rw [map_sub, hab, sub_self]
        let d : ℂ := a - b
        change (toC.comp ((innerSL ℝ (v₁ w₀) |>.comp (-(fderiv ℝ ψ w₀))).prod
            (innerSL ℝ (v₂ w₀) |>.comp (-(fderiv ℝ ψ w₀))))) d = 0 at hsub
        have hre' : @inner ℝ E _ (fderiv ℝ ψ w₀ e₁) (fderiv ℝ ψ w₀ d) = 0 := by
          have := congrArg Complex.re hsub
          simpa [toC, v₁, Complex.real_smul, inner_neg_right, neg_eq_zero] using this
        have him' : @inner ℝ E _ (fderiv ℝ ψ w₀ e₂) (fderiv ℝ ψ w₀ d) = 0 := by
          have := congrArg Complex.im hsub
          simpa [toC, v₂, Complex.real_smul, inner_neg_right, neg_eq_zero] using this
        have hdecomp : d = d.re • e₁ + d.im • e₂ := by
          apply Complex.ext <;> simp [e₁, e₂]
        have hnorm : @inner ℝ E _ (fderiv ℝ ψ w₀ d) (fderiv ℝ ψ w₀ d) = 0 := by
          conv_lhs => arg 1; rw [hdecomp]
          rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
            hre', him']
          simp
        have hzero : fderiv ℝ ψ w₀ d = 0 := inner_self_eq_zero.mp hnorm
        exact sub_eq_zero.mp (hψ_inj (hzero.trans (map_zero _).symm))
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (rfl : Module.finrank ℝ ℂ = Module.finrank ℝ ℂ)).mp hinj⟩
    obtain ⟨U_t, t, hUt_open, hxUt, ht0, ht_smooth_on, -, ht_uniq⟩ :=
      implicit_disc_smooth G S_G (ι z₀) w₀ hSG_open hxz_SG hG0 hG_smooth_on hG_bij
    have hψ_evt : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℝ ψ w :=
      ((hψ_smooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).eventually (by simp)).mono
        fun w hw => hw.differentiableAt le_rfl
    have hR_eq : ∀ᶠ y in 𝓝 (ι z₀), R y = φ.symm (t y) := by
      have hφR : Tendsto (fun y => φ (R y)) (𝓝 (ι z₀)) (𝓝 w₀) :=
        ((φ.continuousAt (mem_chart_source ℂ z₀)).tendsto).comp (hR_tendsto z₀)
      have hpair : Tendsto (fun y => (y, φ (R y))) (𝓝 (ι z₀)) (𝓝 (ι z₀, w₀)) :=
        tendsto_id.prod_mk_nhds hφR
      filter_upwards [(hR_tendsto z₀) (φ.open_source.mem_nhds (mem_chart_source ℂ z₀)),
        hφR (φ.open_target.mem_nhds hw₀), hφR hψ_evt, hpair ht_uniq] with y hyS hyT hyD hyU
      have hmin_w : IsLocalMin (fun w : ℂ => ‖y - ψ w‖ ^ 2) (φ (R y)) := by
        filter_upwards [φ.open_target.mem_nhds hyT] with w hw
        have hle : ‖y - ι (R y)‖ ≤ ‖y - ι (φ.symm w)‖ := hR y (φ.symm w)
        have hl : ψ (φ (R y)) = ι (R y) := congrArg ι (φ.left_inv hyS)
        rw [hl]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hd_sq : HasFDerivAt (fun w : ℂ => ‖y - ψ w‖ ^ 2)
          ((2 : ℝ) • ((innerSL ℝ (y - ψ (φ (R y)))).comp (-(fderiv ℝ ψ (φ (R y))))))
          (φ (R y)) := by
        have hsub : HasFDerivAt (fun w : ℂ => y - ψ w) (-(fderiv ℝ ψ (φ (R y)))) (φ (R y)) := by
          simpa using (hasFDerivAt_const y (φ (R y))).sub hyD.hasFDerivAt
        have hnorm : HasFDerivAt (fun w : ℂ => @inner ℝ E _ (y - ψ w) (y - ψ w))
            ((2 : ℝ) • ((innerSL ℝ (y - ψ (φ (R y)))).comp (-(fderiv ℝ ψ (φ (R y))))))
            (φ (R y)) := by
          have := hsub.inner ℝ hsub
          convert this using 1
          ext u
          simp [inner_sub_left, real_inner_comm, two_smul]
        simpa [real_inner_self_eq_norm_sq] using hnorm
      have hfd0 : fderiv ℝ (fun w : ℂ => ‖y - ψ w‖ ^ 2) (φ (R y)) = 0 := hmin_w.fderiv_eq_zero
      rw [hd_sq.fderiv] at hfd0
      have hinner0 : ∀ u : ℂ, @inner ℝ E _ (y - ψ (φ (R y))) (fderiv ℝ ψ (φ (R y)) u) = 0 := fun u => by
        have hu := congrArg (fun L : ℂ →L[ℝ] ℝ => L u) hfd0
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.neg_apply, innerSL_apply, ContinuousLinearMap.zero_apply,
          smul_eq_mul, inner_neg_right, mul_neg, neg_eq_zero] at hu
        exact (mul_eq_zero.mp hu).resolve_left (by norm_num)
      have hGy : G (y, φ (R y)) = 0 := by
        simp [G, v₁, v₂, hinner0 e₁, hinner0 e₂]
      have htw : φ (R y) = t y := hyU hGy
      rw [← htw, φ.left_inv hyS]
    have hR_at : ∀ᶠ y in 𝓝 (ι z₀), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ R y := by
      have h1 : ∀ᶠ y in 𝓝 (ι z₀), y ∈ U_t := hUt_open.mem_nhds hxUt
      have h2 : ∀ᶠ y in 𝓝 (ι z₀), t y ∈ φ.target :=
        (ht_smooth_on.continuousOn.continuousAt (hUt_open.mem_nhds hxUt)).eventually
          (φ.open_target.mem_nhds (ht0 ▸ hw₀))
      have h3 : ∀ᶠ y in 𝓝 (ι z₀), R =ᶠ[𝓝 y] (fun y' => φ.symm (t y')) :=
        hR_eq.eventually_nhds
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
      have hty : ContDiffAt ℝ ∞ t y := ht_smooth_on.contDiffAt (hUt_open.mem_nhds hy1)
      have hφ_symm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (t y) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
          (φ.open_target.mem_nhds hy2)
      exact (hφ_symm.comp y hty.contMDiffAt).congr_of_eventuallyEq hy3
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp hR_at
    exact ⟨W, hW_open, hW_mem, fun y hy => (hW_sub hy).contMDiffWithinAt⟩
  choose W hW_open hW_mem hW_smooth using hR_local
  refine ⟨K, ι, ⋃ z : N, W z, R, hι_smooth, isOpen_iUnion hW_open,
    fun z => mem_iUnion.2 ⟨z, hW_mem z⟩, ?_, hR_idem⟩
  intro y hy
  obtain ⟨z, hz⟩ := mem_iUnion.1 hy
  exact ((hW_smooth z y hz).contMDiffAt ((hW_open z).mem_nhds hz)).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.GW.EquivariantLocalStageParts.BanachTrivFibre
end

import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open CategoryTheory TopologicalSpace Opposite Bundle Set Filter
open scoped Manifold ContDiff Topology TensorProduct BigOperators

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj

/-- Restrict the inverse function theorem partial homeomorphism to an open neighborhood
where the derivative remains invertible and the map is smooth. -/
private theorem smoothLocalInverse {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (f : X → Y) (a : X) (C : X ≃L[ℝ] Y)
    (hd : HasFDerivAt f (C : X →L[ℝ] Y) a)
    (hsm : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z)
    (U : Set X) (hU : U ∈ 𝓝 a) :
    ∃ e : PartialHomeomorph X Y, a ∈ e.source ∧ e.source ⊆ U ∧
      (⇑e = f) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hfa := hsm.self_of_nhds
  have hstrict : HasStrictFDerivAt f (C : X →L[ℝ] Y) a := by
    have h := hfa.hasStrictFDerivAt (by norm_num)
    rwa [hd.fderiv] at h
  let e := hstrict.toPartialHomeomorph f
  have he : ⇑e = f := hstrict.toPartialHomeomorph_coe
  have ha : a ∈ e.source := hstrict.mem_toPartialHomeomorph_source
  have hc : ContinuousAt (fderiv ℝ f) a := (hfa.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hi : ∀ᶠ z in 𝓝 a, Function.Injective (fderiv ℝ f z) :=
    hc.preimage_mem_nhds ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)).mem_nhds
      (show Function.Injective (fderiv ℝ f a) by rw [hd.fderiv]; exact C.injective))
  obtain ⟨W, hW, hWo, haW⟩ := mem_nhds_iff.mp (show
      {z | ContDiffAt ℝ ∞ f z ∧ Function.Injective (fderiv ℝ f z) ∧ z ∈ U} ∈ 𝓝 a from
    hsm.and (hi.and hU))
  let r := e.restrOpen W hWo
  have hr : r.source = e.source ∩ W := e.restrOpen_source W hWo
  refine ⟨r, by rw [hr]; exact ⟨ha, haW⟩, ?_, ?_, ?_⟩
  · intro z hz
    exact (hW (show z ∈ W from (hr ▸ hz).2)).2.2
  · exact he
  · intro y hy
    have hz : r.symm y ∈ r.source := r.map_target hy
    have hw : r.symm y ∈ W := (hr ▸ hz).2
    obtain ⟨hs, hi', _⟩ := hW hw
    have hdim : Module.finrank ℝ X = Module.finrank ℝ Y := C.toLinearEquiv.finrank_eq
    have hsurj : Function.Surjective (fderiv ℝ f (r.symm y)).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi'
    let D : X ≃L[ℝ] Y := (LinearEquiv.ofBijective (fderiv ℝ f (r.symm y)).toLinearMap
      ⟨hi', hsurj⟩).toContinuousLinearEquiv
    have hD : HasFDerivAt f (D : X →L[ℝ] Y) (r.symm y) :=
      (hs.differentiableAt (by norm_num)).hasFDerivAt
    have hh : ⇑r = f := he
    exact (r.contDiffAt_symm hy (hh ▸ hD) (hh ▸ hs)).contDiffWithinAt

/-- First-order optimality condition in a local chart: if `u ∈ U` minimizes `u' ↦ dist y (g u')`
on an open set `U ⊆ VFC.Rn n`, then `y - g u` is orthogonal to the image of `fderiv ℝ g u`. -/
private theorem inner_fderiv_eq_zero_of_isLocalMin {n N : ℕ}
    {g : VFC.Rn n → EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N)}
    {u : VFC.Rn n}
    (hg : DifferentiableAt ℝ g u)
    (hmin : IsLocalMin (fun u' => dist y (g u')) u)
    (w : VFC.Rn n) :
    inner (𝕜 := ℝ) (y - g u) (fderiv ℝ g u w) = 0 := by
  let γ : ℝ → VFC.Rn n := fun t => u + t • w
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ_cont : ContinuousAt γ 0 := by
    have : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact this.continuousAt
  have hγ_deriv : HasDerivAt γ w 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const w
    simpa [γ] using h1.const_add u
  have hgγ : HasDerivAt (fun t => g (γ t)) (fderiv ℝ g u w) 0 := by
    have hg' : HasFDerivAt g (fderiv ℝ g u) (γ 0) := hγ0.symm ▸ hg.hasFDerivAt
    exact hg'.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have hdiff : HasDerivAt (fun t => y - g (γ t)) (-(fderiv ℝ g u w)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) y).sub hgγ
  have hsq : HasDerivAt (fun t => inner (𝕜 := ℝ) (y - g (γ t)) (y - g (γ t)))
      (inner (𝕜 := ℝ) (y - g u) (-(fderiv ℝ g u w)) +
        inner (𝕜 := ℝ) (-(fderiv ℝ g u w)) (y - g u)) 0 := by
    simpa [hγ0] using hdiff.inner ℝ hdiff
  have hloc : IsLocalMin (fun t => inner (𝕜 := ℝ) (y - g (γ t)) (y - g (γ t))) 0 := by
    have h1 : ∀ᶠ u' in 𝓝 u, dist y (g u) ≤ dist y (g u') := hmin
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), dist y (g u) ≤ dist y (g (γ t)) :=
      hγ_cont.tendsto.eventually (by simpa [hγ0] using h1)
    filter_upwards [h2] with t ht
    have hnn : 0 ≤ dist y (g u) := dist_nonneg
    have hsq_le : dist y (g u) ^ 2 ≤ dist y (g (γ t)) ^ 2 :=
      pow_le_pow_left₀ hnn ht 2
    rw [hγ0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simpa [dist_eq_norm] using hsq_le
  have hzero := hloc.hasDerivAt_eq_zero hsq
  rw [real_inner_comm (-(fderiv ℝ g u w)) (y - g u), inner_neg_left] at hzero
  rw [real_inner_comm]
  linarith

/-- On a chart `e = chartAt (VFC.Rn n) x₀`, `fderiv ℝ (f ∘ e.symm) (e x₀)` equals `mfderiv f x₀`. -/
private theorem fderiv_chart_symm_eq_mfderiv
    {B : Type} [TopologicalSpace B] {n N : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {f : B → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (x₀ : B) :
    fderiv ℝ (f ∘ (chartAt (VFC.Rn n) x₀).symm) (chartAt (VFC.Rn n) x₀ x₀) =
      mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x₀ := by
  let e := chartAt (VFC.Rn n) x₀
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have hf_diff : MDifferentiableAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x₀ :=
    (hf x₀).mdifferentiableAt h1
  have hmf : mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x₀ =
      fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) x₀ f)
        (range 𝓘(ℝ, VFC.Rn n)) (extChartAt 𝓘(ℝ, VFC.Rn n) x₀ x₀) := by
    simp [mfderiv, hf_diff]
  rw [hmf, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- Smoothness of `f ∘ e.symm` on `e.target` for a chart `e = chartAt (VFC.Rn n) x₀`. -/
private theorem contDiffOn_comp_chart_symm
    {B : Type} [TopologicalSpace B] {n N : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {f : B → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (x₀ : B) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt (VFC.Rn n) x₀).symm) (chartAt (VFC.Rn n) x₀).target := by
  let e := chartAt (VFC.Rn n) x₀
  have hes : ContMDiffOn 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ e.symm e.target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, VFC.Rn n)) (x := x₀)
  have hcomp : ContMDiffOn 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      (f ∘ e.symm) e.target :=
    (hf.contMDiffOn (s := Set.univ)).comp hes (Set.mapsTo_univ _ _)
  exact contMDiffOn_iff_contDiffOn.mp hcomp

/-- Elementary tubular neighborhood and smooth nearest-point projection for a compact smooth
submanifold embedded in Euclidean space. -/
theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [Nonempty B]
      (n N : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (f : B → EuclideanSpace ℝ (Fin N)),
      ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f →
      Function.Injective f →
      (∀ x : B, Function.Injective
        (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x)) →
      ∃ (ε : ℝ) (proj : EuclideanSpace ℝ (Fin N) → B),
        0 < ε ∧
        (∀ x : B, proj (f x) = x) ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, VFC.Rn n) ∞ proj
          (Metric.thickening ε (Set.range f)) ∧
        (∀ y ∈ Metric.thickening ε (Set.range f), ∀ x : B,
          dist y (f (proj y)) ≤ dist y (f x)) ∧
        (∀ y ∈ Metric.thickening ε (Set.range f),
          ∀ v : TangentSpace 𝓘(ℝ, VFC.Rn n) (proj y),
            inner (𝕜 := ℝ) (y - f (proj y))
              (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f (proj y) v) = 0) := by
  intro B _ _ _ _ _ n N _ _ f hf_smooth hf_inj hf_imm
  have hf_cont : Continuous f := hf_smooth.continuous
  -- Step 1: Global nearest-point selector via compactness of B.
  have hex_min : ∀ y : EuclideanSpace ℝ (Fin N), ∃ x₀ : B, ∀ x : B, dist y (f x₀) ≤ dist y (f x) := by
    intro y
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_const.dist hf_cont).continuousOn
    exact ⟨x₀, fun x => hx₀ (mem_univ x)⟩
  let proj : EuclideanSpace ℝ (Fin N) → B := fun y => Classical.choose (hex_min y)
  have hproj_min : ∀ y : EuclideanSpace ℝ (Fin N), ∀ x : B,
      dist y (f (proj y)) ≤ dist y (f x) :=
    fun y => Classical.choose_spec (hex_min y)
  have hproj_left : ∀ x : B, proj (f x) = x := by
    intro x
    have hle : dist (f x) (f (proj (f x))) ≤ dist (f x) (f x) := hproj_min (f x) x
    rw [dist_self] at hle
    have h0 : dist (f x) (f (proj (f x))) = 0 := le_antisymm hle dist_nonneg
    exact hf_inj (dist_eq_zero.mp h0).symm
  -- Step 2: Orthogonality at every point y (since proj y is a global minimizer).
  have hproj_orth : ∀ (y : EuclideanSpace ℝ (Fin N))
      (v : TangentSpace 𝓘(ℝ, VFC.Rn n) (proj y)),
      inner (𝕜 := ℝ) (y - f (proj y))
        (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f (proj y) v) = 0 := by
    intro y v
    let x₀ := proj y
    let e := chartAt (VFC.Rn n) x₀
    let g := f ∘ e.symm
    have hu₀ : e x₀ ∈ e.target := e.map_source (mem_chart_source (VFC.Rn n) x₀)
    have hg_smooth : ContDiffAt ℝ ∞ g (e x₀) :=
      (contDiffOn_comp_chart_symm hf_smooth x₀).contDiffAt (e.open_target.mem_nhds hu₀)
    have hg_diff : DifferentiableAt ℝ g (e x₀) := hg_smooth.differentiableAt (by norm_num)
    have hmin : IsLocalMin (fun u' => dist y (g u')) (e x₀) := by
      filter_upwards [e.open_target.mem_nhds hu₀] with u' _
      have hgx : g (e x₀) = f x₀ := by
        simp [g, e.left_inv (mem_chart_source (VFC.Rn n) x₀)]
      rw [hgx]
      exact hproj_min y (e.symm u')
    have horth := inner_fderiv_eq_zero_of_isLocalMin hg_diff hmin v
    have hgx : g (e x₀) = f x₀ := by
      simp [g, e.left_inv (mem_chart_source (VFC.Rn n) x₀)]
    rw [hgx, fderiv_chart_symm_eq_mfderiv hf_smooth x₀] at horth
    exact horth
  -- Step 3: For each x₀ ∈ B, find r > 0 such that proj is C^∞ on Metric.ball (f x₀) r.
  have hlocal : ∀ x₀ : B, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball (f x₀) r,
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, VFC.Rn n) ∞ proj y := by
    intro x₀
    let e := chartAt (VFC.Rn n) x₀
    let u₀ : VFC.Rn n := e x₀
    have hx₀_src : x₀ ∈ e.source := mem_chart_source (VFC.Rn n) x₀
    have hu₀ : u₀ ∈ e.target := e.map_source hx₀_src
    let g : VFC.Rn n → EuclideanSpace ℝ (Fin N) := f ∘ e.symm
    have hgu₀ : g u₀ = f x₀ := by simp [g, u₀, e.left_inv hx₀_src]
    have hg_on : ContDiffOn ℝ ∞ g e.target := contDiffOn_comp_chart_symm hf_smooth x₀
    have hg_at : ∀ u ∈ e.target, ContDiffAt ℝ ∞ g u :=
      fun u hu => hg_on.contDiffAt (e.open_target.mem_nhds hu)
    let b : Fin n → VFC.Rn n := fun j => EuclideanSpace.single j (1 : ℝ)
    let F : EuclideanSpace ℝ (Fin N) × VFC.Rn n → (Fin n → ℝ) :=
      fun p j => inner (𝕜 := ℝ) (p.1 - g p.2) (fderiv ℝ g p.2 (b j))
    let Φ : EuclideanSpace ℝ (Fin N) × VFC.Rn n → EuclideanSpace ℝ (Fin N) × (Fin n → ℝ) :=
      fun p => (p.1, F p)
    let p₀ : EuclideanSpace ℝ (Fin N) × VFC.Rn n := (g u₀, u₀)
    -- Smoothness of Φ on a neighborhood of p₀.
    have hΦ_smooth : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ Φ p := by
      have hmem : (Set.univ ×ˢ e.target : Set (EuclideanSpace ℝ (Fin N) × VFC.Rn n)) ∈ 𝓝 p₀ :=
        (isOpen_univ.prod e.open_target).mem_nhds ⟨mem_univ _, hu₀⟩
      filter_upwards [hmem] with p hp
      have hg_p : ContDiffAt ℝ ∞ g p.2 := hg_at p.2 hp.2
      have hfst : ContDiffAt ℝ ∞ (Prod.fst : EuclideanSpace ℝ (Fin N) × VFC.Rn n → _) p :=
        contDiffAt_fst
      have hsnd : ContDiffAt ℝ ∞ (Prod.snd : EuclideanSpace ℝ (Fin N) × VFC.Rn n → _) p :=
        contDiffAt_snd
      have hF_p : ContDiffAt ℝ ∞ F p := by
        refine contDiffAt_pi.mpr fun j => ?_
        have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin N) × VFC.Rn n => q.1 - g q.2) p :=
          hfst.sub (hg_p.comp p hsnd)
        have hdf : ContDiffAt ℝ ∞ (fderiv ℝ g) p.2 :=
          hg_p.fderiv_right (m := ∞) (by simp)
        have h2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin N) × VFC.Rn n =>
            fderiv ℝ g q.2 (b j)) p :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (b j)).contDiff.contDiffAt.comp
            p.2 hdf).comp p hsnd
        exact h1.inner ℝ h2
      exact hfst.prod hF_p
    -- Explicit Fréchet derivative of Φ at p₀.
    let Dg₀ : VFC.Rn n →L[ℝ] EuclideanSpace ℝ (Fin N) := fderiv ℝ g u₀
    have hg₀_diff : HasFDerivAt g Dg₀ u₀ :=
      ((hg_at u₀ hu₀).differentiableAt (by norm_num)).hasFDerivAt
    let dFj : Fin n → (EuclideanSpace ℝ (Fin N) × VFC.Rn n →L[ℝ] ℝ) := fun j =>
      (innerSL ℝ (Dg₀ (b j))).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (VFC.Rn n) -
          Dg₀.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (VFC.Rn n)))
    let dF : EuclideanSpace ℝ (Fin N) × VFC.Rn n →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi dFj
    let L : EuclideanSpace ℝ (Fin N) × VFC.Rn n →L[ℝ]
        EuclideanSpace ℝ (Fin N) × (Fin n → ℝ) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (VFC.Rn n)).prod dF
    have hΦ_deriv : HasFDerivAt Φ L p₀ := by
      refine (hasFDerivAt_fst).prod ?_
      refine hasFDerivAt_pi.mpr fun j => ?_
      have h1a : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin N) × VFC.Rn n => q.1)
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (VFC.Rn n)) p₀ := hasFDerivAt_fst
      have h1b : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin N) × VFC.Rn n => g q.2)
          (Dg₀.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (VFC.Rn n))) p₀ :=
        HasFDerivAt.comp p₀ hg₀_diff (hasFDerivAt_snd (𝕜 := ℝ))
      have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin N) × VFC.Rn n => q.1 - g q.2)
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (VFC.Rn n) -
            Dg₀.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (VFC.Rn n))) p₀ :=
        h1a.sub h1b
      have hdf : ContDiffAt ℝ ∞ (fderiv ℝ g) u₀ :=
        (hg_at u₀ hu₀).fderiv_right (m := ∞) (by simp)
      have h2_diff : DifferentiableAt ℝ
          (fun q : EuclideanSpace ℝ (Fin N) × VFC.Rn n => fderiv ℝ g q.2 (b j)) p₀ :=
        (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (b j)).contDiff.contDiffAt.comp
          u₀ hdf).comp p₀ contDiffAt_snd).differentiableAt (by norm_num)
      have hinner := h1.inner ℝ h2_diff.hasFDerivAt
      convert hinner using 1
      apply ContinuousLinearMap.ext
      intro v
      simp only [dFj, p₀, Dg₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        innerSL_apply, fderivInnerCLM_apply, sub_self, inner_zero_left, zero_add]
      exact real_inner_comm _ _
    -- Show L is injective, hence a ContinuousLinearEquiv.
    have hL_inj : Function.Injective L := by
      intro v₁ v₂ hv
      have hsub : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      have h0 : v₁ - v₂ = 0 := by
        set v := v₁ - v₂
        have hv1 : v.1 = 0 := congr_arg Prod.fst hsub
        have hv2 : ∀ j : Fin n,
            inner (𝕜 := ℝ) (Dg₀ v.2) (Dg₀ (b j)) = 0 := by
          intro j
          have hj := congr_fun (congr_arg Prod.snd hsub) j
          simp only [L, dF, dFj, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            innerSL_apply, Prod.snd_zero, Pi.zero_apply, hv1, zero_sub, inner_neg_right,
            neg_eq_zero] at hj
          rwa [real_inner_comm]
        have hself : inner (𝕜 := ℝ) (Dg₀ v.2) (Dg₀ v.2) = 0 := by
          have hv2_eq : v.2 = ∑ j : Fin n, v.2 j • b j := by
            have h := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v.2).symm
            simpa [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
          nth_rw 2 [hv2_eq]
          rw [map_sum, inner_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul, inner_smul_right, hv2 j, mul_zero]
        have hDg0 : Dg₀ v.2 = 0 := inner_self_eq_zero.mp hself
        have hDg_inj : Function.Injective Dg₀ := by
          change Function.Injective (fderiv ℝ (f ∘ e.symm) (e x₀))
          rw [fderiv_chart_symm_eq_mfderiv hf_smooth x₀]
          exact hf_imm x₀
        have hv2_zero : v.2 = 0 := hDg_inj (by rwa [map_zero])
        exact Prod.ext hv1 hv2_zero
      exact sub_eq_zero.mp h0
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N) × VFC.Rn n) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin N) × (Fin n → ℝ)) := by
      simp [Module.finrank_prod, VFC.Rn]
    have hL_surj : Function.Surjective L.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL_inj
    let C : (EuclideanSpace ℝ (Fin N) × VFC.Rn n) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin N) × (Fin n → ℝ)) :=
      (LinearEquiv.ofBijective L.toLinearMap ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
    have hΦ_C : HasFDerivAt Φ (C : _ →L[ℝ] _) p₀ := hΦ_deriv
    -- Apply the smooth inverse function theorem.
    obtain ⟨H, hp₀_src, hH_sub, hH_coe, hH_smooth⟩ :=
      smoothLocalInverse Φ p₀ C hΦ_C hΦ_smooth (Set.univ ×ˢ e.target)
        ((isOpen_univ.prod e.open_target).mem_nhds ⟨mem_univ _, hu₀⟩)
    -- Extract product neighborhood V₁ ×ˢ W ⊆ H.source and V₂ with V₂ × {0} ⊆ H.target.
    obtain ⟨V₁, W, hV₁_open, hW_open, hgu₀_V₁, hu₀_W, hVW_sub⟩ :=
      isOpen_prod_iff.mp H.open_source (g u₀) u₀ hp₀_src
    have hp₀_tgt : (g u₀, (0 : Fin n → ℝ)) ∈ H.target := by
      have h1 := H.map_source hp₀_src
      have h2 : H p₀ = (g u₀, (0 : Fin n → ℝ)) := by
        rw [hH_coe]
        ext
        · rfl
        · simp [Φ, F, p₀]
      rwa [h2] at h1
    have hV_mem : (V₁ ∩ {y : EuclideanSpace ℝ (Fin N) | (y, (0 : Fin n → ℝ)) ∈ H.target}) ∈
        𝓝 (f x₀) := by
      rw [← hgu₀]
      refine Filter.inter_mem (hV₁_open.mem_nhds hgu₀_V₁) ?_
      exact ((continuous_id.prod_mk continuous_const).continuousAt.preimage_mem_nhds
        (H.open_target.mem_nhds hp₀_tgt))
    -- Closedness of f '' (B \ e.symm '' W) gives separation radius.
    have hW_sub_tgt : W ⊆ e.target := fun u hu =>
      (hH_sub (hVW_sub (show (g u₀, u) ∈ V₁ ×ˢ W from ⟨hgu₀_V₁, hu⟩))).2
    have hK_open : IsOpen (e.symm '' W) := by
      have hpre : e.symm '' W = e.source ∩ e ⁻¹' W := by
        ext x
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨e.map_target (hW_sub_tgt hu), by
            simp only [Set.mem_preimage, e.right_inv (hW_sub_tgt hu)]
            exact hu⟩
        · rintro ⟨hx, hux⟩
          exact ⟨e x, hux, e.left_inv hx⟩
      rw [hpre]
      exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source hW_open
    have hC_closed : IsClosed (f '' (e.symm '' W)ᶜ) :=
      ((hK_open.isClosed_compl.isCompact).image hf_cont).isClosed
    have hfx₀_not_mem : f x₀ ∉ f '' (e.symm '' W)ᶜ := by
      rintro ⟨x, hx, hfx⟩
      have hxeq : x = x₀ := hf_inj hfx
      subst hxeq
      exact hx ⟨u₀, hu₀_W, e.left_inv hx₀_src⟩
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hV_mem
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
      Metric.mem_nhds_iff.mp (hC_closed.isOpen_compl.mem_nhds hfx₀_not_mem)
    let r := min r₁ (r₂ / 2)
    have hr_pos : 0 < r := lt_min hr₁_pos (half_pos hr₂_pos)
    refine ⟨r, hr_pos, ?_⟩
    -- On Metric.ball (f x₀) r, proj agrees with y ↦ e.symm ((H.symm (y, 0)).2).
    have hproj_eq : ∀ y ∈ Metric.ball (f x₀) r,
        proj y = e.symm ((H.symm (y, (0 : Fin n → ℝ))).2) := by
      intro y hy
      have hy_r₁ : y ∈ Metric.ball (f x₀) r₁ :=
        Metric.ball_subset_ball (min_le_left _ _) hy
      have hy_V : y ∈ V₁ ∧ (y, (0 : Fin n → ℝ)) ∈ H.target := hr₁_sub hy_r₁
      have hy_r₂ : dist y (f x₀) < r₂ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
      have hdist_x : dist (f (proj y)) (f x₀) < r₂ := by
        calc dist (f (proj y)) (f x₀)
            ≤ dist (f (proj y)) y + dist y (f x₀) := dist_triangle _ _ _
          _ = dist y (f (proj y)) + dist y (f x₀) := by rw [dist_comm (f (proj y)) y]
          _ ≤ dist y (f x₀) + dist y (f x₀) := add_le_add_right (hproj_min y x₀) _
          _ < r₂ / 2 + r₂ / 2 := add_lt_add hy_r₂ hy_r₂
          _ = r₂ := add_halves r₂
      have hproj_in_K : proj y ∈ e.symm '' W := by
        by_contra hnot
        exact hr₂_sub (Metric.mem_ball.mpr hdist_x) ⟨proj y, hnot, rfl⟩
      obtain ⟨u, huW, hu_eq⟩ := hproj_in_K
      have hu_tgt : u ∈ e.target := hW_sub_tgt huW
      have hgu : g u = f (proj y) := by simp [g, hu_eq]
      have hF_zero : F (y, u) = 0 := by
        ext j
        have hg_diff : DifferentiableAt ℝ g u := (hg_at u hu_tgt).differentiableAt (by norm_num)
        have hmin_u : IsLocalMin (fun u' => dist y (g u')) u := by
          filter_upwards [e.open_target.mem_nhds hu_tgt] with u' _
          rw [hgu]
          exact hproj_min y (e.symm u')
        exact inner_fderiv_eq_zero_of_isLocalMin hg_diff hmin_u (b j)
      have hyu_src : (y, u) ∈ H.source := hVW_sub ⟨hy_V.1, huW⟩
      have hHyu : H (y, u) = (y, (0 : Fin n → ℝ)) := by
        rw [hH_coe]
        exact Prod.ext rfl hF_zero
      have hinv := H.left_inv hyu_src
      rw [hHyu] at hinv
      have hu_val : (H.symm (y, (0 : Fin n → ℝ))).2 = u := congr_arg Prod.snd hinv
      rw [hu_val, hu_eq]
    intro y hy
    have hy_r₁ : y ∈ Metric.ball (f x₀) r₁ :=
      Metric.ball_subset_ball (min_le_left _ _) hy
    have hy_V : y ∈ V₁ ∧ (y, (0 : Fin n → ℝ)) ∈ H.target := hr₁_sub hy_r₁
    have hψ_smooth : ContDiffAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin N) => (H.symm (z, (0 : Fin n → ℝ))).2) y := by
      have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin N) => (z, (0 : Fin n → ℝ))) y :=
        contDiffAt_id.prod contDiffAt_const
      have h2 : ContDiffAt ℝ ∞ H.symm (y, (0 : Fin n → ℝ)) :=
        hH_smooth.contDiffAt (H.open_target.mem_nhds hy_V.2)
      exact contDiffAt_snd.comp y (h2.comp y h1)
    have hψ_tgt : (H.symm (y, (0 : Fin n → ℝ))).2 ∈ e.target := by
      have hsrc := H.map_target hy_V.2
      exact (hH_sub hsrc).2
    have hes_at : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ e.symm
        ((H.symm (y, (0 : Fin n → ℝ))).2) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, VFC.Rn n)) (x := x₀)).contMDiffAt
        (e.open_target.mem_nhds hψ_tgt)
    have hcomp_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, VFC.Rn n) ∞
        (fun z => e.symm ((H.symm (z, (0 : Fin n → ℝ))).2)) y :=
      hes_at.comp y hψ_smooth.contMDiffAt
    exact hcomp_at.congr_of_eventuallyEq (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact hproj_eq z hz)
  -- Step 4: Compactness of Set.range f gives a uniform thickening radius ε > 0.
  choose rad hrad_pos hrad_smooth using hlocal
  have hcov : Set.range f ⊆ ⋃ x₀ : B, Metric.ball (f x₀) (rad x₀ / 2) := by
    rintro _ ⟨x₀, rfl⟩
    exact mem_iUnion.mpr ⟨x₀, Metric.mem_ball_self (half_pos (hrad_pos x₀))⟩
  obtain ⟨s, hs_cov⟩ := (isCompact_range hf_cont).elim_finite_subcover
    (fun x₀ => Metric.ball (f x₀) (rad x₀ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty B›
    have hmem := hs_cov (mem_range_self x₀)
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨x₁, hx₁, _⟩ := hmem
    exact ⟨x₁, hx₁⟩
  let ε : ℝ := s.inf' hs_ne (fun x₀ => rad x₀ / 2)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro x₀ _
    exact half_pos (hrad_pos x₀)
  refine ⟨ε, proj, hε_pos, hproj_left, ?_, fun y _ x => hproj_min y x, fun y _ v => hproj_orth y v⟩
  intro y hy
  rw [Metric.mem_thickening_iff] at hy
  obtain ⟨z, hz_range, hyz⟩ := hy
  have hz_cov := hs_cov hz_range
  simp only [mem_iUnion, exists_prop] at hz_cov
  obtain ⟨x₀, hx₀_s, hzx₀⟩ := hz_cov
  have hε_le : ε ≤ rad x₀ / 2 := Finset.inf'_le (fun x => rad x / 2) hx₀_s
  have hy_ball : y ∈ Metric.ball (f x₀) (rad x₀) := by
    rw [Metric.mem_ball]
    calc dist y (f x₀)
        ≤ dist y z + dist z (f x₀) := dist_triangle _ _ _
      _ < ε + rad x₀ / 2 := add_lt_add hyz (Metric.mem_ball.mp hzx₀)
      _ ≤ rad x₀ / 2 + rad x₀ / 2 := add_le_add_right hε_le _
      _ = rad x₀ := add_halves (rad x₀)
  exact (hrad_smooth x₀ y hy_ball).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj

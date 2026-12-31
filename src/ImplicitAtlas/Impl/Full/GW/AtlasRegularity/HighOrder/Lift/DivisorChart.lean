import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.VarySmooth

/-!
# Codimension-two divisor chart transversality helpers

Helper lemmas relating the local codimension-two defining equations `(c_D, p_D)` of an incidence
divisor `d.D` to `d.D.tangent` and `normalDerivative`, chart-transition surjectivity on the
normalization `a.domain.curve.N`, and closedness of the preimage of `specialPoints`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open Set Filter Metric

variable {g n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M_symp : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M_symp} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- `mfderiv (chartAt ℂ z₀).symm w` is surjective for `w ∈ (chartAt ℂ z₀).target`. -/
theorem surjective_mfderiv_chart_symm {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ, ℂ) 1 N] (z₀ : N) {w : ℂ} (hw : w ∈ (chartAt ℂ z₀).target) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w) := by
  set ψ := chartAt ℂ z₀
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w :=
    (contMDiffOn_chart_symm.mdifferentiableOn le_rfl).mdifferentiableAt (ψ.open_target.mem_nhds hw)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (ψ.symm w) :=
    (contMDiffOn_chart.mdifferentiableOn le_rfl).mdifferentiableAt
      (ψ.open_source.mem_nhds (ψ.map_target hw))
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (ψ.symm w)
    (by rwa [ψ.right_inv hw]) h2
  have hev : (ψ.symm ∘ ψ) =ᶠ[𝓝 (ψ.symm w)] id :=
    Filter.eventually_of_mem (ψ.open_source.mem_nhds (ψ.map_target hw)) fun x hx => ψ.left_inv hx
  have hid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ.symm ∘ ψ) (ψ.symm w) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (ψ.symm w)) := by
    rw [hev.mfderiv_eq, mfderiv_id]
  rw [hid, ψ.right_inv hw] at hcomp
  intro v
  refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (ψ.symm w) v, ?_⟩
  exact DFunLike.congr_fun hcomp.symm v

/-- `mfderiv (chartAt ℂ z₀) z` is surjective for `z ∈ (chartAt ℂ z₀).source`. -/
theorem surjective_mfderiv_chart {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ, ℂ) 1 N] (z₀ : N) {z : N} (hz : z ∈ (chartAt ℂ z₀).source) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z) := by
  set ψ := chartAt ℂ z₀
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z :=
    (contMDiffOn_chart.mdifferentiableOn le_rfl).mdifferentiableAt (ψ.open_source.mem_nhds hz)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ z) :=
    (contMDiffOn_chart_symm.mdifferentiableOn le_rfl).mdifferentiableAt
      (ψ.open_target.mem_nhds (ψ.map_source hz))
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (ψ z)
    (by simpa [ψ.left_inv hz] using h1) h2
  have hev : (ψ ∘ ψ.symm) =ᶠ[𝓝 (ψ z)] id :=
    Filter.eventually_of_mem (ψ.open_target.mem_nhds (ψ.map_source hz)) fun w hw => ψ.right_inv hw
  have hid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ ψ.symm) (ψ z) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (ψ z)) := by
    rw [hev.mfderiv_eq, mfderiv_id]
  rw [hid, ψ.left_inv hz] at hcomp
  intro v
  refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ z) v, ?_⟩
  exact DFunLike.congr_fun hcomp.symm v

/-- In a codimension-two interior chart `(c_D, p_D)` for `d.D`, the kernel of `p_D ∘ d c_D` at any
interior intersection point `y ∈ c_D.source ∩ d.D.carrier` is contained in `d.D.tangent y`. -/
theorem ker_subset_tangent_of_codimTwoChart
    (d : ThickeningDatum g n atlas J)
    {c_D : PartialHomeomorph X E}
    (hc_D : letI := J.ac.manifold; c_D ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {p_D : E →L[ℝ] ℝ × ℝ}
    (hcar : ∀ y ∈ c_D.source, (y ∈ d.D.carrier ↔ p_D (c_D y) = 0) ∧ y ∉ d.D.bdry)
    {y : X} (hy_src : y ∈ c_D.source) (hy_car : y ∈ d.D.carrier) :
    LinearMap.ker (p_D.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D y)).toLinearMap ≤ d.D.tangent y := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by simp)
  intro v hv
  obtain ⟨c_y, hc_y, hy_src_y, p_y, _, _, htang_y, hcases_y⟩ := d.D.localModel y hy_car
  have hy_nbdry : y ∉ d.D.bdry := (hcar y hy_src).2
  have hcar_y : ∀ z ∈ c_y.source, (z ∈ d.D.carrier ↔ p_y (c_y z) = 0) ∧ z ∉ d.D.bdry := by
    rcases hcases_y with ⟨_, h⟩ | ⟨hb, _⟩
    · exact h
    · exact (hy_nbdry hb).elim
  rw [htang_y]
  show p_y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_y y v) = 0
  set w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D y v
  have hpw : p_D w = 0 := hv
  have hp0 : p_D (c_D y) = 0 := (hcar y hy_src).1.1 hy_car
  set γ : ℝ → X := fun s => c_D.symm (c_D y + s • w)
  have hγ0 : γ 0 = y := by
    simp only [γ, zero_smul, add_zero]
    exact c_D.left_inv hy_src
  have hline : HasFDerivAt (fun s : ℝ => c_D y + s • w)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) 0 := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const w).const_add (c_D y)
    simpa using h1
  have hc_D_mdiff : MDifferentiableOn 𝓘(ℝ, E) 𝓘(ℝ, E) c_D c_D.source :=
    (contMDiffOn_of_mem_maximalAtlas hc_D).mdifferentiableOn (by simp)
  have hc_D_symm_mdiff : MDifferentiableOn 𝓘(ℝ, E) 𝓘(ℝ, E) c_D.symm c_D.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc_D).mdifferentiableOn (by simp)
  have hc_y_mdiff : MDifferentiableOn 𝓘(ℝ, E) 𝓘(ℝ, E) c_y c_y.source :=
    (contMDiffOn_of_mem_maximalAtlas hc_y).mdifferentiableOn (by simp)
  have hγ_mdiff : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D.symm (c_D y)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w)) := by
    have hsymm_at : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c_D.symm (c_D y + (0 : ℝ) • w)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D.symm (c_D y)) := by
      have h0 : c_D y + (0 : ℝ) • w = c_D y := by simp
      rw [h0]
      exact (hc_D_symm_mdiff.mdifferentiableAt
        (c_D.open_target.mem_nhds (c_D.map_source hy_src))).hasMFDerivAt
    exact hsymm_at.comp 0 hline.hasMFDerivAt
  have hsymm_apply : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D.symm (c_D y) w = v := by
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y
      (hc_D_symm_mdiff.mdifferentiableAt (c_D.open_target.mem_nhds (c_D.map_source hy_src)))
      (hc_D_mdiff.mdifferentiableAt (c_D.open_source.mem_nhds hy_src))
    have hev : (c_D.symm ∘ c_D) =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem (c_D.open_source.mem_nhds hy_src) fun z hz => c_D.left_inv hz
    have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c_D.symm ∘ c_D) y =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) y) := by
      rw [hev.mfderiv_eq, mfderiv_id]
    rw [hid] at hcomp
    have := DFunLike.congr_fun hcomp.symm v
    simpa [w] using this
  have hcomp_deriv : HasFDerivAt (fun s : ℝ => p_y (c_y (γ s)))
      (p_y.comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_y y).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D.symm (c_D y)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w)))) 0 := by
    have hcy_at : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c_y (γ 0)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_y (γ 0)) :=
      (hc_y_mdiff.mdifferentiableAt (c_y.open_source.mem_nhds (hγ0 ▸ hy_src_y))).hasMFDerivAt
    have h1 := (p_y.hasFDerivAt.hasMFDerivAt.comp (γ 0) hcy_at).comp 0 hγ_mdiff
    rw [hγ0] at h1
    exact h1.hasFDerivAt
  have hzero : (fun s : ℝ => p_y (c_y (γ s))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ × ℝ) := by
    have hcont_line : ContinuousAt (fun s : ℝ => c_D y + s • w) 0 := hline.continuousAt
    have hmem_tgt : ∀ᶠ s in 𝓝 (0 : ℝ), c_D y + s • w ∈ c_D.target :=
      hcont_line.eventually (c_D.open_target.mem_nhds (by simp [c_D.map_source hy_src]))
    have hmem_cy : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ c_y.source :=
      hγ_mdiff.continuousAt.eventually (c_y.open_source.mem_nhds (hγ0 ▸ hy_src_y))
    filter_upwards [hmem_tgt, hmem_cy] with s hs_tgt hs_cy
    have hγ_src : γ s ∈ c_D.source := c_D.map_target hs_tgt
    have hγ_car : γ s ∈ d.D.carrier := by
      rw [(hcar (γ s) hγ_src).1]
      simp only [γ, c_D.right_inv hs_tgt, map_add, _root_.map_smul, hp0, hpw, smul_zero, add_zero]
    exact (hcar_y (γ s) hs_cy).1.1 hγ_car
  have hfderiv0 : fderiv ℝ (fun s : ℝ => p_y (c_y (γ s))) 0 = 0 := by
    rw [hzero.fderiv_eq, fderiv_const]
    rfl
  have hval := DFunLike.congr_fun (hcomp_deriv.fderiv.symm.trans hfderiv0) (1 : ℝ)
  change p_y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_y y
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D.symm (c_D y) ((1 : ℝ) • w))) = 0 at hval
  rw [one_smul, hsymm_apply] at hval
  exact hval

/-- Surjectivity of the chart normal derivative implies surjectivity of `normalDerivative`. -/
theorem surjective_normalDerivative_of_chart
    (d : ThickeningDatum g n atlas J)
    {c_D : PartialHomeomorph X E}
    (hc_D : letI := J.ac.manifold; c_D ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {p_D : E →L[ℝ] ℝ × ℝ}
    (hcar : ∀ y ∈ c_D.source, (y ∈ d.D.carrier ↔ p_D (c_D y) = 0) ∧ y ∉ d.D.bdry)
    {u : a.domain.curve.C → X} {z : a.domain.curve.N}
    (hnspec : a.domain.curve.ν z ∉ specialPoints a.domain)
    (hu_src : u (a.domain.curve.ν z) ∈ c_D.source)
    (hu_car : u (a.domain.curve.ν z) ∈ d.D.carrier)
    (hu_mdiff : letI := J.ac.manifold
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ a.domain.curve.ν) z)
    (hsurj : Function.Surjective
      (fderiv ℝ (fun w : ℂ => p_D (c_D (u (a.domain.curve.ν ((chartAt ℂ z).symm w)))))
        (chartAt ℂ z z))) :
    Function.Surjective (normalDerivative d.D a.domain u (a.domain.curve.ν z)) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (by simp)
  rw [normalDerivative_surjective_iff]
  set y := u (a.domain.curve.ν z)
  have hker := ker_subset_tangent_of_codimTwoChart d hc_D hcar hu_src hu_car
  apply top_unique
  refine le_trans ?_ (sup_le_sup_left hker _)
  intro v _
  obtain ⟨dw, hdw⟩ := hsurj (p_D (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D y v))
  have hc_D_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c_D y :=
    ((contMDiffOn_of_mem_maximalAtlas hc_D).mdifferentiableOn (by simp)).mdifferentiableAt
      (c_D.open_source.mem_nhds hu_src)
  have hψ_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z).symm (chartAt ℂ z z) :=
    (contMDiffOn_chart_symm.mdifferentiableOn le_rfl).mdifferentiableAt
      ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z))
  have hψ_inv : (chartAt ℂ z).symm (chartAt ℂ z z) = z :=
    (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  have hcomp_m : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ)
      (fun w : ℂ => p_D (c_D (u (a.domain.curve.ν ((chartAt ℂ z).symm w))))) (chartAt ℂ z z)
      (p_D.comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D y).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ a.domain.curve.ν) z).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z).symm (chartAt ℂ z z))))) := by
    have h1 := p_D.hasFDerivAt.hasMFDerivAt.comp y hc_D_at.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ((⇑p_D ∘ ↑c_D) ∘ (u ∘ a.domain.curve.ν))
        ((chartAt ℂ z).symm (chartAt ℂ z z))
        ((p_D.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D y)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ a.domain.curve.ν) z)) := by
      rw [hψ_inv]
      exact h1.comp z hu_mdiff.hasMFDerivAt
    simpa only [Function.comp_def] using h2.comp (chartAt ℂ z z) hψ_at.hasMFDerivAt
  rw [hcomp_m.hasFDerivAt.fderiv] at hdw
  set dz : TangentSpace 𝓘(ℝ, ℂ) z :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z).symm (chartAt ℂ z z) dw
  set wvec : TangentSpace 𝓘(ℝ, E) y := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ a.domain.curve.ν) z dz
  have hw_mem : wvec ∈ LinearMap.range (curveDerivative a.domain u (a.domain.curve.ν z)) := by
    have hb : branchAt a.domain (a.domain.curve.ν z) = z :=
      branchAt_unique a.domain (a.domain.curve.ν z) hnspec z rfl
    refine ⟨hb.symm ▸ dz, ?_⟩
    unfold curveDerivative
    generalize branchAt a.domain (a.domain.curve.ν z) = b at hb ⊢
    subst hb
    rfl
  have hsub_mem : v - wvec ∈
      LinearMap.ker (p_D.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D y)).toLinearMap := by
    show p_D (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_D y (v - wvec)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    exact hdw.symm
  have hadd : v = wvec + (v - wvec) := by abel
  rw [hadd]
  exact Submodule.add_mem_sup hw_mem hsub_mem

/-- The preimage of `specialPoints C` in the normalization `C.curve.N` is closed. -/
theorem isClosed_preimage_specialPoints (C : MarkedCurve g n) :
    IsClosed (C.curve.ν ⁻¹' specialPoints C) := by
  have hfin_nodes : (C.curve.ν ⁻¹' C.curve.nodes).Finite := by
    have hfib : ∀ y ∈ C.curve.nodes, (C.curve.ν ⁻¹' {y}).Finite := by
      intro y hy
      obtain ⟨b₁, b₂, hne, hb₁, hb₂⟩ := hy
      exact ((Set.finite_singleton b₂).insert b₁).subset fun z hz => by
        have hz' : C.curve.ν z = y := hz
        rcases C.curve.fibre_le_two b₁ b₂ z (hb₁.trans hb₂.symm) (hb₁.trans hz'.symm) with
          h | h | h
        · exact (hne h).elim
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    exact C.curve.nodes_finite.preimage' hfib
  have hfin_marks : (C.curve.ν ⁻¹' Set.range C.mark).Finite := by
    have hfib : ∀ y ∈ Set.range C.mark, (C.curve.ν ⁻¹' {y}).Finite := by
      rintro y ⟨k, rfl⟩
      have hnot : C.mark k ∉ C.curve.nodes := C.mark_not_mem_nodes k
      exact (Set.finite_singleton (branchAt C (C.mark k))).subset fun z hz => by
        by_contra hne
        exact hnot ⟨z, branchAt C (C.mark k), hne, hz, branchAt_spec C (C.mark k)⟩
    exact (Set.finite_range C.mark).preimage' hfib
  have hfin : (C.curve.ν ⁻¹' specialPoints C).Finite := by
    rw [specialPoints, Set.preimage_union]
    exact hfin_nodes.union hfin_marks
  exact hfin.isClosed

/-- Transport surjectivity of a chart derivative from `chartAt ℂ z₀` to `chartAt ℂ z`. -/
theorem surjective_fderiv_chartAt_of_chartAt
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ, ℂ) ∞ N]
    {z₀ z : N} {f : N → ℝ × ℝ}
    (hz_src : z ∈ (chartAt ℂ z₀).source)
    (hf_diff : DifferentiableAt ℝ (fun w : ℂ => f ((chartAt ℂ z₀).symm w)) (chartAt ℂ z₀ z))
    (hsurj : Function.Surjective
      (fderiv ℝ (fun w : ℂ => f ((chartAt ℂ z₀).symm w)) (chartAt ℂ z₀ z))) :
    Function.Surjective
      (fderiv ℝ (fun w : ℂ => f ((chartAt ℂ z).symm w)) (chartAt ℂ z z)) := by
  letI : IsManifold 𝓘(ℝ, ℂ) 1 N := IsManifold.of_le (n := ∞) (by simp)
  set ψ := chartAt ℂ z₀
  set ψt := chartAt ℂ z
  set tr : ℂ → ℂ := fun w => ψ (ψt.symm w)
  have htr_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) tr (ψt z) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψt.symm (ψt z) :=
      (contMDiffOn_chart_symm.mdifferentiableOn le_rfl).mdifferentiableAt
        (ψt.open_target.mem_nhds (mem_chart_target ℂ z))
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (ψt.symm (ψt z)) := by
      rw [ψt.left_inv (mem_chart_source ℂ z)]
      exact (contMDiffOn_chart.mdifferentiableOn le_rfl).mdifferentiableAt
        (ψ.open_source.mem_nhds hz_src)
    exact h2.comp _ h1
  have htr_surj : Function.Surjective (fderiv ℝ tr (ψt z)) := by
    have h1 := surjective_mfderiv_chart_symm z (mem_chart_target ℂ z)
    have h2 := surjective_mfderiv_chart z₀ hz_src
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (ψt z)
      (by
        rw [ψt.left_inv (mem_chart_source ℂ z)]
        exact (contMDiffOn_chart.mdifferentiableOn le_rfl).mdifferentiableAt
          (ψ.open_source.mem_nhds hz_src))
      ((contMDiffOn_chart_symm.mdifferentiableOn le_rfl).mdifferentiableAt
        (ψt.open_target.mem_nhds (mem_chart_target ℂ z)))
    rw [← mfderiv_eq_fderiv]
    change Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ ψt.symm) (ψt z))
    rw [hcomp, ψt.left_inv (mem_chart_source ℂ z)]
    exact h2.comp h1
  have htr0 : tr (ψt z) = ψ z := by
    simp only [tr, ψt.left_inv (mem_chart_source ℂ z)]
  have hev : (fun w : ℂ => f (ψt.symm w)) =ᶠ[𝓝 (ψt z)] (fun w : ℂ => f (ψ.symm (tr w))) := by
    have hmem : ∀ᶠ w in 𝓝 (ψt z), ψt.symm w ∈ ψ.source :=
      (ψt.continuousAt_symm (mem_chart_target ℂ z)).eventually
        (ψ.open_source.mem_nhds (by rw [ψt.left_inv (mem_chart_source ℂ z)]; exact hz_src))
    filter_upwards [hmem] with w hw
    simp only [tr, ψ.left_inv hw]
  rw [hev.fderiv_eq]
  have hf_diff' : DifferentiableAt ℝ (fun w : ℂ => f (ψ.symm w)) (tr (ψt z)) := by
    rwa [htr0]
  have hchain := (hf_diff'.hasFDerivAt.comp (ψt z) htr_at.differentiableAt.hasFDerivAt).fderiv
  rw [show (fun w => f (ψ.symm (tr w))) = (fun w => f (ψ.symm w)) ∘ tr from rfl, hchain, htr0]
  exact hsurj.comp htr_surj

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

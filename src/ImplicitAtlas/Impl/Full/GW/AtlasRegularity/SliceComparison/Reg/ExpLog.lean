import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts

/-!
# Local Logarithm of `Coordinates.exp` (`ExpLog`)

Given a `Coordinates M` structure, `local_log_exp` constructs a smooth local inverse `L x y` of
`c.exp x` near `(x₀, 0)` on an open neighborhood `U` of `x₀`, with local uniqueness for small
tangent vectors.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- The trivialization chart on `TangentBundle 𝓘(ℝ, V) X` at `⟨x₀, 0⟩` sends `⟨x, 0⟩` to
`(chartAt V x₀ x, 0)` for `x ∈ (chartAt V x₀).source`. -/
private lemma tb_chart_zero [IsManifold 𝓘(ℝ, V) ∞ X] (x₀ x : X) (hx : x ∈ (chartAt V x₀).source) :
    chartAt (ModelProd V V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ⟨x, 0⟩ = (chartAt V x₀ x, 0) := by
  change (chartAt V x₀ x, (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x, 0⟩).2) = _
  congr 1
  have hlin := (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).linear ℝ hx
  simpa using hlin.map_zero

/-- At the basepoint `x₀`, the tangent bundle chart is the identity on the fiber. -/
private lemma tb_chart_base [IsManifold 𝓘(ℝ, V) ∞ X] (x₀ : X) (w : V) :
    chartAt (ModelProd V V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ⟨x₀, w⟩ = (chartAt V x₀ x₀, w) := by
  change (chartAt V x₀ x₀, (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x₀, w⟩).2) = _
  congr 1
  change ((tangentBundleCore 𝓘(ℝ, V) X).localTrivAt x₀ ⟨x₀, w⟩).2 = w
  simp only [FiberBundleCore.localTrivAt, FiberBundleCore.localTriv_apply, mem_chart_source V x₀]
  exact (tangentBundleCore 𝓘(ℝ, V) X).coordChange_self (achart V x₀) x₀ (mem_chart_source V x₀) w

private lemma mem_tb_source [IsManifold 𝓘(ℝ, V) ∞ X] {x₀ x : X} (hx : x ∈ (chartAt V x₀).source)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X) ∈
      (chartAt (ModelProd V V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).source := by
  simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
    Set.mem_inter_iff, Set.mem_preimage]
  refine ⟨?_, ?_⟩
  · simpa [Trivialization.source_eq] using hx
  · change ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x, v⟩).1 ∈ (chartAt V x₀).source ∧
      (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x, v⟩).2 ∈ Set.univ)
    exact ⟨by simp [Trivialization.coe_fst, hx], trivial⟩

private lemma mem_tb_target [IsManifold 𝓘(ℝ, V) ∞ X] {x₀ : X} {p : V}
    (hp : p ∈ (chartAt V x₀).target) (z : V) :
    ((p, z) : ModelProd V V) ∈
      (chartAt (ModelProd V V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).target := by
  have hfst : (chartAt (X × V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ⟨x₀, 0⟩).1 = x₀ := by
    change (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x₀, 0⟩).1 = x₀
    simp [Trivialization.coe_fst, mem_chart_source V x₀]
  refine ⟨⟨by simpa [hfst] using hp, trivial⟩, ?_⟩
  change (((chartAt V (chartAt (X × V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ⟨x₀, 0⟩).1).symm p), z) ∈
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).target
  rw [hfst, Trivialization.target_eq]
  exact ⟨(chartAt V x₀).map_target hp, trivial⟩

/-- Local smooth inverse of `c.exp` near `(x₀, 0)`: on an open neighborhood `U` of `x₀`,
`L x y` is the unique small tangent vector at `x` with `c.exp x (L x y) = y`. -/
theorem local_log_exp {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}
    (c : Coordinates M) (m : ℕ) (x₀ : X) :
    letI := J.ac.manifold
    ∃ (U : Set X) (L : ∀ x : X, X → TangentSpace 𝓘(ℝ, V) x) (δ : ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (chartAt V x₀).source ∧ 0 < δ ∧
      (∀ x ∈ U, ∀ y ∈ U, c.exp x (L x y) = y) ∧
      (∀ x ∈ U, L x x = 0) ∧
      ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent m
        (fun q : X × X => (⟨q.1, L q.1 q.2⟩ : TangentBundle 𝓘(ℝ, V) X)) (U ×ˢ U) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, V) x,
        ‖(chartAt (ModelProd V V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ⟨x, v⟩).2‖ < δ →
        c.exp x v = y → v = L x y) := by
  letI := J.ac.manifold
  let e : PartialHomeomorph X V := chartAt V x₀
  let tb : PartialHomeomorph (TangentBundle 𝓘(ℝ, V) X) (ModelProd V V) :=
    chartAt (ModelProd V V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X)
  let G : V × V → V := fun q => e (c.exp (tb.symm q).1 (tb.symm q).2)
  let F : V × V → V × V := fun q => (q.1, G q)
  have htb0 : tb ⟨x₀, 0⟩ = (e x₀, (0 : V)) := tb_chart_base x₀ 0
  have hG_sm : ContDiffAt ℝ ∞ G (e x₀, (0 : V)) := by
    have hsm := (contMDiffAt_iff.mp (c.smooth x₀)).2
    have hpt : extChartAt 𝓘(ℝ, V).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ⟨x₀, 0⟩ =
        (e x₀, (0 : V)) := by
      simpa [extChartAt, e, tb] using htb0
    rw [hpt] at hsm
    have hfun : (extChartAt 𝓘(ℝ, V) (c.exp x₀ 0) ∘
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) ∘
        (extChartAt 𝓘(ℝ, V).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).symm) = G := by
      funext q
      simp only [Function.comp_apply, G, extChartAt, e, tb, c.based x₀]; rfl
    rw [hfun] at hsm
    exact contDiffWithinAt_univ.mp (by simpa [ModelWithCorners.range_eq_univ] using hsm)
  have hF_sm : ContDiffAt ℝ ∞ F (e x₀, (0 : V)) := contDiffAt_fst.prod hG_sm
  let D : (V × V) ≃L[ℝ] (V × V) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ V V).prod
        ((ContinuousLinearMap.fst ℝ V V) + (ContinuousLinearMap.snd ℝ V V)))
      ((ContinuousLinearMap.fst ℝ V V).prod
        ((ContinuousLinearMap.snd ℝ V V) - (ContinuousLinearMap.fst ℝ V V)))
      (fun ⟨u, w⟩ => by ext <;> simp)
      (fun ⟨u, z⟩ => by ext <;> simp)
  have hF_diff : DifferentiableAt ℝ F (e x₀, (0 : V)) := hF_sm.differentiableAt (by simp)
  have hG_diff : DifferentiableAt ℝ G (e x₀, (0 : V)) := hG_sm.differentiableAt (by simp)
  have hF_fderiv : fderiv ℝ F (e x₀, (0 : V)) = D.toContinuousLinearMap := by
    have h1 : ∀ u : V, fderiv ℝ G (e x₀, (0 : V)) (u, 0) = u := by
      intro u
      have hev : (fun p : V => G (p, (0 : V))) =ᶠ[𝓝 (e x₀)] id := by
        filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source V x₀))] with p hp
        have hmem : e.symm p ∈ e.source := e.map_target hp
        have htb_z : tb ⟨e.symm p, 0⟩ = (p, (0 : V)) := by
          rw [tb_chart_zero x₀ (e.symm p) hmem, e.right_inv hp]
        have hsymm : tb.symm (p, (0 : V)) = ⟨e.symm p, 0⟩ := by
          rw [← htb_z, tb.left_inv (mem_tb_source hmem 0)]
        change e (c.exp (tb.symm (p, 0)).1 (tb.symm (p, 0)).2) = p
        rw [hsymm, c.based, e.right_inv hp]
      have hcomp := hG_diff.hasFDerivAt.comp (e x₀)
        ((hasFDerivAt_id (𝕜 := ℝ) (e x₀)).prod (hasFDerivAt_const (𝕜 := ℝ) (0 : V) (e x₀)))
      have hid := (hasFDerivAt_id (𝕜 := ℝ) (e x₀)).congr_of_eventuallyEq hev
      have h := DFunLike.congr_fun (hcomp.unique hid) u
      simpa using h
    have h2 : ∀ w : V, fderiv ℝ G (e x₀, (0 : V)) (0, w) = w := by
      intro w
      have hfun : (fun z : V => G (e x₀, z)) = fun z : V => e (c.exp x₀ z) := by
        funext z
        have hsymm : tb.symm (e x₀, z) = ⟨x₀, z⟩ := by
          rw [← tb_chart_base x₀ z, tb.left_inv (mem_tb_source (mem_chart_source V x₀) z)]
        change e (c.exp (tb.symm (e x₀, z)).1 (tb.symm (e x₀, z)).2) = e (c.exp x₀ z)
        rw [hsymm]
      have hcomp := hG_diff.hasFDerivAt.comp (0 : V)
        ((hasFDerivAt_const (𝕜 := ℝ) (e x₀) (0 : V)).prod (hasFDerivAt_id (𝕜 := ℝ) (0 : V)))
      have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun z : V => c.exp x₀ z) (0 : V) := by
        have hsm2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
            (fun z : V => (⟨x₀, z⟩ : TangentBundle 𝓘(ℝ, V) X)) (0 : V) := by
          rw [contMDiffAt_iff]
          refine ⟨?_, ?_⟩
          · have : Continuous (fun z : V => (⟨x₀, z⟩ : TangentBundle 𝓘(ℝ, V) X)) := by
              have hinv : (fun z : V => (⟨x₀, z⟩ : TangentBundle 𝓘(ℝ, V) X)) =
                  fun z => tb.symm (e x₀, z) := funext fun z => by
                rw [← tb_chart_base x₀ z, tb.left_inv (mem_tb_source (mem_chart_source V x₀) z)]
              rw [hinv]
              exact tb.continuousOn_symm.comp_continuous (continuous_const.prod_mk continuous_id)
                (fun z => mem_tb_target (e.map_source (mem_chart_source V x₀)) z)
            exact this.continuousAt
          · have hfun2 : (extChartAt 𝓘(ℝ, V).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∘
                (fun z : V => (⟨x₀, z⟩ : TangentBundle 𝓘(ℝ, V) X)) ∘
                (extChartAt 𝓘(ℝ, V) (0 : V)).symm) = fun z : V => (e x₀, z) := by
              funext z; simpa [extChartAt, tb, e] using tb_chart_base x₀ z
            rw [hfun2]
            exact (contDiff_const.prod contDiff_id).contDiffWithinAt
        exact ((c.smooth x₀).comp (0 : V) hsm2).mdifferentiableAt (by simp)
      have hlin := c.linearization x₀ w
      rw [mfderiv, if_pos hmd] at hlin
      have hlin' : fderiv ℝ (fun z : V => e (c.exp x₀ z)) (0 : V) w = w := by
        simpa [writtenInExtChartAt, extChartAt, e, c.based x₀, fderivWithin_univ] using hlin
      have hcomp' : HasFDerivAt (fun z : V => G (e x₀, z))
          ((fderiv ℝ G (e x₀, (0 : V))).comp ((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V)))
          (0 : V) := hcomp
      rw [hfun] at hcomp'
      have hfd := DFunLike.congr_fun hcomp'.fderiv w
      simpa using hfd.symm.trans hlin'
    apply ContinuousLinearMap.ext; rintro ⟨u, w⟩
    apply Prod.ext
    · have hf1 : HasFDerivAt (fun q : V × V => (F q).1)
          (ContinuousLinearMap.fst ℝ V V) (e x₀, (0 : V)) := hasFDerivAt_fst (𝕜 := ℝ)
      have hf1' := (hasFDerivAt_fst (𝕜 := ℝ)).comp (e x₀, (0 : V)) hF_diff.hasFDerivAt
      have := DFunLike.congr_fun (hf1'.unique hf1) (u, w)
      simpa [D] using this
    · have hf2' := (hasFDerivAt_snd (𝕜 := ℝ)).comp (e x₀, (0 : V)) hF_diff.hasFDerivAt
      have h2eq : (fderiv ℝ F (e x₀, (0 : V)) (u, w)).2 = fderiv ℝ G (e x₀, (0 : V)) (u, w) :=
        DFunLike.congr_fun (hf2'.unique hG_diff.hasFDerivAt) (u, w)
      rw [h2eq, show (u, w) = (u, 0) + (0, w) by ext <;> simp, map_add, h1 u, h2 w]
      simp [D]
  haveI : FiniteDimensional ℝ V := M.H.frame.symm.toLinearEquiv.finiteDimensional
  have hF_strict : HasStrictFDerivAt F D.toContinuousLinearMap (e x₀, (0 : V)) := by
    rw [← hF_fderiv]
    exact hF_sm.hasStrictFDerivAt (by simp)
  let ψ := hF_strict.toPartialHomeomorph F
  have hF0 : F (e x₀, (0 : V)) = (e x₀, e x₀) := by
    have hsymm : tb.symm (e x₀, (0 : V)) = ⟨x₀, 0⟩ := by
      rw [← htb0, tb.left_inv (mem_tb_source (mem_chart_source V x₀) 0)]
    change (e x₀, e (c.exp (tb.symm (e x₀, 0)).1 (tb.symm (e x₀, 0)).2)) = (e x₀, e x₀)
    rw [hsymm, c.based x₀]
  have hψ_inv_sm : ContDiffAt ℝ ∞ ψ.symm (e x₀, e x₀) := by
    simpa [ψ, hF0] using hF_sm.to_localInverse hF_strict.hasFDerivAt
  obtain ⟨O, hO_nhds, hO_cd⟩ :=
    hψ_inv_sm.contDiffOn (m := (m : WithTop ℕ∞)) (by exact_mod_cast le_top) (by simp)
  have hsrc_nhds : ψ.source ∩ (e.target ×ˢ Set.univ) ∈ 𝓝 (e x₀, (0 : V)) :=
    Filter.inter_mem (ψ.open_source.mem_nhds (hF_strict.mem_toPartialHomeomorph_source))
      ((e.open_target.prod isOpen_univ).mem_nhds
        ⟨e.map_source (mem_chart_source V x₀), Set.mem_univ _⟩)
  rw [Metric.nhds_basis_ball.mem_iff] at hsrc_nhds
  obtain ⟨r₁, hr₁, hball₁'⟩ := hsrc_nhds
  have hball₁ : Metric.ball (e x₀) r₁ ×ˢ Metric.ball (0 : V) r₁ ⊆ ψ.source ∩ (e.target ×ˢ Set.univ) :=
    fun ⟨p, w⟩ ⟨hp, hw⟩ =>
      hball₁' (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp hp, Metric.mem_ball.mp hw⟩)
  have hmem_t : (e x₀, e x₀) ∈ ψ.target := by
    rw [← hF0]; exact hF_strict.image_mem_toPartialHomeomorph_target
  have hsymm_0 : ψ.symm (e x₀, e x₀) = (e x₀, (0 : V)) := by
    rw [← hF0]; exact ψ.left_inv (hF_strict.mem_toPartialHomeomorph_source)
  have hexp_cont : ContinuousAt (fun q : V × V => c.exp (tb.symm q).1 (tb.symm q).2)
      (e x₀, (0 : V)) := by
    have htb_symm_0 : tb.symm (e x₀, (0 : V)) = ⟨x₀, 0⟩ := by
      rw [← htb0, tb.left_inv (mem_tb_source (mem_chart_source V x₀) 0)]
    have h1 : ContinuousAt (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2)
        (tb.symm (e x₀, (0 : V))) := by
      rw [htb_symm_0]; exact (c.smooth x₀).continuousAt
    exact h1.comp (tb.continuousAt_symm (mem_tb_target (e.map_source (mem_chart_source V x₀)) 0))
  have hexp_nhds : (fun q : V × V => c.exp (tb.symm q).1 (tb.symm q).2) ⁻¹' e.source ∈
      𝓝 (e x₀, (0 : V)) := by
    refine hexp_cont.preimage_mem_nhds (e.open_source.mem_nhds ?_)
    have htb_symm_0 : tb.symm (e x₀, (0 : V)) = ⟨x₀, 0⟩ := by
      rw [← htb0, tb.left_inv (mem_tb_source (mem_chart_source V x₀) 0)]
    change c.exp (tb.symm (e x₀, 0)).1 (tb.symm (e x₀, 0)).2 ∈ e.source
    rw [htb_symm_0, c.based x₀]; exact mem_chart_source V x₀
  have htgt_nhds : O ∩ ψ.target ∩ (e.target ×ˢ e.target) ∩
      ψ.symm ⁻¹' ((e.target ×ˢ Set.univ) ∩
        (fun q : V × V => c.exp (tb.symm q).1 (tb.symm q).2) ⁻¹' e.source) ∈ 𝓝 (e x₀, e x₀) := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hO_nhds
      (ψ.open_target.mem_nhds hmem_t))
      ((e.open_target.prod e.open_target).mem_nhds
        ⟨e.map_source (mem_chart_source V x₀), e.map_source (mem_chart_source V x₀)⟩)) ?_
    exact (ψ.continuousAt_symm hmem_t).preimage_mem_nhds (by
      rw [hsymm_0]
      exact Filter.inter_mem
        ((e.open_target.prod isOpen_univ).mem_nhds
          ⟨e.map_source (mem_chart_source V x₀), Set.mem_univ _⟩)
        hexp_nhds)
  rw [nhds_prod_eq, Metric.nhds_basis_ball.prod_self.mem_iff] at htgt_nhds
  obtain ⟨r₂, hr₂, hball₂⟩ := htgt_nhds
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let U : Set X := e.source ∩ e ⁻¹' Metric.ball (e x₀) r
  have hU_open : IsOpen U := e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := ⟨mem_chart_source V x₀, Metric.mem_ball_self hr⟩
  have hU_sub : U ⊆ e.source := inter_subset_left
  have hmem_tgt : ∀ x ∈ U, ∀ y ∈ U, (e x, e y) ∈ O ∩ ψ.target ∩ (e.target ×ˢ e.target) ∩
      ψ.symm ⁻¹' ((e.target ×ˢ Set.univ) ∩
        (fun q : V × V => c.exp (tb.symm q).1 (tb.symm q).2) ⁻¹' e.source) :=
    fun _ hx _ hy => hball₂ ⟨Metric.ball_subset_ball (min_le_right r₁ r₂) hx.2,
                             Metric.ball_subset_ball (min_le_right r₁ r₂) hy.2⟩
  let L : ∀ x : X, X → TangentSpace 𝓘(ℝ, V) x := fun x y => (tb.symm (ψ.symm (e x, e y))).2
  have hψ_fst : ∀ x ∈ U, ∀ y ∈ U, (ψ.symm (e x, e y)).1 = e x := by
    intro x hx y hy
    have hright : F (ψ.symm (e x, e y)) = (e x, e y) := ψ.right_inv (hmem_tgt x hx y hy).1.1.2
    exact congrArg Prod.fst hright
  have htb_fst : ∀ x ∈ U, ∀ y ∈ U, (tb.symm (ψ.symm (e x, e y))).1 = x := by
    intro x hx y hy
    change e.symm (ψ.symm (e x, e y)).1 = x
    rw [hψ_fst x hx y hy, e.left_inv hx.1]
  refine ⟨U, L, r₁, hU_open, hx₀U, hU_sub, hr₁, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hmem := hmem_tgt x hx y hy
    have hright : F (ψ.symm (e x, e y)) = (e x, e y) := ψ.right_inv hmem.1.1.2
    have hGeq : e (c.exp (tb.symm (ψ.symm (e x, e y))).1 (L x y)) = e y :=
      congrArg Prod.snd hright
    have hexp_mem : c.exp x (L x y) ∈ e.source := by
      have hsrc := hmem.2.2
      change c.exp (tb.symm (ψ.symm (e x, e y))).1 (L x y) ∈ e.source at hsrc
      rwa [htb_fst x hx y hy] at hsrc
    rw [htb_fst x hx y hy] at hGeq
    exact e.injOn hexp_mem hy.1 hGeq
  · intro x hx
    have hmem : (e x, (0 : V)) ∈ ψ.source :=
      (hball₁ ⟨Metric.ball_subset_ball (min_le_left r₁ r₂) (show e x ∈ Metric.ball (e x₀) r from hx.2),
        Metric.mem_ball_self hr₁⟩).1
    have hF_x0 : F (e x, (0 : V)) = (e x, e x) := by
      have hsymm : tb.symm (e x, (0 : V)) = ⟨x, 0⟩ := by
        rw [← tb_chart_zero x₀ x hx.1, tb.left_inv (mem_tb_source hx.1 0)]
      change (e x, e (c.exp (tb.symm (e x, 0)).1 (tb.symm (e x, 0)).2)) = (e x, e x)
      rw [hsymm, c.based x]
    have hψ_xx : ψ.symm (e x, e x) = (e x, (0 : V)) := by
      rw [← hF_x0]; exact ψ.left_inv hmem
    change (tb.symm (ψ.symm (e x, e x))).2 = 0
    rw [hψ_xx]
    have hsymm : tb.symm (e x, (0 : V)) = ⟨x, 0⟩ := by
      rw [← tb_chart_zero x₀ x hx.1, tb.left_inv (mem_tb_source hx.1 0)]
    rw [hsymm]
  · intro ⟨x, y⟩ ⟨hx, hy⟩
    have hmem := hmem_tgt x hx y hy
    have h1 : ContMDiffWithinAt (𝓘(ℝ, V).prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) m
        (fun q : X × X => (e q.1, e q.2)) (U ×ˢ U) (x, y) := by
      have he1 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) m e e.source :=
        (contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := ∞) (x := x₀)).of_le (by exact_mod_cast le_top)
      exact ((he1 x hx.1).comp_of_eq contMDiffWithinAt_fst (fun q hq => hq.1.1) rfl).prod_mk
        ((he1 y hy.1).comp_of_eq contMDiffWithinAt_snd (fun q hq => hq.2.1) rfl)
    have h2 : @ContMDiffWithinAt ℝ _ (V × V) _ _ (ModelProd V V) _ (𝓘(ℝ, V).prod 𝓘(ℝ, V))
        (V × V) _ (prodChartedSpace V V V V) (V × V) _ _ (ModelProd V V) _ 𝓘(ℝ, V).tangent
        (ModelProd V V) _ (chartedSpaceSelf (ModelProd V V)) m
        (fun q : V × V => (ψ.symm q : ModelProd V V))
        (O ∩ ψ.symm ⁻¹' (e.target ×ˢ Set.univ)) (e x, e y) := by
      have hcd := (hO_cd (e x, e y) hmem.1.1.1).mono
        (inter_subset_left (t := ψ.symm ⁻¹' (e.target ×ˢ Set.univ)))
      rw [contMDiffWithinAt_iff]
      refine ⟨hcd.continuousWithinAt, ?_⟩
      change ContDiffWithinAt ℝ m (fun q : V × V => ψ.symm q) _ (e x, e y)
      exact hcd.mono inter_subset_left
    have h3 : ContMDiffWithinAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent m tb.symm
        (e.target ×ˢ Set.univ) (ψ.symm (e x, e y)) := by
      have htb_symm : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent m tb.symm tb.target :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, V).tangent) (n := ∞)
          (x := (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X))).of_le (WithTop.coe_le_coe.mpr le_top)
      exact (htb_symm (ψ.symm (e x, e y)) (mem_tb_target hmem.2.1.1 _)).mono
        (fun q hq => mem_tb_target hq.1 q.2)
    have h32 : ContMDiffWithinAt (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent m
        (tb.symm ∘ fun q : V × V => (ψ.symm q : ModelProd V V))
        (O ∩ ψ.symm ⁻¹' (e.target ×ˢ Set.univ)) (e x, e y) :=
      h3.comp (e x, e y) h2 (fun _ hq => hq.2)
    have hcomp := h32.comp (x, y) h1 (by
      intro q hq
      exact ⟨(hmem_tgt q.1 hq.1 q.2 hq.2).1.1.1, (hmem_tgt q.1 hq.1 q.2 hq.2).2.1⟩)
    have heq_on : ∀ q ∈ U ×ˢ U,
        (⟨q.1, L q.1 q.2⟩ : TangentBundle 𝓘(ℝ, V) X) = tb.symm (ψ.symm (e q.1, e q.2)) := by
      intro q hq
      exact Bundle.TotalSpace.ext (htb_fst q.1 hq.1 q.2 hq.2).symm (heq_of_eq rfl)
    exact hcomp.congr heq_on (heq_on (x, y) ⟨hx, hy⟩)
  · intro x hx y hy v hv hcexp
    have hmem_v : tb ⟨x, v⟩ ∈ ψ.source := by
      refine (hball₁ ⟨?_, ?_⟩).1
      · change (chartAt V x₀ x) ∈ Metric.ball (e x₀) r₁
        exact Metric.ball_subset_ball (min_le_left r₁ r₂) (hx.2 : e x ∈ Metric.ball (e x₀) r)
      · simpa [Metric.mem_ball, dist_zero_right] using hv
    have hF_v : F (tb ⟨x, v⟩) = (e x, e y) := by
      have hsymm : tb.symm (tb ⟨x, v⟩) = ⟨x, v⟩ := tb.left_inv (mem_tb_source hx.1 v)
      change ((tb ⟨x, v⟩).1, e (c.exp (tb.symm (tb ⟨x, v⟩)).1 (tb.symm (tb ⟨x, v⟩)).2)) = (e x, e y)
      rw [hsymm, hcexp]; rfl
    have heq_tb : tb ⟨x, v⟩ = ψ.symm (e x, e y) := by
      rw [← hF_v]; exact (ψ.left_inv hmem_v).symm
    have heq_tot : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X) = tb.symm (ψ.symm (e x, e y)) := by
      rw [← heq_tb, tb.left_inv (mem_tb_source hx.1 v)]
    exact congrArg Bundle.TotalSpace.snd heq_tot

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

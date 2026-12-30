import ImplicitAtlas.Specs.Full.HF.CappedOrbits

/-!
# Symplectomorphism property of time-dependent Hamiltonian flows

Pardon, arXiv:1309.2370v6, Definition 10.1.2 & Definition 10.2.3(ii) (pp. 101–103).
For any closed symplectic manifold `M`, time-dependent Hamiltonian `H : Hamiltonian M`, and
flow `F : Flow H`, every evolution slice `F.evolution t` (`t ∈ [0, 1]`) preserves the symplectic
two-form `M.symp.omega`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

section Symplectomorphism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Coordinate two-form at `p₀` packaged as a continuous bilinear map `E →L[ℝ] E →L[ℝ] ℝ`. -/
def chartOmegaCLM (M : GW.ClosedSymplectic E X) (p₀ : X) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  letI := M.symp.manifold
  let dψ := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p₀).symm
    (extChartAt 𝓘(ℝ, E) p₀).target z
  let om := M.symp.omega ((extChartAt 𝓘(ℝ, E) p₀).symm z)
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        LinearMap.toContinuousLinearMap
          { toFun := fun w => om (dψ v) (dψ w)
            map_add' := fun w₁ w₂ => by dsimp only; rw [map_add, map_add]
            map_smul' := fun c w => by dsimp only; rw [map_smul, map_smul, RingHom.id_apply] }
      map_add' := fun v₁ v₂ => by
        ext w
        change om (dψ (v₁ + v₂)) (dψ w) = om (dψ v₁) (dψ w) + om (dψ v₂) (dψ w)
        rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun c v => by
        ext w
        change om (dψ (c • v)) (dψ w) = c • om (dψ v) (dψ w)
        rw [map_smul, map_smul, LinearMap.smul_apply] }

theorem chartOmegaCLM_apply (M : GW.ClosedSymplectic E X) (p₀ : X) (z v w : E) :
    chartOmegaCLM M p₀ z v w = AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p₀ z v w :=
  rfl

theorem chartOmegaCLM_skew (M : GW.ClosedSymplectic E X) (p₀ : X) (z v w : E) :
    chartOmegaCLM M p₀ z v w = -chartOmegaCLM M p₀ z w v :=
  M.symp.skew _ _ _

theorem contDiffOn_chartOmegaCLM (M : GW.ClosedSymplectic E X) (p₀ : X) :
    ContDiffOn ℝ ∞ (chartOmegaCLM M p₀) (extChartAt 𝓘(ℝ, E) p₀).target := by
  letI := M.symp.manifold
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  exact M.symp.smooth p₀ v w

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_extChartAt_source [IsManifold 𝓘(ℝ, E) ∞ X] (p₀ : X) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p₀) (extChartAt 𝓘(ℝ, E) p₀).source := by
  simpa only [extChartAt_source] using
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := p₀))

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_extChartAt [IsManifold 𝓘(ℝ, E) ∞ X] {p₀ q : X}
    (hq : q ∈ (extChartAt 𝓘(ℝ, E) p₀).source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p₀) q :=
  ((contMDiffOn_extChartAt_source p₀).mdifferentiableOn (by simp) q hq).mdifferentiableAt
    ((isOpen_extChartAt_source p₀).mem_nhds hq)

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_extChartAt_symm [IsManifold 𝓘(ℝ, E) ∞ X] {p₀ : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p₀).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p₀).symm z :=
  ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p₀).mdifferentiableOn (by simp) z hz).mdifferentiableAt
    ((isOpen_extChartAt_target p₀).mem_nhds hz)

omit [FiniteDimensional ℝ E] in
private theorem mfderiv_extChartAt_self [IsManifold 𝓘(ℝ, E) ∞ X] (x₀ : X) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x₀ = ContinuousLinearMap.id ℝ E := by
  refine HasMFDerivAt.mfderiv ⟨continuousAt_extChartAt x₀, ?_⟩
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  refine (hasFDerivAt_id (extChartAt 𝓘(ℝ, E) x₀ x₀)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)] with z hz
  simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  exact (extChartAt 𝓘(ℝ, E) x₀).right_inv hz

omit [FiniteDimensional ℝ E] in
private theorem mfderiv_extChartAt_symm_comp [IsManifold 𝓘(ℝ, E) ∞ X] {p₀ q : X}
    (hq : q ∈ (extChartAt 𝓘(ℝ, E) p₀).source) (w : E) :
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p₀).symm
        (extChartAt 𝓘(ℝ, E) p₀).target (extChartAt 𝓘(ℝ, E) p₀ q)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p₀) q w) = w := by
  set c := extChartAt 𝓘(ℝ, E) p₀
  have hqt : c q ∈ c.target := c.map_source hq
  have hopen_t : IsOpen c.target := isOpen_extChartAt_target p₀
  have hopen_s : IsOpen c.source := isOpen_extChartAt_source p₀
  have hc_md := mdifferentiableAt_extChartAt hq
  have hcs_md := mdifferentiableAt_extChartAt_symm hqt
  rw [mfderivWithin_eq_mfderiv (hopen_t.uniqueMDiffWithinAt hqt) hcs_md]
  have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c q)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.symm ∘ c) q := (mfderiv_comp q hcs_md hc_md).symm
  have h2 : (c.symm ∘ c) =ᶠ[𝓝 q] id := by
    filter_upwards [hopen_s.mem_nhds hq] with y hy
    exact c.left_inv hy
  have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.symm ∘ c) q =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id q := h2.mfderiv_eq
  have h5 := DFunLike.congr_fun h1 w
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q w) = _ at h5
  rw [h5, h3, mfderiv_id]
  rfl

/-- Evaluation of `M.symp.omega` via `chartOmegaCLM` on vectors pushed forward into `extChartAt`. -/
theorem omega_eq_chartOmegaCLM (M : GW.ClosedSymplectic E X) (p₀ q : X)
    (hq : q ∈ (extChartAt 𝓘(ℝ, E) p₀).source) (u v : E) :
    M.symp.omega q u v =
      chartOmegaCLM M p₀ (extChartAt 𝓘(ℝ, E) p₀ q)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p₀) q u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p₀) q v) := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) p₀
  have hinv : c.symm (c q) = q := c.left_inv hq
  rw [chartOmegaCLM_apply]
  unfold AN.chartTwoForm
  change M.symp.omega q u v =
    M.symp.omega (c.symm (c q))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target (c q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q u))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target (c q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q v))
  have hu : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target (c q)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q u) = u := mfderiv_extChartAt_symm_comp hq u
  have hv : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target (c q)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q v) = v := mfderiv_extChartAt_symm_comp hq v
  rw [hu, hv, hinv]

/-- Coordinate expression of the pullback of `M.symp.omega` along `F.evolution t` at `x₀`. -/
private theorem pullback_eq_chartOmegaCLM (M : GW.ClosedSymplectic E X) {H : Hamiltonian M}
    (F : Flow H) (p₀ x₀ : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hmem : F.evolution t x₀ ∈ (extChartAt 𝓘(ℝ, E) p₀).source) (v w : E) :
    let c₀ := extChartAt 𝓘(ℝ, E) p₀
    let c₁ := extChartAt 𝓘(ℝ, E) x₀
    let Φ : ℝ × E → E := fun q => c₀ (F.evolution q.1 (c₁.symm q.2))
    M.symp.omega (F.evolution t x₀)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ w) =
    chartOmegaCLM M p₀ (Φ (t, c₁ x₀))
      (fderiv ℝ (fun y => Φ (t, y)) (c₁ x₀) v)
      (fderiv ℝ (fun y => Φ (t, y)) (c₁ x₀) w) := by
  letI := M.symp.manifold
  set c₀ := extChartAt 𝓘(ℝ, E) p₀
  set c₁ := extChartAt 𝓘(ℝ, E) x₀
  set Φ : ℝ × E → E := fun q => c₀ (F.evolution q.1 (c₁.symm q.2))
  have hx1 : x₀ ∈ c₁.source := mem_extChartAt_source x₀
  have hy1 : c₁ x₀ ∈ c₁.target := mem_extChartAt_target x₀
  have hleft1 : c₁.symm (c₁ x₀) = x₀ := c₁.left_inv hx1
  have hΦval : Φ (t, c₁ x₀) = c₀ (F.evolution t x₀) := by simp only [Φ, hleft1]
  have hFt_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (c₁.symm (c₁ x₀)) := by
    rw [hleft1]; exact (F.slice t ht).mdifferentiableAt (by simp)
  have hc0_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c₀ (F.evolution t (c₁.symm (c₁ x₀))) := by
    rw [hleft1]; exact mdifferentiableAt_extChartAt (p₀ := p₀) hmem
  have hc1s_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c₁.symm (c₁ x₀) :=
    mdifferentiableAt_extChartAt_symm (p₀ := x₀) hy1
  have hc1_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c₁ (c₁.symm (c₁ x₀)) := by
    rw [hleft1]; exact mdifferentiableAt_extChartAt (p₀ := x₀) hx1
  have hc1s_apply : ∀ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₁.symm (c₁ x₀) u = u := by
    intro u
    have h_ev : (c₁ ∘ c₁.symm) =ᶠ[𝓝 (c₁ x₀)] id := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy1] with z hz
      exact c₁.right_inv hz
    have h_mf1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁ ∘ c₁.symm) (c₁ x₀) u = u := by
      rw [h_ev.mfderiv_eq, mfderiv_id]; rfl
    have h_mf2 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (c₁ x₀)
      hc1_md hc1s_md
    have h3 := DFunLike.congr_fun h_mf2 u
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁ ∘ c₁.symm) (c₁ x₀) u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₁ (c₁.symm (c₁ x₀))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₁.symm (c₁ x₀) u) at h3
    rw [hleft1, mfderiv_extChartAt_self x₀] at h3
    exact h3.symm.trans h_mf1
  have hd_apply : ∀ u : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₀ (F.evolution t x₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ u) =
      fderiv ℝ (fun y => Φ (t, y)) (c₁ x₀) u := by
    intro u
    have hcomp1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => Φ (t, y)) (c₁ x₀) =
        fderiv ℝ (fun y => Φ (t, y)) (c₁ x₀) := mfderiv_eq_fderiv
    have hmid : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t ∘ c₁.symm) (c₁ x₀) :=
      MDifferentiableAt.comp (c₁ x₀) hFt_md hc1s_md
    have h1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (c₁ x₀)
      hc0_md hmid
    have h2 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (c₁ x₀)
      hFt_md hc1s_md
    have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => Φ (t, y)) (c₁ x₀) u =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₀ (F.evolution t (c₁.symm (c₁ x₀)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (c₁.symm (c₁ x₀))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₁.symm (c₁ x₀) u)) := by
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₀ ∘ (F.evolution t ∘ c₁.symm)) (c₁ x₀) u = _
      rw [h1, h2]
      rfl
    rw [← hcomp1]
    refine (h3.trans ?_).symm
    rw [hc1s_apply u, hleft1]
  rw [omega_eq_chartOmegaCLM M p₀ (F.evolution t x₀) hmem, ← hΦval]
  exact congrArg₂ (fun a b => chartOmegaCLM M p₀ (Φ (t, c₁ x₀)) a b) (hd_apply v) (hd_apply w)

omit [FiniteDimensional ℝ E] in
/-- Local smoothness of the chart representation `Φ(t, y) = c₀(F.evolution t (c₁.symm y))`
on `Icc 0 1 ×ˢ univ` around `(t₀, c₁ x₀)`. -/
private theorem contDiffWithinAt_chartFlow (M : GW.ClosedSymplectic E X) {H : Hamiltonian M}
    (F : Flow H) (x₀ : X) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    let p₀ := F.evolution t₀ x₀
    let c₀ := extChartAt 𝓘(ℝ, E) p₀
    let c₁ := extChartAt 𝓘(ℝ, E) x₀
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => c₀ (F.evolution q.1 (c₁.symm q.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t₀, c₁ x₀) := by
  letI := M.symp.manifold
  set p₀ := F.evolution t₀ x₀
  set c₀ := extChartAt 𝓘(ℝ, E) p₀
  set c₁ := extChartAt 𝓘(ℝ, E) x₀
  have hy₁ : c₁ x₀ ∈ c₁.target := mem_extChartAt_target x₀
  have hleft₁ : c₁.symm (c₁ x₀) = x₀ := c₁.left_inv (mem_extChartAt_source x₀)
  have hpair : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E => (q.1, c₁.symm q.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t₀, c₁ x₀) := by
    refine ContMDiffWithinAt.prod_mk contMDiffAt_fst.contMDiffWithinAt ?_
    have hcs_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c₁.symm c₁.target :=
      contMDiffOn_extChartAt_symm x₀
    have hcs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c₁.symm (c₁ x₀) :=
      hcs_on.contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy₁)
    exact (hcs.comp (t₀, c₁ x₀) contMDiffAt_snd).contMDiffWithinAt
  have hF : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × X => F.evolution p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
      (t₀, c₁.symm (c₁ x₀)) := by
    rw [hleft₁]
    exact F.smooth (t₀, x₀) ⟨ht₀, trivial⟩
  have hcomp1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × E => F.evolution q.1 (c₁.symm q.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t₀, c₁ x₀) :=
    hF.comp (t₀, c₁ x₀) hpair (fun q hq => Set.mk_mem_prod hq.1 (Set.mem_univ _))
  have hc0 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c₀ (F.evolution t₀ (c₁.symm (c₁ x₀))) := by
    rw [hleft₁]
    exact (contMDiffOn_extChartAt_source p₀).contMDiffAt
      ((isOpen_extChartAt_source p₀).mem_nhds (mem_extChartAt_source p₀))
  have hcomp2 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × E => c₀ (F.evolution q.1 (c₁.symm q.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t₀, c₁ x₀) :=
    hc0.comp_contMDiffWithinAt (t₀, c₁ x₀) hcomp1
  have hid : ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun q : ℝ × E => (q.1, q.2)) :=
    contDiff_fst.contMDiff.prod_mk contDiff_snd.contMDiff
  have hcomp3 : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
      (fun q : ℝ × E => c₀ (F.evolution q.1 (c₁.symm q.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t₀, c₁ x₀) :=
    ContMDiffWithinAt.comp
      (g := fun q : ℝ × E => c₀ (F.evolution q.1 (c₁.symm q.2)))
      (f := fun q : ℝ × E => (q.1, q.2))
      (t₀, c₁ x₀) hcomp2 (hid (t₀, c₁ x₀)).contMDiffWithinAt (fun _ hq => hq)
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp hcomp3

/-- The pullback two-form evaluated on `(v₀, w₀)` is continuous in `t ∈ [0, 1]`. -/
private theorem continuousOn_pullback_omega (M : GW.ClosedSymplectic E X) {H : Hamiltonian M}
    (F : Flow H) (x₀ : X) (v₀ w₀ : E) :
    ContinuousOn
      (fun t => M.symp.omega (F.evolution t x₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ v₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ w₀))
      (Set.Icc (0 : ℝ) 1) := by
  letI := M.symp.manifold
  intro t₀ ht₀
  set p₀ := F.evolution t₀ x₀
  set c₀ := extChartAt 𝓘(ℝ, E) p₀
  set c₁ := extChartAt 𝓘(ℝ, E) x₀
  set y₀ := c₁ x₀
  set Φ : ℝ × E → E := fun q => c₀ (F.evolution q.1 (c₁.symm q.2))
  set S : Set (ℝ × E) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
  have hmemS : (t₀, y₀) ∈ S := ⟨ht₀, trivial⟩
  have hΦ : ContDiffWithinAt ℝ ∞ Φ S (t₀, y₀) := contDiffWithinAt_chartFlow M F x₀ t₀ ht₀
  have hΦ1 : ContDiffWithinAt ℝ 1 Φ S (t₀, y₀) := hΦ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hU : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)).prod uniqueDiffOn_univ
  have hslice_cont : ContinuousWithinAt (fun t : ℝ => (t, y₀)) (Set.Icc (0 : ℝ) 1) t₀ :=
    (continuous_id.prod_mk continuous_const).continuousWithinAt
  have hslice_maps : MapsTo (fun t : ℝ => (t, y₀)) (Set.Icc (0 : ℝ) 1) S := fun t ht => ⟨ht, trivial⟩
  have hFcont : ContinuousWithinAt (fun t => F.evolution t x₀) (Set.Icc (0 : ℝ) 1) t₀ := by
    have h1 : ContinuousWithinAt (fun p : ℝ × X => F.evolution p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t₀, x₀) :=
      F.smooth.continuousOn (t₀, x₀) ⟨ht₀, trivial⟩
    exact h1.comp (f := fun t : ℝ => (t, x₀))
      (continuous_id.prod_mk continuous_const).continuousWithinAt (fun t ht => ⟨ht, trivial⟩)
  have hev_mem : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] t₀, F.evolution t x₀ ∈ c₀.source :=
    hFcont.eventually ((isOpen_extChartAt_source p₀).mem_nhds (mem_extChartAt_source p₀))
  obtain ⟨u, hu_open, hu_mem, hcu⟩ := hΦ1.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem hmemS] at hcu
  have hSu : UniqueDiffOn ℝ (S ∩ u) := hU.inter hu_open
  have hfd_Su : ContinuousWithinAt (fun q => fderivWithin ℝ Φ (S ∩ u) q) (S ∩ u) (t₀, y₀) :=
    (hcu.continuousOn_fderivWithin hSu le_rfl) (t₀, y₀) ⟨hmemS, hu_mem⟩
  have hfd_eq_Su : ∀ q ∈ S ∩ u, fderivWithin ℝ Φ (S ∩ u) q = fderivWithin ℝ Φ S q := fun q hq =>
    fderivWithin_inter (hu_open.mem_nhds hq.2)
  have hfd_S : ContinuousWithinAt (fun q => fderivWithin ℝ Φ S q) S (t₀, y₀) := by
    have hnhds : 𝓝[S ∩ u] (t₀, y₀) = 𝓝[S] (t₀, y₀) :=
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hu_open.mem_nhds hu_mem))
    have h1 : ContinuousWithinAt (fun q => fderivWithin ℝ Φ (S ∩ u) q) S (t₀, y₀) := by
      change Tendsto (fun q => fderivWithin ℝ Φ (S ∩ u) q) (𝓝[S] (t₀, y₀)) _
      rw [← hnhds]
      exact hfd_Su
    refine h1.congr_of_eventuallyEq ?_ (hfd_eq_Su (t₀, y₀) ⟨hmemS, hu_mem⟩).symm
    filter_upwards [nhdsWithin_le_nhds (hu_open.mem_nhds hu_mem), self_mem_nhdsWithin] with q hqu hqS
    exact (hfd_eq_Su q ⟨hqS, hqu⟩).symm
  have hΦ_diff_ev : ∀ᶠ q in 𝓝[S] (t₀, y₀), DifferentiableWithinAt ℝ Φ S q := by
    filter_upwards [nhdsWithin_le_nhds (hu_open.mem_nhds hu_mem), self_mem_nhdsWithin] with q hqu hqS
    have hd : DifferentiableWithinAt ℝ Φ (S ∩ u) q :=
      (hcu q ⟨hqS, hqu⟩).differentiableWithinAt le_rfl
    exact hd.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (hu_open.mem_nhds hqu)))
  have hΦt_cont : ContinuousWithinAt (fun t => Φ (t, y₀)) (Set.Icc (0 : ℝ) 1) t₀ :=
    hΦ1.continuousWithinAt.comp (f := fun t : ℝ => (t, y₀)) hslice_cont hslice_maps
  have hD2_cont : ContinuousWithinAt
      (fun t => (fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (Set.Icc (0 : ℝ) 1) t₀ := by
    have hcomp : ContinuousWithinAt (fun t => fderivWithin ℝ Φ S (t, y₀)) (Set.Icc (0 : ℝ) 1) t₀ :=
      hfd_S.comp (f := fun t : ℝ => (t, y₀)) hslice_cont hslice_maps
    exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)).continuous.continuousAt.comp_continuousWithinAt hcomp
  have hD2_eq : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] t₀,
      fderiv ℝ (fun y => Φ (t, y)) y₀ =
      (fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have h1 : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] t₀, DifferentiableWithinAt ℝ Φ S (t, y₀) :=
      (hslice_cont.tendsto_nhdsWithin hslice_maps).eventually hΦ_diff_ev
    filter_upwards [h1, self_mem_nhdsWithin] with t hdt ht
    have hhas : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S (t, y₀)) S (t, y₀) :=
      hdt.hasFDerivWithinAt
    have hinr : HasFDerivWithinAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) Set.univ y₀ :=
      ((hasFDerivAt_const t y₀).prod (hasFDerivAt_id y₀)).hasFDerivWithinAt
    have hcomp : HasFDerivAt (fun y : E => Φ (t, y))
        ((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y₀ :=
      hasFDerivWithinAt_univ.mp (hhas.comp y₀ hinr (fun y _ => ⟨ht, trivial⟩))
    exact hcomp.fderiv
  have ha_cont : ContinuousWithinAt (fun t => chartOmegaCLM M p₀ (Φ (t, y₀)))
      (Set.Icc (0 : ℝ) 1) t₀ := by
    have hz₀ : Φ (t₀, y₀) ∈ c₀.target := by
      have hval : Φ (t₀, y₀) = c₀ p₀ := by
        simp only [Φ, y₀, c₁.left_inv (mem_extChartAt_source x₀), p₀]
      rw [hval]
      exact mem_extChartAt_target p₀
    have ha0 : ContinuousAt (chartOmegaCLM M p₀) (Φ (t₀, y₀)) :=
      (contDiffOn_chartOmegaCLM M p₀).continuousOn.continuousAt
        ((isOpen_extChartAt_target p₀).mem_nhds hz₀)
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => Φ (t, y₀)) ha0 hΦt_cont
  have hv_cont : ContinuousWithinAt
      (fun t => ((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) v₀)
      (Set.Icc (0 : ℝ) 1) t₀ :=
    (ContinuousLinearMap.apply ℝ E v₀).continuous.continuousAt.comp_continuousWithinAt hD2_cont
  have hw_cont : ContinuousWithinAt
      (fun t => ((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) w₀)
      (Set.Icc (0 : ℝ) 1) t₀ :=
    (ContinuousLinearMap.apply ℝ E w₀).continuous.continuousAt.comp_continuousWithinAt hD2_cont
  have h1_cont : ContinuousWithinAt
      (fun t => chartOmegaCLM M p₀ (Φ (t, y₀))
        (((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) v₀))
      (Set.Icc (0 : ℝ) 1) t₀ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).continuous.continuousAt.comp_continuousWithinAt
      (f := fun t => (chartOmegaCLM M p₀ (Φ (t, y₀)),
        ((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) v₀))
      (ha_cont.prod hv_cont)
  have hrhs_cont : ContinuousWithinAt
      (fun t => chartOmegaCLM M p₀ (Φ (t, y₀))
        (((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) v₀)
        (((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) w₀))
      (Set.Icc (0 : ℝ) 1) t₀ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.continuousAt.comp_continuousWithinAt
      (f := fun t => (chartOmegaCLM M p₀ (Φ (t, y₀))
        (((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) v₀),
        ((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) w₀))
      (h1_cont.prod hw_cont)
  refine hrhs_cont.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev_mem, hD2_eq, self_mem_nhdsWithin] with t hmem hdeq ht
    rw [pullback_eq_chartOmegaCLM M F p₀ x₀ t ht hmem v₀ w₀, hdeq]
  · have hmem0 : F.evolution t₀ x₀ ∈ c₀.source := mem_extChartAt_source p₀
    have hdeq0 : fderiv ℝ (fun y => Φ (t₀, y)) y₀ =
        (fderivWithin ℝ Φ S (t₀, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      hD2_eq.self_of_nhdsWithin ht₀
    rw [pullback_eq_chartOmegaCLM M F p₀ x₀ t₀ ht₀ hmem0 v₀ w₀, hdeq0]

omit [FiniteDimensional ℝ E] in
/-- Local chart derivative of `F.evolution t` at `x₀` applied to `v₀` is continuous in `t ∈ [0, 1]`. -/
theorem continuousWithinAt_flow_chartDeriv (M : GW.ClosedSymplectic E X) {H : Hamiltonian M}
    (F : Flow H) (x₀ : X) (v₀ : E) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    letI := M.symp.manifold
    ContinuousWithinAt
      (fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (F.evolution t₀ x₀)) (F.evolution t x₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ v₀))
      (Set.Icc (0 : ℝ) 1) t₀ := by
  letI := M.symp.manifold
  set p₀ := F.evolution t₀ x₀
  set c₀ := extChartAt 𝓘(ℝ, E) p₀
  set c₁ := extChartAt 𝓘(ℝ, E) x₀
  set y₀ := c₁ x₀
  set Φ : ℝ × E → E := fun q => c₀ (F.evolution q.1 (c₁.symm q.2))
  set S : Set (ℝ × E) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
  have hmemS : (t₀, y₀) ∈ S := ⟨ht₀, trivial⟩
  have hΦ : ContDiffWithinAt ℝ ∞ Φ S (t₀, y₀) := contDiffWithinAt_chartFlow M F x₀ t₀ ht₀
  have hΦ1 : ContDiffWithinAt ℝ 1 Φ S (t₀, y₀) := hΦ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hU : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)).prod uniqueDiffOn_univ
  have hslice_cont : ContinuousWithinAt (fun t : ℝ => (t, y₀)) (Set.Icc (0 : ℝ) 1) t₀ :=
    (continuous_id.prod_mk continuous_const).continuousWithinAt
  have hslice_maps : MapsTo (fun t : ℝ => (t, y₀)) (Set.Icc (0 : ℝ) 1) S := fun t ht => ⟨ht, trivial⟩
  have hFcont : ContinuousWithinAt (fun t => F.evolution t x₀) (Set.Icc (0 : ℝ) 1) t₀ := by
    have h1 : ContinuousWithinAt (fun p : ℝ × X => F.evolution p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t₀, x₀) :=
      F.smooth.continuousOn (t₀, x₀) ⟨ht₀, trivial⟩
    exact h1.comp (f := fun t : ℝ => (t, x₀))
      (continuous_id.prod_mk continuous_const).continuousWithinAt (fun t ht => ⟨ht, trivial⟩)
  have hev_mem : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] t₀, F.evolution t x₀ ∈ c₀.source :=
    hFcont.eventually ((isOpen_extChartAt_source p₀).mem_nhds (mem_extChartAt_source p₀))
  obtain ⟨u, hu_open, hu_mem, hcu⟩ := hΦ1.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem hmemS] at hcu
  have hSu : UniqueDiffOn ℝ (S ∩ u) := hU.inter hu_open
  have hfd_Su : ContinuousWithinAt (fun q => fderivWithin ℝ Φ (S ∩ u) q) (S ∩ u) (t₀, y₀) :=
    (hcu.continuousOn_fderivWithin hSu le_rfl) (t₀, y₀) ⟨hmemS, hu_mem⟩
  have hfd_eq_Su : ∀ q ∈ S ∩ u, fderivWithin ℝ Φ (S ∩ u) q = fderivWithin ℝ Φ S q := fun q hq =>
    fderivWithin_inter (hu_open.mem_nhds hq.2)
  have hfd_S : ContinuousWithinAt (fun q => fderivWithin ℝ Φ S q) S (t₀, y₀) := by
    have hnhds : 𝓝[S ∩ u] (t₀, y₀) = 𝓝[S] (t₀, y₀) :=
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hu_open.mem_nhds hu_mem))
    have h1 : ContinuousWithinAt (fun q => fderivWithin ℝ Φ (S ∩ u) q) S (t₀, y₀) := by
      change Tendsto (fun q => fderivWithin ℝ Φ (S ∩ u) q) (𝓝[S] (t₀, y₀)) _
      rw [← hnhds]
      exact hfd_Su
    refine h1.congr_of_eventuallyEq ?_ (hfd_eq_Su (t₀, y₀) ⟨hmemS, hu_mem⟩).symm
    filter_upwards [nhdsWithin_le_nhds (hu_open.mem_nhds hu_mem), self_mem_nhdsWithin] with q hqu hqS
    exact (hfd_eq_Su q ⟨hqS, hqu⟩).symm
  have hΦ_diff_ev : ∀ᶠ q in 𝓝[S] (t₀, y₀), DifferentiableWithinAt ℝ Φ S q := by
    filter_upwards [nhdsWithin_le_nhds (hu_open.mem_nhds hu_mem), self_mem_nhdsWithin] with q hqu hqS
    have hd : DifferentiableWithinAt ℝ Φ (S ∩ u) q :=
      (hcu q ⟨hqS, hqu⟩).differentiableWithinAt le_rfl
    exact hd.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (hu_open.mem_nhds hqu)))
  have hD2_cont : ContinuousWithinAt
      (fun t => (fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (Set.Icc (0 : ℝ) 1) t₀ := by
    have hcomp : ContinuousWithinAt (fun t => fderivWithin ℝ Φ S (t, y₀)) (Set.Icc (0 : ℝ) 1) t₀ :=
      hfd_S.comp (f := fun t : ℝ => (t, y₀)) hslice_cont hslice_maps
    exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)).continuous.continuousAt.comp_continuousWithinAt hcomp
  have hv_cont : ContinuousWithinAt
      (fun t => ((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) v₀)
      (Set.Icc (0 : ℝ) 1) t₀ :=
    (ContinuousLinearMap.apply ℝ E v₀).continuous.continuousAt.comp_continuousWithinAt hD2_cont
  have hD2_eq : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] t₀,
      fderiv ℝ (fun y => Φ (t, y)) y₀ =
      (fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have h1 : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] t₀, DifferentiableWithinAt ℝ Φ S (t, y₀) :=
      (hslice_cont.tendsto_nhdsWithin hslice_maps).eventually hΦ_diff_ev
    filter_upwards [h1, self_mem_nhdsWithin] with t hdt ht
    have hhas : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S (t, y₀)) S (t, y₀) :=
      hdt.hasFDerivWithinAt
    have hinr : HasFDerivWithinAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) Set.univ y₀ :=
      ((hasFDerivAt_const t y₀).prod (hasFDerivAt_id y₀)).hasFDerivWithinAt
    have hcomp : HasFDerivAt (fun y : E => Φ (t, y))
        ((fderivWithin ℝ Φ S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y₀ :=
      hasFDerivWithinAt_univ.mp (hhas.comp y₀ hinr (fun y _ => ⟨ht, trivial⟩))
    exact hcomp.fderiv
  have hchart_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, F.evolution t x₀ ∈ c₀.source →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₀ (F.evolution t x₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ v₀) =
      fderiv ℝ (fun y => Φ (t, y)) y₀ v₀ := by
    intro t ht hmem
    have hx1 : x₀ ∈ c₁.source := mem_extChartAt_source x₀
    have hy1 : y₀ ∈ c₁.target := mem_extChartAt_target x₀
    have hleft1 : c₁.symm y₀ = x₀ := c₁.left_inv hx1
    have hFt_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (c₁.symm y₀) := by
      rw [hleft1]; exact (F.slice t ht).mdifferentiableAt (by simp)
    have hc0_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c₀ (F.evolution t (c₁.symm y₀)) := by
      rw [hleft1]; exact mdifferentiableAt_extChartAt (p₀ := p₀) hmem
    have hc1s_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c₁.symm y₀ :=
      mdifferentiableAt_extChartAt_symm (p₀ := x₀) hy1
    have hc1_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c₁ (c₁.symm y₀) := by
      rw [hleft1]; exact mdifferentiableAt_extChartAt (p₀ := x₀) hx1
    have hc1s_apply : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₁.symm y₀ v₀ = v₀ := by
      have h_ev : (c₁ ∘ c₁.symm) =ᶠ[𝓝 y₀] id := by
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy1] with z hz
        exact c₁.right_inv hz
      have h_mf1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁ ∘ c₁.symm) y₀ v₀ = v₀ := by
        rw [h_ev.mfderiv_eq, mfderiv_id]; rfl
      have h_mf2 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y₀
        hc1_md hc1s_md
      have h3 := DFunLike.congr_fun h_mf2 v₀
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₁ ∘ c₁.symm) y₀ v₀ =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₁ (c₁.symm y₀)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₁.symm y₀ v₀) at h3
      rw [hleft1, mfderiv_extChartAt_self x₀] at h3
      exact h3.symm.trans h_mf1
    have hcomp1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => Φ (t, y)) y₀ =
        fderiv ℝ (fun y => Φ (t, y)) y₀ := mfderiv_eq_fderiv
    have hmid : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t ∘ c₁.symm) y₀ :=
      MDifferentiableAt.comp y₀ hFt_md hc1s_md
    have h1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y₀ hc0_md hmid
    have h2 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y₀ hFt_md hc1s_md
    have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => Φ (t, y)) y₀ v₀ =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₀ (F.evolution t (c₁.symm y₀))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (c₁.symm y₀)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₁.symm y₀ v₀)) := by
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c₀ ∘ (F.evolution t ∘ c₁.symm)) y₀ v₀ = _
      rw [h1, h2]; rfl
    rw [← hcomp1]
    refine (h3.trans ?_).symm
    rw [hc1s_apply, hleft1]
  refine hv_cont.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev_mem, hD2_eq, self_mem_nhdsWithin] with t hmem hdeq ht
    rw [hchart_eq t ht hmem, hdeq]
  · rw [hchart_eq t₀ ht₀ (mem_extChartAt_source p₀), hD2_eq.self_of_nhdsWithin ht₀]

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_bilin_eval {a : E → E →L[ℝ] E →L[ℝ] ℝ} {z₀ : E}
    (ha : HasFDerivAt a (fderiv ℝ a z₀) z₀) (u₁ u₂ : E) :
    HasFDerivAt (fun z => a z u₁ u₂)
      (((fderiv ℝ a z₀).flip u₁).flip u₂) z₀ := by
  have h1 : HasFDerivAt (fun z => a z u₁) ((fderiv ℝ a z₀).flip u₁) z₀ := by
    have h := ha.clm_apply (hasFDerivAt_const u₁ z₀)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
  have h2 := h1.clm_apply (hasFDerivAt_const u₂ z₀)
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using h2

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_bilin_comp_apply {a : E → E →L[ℝ] E →L[ℝ] ℝ} {ψ g : E → E}
    {y₀ z₀ : E} (hψ0 : ψ y₀ = z₀)
    (ha : HasFDerivAt a (fderiv ℝ a z₀) z₀)
    (hψ : HasFDerivAt ψ (fderiv ℝ ψ y₀) y₀)
    (hg : HasFDerivAt g (fderiv ℝ g y₀) y₀) (u : E) :
    HasFDerivAt (fun y => a (ψ y) (g y) u)
      ((((fderiv ℝ a z₀).comp (fderiv ℝ ψ y₀)).flip (g y₀) +
        (a z₀).comp (fderiv ℝ g y₀)).flip u) y₀ := by
  have ha' : HasFDerivAt a (fderiv ℝ a z₀) (ψ y₀) := hψ0.symm ▸ ha
  have haψ : HasFDerivAt (fun y => a (ψ y)) ((fderiv ℝ a z₀).comp (fderiv ℝ ψ y₀)) y₀ :=
    HasFDerivAt.comp (f := ψ) (g := a) y₀ ha' hψ
  have h1 : HasFDerivAt (fun y => a (ψ y) (g y))
      ((a (ψ y₀)).comp (fderiv ℝ g y₀) +
        ((fderiv ℝ a z₀).comp (fderiv ℝ ψ y₀)).flip (g y₀)) y₀ := haψ.clm_apply hg
  have h1' : HasFDerivAt (fun y => a (ψ y) (g y))
      (((fderiv ℝ a z₀).comp (fderiv ℝ ψ y₀)).flip (g y₀) +
        (a z₀).comp (fderiv ℝ g y₀)) y₀ := by
    rw [hψ0, add_comm] at h1; exact h1
  have h2 := h1'.clm_apply (hasFDerivAt_const u y₀)
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using h2

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_bilin_eval {α : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {α' : E →L[ℝ] E →L[ℝ] ℝ}
    {u₁ u₂ : ℝ → E} {u₁' u₂' : E} {t₀ : ℝ}
    (hα : HasDerivAt α α' t₀) (hu₁ : HasDerivAt u₁ u₁' t₀) (hu₂ : HasDerivAt u₂ u₂' t₀) :
    HasDerivAt (fun t => α t (u₁ t) (u₂ t))
      (α' (u₁ t₀) (u₂ t₀) + α t₀ u₁' (u₂ t₀) + α t₀ (u₁ t₀) u₂') t₀ := by
  have h1 := hα.clm_apply hu₁
  have h2 := h1.clm_apply hu₂
  have hval : (α' (u₁ t₀) + α t₀ u₁') (u₂ t₀) + α t₀ (u₁ t₀) u₂' =
      α' (u₁ t₀) (u₂ t₀) + α t₀ u₁' (u₂ t₀) + α t₀ (u₁ t₀) u₂' := by
    rw [ContinuousLinearMap.add_apply]
  rwa [hval] at h2

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_comp_bilin {a : E → E →L[ℝ] E →L[ℝ] ℝ} {γ : ℝ → E} {z₀ X₀ : E} {t₀ : ℝ}
    (hγ0 : γ t₀ = z₀) (ha : HasFDerivAt a (fderiv ℝ a z₀) z₀) (hγ : HasDerivAt γ X₀ t₀) :
    HasDerivAt (fun t => a (γ t)) (fderiv ℝ a z₀ X₀) t₀ := by
  have ha' : HasFDerivAt a (fderiv ℝ a z₀) (γ t₀) := hγ0.symm ▸ ha
  have h1 : HasFDerivAt (fun t => a (γ t))
      ((fderiv ℝ a z₀).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) X₀)) t₀ :=
    HasFDerivAt.comp (f := γ) (g := a) t₀ ha' hγ.hasFDerivAt
  have h2 := h1.hasDerivAt
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, one_smul] using h2

/-- At an interior time `t₀ ∈ (0, 1)`, the pullback of `M.symp.omega` along `F.evolution t` has
zero time derivative (Cartan magic formula in local coordinates). -/
private theorem hasDerivAt_pullback_omega_zero (M : GW.ClosedSymplectic E X) {H : Hamiltonian M}
    (F : Flow H) (x₀ : X) (v₀ w₀ : E) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t => M.symp.omega (F.evolution t x₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ v₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ w₀))
      0 t₀ := by
  letI := M.symp.manifold
  set p₀ := F.evolution t₀ x₀
  set c₀ := extChartAt 𝓘(ℝ, E) p₀
  set c₁ := extChartAt 𝓘(ℝ, E) x₀
  set y₀ := c₁ x₀
  set z₀ := c₀ p₀
  set Φ : ℝ × E → E := fun q => c₀ (F.evolution q.1 (c₁.symm q.2))
  have hS_nhds : (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∈ 𝓝 (t₀, y₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds ht₀.1 ht₀.2) Filter.univ_mem
  have hΦ : ContDiffAt ℝ ∞ Φ (t₀, y₀) :=
    (contDiffWithinAt_chartFlow M F x₀ t₀ (Ioo_subset_Icc_self ht₀)).contDiffAt hS_nhds
  have hleft₁ : c₁.symm y₀ = x₀ := c₁.left_inv (mem_extChartAt_source x₀)
  have hy₁ : y₀ ∈ c₁.target := mem_extChartAt_target x₀
  have hΦ0 : Φ (t₀, y₀) = z₀ := by simp only [Φ, hleft₁, z₀, p₀]
  have hz₀_mem : z₀ ∈ c₀.target := mem_extChartAt_target p₀
  have hopen_t0 : IsOpen c₀.target := isOpen_extChartAt_target p₀
  have hopen_s0 : IsOpen c₀.source := isOpen_extChartAt_source p₀
  have hopen_t1 : IsOpen c₁.target := isOpen_extChartAt_target x₀
  set a : E → E →L[ℝ] E →L[ℝ] ℝ := chartOmegaCLM M p₀
  set h₀ : E → ℝ := fun z => H.value (c₀.symm z) (t₀ : AN.FloerTime)
  set ψ : E → E := fun y => Φ (t₀, y)
  set g : E → E := fun y => fderiv ℝ Φ (t₀, y) (1, 0)
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have ha_cd : ContDiffAt ℝ ∞ a z₀ :=
    (contDiffOn_chartOmegaCLM M p₀).contDiffAt (hopen_t0.mem_nhds hz₀_mem)
  have hh₀_cd : ContDiffAt ℝ ∞ h₀ z₀ := by
    have hH_slice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : X => H.value x (t₀ : AN.FloerTime)) :=
      H.smooth.comp (contMDiff_id.prod_mk contMDiff_const)
    have hcs_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c₀.symm c₀.target :=
      contMDiffOn_extChartAt_symm p₀
    have hcs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c₀.symm z₀ :=
      hcs_on.contMDiffAt (hopen_t0.mem_nhds hz₀_mem)
    exact contMDiffAt_iff_contDiffAt.mp ((hH_slice.contMDiffAt).comp z₀ hcs)
  have hψ_cd : ContDiffAt ℝ ∞ ψ y₀ :=
    hΦ.comp y₀ (contDiffAt_const.prod contDiffAt_id)
  have hDΦ_cd : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (t₀, y₀) :=
    hΦ.fderiv_right (by simp)
  have hg_cd : ContDiffAt ℝ ∞ g y₀ :=
    ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).contDiff.contDiffAt).comp y₀
      (hDΦ_cd.comp y₀ (contDiffAt_const.prod contDiffAt_id))
  set X₀ : E := g y₀
  set V : E := fderiv ℝ ψ y₀ v₀
  set W : E := fderiv ℝ ψ y₀ w₀
  set V' : E := fderiv ℝ g y₀ v₀
  set W' : E := fderiv ℝ g y₀ w₀
  have hder_Φ : HasDerivAt (fun t => Φ (t, y₀)) X₀ t₀ := by
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (t₀, y₀)) (t₀, y₀) :=
      (hΦ.differentiableAt h1le).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t, y₀)) ((1 : ℝ), (0 : E)) t₀ :=
      (hasDerivAt_id t₀).prod (hasDerivAt_const t₀ y₀)
    exact h1.comp_hasDerivAt t₀ h2
  have hΦ_diff_ev : ∀ᶠ q in 𝓝 (t₀, y₀), DifferentiableAt ℝ Φ q := by
    have h1 : ∀ᶠ q in 𝓝 (t₀, y₀), ContDiffAt ℝ 1 Φ q :=
      (hΦ.of_le h1le).eventually (by simp : (1 : WithTop ℕ∞) ≠ ∞)
    exact h1.mono fun q hq => hq.differentiableAt le_rfl
  have hder_D2 : ∀ v : E,
      HasDerivAt (fun t => fderiv ℝ (fun y => Φ (t, y)) y₀ v) (fderiv ℝ g y₀ v) t₀ := by
    intro v
    have hev : (fun t => fderiv ℝ (fun y => Φ (t, y)) y₀ v) =ᶠ[𝓝 t₀]
        (fun t => fderiv ℝ Φ (t, y₀) (0, v)) := by
      have hdiff_t : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ Φ (t, y₀) :=
        ((continuousAt_id.prod continuousAt_const).eventually hΦ_diff_ev)
      filter_upwards [hdiff_t] with t hdt
      have hcomp : HasFDerivAt (fun y : E => Φ (t, y))
          ((fderiv ℝ Φ (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y₀ :=
        hdt.hasFDerivAt.comp y₀ ((hasFDerivAt_const t y₀).prod (hasFDerivAt_id y₀))
      rw [hcomp.fderiv]
      rfl
    have h1 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (t₀, y₀)) (t₀, y₀) :=
      (hDΦ_cd.differentiableAt h1le).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ Φ (t, y₀) (0, v))
        (fderiv ℝ (fderiv ℝ Φ) (t₀, y₀) (1, 0) (0, v)) t₀ := by
      have hpair : HasDerivAt (fun t : ℝ => (t, y₀)) ((1 : ℝ), (0 : E)) t₀ :=
        (hasDerivAt_id t₀).prod (hasDerivAt_const t₀ y₀)
      have h3 := h1.comp_hasDerivAt t₀ hpair
      exact ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), v)).hasFDerivAt).comp_hasDerivAt t₀ h3
    have h3 : fderiv ℝ g y₀ v = fderiv ℝ (fderiv ℝ Φ) (t₀, y₀) (0, v) (1, 0) := by
      have hpair : HasFDerivAt (fun y : E => (t₀, y)) (ContinuousLinearMap.inr ℝ ℝ E) y₀ :=
        (hasFDerivAt_const t₀ y₀).prod (hasFDerivAt_id y₀)
      have hg_hd : HasFDerivAt g
          (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
            (fderiv ℝ (fderiv ℝ Φ) (t₀, y₀))).comp (ContinuousLinearMap.inr ℝ ℝ E)) y₀ :=
        ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt).comp y₀ (h1.comp y₀ hpair)
      rw [hg_hd.fderiv]
      rfl
    have hsym : fderiv ℝ (fderiv ℝ Φ) (t₀, y₀) (1, 0) (0, v) =
        fderiv ℝ (fderiv ℝ Φ) (t₀, y₀) (0, v) (1, 0) :=
      (hΦ.of_le h2le).isSymmSndFDerivAt (by simp [minSmoothness]) ((1 : ℝ), (0 : E)) ((0 : ℝ), v)
    rw [h3, ← hsym]
    exact h2.congr_of_eventuallyEq hev
  have hham_ev : ∀ u : E, (fun y => a (ψ y) (g y) u) =ᶠ[𝓝 y₀] (fun y => fderiv ℝ h₀ (ψ y) u) := by
    intro u
    have hF_cont : ContinuousAt (fun y => F.evolution t₀ (c₁.symm y)) y₀ := by
      have hcs : ContinuousAt c₁.symm y₀ := continuousAt_extChartAt_symm'' hy₁
      have hFt : ContinuousAt (F.evolution t₀) (c₁.symm y₀) := by
        rw [hleft₁]
        exact (F.slice t₀ (Ioo_subset_Icc_self ht₀)).continuous.continuousAt
      exact hFt.comp hcs
    have hmem_s0 : ∀ᶠ y in 𝓝 y₀, F.evolution t₀ (c₁.symm y) ∈ c₀.source := by
      have h0 : F.evolution t₀ (c₁.symm y₀) ∈ c₀.source := by
        rw [hleft₁]; exact mem_extChartAt_source p₀
      exact hF_cont.eventually (hopen_s0.mem_nhds h0)
    have hmem_t1 : ∀ᶠ y in 𝓝 y₀, y ∈ c₁.target := hopen_t1.mem_nhds hy₁
    have hdiff_y : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ Φ (t₀, y) :=
      ((continuousAt_const.prod continuousAt_id).eventually hΦ_diff_ev)
    filter_upwards [hmem_s0, hmem_t1, hdiff_y] with y hq _ hdy
    set q := F.evolution t₀ (c₁.symm y)
    have hψy_t : ψ y ∈ c₀.target := c₀.map_source hq
    have hc0_inv : c₀.symm (ψ y) = q := c₀.left_inv hq
    have hc0_md := mdifferentiableAt_extChartAt (p₀ := p₀) hq
    have hc0s_md := mdifferentiableAt_extChartAt_symm (p₀ := p₀) hψy_t
    have hsol := F.solves (c₁.symm y) t₀ (Ioo_subset_Icc_self ht₀)
    have hgy : g y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₀ q
        (AN.hamiltonianField M.symp (fun x => H.value x (t₀ : AN.FloerTime)) q) := by
      have hd1 : HasDerivAt (fun s => Φ (s, y)) (g y) t₀ := by
        simpa only [Function.comp_def, id_eq] using
          hdy.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prod (hasDerivAt_const t₀ y))
      have hd2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => Φ (s, y)) t₀ (1 : ℝ) = g y := by
        rw [mfderiv_eq_fderiv, hd1.hasFDerivAt.fderiv]
        change (1 : ℝ) • g y = g y
        exact one_smul ℝ (g y)
      have hd3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => Φ (s, y)) t₀ =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₀ q).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => F.evolution s (c₁.symm y)) t₀) :=
        mfderiv_comp t₀ hc0_md hsol.1
      rw [← hd2, hd3, ContinuousLinearMap.comp_apply, hsol.2]
    have hcs_c0 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c₀.symm c₀.target (ψ y) (g y) =
        AN.hamiltonianField M.symp (fun x => H.value x (t₀ : AN.FloerTime)) q := by
      rw [hgy]
      exact mfderiv_extChartAt_symm_comp hq _
    have hH_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => H.value x (t₀ : AN.FloerTime))
        (c₀.symm (ψ y)) := by
      rw [hc0_inv]
      exact (H.smooth.comp (contMDiff_id.prod_mk contMDiff_const)).mdifferentiableAt (by simp)
    rw [chartOmegaCLM_apply]
    unfold AN.chartTwoForm
    change M.symp.omega (c₀.symm (ψ y))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c₀.symm c₀.target (ψ y) (g y))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c₀.symm c₀.target (ψ y) u) = fderiv ℝ h₀ (ψ y) u
    rw [hcs_c0, mfderivWithin_eq_mfderiv (hopen_t0.uniqueMDiffWithinAt hψy_t) hc0s_md]
    have hcomp_H : fderiv ℝ h₀ (ψ y) u =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => H.value x (t₀ : AN.FloerTime)) (c₀.symm (ψ y))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c₀.symm (ψ y) u) := by
      have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h₀ (ψ y) = fderiv ℝ h₀ (ψ y) := mfderiv_eq_fderiv
      rw [← h1]
      have h2 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) (ψ y)
        hH_md hc0s_md
      exact DFunLike.congr_fun h2 u
    rw [hcomp_H, hc0_inv]
    exact AN.hamiltonianField_spec M.symp (fun x => H.value x (t₀ : AN.FloerTime)) q _
  have hdiff_ham : ∀ u v : E,
      fderiv ℝ a z₀ (fderiv ℝ ψ y₀ v) X₀ u + a z₀ (fderiv ℝ g y₀ v) u =
      fderiv ℝ (fderiv ℝ h₀) z₀ (fderiv ℝ ψ y₀ v) u := by
    intro u v
    have hψ_hd : HasFDerivAt ψ (fderiv ℝ ψ y₀) y₀ :=
      (hψ_cd.differentiableAt h1le).hasFDerivAt
    have hg_hd : HasFDerivAt g (fderiv ℝ g y₀) y₀ :=
      (hg_cd.differentiableAt h1le).hasFDerivAt
    have ha_hd : HasFDerivAt a (fderiv ℝ a z₀) z₀ :=
      (ha_cd.differentiableAt h1le).hasFDerivAt
    have hDh₀_hd : HasFDerivAt (fderiv ℝ h₀) (fderiv ℝ (fderiv ℝ h₀) z₀) (ψ y₀) := by
      rw [show ψ y₀ = z₀ from hΦ0]
      exact ((hh₀_cd.fderiv_right (by simp)).differentiableAt h1le).hasFDerivAt
    have hlhs_u := hasFDerivAt_bilin_comp_apply hΦ0 ha_hd hψ_hd hg_hd u
    have hrhs_u : HasFDerivAt (fun y => fderiv ℝ h₀ (ψ y) u)
        (((fderiv ℝ (fderiv ℝ h₀) z₀).comp (fderiv ℝ ψ y₀)).flip u) y₀ := by
      have h1 : HasFDerivAt (fderiv ℝ h₀ ∘ ψ) ((fderiv ℝ (fderiv ℝ h₀) z₀).comp (fderiv ℝ ψ y₀)) y₀ :=
        hDh₀_hd.comp y₀ hψ_hd
      have h2 := h1.clm_apply (hasFDerivAt_const u y₀)
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using h2
    have heq := (hlhs_u.congr_of_eventuallyEq (hham_ev u).symm).unique hrhs_u
    exact DFunLike.congr_fun heq v
  have ha_eval_hd : ∀ u₁ u₂ : E,
      HasFDerivAt (fun z => a z u₁ u₂) (((fderiv ℝ a z₀).flip u₁).flip u₂) z₀ := fun u₁ u₂ =>
    hasFDerivAt_bilin_eval ((ha_cd.differentiableAt h1le).hasFDerivAt) u₁ u₂
  have hda_skew : ∀ d u₁ u₂ : E, fderiv ℝ a z₀ d u₁ u₂ = -fderiv ℝ a z₀ d u₂ u₁ := by
    intro d u₁ u₂
    have h1 := ha_eval_hd u₁ u₂
    have h2 := (ha_eval_hd u₂ u₁).neg
    have heq_fn : (fun z => a z u₁ u₂) = (fun z => -a z u₂ u₁) :=
      funext fun z => chartOmegaCLM_skew M p₀ z u₁ u₂
    have heq := (heq_fn ▸ h1).unique h2
    exact DFunLike.congr_fun heq d
  have hda_eq_ext : ∀ d u₁ u₂ : E,
      fderiv ℝ a z₀ d u₁ u₂ =
      fderivWithin ℝ (fun z => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p₀ z u₁ u₂) c₀.target z₀ d := by
    intro d u₁ u₂
    rw [fderivWithin_of_isOpen hopen_t0 hz₀_mem]
    exact (DFunLike.congr_fun (ha_eval_hd u₁ u₂).fderiv d).symm
  have hphi_ev :
      (fun t => M.symp.omega (F.evolution t x₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ v₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ w₀)) =ᶠ[𝓝 t₀]
      (fun t => a (Φ (t, y₀))
        (fderiv ℝ (fun y => Φ (t, y)) y₀ v₀)
        (fderiv ℝ (fun y => Φ (t, y)) y₀ w₀)) := by
    have hF_cont : ContinuousAt (fun t => F.evolution t x₀) t₀ := by
      have hnhds : (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∈ 𝓝 (t₀, x₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Icc_mem_nhds ht₀.1 ht₀.2) Filter.univ_mem
      have h1 : ContinuousAt (fun p : ℝ × X => F.evolution p.1 p.2) (t₀, x₀) :=
        F.smooth.continuousOn.continuousAt hnhds
      exact h1.comp (f := fun t : ℝ => (t, x₀)) (continuousAt_id.prod continuousAt_const)
    have hmem_s0 : ∀ᶠ t in 𝓝 t₀, F.evolution t x₀ ∈ c₀.source :=
      hF_cont.eventually (hopen_s0.mem_nhds (mem_extChartAt_source p₀))
    filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2, hmem_s0] with t ht hmem
    exact pullback_eq_chartOmegaCLM M F p₀ x₀ t ht hmem v₀ w₀
  have ha_der : HasDerivAt (fun t => a (Φ (t, y₀))) (fderiv ℝ a z₀ X₀) t₀ :=
    hasDerivAt_comp_bilin hΦ0 (ha_cd.differentiableAt h1le).hasFDerivAt hder_Φ
  have h2_der : HasDerivAt
      (fun t => a (Φ (t, y₀)) (fderiv ℝ (fun y => Φ (t, y)) y₀ v₀)
        (fderiv ℝ (fun y => Φ (t, y)) y₀ w₀))
      (fderiv ℝ a z₀ X₀ V W + a z₀ V' W + a z₀ V W') t₀ := by
    have h := hasDerivAt_bilin_eval ha_der (hder_D2 v₀) (hder_D2 w₀)
    have heq : fderiv ℝ a z₀ X₀ (fderiv ℝ (fun y => Φ (t₀, y)) y₀ v₀) (fderiv ℝ (fun y => Φ (t₀, y)) y₀ w₀) +
        a (Φ (t₀, y₀)) (fderiv ℝ g y₀ v₀) (fderiv ℝ (fun y => Φ (t₀, y)) y₀ w₀) +
        a (Φ (t₀, y₀)) (fderiv ℝ (fun y => Φ (t₀, y)) y₀ v₀) (fderiv ℝ g y₀ w₀) =
        fderiv ℝ a z₀ X₀ V W + a z₀ V' W + a z₀ V W' := by
      rw [hΦ0]
    rwa [heq] at h
  have hzero : fderiv ℝ a z₀ X₀ V W + a z₀ V' W + a z₀ V W' = 0 := by
    have hVW := hdiff_ham W v₀
    have hWV := hdiff_ham V w₀
    have hsym_h : fderiv ℝ (fderiv ℝ h₀) z₀ V W = fderiv ℝ (fderiv ℝ h₀) z₀ W V :=
      (hh₀_cd.of_le h2le).isSymmSndFDerivAt (by simp [minSmoothness]) V W
    have hskew1 : a z₀ W' V = -a z₀ V W' := chartOmegaCLM_skew M p₀ z₀ W' V
    have hskew2 : fderiv ℝ a z₀ V X₀ W = -fderiv ℝ a z₀ V W X₀ := hda_skew V X₀ W
    have hclosed := M.symp.closed p₀ z₀ hz₀_mem X₀ V W
    unfold AN.extDeriv at hclosed
    rw [← hda_eq_ext X₀ V W, ← hda_eq_ext V W X₀, ← hda_eq_ext W X₀ V] at hclosed
    linarith
  rw [hzero] at h2_der
  exact h2_der.congr_of_eventuallyEq hphi_ev

/-- Every time slice `F.evolution t` (`t ∈ [0, 1]`) of a Hamiltonian flow preserves `M.symp.omega`. -/
theorem flow_preserves_omega (M : GW.ClosedSymplectic E X) {H : Hamiltonian M}
    (F : Flow H) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : X)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    M.symp.omega (F.evolution t x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x w) =
    M.symp.omega x v w := by
  letI := M.symp.manifold
  let v₀ : E := v
  let w₀ : E := w
  let φ : ℝ → ℝ := fun s => M.symp.omega (F.evolution s x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution s) x v₀)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution s) x w₀)
  have hφ0 : φ 0 = M.symp.omega x v₀ w₀ := by
    have hfeq : F.evolution 0 = id := funext F.initial
    have hmf : ∀ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution 0) x u = u := by
      intro u; rw [hfeq, mfderiv_id]; rfl
    change M.symp.omega (F.evolution 0 x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution 0) x v₀)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution 0) x w₀) = _
    rw [hmf v₀, hmf w₀, F.initial x]
  change φ t = M.symp.omega x v₀ w₀
  rw [← hφ0]
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · rfl
  · have hcont : ContinuousOn φ (Set.Icc 0 t) :=
      (continuousOn_pullback_omega M F x v₀ w₀).mono (Set.Icc_subset_Icc_right ht.2)
    have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt φ 0 s := fun s hs =>
      hasDerivAt_pullback_omega_zero M F x v₀ w₀ s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) hpos hcont hdiff
    have hsub : φ t - φ 0 = 0 := by
      have hne : t - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpos)
      exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    exact sub_eq_zero.mp hsub

end Symplectomorphism

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom
end

import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.SymplecticFlow

/-!
# Uniform coercivity of `ω(·, J ·)` along a vertex orbit tube

Proves that along `[0, 1] × Metric.closedBall y₀ r₁`, the pullback of `ω(·, J ·)` via
`D.phi τ ∘ c₀.symm` satisfies a uniform quadratic lower bound `c₁ * ‖ξ‖² ≤ ω(V, J V)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

omit [FiniteDimensional ℝ E] in
/-- Coordinate derivative of `y ↦ c₁ (f (c₀.symm y))` represents `mfderiv f` via `psi`. -/
theorem psi_fderiv_chart_comp {M : GW.ClosedSymplectic E X}
    {f : X → X} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (x0 p0 : X)
    {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x0).target)
    (hmem : f ((extChartAt 𝓘(ℝ, E) x0).symm y) ∈ (extChartAt 𝓘(ℝ, E) p0).source) (ξ : E) :
    letI := M.symp.manifold
    let c0 := extChartAt 𝓘(ℝ, E) x0
    let c1 := extChartAt 𝓘(ℝ, E) p0
    psi p0 (c1 (f (c0.symm y))) (fderiv ℝ (fun z => c1 (f (c0.symm z))) y ξ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (c0.symm y) (psi x0 y ξ) := by
  letI := M.symp.manifold
  set c0 := extChartAt 𝓘(ℝ, E) x0
  set c1 := extChartAt 𝓘(ℝ, E) p0
  set q := c0.symm y
  have hsrc : f q ∈ (chartAt E p0).source := by rwa [← extChartAt_source 𝓘(ℝ, E)]
  have hfd_c0s : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm y :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).contMDiffAt
      ((isOpen_extChartAt_target x0).mem_nhds hy)).mdifferentiableAt (by exact_mod_cast le_top)
  have hfd_f : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f q :=
    hf.contMDiffAt.mdifferentiableAt (by exact_mod_cast le_top)
  have hfd_c1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f q) :=
    (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hsrc).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hF_comp : fderiv ℝ (fun z => c1 (f (c0.symm z))) y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f q)).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm y)) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ c0.symm) y := hfd_f.comp y hfd_c0s
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c1 ∘ (f ∘ c0.symm)) y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f q)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ c0.symm) y) :=
      mfderiv_comp y hfd_c1 h1
    have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ c0.symm) y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c0.symm y) :=
      mfderiv_comp y hfd_f hfd_c0s
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c1 ∘ (f ∘ c0.symm)) y = _
    rw [h2, h3]
  dsimp only
  rw [hF_comp]
  change psi p0 (c1 (f q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c1 (f q)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q (psi x0 y ξ))) = _
  rw [mfderiv_chart p0 (f q) hsrc]
  have hpc := psi_coord p0 (c1 (f q)) (c1.map_source hmem) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q (psi x0 y ξ))
  have hinv : (extChartAt 𝓘(ℝ, E) p0).symm (c1 (f q)) = f q := c1.left_inv hmem
  rw [hinv] at hpc
  exact hpc

private theorem continuousAt_finset_sum_aux {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert j s hj ih =>
    have hfun : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hj
    rw [hfun]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_orbit_coercivity_quad {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (x0 : X) (a : (ℝ × E) × E)
    (hy_tgt : a.1.2 ∈ (extChartAt 𝓘(ℝ, E) x0).target) :
    ContinuousAt (fun b : (ℝ × E) × E =>
      letI := M.symp.manifold
      let c0 := extChartAt 𝓘(ℝ, E) x0
      let J := σ.almostComplex (AN.FloerSimplex.vertex v)
      let p := D.phi b.1.1 (c0.symm b.1.2)
      let V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi b.1.1) (c0.symm b.1.2) (psi x0 b.1.2 b.2)
      M.symp.omega p V (J.endo p V)) a := by
  letI := M.symp.manifold
  set c0 := extChartAt 𝓘(ℝ, E) x0
  set J := σ.almostComplex (AN.FloerSimplex.vertex v)
  set τ0 := a.1.1
  set y_star := a.1.2
  set p0 := D.phi τ0 (c0.symm y_star)
  set cp := extChartAt 𝓘(ℝ, E) p0
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p0
  have hopen_dom : IsOpen {b : ℝ × E | b.2 ∈ c0.target ∧ D.phi b.1 (c0.symm b.2) ∈ cp.source} := by
    have h1 : IsOpen (univ ×ˢ c0.target : Set (ℝ × E)) :=
      isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x0)
    have h2 : ContinuousOn (fun b : ℝ × E => D.phi b.1 (c0.symm b.2)) (univ ×ˢ c0.target) :=
      D.phi_smooth.continuous.comp_continuousOn
        (continuousOn_fst.prod ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).continuousOn.comp
          continuousOn_snd fun _ hb => hb.2))
    convert h2.isOpen_inter_preimage h1 (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p0) using 1
    ext b; simp [c0, cp]
  have hmem0 : (τ0, y_star) ∈ {b : ℝ × E | b.2 ∈ c0.target ∧ D.phi b.1 (c0.symm b.2) ∈ cp.source} :=
    ⟨hy_tgt, mem_extChartAt_source p0⟩
  let F : ℝ × E → E := fun b => cp (D.phi b.1 (c0.symm b.2))
  have hF_cd : ContDiffAt ℝ ∞ F (τ0, y_star) := by
    have hc0s_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c0.symm y_star :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).contMDiffAt
        ((isOpen_extChartAt_target x0).mem_nhds hy_tgt)
    have h_in : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
        (fun b : ℝ × E => D.phi b.1 (c0.symm b.2)) (τ0, y_star) :=
      D.phi_smooth.contMDiffAt.comp (τ0, y_star)
        (contDiffAt_fst.contMDiffAt.prod_mk
          (hc0s_at.comp (τ0, y_star) contDiffAt_snd.contMDiffAt))
    have hcp_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ cp p0 :=
      contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (mem_chart_source E p0)
    exact contMDiffAt_iff_contDiffAt.mp (hcp_at.comp (τ0, y_star) h_in)
  let W : (ℝ × E) × E → E := fun b => fderiv ℝ F b.1 (0, b.2)
  let Jmap : TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X :=
    fun tv => ⟨tv.1, J.endo tv.1 tv.2⟩
  have hJ_cont : Continuous Jmap := (tameJAt σ (AN.FloerSimplex.vertex v)).smooth.continuous
  let JW : (ℝ × E) × E → E := fun b =>
    (e (Jmap (e.toPartialHomeomorph.symm (D.phi b.1.1 (c0.symm b.1.2), W b)))).2
  have hF_cont : ContinuousAt F a.1 := hF_cd.continuousAt
  let bas := Module.finBasis ℝ E
  have hW_cont : ContinuousAt W a := by
    have hW_eq : W = fun b : (ℝ × E) × E =>
        ∑ i, ((bas.coord i).toContinuousLinearMap b.2) • fderiv ℝ F b.1 (0, bas i) := by
      funext b
      have h0 : ((0 : ℝ), b.2) =
          ∑ i, ((bas.coord i).toContinuousLinearMap b.2) • ((0 : ℝ), bas i) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_sum, Prod.smul_snd]
          exact (bas.sum_repr b.2).symm
      change fderiv ℝ F b.1 (0, b.2) = _
      rw [h0, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_smul]
    rw [hW_eq]
    refine continuousAt_finset_sum_aux Finset.univ fun i _ => ?_
    have hci : ContinuousAt (fun b : (ℝ × E) × E => (bas.coord i).toContinuousLinearMap b.2) a :=
      ContinuousAt.comp (g := (bas.coord i).toContinuousLinearMap) (f := Prod.snd)
        (bas.coord i).toContinuousLinearMap.continuous.continuousAt continuous_snd.continuousAt
    have hfi : ContinuousAt (fun p : ℝ × E => fderiv ℝ F p (0, bas i)) a.1 :=
      ((hF_cd.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const).continuousAt
    have hfi' : ContinuousAt (fun b : (ℝ × E) × E => fderiv ℝ F b.1 (0, bas i)) a :=
      ContinuousAt.comp (g := fun p : ℝ × E => fderiv ℝ F p (0, bas i)) (f := Prod.fst)
        hfi continuous_fst.continuousAt
    exact hci.smul hfi'
  have hphi_cont : ContinuousAt (fun b : (ℝ × E) × E => D.phi b.1.1 (c0.symm b.1.2)) a := by
    have hc0s : ContinuousAt c0.symm a.1.2 :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x0).continuousOn.continuousAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x0).mem_nhds hy_tgt)
    have harg : ContinuousAt (fun b : (ℝ × E) × E => (b.1.1, c0.symm b.1.2)) a :=
      (continuous_fst.comp continuous_fst).continuousAt.prod
        (ContinuousAt.comp (g := c0.symm) (f := fun b : (ℝ × E) × E => b.1.2) hc0s
          (continuous_snd.comp continuous_fst).continuousAt)
    exact ContinuousAt.comp (g := fun p : ℝ × X => D.phi p.1 p.2)
      (f := fun b : (ℝ × E) × E => (b.1.1, c0.symm b.1.2))
      D.phi_smooth.continuous.continuousAt harg
  have hbase_mem : D.phi a.1.1 (c0.symm a.1.2) ∈ e.baseSet := by
    change p0 ∈ (chartAt E p0).source; exact mem_chart_source E p0
  have hJW_cont : ContinuousAt JW a := by
    let f0 : (ℝ × E) × E → X × E := fun b => (D.phi b.1.1 (c0.symm b.1.2), W b)
    let g0 : X × E → TangentBundle 𝓘(ℝ, E) X := e.toPartialHomeomorph.symm
    have hf0 : ContinuousAt f0 a := hphi_cont.prod hW_cont
    have hg0 : ContinuousAt g0 (f0 a) :=
      e.toPartialHomeomorph.continuousOn_symm.continuousAt
        (e.toPartialHomeomorph.open_target.mem_nhds (e.mem_target.mpr hbase_mem))
    have hsymm : ContinuousAt (g0 ∘ f0) a := hg0.comp hf0
    let f1 : (ℝ × E) × E → TangentBundle 𝓘(ℝ, E) X := Jmap ∘ (g0 ∘ f0)
    have hf1 : ContinuousAt f1 a := hJ_cont.continuousAt.comp hsymm
    have hJ_in : f1 a ∈ e.source := by
      rw [e.mem_source]
      change (g0 (f0 a)).1 ∈ e.baseSet
      have hmem_tgt : f0 a ∈ e.target := e.mem_target.mpr hbase_mem
      have hsrc_symm := e.toPartialHomeomorph.map_target hmem_tgt
      exact e.mem_source.mp hsrc_symm
    let g1 : TangentBundle 𝓘(ℝ, E) X → X × E := e
    have hg1 : ContinuousAt g1 (f1 a) :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds hJ_in)
    exact continuous_snd.continuousAt.comp (hg1.comp hf1)
  have hω_cont : ContinuousAt (fun b : (ℝ × E) × E => chartSympForm M p0 (F b.1) (W b) (JW b)) a := by
    have hFa_cont : ContinuousAt (fun b : (ℝ × E) × E => F b.1) a :=
      ContinuousAt.comp (g := F) (f := Prod.fst) hF_cont continuous_fst.continuousAt
    have hω_eq : (fun b : (ℝ × E) × E => chartSympForm M p0 (F b.1) (W b) (JW b)) =
        fun b => ∑ i, ∑ j,
          ((bas.coord i).toContinuousLinearMap (W b) *
            (bas.coord j).toContinuousLinearMap (JW b)) *
            chartSympForm M p0 (F b.1) (bas i) (bas j) := by
      funext b
      conv_lhs => rw [← bas.sum_repr (W b), ← bas.sum_repr (JW b)]
      simp only [map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply, _root_.map_smul,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
      ring
    rw [hω_eq]
    refine continuousAt_finset_sum_aux Finset.univ fun i _ =>
      continuousAt_finset_sum_aux Finset.univ fun j _ => ?_
    have hci : ContinuousAt (fun b => (bas.coord i).toContinuousLinearMap (W b)) a :=
      ContinuousAt.comp (g := (bas.coord i).toContinuousLinearMap) (f := W)
        (bas.coord i).toContinuousLinearMap.continuous.continuousAt hW_cont
    have hcj : ContinuousAt (fun b => (bas.coord j).toContinuousLinearMap (JW b)) a :=
      ContinuousAt.comp (g := (bas.coord j).toContinuousLinearMap) (f := JW)
        (bas.coord j).toContinuousLinearMap.continuous.continuousAt hJW_cont
    let Fa : (ℝ × E) × E → E := fun b => F b.1
    let bij : E → ℝ := fun z => chartSympForm M p0 z (bas i) (bas j)
    have hBij : ContinuousAt bij (Fa a) := by
      have h1 : ContDiffAt ℝ ∞ (fun z => chartSympForm M p0 z (bas i)) (F a.1) :=
        ((contDiffOn_chartSympForm M p0).contDiffAt
          ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p0).mem_nhds
            (by change cp p0 ∈ cp.target; exact mem_extChartAt_target p0))).clm_apply
          contDiffAt_const
      exact (h1.clm_apply contDiffAt_const).continuousAt
    have hBij' : ContinuousAt (bij ∘ Fa) a := hBij.comp hFa_cont
    exact (hci.mul hcj).mul hBij'
  refine hω_cont.congr ?_
  have hnhds : {b : (ℝ × E) × E | b.1.2 ∈ c0.target ∧ D.phi b.1.1 (c0.symm b.1.2) ∈ cp.source ∧
      DifferentiableAt ℝ F b.1} ∈ 𝓝 a := by
    have h1 : {b : ℝ × E | DifferentiableAt ℝ F b} ∈ 𝓝 a.1 := by
      have hev : ∀ᶠ b in 𝓝 a.1, ContDiffAt ℝ 1 F b :=
        (hF_cd.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
      exact hev.mono fun b hb => hb.differentiableAt le_rfl
    exact Filter.mem_of_superset
      (continuous_fst.continuousAt.preimage_mem_nhds (Filter.inter_mem (hopen_dom.mem_nhds hmem0) h1))
      fun b hb => ⟨hb.1.1, hb.1.2, hb.2⟩
  filter_upwards [hnhds] with b ⟨hb_tgt, hb_src, hb_diff⟩
  set pb := D.phi b.1.1 (c0.symm b.1.2)
  have hsrc' : pb ∈ (chartAt E p0).source := by rwa [← extChartAt_source 𝓘(ℝ, E)]
  have hWb : W b = fderiv ℝ (fun y' => cp (D.phi b.1.1 (c0.symm y'))) b.1.2 b.2 := by
    have hinr : HasFDerivAt (fun y' : E => (b.1.1, y')) (ContinuousLinearMap.inr ℝ ℝ E) b.1.2 :=
      (hasFDerivAt_const b.1.1 b.1.2).prod (hasFDerivAt_id b.1.2)
    change W b = fderiv ℝ (F ∘ fun y' => (b.1.1, y')) b.1.2 b.2
    rw [(hb_diff.hasFDerivAt.comp b.1.2 hinr).fderiv]
    rfl
  have hpsiW : psi p0 (F b.1) (W b) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi b.1.1) (c0.symm b.1.2) (psi x0 b.1.2 b.2) := by
    rw [hWb]
    exact psi_fderiv_chart_comp (M := M) (D.phi_slice_smooth b.1.1) x0 p0 hb_tgt hb_src b.2
  have he_symm_eq : e.toPartialHomeomorph.symm (pb, W b) = ⟨pb, psi p0 (F b.1) (W b)⟩ := by
    have he_apply : e ⟨pb, psi p0 (F b.1) (W b)⟩ = (pb, W b) := by
      have htriv : (e ⟨pb, psi p0 (F b.1) (W b)⟩).2 =
          tangentCoordChange 𝓘(ℝ, E) pb p0 pb (psi p0 (F b.1) (W b)) := rfl
      ext
      · exact e.coe_fst (by rw [e.mem_source]; exact hsrc')
      · rw [htriv]
        have hcp_inv : cp.symm (F b.1) = pb := cp.left_inv hb_src
        have hcp_tgt : F b.1 ∈ cp.target := cp.map_source hb_src
        have hcp := coord_psi p0 (F b.1) hcp_tgt (W b)
        rw [hcp_inv] at hcp
        exact hcp
    have hmem_src : (⟨pb, psi p0 (F b.1) (W b)⟩ : TangentBundle 𝓘(ℝ, E) X) ∈ e.source := by
      rw [e.mem_source]; exact hsrc'
    have hleft := e.toPartialHomeomorph.left_inv hmem_src
    change e.toPartialHomeomorph.symm (e ⟨pb, psi p0 (F b.1) (W b)⟩) = _ at hleft
    rwa [he_apply] at hleft
  have hpsiJW : psi p0 (F b.1) (JW b) = J.endo pb (psi p0 (F b.1) (W b)) := by
    dsimp only [JW, Jmap]
    rw [he_symm_eq]
    have htriv : (e ⟨pb, J.endo pb (psi p0 (F b.1) (W b))⟩).2 =
        tangentCoordChange 𝓘(ℝ, E) pb p0 pb (J.endo pb (psi p0 (F b.1) (W b))) := rfl
    rw [htriv]
    have hcp_inv : cp.symm (F b.1) = pb := cp.left_inv hb_src
    have hcp_tgt : F b.1 ∈ cp.target := cp.map_source hb_src
    have hpc := psi_coord p0 (F b.1) hcp_tgt (J.endo pb (psi p0 (F b.1) (W b)))
    rw [hcp_inv] at hpc
    exact hpc
  rw [chartSympForm_apply, cp.left_inv hb_src, hpsiJW, hpsiW]

/-- Uniform coercivity of `ω(·, J ·)` along `(τ, y) ∈ [0, 1] × closedBall y0 r1`. -/
theorem exists_orbit_coercivity {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (x0 : X) {r1 : ℝ} (hr1 : 0 < r1)
    (hcb : Metric.closedBall (extChartAt 𝓘(ℝ, E) x0 x0) r1 ⊆ (extChartAt 𝓘(ℝ, E) x0).target) :
    ∃ c1 : ℝ, 0 < c1 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) x0 x0) r1,
        ∀ ξ : E, c1 * ‖ξ‖ ^ 2 ≤
          letI := M.symp.manifold
          let p := D.phi τ ((extChartAt 𝓘(ℝ, E) x0).symm y)
          let V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) ((extChartAt 𝓘(ℝ, E) x0).symm y) (psi x0 y ξ)
          M.symp.omega p V ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo p V) := by
  letI := M.symp.manifold
  set c0 := extChartAt 𝓘(ℝ, E) x0
  set y0 := c0 x0
  set J := σ.almostComplex (AN.FloerSimplex.vertex v)
  let q : (ℝ × E) × E → ℝ := fun a =>
    let p := D.phi a.1.1 (c0.symm a.1.2)
    let V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi a.1.1) (c0.symm a.1.2) (psi x0 a.1.2 a.2)
    M.symp.omega p V (J.endo p V)
  by_cases hE : Subsingleton E
  · refine ⟨1, zero_lt_one, fun τ _ y _ ξ => ?_⟩
    have hξ : ξ = 0 := Subsingleton.elim ξ 0
    subst hξ
    simp [map_zero]
  · rw [not_subsingleton_iff_nontrivial] at hE
    have hq_cont : ContinuousOn q ((Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y0 r1) ×ˢ Metric.sphere (0 : E) 1) :=
      fun a ha => (continuousAt_orbit_coercivity_quad D x0 a (hcb ha.1.2)).continuousWithinAt
    have hK_compact : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y0 r1) ×ˢ Metric.sphere (0 : E) 1) :=
      (isCompact_Icc.prod (isCompact_closedBall y0 r1)).prod (isCompact_sphere (0 : E) 1)
    have hK_ne : ((Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y0 r1) ×ˢ Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨e0, he0⟩ := exists_ne (0 : E)
      refine ⟨((0, y0), ‖e0‖⁻¹ • e0), ⟨⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self hr1.le⟩, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr he0)]
    obtain ⟨a_min, ha_min, hmin⟩ := hK_compact.exists_isMinOn hK_ne hq_cont
    have hmin_pos : 0 < q a_min := by
      have hξ_ne : a_min.2 ≠ 0 := by
        intro h0
        have hs : ‖a_min.2‖ = 1 := by simpa [Metric.mem_sphere] using ha_min.2
        rw [h0, norm_zero] at hs
        norm_num at hs
      have hV_ne : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi a_min.1.1) (c0.symm a_min.1.2)
          (psi x0 a_min.1.2 a_min.2) ≠ 0 := by
        intro h0
        have h1 : psi x0 a_min.1.2 a_min.2 = 0 :=
          D.phi_mfderiv_injective a_min.1.1 (c0.symm a_min.1.2) (h0.trans (map_zero _).symm)
        exact hξ_ne (psi_injective x0 a_min.1.2 (hcb ha_min.1.2) (h1.trans (map_zero _).symm))
      exact σ.tame (AN.FloerSimplex.vertex v) _ _ hV_ne
    refine ⟨q a_min, hmin_pos, fun τ hτ y hy ξ => ?_⟩
    by_cases hξ : ξ = 0
    · subst hξ; simp [map_zero]
    · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      let ξ1 : E := ‖ξ‖⁻¹ • ξ
      have hξ1_mem : ξ1 ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hle : q a_min ≤ q ((τ, y), ξ1) := hmin ⟨⟨hτ, hy⟩, hξ1_mem⟩
      have hhom : q ((τ, y), ξ) = ‖ξ‖ ^ 2 * q ((τ, y), ξ1) := by
        have hξ_eq : ξ = ‖ξ‖ • ξ1 := by
          dsimp only [ξ1]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        conv_lhs => rw [hξ_eq]
        dsimp only [q]
        simp only [map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [show (M.symp.omega (D.phi τ (c0.symm y))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm y) (psi x0 y ξ))
          (J.endo (D.phi τ (c0.symm y))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.phi τ) (c0.symm y) (psi x0 y ξ)))) = q ((τ, y), ξ) from rfl,
        hhom]
      nlinarith [sq_nonneg ‖ξ‖]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end

import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology
import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueContSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.SphereTools

/-!
# Monotonicity of Canonical 3-Mark Maps on Nodal Curves

Proves that for any genus-0 marked nodal curve `M` and any map `u : M.curve.C → AN.RiemannSphere`
satisfying `IsThreeMarkMap M t u`:
1. Each connected component of `M.curve.N` is clopen and `ConnectedComponents M.curve.N` is finite.
2. On the unique median component `K`, `u ∘ M.curve.ν` restricts to a homeomorphism onto
   `AN.RiemannSphere` (via the complex open mapping theorem).
3. For every connected subset `D ⊆ AN.RiemannSphere`, the preimage `u ⁻¹' D` is connected in
   `M.curve.C` (by a finite closed-component partition argument using connectedness of `M.curve.C`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node

/-- Every connected component of a complex 1-manifold is open. -/
lemma isOpen_connectedComponent_of_charted {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (x : X) : IsOpen (connectedComponent x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let e := chartAt ℂ y
  have hy_tgt : e y ∈ e.target := e.map_source (mem_chart_source ℂ y)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e y) hy_tgt
  have hconn : IsConnected (e.symm '' Metric.ball (e y) r) :=
    (convex_ball (e y) r).isConnected ⟨e y, Metric.mem_ball_self hr⟩ |>.image e.symm
      (e.continuousOn_symm.mono hball)
  have hy_mem : y ∈ e.symm '' Metric.ball (e y) r :=
    ⟨e y, Metric.mem_ball_self hr, e.left_inv (mem_chart_source ℂ y)⟩
  have hsub : e.symm '' Metric.ball (e y) r ⊆ connectedComponent x := by
    rw [connectedComponent_eq hy]
    exact hconn.isPreconnected.subset_connectedComponent hy_mem
  have hopen : IsOpen (e.symm '' Metric.ball (e y) r) := by
    have heq : e.symm '' Metric.ball (e y) r = e.source ∩ e ⁻¹' Metric.ball (e y) r := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e.map_target (hball hw), by simpa [e.right_inv (hball hw)] using hw⟩
      · rintro ⟨hzs, hzw⟩
        exact ⟨e z, hzw, e.left_inv hzs⟩
    rw [heq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  exact Filter.mem_of_superset (hopen.mem_nhds hy_mem) hsub

/-- Every connected component class `{x | mk x = K}` of `Γ.N` is clopen and compact. -/
lemma isOpen_componentSet (Γ : GW.NodalCurve) (K : ConnectedComponents Γ.N) :
    IsOpen {x : Γ.N | ConnectedComponents.mk x = K} := by
  induction K using Quotient.inductionOn with
  | h x₀ =>
    have heq : {x : Γ.N | ConnectedComponents.mk x = ⟦x₀⟧} = connectedComponent x₀ := by
      ext x
      exact ⟨fun h => (Quotient.exact h).symm ▸ mem_connectedComponent,
        fun h => Quotient.sound (connectedComponent_eq h).symm⟩
    rw [heq]
    exact isOpen_connectedComponent_of_charted x₀

lemma isClosed_componentSet (Γ : GW.NodalCurve) (K : ConnectedComponents Γ.N) :
    IsClosed {x : Γ.N | ConnectedComponents.mk x = K} := by
  induction K using Quotient.inductionOn with
  | h x₀ =>
    have heq : {x : Γ.N | ConnectedComponents.mk x = ⟦x₀⟧} = connectedComponent x₀ := by
      ext x
      exact ⟨fun h => (Quotient.exact h).symm ▸ mem_connectedComponent,
        fun h => Quotient.sound (connectedComponent_eq h).symm⟩
    rw [heq]
    exact isClosed_connectedComponent

lemma isConnected_componentSet (Γ : GW.NodalCurve) (K : ConnectedComponents Γ.N) :
    IsConnected {x : Γ.N | ConnectedComponents.mk x = K} := by
  induction K using Quotient.inductionOn with
  | h x₀ =>
    have heq : {x : Γ.N | ConnectedComponents.mk x = ⟦x₀⟧} = connectedComponent x₀ := by
      ext x
      exact ⟨fun h => (Quotient.exact h).symm ▸ mem_connectedComponent,
        fun h => Quotient.sound (connectedComponent_eq h).symm⟩
    rw [heq]
    exact isConnected_connectedComponent

/-- A compact nodal curve's normalization has finitely many connected components. -/
lemma finite_connectedComponents (Γ : GW.NodalCurve) : Finite (ConnectedComponents Γ.N) := by
  have hcov : (Set.univ : Set Γ.N) ⊆ ⋃ K : ConnectedComponents Γ.N,
      {x : Γ.N | ConnectedComponents.mk x = K} :=
    fun x _ => Set.mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun K : ConnectedComponents Γ.N => {x : Γ.N | ConnectedComponents.mk x = K})
    (fun K => isOpen_componentSet Γ K) hcov
  haveI : Finite (s : Set (ConnectedComponents Γ.N)) := s.finite_toSet.to_subtype
  have hsurj : Function.Surjective (fun K : (s : Set (ConnectedComponents Γ.N)) => K.1) := by
    intro K
    induction K using Quotient.inductionOn with
    | h x =>
      have hx := hs (Set.mem_univ x)
      simp only [Set.mem_iUnion] at hx
      obtain ⟨K', hK's, hK'eq⟩ := hx
      exact ⟨⟨K', hK's⟩, hK'eq.symm⟩
  exact Finite.of_surjective _ hsurj

/-- `AN.RiemannSphere` is connected (being the closure of `OnePoint.some '' univ`). -/
lemma connectedSpace_riemannSphere : ConnectedSpace AN.RiemannSphere := by
  have h1 : IsPreconnected (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image OnePoint.some OnePoint.continuous_coe.continuousOn
  have hcl : closure (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    induction x using OnePoint.rec with
    | coe z => exact subset_closure ⟨z, rfl⟩
    | infty =>
      have hseq : Tendsto (fun n : ℕ => (OnePoint.some (n : ℂ) : AN.RiemannSphere))
          atTop (𝓝 OnePoint.infty) := by
        have hcoc : Tendsto (fun n : ℕ => (n : ℂ)) atTop (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, Filter.tendsto_def]
          intro S hS
          rw [Filter.mem_cocompact] at hS
          obtain ⟨K, hKc, hKsub⟩ := hS
          obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
          obtain ⟨N, hN⟩ := exists_nat_gt R
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          apply hKsub
          intro hmem
          have hle := hR hmem
          simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_natCast] at hle
          have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact OnePoint.tendsto_coe_infty.comp hcoc
      exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n => ⟨(n : ℂ), rfl⟩)
  exact { isPreconnected_univ := by rw [← hcl]; exact h1.closure, toNonempty := ⟨OnePoint.infty⟩ }

/-- On an open connected component `S_K` of a complex 1-manifold, an injective holomorphic map
into `AN.RiemannSphere` has open image. -/
lemma isOpen_image_of_injOn_contMDiff {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] {f : N → AN.RiemannSphere}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) {S : Set N} (hS : IsOpen S)
    (hinj : Set.InjOn f S) : IsOpen (f '' S) := by
  haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxS, rfl⟩
  let ψ := sphereToZero (f x)
  let e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hxt : e x ∈ e.target := e.map_source hxs
  have hcont_symm : ContinuousAt e.symm (e x) := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hxt)
  have hcont_comp : ContinuousAt (fun w => ψ (f (e.symm w))) (e x) := by
    have h1 : ContinuousAt (ψ ∘ f) (e.symm (e x)) :=
      (ψ.contMDiff.continuous.comp hf.continuous).continuousAt
    exact h1.comp hcont_symm
  have h0_eq : ψ (f (e.symm (e x))) = OnePoint.some 0 := by
    rw [e.left_inv hxs]; exact sphereToZero_self (f x)
  have hmem_nhds : {w : ℂ | w ∈ e.target ∧ e.symm w ∈ S ∧ ψ (f (e.symm w)) ≠ OnePoint.infty} ∈ 𝓝 (e x) := by
    filter_upwards [e.open_target.mem_nhds hxt,
      hcont_symm.preimage_mem_nhds (hS.mem_nhds (by simpa [e.left_inv hxs] using hxS)),
      hcont_comp.preimage_mem_nhds (isOpen_ne_infty.mem_nhds (by rw [h0_eq]; exact OnePoint.coe_ne_infty 0))]
      with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hmem_nhds
  let g : ℂ → ℂ := fun w => AN.RiemannSphere.toC (ψ (f (e.symm w)))
  have hg_an : AnalyticAt ℂ g (e x) := by
    have hcm_symm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e x) :=
      contMDiffAt_chart_symm_c hxt
    have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => ψ (f (e.symm w))) (e x) :=
      (ψ.contMDiff (f (e.symm (e x)))).comp (e x) ((hf (e.symm (e x))).comp (e x) hcm_symm)
    exact analyticAt_toC_of_contMDiffAt hcm (by rw [h0_eq]; exact OnePoint.coe_ne_infty 0)
  have hg_nc : ¬ g =ᶠ[𝓝 (e x)] fun _ => g (e x) := by
    intro hconst
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hconst
    set r' : ℝ := min r ρ / 2
    have hr'_def : r' = min r ρ / 2 := rfl
    have hr' : 0 < r' := by positivity
    set w : ℂ := e x + (r' : ℂ)
    have hw_r : w ∈ Metric.ball (e x) r := by
      simp only [Metric.mem_ball, dist_eq_norm, w, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr']
      linarith [min_le_left r ρ, hr'_def]
    have hw_ρ : w ∈ Metric.ball (e x) ρ := by
      simp only [Metric.mem_ball, dist_eq_norm, w, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr']
      linarith [min_le_right r ρ, hr'_def]
    have hgw : g w = g (e x) := hρsub hw_ρ
    have hne_w : ψ (f (e.symm w)) ≠ OnePoint.infty := (hrsub hw_r).2.2
    have hne_0 : ψ (f (e.symm (e x))) ≠ OnePoint.infty := by rw [h0_eq]; exact OnePoint.coe_ne_infty 0
    have hψeq : ψ (f (e.symm w)) = ψ (f (e.symm (e x))) :=
      riemannSphere_eq_of_toC_eq hne_w hne_0 hgw
    have hfeq : f (e.symm w) = f x := by
      rw [e.left_inv hxs] at hψeq
      exact ψ.injective hψeq
    have hxe : e.symm w = x := hinj (hrsub hw_r).2.1 hxS hfeq
    have hweq : w = e x := by
      have := congrArg e hxe
      rwa [e.right_inv (hrsub hw_r).1] at this
    have : (r' : ℂ) = 0 := by
      have := sub_eq_zero.2 hweq
      simpa [w] using this
    exact hr'.ne' (Complex.ofReal_eq_zero.1 this)
  have hmap : 𝓝 (g (e x)) ≤ Filter.map g (𝓝 (e x)) :=
    (hg_an.eventually_constant_or_nhds_le_map_nhds).resolve_left hg_nc
  have him_nhds : g '' Metric.ball (e x) r ∈ 𝓝 (0 : ℂ) := by
    have h0 : g (e x) = 0 := by simp [g, h0_eq]
    rw [← h0]
    exact hmap (Filter.image_mem_map (Metric.ball_mem_nhds (e x) hr))
  have htoC_cont : ContinuousAt (fun y : AN.RiemannSphere => AN.RiemannSphere.toC (ψ y)) (f x) := by
    have h1 : ContinuousAt AN.RiemannSphere.chart0 (ψ (f x)) :=
      AN.RiemannSphere.chart0.continuousOn.continuousAt
        (AN.RiemannSphere.chart0.open_source.mem_nhds
          ((AN.RiemannSphere.mem_chart0_source _).2 (by rw [sphereToZero_self]; exact OnePoint.coe_ne_infty 0)))
    exact h1.comp ψ.contMDiff.continuous.continuousAt
  have hpre1 : (fun y => AN.RiemannSphere.toC (ψ y)) ⁻¹' (g '' Metric.ball (e x) r) ∈ 𝓝 (f x) :=
    htoC_cont.preimage_mem_nhds (by rw [sphereToZero_self]; exact him_nhds)
  have hpre2 : {y : AN.RiemannSphere | ψ y ≠ OnePoint.infty} ∈ 𝓝 (f x) :=
    ψ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ne_infty.mem_nhds (by rw [sphereToZero_self]; exact OnePoint.coe_ne_infty 0))
  filter_upwards [hpre1, hpre2] with y ⟨w, hw, hgw⟩ hyne
  refine ⟨e.symm w, (hrsub hw).2.1, ?_⟩
  exact ψ.injective (riemannSphere_eq_of_toC_eq (hrsub hw).2.2 hyne hgw)

/-- On the median component `K` of `IsThreeMarkMap M t u`, `u ∘ M.curve.ν` restricts to a
homeomorphism `{x | mk x = K} ≃ₜ AN.RiemannSphere`. -/
lemma isThreeMarkMap_median_homeo {n : ℕ} {M : GW.MarkedCurve 0 n} {t : MarkTriple n}
    {u : M.curve.C → AN.RiemannSphere} (hu : IsThreeMarkMap M t u)
    {K : ConnectedComponents M.curve.N}
    (hinj : Set.InjOn (u ∘ M.curve.ν) {x | ConnectedComponents.mk x = K}) :
    ∃ eK : ({x : M.curve.N | ConnectedComponents.mk x = K} : Type) ≃ₜ AN.RiemannSphere,
      ∀ x, eK x = u (M.curve.ν x.1) := by
  haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
  let S : Set M.curve.N := {x | ConnectedComponents.mk x = K}
  have hS_open : IsOpen S := isOpen_componentSet M.curve K
  have hS_closed : IsClosed S := isClosed_componentSet M.curve K
  have hS_comp : IsCompact S := hS_closed.isCompact
  have hS_ne : S.Nonempty := (isConnected_componentSet M.curve K).nonempty
  have him_open : IsOpen ((u ∘ M.curve.ν) '' S) :=
    isOpen_image_of_injOn_contMDiff hu.2.1 hS_open hinj
  have him_closed : IsClosed ((u ∘ M.curve.ν) '' S) :=
    (hS_comp.image hu.2.1.continuous).isClosed
  have him_univ : (u ∘ M.curve.ν) '' S = Set.univ := by
    haveI := connectedSpace_riemannSphere
    exact IsClopen.eq_univ ⟨him_closed, him_open⟩ (hS_ne.image _)
  let fS : S → AN.RiemannSphere := fun x => u (M.curve.ν x.1)
  have hfS_bij : Function.Bijective fS := by
    refine ⟨fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy), fun z => ?_⟩
    have hz : z ∈ (u ∘ M.curve.ν) '' S := by rw [him_univ]; trivial
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨⟨x, hx⟩, rfl⟩
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 hS_comp
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fS hfS_bij)
    (hu.2.1.continuous.comp continuous_subtype_val), fun _ => rfl⟩

/-- **Monotonicity of `IsThreeMarkMap`**: the preimage of any connected subset of `AN.RiemannSphere`
under a canonical 3-mark map `u : M.curve.C → AN.RiemannSphere` is connected in `M.curve.C`. -/
theorem isThreeMarkMap_preimage_isConnected {n : ℕ} {M : GW.MarkedCurve 0 n} {t : MarkTriple n}
    {u : M.curve.C → AN.RiemannSphere} (hu : IsThreeMarkMap M t u)
    {D : Set AN.RiemannSphere} (hD : IsConnected D) :
    IsConnected (u ⁻¹' D) := by
  letI : CompactSpace M.curve.C := M.curve.compactSpace_C
  letI : T2Space M.curve.C := M.curve.t2Space_C
  letI : ConnectedSpace M.curve.C := M.curve.connected
  obtain ⟨K, ⟨hinj, hconst⟩, _⟩ := hu.2.2.2.2.2
  obtain ⟨eK, heK⟩ := isThreeMarkMap_median_homeo hu hinj
  let B₀ : Set M.curve.C := (fun x : {x : M.curve.N | ConnectedComponents.mk x = K} => M.curve.ν x.1) ''
    (eK.symm '' D)
  have hB₀_sub : B₀ ⊆ u ⁻¹' D := by
    rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    change u (M.curve.ν (eK.symm d).1) ∈ D
    rw [← heK, eK.apply_symm_apply]
    exact hd
  have hB₀_conn : IsConnected B₀ :=
    (hD.image eK.symm eK.symm.continuous.continuousOn).image _
      (M.curve.isQuotientMap.continuous.comp continuous_subtype_val).continuousOn
  refine ⟨hB₀_conn.nonempty.mono hB₀_sub, ?_⟩
  -- Prove `IsPreconnected (u ⁻¹' D)` via a closed partition of `M.curve.C`!
  intro U₁ U₂ hU₁ hU₂ hcov hne1 hne2
  -- Since `B₀ ⊆ u ⁻¹' D ⊆ U₁ ∪ U₂` is connected, `B₀` cannot be split disjointly.
  by_contra hdisj_inter
  have hdisj : Disjoint (u ⁻¹' D ∩ U₁) (u ⁻¹' D ∩ U₂) := by
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    exact hdisj_inter ⟨x, hx1.1, hx1.2, hx2.2⟩
  -- One of `U₁, U₂` meets `B₀`; WLOG `B₀ ⊆ U₁` (if `B₀` meets both, `B₀ ⊆ u ⁻¹' D` gives a point in `U₁ ∩ U₂`!).
  have hB0_cases : B₀ ⊆ U₁ ∨ B₀ ⊆ U₂ := by
    by_contra hboth
    rw [not_or] at hboth
    obtain ⟨hnot1, hnot2⟩ := hboth
    rw [Set.not_subset] at hnot1 hnot2
    obtain ⟨x₁, hx1B, hx1U⟩ := hnot1
    obtain ⟨x₂, hx2B, hx2U⟩ := hnot2
    have hx1_2 : x₁ ∈ U₂ := (hcov (hB₀_sub hx1B)).resolve_left hx1U
    have hx2_1 : x₂ ∈ U₁ := (hcov (hB₀_sub hx2B)).resolve_right hx2U
    obtain ⟨z, hzB, hz1, hz2⟩ := hB₀_conn.isPreconnected U₁ U₂ hU₁ hU₂
      (fun x hx => hcov (hB₀_sub hx)) ⟨x₂, hx2B, hx2_1⟩ ⟨x₁, hx1B, hx1_2⟩
    exact hdisj_inter ⟨z, hB₀_sub hzB, hz1, hz2⟩
  -- Helper: given `B₀ ⊆ V₁` and `u ⁻¹' D ∩ V₂` nonempty (with `V₁, V₂` open, `u ⁻¹' D ⊆ V₁ ∪ V₂`,
  -- and `u ⁻¹' D ∩ (V₁ ∩ V₂) = ∅`), derive a contradiction from `ConnectedSpace M.curve.C`!
  have hcontra : ∀ (V₁ V₂ : Set M.curve.C), IsOpen V₁ → IsOpen V₂ →
      u ⁻¹' D ⊆ V₁ ∪ V₂ → B₀ ⊆ V₁ → (u ⁻¹' D ∩ V₂).Nonempty →
      ¬ (u ⁻¹' D ∩ (V₁ ∩ V₂)).Nonempty → False := by
    intro V₁ V₂ hV₁ hV₂ hVcov hB₀V₁ ⟨y₂, hy₂D, hy₂V₂⟩ hVdisj
    have hfin := finite_connectedComponents M.curve
    letI : Fintype (ConnectedComponents M.curve.N) := Fintype.ofFinite _
    let P2 : ConnectedComponents M.curve.N → Prop := fun K' =>
      K' ≠ K ∧ M.curve.ν '' {x | ConnectedComponents.mk x = K'} ⊆ V₂ ∧
      u '' (M.curve.ν '' {x | ConnectedComponents.mk x = K'}) ⊆ D
    let C₂ : Set M.curve.C := ⋃ (K' : ConnectedComponents M.curve.N) (_ : P2 K'),
      M.curve.ν '' {x | ConnectedComponents.mk x = K'}
    let C₁ : Set M.curve.C := (M.curve.ν '' {x | ConnectedComponents.mk x = K}) ∪
      ⋃ (K' : ConnectedComponents M.curve.N) (_ : K' ≠ K ∧ ¬ P2 K'),
        M.curve.ν '' {x | ConnectedComponents.mk x = K'}
    have hcomp_closed : ∀ K' : ConnectedComponents M.curve.N,
        IsClosed (M.curve.ν '' {x | ConnectedComponents.mk x = K'}) := fun K' =>
      ((isClosed_componentSet M.curve K').isCompact.image M.curve.isQuotientMap.continuous).isClosed
    have hC₂_closed : IsClosed C₂ := by
      classical
      have : C₂ = ⋃ K' ∈ (↑(Finset.univ.filter fun K' => P2 K') : Set (ConnectedComponents M.curve.N)),
          M.curve.ν '' {x | ConnectedComponents.mk x = K'} := by
        ext z; simp [C₂]
      rw [this]
      exact (Finset.finite_toSet _).isClosed_biUnion fun K' _ => hcomp_closed K'
    have hC₁_closed : IsClosed C₁ := by
      classical
      have : C₁ = (M.curve.ν '' {x | ConnectedComponents.mk x = K}) ∪
          ⋃ K' ∈ (↑(Finset.univ.filter fun K' => K' ≠ K ∧ ¬ P2 K') : Set (ConnectedComponents M.curve.N)),
            M.curve.ν '' {x | ConnectedComponents.mk x = K'} := by
        ext z; simp [C₁]
      rw [this]
      exact (hcomp_closed K).union ((Finset.finite_toSet _).isClosed_biUnion fun K' _ => hcomp_closed K')
    have hC_cov : C₁ ∪ C₂ = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro z
      obtain ⟨x, rfl⟩ := M.curve.ν_surjective z
      set K' := ConnectedComponents.mk x
      by_cases hK' : K' = K
      · exact Or.inl (Or.inl ⟨x, hK', rfl⟩)
      · by_cases hP : P2 K'
        · exact Or.inr (Set.mem_iUnion.2 ⟨K', Set.mem_iUnion.2 ⟨hP, ⟨x, rfl, rfl⟩⟩⟩)
        · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨K', Set.mem_iUnion.2 ⟨⟨hK', hP⟩, ⟨x, rfl, rfl⟩⟩⟩))
    have hC₁_ne : C₁.Nonempty := by
      obtain ⟨x, hx⟩ := (isConnected_componentSet M.curve K).nonempty
      exact ⟨M.curve.ν x, Or.inl ⟨x, hx, rfl⟩⟩
    have hC₂_ne : C₂.Nonempty := by
      obtain ⟨x₂, hx₂⟩ := M.curve.ν_surjective y₂
      set K₂ := ConnectedComponents.mk x₂
      have hK₂_ne : K₂ ≠ K := by
        intro heq
        have hy₂_B0 : y₂ ∈ B₀ := by
          refine ⟨⟨x₂, heq⟩, ⟨u y₂, hy₂D, ?_⟩, hx₂⟩
          apply eK.injective
          rw [eK.apply_symm_apply, heK, hx₂]
        exact hVdisj ⟨y₂, hy₂D, hB₀V₁ hy₂_B0, hy₂V₂⟩
      have hu_in_D : u '' (M.curve.ν '' {x | ConnectedComponents.mk x = K₂}) ⊆ D := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [hconst K₂ hK₂_ne x x₂ hx rfl, hx₂]
        exact hy₂D
      have hsub_V2 : M.curve.ν '' {x | ConnectedComponents.mk x = K₂} ⊆ V₂ := by
        have hconn_im := (isConnected_componentSet M.curve K₂).image M.curve.ν
          M.curve.isQuotientMap.continuous.continuousOn
        have hsub_uD : M.curve.ν '' {x | ConnectedComponents.mk x = K₂} ⊆ u ⁻¹' D :=
          fun z hz => hu_in_D ⟨z, hz, rfl⟩
        intro z hz
        by_contra hz2
        have hz1 : z ∈ V₁ := (hVcov (hsub_uD hz)).resolve_right hz2
        obtain ⟨w, hw, hw1, hw2⟩ := hconn_im.isPreconnected V₁ V₂ hV₁ hV₂
          (fun w hw => hVcov (hsub_uD hw)) ⟨z, hz, hz1⟩ ⟨y₂, ⟨x₂, rfl, hx₂⟩, hy₂V₂⟩
        exact hVdisj ⟨w, hsub_uD hw, hw1, hw2⟩
      exact ⟨y₂, Set.mem_iUnion.2 ⟨K₂, Set.mem_iUnion.2 ⟨⟨hK₂_ne, hsub_V2, hu_in_D⟩, ⟨x₂, rfl, hx₂⟩⟩⟩⟩
    have hC_disj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [C₂, Set.mem_iUnion] at hz2
      obtain ⟨K₂, ⟨hK₂_ne, hK₂_V2, hK₂_D⟩, x₂, hx₂K, hx₂z⟩ := hz2
      have hzV2 : z ∈ V₂ := hK₂_V2 ⟨x₂, hx₂K, hx₂z⟩
      have hzuD : u z ∈ D := hK₂_D ⟨z, ⟨x₂, hx₂K, hx₂z⟩, rfl⟩
      rcases hz1 with ⟨x, hxK, hxz⟩ | hz1'
      · have hzB0 : z ∈ B₀ := by
          refine ⟨⟨x, hxK⟩, ⟨u z, hzuD, ?_⟩, hxz⟩
          apply eK.injective
          rw [eK.apply_symm_apply, heK, hxz]
        exact hVdisj ⟨z, hzuD, hB₀V₁ hzB0, hzV2⟩
      · simp only [Set.mem_iUnion] at hz1'
        obtain ⟨K₁, ⟨hK₁_ne, hnotP⟩, x₁, hx₁K, hx₁z⟩ := hz1'
        have hu₁ : u '' (M.curve.ν '' {x | ConnectedComponents.mk x = K₁}) ⊆ D := by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          rw [hconst K₁ hK₁_ne x x₁ hx hx₁K, hx₁z]
          exact hzuD
        have hV₂₁ : M.curve.ν '' {x | ConnectedComponents.mk x = K₁} ⊆ V₂ := by
          have hconn_im := (isConnected_componentSet M.curve K₁).image M.curve.ν
            M.curve.isQuotientMap.continuous.continuousOn
          have hsub_uD : M.curve.ν '' {x | ConnectedComponents.mk x = K₁} ⊆ u ⁻¹' D :=
            fun w hw => hu₁ ⟨w, hw, rfl⟩
          intro w hw
          by_contra hw2
          have hw1 : w ∈ V₁ := (hVcov (hsub_uD hw)).resolve_right hw2
          obtain ⟨q, hq, hq1, hq2⟩ := hconn_im.isPreconnected V₁ V₂ hV₁ hV₂
            (fun q hq => hVcov (hsub_uD hq)) ⟨w, hw, hw1⟩ ⟨z, ⟨x₁, hx₁K, hx₁z⟩, hzV2⟩
          exact hVdisj ⟨q, hsub_uD hq, hq1, hq2⟩
        exact hnotP ⟨hK₁_ne, hV₂₁, hu₁⟩
    -- `C₁` is clopen, nonempty, and proper (disjoint from nonempty `C₂`), contradicting `ConnectedSpace M.curve.C`!
    have hC₁_open : IsOpen C₁ := by
      have heq : C₁ = C₂ᶜ := by
        ext z
        constructor
        · intro hz1 hz2; exact Set.disjoint_left.1 hC_disj hz1 hz2
        · intro hz2
          have : z ∈ C₁ ∪ C₂ := by rw [hC_cov]; trivial
          exact this.resolve_right hz2
      rw [heq]
      exact hC₂_closed.isOpen_compl
    have hC₁_univ : C₁ = Set.univ := IsClopen.eq_univ ⟨hC₁_closed, hC₁_open⟩ hC₁_ne
    obtain ⟨z, hz2⟩ := hC₂_ne
    exact Set.disjoint_left.1 hC_disj (by rw [hC₁_univ]; trivial) hz2
  rcases hB0_cases with hB1 | hB2
  · exact hcontra U₁ U₂ hU₁ hU₂ hcov hB1 hne2 hdisj_inter
  · exact hcontra U₂ U₁ hU₂ hU₁ (by rwa [Set.union_comm]) hB2 hne1
      (fun ⟨x, hx, hx2, hx1⟩ => hdisj_inter ⟨x, hx, hx1, hx2⟩)

/-- Evaluation of `canonicalCrossRatioPt` on `P.total (P.realise b x).val`. -/
lemma canonicalCrossRatioPt_total_realise (hEU : ThreeMarkMapExistsUnique) {n : ℕ} (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n) (b : P.B) (x : (P.obj b).val.curve.C) :
    canonicalCrossRatioPt hEU n hn t (P.total (P.realise b x).val) =
      canonicalThreeMarkMap hEU hn (P.obj b) t x := by
  have h : ∀ (y : P.T) (hy : P.F.proj y = b) (x : (P.obj b).val.curve.C),
      (P.realise b x).val = y →
      canonicalCrossRatioPt hEU n hn t (P.total y) = canonicalThreeMarkMap hEU hn (P.obj b) t x := by
    rintro y rfl x hxy
    change canonicalThreeMarkMap hEU hn (P.obj (P.F.proj y)) t
      ((P.realise (P.F.proj y)).symm ⟨y, rfl⟩) = _
    congr 1
    exact (P.realise (P.F.proj y)).symm_apply_eq.2 (Subtype.ext hxy.symm)
  exact h (P.realise b x).val (P.realise b x).property x rfl

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node

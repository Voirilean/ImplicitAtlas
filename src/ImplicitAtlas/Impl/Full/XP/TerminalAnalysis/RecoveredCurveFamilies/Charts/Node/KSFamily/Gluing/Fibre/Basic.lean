import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Specs.Full.DM.CurveIsomorphismClasses
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Stable

/-!
# The plumbed fibre is a stable marked curve of genus `g`

Plumbing the nodes `node e` (`e : E`) of a stable marked nodal curve `A` produces a curve `Γ`
whose normalization `Γ.N` is obtained from the normalization of `A` by removing small discs
around the two branches of each plumbed node and gluing in the annuli `h e`.  We show that the
marks of `Γ` are legal, that the arithmetic genus is unchanged and that `Γ` is stable
(Arbarello–Cornalba–Griffiths II, Ch. X–XI; Pardon, appendix on plumbing).

Every connected component `L` of `Γ.N` receives a set of components `K` of the normalization of
`A`, and the plumbing formula for the first Betti number, applied to `L`, gives
`2 g_L - 2 = ∑ (2 g_K - 2) + 2 |E_L|`, while the special points satisfy
`|S_L| = ∑ |S_K| - 2 |E_L|`.  Summing the first identity gives the genus formula, and adding the
two shows that no component of `Γ.N` is unstable.  Finiteness of automorphisms follows from the
finiteness of automorphisms of stable pointed compact Riemann surfaces.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

/-! ## Topological preliminaries -/

/-- A map into an open submanifold is smooth once its composite with the inclusion is. -/
theorem plumbFibre_contMDiffOn_of_val {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    (U : TopologicalSpace.Opens N) {F : M → U} {s : Set M}
    (h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (F x : N)) s) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F s := by
  intro x hx
  have h1 := contMDiffWithinAt_iff_target.1 (h x hx)
  refine contMDiffWithinAt_iff_target.2 ⟨?_, ?_⟩
  · exact (Topology.IsInducing.subtypeVal.continuousWithinAt_iff).2 h1.1
  · exact h1.2

/-- The fibres of the component map of a locally connected space are open. -/
theorem plumbFibre_isOpen_fibre {Z : Type} [TopologicalSpace Z] [LocallyConnectedSpace Z]
    (K : ConnectedComponents Z) : IsOpen (ConnectedComponents.mk ⁻¹' {K} : Set Z) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  rw [connectedComponents_preimage_singleton]
  exact isOpen_connectedComponent

theorem plumbFibre_isClosed_fibre {Z : Type} [TopologicalSpace Z]
    (K : ConnectedComponents Z) : IsClosed (ConnectedComponents.mk ⁻¹' {K} : Set Z) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

theorem plumbFibre_isConnected_fibre {Z : Type} [TopologicalSpace Z]
    (K : ConnectedComponents Z) : IsConnected (ConnectedComponents.mk ⁻¹' {K} : Set Z) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

theorem plumbFibre_discrete (Z : Type) [TopologicalSpace Z] [LocallyConnectedSpace Z] :
    DiscreteTopology (ConnectedComponents Z) := by
  refine singletons_open_iff_discrete.1 fun K => ?_
  rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage]
  exact plumbFibre_isOpen_fibre K

/-- Counting components through a surjection onto a discrete space with preconnected fibres. -/
theorem plumbFibre_card_components {Z J : Type} [TopologicalSpace Z] [TopologicalSpace J]
    [DiscreteTopology J] (g : Z → J) (hg : Continuous g) (hs : Function.Surjective g)
    (hc : ∀ j, IsPreconnected (g ⁻¹' {j})) :
    Nat.card (ConnectedComponents Z) = Nat.card J := by
  refine Nat.card_eq_of_bijective hg.connectedComponentsLift ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [hg.connectedComponentsLift_apply_coe, hg.connectedComponentsLift_apply_coe] at hab
    rw [ConnectedComponents.coe_eq_coe']
    exact (hc (g b)).subset_connectedComponent (x := b) rfl hab
  · intro j
    obtain ⟨z, hz⟩ := hs j
    exact ⟨ConnectedComponents.mk z, by rw [← hz]; exact hg.connectedComponentsLift_apply_coe z⟩

/-- Round annuli in the plane are preconnected. -/
theorem plumbFibre_annulus_preconnected (r R : ℝ) (hr : 0 ≤ r) :
    IsPreconnected {x : ℂ | r < ‖x‖ ∧ ‖x‖ < R} := by
  have e : {x : ℂ | r < ‖x‖ ∧ ‖x‖ < R} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
        (Set.Ioo r R ×ˢ Set.univ) := by
    ext x
    constructor
    · intro hx
      refine ⟨(‖x‖, Complex.arg x), ⟨hx, trivial⟩, ?_⟩
      show (‖x‖ : ℂ) * Complex.exp (Complex.arg x * Complex.I) = x
      rw [Complex.norm_eq_abs]
      exact Complex.abs_mul_exp_arg_mul_I x
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have : ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hr.trans ht.1.le)]
      show r < ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ ∧ _
      rw [this]
      exact ht
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (by fun_prop : Continuous fun q : ℝ × ℝ =>
      (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)).continuousOn

/-- The first Betti number of a component of the normalization is twice its genus. -/
theorem plumbFibre_finrank_component (Γ : NodalCurve) (K : ConnectedComponents Γ.N) :
    FiniteDimensional ℚ (VFC.HQ 1 ↥(ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)) ∧
      Module.finrank ℚ (VFC.HQ 1 ↥(ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)) =
        2 * Γ.componentGenus K := by
  have : LocallyConnectedSpace Γ.N := ChartedSpace.locallyConnectedSpace ℂ Γ.N
  let U : TopologicalSpace.Opens Γ.N := ⟨_, plumbFibre_isOpen_fibre K⟩
  have : CompactSpace U :=
    isCompact_iff_compactSpace.1 (plumbFibre_isClosed_fibre K).isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 (plumbFibre_isConnected_fibre K)
  have h := ImplicitAtlas.Full.DM.Impl.Deformation.holDiff_finrank U
  have hfin : FiniteDimensional ℚ (VFC.HQ 1 U) :=
    ImplicitAtlas.Full.DM.Impl.RiemannPeriods.finite_H1 (M := U)
  refine ⟨hfin, ?_⟩
  change Module.finrank ℚ (VFC.HQ 1 U) = 2 * (Module.finrank ℚ (VFC.HQ 1 U) / 2)
  rw [h.2]
  omega

/-! ## The plumbed fibre -/

theorem plumbedFibreStable :
    ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n) (Γ : NodalCurve) (mark : Fin n → Γ.C)
      (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
      [IsManifold 𝓘(ℂ, ℂ) ω X] (τ : A.val.curve.N ≃ₜ X) (E : Type) [Fintype E]
      (node : E → A.val.curve.C) (p : E × Bool → A.val.curve.N)
      (u : E × Bool → PartialHomeomorph X ℂ) (ρ : ℝ) (s : E → ℂ) (f : X → Γ.N)
      (h : E → ℂ → Γ.N),
      Function.Injective node → Function.Injective p →
      (∀ e b, A.val.curve.ν (p (e, b)) = node e) →
      0 < ρ →
      (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k) (u k).source) →
      (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k).symm (u k).target) →
      (∀ k, Metric.closedBall 0 ρ ⊆ (u k).target) →
      (∀ k, τ (p k) ∈ (u k).source ∧ u k (τ (p k)) = 0) →
      Pairwise (fun k k' => Disjoint ((u k).symm '' Metric.closedBall 0 ρ)
        ((u k').symm '' Metric.closedBall 0 ρ)) →
      (∀ e, s e ≠ 0) → (∀ e, ‖s e‖ < ρ ^ 2 / 4) →
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ →
      Set.InjOn f (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ →
      (∀ U ⊆ (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ, IsOpen U → IsOpen (f '' U)) →
      (∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e) {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) →
      (∀ e, Set.InjOn (h e) {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) →
      (∀ e, ∀ U ⊆ {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}, IsOpen U → IsOpen (h e '' U)) →
      (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e x = f ((u (e, true)).symm x)) →
      (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e (s e / x) = f ((u (e, false)).symm x)) →
      f '' (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ ∪
        (⋃ e, h e '' {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) = Set.univ →
      (∀ e x, ‖s e‖ / ρ < ‖x‖ → ‖x‖ ≤ ρ / 2 → ‖s e / x‖ ≤ ρ / 2 →
        h e x ∉ f '' (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ) →
      Pairwise (fun e e' => Disjoint (h e '' {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ})
        (h e' '' {x : ℂ | ‖s e'‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ})) →
      (∀ a, (a ∈ A.val.curve.branchPoints ∧ A.val.curve.ν a ∉ Set.range node) ∨
          A.val.curve.ν a ∈ Set.range A.val.mark →
        ∀ k, τ a ∉ (u k).symm '' Metric.closedBall 0 ρ) →
      (∀ y z : Γ.N, (y ≠ z ∧ Γ.ν y = Γ.ν z) ↔ ∃ a b, A.val.curve.Paired a b ∧
        A.val.curve.ν a ∉ Set.range node ∧ y = f (τ a) ∧ z = f (τ b)) →
      (∀ i a, A.val.curve.ν a = A.val.mark i → mark i = Γ.ν (f (τ a))) →
      ∃ (hlegal : legalMarks Γ.ν mark) (hgen : Γ.arithmeticGenus = g),
        IsStable (markedRelation g n) ⟨Γ, mark, hlegal, hgen⟩ := by
  intro g n hgn A Γ mark X _ _ _ _ _ τ E _ node p u ρ s f h hnode hp hpν hρ hu huinv hcap hp0
    hpair hs hsρ hf hfi hfopen hh hhi hhopen houter hinner hcover hmiddle hpairAnn hmarked hchar
    hmark
  classical
  have : LocallyConnectedSpace Γ.N := ChartedSpace.locallyConnectedSpace ℂ Γ.N
  have : LocallyConnectedSpace A.val.curve.N :=
    ChartedSpace.locallyConnectedSpace ℂ A.val.curve.N
  have : DiscreteTopology (ConnectedComponents Γ.N) := plumbFibre_discrete _
  have : DiscreteTopology (ConnectedComponents A.val.curve.N) := plumbFibre_discrete _
  have : CompactSpace (ConnectedComponents Γ.N) := Quotient.compactSpace
  have : CompactSpace (ConnectedComponents A.val.curve.N) := Quotient.compactSpace
  have : Finite (ConnectedComponents Γ.N) := finite_of_compact_of_discrete
  have : Finite (ConnectedComponents A.val.curve.N) := finite_of_compact_of_discrete
  have : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  have : Fintype (ConnectedComponents A.val.curve.N) := Fintype.ofFinite _
  -- the removed half-discs
  obtain ⟨H, hH⟩ : ∃ H : Set X, H = ⋃ k, (u k).symm '' closedBall (0 : ℂ) (ρ / 2) := ⟨_, rfl⟩
  rw [← hH] at hf hfi hfopen hcover hmiddle
  have hsub : closedBall (0 : ℂ) (ρ / 2) ⊆ closedBall 0 ρ :=
    closedBall_subset_closedBall (by linarith)
  have hHclosed : IsClosed H := by
    rw [hH]
    refine isClosed_iUnion_of_finite fun k => ?_
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      ((u k).continuousOn_symm.mono (hsub.trans (hcap k)))).isClosed
  have hcut : ∀ k z, ρ / 2 < ‖z‖ → ‖z‖ ≤ ρ → (u k).symm z ∈ Hᶜ := by
    intro k z h1 h2 hz
    rw [hH] at hz
    obtain ⟨k', w, hw, hwz⟩ := mem_iUnion.1 hz
    have hzm : z ∈ closedBall (0 : ℂ) ρ := by simpa using h2
    have hwm : w ∈ closedBall (0 : ℂ) ρ := hsub hw
    by_cases hkk : k' = k
    · subst hkk
      have : w = z := (u k').symm.injOn (hcap k' hwm) (hcap k' hzm) hwz
      rw [this, mem_closedBall_zero_iff] at hw
      linarith
    · exact Set.disjoint_left.1 (hpair hkk) ⟨w, hwm, hwz⟩ ⟨z, hzm, rfl⟩
  -- the annuli and their components
  obtain ⟨Ann, hAnn⟩ : ∃ Ann : E → Set ℂ,
      Ann = fun e => {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ} := ⟨_, rfl⟩
  have hAm : ∀ e x, x ∈ Ann e ↔ ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ := fun e x => by rw [hAnn]; rfl
  replace hh : ∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e) (Ann e) := by rw [hAnn]; exact hh
  replace hhi : ∀ e, Set.InjOn (h e) (Ann e) := by rw [hAnn]; exact hhi
  replace hhopen : ∀ e, ∀ U ⊆ Ann e, IsOpen U → IsOpen (h e '' U) := by rw [hAnn]; exact hhopen
  replace hcover : f '' Hᶜ ∪ (⋃ e, h e '' Ann e) = Set.univ := by rw [hAnn]; exact hcover
  replace hpairAnn : Pairwise (fun e e' => Disjoint (h e '' Ann e) (h e' '' Ann e')) := by
    rw [hAnn]; exact hpairAnn
  have hsmall : ∀ e, ‖s e‖ / ρ < ρ / 4 := fun e => by
    rw [div_lt_iff₀ hρ]
    nlinarith [hsρ e]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℂ, x₀ = ((3 * ρ / 4 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hnx₀ : ‖x₀‖ = 3 * ρ / 4 := by
    rw [hx₀, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hx0 : ∀ e, x₀ ∈ Ann e := fun e => by
    rw [hAm, hnx₀]
    exact ⟨lt_trans (hsmall e) (by linarith), by linarith⟩
  have hAnnpc : ∀ e, IsPreconnected (Ann e) := fun e => by
    rw [hAnn]
    exact plumbFibre_annulus_preconnected _ _ (div_nonneg (norm_nonneg _) hρ.le)
  obtain ⟨c, hcdef⟩ : ∃ c : E → ConnectedComponents Γ.N,
      c = fun e => ConnectedComponents.mk (h e x₀) := ⟨_, rfl⟩
  have hc : ∀ e, ∀ x ∈ Ann e, ConnectedComponents.mk (h e x) = c e := by
    intro e x hx
    rw [hcdef]
    show ConnectedComponents.mk (h e x) = ConnectedComponents.mk (h e x₀)
    rw [ConnectedComponents.coe_eq_coe']
    exact ((hAnnpc e).image _ (hh e).continuousOn).subset_connectedComponent
      ⟨x₀, hx0 e, rfl⟩ ⟨x, hx, rfl⟩
  -- the map from `X` to the components of the plumbed normalization
  have hkx : ∀ x ∈ H, ∃ k, x ∈ (u k).symm '' ball (0 : ℂ) ρ := by
    intro x hx
    rw [hH] at hx
    obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 hx
    refine ⟨k, w, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : X → ConnectedComponents Γ.N, lam = fun x =>
      if hx : x ∈ H then c (hkx x hx).choose.1 else ConnectedComponents.mk (f x) := ⟨_, rfl⟩
  have hlam_cut : ∀ x, x ∉ H → lam x = ConnectedComponents.mk (f x) := fun x hx => by
    rw [hlam]; exact dif_neg hx
  have hlam_ball : ∀ k z, ‖z‖ < ρ → lam ((u k).symm z) = c k.1 := by
    intro k z hz
    by_cases hx : (u k).symm z ∈ H
    · have hk' := (hkx _ hx).choose_spec
      have he : (hkx _ hx).choose = k := by
        by_contra hne
        obtain ⟨w, hw, hwz⟩ := hk'
        exact Set.disjoint_left.1 (hpair hne) ⟨w, ball_subset_closedBall hw, hwz⟩
          ⟨z, by simpa using hz.le, rfl⟩
      rw [hlam]
      show (if hx : (u k).symm z ∈ H then c (hkx _ hx).choose.1
        else ConnectedComponents.mk (f ((u k).symm z))) = c k.1
      rw [dif_pos hx, he]
    · rw [hlam_cut _ hx]
      have hz2 : ρ / 2 < ‖z‖ := by
        by_contra hcon
        apply hx
        rw [hH]
        exact mem_iUnion.2 ⟨k, z, by simpa using not_lt.1 hcon, rfl⟩
      obtain ⟨e, b⟩ := k
      cases b
      · rw [← hinner e z hz2 hz]
        apply hc
        have hz0 : 0 < ‖z‖ := by linarith
        rw [hAm, norm_div]
        refine ⟨div_lt_div_of_pos_left (norm_pos_iff.2 (hs e)) hz0 hz, ?_⟩
        rw [div_lt_iff₀ hz0]
        nlinarith [hsρ e]
      · rw [← houter e z hz2 hz]
        apply hc
        rw [hAm]
        exact ⟨lt_trans (hsmall e) (by linarith), hz⟩
  have hlam_cont : Continuous lam := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ H
    · obtain ⟨k, z, hz, rfl⟩ := hkx x hx
      have hopen : IsOpen ((u k).symm '' ball (0 : ℂ) ρ) :=
        (u k).isOpen_image_symm_of_subset_target isOpen_ball
          (ball_subset_closedBall.trans (hcap k))
      have : lam =ᶠ[𝓝 ((u k).symm z)] fun _ => c k.1 := by
        filter_upwards [hopen.mem_nhds ⟨z, hz, rfl⟩] with y hy
        obtain ⟨w, hw, rfl⟩ := hy
        exact hlam_ball k w (by simpa using hw)
      exact continuousAt_const.congr this.symm
    · have : lam =ᶠ[𝓝 x] fun y => ConnectedComponents.mk (f y) := by
        filter_upwards [hHclosed.isOpen_compl.mem_nhds hx] with y hy
        exact hlam_cut y hy
      refine ContinuousAt.congr ?_ this.symm
      exact ConnectedComponents.continuous_coe.continuousAt.comp
        (hf.continuousOn.continuousAt (hHclosed.isOpen_compl.mem_nhds hx))
  have hlam_cl : ∀ k z, ‖z‖ ≤ ρ → lam ((u k).symm z) = c k.1 := by
    intro k z hz
    have hpc : IsPreconnected ((u k).symm '' closedBall (0 : ℂ) ρ) :=
      (convex_closedBall (0 : ℂ) ρ).isPreconnected.image _
        ((u k).continuousOn_symm.mono (hcap k))
    rw [← hlam_ball k 0 (by simpa using hρ)]
    exact (hpc.image lam hlam_cont.continuousOn).subsingleton
      ⟨_, ⟨z, by simpa using hz, rfl⟩, rfl⟩ ⟨_, ⟨0, by simpa using hρ.le, rfl⟩, rfl⟩
  have hpk : ∀ k, τ (p k) = (u k).symm 0 := fun k => by
    rw [← (hp0 k).2, (u k).left_inv (hp0 k).1]
  have hlam_p : ∀ k, lam (τ (p k)) = c k.1 := fun k => by
    rw [hpk]; exact hlam_cl k 0 (by simpa using hρ.le)
  -- the induced map on components
  have hlamτ : Continuous (lam ∘ τ) := hlam_cont.comp τ.continuous
  obtain ⟨φ, hφ⟩ : ∃ φ : ConnectedComponents A.val.curve.N → ConnectedComponents Γ.N,
      ∀ a, φ (ConnectedComponents.mk a) = lam (τ a) :=
    ⟨hlamτ.connectedComponentsLift, fun a => hlamτ.connectedComponentsLift_apply_coe a⟩
  have hφs : Function.Surjective φ := by
    intro L
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    have hy : y ∈ f '' Hᶜ ∪ ⋃ e, h e '' Ann e := by rw [hcover]; trivial
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · refine ⟨ConnectedComponents.mk (τ.symm x), ?_⟩
      rw [hφ, τ.apply_symm_apply]
      exact hlam_cut x hx
    · obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hy
      exact ⟨ConnectedComponents.mk (p (e, true)), by rw [hφ, hlam_p, hc e z hz]⟩
  -- special points of `A`
  have hfτ : ∀ a, (a ∈ A.val.curve.branchPoints ∧ A.val.curve.ν a ∉ Set.range node) ∨
      A.val.curve.ν a ∈ Set.range A.val.mark → τ a ∈ Hᶜ := by
    intro a ha hmem
    rw [hH] at hmem
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    exact hmarked a ha k (image_subset _ hsub hk)
  choose ma hma using fun i => A.val.curve.ν_surjective (A.val.mark i)
  have haM : ∀ i, τ (ma i) ∈ Hᶜ := fun i => hfτ (ma i) (Or.inr ⟨i, (hma i).symm⟩)
  have hanb : ∀ i, ma i ∉ A.val.curve.branchPoints := by
    rintro i ⟨b, hne, hb⟩
    exact A.val.legal.2 i ⟨ma i, b, hne, hma i, hb.symm.trans (hma i)⟩
  have hfaithful : ∀ i y, Γ.ν y = Γ.ν (f (τ (ma i))) → y = f (τ (ma i)) := by
    intro i y hy
    by_contra hne
    obtain ⟨a1, b1, hP, hn1, hy1, hz1⟩ := (hchar y (f (τ (ma i)))).1 ⟨hne, hy⟩
    have hb1 : τ b1 ∈ Hᶜ := hfτ b1 (Or.inl ⟨⟨a1, hP.1.symm, hP.2.symm⟩, hP.2 ▸ hn1⟩)
    have : ma i = b1 := τ.injective (hfi (haM i) hb1 hz1)
    apply hanb i
    rw [this]
    exact ⟨a1, hP.1.symm, hP.2.symm⟩
  have hmk : ∀ i, mark i = Γ.ν (f (τ (ma i))) := fun i => hmark i (ma i) (hma i)
  have hlegal : legalMarks Γ.ν mark := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h1 : f (τ (ma j)) = f (τ (ma i)) := hfaithful i _ (by rw [← hmk j, ← hmk i, hij])
      have h2 : ma j = ma i := τ.injective (hfi (haM j) (haM i) h1)
      exact A.val.legal.1 (by rw [← hma i, ← hma j, h2])
    · rintro ⟨y, z, hne, hy, hz⟩
      rw [hmk i] at hy hz
      exact hne ((hfaithful i y hy).trans (hfaithful i z hz).symm)
  -- nodes
  have hbranch : ∀ a, a ∈ A.val.curve.branchPoints ↔ A.val.curve.ν a ∈ A.val.curve.nodes := by
    intro a
    constructor
    · rintro ⟨b, hne, hb⟩
      exact ⟨a, b, hne, rfl, hb.symm⟩
    · rintro ⟨x, y, hxy, hx, hy⟩
      by_cases hax : a = x
      · exact ⟨y, by rw [hax]; exact hxy, hy.symm⟩
      · exact ⟨x, hax, hx.symm⟩
  have hnodeSub : Set.range node ⊆ A.val.curve.nodes := by
    rintro _ ⟨e, rfl⟩
    exact ⟨p (e, true), p (e, false), fun h => by simpa using congrArg Prod.snd (hp h),
      hpν e true, hpν e false⟩
  have hfib : ∀ a e, A.val.curve.ν a = node e → ∃ b, a = p (e, b) := by
    intro a e hae
    rcases A.val.curve.fibre_le_two a (p (e, true)) (p (e, false))
        (hae.trans (hpν e true).symm) (hae.trans (hpν e false).symm) with h1 | h1 | h1
    · exact ⟨true, h1⟩
    · exact ⟨false, h1⟩
    · exact absurd (congrArg Prod.snd (hp h1)) (by simp)
  have hpbr : ∀ k, p k ∈ A.val.curve.branchPoints := by
    rintro ⟨e, b⟩
    rw [hbranch, hpν]
    exact hnodeSub ⟨e, rfl⟩
  have hpair_img : ∀ a b, A.val.curve.Paired a b → A.val.curve.ν a ∉ Set.range node →
      f (τ a) ≠ f (τ b) ∧ Γ.ν (f (τ a)) = Γ.ν (f (τ b)) := by
    intro a b hP hn1
    refine ⟨fun heq => ?_, ((hchar _ _).2 ⟨a, b, hP, hn1, rfl, rfl⟩).2⟩
    have ha : τ a ∈ Hᶜ := hfτ a (Or.inl ⟨⟨b, hP.1, hP.2⟩, hn1⟩)
    have hb : τ b ∈ Hᶜ :=
      hfτ b (Or.inl ⟨⟨a, hP.1.symm, hP.2.symm⟩, hP.2 ▸ hn1⟩)
    exact hP.1 (τ.injective (hfi ha hb heq))
  have hfinj : ∀ a b, a ∈ A.val.curve.branchPoints → A.val.curve.ν a ∉ Set.range node →
      b ∈ A.val.curve.branchPoints → A.val.curve.ν b ∉ Set.range node →
      f (τ a) = f (τ b) → a = b := fun a b ha ha' hb hb' heq =>
    τ.injective (hfi (hfτ a (Or.inl ⟨ha, ha'⟩)) (hfτ b (Or.inl ⟨hb, hb'⟩)) heq)
  have hnumN : Γ.numNodes + Fintype.card E = A.val.curve.numNodes := by
    obtain ⟨sec, hsec⟩ : ∃ sec : A.val.curve.C → A.val.curve.N, ∀ c, A.val.curve.ν (sec c) = c :=
      ⟨Function.surjInv A.val.curve.ν_surjective, Function.surjInv_eq A.val.curve.ν_surjective⟩
    obtain ⟨S, hS⟩ : ∃ S : Set A.val.curve.C, S = A.val.curve.nodes \ Set.range node := ⟨_, rfl⟩
    have hsecb : ∀ c ∈ S, sec c ∈ A.val.curve.branchPoints ∧
        A.val.curve.ν (sec c) ∉ Set.range node := by
      intro c hcS
      rw [hS] at hcS
      rw [hbranch, hsec]
      exact hcS
    have himg : Γ.nodes = (fun c => Γ.ν (f (τ (sec c)))) '' S := by
      ext y
      constructor
      · rintro ⟨y1, y2, hne, h1, h2⟩
        obtain ⟨a, b, hP, hn1, e1, e2⟩ := (hchar y1 y2).1 ⟨hne, h1.trans h2.symm⟩
        have haS : A.val.curve.ν a ∈ S := by
          rw [hS]
          exact ⟨(hbranch a).1 ⟨b, hP.1, hP.2⟩, hn1⟩
        refine ⟨A.val.curve.ν a, haS, ?_⟩
        show Γ.ν (f (τ (sec (A.val.curve.ν a)))) = y
        rw [← h1, e1]
        by_cases hsa : sec (A.val.curve.ν a) = a
        · rw [hsa]
        · have hP' : A.val.curve.Paired a (sec (A.val.curve.ν a)) :=
            ⟨Ne.symm hsa, (hsec _).symm⟩
          rw [NodalCurve.Paired.unique hP' hP]
          exact (hpair_img a b hP hn1).2.symm
      · rintro ⟨c', hc', rfl⟩
        obtain ⟨⟨b, hne, hb⟩, hn1⟩ := hsecb c' hc'
        have hP : A.val.curve.Paired (sec c') b := ⟨hne, hb⟩
        have h3 := hpair_img _ _ hP hn1
        exact ⟨_, _, h3.1, rfl, h3.2.symm⟩
    have hinj : Set.InjOn (fun c => Γ.ν (f (τ (sec c)))) S := by
      intro c1 h1 c2 h2 heq
      have key : sec c1 = sec c2 → c1 = c2 := fun hh => by rw [← hsec c1, ← hsec c2, hh]
      by_cases hff : f (τ (sec c1)) = f (τ (sec c2))
      · exact key (hfinj _ _ (hsecb c1 h1).1 (hsecb c1 h1).2 (hsecb c2 h2).1 (hsecb c2 h2).2 hff)
      · obtain ⟨a, b, hP, hn1, e1, e2⟩ := (hchar _ _).1 ⟨hff, heq⟩
        have hab : a ∈ A.val.curve.branchPoints := ⟨b, hP.1, hP.2⟩
        have hbb : b ∈ A.val.curve.branchPoints := ⟨a, hP.1.symm, hP.2.symm⟩
        have q1 : sec c1 = a :=
          hfinj _ _ (hsecb c1 h1).1 (hsecb c1 h1).2 hab hn1 e1
        have q2 : sec c2 = b :=
          hfinj _ _ (hsecb c2 h2).1 (hsecb c2 h2).2 hbb (hP.2 ▸ hn1) e2
        rw [← hsec c1, ← hsec c2, q1, q2]
        exact hP.2
    unfold NodalCurve.numNodes
    have hfinN : A.val.curve.nodes.Finite := A.val.curve.nodes_finite
    have hrn : (Set.range node).ncard = Fintype.card E := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hnode, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have h1 := Set.ncard_diff_add_ncard_of_subset hnodeSub hfinN
    rw [himg, Set.ncard_image_of_injOn hinj, hS]
    omega
  -- the plumbing formula on one component of the plumbed normalization
  have hL : ∀ L : ConnectedComponents Γ.N,
      Γ.componentGenus L + (Finset.univ.filter fun K => φ K = L).card =
        (∑ K ∈ Finset.univ.filter (fun K => φ K = L), A.val.curve.componentGenus K) + 1 +
          (Finset.univ.filter fun e => c e = L).card := by
    intro L
    obtain ⟨U, hU⟩ : ∃ U : TopologicalSpace.Opens X, (U : Set X) = lam ⁻¹' {L} :=
      ⟨⟨_, (isOpen_discrete ({L} : Set (ConnectedComponents Γ.N))).preimage hlam_cont⟩, rfl⟩
    have hUm : ∀ x, x ∈ U ↔ lam x = L := fun x => by
      rw [← SetLike.mem_coe, hU]; rfl
    obtain ⟨V, hV⟩ : ∃ V : TopologicalSpace.Opens Γ.N,
        (V : Set Γ.N) = ConnectedComponents.mk ⁻¹' {L} :=
      ⟨⟨_, plumbFibre_isOpen_fibre L⟩, rfl⟩
    have hVm : ∀ y, y ∈ V ↔ ConnectedComponents.mk y = L := fun y => by
      rw [← SetLike.mem_coe, hV]; rfl
    have : CompactSpace U := by
      refine isCompact_iff_compactSpace.1 ?_
      show IsCompact (U : Set X)
      rw [hU]
      exact ((isClosed_discrete _).preimage hlam_cont).isCompact
    have : CompactSpace V := by
      refine isCompact_iff_compactSpace.1 ?_
      show IsCompact (V : Set Γ.N)
      rw [hV]
      exact (plumbFibre_isClosed_fibre L).isCompact
    have : ConnectedSpace V := by
      refine isConnected_iff_connectedSpace.1 ?_
      show IsConnected (V : Set Γ.N)
      rw [hV]
      exact plumbFibre_isConnected_fibre L
    obtain ⟨y₀⟩ : Nonempty V := inferInstance
    have hneU : Nonempty U := by
      obtain ⟨K, hK⟩ := hφs L
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe K
      exact ⟨⟨τ a, (hUm _).2 (by rw [← hφ]; exact hK)⟩⟩
    obtain ⟨EL, hEL⟩ : ∃ EL : Finset E, EL = Finset.univ.filter fun e => c e = L := ⟨_, rfl⟩
    have hELm : ∀ e, e ∈ EL ↔ c e = L := fun e => by rw [hEL]; simp
    obtain ⟨uL, huL⟩ : ∃ uL : EL × Bool → PartialHomeomorph U ℂ,
        uL = fun k => (U.partialHomeomorphSubtypeCoe hneU).trans (u (k.1.1, k.2)) := ⟨_, rfl⟩
    have huLx : ∀ k (x : U), uL k x = u (k.1.1, k.2) x.1 := fun k x => by rw [huL]; rfl
    have huLs : ∀ k (x : U), x ∈ (uL k).source → x.1 ∈ (u (k.1.1, k.2)).source := by
      intro k x hx
      rw [huL] at hx
      exact hx.2
    have huLt : ∀ k z, z ∈ (uL k).target ↔
        z ∈ (u (k.1.1, k.2)).target ∧ (u (k.1.1, k.2)).symm z ∈ U := by
      intro k z
      rw [huL]
      show z ∈ ((U.partialHomeomorphSubtypeCoe hneU).trans (u (k.1.1, k.2))).target ↔ _
      rw [PartialHomeomorph.trans_target, TopologicalSpace.Opens.partialHomeomorphSubtypeCoe_target]
      rfl
    have huLv : ∀ k z, z ∈ (uL k).target → ((uL k).symm z).1 = (u (k.1.1, k.2)).symm z := by
      intro k z hz
      have h2 := ((huLt k z).1 hz).2
      rw [huL]
      show (U.partialHomeomorphSubtypeCoe hneU)
        ((U.partialHomeomorphSubtypeCoe hneU).symm ((u (k.1.1, k.2)).symm z)) = _
      exact (U.partialHomeomorphSubtypeCoe hneU).right_inv (by
        rw [TopologicalSpace.Opens.partialHomeomorphSubtypeCoe_target]; exact h2)
    have hcapL : ∀ k, closedBall (0 : ℂ) ρ ⊆ (uL k).target := by
      intro k z hz
      refine (huLt k z).2 ⟨hcap _ hz, (hUm _).2 ?_⟩
      rw [hlam_cl _ z (by simpa using hz)]
      exact (hELm _).1 k.1.2
    have hρ2 : ∀ z : ℂ, ‖z‖ ≤ ρ → z ∈ closedBall (0 : ℂ) ρ := fun z hz => by simpa using hz
    obtain ⟨HL, hHL⟩ : ∃ HL : Set U, HL = ⋃ k, (uL k).symm '' closedBall (0 : ℂ) (ρ / 2) :=
      ⟨_, rfl⟩
    have hHLm : ∀ x : U, x ∈ HL ↔ x.1 ∈ H := by
      intro x
      rw [hHL, hH, mem_iUnion, mem_iUnion]
      constructor
      · rintro ⟨k, z, hz, rfl⟩
        exact ⟨(k.1.1, k.2), z, hz, (huLv k z (hcapL k (hsub hz))).symm⟩
      · rintro ⟨⟨e, b⟩, z, hz, hzx⟩
        have hzρ : ‖z‖ ≤ ρ := by simpa using hsub hz
        have he : e ∈ EL := by
          rw [hELm]
          have h1 : lam x.1 = L := (hUm _).1 x.2
          rw [← hzx, hlam_cl _ z hzρ] at h1
          exact h1
        refine ⟨(⟨e, he⟩, b), z, hz, Subtype.ext ?_⟩
        rw [huLv (⟨e, he⟩, b) z (hcapL _ (hsub hz))]
        exact hzx
    have hHLc : ∀ x ∈ HLᶜ, x.1 ∈ Hᶜ := fun x hx hxH => hx ((hHLm x).2 hxH)
    obtain ⟨fL, hfL⟩ : ∃ fL : U → V, ∀ x : U, x.1 ∈ Hᶜ → (fL x).1 = f x.1 := by
      refine ⟨fun x => if hx : ConnectedComponents.mk (f x.1) = L then ⟨f x.1, (hVm _).2 hx⟩
        else y₀, fun x hx => ?_⟩
      have h1 : ConnectedComponents.mk (f x.1) = L := by
        rw [← hlam_cut _ hx]; exact (hUm _).1 x.2
      show (dite _ _ _ : V).1 = f x.1
      rw [dif_pos h1]
    obtain ⟨hA, hhA⟩ : ∃ hA : EL → ℂ → V, ∀ (e : EL) z, z ∈ Ann e.1 → (hA e z).1 = h e.1 z := by
      refine ⟨fun e z => if hz : ConnectedComponents.mk (h e.1 z) = L then ⟨h e.1 z, (hVm _).2 hz⟩
        else y₀, fun e z hz => ?_⟩
      have h1 : ConnectedComponents.mk (h e.1 z) = L :=
        (hc e.1 z hz).trans ((hELm _).1 e.2)
      show (dite _ _ _ : V).1 = h e.1 z
      rw [dif_pos h1]
    have hA_ann : ∀ e : EL, ∀ x : ℂ, ρ / 2 < ‖x‖ → ‖x‖ < ρ →
        x ∈ Ann e.1 ∧ s e.1 / x ∈ Ann e.1 := by
      intro e x h1 h2
      have h0 : 0 < ‖x‖ := by linarith
      refine ⟨(hAm _ _).2 ⟨lt_trans (hsmall _) (by linarith), h2⟩, (hAm _ _).2 ?_⟩
      rw [norm_div]
      refine ⟨div_lt_div_of_pos_left (norm_pos_iff.2 (hs _)) h0 h2, ?_⟩
      rw [div_lt_iff₀ h0]
      nlinarith [hsρ e.1]
    have euler := plumbing_finrank_H1 U V EL uL ρ (fun e => s e.1) fL hA hρ
      (fun k => by
        refine ((hu (k.1.1, k.2)).comp contMDiff_subtype_val.contMDiffOn
          (fun x hx => huLs k x hx)).congr fun x _ => ?_
        exact huLx k x)
      (fun k => by
        refine plumbFibre_contMDiffOn_of_val U ?_
        exact ((huinv (k.1.1, k.2)).mono fun z hz => ((huLt k z).1 hz).1).congr
          fun z hz => huLv k z hz)
      hcapL
      (by
        intro k k' hne
        refine Set.disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨z', hz', he⟩ := hx'
        have hne' : (k.1.1, k.2) ≠ (k'.1.1, k'.2) := fun h => hne (by
          obtain ⟨⟨e, _⟩, b⟩ := k
          obtain ⟨⟨e', _⟩, b'⟩ := k'
          simp only [Prod.mk.injEq] at h
          simp [h.1, h.2])
        have e1 : (u (k'.1.1, k'.2)).symm z' = (u (k.1.1, k.2)).symm z := by
          rw [← huLv k' z' (hcapL _ hz'), ← huLv k z (hcapL _ hz), he]
        exact Set.disjoint_left.1 (hpair hne') ⟨z, hz, rfl⟩ ⟨z', hz', e1⟩)
      (fun e => hs e.1) (fun e => hsρ e.1)
      (by
        rw [← hHL]
        refine plumbFibre_contMDiffOn_of_val V ?_
        refine (hf.comp contMDiff_subtype_val.contMDiffOn hHLc).congr fun x hx => ?_
        exact hfL x (hHLc x hx))
      (by
        rw [← hHL]
        intro x hx y hy hxy
        refine Subtype.ext (hfi (hHLc x hx) (hHLc y hy) ?_)
        rw [← hfL x (hHLc x hx), ← hfL y (hHLc y hy), hxy])
      (by
        rw [← hHL]
        intro W hW hWo
        have hW' : (Subtype.val '' W : Set X) ⊆ Hᶜ := by
          rintro _ ⟨x, hx, rfl⟩
          exact hHLc x (hW hx)
        have e : fL '' W = Subtype.val ⁻¹' (f '' (Subtype.val '' W)) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x.1, ⟨x, hx, rfl⟩, (hfL x (hHLc x (hW hx))).symm⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
            exact ⟨x, hx, Subtype.ext ((hfL x (hHLc x (hW hx))).trans hxy)⟩
        rw [e]
        exact (hfopen _ hW' (U.2.isOpenMap_subtype_val _ hWo)).preimage continuous_subtype_val)
      (fun e => by
        refine plumbFibre_contMDiffOn_of_val V ?_
        have : {x : ℂ | ‖s e.1‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ} = Ann e.1 := by rw [hAnn]
        rw [this]
        exact (hh e.1).congr fun z hz => hhA e z hz)
      (fun e => by
        have : {x : ℂ | ‖s e.1‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ} = Ann e.1 := by rw [hAnn]
        rw [this]
        intro x hx y hy hxy
        refine hhi e.1 hx hy ?_
        rw [← hhA e x hx, ← hhA e y hy, hxy])
      (fun e => by
        have : {x : ℂ | ‖s e.1‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ} = Ann e.1 := by rw [hAnn]
        rw [this]
        intro W hW hWo
        have e' : hA e '' W = Subtype.val ⁻¹' (h e.1 '' W) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, (hhA e x (hW hx)).symm⟩
          · rintro ⟨x, hx, hxy⟩
            exact ⟨x, hx, Subtype.ext ((hhA e x (hW hx)).trans hxy)⟩
        rw [e']
        exact (hhopen e.1 W hW hWo).preimage continuous_subtype_val)
      (fun e x h1 h2 => by
        have hx := (hA_ann e x h1 h2).1
        have ht : x ∈ (uL (e, true)).target := hcapL _ (hρ2 _ h2.le)
        have hcx : ((uL (e, true)).symm x).1 ∈ Hᶜ := by
          rw [huLv _ _ ht]; exact hcut _ _ h1 h2.le
        refine Subtype.ext ?_
        rw [hhA e x hx, hfL _ hcx, huLv _ _ ht]
        exact houter e.1 x h1 h2)
      (fun e x h1 h2 => by
        have hx := (hA_ann e x h1 h2).2
        have ht : x ∈ (uL (e, false)).target := hcapL _ (hρ2 _ h2.le)
        have hcx : ((uL (e, false)).symm x).1 ∈ Hᶜ := by
          rw [huLv _ _ ht]; exact hcut _ _ h1 h2.le
        refine Subtype.ext ?_
        rw [hhA e _ hx, hfL _ hcx, huLv _ _ ht]
        exact hinner e.1 x h1 h2)
      (by
        rw [← hHL]
        refine eq_univ_of_forall fun y => ?_
        have hyL : ConnectedComponents.mk y.1 = L := (hVm _).1 y.2
        have hy : y.1 ∈ f '' Hᶜ ∪ ⋃ e, h e '' Ann e := by rw [hcover]; trivial
        rcases hy with ⟨x, hx, hxy⟩ | hy
        · have hxU : x ∈ U := (hUm _).2 (by rw [hlam_cut _ hx, hxy]; exact hyL)
          refine Or.inl ⟨⟨x, hxU⟩, fun hm => hx ((hHLm _).1 hm), Subtype.ext ?_⟩
          rw [hfL ⟨x, hxU⟩ hx]
          exact hxy
        · obtain ⟨e, z, hz, hzy⟩ := mem_iUnion.1 hy
          have he : e ∈ EL := (hELm _).2 (by rw [← hc e z hz, hzy]; exact hyL)
          refine Or.inr (mem_iUnion.2 ⟨⟨e, he⟩, z, (hAm _ _).1 hz, Subtype.ext ?_⟩)
          rw [hhA ⟨e, he⟩ z hz]
          exact hzy)
      (by
        intro e x h1 h2 h3
        rw [← hHL]
        rintro ⟨w, hw, hwe⟩
        have hx : x ∈ Ann e.1 := (hAm _ _).2 ⟨h1, by linarith⟩
        refine hmiddle e.1 x h1 h2 h3 ⟨w.1, hHLc w hw, ?_⟩
        rw [← hfL w (hHLc w hw), ← hhA e x hx, hwe])
      (by
        intro e e' hne
        refine Set.disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨z', hz', he⟩ := hy'
        have hz1 : z ∈ Ann e.1 := (hAm _ _).2 hz
        have hz1' : z' ∈ Ann e'.1 := (hAm _ _).2 hz'
        have hne' : e.1 ≠ e'.1 := fun h => hne (Subtype.ext h)
        refine Set.disjoint_left.1 (hpairAnn hne') ⟨z, hz1, rfl⟩ ⟨z', hz1', ?_⟩
        rw [← hhA e' z' hz1', ← hhA e z hz1, he])
    -- evaluate the terms of the formula
    have hrankV : Module.finrank ℚ (VFC.HQ 1 V) = 2 * Γ.componentGenus L := by
      have e : V = ⟨_, plumbFibre_isOpen_fibre L⟩ := TopologicalSpace.Opens.ext hV
      rw [e]
      exact (plumbFibre_finrank_component Γ L).2
    have hcompV : Nat.card (ConnectedComponents V) = 1 := by
      rw [plumbFibre_card_components (fun _ : V => ()) continuous_const
        (fun _ => ⟨y₀, rfl⟩) (fun _ => ?_)]
      · simp
      · have : (fun _ : V => ()) ⁻¹' {()} = Set.univ := by ext; simp
        rw [this]
        exact isPreconnected_univ
    obtain ⟨J, hJ⟩ : ∃ J : Finset (ConnectedComponents A.val.curve.N),
        J = Finset.univ.filter fun K => φ K = L := ⟨_, rfl⟩
    have hJm : ∀ K, K ∈ J ↔ φ K = L := fun K => by rw [hJ]; simp
    have hcompU : Nat.card (ConnectedComponents U) = J.card := by
      have hmemJ : ∀ x : U, ConnectedComponents.mk (τ.symm x.1) ∈ J := fun x => by
        rw [hJm, hφ, τ.apply_symm_apply]
        exact (hUm _).1 x.2
      rw [plumbFibre_card_components (fun x : U => (⟨_, hmemJ x⟩ : J))
        ((ConnectedComponents.continuous_coe.comp
          (τ.symm.continuous.comp continuous_subtype_val)).subtype_mk _) ?_ ?_]
      · rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      · rintro ⟨K, hK⟩
        obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe K
        refine ⟨⟨τ a, (hUm _).2 (by rw [← hφ]; exact (hJm _).1 hK)⟩, Subtype.ext ?_⟩
        show ConnectedComponents.mk (τ.symm (τ a)) = ConnectedComponents.mk a
        rw [τ.symm_apply_apply]
      · rintro ⟨K, hK⟩
        have himg : (Subtype.val '' ((fun x : U => (⟨_, hmemJ x⟩ : J)) ⁻¹' {⟨K, hK⟩}) : Set X) =
            τ '' (ConnectedComponents.mk ⁻¹' {K}) := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨τ.symm y.1, congrArg Subtype.val hy, τ.apply_symm_apply _⟩
          · rintro ⟨a, ha, rfl⟩
            have ha' : ConnectedComponents.mk a = K := ha
            refine ⟨⟨τ a, (hUm _).2 (by rw [← hφ, ha']; exact (hJm _).1 hK)⟩,
              Subtype.ext ?_, rfl⟩
            show ConnectedComponents.mk (τ.symm (τ a)) = K
            rw [τ.symm_apply_apply, ha']
        refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
        have hpc := ((plumbFibre_isConnected_fibre K).isPreconnected).image _
          τ.continuous.continuousOn
        convert hpc using 1
    have hrankU : Module.finrank ℚ (VFC.HQ 1 U) =
        ∑ K ∈ J, 2 * A.val.curve.componentGenus K := by
      have hW := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.DisjointUnion.disjoint_union_finrank
        (X := A.val.curve.N) (ι := J) (fun K => ConnectedComponents.mk ⁻¹' {K.1})
        (fun K => plumbFibre_isOpen_fibre K.1)
        (fun K K' hne => Set.disjoint_left.2 fun a h1 h2 => hne (Subtype.ext
          ((show ConnectedComponents.mk a = K.1 from h1).symm.trans h2)))
        1 (fun K => (plumbFibre_finrank_component A.val.curve K.1).1)
      have hset : (τ.symm '' (U : Set X)) =
          ⋃ K : J, (ConnectedComponents.mk ⁻¹' {K.1} : Set A.val.curve.N) := by
        ext a
        rw [mem_iUnion]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨⟨ConnectedComponents.mk (τ.symm x), (hJm _).2 ?_⟩, rfl⟩
          rw [hφ, τ.apply_symm_apply]
          exact (hUm _).1 hx
        · rintro ⟨K, hK⟩
          have hK' : ConnectedComponents.mk a = K.1 := hK
          refine ⟨τ a, (hUm _).2 ?_, τ.symm_apply_apply a⟩
          rw [← hφ, hK']
          exact (hJm _).1 K.2
      have hom := (τ.symm.image (U : Set X)).trans (Homeomorph.setCongr hset)
      have h1 : Module.finrank ℚ (VFC.HQ 1 U) = Module.finrank ℚ
          (VFC.HQ 1 ↥(⋃ K : J, (ConnectedComponents.mk ⁻¹' {K.1} : Set A.val.curve.N))) :=
        (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Homeo.homeoHQ
          hom 1).finrank_eq
      rw [h1, hW.2, ← Finset.sum_coe_sort J]
      exact Finset.sum_congr rfl fun K _ => (plumbFibre_finrank_component A.val.curve K.1).2
    rw [hrankV, hrankU, hcompV, hcompU, ← Finset.mul_sum, Fintype.card_coe] at euler
    rw [← hJ, ← hEL]
    omega
  -- the genus
  have hsumφ : ∀ F : ConnectedComponents A.val.curve.N → ℕ,
      ∑ L, ∑ K ∈ Finset.univ.filter (fun K => φ K = L), F K = ∑ K, F K := fun F =>
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) F
  have hsumc : ∑ L, (Finset.univ.filter fun e => c e = L).card = Fintype.card E := by
    rw [← Finset.card_univ (α := E)]
    exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  have hsumJ : ∑ L, (Finset.univ.filter fun K => φ K = L).card =
      Fintype.card (ConnectedComponents A.val.curve.N) := by
    rw [← Finset.card_univ (α := ConnectedComponents A.val.curve.N)]
    exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  have htot : ∑ L, Γ.componentGenus L + Fintype.card (ConnectedComponents A.val.curve.N) =
      ∑ K, A.val.curve.componentGenus K + Fintype.card (ConnectedComponents Γ.N) +
        Fintype.card E := by
    have h1 := Finset.sum_congr rfl fun L (_ : L ∈ Finset.univ) => hL L
    simp only [Finset.sum_add_distrib] at h1
    rw [hsumJ, hsumφ, hsumc, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    exact h1
  have hgen : Γ.arithmeticGenus = g := by
    have hA := A.val.genus_eq
    unfold NodalCurve.arithmeticGenus NodalCurve.numComponents at hA ⊢
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hA ⊢
    rw [← Nat.cast_sum] at hA ⊢
    omega
  refine ⟨hlegal, hgen, ?_⟩
  -- stability of the components of `A`
  have hmarkfin : ∀ (i : Fin n), (A.val.curve.ν ⁻¹' {A.val.mark i}).Finite := fun i => by
    refine (Set.finite_singleton (ma i)).subset fun a ha => ?_
    by_contra hne
    exact hanb i ⟨a, Ne.symm hne, (hma i).trans (show A.val.curve.ν a = A.val.mark i from ha).symm⟩
  have hbrfin : ∀ (Δ : NodalCurve), Δ.branchPoints.Finite := by
    intro Δ
    have h1 : Δ.branchPoints ⊆ ⋃ c ∈ Δ.nodes, Δ.ν ⁻¹' {c} := by
      rintro a ⟨b, hne, hb⟩
      exact mem_biUnion (show Δ.ν a ∈ Δ.nodes from ⟨a, b, hne, rfl, hb.symm⟩) rfl
    refine (Δ.nodes_finite.biUnion fun c hcn => ?_).subset h1
    obtain ⟨x, y, hxy, hx, hy⟩ := hcn
    refine ((Set.finite_singleton y).insert x).subset fun a ha => ?_
    have ha' : Δ.ν a = c := ha
    rcases Δ.fibre_le_two a x y (ha'.trans hx.symm) (ha'.trans hy.symm) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hxy
  obtain ⟨SA, hSA⟩ : ∃ SA : Set A.val.curve.N,
      SA = {a | a ∈ A.val.curve.branchPoints ∨ A.val.curve.ν a ∈ Set.range A.val.mark} := ⟨_, rfl⟩
  have hSAfin : SA.Finite := by
    have h1 : SA ⊆ A.val.curve.branchPoints ∪ ⋃ i, A.val.curve.ν ⁻¹' {A.val.mark i} := by
      intro a ha
      rw [hSA] at ha
      rcases ha with h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.2 ⟨i, hi.symm⟩)
    exact ((hbrfin _).union (Set.finite_iUnion hmarkfin)).subset h1
  have hstabA : ∀ K, 2 < 2 * A.val.curve.componentGenus K + (specialOn A.val K).ncard := by
    intro K
    have hfinK : (specialOn A.val K).Finite := by
      refine hSAfin.subset fun a ha => ?_
      rw [hSA]
      exact ha.2
    by_contra hcon
    have hK := ImplicitAtlas.Full.DM.Impl.StableComponents.noUnstableRational_of_isStable g n A.val
      A.property K
    have hg0 : A.val.curve.componentGenus K ≠ 0 := by
      intro h0
      exact hK ⟨h0, hfinK, by omega⟩
    have hg1 : A.val.curve.componentGenus K = 1 := by omega
    have hempty : specialOn A.val K = ∅ := by
      rw [← Set.ncard_eq_zero hfinK]; omega
    obtain ⟨W, hW⟩ : ∃ W : Set A.val.curve.N, W = ConnectedComponents.mk ⁻¹' {K} := ⟨_, rfl⟩
    have hnb : ∀ a ∈ W, a ∉ A.val.curve.branchPoints ∧ A.val.curve.ν a ∉ Set.range A.val.mark := by
      intro a ha
      rw [hW] at ha
      have : a ∉ specialOn A.val K := by rw [hempty]; exact fun h => h
      exact ⟨fun h => this ⟨ha, Or.inl h⟩, fun h => this ⟨ha, Or.inr h⟩⟩
    have hsat : A.val.curve.ν ⁻¹' (A.val.curve.ν '' W) = W := by
      refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
      rintro b ⟨a, ha, hab⟩
      by_cases h : a = b
      · rwa [← h]
      · exact absurd ⟨b, h, hab⟩ (hnb a ha).1
    have hsatc : A.val.curve.ν ⁻¹' (A.val.curve.ν '' W)ᶜ = Wᶜ := by
      rw [Set.preimage_compl, hsat]
    have : ConnectedSpace A.val.curve.C := A.val.curve.connected
    have hclopen : IsClopen (A.val.curve.ν '' W) := by
      constructor
      · rw [← isOpen_compl_iff, ← A.val.curve.isQuotientMap.isOpen_preimage, hsatc, hW]
        exact (plumbFibre_isClosed_fibre K).isOpen_compl
      · rw [← A.val.curve.isQuotientMap.isOpen_preimage, hsat, hW]
        exact plumbFibre_isOpen_fibre K
    have huniv : W = Set.univ := by
      have hne : (A.val.curve.ν '' W).Nonempty := by
        rw [hW]
        exact (plumbFibre_isConnected_fibre K).nonempty.image _
      rw [← hsat, hclopen.eq_univ hne, Set.preimage_univ]
    have hcomp : ∀ K' : ConnectedComponents A.val.curve.N, K' = K := by
      intro K'
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe K'
      have : a ∈ W := by rw [huniv]; trivial
      rw [hW] at this
      exact this
    have hnodes : A.val.curve.nodes = ∅ := by
      refine Set.eq_empty_of_forall_not_mem fun c hcn => ?_
      obtain ⟨a, b, hne, ha, hb⟩ := hcn
      exact (hnb a (by rw [huniv]; trivial)).1 ⟨b, hne, ha.trans hb.symm⟩
    have hn0 : n = 0 := by
      by_contra hn0
      have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      exact (hnb (ma i) (by rw [huniv]; trivial)).2 ⟨i, (hma i).symm⟩
    have huni : Unique (ConnectedComponents A.val.curve.N) := ⟨⟨K⟩, hcomp⟩
    have hAg := A.val.genus_eq
    unfold NodalCurve.arithmeticGenus NodalCurve.numComponents NodalCurve.numNodes at hAg
    rw [finsum_unique, Nat.card_unique, hnodes, Set.ncard_empty, hcomp default, hg1] at hAg
    unfold stableRange at hgn
    omega
  -- stability of the components of `Γ`
  obtain ⟨S, hS⟩ : ∃ S : Set Γ.N, S = {y | y ∈ Γ.branchPoints ∨ Γ.ν y ∈ Set.range mark} :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Set A.val.curve.N, T = SA \ Set.range p := ⟨_, rfl⟩
  have hTm : ∀ a, a ∈ T ↔ (a ∈ A.val.curve.branchPoints ∨ A.val.curve.ν a ∈ Set.range A.val.mark) ∧
      a ∉ Set.range p := fun a => by rw [hT, hSA]; rfl
  have hTnode : ∀ a ∈ T, a ∈ A.val.curve.branchPoints → A.val.curve.ν a ∉ Set.range node := by
    rintro a ha - ⟨e, he⟩
    obtain ⟨b, hb⟩ := hfib a e he.symm
    exact ((hTm a).1 ha).2 ⟨(e, b), hb.symm⟩
  have hTcut : ∀ a ∈ T, τ a ∈ Hᶜ := by
    intro a ha
    rcases ((hTm a).1 ha).1 with h1 | h1
    · exact hfτ a (Or.inl ⟨h1, hTnode a ha h1⟩)
    · exact hfτ a (Or.inr h1)
  have hmaT : ∀ i, ma i ∈ T := fun i => (hTm _).2 ⟨Or.inr ⟨i, (hma i).symm⟩, by
    rintro ⟨k, hk⟩
    exact hanb i (hk ▸ hpbr k)⟩
  have hST : S = (fun a => f (τ a)) '' T := by
    ext y
    rw [hS]
    constructor
    · rintro (⟨z, hne, hz⟩ | ⟨i, hi⟩)
      · obtain ⟨a, b, hP, hn1, e1, e2⟩ := (hchar y z).1 ⟨hne, hz⟩
        refine ⟨a, (hTm _).2 ⟨Or.inl ⟨b, hP.1, hP.2⟩, ?_⟩, e1.symm⟩
        rintro ⟨⟨e, b'⟩, rfl⟩
        exact hn1 ⟨e, (hpν e b').symm⟩
      · have : y = f (τ (ma i)) := hfaithful i y (by rw [← hmk i, hi])
        exact ⟨ma i, hmaT i, this.symm⟩
    · rintro ⟨a, ha, rfl⟩
      rcases ((hTm a).1 ha).1 with h1 | ⟨i, hi⟩
      · obtain ⟨b, hne, hb⟩ := h1
        have h3 := hpair_img a b ⟨hne, hb⟩ (hTnode a ha ⟨b, hne, hb⟩)
        exact Or.inl ⟨_, h3.1, h3.2⟩
      · exact Or.inr ⟨i, hmark i a hi.symm⟩
  have hfT : Set.InjOn (fun a => f (τ a)) T := fun a ha b hb hab =>
    τ.injective (hfi (hTcut a ha) (hTcut b hb) hab)
  have hTfin : T.Finite := by rw [hT]; exact hSAfin.diff
  have hSfin : S.Finite := by rw [hST]; exact hTfin.image _
  have hstabΓ : ∀ L, 2 < 2 * Γ.componentGenus L +
      (S ∩ ConnectedComponents.mk ⁻¹' {L}).ncard := by
    intro L
    obtain ⟨J, hJ⟩ : ∃ J : Finset (ConnectedComponents A.val.curve.N),
        J = Finset.univ.filter fun K => φ K = L := ⟨_, rfl⟩
    have hJm : ∀ K, K ∈ J ↔ φ K = L := fun K => by rw [hJ]; simp
    have hJne : J.Nonempty := by
      obtain ⟨K, hK⟩ := hφs L
      exact ⟨K, (hJm _).2 hK⟩
    obtain ⟨EL, hEL⟩ : ∃ EL : Finset E, EL = Finset.univ.filter fun e => c e = L := ⟨_, rfl⟩
    have hELm : ∀ e, e ∈ EL ↔ c e = L := fun e => by rw [hEL]; simp
    have hform := hL L
    rw [← hJ, ← hEL] at hform
    obtain ⟨TF, hTF⟩ : ∃ TF : Finset A.val.curve.N, TF = hTfin.toFinset.filter
        fun a => ConnectedComponents.mk a ∈ J := ⟨_, rfl⟩
    have hTFm : ∀ a, a ∈ TF ↔ a ∈ T ∧ ConnectedComponents.mk a ∈ J := fun a => by
      rw [hTF, Finset.mem_filter, hTfin.mem_toFinset]
    have hSL : (S ∩ ConnectedComponents.mk ⁻¹' {L}).ncard = TF.card := by
      have e : S ∩ ConnectedComponents.mk ⁻¹' {L} = (fun a => f (τ a)) '' (TF : Set _) := by
        ext y
        rw [hST]
        have key : ∀ a ∈ T, ConnectedComponents.mk (f (τ a)) = φ (ConnectedComponents.mk a) :=
          fun a ha => by rw [hφ, hlam_cut _ (hTcut a ha)]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hy⟩
          refine ⟨a, (hTFm a).2 ⟨ha, (hJm _).2 ?_⟩, rfl⟩
          rw [← key a ha]; exact hy
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨ha1, ha2⟩ := (hTFm a).1 ha
          refine ⟨⟨a, ha1, rfl⟩, ?_⟩
          show ConnectedComponents.mk (f (τ a)) = L
          rw [key a ha1]; exact (hJm _).1 ha2
      have hinjTF : Set.InjOn (fun a => f (τ a)) (TF : Set A.val.curve.N) :=
        fun a ha b hb hab => hfT ((hTFm a).1 ha).1 ((hTFm b).1 hb).1 hab
      rw [e, Set.ncard_image_of_injOn hinjTF, Set.ncard_coe_Finset]
    obtain ⟨P, hP⟩ : ∃ P : Finset A.val.curve.N,
        P = (EL ×ˢ (Finset.univ : Finset Bool)).image p := ⟨_, rfl⟩
    have hPcard : P.card = 2 * EL.card := by
      rw [hP, Finset.card_image_of_injective _ hp, Finset.card_product, Finset.card_univ,
        Fintype.card_bool, mul_comm]
    have hpJ : ∀ e b, ConnectedComponents.mk (p (e, b)) ∈ J ↔ e ∈ EL := fun e b => by
      rw [hJm, hELm, hφ, hlam_p]
    have hPm : ∀ a, a ∈ P ↔ a ∈ Set.range p ∧ ConnectedComponents.mk a ∈ J := by
      intro a
      rw [hP, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, b⟩, heb, rfl⟩
        exact ⟨⟨_, rfl⟩, (hpJ e b).2 (Finset.mem_product.1 heb).1⟩
      · rintro ⟨⟨⟨e, b⟩, rfl⟩, h2⟩
        exact ⟨(e, b), Finset.mem_product.2 ⟨(hpJ e b).1 h2, Finset.mem_univ _⟩, rfl⟩
    have hsum : TF.card + P.card = ∑ K ∈ J, (specialOn A.val K).ncard := by
      have hsp : ∀ K, specialOn A.val K =
          (((TF ∪ P).filter fun a => ConnectedComponents.mk a = K : Finset _) :
            Set A.val.curve.N) ∨ K ∉ J := by
        intro K
        by_cases hK : K ∈ J
        · left
          ext a
          rw [Finset.coe_filter, mem_setOf_eq, Finset.mem_union, hTFm, hPm]
          constructor
          · rintro ⟨haK, ha⟩
            refine ⟨?_, haK⟩
            by_cases hap : a ∈ Set.range p
            · exact Or.inr ⟨hap, haK ▸ hK⟩
            · exact Or.inl ⟨(hTm a).2 ⟨ha, hap⟩, haK ▸ hK⟩
          · rintro ⟨h1 | h1, haK⟩
            · exact ⟨haK, ((hTm a).1 h1.1).1⟩
            · obtain ⟨k, hk⟩ := h1.1
              exact ⟨haK, Or.inl (hk ▸ hpbr k)⟩
        · exact Or.inr hK
      have hdisj : Disjoint TF P := Finset.disjoint_left.2 fun a h1 h2 =>
        ((hTm a).1 ((hTFm a).1 h1).1).2 ((hPm a).1 h2).1
      rw [← Finset.card_union_of_disjoint hdisj, Finset.card_eq_sum_card_fiberwise
        (f := fun a => ConnectedComponents.mk a) (t := J) (fun a ha => by
          rcases Finset.mem_union.1 ha with h1 | h1
          · exact ((hTFm a).1 h1).2
          · exact ((hPm a).1 h1).2)]
      refine Finset.sum_congr rfl fun K hK => ?_
      rcases hsp K with h1 | h1
      · rw [h1, Set.ncard_coe_Finset]
      · exact absurd hK h1
    have hineq : ∑ K ∈ J, 3 ≤ ∑ K ∈ J, (2 * A.val.curve.componentGenus K +
        (specialOn A.val K).ncard) := Finset.sum_le_sum fun K _ => hstabA K
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hineq
    have hJpos := Finset.card_pos.2 hJne
    omega
  -- finiteness of the automorphism group
  have hfinAut : Finite (MarkedCurve.Aut (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n)) := by
    obtain ⟨Fix, hFix⟩ : ∃ Fix : Set (Γ.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ.N),
        Fix = {σ | (∀ y ∈ S, σ y = y) ∧
          ∀ y, ConnectedComponents.mk (σ y) = ConnectedComponents.mk y} := ⟨_, rfl⟩
    have hFixfin : Fix.Finite := by
      have hcomp : ∀ L : ConnectedComponents Γ.N,
          ∃ (V : TopologicalSpace.Opens Γ.N), (V : Set Γ.N) = ConnectedComponents.mk ⁻¹' {L} ∧
            ∃ G : Set (V ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ V), G.Finite ∧
              ∀ σ ∈ Fix, ∃ σL ∈ G, ∀ y : V, (σL y).1 = σ y.1 := by
        intro L
        let V : TopologicalSpace.Opens Γ.N := ⟨_, plumbFibre_isOpen_fibre L⟩
        refine ⟨V, rfl, ?_⟩
        have : CompactSpace V :=
          isCompact_iff_compactSpace.1 (plumbFibre_isClosed_fibre L).isCompact
        have : ConnectedSpace V :=
          isConnected_iff_connectedSpace.1 (plumbFibre_isConnected_fibre L)
        have hSV : (Subtype.val ⁻¹' S : Set V).Finite :=
          hSfin.preimage Subtype.val_injective.injOn
        have himV : (Subtype.val '' (Subtype.val ⁻¹' S : Set V) : Set Γ.N) =
            S ∩ ConnectedComponents.mk ⁻¹' {L} := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩
            exact ⟨hz, z.2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨y, h2⟩, h1, rfl⟩
        have hcard : hSV.toFinset.card = (S ∩ ConnectedComponents.mk ⁻¹' {L}).ncard := by
          rw [← Set.ncard_eq_toFinset_card _ hSV,
            ← Set.ncard_image_of_injective _ Subtype.val_injective, himV]
        have hrank : Module.finrank ℚ (VFC.HQ 1 V) = 2 * Γ.componentGenus L :=
          (plumbFibre_finrank_component Γ L).2
        have hfin := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.finite_fixing
          V hSV.toFinset (by
            rw [hrank, hcard]
            have := hstabΓ L
            omega)
        refine ⟨_, hfin, fun σ hσ => ?_⟩
        rw [hFix] at hσ
        have hmaps : ∀ (σ' : Γ.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ.N),
            (∀ y, ConnectedComponents.mk (σ' y) = ConnectedComponents.mk y) →
            ∀ y : V, σ' y.1 ∈ V := fun σ' h y => (h y.1).trans y.2
        have hσsymm : ∀ y, ConnectedComponents.mk (σ.symm y) = ConnectedComponents.mk y :=
          fun y => by
            have := hσ.2 (σ.symm y)
            rw [σ.apply_symm_apply] at this
            exact this.symm
        have hsmooth : ∀ (σ' : Γ.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ.N)
            (h : ∀ y : V, σ' y.1 ∈ V),
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : V => (⟨σ' y.1, h y⟩ : V)) := fun σ' h => by
          rw [← contMDiffOn_univ]
          refine plumbFibre_contMDiffOn_of_val V ?_
          exact (σ'.contMDiff.comp contMDiff_subtype_val).contMDiffOn
        let σL : V ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ V :=
          { toFun := fun y => ⟨σ y.1, hmaps σ hσ.2 y⟩
            invFun := fun y => ⟨σ.symm y.1, hmaps σ.symm hσsymm y⟩
            left_inv := fun y => Subtype.ext (σ.symm_apply_apply y.1)
            right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1)
            contMDiff_toFun := hsmooth σ _
            contMDiff_invFun := hsmooth σ.symm _ }
        refine ⟨σL, fun y hy => ?_, fun y => rfl⟩
        rw [hSV.mem_toFinset] at hy
        exact Subtype.ext (hσ.1 _ hy)
      choose V hV G hG hres using hcomp
      have : ∀ L, Finite (G L) := fun L => (hG L).to_subtype
      choose r hrG hr using hres
      have : Finite Fix := by
        refine Finite.of_injective
          (fun (σ : Fix) (L : ConnectedComponents Γ.N) => (⟨r L σ.1 σ.2, hrG L σ.1 σ.2⟩ : G L))
          fun σ σ' hh => Subtype.ext (Diffeomorph.ext fun y => ?_)
        have hy : y ∈ V (ConnectedComponents.mk y) := by
          rw [← SetLike.mem_coe, hV]; rfl
        have h1 := congrArg Subtype.val (congrFun hh (ConnectedComponents.mk y))
        dsimp only at h1
        have h2 := hr (ConnectedComponents.mk y) σ.1 σ.2 ⟨y, hy⟩
        have h3 := hr (ConnectedComponents.mk y) σ'.1 σ'.2 ⟨y, hy⟩
        rw [h1] at h2
        exact h2.symm.trans h3
      exact Set.toFinite _
    obtain ⟨Γ', hΓ'⟩ : ∃ Γ' : MarkedCurve g n, Γ' = ⟨Γ, mark, hlegal, hgen⟩ := ⟨_, rfl⟩
    rw [← hΓ']
    have key : ∀ e : MarkedCurve.Iso (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n)
        ⟨Γ, mark, hlegal, hgen⟩, ∀ y ∈ S, e.lift y ∈ S := by
      intro e y hy
      rw [hS] at hy ⊢
      rcases hy with ⟨z, hne, hz⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨e.lift z, fun h => hne (e.lift.toEquiv.injective h),
          (e.hom_ν y).symm.trans ((congrArg e.hom hz).trans (e.hom_ν z))⟩
      · refine Or.inr ⟨i, ?_⟩
        have h1 : e.hom (mark i) = mark i := e.hom_mark i
        exact h1.symm.trans ((congrArg e.hom hi).trans (e.hom_ν y))
    subst hΓ'
    have : Finite S := hSfin.to_subtype
    have hcm : ∀ e : MarkedCurve.Iso (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n)
        ⟨Γ, mark, hlegal, hgen⟩, Continuous (e.lift : Γ.N → Γ.N) := fun e => e.lift.continuous
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MarkedCurve.Aut (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n) →
        (ConnectedComponents Γ.N → ConnectedComponents Γ.N) × (S → S),
        ∀ e : MarkedCurve.Iso (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n)
          ⟨Γ, mark, hlegal, hgen⟩,
          (∀ y, (Ψ e).1 (ConnectedComponents.mk y) = ConnectedComponents.mk (e.lift y)) ∧
            ∀ y : S, ((Ψ e).2 y).1 = e.lift y.1 := by
      refine ⟨fun e => ((hcm e).connectedComponentsMap,
        fun y => ⟨_, key e y.1 y.2⟩), fun e => ⟨fun y => ?_, fun y => rfl⟩⟩
      rfl
    have hfibre : ∀ t, Finite {e : MarkedCurve.Aut (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n) //
        Ψ e = t} := by
      intro t
      by_cases hne : Nonempty {e : MarkedCurve.Aut (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n) //
          Ψ e = t}
      swap
      · rw [not_nonempty_iff] at hne
        infer_instance
      obtain ⟨⟨e0, he0⟩⟩ := hne
      have : Finite Fix := hFixfin.to_subtype
      have hmem : ∀ e : MarkedCurve.Iso (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n)
          ⟨Γ, mark, hlegal, hgen⟩, Ψ e = t → e.lift.trans e0.lift.symm ∈ Fix := by
        intro e he
        have h01 : Ψ e = Ψ e0 := he.trans he0.symm
        rw [hFix]
        refine ⟨fun y hy => ?_, fun y => ?_⟩
        · have h1 : e.lift y = e0.lift y := by
            rw [← (hΨ e).2 ⟨y, hy⟩, ← (hΨ e0).2 ⟨y, hy⟩, h01]
          show e0.lift.symm (e.lift y) = y
          rw [h1]
          exact e0.lift.symm_apply_apply y
        · have h1 : ConnectedComponents.mk (e.lift y) = ConnectedComponents.mk (e0.lift y) := by
            rw [← (hΨ e).1, ← (hΨ e0).1, h01]
          have h2 := congrArg (Continuous.connectedComponentsMap e0.lift.symm.continuous) h1
          change ConnectedComponents.mk (e0.lift.symm (e.lift y)) =
            ConnectedComponents.mk (e0.lift.symm (e0.lift y)) at h2
          rw [e0.lift.symm_apply_apply] at h2
          exact h2
      refine Finite.of_injective (fun e => (⟨_, hmem e.1 e.2⟩ : Fix)) fun e e' hh => ?_
      refine Subtype.ext (MarkedCurve.Iso.ext fun y => ?_)
      have h1 := congrArg (fun σ : Fix => σ.1 y) hh
      have h2 : e0.lift.symm (e.1.lift y) = e0.lift.symm (e'.1.lift y) := h1
      exact e0.lift.symm.toEquiv.injective h2
    exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv Ψ)
  have : Finite (MarkedCurve.Aut (⟨Γ, mark, hlegal, hgen⟩ : MarkedCurve g n)) := hfinAut
  show Finite (automorphismGroup (markedRelation g n) ⟨Γ, mark, hlegal, hgen⟩)
  refine Finite.of_surjective (autToMarkedAut g n ⟨Γ, mark, hlegal, hgen⟩) fun σ => ?_
  obtain ⟨f', hf', hm'⟩ := σ
  obtain ⟨e, he⟩ := Set.mem_range.1 hf'
  exact ⟨e, Subtype.ext he⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

end

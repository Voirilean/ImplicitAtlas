import ImplicitAtlas.Specs.Full.GW.AtlasRegularityHighOrder
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open Set

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic

theorem proved : HighOrder := by
  intro E X _ _ _ _ M_symp atlas J β _ g n _ hHol Idx _ data A a p hp l
  refine ⟨max 1 l + 2, fun k hk hPrep => ?_⟩
  have hord : EL.evaluationOrder k (max 1 l) p := by
    refine ⟨hp, ?_⟩
    have hkl : ((max 1 l : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  letI := J.ac.manifold
  obtain ⟨M, c, O, hO_open, hO_zero, hO_smooth⟩ := hPrep
  obtain ⟨R₁, hR₁_open, hR₁_zero, hR₁_sub, φ, hExt₁, hφ_smooth₁⟩ :=
    Lift.Basic.proved M_symp atlas J β g n hHol Idx data A a k p l hord M c O
      hO_open hO_zero hO_smooth
  obtain ⟨R₂, hR₂_open, hR₂_zero, hR₂_sub, F_dbar, hFdbar_smooth, hFdbar_eq⟩ :=
    Dbar.Basic.proved M_symp atlas J β g n hHol Idx data A a k p l hord M c O
      hO_open hO_zero hO_smooth
  obtain ⟨R₃, hR₃_open, hR₃_zero, hR₃_sub, F_pert, hFpert_smooth, hFpert_eq⟩ :=
    Pert.Basic.proved M_symp atlas J β g n hHol Idx data A a k p l hord M c O
      hO_open hO_zero hO_smooth R₁ hR₁_open hR₁_zero hR₁_sub φ hExt₁ hφ_smooth₁
  let R : Set M.U := R₂ ∩ R₃
  have hR_open : IsOpen R := hR₂_open.inter hR₃_open
  have hR_zero : (0 : M.U) ∈ R := ⟨hR₂_zero, hR₃_zero⟩
  have hR_sub_c : R ⊆ c.radius := fun t ht => hR₂_sub ht.1
  have hR_sub_R₁ : R ⊆ R₁ := fun t ht => hR₃_sub ht.2
  let c' : Coordinates M :=
    { exp := c.exp
      based := c.based
      smooth := c.smooth
      linearization := c.linearization
      transport := c.transport
      complexLinear := c.complexLinear
      identity := c.identity
      smoothTransport := c.smoothTransport
      radius := R
      isOpen := hR_open
      zero_mem := hR_zero
      continuousRep := fun t ht => c.continuousRep t (hR_sub_c ht) }
  let F : M.U × M.E → M.Y := fun q => F_dbar q.1 + F_pert q
  have hF_smooth_max : ContDiffOn ℝ (max 1 l : ℕ) F (R ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ (max 1 l : ℕ) (fun q : M.U × M.E => F_dbar q.1) (R ×ˢ Set.univ) :=
      hFdbar_smooth.comp contDiffOn_fst (fun q hq => hq.1.1)
    have h2 : ContDiffOn ℝ (max 1 l : ℕ) F_pert (R ×ˢ Set.univ) :=
      hFpert_smooth.mono (Set.prod_mono Set.inter_subset_right Subset.rfl)
    exact h1.add h2
  have hF_smooth_1 : ContDiffOn ℝ 1 F (R ×ˢ Set.univ) :=
    hF_smooth_max.of_le (by exact_mod_cast le_max_left 1 l)
  have hF_smooth_l : ContDiffOn ℝ l F (R ×ˢ Set.univ) :=
    hF_smooth_max.of_le (by exact_mod_cast le_max_right 1 l)
  have hExt' : Extends c' φ := by
    refine ⟨hExt₁.1, fun i => ?_⟩
    refine ⟨(hExt₁.2 i).1.mono (Set.prod_mono Subset.rfl hR_sub_R₁), fun t ht => ?_⟩
    exact (hExt₁.2 i).2 t (hR_sub_R₁ ht)
  have hF_eq : ∀ q : M.U × M.E, q.1 ∈ R → M.η (F q) = raw c' φ q := by
    intro q hq
    change M.η (F_dbar q.1 + F_pert q) = raw c' φ q
    rw [map_add, hFdbar_eq q.1 hq.1, hFpert_eq q hq.2]
    funext z v
    change c.transport (a.val.u (a.val.domain.curve.ν z)) (M.ξ q.1 (a.val.domain.curve.ν z))
        (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν (vary c q.1) z v) +
      c.transport (a.val.u (a.val.domain.curve.ν z)) (M.ξ q.1 (a.val.domain.curve.ν z))
        (GW.residual 0 (fun i => (FinFam data A i).pulled a.val.domain (vary c q.1) (φ q.1 i)) (M.coeff q.2) z v) =
      c.transport (a.val.u (a.val.domain.curve.ν z)) (M.ξ q.1 (a.val.domain.curve.ν z))
        (GW.residual (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν (vary c q.1))
          (fun i => (FinFam data A i).pulled a.val.domain (vary c q.1) (φ q.1 i)) (M.coeff q.2) z v)
    rw [← map_add]
    congr 1
    simp only [GW.residual, Pi.add_apply, Pi.zero_apply, zero_add]
  let b : Chart M :=
    { toCoordinates := c'
      φ := φ
      extendsMap := hExt'
      F := F
      equation := hF_eq
      differentiable := hF_smooth_1 }
  refine ⟨M, b, hF_smooth_l, fun i => ?_⟩
  exact ((hφ_smooth₁ i).mono (Set.prod_mono Subset.rfl hR_sub_R₁)).of_le
    (by exact_mod_cast le_max_right 1 l)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic

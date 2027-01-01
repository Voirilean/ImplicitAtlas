import ImplicitAtlas.Impl.Full.GW.FootLaws.Cont.Nonempty
import ImplicitAtlas.Impl.Full.GW.FootLaws.Cont.Empty

/-!
# Continuity of GW Footprint Maps (`chartPsi`)

Combines the three cases (`I = K`, `I ≠ ∅`, `I = ∅ ≠ K`) to prove `Continuous (chartPsi ...)`
for all `I ⊆ K`, matching Pardon §9.2 (`XT3_GW_ATLAS_FOOT_CONT`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.FootLaws.Cont.Main

theorem continuous_forget {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] (W : ClosedSymplectic V X)
    (D : GraphMetrics X) (hD : D.DMCompatible) (atlas : ThickeningAtlas)
    (hatlas : atlas.Holomorphic) (J : TameJ W) (β : H₂ X) (g n : ℕ)
    (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I))
    (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    (hst : ForgetStableStatement data β) (I K : Finset Idx) (hIK : I ⊆ K) :
    @Continuous ↥(zeroLocus data β I K) (GWSpace data β I)
      (@instTopologicalSpaceSubtype _ _ (τ K)) (τ I)
      (fun y => forget (hst I K hIK) y.val y.property) := by
  by_cases hEq : I = K
  · subst hEq
    exact continuous_forget_eq hIK (hst I I hIK)
  · have hKne : K.Nonempty := by
      by_contra hKemp
      rw [Finset.not_nonempty_iff_eq_empty] at hKemp
      subst hKemp
      exact hEq (Finset.subset_empty.mp hIK)
    by_cases hIne : I.Nonempty
    · exact continuous_forget_nonempty hτ hIK hIne (hst I K hIK)
    · have hIemp : IsEmpty ↥I := ⟨fun i => hIne ⟨i.1, i.2⟩⟩
      exact continuous_forget_empty hD hatlas hτ hIK hIemp hKne (hst I K hIK)

theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      ∀ (atlas : ThickeningAtlas), atlas.Holomorphic →
      ∀ (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J)
        (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
        (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        ∀ (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
          (hb : ForgetBijection hst) (I K : Finset Idx) (hIK : I ⊆ K),
            Continuous (chartPsi data β hs h hst hb I K hIK) := by
  intro V _ _ X _ _ W D hD atlas hatlas J β g n Idx _ data hs τ hτ h hst hb I K hIK
  letI : TopologicalSpace (GWSpace data β I) := τ I
  letI : TopologicalSpace (GWSpace data β K) := τ K
  letI : TopologicalSpace (ChartSpace data β hs I) := chartTop data β hs τ I
  letI : TopologicalSpace (ChartSpace data β hs K) := chartTop data β hs τ K
  have hforg := continuous_forget W D hD atlas hatlas J β g n Idx data τ hτ hst I K hIK
  refine Continuous.subtype_mk ?_ _
  refine continuous_induced_rng.mpr ?_
  have hcomp : (chartPt data β hs I ∘ fun y : ↥(GA.extraZero (gwCharts data β hs h) I K) =>
      (chartPt data β hs I).symm
        (forget (hst I K hIK) (chartPt data β hs K y.val)
          ((mem_extraZero_gw data β hs h I K y.val).1 y.property))) =
      (fun z : ↥(zeroLocus data β I K) => forget (hst I K hIK) z.val z.property) ∘
        (fun y : ↥(GA.extraZero (gwCharts data β hs h) I K) =>
          (⟨chartPt data β hs K y.val,
            (mem_extraZero_gw data β hs h I K y.val).1 y.property⟩ :
            ↥(zeroLocus data β I K))) := by
    funext y
    change chartPt data β hs I ((chartPt data β hs I).symm _) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hcomp]
  have hptK : Continuous (chartPt data β hs K) := continuous_induced_dom
  exact hforg.comp ((hptK.comp continuous_subtype_val).subtype_mk _)

end ImplicitAtlas.Impl.Full.GW.FootLaws.Cont.Main

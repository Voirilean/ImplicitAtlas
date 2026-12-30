import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Basic
import ImplicitAtlas.Impl.Full.GW.GromovCompactness.Basic
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic
import ImplicitAtlas.Impl.Full.GW.DMClassify.Basic

/-! # Existence of the Gromov × parameter topology (Pardon Def. 9.2.4)

Every finite family of thickening data carries a topology on its thickened
moduli space satisfying `Vertical.TopologyFor`. -/

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.TopologyExists

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
  [ChartedSpace V X]

/-- The five Gromov tests of Def. 9.1.3, assembled from the proved laws. -/
theorem gromovTests (W : ClosedSymplectic V X) (D : GraphMetrics X) (hD : D.DMCompatible)
    (J : TameJ W) (β : H₂ X) (g n : ℕ) : GromovTests D J β g n := by
  have hre := (ImplicitAtlas.Impl.Full.GW.DMClassify.Basic.proved D hD).2
  have laws := ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Basic.proved W D hD hre J β g n
  exact ⟨laws.1, laws.2.1, laws.2.2,
    ImplicitAtlas.Impl.Full.GW.GromovCompactness.Basic.proved W D hD hre J β g n,
    ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic.proved W D hD hre J β g n⟩

/-- A metric for the graphs `(φ_α, u)(C)` inside `(∏_α C_α) × X`. -/
theorem graphMetric (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
    (g n : ℕ) (ι : Type) [Fintype ι] (α : ι → ThickeningDatum g n atlas J) :
    Nonempty (AN.GraphMetric (∀ i, (α i).C) X) := by
  haveI := W.compact
  haveI := W.hausdorff
  haveI : FiniteDimensional ℝ V := W.symp.finite
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  haveI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V X
  haveI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V X
  haveI : ∀ i, T2Space (α i).C := fun i => (α i).family.geom.total_hausdorff
  haveI : ∀ i, SecondCountableTopology (α i).C := fun i => (α i).family.countC
  haveI : ∀ i, LocallyCompactSpace (α i).C := fun i => by
    haveI : FiniteDimensional ℝ (DM.TotalModel g (n + (α i).r)) := (α i).family.geom.total_finite
    haveI : ProperSpace (DM.TotalModel g (n + (α i).r)) := FiniteDimensional.proper ℝ _
    exact ChartedSpace.locallyCompactSpace (DM.TotalModel g (n + (α i).r)) (α i).family.C
  letI := TopologicalSpace.metrizableSpaceMetric ((∀ i, (α i).C) × X)
  exact ⟨⟨inferInstance, rfl⟩⟩

/-- Pulling a topology back along an equivalence and pushing it forward again. -/
private theorem coinduced_induced_equiv.{u, v} {A : Type u} {B : Type v} (e : A ≃ B)
    (t : TopologicalSpace B) :
    TopologicalSpace.coinduced e (TopologicalSpace.induced e t) = t := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  rw [isOpen_coinduced, isOpen_induced_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    have hSU : S = U := (Set.preimage_eq_preimage e.surjective).mp h
    exact hSU ▸ hS
  · intro hU
    exact ⟨U, hU, rfl⟩

/-- Def. 9.2.4 for an arbitrary finite family, empty or not. -/
theorem topologyFor (W : ClosedSymplectic V X) (D : GraphMetrics X) (hD : D.DMCompatible)
    (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ)
    (ι : Type) [Fintype ι] (α : ι → ThickeningDatum g n atlas J) :
    ∃ t : TopologicalSpace (ThickenedMapSpace J β α), Vertical.TopologyFor D t := by
  rcases isEmpty_or_nonempty ι with h | h
  · obtain ⟨t, ht, -⟩ := (gromovTests W D hD J β g n).realise
    refine ⟨TopologicalSpace.induced (emptyEquiv (J := J) (β := β) (α := α)) t,
      fun hne => absurd hne (not_nonempty_iff.mpr h), fun _ => ?_⟩
    rw [coinduced_induced_equiv]
    exact ht
  · obtain ⟨gm⟩ := graphMetric W atlas J g n ι α
    exact ⟨thickenedTopology gm, fun _ => ⟨gm, rfl⟩, fun he => absurd h (not_nonempty_iff.mpr he)⟩

namespace Main

theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      ∀ (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J) (I : Finset Idx),
        ∃ t : TopologicalSpace (GWSpace data β I), Vertical.TopologyFor D t := by
  intro V _ _ X _ _ W D hD atlas J β g n Idx _ data I
  exact topologyFor W D hD atlas J β g n I (FinFam data I)

end Main

end ImplicitAtlas.Impl.Full.GW.TopologyExists

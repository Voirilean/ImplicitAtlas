import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverLocal
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SheetCover

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

omit [IsManifold 𝓘(ℂ,ℂ) ω M] [ConnectedSpace M] in
theorem outside_critical (g : ℕ) (F : M → RiemannSphere) (hF : Continuous F)
    (hf : ∀ t, ∃ T : Finset M, (∀ x, x ∈ T ↔ F x = t) ∧ T.card ≤ g+1 ∧ T.Nonempty)
    (S : Finset M)
    (hl : ∀ x ∉ S, ∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ x x) ∧
      deriv u (chartAt ℂ x x) ≠ 0 ∧ ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        F ((chartAt ℂ x).symm z) = OnePoint.some (u z))
    (D : Set RiemannSphere) (hD : D.Finite) (hcrit : ∀ x ∈ S, F x ∈ D) :
    ∃ d : ℕ, 0 < d ∧ d ≤ g+1 ∧
      ∀ z : ↥(Dᶜ : Set RiemannSphere), ∃ T : Trivialization (Fin d) (restricted F Dᶜ), z ∈ T.baseSet := by
  have hI := sphere_open_infinite isOpen_univ Set.univ_nonempty
  obtain ⟨a,ha⟩ : Dᶜ.Nonempty := by
    by_contra h
    exact hI (hD.subset fun x _ => Classical.byContradiction (fun hx => h ⟨x,hx⟩))
  have hreg : ∀ x, F x ∈ Dᶜ → ∃ H : PartialHomeomorph M RiemannSphere,
      x ∈ H.source ∧ F =ᶠ[𝓝 x] H := by
    intro x hx
    obtain ⟨u,hu,hd,he⟩ := hl x (fun hs => hx (hcrit x hs))
    exact local_homeo F x u hu hd he
  have hfin : ∀ z ∈ Dᶜ, {x | F x = z}.Finite := by
    intro z _
    obtain ⟨T,hT,_⟩ := hf z
    exact T.finite_toSet.subset (fun x hx => (hT x).mpr hx)
  obtain ⟨T,hT,ht,⟨x,hx⟩⟩ := hf a
  have hx' : F x = a := (hT x).mp hx
  have he : Nat.card {x : M // F x = a} = T.card := by
    have he' : {x | F x = a} = (↑T : Set M) := Set.ext (fun x => (hT x).symm)
    change Nat.card ↥{x | F x = a} = T.card
    rw [he']
    simp [Nat.card_eq_fintype_card]
  refine ⟨Nat.card {x : M // F x = a},?_,by omega,?_⟩
  · rw [he]
    exact Finset.card_pos.mpr ⟨x,hx⟩
  exact finite_cover hF _ (sphere_compl_preconnected D hD) ⟨a,ha⟩ hfin ⟨x,hx'⟩ hreg

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

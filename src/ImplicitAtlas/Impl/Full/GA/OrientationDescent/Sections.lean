import ImplicitAtlas.Specs.Full.GA.OrientationDescent

/-! Pardon 4.1.3 and A.1.2–3: morphisms act on sections via germs.
The cover forces compatible morphisms to agree on associated sheaves. -/
noncomputable section
open CategoryTheory Opposite
namespace ImplicitAtlas.Full.GA

variable {X R : Type} [TopologicalSpace X] [CommRing R]
  {O O' : OrientationSystem X R} {B K : Set X} {s : ∀ x : ↥K, O.fiber x.val}

theorem IsSection.map (hs : IsSection O K s) (φ : O.openModule.Hom O'.openModule) :
    IsSection O' K (fun x => OrientationSystem.fiberMap (O := O) (O' := O') φ x.val (s x)) := by
  intro x
  obtain ⟨V, hx, a, ha⟩ := hs x
  refine ⟨V, hx, φ.app (op V) a, ?_⟩
  intro y hy
  dsimp only
  rw [ha y hy]
  exact HA.openGerm_map φ V y.val hy a

theorem IsRelativeSection.map (hs : IsRelativeSection O B K s)
    (φ : O.openModule.Hom O'.openModule) :
    IsRelativeSection O' B K
      (fun x => OrientationSystem.fiberMap (O := O) (O' := O') φ x.val (s x)) := by
  refine ⟨IsSection.map (O' := O') hs.1 φ, ?_⟩
  intro x hx
  dsimp only
  rw [hs.2 x hx]
  exact map_zero (OrientationSystem.fiberMap (O := O) (O' := O') φ x.val).hom

variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
  {A : Atlas X ι d} {e : OrientationIdentification A R O}
  {e' : OrientationIdentification A R O'} {φ ψ : O.openModule.Hom O'.openModule}

/-- The section maps on the associated sheaves are uniquely determined. -/
theorem RespectsOrientation.sheafify_unique (hφ : RespectsOrientation e e' φ)
    (hψ : RespectsOrientation e e' ψ) :
    HA.sheafifyOpenMap φ = HA.sheafifyOpenMap ψ := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext x
  exact ConcreteCategory.congr_hom (hφ.fiber_unique hψ x.val) (t.val x)

/-- It suffices that the target presheaf embed into its associated sheaf.
The condition is explicit pending the general sheaf comparison results. -/
theorem RespectsOrientation.unique_of_mono (hφ : RespectsOrientation e e' φ)
    (hψ : RespectsOrientation e e' ψ) [Mono (HA.toSheafification O'.openModule)] :
    φ = ψ := by
  apply (cancel_mono (HA.toSheafification O'.openModule)).mp
  rw [← HA.toSheafification_naturality, ← HA.toSheafification_naturality,
    hφ.sheafify_unique hψ]

end ImplicitAtlas.Full.GA
end

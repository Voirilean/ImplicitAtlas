import ImplicitAtlas.Specs.Full.GA.NormalComparison
import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification

/-! Pardon, Definitions 4.1.1–4.1.3. Virtual orientation descent.
The three conditions below concern the same identifications, including their
variation over each regular zero set. Uniqueness is a separate statement
about two equipped sheaves, never a field of a candidate orientation. -/
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.GA

variable {X R : Type} [TopologicalSpace X] [CommRing R]

/-- The map on fibres is induced by the sheaf morphism on the actual
neighbourhood colimits (A.1.2). -/
def OrientationSystem.fiberMap {O O' : OrientationSystem X R}
    (φ : O.openModule.Hom O'.openModule) (x : X) : O.fiber x ⟶ O'.fiber x :=
  HA.aroundStalkMap φ {x}

/-- In particular an isomorphism of the sheaves induces isomorphisms on
all fibres, with no independent choice of stalk maps. -/
def OrientationSystem.fiberIso {O O' : OrientationSystem X R}
    (φ : O.openModule.Hom O'.openModule) [IsIso φ] (x : X) : O.fiber x ≅ O'.fiber x where
  hom := fiberMap (O := O) (O' := O') φ x
  inv := fiberMap (O := O') (O' := O) (inv φ) x
  hom_inv_id := by
    unfold fiberMap
    rw [← HA.aroundStalkMap_comp, IsIso.hom_inv_id]
    exact HA.aroundStalkMap_id O.openModule {x}
  inv_hom_id := by
    unfold fiberMap
    rw [← HA.aroundStalkMap_comp, IsIso.inv_hom_id]
    exact HA.aroundStalkMap_id O'.openModule {x}

variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}

/-- Def. 4.1.3: preservation of sections in both directions, equivariance
(including the stabilizers of Def. 4.1.2), and compatibility with the
normal comparison along every footprint. The latter includes the product
and model obligations, so it cannot hold by omitting the comparisons. -/
def CompatibleIdentification (A : Atlas X ι d) (R : Type) [CommRing R]
    (O : OrientationSystem X R) (e : OrientationIdentification A R O) : Prop :=
  SheafIdentification A R O e ∧ EquivariantIdentification A R O e ∧ NormalCompatible A R O e

/-- A rank-one local system admits virtual orientation data. -/
def IsOrientation (A : Atlas X ι d) (R : Type) [CommRing R] (O : OrientationSystem X R) : Prop :=
  ∃ e : OrientationIdentification A R O, CompatibleIdentification A R O e

variable {A : Atlas X ι d} {O O' : OrientationSystem X R}

/-- Recover the lower footprint from the upper one and the given transition:
the intermediate point in the composition law is forced by the graph of ψ. -/
theorem orientationFoot {I J : Finset ι} (h : I ⊆ J) {x : X}
    {y : A.Regular I} {z : A.Regular J} (p : Foot A.transitions I J z.val y.val)
    (q : Foot A.transitions ∅ J z.val (A.base x)) :
    Foot A.transitions ∅ I y.val (A.base x) := by
  obtain ⟨w, hw, pw⟩ :=
    (A.compatible.2.1 ∅ I J (Finset.empty_subset I) h z.val (A.base x)).mp q
  obtain ⟨_, _, hw⟩ := hw
  obtain ⟨_, _, hy⟩ := p
  have eq : w = y.val := hw.symm.trans hy
  exact eq ▸ pw

/-- The comparison square in the direction starting with a point over x
in chart J. The same comparison law works for every choice of local model. -/
theorem CompatibleIdentification.compare {e : OrientationIdentification A R O}
    (he : CompatibleIdentification A R O e) (u : NormalComparisonLaws A R)
    {I J : Finset ι} (h : I ⊆ J) (x : X) (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) (q : Foot A.transitions ∅ J z.val (A.base x))
    (c : NormalModel A I J y z) :
    (e I x y (orientationFoot (A := A) (x := x) (y := y) (z := z) h p q)).toLinearMap =
      (NormalComparison A R u I J h y z p c).toLinearMap ∘ₗ (e J x z q).toLinearMap := by
  obtain ⟨_, _, _, _, _, _, square⟩ := he.2.2
  apply LinearMap.ext
  intro v
  exact square I J h y z x (orientationFoot (A := A) (x := x) (y := y) (z := z) h p q) p c v

/-- A morphism of equipped sheaves commutes with every identification. -/
def RespectsOrientation (e : OrientationIdentification A R O)
    (e' : OrientationIdentification A R O') (φ : O.openModule.Hom O'.openModule) : Prop :=
  ∀ (I : Finset ι) (x : X) (y : A.Regular I) (p : Foot A.transitions ∅ I y.val (A.base x))
    (v : O.fiber x),
    e' I x y p (OrientationSystem.fiberMap (O := O) (O' := O') φ x v) = e I x y p v

/-- The covering axiom forces the stalk maps of any two compatible morphisms
to agree. This does not assert that such a morphism exists. -/
theorem RespectsOrientation.fiber_unique {e : OrientationIdentification A R O}
    {e' : OrientationIdentification A R O'} {φ ψ : O.openModule.Hom O'.openModule}
    (hφ : RespectsOrientation e e' φ) (hψ : RespectsOrientation e e' ψ) (x : X) :
    OrientationSystem.fiberMap (O := O) (O' := O') φ x =
      OrientationSystem.fiberMap (O := O) (O' := O') ψ x := by
  obtain ⟨I, y, hy, p⟩ := A.covering x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact (e' I x ⟨y, hy⟩ p).injective
    ((hφ I x ⟨y, hy⟩ p v).trans (hψ I x ⟨y, hy⟩ p v).symm)

/-- Def. 4.1.3, unique up to unique isomorphism. Uniqueness is for the
actual natural transformation preserving the data, not for bare modules. -/
def OrientationUniqueIsomorphism (A : Atlas X ι d) (R : Type) [CommRing R] : Prop :=
  ∀ (O O' : OrientationSystem X R) (e : OrientationIdentification A R O)
      (e' : OrientationIdentification A R O'),
    CompatibleIdentification A R O e → CompatibleIdentification A R O' e' →
      ∃! φ : O.openModule.Hom O'.openModule, IsIso φ ∧ RespectsOrientation e e' φ

end ImplicitAtlas.Full.GA
end

import ImplicitAtlas.Specs.Full.SA.SteenrodChains
import VirtualFundamentalClass.Specs.NeighborhoodLimit

/-!
# The rational neighborhood shadow
Pardon (5.0.1)–(5.0.2), end of §5.4 and A.9.9–11, and roadmap §7.
We compare on intermediate finite polyhedra, never by dualizing an open window.
The graph of the comparison tests a singular class on every closed partition
nerve against the column-zero projections of the actual derived-limit class.
-/

open CategoryTheory
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.Full.SA

-- SA03 calls the chain map steenrodPush R f. The degree-first form in the
-- neighborhood API denotes exactly its SA04 action on homology.
scoped notation:max "steenrodPush" => ImplicitAtlas.Full.SA.steenrodPush
scoped notation:max "steenrodPush " R:arg => ImplicitAtlas.Full.SA.steenrodPush R
scoped notation:max "steenrodPush " R:arg f:arg => ImplicitAtlas.Full.SA.steenrodPush R f
scoped notation:max "steenrodPush " R:arg d:arg f:arg => steenrodPushH R f d

section Pushforward
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compatibility of the two-argument form with SA03. -/
theorem shadow_chain_push (R : Type) [CommRing R] (f : C(X,Y)) :
    steenrodPush R f = ImplicitAtlas.Full.SA.steenrodPush R f := rfl

/-- The degree-first action is the map induced by that same chain map. -/
theorem shadow_homology_push (R : Type) [CommRing R] (d : ℤ) (f : C(X,Y)) :
    steenrodPush R d f =
      HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.steenrodPush R f) (-d) := rfl

end Pushforward

/-- A realization of a finite abstract simplicial complex, including the
empty realization. The coordinate support must be one of its faces. -/
def FinitePolyhedron (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (m : ℕ) (F : Set (Set (Fin m))),
    (∀ A ∈ F, ∀ D ⊆ A, D ∈ F) ∧
    Nonempty (X ≃ₜ {w : Fin m → ℝ //
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ {i | w i ≠ 0} ∈ F})

namespace Shadow
variable {X : Type} [TopologicalSpace X]

/-- Vertices in the singular simplex model used by VFC at revision 212. -/
def vertex (d : ℕ) (i : Fin (d+1)) : SimplexCategory.toTop.obj (SimplexCategory.mk d) :=
  ⟨(fun j : Fin (d+1) => if j = i then 1 else 0), by
    change (∑ j : Fin (d+1), if j = i then (1 : NNReal) else 0) = 1
    simp⟩

abbrev Simplex (X : Type) [TopologicalSpace X] (d : ℕ) :=
  (SimplexCategory.toTop.obj (SimplexCategory.mk d) ⟶ TopCat.of X)

def coefficients (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) : Simplex X d →₀ ℚ :=
  (singularChainComplex ℚ X).iCycles d a

/-- The actual partition piece containing the point, unique by disjointness. -/
def label (P : Pieces X) (x : X) : ↥P.parts :=
  ⟨(P.covers x).choose, (P.covers x).choose_spec.1⟩

/-- All labels met by one small simplex belong to a common closed-nerve face.
At x one can remove the finitely many closed pieces missing x to get a
neighborhood with this property. -/
def Small (P : Pieces X) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) : Prop :=
  ∀ σ ∈ (coefficients d a).support, ∃ x : X, ∀ t, x ∈ closure (label P (σ t)).val

/-- Oriented vertex map to the closed-cover nerve. A repeated label gives
zero, and an invalid face (unused for small simplices) is also sent to zero. -/
def simplexImage (P : Pieces X) (d : ℕ) (σ : Simplex X d) : NerveGroup ℚ P d := by
  classical
  letI := nerveOrder P
  let g : Fin (d+1) → ↥P.parts := fun i => label P (σ (vertex d i))
  let T := Finset.univ.image g
  exact if h : T.card = d+1 ∧ ∃ x : X, ∀ E ∈ T, x ∈ closure E.val then
    Finsupp.single (⟨T,h⟩ : nerveFaces P d) (pullSign g Finset.univ : ℚ)
  else 0

def nerveImage (P : Pieces X) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) :
    NerveGroup ℚ P d :=
  (Finsupp.linearCombination ℚ (simplexImage P d)) (coefficients d a)

/-- The q = 0 component in (A.9.9), in the oriented basis from SA03. -/
def projection (P : Pieces X) (d : ℕ)
    (a : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ))) : NerveGroup ℚ P d :=
  nerveBasis ℚ X P d (by
    have c : ((nerveSystem ℚ X).obj P).X (-(d : ℤ) - (0 : ℕ)) :=
      (derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ)) a 0 (OrderHom.const _ P)
    rw [Nat.cast_zero, sub_zero] at c
    exact c)

/-- Equality of the two Čech images in (5.0.1), tested modulo actual nerve
boundaries. Require small representatives and agreement for every choice. -/
def Matches (d : ℕ) (z : SteenrodH ℚ X d) (y : VFC.HQ d X) : Prop :=
  ∀ P : Pieces X,
    (∃ a : (singularChainComplex ℚ X).cycles d,
      (singularChainComplex ℚ X).homologyπ d a = y ∧ Small P d a) ∧
    ∀ a : (singularChainComplex ℚ X).cycles d,
      (singularChainComplex ℚ X).homologyπ d a = y → Small P d a →
      ∀ b : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ)),
        (derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ)) b = z →
          ∃ e : NerveGroup ℚ P (d+1),
            projection P d b - nerveImage P d a = nerveBoundary ℚ P d e

/-- The singular generator is the unit coefficient on the unique 0-simplex. -/
def SingularUnit (y : VFC.HQ 0 Unit) : Prop :=
  ∃ a : (singularChainComplex ℚ Unit).cycles 0,
    (singularChainComplex ℚ Unit).homologyπ 0 a = y ∧
    coefficients 0 a = Finsupp.single (ContinuousMap.const _ () : Simplex Unit 0) 1

/-- The Steenrod generator has unit coefficient on the unique actual vertex
at every stage. Empty parts are never vertices. -/
def SteenrodUnit (z : SteenrodH ℚ Unit 0) : Prop :=
  ∃ b : (derivedLimit (nerveSystem ℚ Unit)).cycles (-(0 : ℤ)),
    (derivedLimit (nerveSystem ℚ Unit)).homologyπ (-(0 : ℤ)) b = z ∧
    ∀ P : Pieces Unit, ∃ v : nerveFaces P 0, projection P 0 b = Finsupp.single v 1

end Shadow

/-- The singular class specified by all the stage equations. Existence and
uniqueness on finite polyhedra are obligations in PolyhedralComparisonStatement. -/
def polyhedralImage (X : Type) [TopologicalSpace X] (_h : FinitePolyhedron X)
    (d : ℕ) (z : SteenrodH ℚ X d) : VFC.HQ d X :=
  Classical.epsilon (Shadow.Matches d z)

/-- The comparison is required to be the normalized natural linear isomorphism
of (5.0.2) on finite polyhedra, with graph fixed by (5.0.1). -/
def PolyhedralComparisonStatement : Prop :=
  (∀ (X : Type) [TopologicalSpace X] (h : FinitePolyhedron X),
    CompactSpace X ∧ T2Space X ∧ ∀ d : ℕ,
      (∀ z : SteenrodH ℚ X d, ∃! y : VFC.HQ d X, Shadow.Matches d z y) ∧
      (∀ z y, Shadow.Matches d z y ↔ y = polyhedralImage X h d z) ∧
      ∃ e : SteenrodH ℚ X d ≃ₗ[ℚ] VFC.HQ d X, ∀ z, e z = polyhedralImage X h d z) ∧
  (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (h : FinitePolyhedron X) (k : FinitePolyhedron Y) (d : ℕ)
    (f : C(X,Y)) (z : SteenrodH ℚ X d),
      polyhedralImage Y k d (steenrodPushH ℚ f d z) =
        VFC.push d f (polyhedralImage X h d z)) ∧
  (∃ h : FinitePolyhedron Unit,
    (∃! z, Shadow.SteenrodUnit z) ∧ (∃! y, Shadow.SingularUnit y) ∧
    ∀ z, Shadow.SteenrodUnit z → Shadow.SingularUnit (polyhedralImage Unit h 0 z))

variable {B : Type} [TopologicalSpace B]

/-- One route from the support through a finite polyhedron to an open window. -/
def throughPolyhedron (d : ℕ) (S : Set B) (z : SteenrodH ℚ ↥S d) (W : VFC.Windows S)
    (K : Set B) (h : FinitePolyhedron ↥K) (i : S ⊆ K) (j : K ⊆ W.val) : VFC.HQ d ↥W.val :=
  VFC.push d (VFC.incl j) (polyhedralImage ↥K h d (steenrodPushH ℚ (VFC.incl i) d z))

def IsWindowShadow (d : ℕ) (S : Set B) (z : SteenrodH ℚ ↥S d)
    (v : VFC.LocalClass d S) : Prop :=
  ∀ (W : VFC.Windows S) (K : Set B) (h : FinitePolyhedron ↥K) (i : S ⊆ K) (j : K ⊆ W.val),
    v.val W = throughPolyhedron d S z W K h i j

/-- A window admits a compact polyhedral neighborhood inside it. This
also applies with S enlarged to the union of finitely many compact choices. -/
def PolyhedraCofinal (B : Type) [TopologicalSpace B] : Prop :=
  ∀ S : Set B, IsCompact S → ∀ W : VFC.Windows S,
    ∃ K : Set B, FinitePolyhedron ↥K ∧ IsCompact K ∧ S ⊆ interior K ∧ K ⊆ W.val

def WindowIndependence (d : ℕ) (S : Set B) (z : SteenrodH ℚ ↥S d) : Prop :=
  ∀ (W : VFC.Windows S) (K L : Set B) (h : FinitePolyhedron ↥K) (k : FinitePolyhedron ↥L)
    (i : S ⊆ K) (j : K ⊆ W.val) (a : S ⊆ L) (b : L ⊆ W.val),
    throughPolyhedron d S z W K h i j = throughPolyhedron d S z W L k a b

/-- Every family obtained from intermediate polyhedra is compatible. -/
def WindowCompatibility (d : ℕ) (S : Set B) (z : SteenrodH ℚ ↥S d) : Prop :=
  ∀ (a : ∀ W : VFC.Windows S, VFC.HQ d ↥W.val),
    (∀ W, ∃ (K : Set B) (h : FinitePolyhedron ↥K) (i : S ⊆ K) (j : K ⊆ W.val),
      a W = throughPolyhedron d S z W K h i j) → VFC.Compatible d S a

/-- Naturality for a continuous map of supports extending over a given
pair of windows. This includes maps of ambient pairs by restriction. -/
def WindowNaturality {D : Type} [TopologicalSpace D] (d : ℕ) (S : Set B) (T : Set D) : Prop :=
  ∀ (f : C(↥S,↥T)) (U : VFC.Windows S) (W : VFC.Windows T)
    (g : C(↥U.val,↥W.val)),
    g.comp (VFC.incl U.property.2) = (VFC.incl W.property.2).comp f →
    ∀ (z : SteenrodH ℚ ↥S d) (v : VFC.LocalClass d S) (w : VFC.LocalClass d T),
      IsWindowShadow d S z v → IsWindowShadow d T (steenrodPushH ℚ f d z) w →
      VFC.push d g (v.val U) = w.val W

/-- Roadmap §§1,7. No connectedness or nonemptiness hypotheses. No
finite-type assumption on W, and no bijectivity claim for the shadow. -/
def NeighborhoodShadowStatement : Prop :=
  PolyhedralComparisonStatement ∧
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
    PolyhedraCofinal B ∧ ∀ S : Set B, IsCompact S → ∀ d : ℕ,
      (∀ z : SteenrodH ℚ ↥S d, WindowIndependence d S z ∧ WindowCompatibility d S z ∧
        ∃! v : VFC.LocalClass d S, IsWindowShadow d S z v) ∧
      ∀ (D : Type) [TopologicalSpace D] [T2Space D] [SecondCountableTopology D] [CompactSpace D]
        (m : ℕ) [ChartedSpace (VFC.Rn m) D] [IsManifold 𝓘(ℝ, VFC.Rn m) ∞ D],
        ∀ T : Set D, IsCompact T → WindowNaturality d S T

end ImplicitAtlas.Full.SA
end

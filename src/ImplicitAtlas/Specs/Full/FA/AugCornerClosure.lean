import ImplicitAtlas.Specs.Full.FA.AugCornerValueParts

open CategoryTheory
open scoped Classical DirectSum

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerClosure

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

set_option maxHeartbeats 4000000

/-- Projection of the total cochain onto the term of a single flag. -/
def component {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p) :
    flagSum G q →ₗ[R] (flagValue G σ).X (q + (p : ℤ)) :=
  (DirectSum.component R (BarFlag S p) (fun τ => (flagValue G τ).X (q + (p : ℤ))) σ).comp
    (DirectSum.component R ℕ (fun k => flagColumn G k (q + (k : ℤ))) p)

/-- In the face differential, the map between the endpoint terms of a coface and a face. -/
def cofaceMap {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    (G : Diagram R S) {p : ℕ} (σ : BarFlag S p) (τ : BarFlag S (p + 1))
    (l : τ 0 ≤ σ 0) (r : σ (Fin.last p) ≤ τ (Fin.last (p + 1))) :
    flagValue G τ ⟶ flagValue G σ :=
  G.map (τ.monotone (Fin.zero_le _)) (σ.monotone (Fin.zero_le _)) l r

/-- The internal differential survives projection onto a positive-length flag ending at the
distinguished top vertex, after a linear map kills every coface contribution. -/
def FlagStatement : Prop :=
  ∀ {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    (G : Diagram R S) (top : S) (p : ℕ) (hp : 1 ≤ p) (σ : BarFlag S p)
    (ht : σ (Fin.last p) = top) (M : Type) [AddCommGroup M] [Module R M]
    (Ψ : (flagValue G σ).X (1 + (p : ℤ)) →ₗ[R] M)
    (hface : ∀ (τ : BarFlag S (p + 1)) (i : Fin (p + 2)), flagFace τ i = σ →
      ∀ (l : τ 0 ≤ σ 0) (r : σ (Fin.last p) ≤ τ (Fin.last (p + 1)))
        (y : (flagValue G τ).X (1 + (p : ℤ))),
          Ψ (((cofaceMap G σ τ l r).f (1 + (p : ℤ))).hom y) = 0)
    (a : (G.obj top top le_rfl).X 1)
    (β : flagSum G 0) (κ : flagSum (restrictDiagram G (belowTop top)) (0 + 1)),
    inclSum G (belowTop top) (0 + 1) κ = -vertexInclAux G top (0 + 1) a - flagD G 0 β →
    Ψ (((flagValue G σ).d (0 + (p : ℤ)) (1 + (p : ℤ))).hom
      (component G 0 p σ β)) = 0

/-- The map from the full relative complex at the endpoints of the flag to the relative
complex localized at the point, with the atlas enlarged to the initial stratum. -/
def pointMap (c : GeomContext) (t : FlowTriple c.P) {a b : c.F.X.Strata t}
    (i : a ≤ b) (x : ↥(closedStratum (c.subB.atlas t a).baseStrata ⟨a, le_refl _⟩)) :
    relV c.data t i ⟶ ((virtualRel (closedA c.data t (le_refl a)) c.R
      (c.data.units t a)).obj (pointK x)) :=
  extendMap c.data t (le_refl a) i ≫
    (virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).res
      (fullSupport _) (pointK x) (Set.subset_univ _)

/-- At an open point of the first stratum of a saturated flag ending at the top, every
coface contribution vanishes after the atlas enlargement and restriction. -/
def SupportStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (p : ℕ) (σ : BarFlag (c.F.X.Strata t) p)
    (ht : σ (Fin.last p) = c.top t h) (hc : (σ 0).codim = p)
    (hn : ¬ IsTopPair (σ 0) (σ (Fin.last p)))
    (x : ↥(closedStratum (c.subB.atlas t (σ 0)).baseStrata ⟨σ 0, le_refl _⟩))
    (hx : (c.subB.atlas t (σ 0)).baseStrata.level x.val = ⟨σ 0, le_refl _⟩)
    (τ : BarFlag (c.F.X.Strata t) (p + 1)) (j : Fin (p + 2)), flagFace τ j = σ →
    ∀ (l : τ 0 ≤ σ 0) (r : σ (Fin.last p) ≤ τ (Fin.last (p + 1)))
      (m : ℤ) (y : (flagValue (bdDiag (c.coh t)) τ).X m),
    (((eqToHom (bdTerm_of_not c.data t (σ.monotone (Fin.zero_le (Fin.last p))) hn) ≫
       AugmentedFlow.shiftMap (pointMap c t (σ.monotone (Fin.zero_le (Fin.last p))) x)
          ((σ 0).codim : ℤ)).f m).hom
      (((cofaceMap (bdDiag (c.coh t)) σ τ l r).f m).hom y)) = 0

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerClosure

import ImplicitAtlas.Specs.Full.FA.FlowFactors
import ImplicitAtlas.Specs.Full.FA.CofibrantFlow

/-!
# FA05-CF-A · Pardon, Def. 7.4.1–7.4.2 and Lemmas 7.4.3–7.4.4 (§7.4, pp. 59–60): cofibrant
complexes, cofibrations of complexes, cofibrant F-modules and the colimit conditions

Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6), §7.4.
The coefficient complexes are the `SuperComplex R` of `FModuleModels` (Def. 7.1.4(iii):
`ℤ`-graded cochain complexes of `R`-modules with the super tensor product).

* **Def. 7.4.1.**  A complex is *cofibrant* iff it is projective as a module
  (`Cofibrant R K`, termwise); a map of complexes is a *cofibration* iff it is injective with
  cofibrant cokernel (`IsCofibration`, termwise `flowCofibration`: monomorphism with projective
  cokernel); compositions of cofibrations are cofibrations (`IsCofibration.comp_stmt`).
* **Def. 7.4.2.**  An F-module `W` is cofibrant iff (i) each `W(σ, p, q)` is cofibrant and
  (ii) the boundary map (7.4.1) `colim_{s ∈ ∂S_W(σ,p,q)} W(σ,p,q,s) → W(σ,p,q)` is a cofibration
  (`FModule.IsCofibrant`, `boundary`; `W.boundaryMap` is from `FModuleDiagram`).
* **Lemma 7.4.3.**  If `W` is cofibrant, then for every `s₀ ∈ S_W(σ,p,q)` the map
  (7.4.2) `colim_{s ∈ S_W, s ≺ s₀} W(σ,p,q,s) → W(σ,p,q,s₀)` is a cofibration (`lowerMap`,
  `cofibration_lowerMap_stmt`).
* **Lemma 7.4.4.**  If `W` is cofibrant and `S ⊆ T ⊆ S_W(σ,p,q)` are finite downward closed
  subsets, then `colim_S W(σ,p,q,s) → colim_T W(σ,p,q,s)` (7.4.5) is a cofibration; in
  particular `colim_T W(σ,p,q,s)` is cofibrant (`setMap`, `cofibration_setMap_stmt`,
  `cofibrant_colimit_setDiagram_stmt`).

Definitions and statements; the proofs of Lemmas 7.4.3–7.4.4 are the content of the `Impl` cards
descending from this one. The substantive lemmas are stated as `_stmt` propositions (hypotheses
inside the proposition); the `Impl` cards prove them under the names of the paper.
The hypotheses are exactly those of the paper: nothing here assumes that the structure maps of
`W` are monomorphisms, that `S_W` is finite, or that homology vanishes in negative degrees.
The colimits over finite subsets of `S_W` (and over `∂S_W`) exist because complexes of
`R`-modules are cocomplete (`hasColimit_setDiagram_of_finite`,
`hasColimit_boundaryDiagram_of_finite`); the `HasColimit` hypotheses of the `_stmt` propositions
are therefore always satisfiable.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! The coefficient ring is small (`R : Type`), as in the targets of the `FA` cards; this is what
makes the colimits over (finite, hence small) subsets of `S_W` exist by cocompleteness. -/

/-! ### Def. 7.4.1: cofibrant complexes and cofibrations -/

/-- The underlying `R`-linear map of a morphism of `ModuleCat R`. -/
def lmap {R : Type} [CommRing R] {M N : ModuleCat R} (f : M ⟶ N) : ↥M →ₗ[R] ↥N := f.hom

/-- Def. 7.4.1: a complex is *cofibrant* iff it is projective as a module, i.e. termwise
projective (a product of projectives is projective). -/
def Cofibrant (R : Type) [CommRing R] (K : SuperComplex R) : Prop :=
  ∀ i : ℤ, Module.Projective R ↥(K.X i)

/-- The differential of a cochain complex read as a map `K(i) → K(i+1)` (convenience for the
boundary language of Lemmas 7.4.8–7.4.11). -/
def dd {R : Type} [CommRing R] (K : SuperComplex R) (i : ℤ) : K.X i ⟶ K.X (i + 1) :=
  K.d i (i + 1)

/-- The differential `K(-1) → K(0)` (the boundary map of Lemmas 7.4.8–7.4.9). -/
def ddm1 {R : Type} [CommRing R] (K : SuperComplex R) : K.X (-1) ⟶ K.X 0 :=
  K.d (-1) 0

/-- The homology functor `K ↦ H_i(K)` of the category of cochain complexes. -/
abbrev Hf (R : Type) [CommRing R] (i : ℤ) : SuperComplex R ⥤ ModuleCat R :=
  HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i

/-- Def. 7.4.1: a map of complexes is a *cofibration* iff it is injective with cofibrant
cokernel; termwise this is `flowCofibration`. -/
def IsCofibration (R : Type) [CommRing R] {K L : SuperComplex R} (f : K ⟶ L) : Prop :=
  ∀ i : ℤ, flowCofibration (lmap (f.f i))

namespace IsCofibration

variable {R : Type} [CommRing R] {K L : SuperComplex R} {f : K ⟶ L}

/-- Def. 7.4.1: a cofibration is termwise injective. -/
theorem injective (hf : IsCofibration R f) : ∀ i : ℤ, Function.Injective (lmap (f.f i)) :=
  fun i => (hf i).1

/-- Def. 7.4.1: a cofibration has cofibrant cokernel (termwise). -/
theorem cokernel_cofibrant (hf : IsCofibration R f) :
    ∀ i : ℤ, Module.Projective R (↥(L.X i) ⧸ LinearMap.range (lmap (f.f i))) :=
  fun i => (hf i).2

/-- Def. 7.4.1 ("it is easy to check that a composition of cofibrations is again a
cofibration"): compositions of cofibrations are cofibrations. -/
def comp_stmt {M : SuperComplex R} (f : K ⟶ L) (g : L ⟶ M) : Prop :=
  IsCofibration R f → IsCofibration R g → IsCofibration R (f ≫ g)

end IsCofibration

/-! ### Def. 7.4.2: cofibrant F-modules -/

variable {R : Type} [CommRing R] {Z : SemiBase} {P : Generators Z}

/-- Def. 7.4.2: an F-module `W` (over the complexes `SuperComplex R`) is *cofibrant* iff
(i) each `W(σ, p, q)` is a cofibrant complex and (ii) the boundary map (7.4.1)
`colim_{s ∈ ∂S_W(σ,p,q)} W(σ,p,q,s) → W(σ,p,q)` is a cofibration. -/
structure FModule.IsCofibrant (W : FModule (SuperComplex R) P) : Prop where
  /-- (i) each value `W(σ, p, q)` is a projective (cofibrant) complex. -/
  obj : ∀ t : FlowTriple P, Cofibrant R (W.obj t)
  /-- (ii) the boundary map (7.4.1) is a cofibration of complexes. -/
  boundary : ∀ (t : FlowTriple P) (h : W.Supp t) [HasColimit (W.boundaryDiagram t h)],
      IsCofibration R (W.boundaryMap t h)

namespace FModule

variable (W : FModule (SuperComplex R) P)

/-! ### Lemmas 7.4.3–7.4.4: colimits over downward closed subsets of `S_W` -/

/-- The inclusion functor of a subset `S` of the poset `S_W(σ,p,q)` of decompositions. -/
def setInclusion (t : FlowTriple P) (S : Set (Strata W t)) :
    {s : Strata W t // s ∈ S} ⥤ Strata W t where
  obj := Subtype.val
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The diagram `(s ∈ S) ↦ W(σ,p,q,s) = ⊗ W(factors of s)`, restriction of `W.strataDiagram`. -/
def setDiagram (t : FlowTriple P) (S : Set (Strata W t)) :
    {s : Strata W t // s ∈ S} ⥤ SuperComplex R :=
  setInclusion W t S ⋙ W.strataDiagram t

/-- The cocone over `W.setDiagram t S` given by the structure maps (7.1.6) `W(s) → W(t)`. -/
def setCocone (t : FlowTriple P) (S : Set (Strata W t)) : Cocone (W.setDiagram t S) where
  pt := W.obj t
  ι :=
    { app := fun s => W.compose s.1.1
      naturality := by
        intro s s' f
        exact Strata.map_compose (leOfHom f) }

/-- A subset of `S_W(σ,p,q)` is *downward closed* if it contains every decomposition preceding
one of its elements (the "finite downward closed" subsets of Lemmas 7.4.4, 7.4.7). -/
def IsDownwardClosed (t : FlowTriple P) (S : Set (Strata W t)) : Prop :=
  ∀ s ∈ S, ∀ s' : Strata W t, s' ≤ s → s' ∈ S

/-- Lemma 7.4.4: for `S ⊆ T`, the canonical map `colim_S → colim_T` induced by the inclusions
of the diagrams (7.4.5); the colimits exist by `hasColimit_setDiagram_of_finite` and are taken
here as instance hypotheses so that the statement applies verbatim to any `S ⊆ T`. -/
def setMap (t : FlowTriple P) (S T : Set (Strata W t)) (h : S ⊆ T)
    [HasColimit (W.setDiagram t S)] [HasColimit (W.setDiagram t T)] :
    colimit (W.setDiagram t S) ⟶ colimit (W.setDiagram t T) :=
  colimit.desc _
    { pt := colimit (W.setDiagram t T)
      ι :=
        { app := fun s => colimit.ι (W.setDiagram t T) ⟨s.1, h s.2⟩
          naturality := by
            intro s s' f
            exact (colimit.cocone (W.setDiagram t T)).ι.naturality
              (X := ⟨s.1, h s.2⟩) (Y := ⟨s'.1, h s'.2⟩) (homOfLE (leOfHom f)) } }

/-- Lemma 7.4.3: the map (7.4.2) `colim_{s ≺ s₀} W(σ,p,q,s) → W(σ,p,q,s₀)` induced by the
structure maps for the coarsenings `s ≤ s₀`, `s ≠ s₀`. -/
def lowerMap (t : FlowTriple P) (s₀ : Strata W t) [HasColimit (W.setDiagram t {s | s < s₀})] :
    colimit (W.setDiagram t {s | s < s₀}) ⟶ s₀.obj :=
  colimit.desc _
    { pt := s₀.obj
      ι :=
        { app := fun s => Strata.map (le_of_lt s.2)
          naturality := by
            intro s s' f
            exact Strata.map_comp (leOfHom f) (le_of_lt s'.2) } }

/-- Every finite subset `S` of `S_W` has a colimit of its diagram: complexes of `R`-modules are
cocomplete (colimits of complexes are computed termwise). -/
theorem hasColimit_setDiagram_of_finite (t : FlowTriple P) (S : Set (Strata W t))
    (hS : S.Finite) : HasColimit (W.setDiagram t S) := by
  haveI : Finite {s : Strata W t // s ∈ S} := hS.to_subtype
  infer_instance

/-- The boundary diagram (7.1.7) of a triple in the support has a colimit (complexes of
`R`-modules are cocomplete); in particular so under the hypothesis that `S_W(σ,p,q)` is finite. -/
theorem hasColimit_boundaryDiagram_of_finite (t : FlowTriple P) (h : W.Supp t)
    (hfin : Finite (Strata W t)) : HasColimit (W.boundaryDiagram t h) := by
  haveI : Finite (Strata W t) := hfin
  haveI : Finite (Strata.Boundary W t h) :=
    (Set.finite_univ.subset (fun _ _ => Set.mem_univ _)).to_subtype
  infer_instance

/-- Lemma 7.4.3. If `W` is cofibrant, then for each `s₀ ∈ S_W(σ,p,q)` the map (7.4.2)
`colim_{s ∈ S_W, s ≺ s₀} W(σ,p,q,s) → W(σ,p,q,s₀)` is a cofibration. -/
def cofibration_lowerMap_stmt (t : FlowTriple P) (s₀ : Strata W t)
    [HasColimit (W.setDiagram t {s | s < s₀})] : Prop :=
  W.IsCofibrant → IsCofibration R (W.lowerMap t s₀)

/-- Lemma 7.4.4. If `W` is cofibrant and `S ⊆ T ⊆ S_W(σ,p,q)` are finite downward closed
subsets, then `colim_S W(σ,p,q,s) → colim_T W(σ,p,q,s)` (7.4.5) is a cofibration (statement). -/
def cofibration_setMap_stmt (t : FlowTriple P) (S T : Set (Strata W t))
    [HasColimit (W.setDiagram t S)] [HasColimit (W.setDiagram t T)] : Prop :=
  W.IsCofibrant → W.IsDownwardClosed t S → W.IsDownwardClosed t T →
    S.Finite → T.Finite → ∀ h : S ⊆ T, IsCofibration R (W.setMap t S T h)

/-- Lemma 7.4.4 (case `S = ∅`): if `W` is cofibrant and `T ⊆ S_W(σ,p,q)` is finite downward
closed, then `colim_T W(σ,p,q,s)` is a cofibrant (projective) complex (statement). -/
def cofibrant_colimit_setDiagram_stmt (t : FlowTriple P) (T : Set (Strata W t))
    [HasColimit (W.setDiagram t T)] : Prop :=
  W.IsCofibrant → W.IsDownwardClosed t T → T.Finite → Cofibrant R (colimit (W.setDiagram t T))

end FModule

end ImplicitAtlas.Full.FA
end

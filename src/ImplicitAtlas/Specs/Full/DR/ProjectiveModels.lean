import Mathlib
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients

/-!
# K-projective models, quasi-isomorphisms and derived morphisms (Pardon, A.9.12 and (A.9.17))

Source: Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), Appendix A.9, proof of Lemma A.9.12
(pp. 133–135), and §5.4, (5.4.1)–(5.4.2) (p. 46).

Pardon computes `R Hom_{D(R)}` "using a K-projective resolution of the first argument (see
Spaltenstein [Spa88]), where a complex `P•` is called K-projective iff `Hom•(P•, M•)` is acyclic
for every acyclic complex `M•` (note that a bounded above complex of projective modules is
K-projective)", and then shows that the complex (A.9.17) is K-projective by exhibiting a
well-ordered continuous filtration with injective, componentwise split steps whose cokernels are
bounded above complexes of free modules, "by Spaltenstein [Spa88, p131, 2.8 Corollary]".

This file fixes the interface needed downstream (DR02–DR05, SA05), with the conventions of HA01
(`ImplicitAtlas.Full.HA.ComplexOf`, `shiftComplex`, `isQuasiIso`):

* `Cochains R` : cochain complexes of `R`-modules indexed by `ℤ` (the complexes of A.0.2);
* `nullChain`, `Homotopic`, `KHom P D` : chain maps modulo chain homotopy, with composition
  (`KHom.comp`); this is `Hom_{K(R)}(P, D)`;
* `isKProjective` : every chain map from `P` into an acyclic complex is null-homotopic.  Since
  shifts of acyclic complexes are acyclic, this is exactly "`Hom•(P, M•)` acyclic for all acyclic
  `M•`" (`KProjectiveAllShiftsStatement`);
* `Model C` : a K-projective complex with a quasi-isomorphism to `C`; the derived morphism
  space is `derivedHom P D = Hom_{K(R)}(P, D)` for a model `P` of `C`;
* `IsDerivedComposite`, `ModelTransport` : composition in `D(R)` and change of model, expressed as
  relations, so that the (to be proved) existence and uniqueness are explicit `Statement`s;
* `WellOrderedFiltration` : the filtration `(A.9.17)_i` of the proof of Lemma A.9.12.

Every `*Statement` is a **to-be-proved conclusion**: no hypothesis of the statements is itself a
theorem of this appendix.  In particular no arbitrary complex is assumed K-projective; existence of
models is a separate statement (`ModelExistsStatement`).
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace ImplicitAtlas.Full.DR

open ImplicitAtlas.Full

/-- Cochain complexes of `R`-modules indexed by `ℤ`: the complexes of Pardon A.0.2, in the
convention of HA01. -/
abbrev Cochains (R : Type) [CommRing R] := HA.ComplexOf R

variable {R : Type} [CommRing R]

/-! ## Null-homotopic chain maps and homotopy classes -/

/-- A chain map `f : P → D` is null-homotopic: there are linear maps `h^i : P^i → D^{i-1}` with
`f^i = d_D h^i + h^{i+1} d_P`.  The family `h i j` is indexed by all pairs of degrees; only the
components with `j = i - 1` are used. -/
def nullChain {P D : Cochains R} (f : P ⟶ D) : Prop :=
  ∃ h : ∀ i j : ℤ, P.X i →ₗ[R] D.X j, ∀ (i : ℤ) (x : P.X i),
    f.f i x = D.d (i-1) i (h i (i-1) x) + h (i+1) i (P.d i (i+1) x)

theorem nullChain_zero (P D : Cochains R) : nullChain (0 : P ⟶ D) :=
  ⟨fun _ _ => 0, fun i x => by
    show (0 : ↥(D.X i)) = D.d (i-1) i 0 + 0
    rw [map_zero, add_zero]⟩

theorem nullChain_neg {P D : Cochains R} {f : P ⟶ D} (hf : nullChain f) : nullChain (-f) := by
  obtain ⟨h, e⟩ := hf
  refine ⟨fun i j => -(h i j), fun i x => ?_⟩
  show -(f.f i x) = D.d (i-1) i (-(h i (i-1) x)) + -(h (i+1) i (P.d i (i+1) x))
  rw [e i x, map_neg]
  abel

theorem nullChain_add {P D : Cochains R} {f g : P ⟶ D} (hf : nullChain f) (hg : nullChain g) :
    nullChain (f + g) := by
  obtain ⟨h₁, e₁⟩ := hf
  obtain ⟨h₂, e₂⟩ := hg
  refine ⟨fun i j => h₁ i j + h₂ i j, fun i x => ?_⟩
  show f.f i x + g.f i x = D.d (i-1) i (h₁ i (i-1) x + h₂ i (i-1) x) +
    (h₁ (i+1) i (P.d i (i+1) x) + h₂ (i+1) i (P.d i (i+1) x))
  rw [e₁ i x, e₂ i x, map_add]
  abel

/-- Post-composition of a null-homotopic chain map with a chain map is null-homotopic. -/
theorem nullChain_comp_right {P D E : Cochains R} {u : P ⟶ D} (hu : nullChain u) (g : D ⟶ E) :
    nullChain (u ≫ g) := by
  obtain ⟨h, e⟩ := hu
  refine ⟨fun i j => (g.f j).hom ∘ₗ h i j, fun i x => ?_⟩
  have hc : ∀ y : D.X (i-1), g.f i (D.d (i-1) i y) = E.d (i-1) i (g.f (i-1) y) := fun y =>
    congrArg (fun f : D.X (i-1) ⟶ E.X i => f y) (g.comm (i-1) i).symm
  show g.f i (u.f i x) = E.d (i-1) i (g.f (i-1) (h i (i-1) x)) +
    g.f i (h (i+1) i (P.d i (i+1) x))
  rw [e i x, map_add, hc]

/-- Pre-composition of a null-homotopic chain map with a chain map is null-homotopic. -/
theorem nullChain_comp_left {P Q D : Cochains R} (f : P ⟶ Q) {v : Q ⟶ D} (hv : nullChain v) :
    nullChain (f ≫ v) := by
  obtain ⟨h, e⟩ := hv
  refine ⟨fun i j => h i j ∘ₗ (f.f i).hom, fun i x => ?_⟩
  have hc : ∀ y : P.X i, Q.d i (i+1) (f.f i y) = f.f (i+1) (P.d i (i+1) y) := fun y =>
    congrArg (fun g : P.X i ⟶ Q.X (i+1) => g y) (f.comm i (i+1))
  show v.f i (f.f i x) = D.d (i-1) i (h i (i-1) (f.f i x)) + h (i+1) i (f.f (i+1) (P.d i (i+1) x))
  rw [e i (f.f i x), hc]

/-- Chain maps `f, g : P → D` are homotopic iff `f - g` is null-homotopic. -/
def Homotopic {P D : Cochains R} (f g : P ⟶ D) : Prop := nullChain (f - g)

/-- Chain homotopy is an equivalence relation on chain maps. -/
instance homotopySetoid (P D : Cochains R) : Setoid (P ⟶ D) where
  r := Homotopic
  iseqv :=
    ⟨fun f => by
        show nullChain (f - f)
        rw [sub_self]
        exact nullChain_zero P D,
     fun {f g} h => by
        show nullChain (g - f)
        rw [← neg_sub]
        exact nullChain_neg h,
     fun {f g k} h₁ h₂ => by
        show nullChain (f - k)
        rw [← sub_add_sub_cancel f g k]
        exact nullChain_add h₁ h₂⟩

/-- `Hom_{K(R)}(P, D)`: chain maps `P → D` modulo chain homotopy. -/
def KHom (P D : Cochains R) : Type := Quotient (homotopySetoid P D)

/-- The homotopy class of a chain map. -/
def KHom.mk {P D : Cochains R} (f : P ⟶ D) : KHom P D := Quotient.mk (homotopySetoid P D) f

/-- Two chain maps have the same homotopy class iff they are homotopic. -/
theorem KHom.mk_eq_mk {P D : Cochains R} {f g : P ⟶ D} : KHom.mk f = KHom.mk g ↔ Homotopic f g :=
  Quotient.eq (r := homotopySetoid P D)

/-- Every homotopy class is represented by a chain map. -/
theorem KHom.exists_rep {P D : Cochains R} (x : KHom P D) : ∃ f : P ⟶ D, KHom.mk f = x :=
  Quotient.exists_rep (s := homotopySetoid P D) x

/-- Composition of homotopy classes; this is the composition of `K(R)`. -/
def KHom.comp {P Q E : Cochains R} : KHom P Q → KHom Q E → KHom P E :=
  Quotient.map₂ (sa := homotopySetoid P Q) (sb := homotopySetoid Q E) (sc := homotopySetoid P E)
    (fun f g => f ≫ g)
    (fun f f' hf g g' hg => by
      have hf' : nullChain (f - f') := hf
      have hg' : nullChain (g - g') := hg
      show nullChain (f ≫ g - f' ≫ g')
      have e : f ≫ g - f' ≫ g' = (f - f') ≫ g + f' ≫ (g - g') := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub]
        abel
      rw [e]
      exact nullChain_add (nullChain_comp_right hf' g) (nullChain_comp_left f' hg'))

theorem KHom.comp_mk {P Q E : Cochains R} (f : P ⟶ Q) (g : Q ⟶ E) :
    KHom.comp (KHom.mk f) (KHom.mk g) = KHom.mk (f ≫ g) := rfl

/-! ## K-projective complexes and models -/

/-- Pardon A.9.12: `P` is K-projective iff every chain map from `P` to an acyclic complex is
null-homotopic, i.e. `H^0 Hom•(P, D) = 0` for acyclic `D`.  By
`KProjectiveAllShiftsStatement` this is the same as "`Hom•(P, D)` is acyclic for all acyclic `D`". -/
def isKProjective (P : Cochains R) : Prop :=
  ∀ D : Cochains R, (∀ i : ℤ, Subsingleton ↥(D.homology i)) →
    ∀ f : P ⟶ D, nullChain f

/-- A K-projective model of `C`: a K-projective complex with a quasi-isomorphism to `C`
(the "K-projective resolution" of Spaltenstein used in the proof of Lemma A.9.12). -/
structure Model (C : Cochains R) where
  /-- the K-projective complex replacing `C` -/
  source : Cochains R
  /-- `source` is K-projective -/
  kProjective : isKProjective source
  /-- the replacement map -/
  toComplex : source ⟶ C
  /-- the replacement map is a quasi-isomorphism -/
  quasi : ∀ i : ℤ, Function.Bijective (HomologicalComplex.homologyMap toComplex i)

/-- `R Hom_{D(R)}(C, D) := Hom_{K(R)}(P, D)` for a K-projective model `P` of `C`
(Pardon A.9.12, (5.4.1)). -/
def derivedHom {C : Cochains R} (P : Model C) (D : Cochains R) : Type := KHom P.source D

/-- The derived morphism `C → D` induced by a chain map `u : C → D`: `P → C → D`. -/
def derivedOfMap {C D : Cochains R} (P : Model C) (u : C ⟶ D) : derivedHom P D :=
  KHom.mk (P.toComplex ≫ u)

/-- Composition in `D(R)`: given derived morphisms `f : C → C'` (a class `P → C'`) and
`g : C' → C''` (a class `P' → C''`), `h : C → C''` is their composite iff there is a morphism
`φ : P → P'` in `K(R)` lifting `f` along the replacement `P' → C'` and with `φ ≫ g = h`.
Existence and uniqueness of `h` is `DerivedCompositionStatement`. -/
def IsDerivedComposite {C C' C'' : Cochains R} (P : Model C) (P' : Model C')
    (f : derivedHom P C') (g : derivedHom P' C'') (h : derivedHom P C'') : Prop :=
  ∃ φ : KHom P.source P'.source,
    KHom.comp φ (KHom.mk P'.toComplex) = f ∧ KHom.comp φ g = h

/-- `φ : P → P'` in `K(R)` is a morphism of models of `C` (it commutes with the replacement maps
up to homotopy); used to change the model. -/
def ModelTransport {C : Cochains R} (P P' : Model C) (φ : KHom P.source P'.source) : Prop :=
  KHom.comp φ (KHom.mk P'.toComplex) = KHom.mk P.toComplex

/-! ## Shifts -/

/-- Shifts of K-projective complexes are K-projective. -/
def ShiftKProjectiveStatement (R : Type) [CommRing R] : Prop :=
  ∀ (P : Cochains R) (n : ℤ), isKProjective P → isKProjective (HA.shiftComplex P n)

/-- Shifts of quasi-isomorphisms are quasi-isomorphisms. -/
def ShiftQuasiIsoStatement (R : Type) [CommRing R] : Prop :=
  ∀ {C D : Cochains R} (u : C ⟶ D) (n : ℤ), HA.isQuasiIso u → HA.isQuasiIso (HA.shiftMap u n)

/-- The shift by `n` is fully faithful on `K(R)`: chain maps `P → D` are homotopic iff their
shifts are, and every chain map `P[n] → D[n]` is homotopic to a shifted chain map. -/
def ShiftKHomStatement (R : Type) [CommRing R] : Prop :=
  ∀ (P D : Cochains R) (n : ℤ),
    (∀ f g : P ⟶ D, Homotopic f g ↔ Homotopic (HA.shiftMap f n) (HA.shiftMap g n)) ∧
    ∀ f' : HA.shiftComplex P n ⟶ HA.shiftComplex D n,
      ∃ f : P ⟶ D, Homotopic (HA.shiftMap f n) f'

/-- The shift of homotopy classes, given `ShiftKHomStatement`. -/
def KHom.shift (hS : ShiftKHomStatement R) {P D : Cochains R} (n : ℤ) :
    KHom P D → KHom (HA.shiftComplex P n) (HA.shiftComplex D n) :=
  Quotient.map (sa := homotopySetoid P D)
    (sb := homotopySetoid (HA.shiftComplex P n) (HA.shiftComplex D n))
    (fun f => HA.shiftMap f n) (fun f g hfg => ((hS P D n).1 f g).1 hfg)

/-- The shifted model of the shifted complex, given the two statements saying that shifts
preserve K-projectivity and quasi-isomorphisms. -/
def Model.shift (hK : ShiftKProjectiveStatement R) (hQ : ShiftQuasiIsoStatement R)
    {C : Cochains R} (P : Model C) (n : ℤ) : Model (HA.shiftComplex C n) where
  source := HA.shiftComplex P.source n
  kProjective := hK P.source n P.kProjective
  toComplex := HA.shiftMap P.toComplex n
  quasi := hQ P.toComplex n P.quasi

/-- Pardon's definition of K-projectivity ("`Hom•(P•, M•)` is acyclic for every acyclic `M•`")
only quantifies over acyclic targets; all shifts `M[n]` of an acyclic `M` are acyclic, so the
definition holds equally for every shift: `P` is K-projective iff every chain map `P → M[n]` into
a shift of an acyclic complex is null-homotopic. -/
def KProjectiveAllShiftsStatement (R : Type) [CommRing R] : Prop :=
  ∀ P : Cochains R, isKProjective P ↔
    ∀ (D : Cochains R) (_ : ∀ i : ℤ, Subsingleton ↥(D.homology i)) (n : ℤ)
      (f : P ⟶ HA.shiftComplex D n), nullChain f

/-! ## Existence, comparison and composition (Spaltenstein [Spa88]) -/

/-- Every complex of `R`-modules has a K-projective model (Spaltenstein). -/
def ModelExistsStatement (R : Type) [CommRing R] : Prop :=
  ∀ C : Cochains R, Nonempty (Model C)

/-- For a K-projective `P` and a quasi-isomorphism `s : Q → C`, post-composition with `s` is a
bijection `Hom_{K(R)}(P, Q) → Hom_{K(R)}(P, C)`. -/
def KProjectiveQuasiIsoStatement (R : Type) [CommRing R] : Prop :=
  ∀ (P : Cochains R), isKProjective P → ∀ {Q C : Cochains R} (s : Q ⟶ C), HA.isQuasiIso s →
    Function.Bijective (fun φ : KHom P Q => KHom.comp φ (KHom.mk s))

/-- Change of model: any two K-projective models `P, P'` of `C` are related by a unique morphism
`φ : P → P'` of `K(R)` over `C`, and `φ` is invertible in `K(R)`. -/
def ModelComparisonStatement (R : Type) [CommRing R] : Prop :=
  ∀ (C : Cochains R) (P P' : Model C),
    (∃! φ : KHom P.source P'.source, ModelTransport P P' φ) ∧
    ∀ φ : KHom P.source P'.source, ModelTransport P P' φ →
      ∃ ψ : KHom P'.source P.source,
        KHom.comp φ ψ = KHom.mk (𝟙 P.source) ∧ KHom.comp ψ φ = KHom.mk (𝟙 P'.source)

/-- Composition in `D(R)` is well defined: for models `P`, `P'` of `C`, `C'`, derived morphisms
`f : C → C'`, `g : C' → C''` have a unique composite. -/
def DerivedCompositionStatement (R : Type) [CommRing R] : Prop :=
  ∀ {C C' C'' : Cochains R} (P : Model C) (P' : Model C') (f : derivedHom P C')
    (g : derivedHom P' C''), ∃! h : derivedHom P C'', IsDerivedComposite P P' f g h

/-- Chain maps give derived morphisms compatibly with composition, and quasi-isomorphisms become
invertible in `D(R)`. -/
def DerivedFunctorialityStatement (R : Type) [CommRing R] : Prop :=
  (∀ {C C' C'' : Cochains R} (P : Model C) (P' : Model C') (u : C ⟶ C') (v : C' ⟶ C''),
      IsDerivedComposite P P' (derivedOfMap P u) (derivedOfMap P' v) (derivedOfMap P (u ≫ v))) ∧
  (∀ {C C' : Cochains R} (P : Model C) (P' : Model C') (u : C ⟶ C'), HA.isQuasiIso u →
      ∃ w : derivedHom P' C,
        IsDerivedComposite P P' (derivedOfMap P u) w (derivedOfMap P (𝟙 C)) ∧
        IsDerivedComposite P' P w (derivedOfMap P u) (derivedOfMap P' (𝟙 C')))

/-! ## K-projectivity criteria -/

/-- A bounded above complex of projective modules is K-projective (Pardon A.9.12, proof). -/
def BoundedAboveProjectiveStatement (R : Type) [CommRing R] : Prop :=
  ∀ P : Cochains R, (∃ N : ℤ, ∀ i > N, Subsingleton ↥(P.X i)) →
    (∀ i : ℤ, Module.Projective R ↥(P.X i)) → isKProjective P

/-- A well-ordered, continuous, exhaustive increasing filtration of `P` by subcomplexes
`(A.9.17)_i`, starting at `0`: `(A.9.17)_0 = 0`, the filtration is monotone, and
`(A.9.17)_i = ⋃_{i' < i} (A.9.17)_{i'}` whenever `i` has no predecessor (Pardon (i), (iii)).
Its subcomplexes are given by degreewise submodules closed under the differential. -/
structure WellOrderedFiltration (P : Cochains R) (I : Type u) [LinearOrder I] [WellFoundedLT I]
    [OrderBot I] where
  /-- the `i`-th subcomplex, degreewise -/
  sub : I → ∀ n : ℤ, Submodule R (P.X n)
  /-- each `sub i` is stable under the differential of `P` -/
  d_mem : ∀ (i : I) (n : ℤ) (x : P.X n), x ∈ sub i n → P.d n (n + 1) x ∈ sub i (n + 1)
  /-- the filtration is increasing -/
  mono : ∀ ⦃i j : I⦄, i ≤ j → ∀ n : ℤ, sub i n ≤ sub j n
  /-- `(A.9.17)_0 = 0` -/
  bot_eq : ∀ n : ℤ, sub ⊥ n = ⊥
  /-- continuity at stages without a predecessor -/
  limit_eq : ∀ i : I, (¬ ∃ j, j ⋖ i) → ∀ n : ℤ, sub i n = ⨆ j < i, sub j n
  /-- the filtration exhausts `P` -/
  exhaust : ∀ n : ℤ, ⨆ i, sub i n = ⊤

section FiltrationPredicates

variable {P : Cochains R} {I : Type u} [LinearOrder I] [WellFoundedLT I] [OrderBot I]

/-- The inclusions `(A.9.17)_j → (A.9.17)_i`, `j ⋖ i`, are injective and componentwise split:
in every degree `sub j` has a complement in `sub i`. -/
def WellOrderedFiltration.SplitSuccessors (F : WellOrderedFiltration P I) : Prop :=
  ∀ i j : I, j ⋖ i → ∀ n : ℤ, ∃ T : Submodule R (P.X n), T ≤ F.sub i n ∧
    Disjoint (F.sub j n) T ∧ F.sub j n ⊔ T = F.sub i n

/-- For `j ⋖ i` the cokernel `(A.9.17)_i / (A.9.17)_j` is a bounded above complex of free
modules. -/
def WellOrderedFiltration.FreeBoundedQuotients (F : WellOrderedFiltration P I) : Prop :=
  ∀ i j : I, j ⋖ i →
    (∀ n : ℤ, Module.Free R (↥(F.sub i n) ⧸ (F.sub j n).comap (F.sub i n).subtype)) ∧
    ∃ N : ℤ, ∀ n > N, Subsingleton (↥(F.sub i n) ⧸ (F.sub j n).comap (F.sub i n).subtype)

end FiltrationPredicates

/-- Criterion (A.9.17) (Pardon's use of Spaltenstein [Spa88, p131, 2.8 Corollary]): a complex with
a well-ordered continuous filtration starting at `0`, with componentwise split steps whose
cokernels are bounded above complexes of free modules, is K-projective. -/
def FreeFiltrationKProjectiveStatement (R : Type) [CommRing R] : Prop :=
  ∀ (P : Cochains R) (I : Type u) [LinearOrder I] [WellFoundedLT I] [OrderBot I]
    (F : WellOrderedFiltration P I), F.SplitSuccessors → F.FreeBoundedQuotients → isKProjective P

end ImplicitAtlas.Full.DR
end

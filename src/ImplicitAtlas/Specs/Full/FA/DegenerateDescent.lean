import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.Resolution
import ImplicitAtlas.Specs.Full.FA.NovikovNerve

/-!
# Pardon §7.7: Twisted resolution maps and homotopy-category descent under degeneracy conditions

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.7
(pp. 68–72): Definition 7.7.3, Proposition 7.7.4, Lemma 7.7.5, and Definition 7.7.6.

This module provides the specification statements (`def ... : Prop` with explicit hypotheses, no
unproved assumptions and no `sorry`):
1. **Definition 7.7.3** (p. 69): `twistedCoefficient`, `degenerateFlowSpace`,
   `twistedCoefficientAt`, `resolutionEdgeMapFun`, and `TwistedResolutionMapStatement` (degree
   `1 - n`, Novikov-module preservation, action-boundedness, `R[[H]]`-linearity, and the
   `DgRelation` (7.6.1) with explicit face data on `ResolutionData`).
2. **Proposition 7.7.4** (p. 70): `DegenerateSystemConditions`, `catalanNumber`, and
   `Prop774Statement` (for a degenerate system at a single vertex `v`, any 1-simplex `σ̃₁` of the
   resolution with coinciding endpoints induces `1 - ε` chain homotopic to `id` in `H⁰(Ch)`, with
   Catalan-series expansion (7.7.4)–(7.7.5)).
3. **Lemma 7.7.5** (p. 71): `LiftHorn`, `hornLifting`, `H0DiagramIso`, `DescentComparison`,
   `H0Diagram.pullback`, and `Lemma775Statement` (descent along a trivial Kan fibration
   `π : Z̃• → X•` from `DgNerveDiagram` to `H0Diagram`, unique up to unique isomorphism in `H⁰`).
4. **Definition 7.7.6** (p. 72): `FlowDescentStatement` (combining Def. 7.7.3, Prop. 7.7.4,
   Lemma 7.7.5, and Prop. 7.5.5 to obtain the descended diagram `H(X)_{A,ω} : X• → H⁰(Ch_{R[[H]]})`).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open scoped Classical

/-! ## Helper lemmas on 0-simplices and transport of graded/dg modules -/

lemma SemiBase.vertex_zero (Z : SemiBase) (v : Z.cell 0) : Z.vertex v = v := by
  show Z.face v (fun _ => 0) (strictMono_fin_one _) = v
  have h : Z.face v (fun _ => 0) (strictMono_fin_one _) = Z.face v id strictMono_id := by
    congr 1
    exact funext fun i => (Fin.eq_zero i).symm
  rw [h]
  exact Z.face_id v

lemma SemiBase.lastVertex_zero_eq (Z : SemiBase) (v : Z.cell 0) : Z.lastVertex v = v :=
  (Z.lastVertex_zero v).trans (Z.vertex_zero v)

namespace GradedModule

variable {S : Type*} [Ring S] {G : GradedRingStr S}

/-- Transport a graded module along an equality as a degree-0 homogeneous map. -/
def castHom {A B : GradedModule S G} (h : A = B) : Hom A B 0 := by
  subst h
  exact ⟨LinearMap.id, fun {i} {x} hx => by simpa using hx⟩

/-- Transport an element along an equality of graded modules agrees with `castHom`. -/
lemma castHom_apply {α : Type*} (obj : α → GradedModule S G) {a b : α} (h : a = b)
    (x : (obj a).carrier) :
    (castHom (congrArg obj h)).toLinearMap x = cast (congrArg (fun u => (obj u).carrier) h) x := by
  subst h
  rfl

end GradedModule

/-! ## Basic chain-map operations and `H⁰` morphisms -/

namespace DgModule

variable {S : Type*} [Ring S] {G : GradedRingStr S}

/-- The identity chain map on a differential graded `S`-module. -/
def ChainMap.id (A : DgModule S G) : ChainMap A A where
  toHom :=
    { toLinearMap := LinearMap.id
      homogeneous := fun {i} {x} hx => by simpa using hx }
  comm _ := rfl

/-- Composition of chain maps. -/
def ChainMap.comp {A B C : DgModule S G} (g : ChainMap B C) (f : ChainMap A B) : ChainMap A C where
  toHom :=
    { toLinearMap := g.toHom.toLinearMap.comp f.toHom.toLinearMap
      homogeneous := fun {i} {x} hx => by
        have h1 : f.toHom.toLinearMap x ∈ B.toGradedModule.piece (i + 0) := f.toHom.homogeneous hx
        have h2 : g.toHom.toLinearMap (f.toHom.toLinearMap x) ∈
            C.toGradedModule.piece (i + 0 + 0) := g.toHom.homogeneous h1
        simpa using h2 }
  comm x := by
    show g.toHom.toLinearMap (f.toHom.toLinearMap (A.d.toLinearMap x)) =
      C.d.toLinearMap (g.toHom.toLinearMap (f.toHom.toLinearMap x))
    rw [f.comm, g.comm]

/-- Transport a dg-module along an equality as a chain map. -/
def ChainMap.cast {A B : DgModule S G} (h : A = B) : ChainMap A B := by
  subst h
  exact ChainMap.id A

/-- A chain-homotopy equivalence (isomorphism in `H⁰(Ch_S)`). -/
structure H0Iso (A B : DgModule S G) where
  toFun : ChainMap A B
  invFun : ChainMap B A
  left_inv : ChainHomotopic (invFun.comp toFun) (ChainMap.id A)
  right_inv : ChainHomotopic (toFun.comp invFun) (ChainMap.id B)

end DgModule

/-! ## Section 1: Definition 7.7.3 — Twisted resolution coefficients and maps -/

section Def773

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-- **Definition 7.7.3** (p. 69): the coefficient `([[E]]_{σ,p,q} ⊗ id)(λ̃_{σ,p,q}) ∈ R`
attached to a flow triple `t` over a resolution simplex `ρ : ResolutionData E A ω R n`. -/
def twistedCoefficient {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
    (ρ : ResolutionData E A ω R n)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) : R :=
  if h : t.vdim = 0 then
    (ρ.constIso t).symm (((ρ.fundamentalMap.app t).f 0).hom
      (((ρ.replacement.Q.obj t).XIsoOfEq
        (show FreeResolution.cochainDegree t = 0 by
          unfold FreeResolution.cochainDegree; omega)).hom.hom (ρ.lamTilde t)))
  else 0

/-- **Definition 7.7.6 (i)–(ii)** (p. 72): the flow spaces `X(σᵢ, p, q)` of a degenerate system
`d` over a vertex `v : Z.cell 0` (`FModule.space`, empty for inadmissible triples). -/
def degenerateFlowSpace (E : EquivariantFlowCategoryDiagram Z P H) {v : Z.cell 0}
    (d : ∀ i : ℕ, Z.cell i) (hv : ∀ i, Z.vertex (d i) = v) (hv' : ∀ i, Z.lastVertex (d i) = v)
    (i : ℕ) (p q : P.gen v) : Type :=
  FModule.space E.toFlowCategoryDiagram.X (d i)
    (cast (congrArg P.gen (hv i).symm) p)
    (cast (congrArg P.gen (hv' i).symm) q)

/-- The coefficient `c_{σ,p,q} ∈ R` of (7.7.3) for any simplex `σ` of `Δⁿ` and generators
`p, q`, returning `0` when `(σ, p, q)` is inadmissible (where `X(σ, p, q) = ∅` and `λ̃ = 0`). -/
def twistedCoefficientAt {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
    (ρ : ResolutionData E A ω R n) {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m)
    (p : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)) : R :=
  if h : 0 < m ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ p <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q then
    twistedCoefficient ρ ⟨m, σ, p, q, h⟩
  else 0

/-- The `MulAction H` on the pulled-back generator fiber `P̃.gen v` induced by
`ρ.pullbackDiagram.gen.act`. -/
def pullbackGenAction {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
    (ρ : ResolutionData E A ω R n) (v : (SemiBase.stdSimplex n).cell 0) :
    MulAction H ((Generators.pullback ρ.toSemiMap.toHom P).gen v) where
  smul g p := ρ.pullbackDiagram.gen.act v g p
  one_smul p := ρ.pullbackDiagram.gen.act_one v p
  mul_smul g h p := ρ.pullbackDiagram.gen.act_mul v g h p

/-- **Definition 7.7.3 / (7.7.3)** (p. 69): the map `f_σ(x)(q) = ∑ᶠ_p x(p) · c_{σ,p,q}` on
formal sums over the pulled-back generators `P̃ := Generators.pullback ρ.toSemiMap.toHom P`. -/
def resolutionEdgeMapFun {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
    (ρ : ResolutionData E A ω R n) {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m)
    (x : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ) → R)
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)) : R :=
  ∑ᶠ p, x p * twistedCoefficientAt ρ σ p q

/-- Explicit face restriction data on `ResolutionData` needed to state `(7.6.1)` on the
simplices of `Z̃•` (compatible with both `toSemiMap` and the induced twisted coefficients). -/
structure ResolutionFaceData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] where
  /-- Restriction of an `m`-simplex `ρ` along a face `f : Δ^k → Δ^m`. -/
  face : ∀ {k m : ℕ} (_ : ResolutionData E A ω R m)
    (f : Fin (k + 1) → Fin (m + 1)), StrictMono f → ResolutionData E A ω R k
  /-- Compatibility with `toSemiMap` face restriction. -/
  toSemiMap_face : ∀ {k m : ℕ} (ρ : ResolutionData E A ω R m)
    (f : Fin (k + 1) → Fin (m + 1)) (hf : StrictMono f) {j : ℕ}
    (τ : (SemiBase.stdSimplex k).cell j),
    (face ρ f hf).toSemiMap.app j τ = ρ.toSemiMap.app j ⟨f ∘ τ.1, hf.comp τ.2⟩
  /-- Compatibility of face restriction with the twisted resolution coefficients `(7.7.3)`. -/
  twistedCoefficientAt_face : ∀ {k m : ℕ} (ρ : ResolutionData E A ω R m)
    (f : Fin (k + 1) → Fin (m + 1)) (hf : StrictMono f) {j : ℕ}
    (τ : (SemiBase.stdSimplex k).cell j)
    (p : (Generators.pullback (face ρ f hf).toSemiMap.toHom P).gen ((SemiBase.stdSimplex k).vertex τ))
    (q : (Generators.pullback (face ρ f hf).toSemiMap.toHom P).gen ((SemiBase.stdSimplex k).lastVertex τ)),
    twistedCoefficientAt (face ρ f hf) τ p q =
      twistedCoefficientAt ρ ⟨f ∘ τ.1, hf.comp τ.2⟩
        (cast (congrArg P.gen (toSemiMap_face ρ f hf _)) p)
        (cast (congrArg P.gen (toSemiMap_face ρ f hf _)) q)
  /-- Functoriality on identity. -/
  face_id : ∀ {m : ℕ} (ρ : ResolutionData E A ω R m), face ρ id strictMono_id = ρ
  /-- Functoriality on composition. -/
  face_comp : ∀ {k j m : ℕ} (ρ : ResolutionData E A ω R m)
    (g : Fin (j + 1) → Fin (m + 1)) (hg : StrictMono g)
    (f : Fin (k + 1) → Fin (j + 1)) (hf : StrictMono f),
    face (face ρ g hg) f hf = face ρ (g ∘ f) (hg.comp hf)

/-- The semisimplicial resolution `Z̃•` built from `ResolutionData` and explicit
`ResolutionFaceData`. -/
def resolutionSemiBase {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]
    (F : ResolutionFaceData E A ω R) : SemiBase where
  cell n := ResolutionData E A ω R n
  face ρ f hf := F.face ρ f hf
  face_id ρ := F.face_id ρ
  face_comp ρ g hg f hf := F.face_comp ρ g hg f hf

/-- The top `n`-simplex `id : Fin (n+1) → Fin (n+1)` of `SemiBase.stdSimplex n`. -/
def topStdSimplex (n : ℕ) : (SemiBase.stdSimplex n).cell n :=
  ⟨id, strictMono_id⟩

/-- Predicate stating that a `DgNerveDiagram` `H̃` over `resolutionSemiBase F` has all simplex maps
`H̃.map ρ` equal to the twisted resolution maps `resolutionEdgeMapFun ρ (topStdSimplex n)` of
(7.7.3) under the vertex carrier identifications `carrierEquiv`. -/
def IsResolutionDiagram {E : EquivariantFlowCategoryDiagram Z P H}
    {A : EquivariantCornerAtlas E} {ω : CornerAtlas.EquivariantCoherentOrientation E A}
    {R : Type} [CommRing R] {F : ResolutionFaceData E A ω R}
    {S : Type*} [Ring S] {G : GradedRingStr S}
    (Htilde : DgNerveDiagram (resolutionSemiBase F) S G)
    (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
      (Htilde.obj v).carrier ≃
        novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (topStdSimplex 0)))) : Prop :=
  ∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n)
    (x : (Htilde.obj ((resolutionSemiBase F).vertex ρ)).carrier)
    (q : P.gen (((resolutionSemiBase F).lastVertex ρ).toSemiMap.app 0 (topStdSimplex 0))),
    (carrierEquiv ((resolutionSemiBase F).lastVertex ρ)
      ((Htilde.map ρ).toLinearMap x)).val q =
      ∑ᶠ p : P.gen (((resolutionSemiBase F).vertex ρ).toSemiMap.app 0 (topStdSimplex 0)),
        (carrierEquiv ((resolutionSemiBase F).vertex ρ) x).val p *
          twistedCoefficientAt ρ (topStdSimplex n)
            (cast (congrArg P.gen (F.toSemiMap_face ρ (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0))) p)
            (cast (congrArg P.gen (F.toSemiMap_face ρ (fun _ => Fin.last n) (strictMono_fin_one _) (topStdSimplex 0))) q)

/-- `e` presents `M` as the graded Novikov module `R[[P_z]]` (Def. 7.6.1, 7.7.3): it is additive,
matches the gradings, and every scalar `s : S` acts through the series `act s ∈ R[[H]]`.  The
statements below ask for one `act` for all vertices: the paper's modules `R[[P_z]]` all carry the
same action of `R[[H]]`, and a coefficient chosen vertex by vertex would admit presentations
between which the twisted resolution maps are not `S`-linear. -/
def IsNovikovPresentation (E : EquivariantFlowCategoryDiagram Z P H) {R : Type*} [CommRing R]
    (Γ : GradedActionGroup H) {S : Type*} [Ring S] {G : GradedRingStr S} (act : S → (H → R))
    (z : Z.cell 0) (M : GradedModule S G)
    (e : M.carrier ≃ novikovSubmodule R (P.grade z) (P.action z)) : Prop :=
  letI : MulAction H (P.gen z) :=
    { smul := fun g p => E.gen.act z g p
      one_smul := E.gen.act_one z
      mul_smul := E.gen.act_mul z }
  (∀ x y, (e (x + y)).1 = (e x).1 + (e y).1) ∧
  (∀ (k : ℤ) x, x ∈ M.piece k ↔ (e x).1 ∈ novikovPiece R (P.grade z) (P.action z) k) ∧
  (∀ s : S, act s ∈ novikovSeries (R := R) Γ.gr Γ.a ∧
    ∀ x, (e (s • x)).1 = novikovAct (act s) (e x).1)

/-- **Statement of Definition 7.7.3** (p. 69): for every `n`-simplex `ρ` of the resolution and
`σ = id ∈ (Δⁿ)_n`, the map `f_σ = resolutionEdgeMapFun ρ σ`:
1. preserves the Novikov submodule `R[[P̃]]` (`novikovSubmodule`) and is `R`-linear on it;
2. is homogeneous of degree `1 - n` on `novikovPiece`;
3. is action-bounded (`∃ C, ∀ M, F_M ↦ F_{M - C}`, cf. `IsActionBounded` / Def. 7.2.1 (v));
4. is `R[[H]]`-linear with respect to `novikovAct` and `pullbackGenAction`;
5. induces a `DgNerveDiagram` over `resolutionSemiBase F` (i.e. satisfies `(7.6.1)` `DgRelation`
   for every simplex `ρ` of the resolution) whose simplex maps agree with `(7.7.3)`, provided the
   `carrierEquiv` are Novikov presentations (`IsNovikovPresentation`) for a common action `act` of
   the scalars of `S` through `R[[H]]`. -/
def TwistedResolutionMapStatement (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (_hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (F : ResolutionFaceData E A ω R)
    (S : Type*) [Ring S] (G : GradedRingStr S)
    (obj : (resolutionSemiBase F).cell 0 → GradedModule S G)
    (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
      (obj v).carrier ≃
        novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (topStdSimplex 0)))) :
    Prop :=
  (∀ {n : ℕ} (ρ : ResolutionData E A ω R n),
    let Ptilde := Generators.pullback ρ.toSemiMap.toHom P
    let σ := topStdSimplex n
    let v0 := (SemiBase.stdSimplex n).vertex σ
    let vn := (SemiBase.stdSimplex n).lastVertex σ
    let gr0 := Ptilde.grade v0
    let a0 := Ptilde.action v0
    let grn := Ptilde.grade vn
    let an := Ptilde.action vn
    let f := resolutionEdgeMapFun ρ σ
    (∀ x ∈ novikovSubmodule R gr0 a0, f x ∈ novikovSubmodule R grn an) ∧
    (∀ x ∈ novikovSubmodule R gr0 a0, ∀ y ∈ novikovSubmodule R gr0 a0,
      f (x + y) = f x + f y) ∧
    (∀ (r : R), ∀ x ∈ novikovSubmodule R gr0 a0, f (r • x) = r • f x) ∧
    (∀ (d : ℤ) (x : Ptilde.gen v0 → R),
      x ∈ novikovPiece R gr0 a0 d → f x ∈ novikovPiece R grn an (d + (1 - (n : ℤ)))) ∧
    (∃ C : ℝ, ∀ M : ℝ, ∀ x ∈ novikovFiltration R gr0 a0 M,
      f x ∈ novikovFiltration R grn an (M - C)) ∧
    (letI : MulAction H (Ptilde.gen v0) := pullbackGenAction ρ v0
     letI : MulAction H (Ptilde.gen vn) := pullbackGenAction ρ vn
     ∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a,
       ∀ x ∈ novikovSeries (R := R) gr0 a0,
         f (novikovAct c x) = novikovAct c (f x))) ∧
  ((∃ act : S → (H → R), ∀ v : (resolutionSemiBase F).cell 0,
      IsNovikovPresentation E Γ act (v.toSemiMap.app 0 (topStdSimplex 0)) (obj v)
        (carrierEquiv v)) →
    ∃ Htilde : DgNerveDiagram (resolutionSemiBase F) S G,
    ∃ hobj : Htilde.obj = obj,
      IsResolutionDiagram Htilde
        (fun v =>
          (Equiv.cast (congrArg (fun f => (f v).carrier) hobj)).trans (carrierEquiv v)))

end Def773

/-! ## Section 2: Proposition 7.7.4 — Degenerate edge is chain homotopic to the identity -/

section Prop774

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-- Catalan numbers `C_0 = 1`, `C_{n+1} = ∑_{i=0}^n C_i C_{n-i}` used in the series expansion
(7.7.4)–(7.7.5) of Proposition 7.7.4 (p. 70). -/
def catalanNumber : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), catalanNumber i.val * catalanNumber (n - i.val)

/-- The two degenerate-flow conditions (Def. 7.7.6 (i)–(ii), p. 72; Prop. 7.7.4, p. 70) for a
degenerate system `d` at a vertex `v : Z.cell 0` with regularity set `reg` and orientation
values `orient` on the diagonal 1-simplex spaces `X(σ₁, p, p)`:
(i) each `X(σ₁, p, p)` is a single regular point with `ω(σ₁, p, p) = 1`;
(ii) for `p ≠ q`, if `X(σ₀, p, q) = ∅` then `X(σᵢ, p, q) = ∅` for all `i : ℕ`. -/
def DegenerateSystemConditions (E : EquivariantFlowCategoryDiagram Z P H) {v : Z.cell 0}
    (d : ∀ i : ℕ, Z.cell i) (hv : ∀ i, Z.vertex (d i) = v) (hv' : ∀ i, Z.lastVertex (d i) = v)
    (R : Type*) [One R]
    (reg : ∀ p : P.gen v, Set (degenerateFlowSpace E d hv hv' 1 p p))
    (orient : ∀ p : P.gen v, degenerateFlowSpace E d hv hv' 1 p p → R) : Prop :=
  (∀ p : P.gen v,
    Nonempty (degenerateFlowSpace E d hv hv' 1 p p) ∧
    Subsingleton (degenerateFlowSpace E d hv hv' 1 p p) ∧
    reg p = Set.univ ∧
    ∀ x, orient p x = 1) ∧
  (∀ p q : P.gen v, p ≠ q →
    IsEmpty (degenerateFlowSpace E d hv hv' 0 p q) →
    ∀ i : ℕ, IsEmpty (degenerateFlowSpace E d hv hv' i p q))

/-- Action-strictly-increasing endomorphism condition for the perturbation `ε = 1 - f_{σ̃₁}`
in Proposition 7.7.4 (p. 70): `ε` maps `F_M` into `F_{M + δ}` for some `δ > 0`. -/
def StrictlyIncreasesAction {T R : Type*} [Zero R] (a : T → ℝ) (ε : (T → R) → (T → R)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (x : T → R) (q : T), ε x q ≠ 0 → ∃ p : T, x p ≠ 0 ∧ a p + δ ≤ a q

/-- **Statement of Proposition 7.7.4** (p. 70): for a degenerate system `d` at a vertex `v`
satisfying `DegenerateSystemConditions`, any 1-simplex `ρ₁` of the resolution projecting to
`d 1` (with coinciding endpoints over `v`) induces a chain map `f = 1 - ε : C → C` on the vertex
dg-module `C` over `S = R[[H]]` (pinned to `ρ₁` via `carrierEquiv`, `hDiff`, `hPerturb`, `hMap`)
such that:
1. the perturbation `ε = id - f` strictly increases action;
2. `f` is chain homotopic to `DgModule.ChainMap.id C` (`DgModule.ChainHomotopic`);
3. the Catalan-weighted series `(7.7.4)–(7.7.5)` converges to a chain homotopy witnessing
   `DgModule.ChainHomotopic f (DgModule.ChainMap.id C)`. -/
def Prop774Statement (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    {v : Z.cell 0} (d : ∀ i : ℕ, Z.cell i)
    (hv : ∀ i, Z.vertex (d i) = v) (hv' : ∀ i, Z.lastVertex (d i) = v)
    (R : Type) [CommRing R]
    (reg : ∀ p : P.gen v, Set (degenerateFlowSpace E d hv hv' 1 p p))
    (orient : ∀ p : P.gen v, degenerateFlowSpace E d hv hv' 1 p p → R)
    (S : Type*) [Ring S] (G : GradedRingStr S)
    (C : DgModule S G)
    (carrierEquiv : C.toGradedModule.carrier ≃ novikovSubmodule R (P.grade v) (P.action v))
    (ρ₁ : ResolutionData E A ω R 1)
    (f : DgModule.ChainMap C C)
    (εFun : (P.gen v → R) → (P.gen v → R))
    (hEdge : ρ₁.toSemiMap.app 1 (topStdSimplex 1) = d 1)
    (_hDiff : ∀ (x : C.toGradedModule.carrier) (q : P.gen v),
      (carrierEquiv (C.d.toLinearMap x)).val q =
        ∑ᶠ p : P.gen v,
          (carrierEquiv x).val p * twistedCoefficientAt ρ₁ ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))
            (cast (congrArg P.gen (by
              have h0 : ρ₁.toSemiMap.app 0 ((SemiBase.stdSimplex 1).vertex ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))) = v := by
                rw [(SemiBase.stdSimplex 1).vertex_zero]
                rw [show (SemiBase.stdSimplex 1).vertex (topStdSimplex 1) =
                  (SemiBase.stdSimplex 1).face (topStdSimplex 1) (fun _ => 0) (strictMono_fin_one _) from rfl]
                rw [ρ₁.toSemiMap.comm, hEdge]
                exact hv 1
              exact h0.symm)) p)
            (cast (congrArg P.gen (by
              have h0 : ρ₁.toSemiMap.app 0 ((SemiBase.stdSimplex 1).lastVertex ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))) = v := by
                rw [(SemiBase.stdSimplex 1).lastVertex_zero_eq]
                rw [show (SemiBase.stdSimplex 1).vertex (topStdSimplex 1) =
                  (SemiBase.stdSimplex 1).face (topStdSimplex 1) (fun _ => 0) (strictMono_fin_one _) from rfl]
                rw [ρ₁.toSemiMap.comm, hEdge]
                exact hv 1
              exact h0.symm)) q))
    (_hPerturb : ∀ (x : P.gen v → R) (q : P.gen v),
      εFun x q = x q - ∑ᶠ p : P.gen v,
        x p * twistedCoefficientAt ρ₁ (topStdSimplex 1)
          (cast (congrArg P.gen (by
            have h0 : ρ₁.toSemiMap.app 0 ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)) = v := by
              rw [show (SemiBase.stdSimplex 1).vertex (topStdSimplex 1) =
                (SemiBase.stdSimplex 1).face (topStdSimplex 1) (fun _ => 0) (strictMono_fin_one _) from rfl]
              rw [ρ₁.toSemiMap.comm, hEdge]
              exact hv 1
            exact h0.symm)) p)
          (cast (congrArg P.gen (by
            have h1 : ρ₁.toSemiMap.app 0 ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)) = v := by
              rw [show (SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1) =
                (SemiBase.stdSimplex 1).face (topStdSimplex 1) (fun _ => Fin.last 1) (strictMono_fin_one _) from rfl]
              rw [ρ₁.toSemiMap.comm, hEdge]
              exact hv' 1
            exact h1.symm)) q))
    (_hMap : ∀ (x : C.toGradedModule.carrier) (q : P.gen v),
      (carrierEquiv (f.toHom.toLinearMap x)).val q =
        (carrierEquiv x).val q - εFun (carrierEquiv x).val q) : Prop :=
  DegenerateSystemConditions E d hv hv' R reg orient →
    StrictlyIncreasesAction (P.action v) εFun ∧
    DgModule.ChainHomotopic f (DgModule.ChainMap.id C) ∧
    (∃ (hStep : C.toGradedModule.carrier →ₗ[S] C.toGradedModule.carrier)
       (hTotal : C.toGradedModule.carrier →ₗ[S] C.toGradedModule.carrier),
      GradedModule.IsHomogeneousMap C.toGradedModule C.toGradedModule (-1) hStep ∧
      GradedModule.IsHomogeneousMap C.toGradedModule C.toGradedModule (-1) hTotal ∧
      (∀ x, f.toHom.toLinearMap x - x =
        C.d.toLinearMap (hTotal x) + hTotal (C.d.toLinearMap x)) ∧
      (∀ (x : C.toGradedModule.carrier),
        ∃ N : ℕ, ∀ M ≥ N,
          ∑ k ∈ Finset.range M,
            ((catalanNumber k : ℤ) • (hStep ((f.toHom.toLinearMap^[k]) x))) = hTotal x))

end Prop774

/-! ## Section 3: Lemma 7.7.5 — Descent along a trivial Kan fibration -/

section Lemma775

universe u v uS uM

/-- Explicit horn-lifting face data `Λⁿ_k → T•` over `σ : Z.cell n` along `π : SemiMap T Z`
(for `n ≥ 1` and `k : Fin (n + 1)`): a lifted face in `T` for every face `f : Δ^m → Δ^n`
(`m + 1 ≤ n`) except the `k`-th codimension-1 face (the unique face of dimension `n - 1`
omitting `k`). -/
structure LiftHorn {T : SemiBase.{u}} {Z : SemiBase.{v}} (π : SemiMap T Z)
    {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) (σ : Z.cell n) : Type (max u v) where
  /-- Lifted face for every horn face `f : Fin (m + 1) → Fin (n + 1)`. -/
  part : ∀ (m : ℕ) (_ : m + 1 ≤ n) (f : Fin (m + 1) → Fin (n + 1)),
    StrictMono f → ¬ (m + 1 = n ∧ ∀ i, f i ≠ k) → T.cell m
  /-- Each lifted horn face projects to the corresponding face of `σ`. -/
  part_app : ∀ (m : ℕ) (hm : m + 1 ≤ n) (f : Fin (m + 1) → Fin (n + 1))
    (hf : StrictMono f) (hh : ¬ (m + 1 = n ∧ ∀ i, f i ≠ k)),
    π.app m (part m hm f hf hh) = Z.face σ f hf
  /-- Compatibility with iterated faces inside the horn. -/
  part_face : ∀ {m j : ℕ} (hm : m + 1 ≤ n) (hj : j + 1 ≤ n) (_ : m + 1 ≤ j)
    (f : Fin (j + 1) → Fin (n + 1)) (hf : StrictMono f)
    (hf_horn : ¬ (j + 1 = n ∧ ∀ i, f i ≠ k))
    (g : Fin (m + 1) → Fin (j + 1)) (hg : StrictMono g)
    (hfg_horn : ¬ (m + 1 = n ∧ ∀ i, (f ∘ g) i ≠ k)),
    T.face (part j hj f hf hf_horn) g hg = part m hm (f ∘ g) (hf.comp hg) hfg_horn

/-- The horn-lifting property (Kan fibration condition) for `π : SemiMap T Z` with respect to all
horns `Λⁿ_k ↪ Δⁿ` (`n ≥ 1`, `k : Fin (n + 1)`). -/
def hornLifting {T : SemiBase.{u}} {Z : SemiBase.{v}} (π : SemiMap T Z) : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (k : Fin (n + 1)) (σ : Z.cell n) (b : LiftHorn π hn k σ),
    ∃ τ : T.cell n, π.app n τ = σ ∧
      ∀ m hm f hf hh, T.face τ f hf = b.part m hm f hf hh

variable {S : Type uS} [Ring S] {G : GradedRingStr S}

lemma vertexCast_trans {Z : SemiBase} {S : Type uS} [Ring S] {G : GradedRingStr S}
    (obj : Z.cell 0 → GradedModule.{uS, uM} S G) {a b c : Z.cell 0} (h1 : a = b) (h2 : b = c)
    (x : (obj a).carrier) :
    vertexCast obj h2 (vertexCast obj h1 x) = vertexCast obj (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma vertexCast_rfl {Z : SemiBase} {S : Type uS} [Ring S] {G : GradedRingStr S}
    (obj : Z.cell 0 → GradedModule.{uS, uM} S G) {a : Z.cell 0} (x : (obj a).carrier) :
    vertexCast obj rfl x = x := rfl

lemma faceEdge_eq_of_face_eq {Z : SemiBase} {S : Type uS} [Ring S] {G : GradedRingStr S}
    (obj : Z.cell 0 → GradedModule.{uS, uM} S G)
    (map : ∀ {n : ℕ} (σ : Z.cell n),
      GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)))
    {n m : ℕ} (σ : Z.cell n) (f : Fin (m + 1) → Fin (n + 1)) (hf : StrictMono f)
    {i j : Fin (n + 1)} (hi : f 0 = i) (hj : f (Fin.last m) = j)
    (τ : Z.cell m) (hτ : Z.face σ f hf = τ)
    (h0 : Z.vertexAt σ i = Z.vertex τ) (h1 : Z.lastVertex τ = Z.vertexAt σ j)
    (x : (obj (Z.vertexAt σ i)).carrier) :
    faceEdge obj map σ f hf hi hj x =
      vertexCast obj h1 ((map τ).toLinearMap (vertexCast obj h0 x)) := by
  subst hτ
  rfl

/-- The vertex differential on `H.obj v` of a `DgNerveDiagram`. -/
def DgNerveDiagram.vertexDiff {Z : SemiBase} (H : DgNerveDiagram.{uS, _, uM} Z S G) (v : Z.cell 0) :
    GradedModule.Hom (H.obj v) (H.obj v) 1 where
  toLinearMap :=
    ((GradedModule.castHom (congrArg H.obj (Z.lastVertex_zero_eq v))).toLinearMap.comp
      (H.map v).toLinearMap).comp
      (GradedModule.castHom (congrArg H.obj (Z.vertex_zero v).symm)).toLinearMap
  homogeneous := fun {i} {x} hx => by
    have h1 := (GradedModule.castHom (congrArg H.obj (Z.vertex_zero v).symm)).homogeneous hx
    have h2 := (H.map v).homogeneous h1
    have h3 := (GradedModule.castHom (congrArg H.obj (Z.lastVertex_zero_eq v))).homogeneous h2
    simpa using h3

/-- The vertex dg-module `(H.obj v, H.vertexDiff v)` of a `DgNerveDiagram` (using
`dgRelation_zero`). -/
def DgNerveDiagram.vertexDg {Z : SemiBase} (H : DgNerveDiagram.{uS, _, uM} Z S G) (v : Z.cell 0) :
    DgModule.{uS, uM} S G where
  toGradedModule := H.obj v
  d := H.vertexDiff v
  d_sq x := by
    have hrel := (dgRelation_zero H.obj (fun {_} σ => H.map σ) v).mp (H.relation v)
      (vertexCast H.obj (Z.vertex_zero v).symm x)
    have hEq : Z.face v (intervalEmb (0 : Fin 1) (clampFin 0 0)) (intervalEmb_strictMono _ _) = v := by
      have h2 : Z.face v (intervalEmb (0 : Fin 1) (clampFin 0 0)) (intervalEmb_strictMono _ _) =
          Z.face v id strictMono_id := by
        congr 1; exact funext fun i => Fin.ext (by simp [intervalEmb, clampFin])
      rw [h2]; exact Z.face_id v
    have hEqR : Z.face v (intervalEmb (clampFin 0 0) (Fin.last 0)) (intervalEmb_strictMono _ _) = v := by
      have h2 : Z.face v (intervalEmb (clampFin 0 0) (Fin.last 0)) (intervalEmb_strictMono _ _) =
          Z.face v id strictMono_id := by
        congr 1; exact funext fun i => Fin.ext (by simp [intervalEmb, clampFin])
      rw [h2]; exact Z.face_id v
    have hcast := congrArg (vertexCast H.obj (Z.lastVertex_zero_eq v)) hrel
    have h0 : vertexCast H.obj (Z.lastVertex_zero_eq v) (0 : (H.obj (Z.lastVertex v)).carrier) = 0 := by
      unfold vertexCast
      rw [← GradedModule.castHom_apply H.obj (Z.lastVertex_zero_eq v)]
      exact map_zero _
    rw [h0] at hcast
    have hL : leftEdge H.obj (fun {_} σ => H.map σ) v 0 (vertexCast H.obj (Z.vertex_zero v).symm x) =
        vertexCast H.obj (Z.lastVertex_zero v) ((H.map v).toLinearMap (vertexCast H.obj (Z.vertex_zero v).symm x)) := by
      dsimp only [leftEdge]
      exact faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) v _ _ _ _ v hEq rfl (Z.lastVertex_zero v) _
    have hR : ∀ (y : (H.obj (Z.vertex v)).carrier),
        vertexCast H.obj (Z.lastVertex_zero_eq v) (rightEdge H.obj (fun {_} σ => H.map σ) v 0 y) =
          vertexCast H.obj (Z.lastVertex_zero_eq v) ((H.map v).toLinearMap y) := by
      intro y
      dsimp only [rightEdge]
      rw [faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) v _ _ _ _ v hEqR rfl rfl]
      rfl
    rw [hL, hR] at hcast
    dsimp only [DgNerveDiagram.vertexDiff, LinearMap.comp_apply]
    rw [GradedModule.castHom_apply H.obj (Z.vertex_zero v).symm,
      GradedModule.castHom_apply H.obj (Z.lastVertex_zero_eq v),
      GradedModule.castHom_apply H.obj (Z.vertex_zero v).symm,
      GradedModule.castHom_apply H.obj (Z.lastVertex_zero_eq v)]
    change vertexCast H.obj (Z.lastVertex_zero_eq v)
      ((H.map v).toLinearMap
        (vertexCast H.obj (Z.vertex_zero v).symm
          (vertexCast H.obj (Z.lastVertex_zero_eq v)
            ((H.map v).toLinearMap (vertexCast H.obj (Z.vertex_zero v).symm x))))) = 0
    rw [vertexCast_trans]
    exact hcast

/-- The edge chain map `H.map e` of a `DgNerveDiagram` (using `dgRelation_one`). -/
def DgNerveDiagram.edgeChainMap {Z : SemiBase} (H : DgNerveDiagram.{uS, _, uM} Z S G) (e : Z.cell 1) :
    DgModule.ChainMap (H.vertexDg (Z.vertex e)) (H.vertexDg (Z.lastVertex e)) where
  toHom := GradedModule.Hom.cast (by norm_num : (1 - (1 : ℕ) : ℤ) = 0) (H.map e)
  comm x := by
    have hrel := (dgRelation_one H.obj (fun {_} σ => H.map σ) e).mp (H.relation e) x
    have hL0 : Z.face e (intervalEmb (0 : Fin 2) (clampFin 1 0)) (intervalEmb_strictMono _ _) = Z.vertex e := by
      show Z.face e (intervalEmb (0 : Fin 2) (clampFin 1 0)) (intervalEmb_strictMono _ _) =
        Z.face e (fun _ => 0) (strictMono_fin_one _)
      congr 1; exact funext fun i => by rw [Fin.eq_zero i]; rfl
    have hR0 : Z.face e (intervalEmb (clampFin 1 0) (Fin.last 1)) (intervalEmb_strictMono _ _) = e := by
      have : Z.face e (intervalEmb (clampFin 1 0) (Fin.last 1)) (intervalEmb_strictMono _ _) =
          Z.face e id strictMono_id := by
        congr 1; exact funext fun i => by fin_cases i <;> rfl
      rw [this]; exact Z.face_id e
    have hL1 : Z.face e (intervalEmb (0 : Fin 2) (clampFin 1 1)) (intervalEmb_strictMono _ _) = e := by
      have : Z.face e (intervalEmb (0 : Fin 2) (clampFin 1 1)) (intervalEmb_strictMono _ _) =
          Z.face e id strictMono_id := by
        congr 1; exact funext fun i => by fin_cases i <;> rfl
      rw [this]; exact Z.face_id e
    have hR1 : Z.face e (intervalEmb (clampFin 1 1) (Fin.last 1)) (intervalEmb_strictMono _ _) = Z.lastVertex e := by
      show Z.face e (intervalEmb (clampFin 1 1) (Fin.last 1)) (intervalEmb_strictMono _ _) =
        Z.face e (fun _ => Fin.last 1) (strictMono_fin_one _)
      congr 1; exact funext fun i => by rw [Fin.eq_zero i]; rfl
    dsimp only [leftEdge, rightEdge] at hrel
    rw [faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) e _ _ _ _ (Z.vertex e) hL0
        (Z.vertex_zero (Z.vertex e)).symm (Z.lastVertex_zero_eq (Z.vertex e)),
      faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) e _ _ _ _ e hR0 rfl rfl,
      faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) e _ _ _ _ e hL1 rfl rfl,
      faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) e _ _ _ _ (Z.lastVertex e) hR1
        (Z.vertex_zero (Z.lastVertex e)).symm (Z.lastVertex_zero_eq (Z.lastVertex e)),
      vertexCast_rfl, vertexCast_rfl, vertexCast_rfl, vertexCast_rfl] at hrel
    dsimp only [DgNerveDiagram.vertexDg, DgNerveDiagram.vertexDiff, GradedModule.Hom.cast,
      LinearMap.comp_apply]
    rw [GradedModule.castHom_apply H.obj (Z.vertex_zero (Z.vertex e)).symm,
      GradedModule.castHom_apply H.obj (Z.lastVertex_zero_eq (Z.vertex e)),
      GradedModule.castHom_apply H.obj (Z.vertex_zero (Z.lastVertex e)).symm,
      GradedModule.castHom_apply H.obj (Z.lastVertex_zero_eq (Z.lastVertex e))]
    exact hrel

/-- Transport a linear map along equalities of domain and codomain graded modules. -/
def transportHom {A A' B B' : GradedModule.{uS, uM} S G} (hA : A = A') (hB : B = B')
    (f : A'.carrier →ₗ[S] B'.carrier) : A.carrier →ₗ[S] B.carrier := by
  subst hA; subst hB; exact f

lemma transportHom_homogeneous {A A' B B' : GradedModule.{uS, uM} S G} (hA : A = A') (hB : B = B')
    {k : ℤ} {f : A'.carrier →ₗ[S] B'.carrier} (hf : GradedModule.IsHomogeneousMap A' B' k f) :
    GradedModule.IsHomogeneousMap A B k (transportHom hA hB f) := by
  subst hA; subst hB; exact hf

/-- The pullback `π^* H : H0Diagram T S G` of an `H⁰`-diagram `H : H0Diagram Z S G` along
`π : SemiMap T Z`. -/
def H0Diagram.pullback {T Z : SemiBase} (π : SemiMap T Z) (H : H0Diagram.{uS, _, uM} Z S G) :
    H0Diagram.{uS, _, uM} T S G where
  obj v := H.obj (π.app 0 v)
  edge e :=
    (DgModule.ChainMap.cast (congrArg H.obj (π.comm e _ _).symm)).comp
      ((H.edge (π.app 1 e)).comp
        (DgModule.ChainMap.cast (congrArg H.obj (π.comm e _ _))))
  homotopic τ := by
    obtain ⟨h, hh, hcomm⟩ := H.homotopic (π.app 2 τ)
    have e0 : π.app 0 (T.vertex τ) = Z.vertex (π.app 2 τ) := π.comm τ _ _
    have e1 : π.app 0 (T.lastVertex τ) = Z.lastVertex (π.app 2 τ) := π.comm τ _ _
    refine ⟨transportHom (congrArg (fun u => (H.obj u).toGradedModule) e0)
        (congrArg (fun u => (H.obj u).toGradedModule) e1) h,
      transportHom_homogeneous _ _ hh, fun x => ?_⟩
    have h01 : π.app 1 (T.face τ (intervalEmb 0 (clampFin 2 1)) (intervalEmb_strictMono _ _)) =
        Z.face (π.app 2 τ) (intervalEmb 0 (clampFin 2 1)) (intervalEmb_strictMono _ _) :=
      π.comm τ _ _
    have h12 : π.app 1 (T.face τ (intervalEmb (clampFin 2 1) (Fin.last 2)) (intervalEmb_strictMono _ _)) =
        Z.face (π.app 2 τ) (intervalEmb (clampFin 2 1) (Fin.last 2)) (intervalEmb_strictMono _ _) :=
      π.comm τ _ _
    have h02 : π.app 1 (T.face τ (Fin.succAbove (1 : Fin 3)) (Fin.strictMono_succAbove _)) =
        Z.face (π.app 2 τ) (Fin.succAbove (1 : Fin 3)) (Fin.strictMono_succAbove _) :=
      π.comm τ _ _
    have hmid : π.app 0 (T.vertexAt τ (clampFin 2 1)) = Z.vertexAt (π.app 2 τ) (clampFin 2 1) :=
      π.comm τ _ _
    have hstep := hcomm (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) e0) x)
    dsimp only [leftEdge, rightEdge, skipEdge, faceEdge, chMapData, vertexCast] at hstep ⊢
    simp only [show (1 : ℕ) ≤ 1 ∧ 1 < 1 + 1 by omega, ↓reduceDIte] at hstep ⊢
    have hmain : ∀ {u0 um u1 v0 vm v1 : Z.cell 0} {f01 f12 f02 g01 g12 g02 : Z.cell 1}
        (h' : (H.obj v0).toGradedModule.carrier →ₗ[S] (H.obj v1).toGradedModule.carrier)
        (hu0 : u0 = v0) (hum : um = vm) (hu1 : u1 = v1)
        (hf01 : f01 = g01) (hf12 : f12 = g12) (hf02 : f02 = g02)
        (p1 : Z.vertex f01 = u0) (p2 : Z.lastVertex f01 = um)
        (p3 : Z.vertex f12 = um) (p4 : Z.lastVertex f12 = u1)
        (p5 : Z.vertex f02 = u0) (p6 : Z.lastVertex f02 = u1)
        (q1 : Z.vertex g01 = v0) (q2 : Z.lastVertex g01 = vm)
        (q3 : Z.vertex g12 = vm) (q4 : Z.lastVertex g12 = v1)
        (q5 : Z.vertex g02 = v0) (q6 : Z.lastVertex g02 = v1)
        (y : (H.obj u0).toGradedModule.carrier),
        (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) q4)
            ((H.edge g12).toHom.toLinearMap
              (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) q3.symm)
                (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) q2)
                  ((H.edge g01).toHom.toLinearMap
                    (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) q1.symm)
                      (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) hu0) y)))))) -
          cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) q6)
            ((H.edge g02).toHom.toLinearMap
              (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) q5.symm)
                (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) hu0) y))) =
          (H.obj v1).d.toLinearMap (h' (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) hu0) y)) +
            h' ((H.obj v0).d.toLinearMap (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) hu0) y))) →
        (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) p4)
            ((H.edge f12).toHom.toLinearMap
              (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) p3.symm)
                (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) p2)
                  ((H.edge f01).toHom.toLinearMap
                    (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) p1.symm) y))))) -
          cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) p6)
            ((H.edge f02).toHom.toLinearMap
              (cast (congrArg (fun u => (H.obj u).toGradedModule.carrier) p5.symm) y)) =
          (H.obj u1).d.toLinearMap
              (transportHom (congrArg (fun u => (H.obj u).toGradedModule) hu0)
                (congrArg (fun u => (H.obj u).toGradedModule) hu1) h' y) +
            transportHom (congrArg (fun u => (H.obj u).toGradedModule) hu0)
              (congrArg (fun u => (H.obj u).toGradedModule) hu1) h' ((H.obj u0).d.toLinearMap y)) := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ h' rfl rfl rfl rfl rfl rfl p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 y hy
      exact hy
    have hπv : ∀ {n : ℕ} (σ : T.cell n), Z.vertex (π.app n σ) = π.app 0 (T.vertex σ) :=
      fun σ => (π.comm σ _ _).symm
    have hπlv : ∀ {n : ℕ} (σ : T.cell n), Z.lastVertex (π.app n σ) = π.app 0 (T.lastVertex σ) :=
      fun σ => (π.comm σ _ _).symm
    have hres := hmain h e0 hmid e1 h01 h12 h02
      (by rw [hπv, T.vertex_face]; rfl)
      (by rw [hπlv, T.lastVertex_face]; rfl)
      (by rw [hπv, T.vertex_face, intervalEmb_zero])
      (by rw [hπlv, T.lastVertex_face]; rfl)
      (by rw [hπv, T.vertex_face, succAbove_zero_of_pos _ (by simp)]; rfl)
      (by rw [hπlv, T.lastVertex_face, succAbove_last_of_lt _ (by simp)]; rfl)
      ((Z.vertex_face (π.app 2 τ) (intervalEmb 0 (clampFin 2 1)) (intervalEmb_strictMono _ _)).trans
        (congrArg (Z.vertexAt (π.app 2 τ)) (intervalEmb_zero _ _)))
      ((Z.lastVertex_face (π.app 2 τ) (intervalEmb 0 (clampFin 2 1)) (intervalEmb_strictMono _ _)).trans
        (congrArg (Z.vertexAt (π.app 2 τ)) (intervalEmb_last (clampFin_zero_le 1))))
      ((Z.vertex_face (π.app 2 τ) (intervalEmb (clampFin 2 1) (Fin.last 2)) (intervalEmb_strictMono _ _)).trans
        (congrArg (Z.vertexAt (π.app 2 τ)) (intervalEmb_zero _ _)))
      ((Z.lastVertex_face (π.app 2 τ) (intervalEmb (clampFin 2 1) (Fin.last 2)) (intervalEmb_strictMono _ _)).trans
        (congrArg (Z.vertexAt (π.app 2 τ)) (intervalEmb_last (clampFin_le_last 1))))
      ((Z.vertex_face (π.app 2 τ) (Fin.succAbove (1 : Fin 3)) (Fin.strictMono_succAbove _)).trans
        (congrArg (Z.vertexAt (π.app 2 τ)) (succAbove_zero_of_pos _ (by simp))))
      ((Z.lastVertex_face (π.app 2 τ) (Fin.succAbove (1 : Fin 3)) (Fin.strictMono_succAbove _)).trans
        (congrArg (Z.vertexAt (π.app 2 τ)) (succAbove_last_of_lt _ (by simp))))
      x hstep
    have hcast_eq : ∀ {M N : DgModule.{uS, uM} S G} (hMN : M = N) (z : M.toGradedModule.carrier),
        (DgModule.ChainMap.cast hMN).toHom.toLinearMap z =
          cast (congrArg (fun D : DgModule.{uS, uM} S G => D.toGradedModule.carrier) hMN) z := by
      rintro M _ rfl z; rfl
    simp only [GradedModule.Hom.cast, DgModule.ChainMap.comp, cast_cast]
    change (cast _
        (((DgModule.ChainMap.cast _).toHom.toLinearMap ∘ₗ
          (H.edge (π.app 1 (T.face τ (intervalEmb (clampFin 2 1) (Fin.last 2)) _))).toHom.toLinearMap ∘ₗ
          (DgModule.ChainMap.cast _).toHom.toLinearMap)
          (cast _
            (((DgModule.ChainMap.cast _).toHom.toLinearMap ∘ₗ
              (H.edge (π.app 1 (T.face τ (intervalEmb 0 (clampFin 2 1)) _))).toHom.toLinearMap ∘ₗ
              (DgModule.ChainMap.cast _).toHom.toLinearMap)
              (cast _ x)))) -
      cast _
        (((DgModule.ChainMap.cast _).toHom.toLinearMap ∘ₗ
          (H.edge (π.app 1 (T.face τ (Fin.succAbove (1 : Fin 3)) _))).toHom.toLinearMap ∘ₗ
          (DgModule.ChainMap.cast _).toHom.toLinearMap)
          (cast _ x))) = _
    simpa only [LinearMap.comp_apply, hcast_eq, cast_cast] using hres

/-- An isomorphism of `H⁰`-diagrams (Pardon (7.7.6)–(7.7.8), p. 71): an `H⁰`-isomorphism at each
vertex commuting with every edge map up to chain homotopy. -/
structure H0DiagramIso {Z : SemiBase} (H₁ H₂ : H0Diagram.{uS, _, uM} Z S G) where
  vertexIso : ∀ v : Z.cell 0, DgModule.H0Iso (H₁.obj v) (H₂.obj v)
  edge_comm : ∀ e : Z.cell 1,
    DgModule.ChainHomotopic
      ((vertexIso (Z.lastVertex e)).toFun.comp (H₁.edge e))
      ((H₂.edge e).comp (vertexIso (Z.vertex e)).toFun)

/-- Two `H⁰`-diagram isomorphisms are equivalent if their vertex components are chain homotopic
at every vertex (i.e. equal in `H⁰(Ch_S)`). -/
def H0DiagramIso.Equiv {Z : SemiBase} {H₁ H₂ : H0Diagram.{uS, _, uM} Z S G}
    (φ ψ : H0DiagramIso H₁ H₂) : Prop :=
  ∀ v : Z.cell 0, DgModule.ChainHomotopic (φ.vertexIso v).toFun (ψ.vertexIso v).toFun

/-- Comparison of a `DgNerveDiagram` `H̃` over `Z̃` with an `H0Diagram` `H` over `Z` along
`π : SemiMap Z̃ Z` (Pardon (7.7.6)–(7.7.8), p. 71): vertex `H⁰`-isomorphisms commuting with
edge maps up to chain homotopy. -/
structure DescentComparison {T Z : SemiBase} (π : SemiMap T Z)
    (Htilde : DgNerveDiagram.{uS, _, uM} T S G) (H : H0Diagram.{uS, _, uM} Z S G) where
  vertexIso : ∀ v : T.cell 0, DgModule.H0Iso (Htilde.vertexDg v) (H.obj (π.app 0 v))
  edge_comm : ∀ e : T.cell 1,
    DgModule.ChainHomotopic
      ((vertexIso (T.lastVertex e)).toFun.comp (Htilde.edgeChainMap e))
      (((H.pullback π).edge e).comp (vertexIso (T.vertex e)).toFun)

/-- **Statement of Lemma 7.7.5** (p. 71): let `X : SimpBase` be a simplicial set,
`π : SemiMap Z̃ X.toSemiBase` a trivial Kan fibration (`boundaryLifting π` and `hornLifting π`),
and `H̃ : DgNerveDiagram Z̃ S G`. If every 1-simplex `σ̃₁ : Z̃.cell 1` with coinciding endpoints
(`h : Z̃.vertex σ̃₁ = Z̃.lastVertex σ̃₁`) projecting to a degenerate 1-simplex
(`IsDegenerate X (π.app 1 σ̃₁)`) induces the identity in `H⁰(Ch_S)`, then:
1. (Existence) there exists a descended diagram `H : H0Diagram X.toSemiBase S G` with a
   `DescentComparison π H̃ H`;
2. (Uniqueness up to unique isomorphism) for any two descents `(H₁, c₁)` and `(H₂, c₂)`, there
   exists an `H0DiagramIso H₁ H₂` compatible with `c₁, c₂` in `H⁰`, and any two such compatible
   isomorphisms are `H0DiagramIso.Equiv`. -/
def Lemma775Statement (X : SimpBase) (Ztilde : SemiBase) (π : SemiMap Ztilde X.toSemiBase)
    (Htilde : DgNerveDiagram.{uS, _, uM} Ztilde S G) : Prop :=
  boundaryLifting π →
  hornLifting π →
  (∀ (e : Ztilde.cell 1) (h : Ztilde.vertex e = Ztilde.lastVertex e),
    IsDegenerate X (π.app 1 e) →
    DgModule.ChainHomotopic
      ((DgModule.ChainMap.cast (congrArg Htilde.vertexDg h.symm)).comp (Htilde.edgeChainMap e))
      (DgModule.ChainMap.id (Htilde.vertexDg (Ztilde.vertex e)))) →
  (∃ (H : H0Diagram.{uS, _, uM} X.toSemiBase S G), Nonempty (DescentComparison π Htilde H)) ∧
  (∀ (H₁ H₂ : H0Diagram.{uS, _, uM} X.toSemiBase S G)
     (c₁ : DescentComparison π Htilde H₁) (c₂ : DescentComparison π Htilde H₂),
    ∃ φ : H0DiagramIso H₁ H₂,
      (∀ v : Ztilde.cell 0,
        DgModule.ChainHomotopic
          ((φ.vertexIso (π.app 0 v)).toFun.comp (c₁.vertexIso v).toFun)
          (c₂.vertexIso v).toFun) ∧
      (∀ ψ : H0DiagramIso H₁ H₂,
        (∀ v : Ztilde.cell 0,
          DgModule.ChainHomotopic
            ((ψ.vertexIso (π.app 0 v)).toFun.comp (c₁.vertexIso v).toFun)
            (c₂.vertexIso v).toFun) →
        H0DiagramIso.Equiv φ ψ))

end Lemma775

/-! ## Section 4: Definition 7.7.6 — Descent of `H(X)_{A,ω} : Z• → H⁰(Ch_{R[[H]]})` -/

section Def776

universe uS' uM'

/-- The completely degenerate `i`-simplex `s_0^i(v)` at a vertex `v` of a simplicial set `X`. -/
def degenerateSimplex (X : SimpBase) (v : X.cell 0) (i : ℕ) : X.cell i :=
  X.map v (fun _ => 0) monotone_const

/-- The first vertex of `degenerateSimplex X v i` is `v`. -/
lemma degenerateSimplex_vertex (X : SimpBase) (v : X.cell 0) (i : ℕ) :
    X.toSemiBase.vertex (degenerateSimplex X v i) = v := by
  show X.map (X.map v (fun _ => 0) monotone_const) (fun _ => 0) (strictMono_fin_one _).monotone = v
  rw [X.map_comp]
  have h' : X.map v ((fun _ : Fin (i + 1) => (0 : Fin 1)) ∘ (fun _ : Fin 1 => (0 : Fin (i + 1))))
      (monotone_const.comp (strictMono_fin_one _).monotone) =
      X.map v id monotone_id := by
    congr 1
    exact funext fun j => (Fin.eq_zero j).symm
  rw [h']
  exact X.map_id v

/-- The last vertex of `degenerateSimplex X v i` is `v`. -/
lemma degenerateSimplex_lastVertex (X : SimpBase) (v : X.cell 0) (i : ℕ) :
    X.toSemiBase.lastVertex (degenerateSimplex X v i) = v := by
  show X.map (X.map v (fun _ => 0) monotone_const) (fun _ => Fin.last i)
    (strictMono_fin_one _).monotone = v
  rw [X.map_comp]
  have h' : X.map v ((fun _ : Fin (i + 1) => (0 : Fin 1)) ∘ (fun _ : Fin 1 => Fin.last i))
      (monotone_const.comp (strictMono_fin_one _).monotone) =
      X.map v id monotone_id := by
    congr 1
    exact funext fun j => (Fin.eq_zero j).symm
  rw [h']
  exact X.map_id v

/-- A diagram in `H⁰` sends every degenerate edge to the identity. -/
def DegenerateEdgesTrivial {X : SimpBase.{0}} {S : Type*} [Ring S] {G : GradedRingStr S}
    (H' : H0Diagram X.toSemiBase S G) : Prop :=
  ∀ (e : X.cell 1) (h : X.toSemiBase.vertex e = X.toSemiBase.lastVertex e), IsDegenerate X e →
    DgModule.ChainHomotopic
      ((DgModule.ChainMap.cast (congrArg H'.obj h.symm)).comp (H'.edge e))
      (DgModule.ChainMap.id (H'.obj (X.toSemiBase.vertex e)))

/-- The diagonal twisted coefficients of a resolution loop over a degenerate 1-simplex are `1`
(the input of Lemma 7.7.5; Def. 7.7.6, Prop. 7.7.4). -/
def DegenerateDiagonalUnit {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type}
    [Group H] {E : EquivariantFlowCategoryDiagram X.toSemiBase P H}
    {A : EquivariantCornerAtlas E} {ω : CornerAtlas.EquivariantCoherentOrientation E A}
    {R : Type} [CommRing R] (F : ResolutionFaceData E A ω R) : Prop :=
  ∀ (v : X.cell 0) (ρ : ResolutionData E A ω R 1),
    (resolutionSemiBase F).vertex (n := 1) ρ = (resolutionSemiBase F).lastVertex (n := 1) ρ →
    ρ.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex X v 1 →
    ∀ (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))
      (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1))),
      HEq p q → twistedCoefficientAt ρ (topStdSimplex 1) p q = 1

/-- The diagonal flow triple over the degenerate 1-simplex at `v`. -/
def diagTriple {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} (v : X.cell 0)
    (p : P.gen v) : FlowTriple P :=
  ⟨1, degenerateSimplex X v 1,
    cast (congrArg P.gen (degenerateSimplex_vertex X v 1).symm) p,
    cast (congrArg P.gen (degenerateSimplex_lastVertex X v 1).symm) p,
    Or.inl Nat.one_pos⟩

/-- Def. 7.7.6 (i)–(ii) stated on the data: degeneracies create no new off-diagonal flows, the
diagonal space over a degenerate edge is one point, every chart point there is regular, and the
orientation section generates the fiber. -/
def DegenerateDiagonalRegular {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type}
    [Group H] (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A) : Prop :=
  (∀ (v : X.cell 0) (p q : P.gen v), p ≠ q →
    IsEmpty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 p q) →
    ∀ i : ℕ, IsEmpty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) i p q)) ∧
  ∀ (v : X.cell 0) (p : P.gen v),
    Nonempty (E.X.obj (diagTriple v p)) ∧ Subsingleton (E.X.obj (diagTriple v p)) ∧
    (∀ (s : E.X.Strata (diagTriple v p))
        (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index (diagTriple v p) s))
        (y : (A.atlas (diagTriple v p) s).atlas.charts.space I),
      y ∈ (A.atlas (diagTriple v p) s).atlas.charts.reg I) ∧
    (∀ (h : E.X.Supp (diagTriple v p))
        (x : CornerSpace E.toFlowCategoryDiagram (diagTriple v p)
          (FModule.Strata.top E.X (diagTriple v p) h)),
      ∃ φ : ↥((ω.O (diagTriple v p)
          (FModule.Strata.top E.X (diagTriple v p) h)).fiber x) ≃ₗ[ℤ] ℤ,
        φ (ω.ω (diagTriple v p) h x) = 1)

/-- **Statement of Definition 7.7.6** (p. 72): let `X : SimpBase` be a simplicial set,
`(E, A, ω)` an `H`-equivariant flow category diagram with implicit atlas and coherent orientations
over `X.toSemiBase`, `R` a commutative ground ring, and `Γ : GradedActionGroup H`.
Assuming:
1. for every vertex `v : X.cell 0`, the completely degenerate system `degenerateSimplex X v`
   satisfies `DegenerateSystemConditions` (diagonal 1-simplex flow space is a single regular point
   with `ω = 1`, and off-diagonal emptiness persists under all degeneracies);
2. the diagonal twisted coefficients of resolution loops over degenerate 1-simplices are `1`
   (`DegenerateDiagonalUnit F`, the input of Prop. 7.7.4 used by Lemma 7.7.5);
3. the resolution projection `π : SemiMap (resolutionSemiBase F) X.toSemiBase` satisfies
   `boundaryLifting π` (Prop. 7.5.5) and `hornLifting π`, and carries the `DgNerveDiagram` `H̃`
   of Def. 7.7.3;

then the descended homotopy-category diagram `H(X)_{A,ω} : H0Diagram X.toSemiBase S G` over the
graded Novikov ring `(S, G)` exists, is unique up to unique isomorphism in `H⁰(Ch_S)`, and sends
degenerate edges to the identity. -/
def FlowDescentStatement {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (F : ResolutionFaceData E A ω R)
    (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
    (S : Type uS') [Ring S] (G : GradedRingStr S)
    (Htilde : DgNerveDiagram.{uS', _, uM'} (resolutionSemiBase F) S G)
    (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
      (Htilde.obj v).carrier ≃
        novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (reg : ∀ (v : X.cell 0) (p : P.gen v),
      Set (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
    (orient : ∀ (v : X.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R) : Prop :=
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  (∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n), π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) →
  IsResolutionDiagram Htilde carrierEquiv →
  (∀ v : X.cell 0,
    DegenerateSystemConditions E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v)
      R (reg v) (orient v)) →
  DegenerateDiagonalUnit F →
  boundaryLifting π →
  hornLifting π →
  (∃ (Hdiag : H0Diagram.{uS', 0, uM'} X.toSemiBase S G), Nonempty (DescentComparison π Htilde Hdiag)) ∧
  (∀ (H₁ H₂ : H0Diagram.{uS', 0, uM'} X.toSemiBase S G)
     (c₁ : DescentComparison π Htilde H₁) (c₂ : DescentComparison π Htilde H₂),
    ∃ φ : H0DiagramIso H₁ H₂,
      (∀ v : (resolutionSemiBase F).cell 0,
        DgModule.ChainHomotopic
          ((φ.vertexIso (π.app 0 v)).toFun.comp (c₁.vertexIso v).toFun)
          (c₂.vertexIso v).toFun) ∧
      (∀ ψ : H0DiagramIso H₁ H₂,
        (∀ v : (resolutionSemiBase F).cell 0,
          DgModule.ChainHomotopic
            ((ψ.vertexIso (π.app 0 v)).toFun.comp (c₁.vertexIso v).toFun)
            (c₂.vertexIso v).toFun) →
        H0DiagramIso.Equiv φ ψ)) ∧
  (∀ (Hdiag : H0Diagram.{uS', 0, uM'} X.toSemiBase S G),
    DescentComparison π Htilde Hdiag → DegenerateEdgesTrivial Hdiag)

end Def776

end ImplicitAtlas.Full.FA
end

import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.Resolution
import ImplicitAtlas.Specs.Full.FA.NovikovNerve
import ImplicitAtlas.Specs.Full.FA.DegenerateDescent

/-!
# Pardon §7.8: Regular counting diagram (7.8.1)-(7.8.2), Prop. 7.8.4, and invariance (Lemmas 7.8.1-3)

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.8
(pp. 72-73): Lemma 7.8.1, Lemma 7.8.2, Lemma 7.8.3, and Proposition 7.8.4.

This module provides the locked definition `regularFlowCount` and explicit-hypothesis specification
statements (`def ... : Prop`, no unproved assumptions and no `sorry`):
1. **Locked counting formula (7.8.1)-(7.8.2)** (p. 73): `regularFlowCount`, `topCornerPoint`,
   `orientWeight`, `regularTripleCount`, `regularCountAt`, `countingEdgeMapFun`, and
   `CountingDiagramStatement` (the counting diagram `H'(X)` over `Z•` satisfying (7.6.1)).
2. **Forgetful functor `N_dg -> H^0`** (7.6.3): `DgNerveDiagram.toH0Diagram`.
3. **Proposition 7.8.4** (p. 73): `IsEverywhereRegular`, `MatrixCoefficientStatement` (eq. (7.8.2):
   `([[E]] ⊗ id)(lambda_tilde) = <omega, [X]>` when `X = X^reg`), and `RegularCountingStatement`
   (canonical isomorphism `H(X) ≅ H'(X)` in `H^0` under the hypotheses of Definition 7.7.6).
4. **Lemmas 7.8.1-7.8.3** (pp. 72-73):
   - `EquivariantSubatlas`, `SubatlasOrientationCompat`, `Lemma781Statement` (passing to a subatlas);
   - `EquivariantAtlasShrinking`, `ShrinkingOrientationCompat`, `Lemma782Statement` (shrinking charts);
   - `novikovMapBaseChange`, `BaseChangeDiagramData`, `Lemma783Statement` (universal coefficients /
     change of base ring `R -> S`).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open scoped Classical

/-! ## Section 1: Locked counting formula (7.8.1)-(7.8.2) and counting diagram `H'(X)` -/

section RegularCounting

/-- (7.8.1)-(7.8.2) (p. 73): the oriented count of a finite (regular) flow space in virtual
dimension zero, with the orientations as weights; zero in any other virtual dimension. -/
def regularFlowCount {R X : Type} [AddCommGroup R] [Fintype X]
    (n : ℕ) (gp gq : ℤ) (weight : X → R) : R :=
  if gq - gp = 1 - (n : ℤ) then ∑ x, weight x else 0

/-- Proposition 7.8.4 uses an actual finite oriented sum **only** when
the virtual dimension is zero. A positive- or negative-dimensional
flow space contributes zero without requiring a finite underlying type.
The original finite-type helper above stays unchanged. -/
def regularFlowCountOfZeroDim {R X : Type} [AddCommGroup R]
    (n : ℕ) (gp gq : ℤ) (hfin : gq - gp = 1 - (n : ℤ) → Finite X)
    (weight : X → R) : R :=
  if h : gq - gp = 1 - (n : ℤ) then
    letI : Finite X := hfin h
    letI : Fintype X := Fintype.ofFinite X
    ∑ x, weight x
  else 0

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-- Finiteness of the genuine rigid spaces, not of all flow spaces
(Def.7.2.1 iv/v is the separate support/action condition). -/
def ZeroVirtualDimensionFinite (E : EquivariantFlowCategoryDiagram Z P H) : Prop :=
  ∀ t : FlowTriple P, t.vdim = 0 → Finite ↥(E.X.obj t)

/-- Every point of `X(sigma, p, q)` lies in the top closed stratum `X(sigma, p, q)_{<= s_top}`
whenever `(sigma, p, q)` is in the support of `X`. -/
def topCornerPoint (D : FlowCategoryDiagram Z P) (t : FlowTriple P) (h : D.X.Supp t)
    (x : ↥(D.X.obj t)) : CornerSpace D t (FModule.Strata.top D.X t h) :=
  ⟨x, FModule.Strata.le_top D.X t h ((D.stratification t).level x)⟩

/-- The integer orientation weight at a point `xi` of a top stratum `CornerSpace`, obtained by
evaluating the coherent orientation section `omega.omega` through a local fiber identification
`orientEval`. -/
def orientWeight (E : EquivariantFlowCategoryDiagram Z P H) {A : EquivariantCornerAtlas E}
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (t : FlowTriple P) (h : E.X.Supp t) (ξ : ↥(E.X.obj t)) : ℤ :=
  orientEval t h (topCornerPoint E.toFlowCategoryDiagram t h ξ)
    (ω.ω t h (topCornerPoint E.toFlowCategoryDiagram t h ξ))

/-- Oriented count `<omega(sigma, p, q), [X(sigma, p, q)]> in Z` in virtual dimension zero,
using the actual finite regular space for an admissible triple `t = (sigma, p, q)`.
Outside the support or outside virtual dimension zero it returns `0`; no finiteness is
required in nonzero virtual dimensions. -/
def regularTripleCount (E : EquivariantFlowCategoryDiagram Z P H) {A : EquivariantCornerAtlas E}
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hfin : ZeroVirtualDimensionFinite E)
    (t : FlowTriple P) : ℤ :=
  if h : E.X.Supp t then
    regularFlowCountOfZeroDim t.n (P.grade (Z.vertex t.σ) t.p) (P.grade (Z.lastVertex t.σ) t.q)
      (fun hd => hfin t (by unfold FlowTriple.vdim; omega))
      (fun ξ => orientWeight E ω orientEval t h ξ)
  else 0

/-- The oriented count `<omega(sigma, p, q), [X(sigma, p, q)]> in Z` for any simplex `sigma` and
generators `p, q`, returning `0` when `(sigma, p, q)` is inadmissible. -/
def regularCountAt (E : EquivariantFlowCategoryDiagram Z P H) {A : EquivariantCornerAtlas E}
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hfin : ZeroVirtualDimensionFinite E)
    {n : ℕ} (σ : Z.cell n) (p : P.gen (Z.vertex σ)) (q : P.gen (Z.lastVertex σ)) : ℤ :=
  if h : 0 < n ∨ P.action (Z.vertex σ) p < P.action (Z.lastVertex σ) q then
    regularTripleCount E ω orientEval hfin ⟨n, σ, p, q, h⟩
  else 0

/-- **Formula (7.8.1)** (p. 73): the edge map
`f_sigma(x)(q) = sum^f_p x(p) * regularCountAt(sigma, p, q)` on formal sums over generators. -/
def countingEdgeMapFun (E : EquivariantFlowCategoryDiagram Z P H) {A : EquivariantCornerAtlas E}
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hfin : ZeroVirtualDimensionFinite E)
    {n : ℕ} (σ : Z.cell n) (R : Type*) [CommRing R]
    (x : P.gen (Z.vertex σ) → R) (q : P.gen (Z.lastVertex σ)) : R :=
  ∑ᶠ p : P.gen (Z.vertex σ), x p * (regularCountAt E ω orientEval hfin σ p q : R)

/-- The `MulAction H` on each vertex generator fiber `P.gen v` induced by `E.gen.act`. -/
def diagramGenAction (E : EquivariantFlowCategoryDiagram Z P H) (v : Z.cell 0) :
    MulAction H (P.gen v) where
  smul g p := E.gen.act v g p
  one_smul p := E.gen.act_one v p
  mul_smul g h p := E.gen.act_mul v g h p

/-- Regularity condition `X = X^reg` (Proposition 7.8.4, p. 73; Remark 7.2.2): every point of
every chart thickening in the corner atlas `A` is regular. -/
def IsEverywhereRegular {D : FlowCategoryDiagram Z P} (A : CornerAtlas D) : Prop :=
  ∀ (t : FlowTriple P) (s : D.X.Strata t) (I : Finset (cornerIndex D A.index t s))
    (y : (A.atlas t s).atlas.charts.space I), y ∈ (A.atlas t s).atlas.charts.reg I

/-- The maps of `Hprime` are the counting maps (7.8.1) in the presentations `e`. -/
def IsCountingDiagram (E : EquivariantFlowCategoryDiagram Z P H) {A : EquivariantCornerAtlas E}
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hfin : ZeroVirtualDimensionFinite E) (R : Type*) [CommRing R]
    {S : Type*} [Ring S] {G : GradedRingStr S} (Hprime : DgNerveDiagram Z S G)
    (e : ∀ z : Z.cell 0, (Hprime.obj z).carrier ≃ novikovSubmodule R (P.grade z) (P.action z)) :
    Prop :=
  ∀ {n : ℕ} (σ : Z.cell n) (x : (Hprime.obj (Z.vertex σ)).carrier),
    (e (Z.lastVertex σ) ((Hprime.map σ).toLinearMap x)).1 =
      countingEdgeMapFun E ω orientEval hfin σ R (e (Z.vertex σ) x).1

/-- **Statement of (7.8.1) and well-definedness of `H'(X)`** (Proposition 7.8.4, p. 73):
when `X = X^reg` with finite zero-virtual-dimensional flow spaces, for every simplex `sigma : Z.cell n`, the counting map
`f_sigma = countingEdgeMapFun`:
1. preserves the Novikov submodule `R[[P_v]]` (`novikovSubmodule`) and is `R`-linear on it;
2. is homogeneous of degree `1 - n` on `novikovPiece`;
3. is action-bounded on `novikovFiltration`;
4. is `R[[H]]`-linear with respect to `novikovAct` and `diagramGenAction E`;
5. induces a `DgNerveDiagram Z S G` (in particular for `S = R` with trivial grading or
   `S = R[[H]]`) satisfying `(7.6.1)` `DgRelation` on all faces `SemiBase.face`, provided the
   `carrierEquiv` are Novikov presentations (`IsNovikovPresentation`) for a common action `act` of
   the scalars of `S` through `R[[H]]`. -/
def CountingDiagramStatement (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hfin : ZeroVirtualDimensionFinite E)
    (R : Type*) [CommRing R] (Γ : GradedActionGroup H)
    (S : Type*) [Ring S] (G : GradedRingStr S)
    (obj : Z.cell 0 → GradedModule S G)
    (carrierEquiv : ∀ v : Z.cell 0,
      (obj v).carrier ≃ novikovSubmodule R (P.grade v) (P.action v)) : Prop :=
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  IsEverywhereRegular A.toCornerAtlas →
  (∀ {n : ℕ} (σ : Z.cell n),
    let v0 := Z.vertex σ
    let vn := Z.lastVertex σ
    let gr0 := P.grade v0
    let a0 := P.action v0
    let grn := P.grade vn
    let an := P.action vn
    let f := countingEdgeMapFun E ω orientEval hfin σ R
    (∀ x ∈ novikovSubmodule R gr0 a0, f x ∈ novikovSubmodule R grn an) ∧
    (∀ x ∈ novikovSubmodule R gr0 a0, ∀ y ∈ novikovSubmodule R gr0 a0,
      f (x + y) = f x + f y) ∧
    (∀ (r : R), ∀ x ∈ novikovSubmodule R gr0 a0, f (r • x) = r • f x) ∧
    (∀ (d : ℤ) (x : P.gen v0 → R),
      x ∈ novikovPiece R gr0 a0 d → f x ∈ novikovPiece R grn an (d + (1 - (n : ℤ)))) ∧
    (∃ C : ℝ, ∀ M : ℝ, ∀ x ∈ novikovFiltration R gr0 a0 M,
      f x ∈ novikovFiltration R grn an (M - C)) ∧
    (letI : MulAction H (P.gen v0) := diagramGenAction E v0
     letI : MulAction H (P.gen vn) := diagramGenAction E vn
     ∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a,
       ∀ x ∈ novikovSeries (R := R) gr0 a0,
         f (novikovAct c x) = novikovAct c (f x))) ∧
  ((∃ act : S → (H → R), ∀ z : Z.cell 0,
      IsNovikovPresentation E Γ act z (obj z) (carrierEquiv z)) →
   ∃ Hprime : DgNerveDiagram Z S G,
    ∃ hobj : Hprime.obj = obj,
    (∀ {n : ℕ} (σ : Z.cell n) (x : (obj (Z.vertex σ)).carrier),
      ((carrierEquiv (Z.lastVertex σ)
          (cast (congrArg (fun f => (f (Z.lastVertex σ)).carrier) hobj)
            ((Hprime.map σ).toLinearMap
              (cast (congrArg (fun f => (f (Z.vertex σ)).carrier) hobj.symm) x)))).val :
        P.gen (Z.lastVertex σ) → R) =
      countingEdgeMapFun E ω orientEval hfin σ R (carrierEquiv (Z.vertex σ) x).val) ∧
    (∀ {n : ℕ} (σ : Z.cell n),
      DgRelation Hprime.obj (fun {_} τ => Hprime.map τ) σ))

end RegularCounting

/-! ## Section 2: Forgetful map (7.6.3) `DgNerveDiagram -> H0Diagram` -/

section NerveToH0

universe uS uM

variable {Z : SemiBase} {S : Type uS} [Ring S] {G : GradedRingStr S}

/-- The forgetful functor `N_dg(Ch_S) -> H^0(Ch_S)` on diagrams (Pardon (7.6.3), p. 68):
vertex dg-modules are `H.vertexDg v`, edge chain maps are `H.edgeChainMap e`, and for every
2-simplex `tau`, the degree `-1` map `H.map tau` witnesses the chain homotopy between
`f_{tau|[1,2]} ∘ f_{tau|[0,1]}` and `f_{tau|[0,2]}` via `dgRelation_two`. -/
def DgNerveDiagram.toH0Diagram (H : DgNerveDiagram.{uS, _, uM} Z S G) :
    H0Diagram.{uS, _, uM} Z S G where
  obj v := H.vertexDg v
  edge e := H.edgeChainMap e
  homotopic τ := by
    refine ⟨(H.map τ).toLinearMap, ?_, fun x => ?_⟩
    · intro i y hy
      have hmem := (H.map τ).homogeneous hy
      have hdeg : i + (1 - (2 : ℕ) : ℤ) = i + -1 := by norm_num
      exact hdeg ▸ hmem
    · have hrel := (dgRelation_two H.obj (fun {_} σ => H.map σ) τ).mp (H.relation τ) x
      have hL0 : Z.face τ (intervalEmb (0 : Fin 3) (clampFin 2 0))
          (intervalEmb_strictMono _ _) = Z.vertex τ := by
        show Z.face τ (intervalEmb (0 : Fin 3) (clampFin 2 0)) (intervalEmb_strictMono _ _) =
          Z.face τ (fun _ => 0) (strictMono_fin_one _)
        congr 1; exact funext fun i => by rw [Fin.eq_zero i]; rfl
      have hR0 : Z.face τ (intervalEmb (clampFin 2 0) (Fin.last 2))
          (intervalEmb_strictMono _ _) = τ := by
        have : Z.face τ (intervalEmb (clampFin 2 0) (Fin.last 2)) (intervalEmb_strictMono _ _) =
            Z.face τ id strictMono_id := by
          congr 1; exact funext fun i => by fin_cases i <;> rfl
        rw [this]; exact Z.face_id τ
      have hL2 : Z.face τ (intervalEmb (0 : Fin 3) (clampFin 2 2))
          (intervalEmb_strictMono _ _) = τ := by
        have : Z.face τ (intervalEmb (0 : Fin 3) (clampFin 2 2)) (intervalEmb_strictMono _ _) =
            Z.face τ id strictMono_id := by
          congr 1; exact funext fun i => by fin_cases i <;> rfl
        rw [this]; exact Z.face_id τ
      have hR2 : Z.face τ (intervalEmb (clampFin 2 2) (Fin.last 2))
          (intervalEmb_strictMono _ _) = Z.lastVertex τ := by
        show Z.face τ (intervalEmb (clampFin 2 2) (Fin.last 2)) (intervalEmb_strictMono _ _) =
          Z.face τ (fun _ => Fin.last 2) (strictMono_fin_one _)
        congr 1; exact funext fun i => by rw [Fin.eq_zero i]; rfl
      have hterm0 :
          rightEdge H.obj (fun {_} σ => H.map σ) τ 0
              (leftEdge H.obj (fun {_} σ => H.map σ) τ 0 x) =
            (H.map τ).toLinearMap ((H.vertexDg (Z.vertex τ)).d.toLinearMap x) := by
        dsimp only [leftEdge, rightEdge]
        rw [faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) τ _ _ _ _ (Z.vertex τ) hL0
            (Z.vertex_zero (Z.vertex τ)).symm (Z.lastVertex_zero_eq (Z.vertex τ)),
          faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) τ _ _ _ _ τ hR0 rfl rfl,
          vertexCast_rfl, vertexCast_rfl]
        dsimp only [DgNerveDiagram.vertexDg, DgNerveDiagram.vertexDiff, LinearMap.comp_apply]
        rw [GradedModule.castHom_apply H.obj (Z.vertex_zero (Z.vertex τ)).symm,
          GradedModule.castHom_apply H.obj (Z.lastVertex_zero_eq (Z.vertex τ))]
        rfl
      have hterm2 :
          rightEdge H.obj (fun {_} σ => H.map σ) τ 2
              (leftEdge H.obj (fun {_} σ => H.map σ) τ 2 x) =
            (H.vertexDg (Z.lastVertex τ)).d.toLinearMap ((H.map τ).toLinearMap x) := by
        dsimp only [leftEdge, rightEdge]
        rw [faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) τ _ _ _ _ τ hL2 rfl rfl,
          faceEdge_eq_of_face_eq H.obj (fun {_} σ => H.map σ) τ _ _ _ _ (Z.lastVertex τ) hR2
            (Z.vertex_zero (Z.lastVertex τ)).symm (Z.lastVertex_zero_eq (Z.lastVertex τ)),
          vertexCast_rfl, vertexCast_rfl]
        dsimp only [DgNerveDiagram.vertexDg, DgNerveDiagram.vertexDiff, LinearMap.comp_apply]
        rw [GradedModule.castHom_apply H.obj (Z.vertex_zero (Z.lastVertex τ)).symm,
          GradedModule.castHom_apply H.obj (Z.lastVertex_zero_eq (Z.lastVertex τ))]
        rfl
      have hL1 : leftEdge (fun v => (H.vertexDg v).toGradedModule)
            (chMapData H.vertexDg H.edgeChainMap) τ 1 x =
          leftEdge H.obj (fun {_} σ => H.map σ) τ 1 x := rfl
      have hR1 : ∀ y, rightEdge (fun v => (H.vertexDg v).toGradedModule)
            (chMapData H.vertexDg H.edgeChainMap) τ 1 y =
          rightEdge H.obj (fun {_} σ => H.map σ) τ 1 y := fun _ => rfl
      have hSkip : skipEdge (fun v => (H.vertexDg v).toGradedModule)
            (chMapData H.vertexDg H.edgeChainMap) τ 1 x =
          skipEdge H.obj (fun {_} σ => H.map σ) τ 1 x := rfl
      rw [hL1, hR1, hSkip]
      rw [hterm0, hterm2] at hrel
      dsimp only [DgNerveDiagram.vertexDg] at hrel ⊢
      have h1 := congrArg (fun z => z + rightEdge H.obj (fun {_} σ => H.map σ) τ 1
          (leftEdge H.obj (fun {_} σ => H.map σ) τ 1 x)) hrel
      dsimp only at h1
      have h2 :
          (H.map τ).toLinearMap ((H.vertexDiff (Z.vertex τ)).toLinearMap x) +
            (H.vertexDiff (Z.lastVertex τ)).toLinearMap ((H.map τ).toLinearMap x) =
          rightEdge H.obj (fun {_} σ => H.map σ) τ 1
            (leftEdge H.obj (fun {_} σ => H.map σ) τ 1 x) -
          skipEdge H.obj (fun {_} σ => H.map σ) τ 1 x := by
        calc
          (H.map τ).toLinearMap ((H.vertexDiff (Z.vertex τ)).toLinearMap x) +
              (H.vertexDiff (Z.lastVertex τ)).toLinearMap ((H.map τ).toLinearMap x)
            = (H.map τ).toLinearMap ((H.vertexDiff (Z.vertex τ)).toLinearMap x) -
                rightEdge H.obj (fun {_} σ => H.map σ) τ 1
                  (leftEdge H.obj (fun {_} σ => H.map σ) τ 1 x) +
                (H.vertexDiff (Z.lastVertex τ)).toLinearMap ((H.map τ).toLinearMap x) +
                rightEdge H.obj (fun {_} σ => H.map σ) τ 1
                  (leftEdge H.obj (fun {_} σ => H.map σ) τ 1 x) := by abel
          _ = -skipEdge H.obj (fun {_} σ => H.map σ) τ 1 x +
                rightEdge H.obj (fun {_} σ => H.map σ) τ 1
                  (leftEdge H.obj (fun {_} σ => H.map σ) τ 1 x) := h1
          _ = rightEdge H.obj (fun {_} σ => H.map σ) τ 1
                (leftEdge H.obj (fun {_} σ => H.map σ) τ 1 x) -
              skipEdge H.obj (fun {_} σ => H.map σ) τ 1 x := by abel
      rw [← h2, add_comm]

end NerveToH0

/-! ## Section 3: Proposition 7.8.4 — Matrix coefficients (7.8.2) and `H(X) ≅ H'(X)` -/

section Prop784

universe uS' uM'

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-- **Equation (7.8.2) of Proposition 7.8.4** (p. 73): if `X = X^reg` (everywhere regular,
Remark 7.2.2) and every flow space `X(sigma, p, q)` of virtual dimension zero is finite, then
for every `n : ℕ`, every
resolution `n`-simplex `rho : ResolutionData E A omega n`, and every admissible pulled-back triple
`t`, the twisted resolution matrix coefficient `twistedCoefficient rho t` from FA08-A equals the
oriented count `regularTripleCount` (the actual finite sum of orientation weights on the
support in virtual dimension zero, and `0` outside virtual dimension zero). -/
def MatrixCoefficientStatement (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hfin : ZeroVirtualDimensionFinite E)
    (R : Type) [CommRing R] : Prop :=
  IsEverywhereRegular A.toCornerAtlas →
  ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)),
    twistedCoefficient ρ t =
      (regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) : R)

/-- **Statement of Proposition 7.8.4** (p. 73): under the hypotheses of Definition 7.7.6
(`FlowDescentStatement` from FA08-A) together with `X = X^reg` (`IsEverywhereRegular`) and finite
zero-virtual-dimensional flow spaces, if `Hdiag` is a descended diagram `H(X)` (with `DescentComparison pi Htilde Hdiag`)
and `Hprime` is the regular counting diagram `H'(X)` (projected via `DgNerveDiagram.toH0Diagram`),
then there is a canonical isomorphism `H0DiagramIso Hdiag Hprime.toH0Diagram` in `H^0(Ch_S)`,
unique up to `H0DiagramIso.Equiv` among isomorphisms compatible with the descent comparison. -/
def RegularCountingStatement {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase}
    {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hfin : ZeroVirtualDimensionFinite E)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (F : ResolutionFaceData E A ω R)
    (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
    (S : Type uS') [Ring S] (G : GradedRingStr S)
    (Htilde : DgNerveDiagram.{uS', _, uM'} (resolutionSemiBase F) S G)
    (Hdiag : H0Diagram.{uS', 0, uM'} X.toSemiBase S G)
    (cDesc : DescentComparison π Htilde Hdiag)
    (Hprime : DgNerveDiagram.{uS', 0, uM'} X.toSemiBase S G)
    (reg : ∀ (v : X.cell 0) (p : P.gen v),
      Set (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
    (orient : ∀ (v : X.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R) : Prop :=
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  (∀ v : X.cell 0,
    DegenerateSystemConditions E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v)
      R (reg v) (orient v)) →
  boundaryLifting π →
  hornLifting π →
  IsEverywhereRegular A.toCornerAtlas →
  MatrixCoefficientStatement E A ω orientEval hfin R →
  (∃ cCount : DescentComparison π Htilde Hprime.toH0Diagram,
    ∃ φ : H0DiagramIso Hdiag Hprime.toH0Diagram,
      (∀ v : (resolutionSemiBase F).cell 0,
        DgModule.ChainHomotopic
          ((φ.vertexIso (π.app 0 v)).toFun.comp (cDesc.vertexIso v).toFun)
          (cCount.vertexIso v).toFun) ∧
      (∀ ψ : H0DiagramIso Hdiag Hprime.toH0Diagram,
        (∀ v : (resolutionSemiBase F).cell 0,
          DgModule.ChainHomotopic
            ((ψ.vertexIso (π.app 0 v)).toFun.comp (cDesc.vertexIso v).toFun)
            (cCount.vertexIso v).toFun) →
        H0DiagramIso.Equiv φ ψ))

/-- Special case of Proposition 7.8.4 when `H'(X)` is presented as a `ChDiagram`, comparing
`H(X)` with `ChDiagram.toH0Diagram HprimeCh`. -/
def RegularCountingChStatement {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase}
    {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (F : ResolutionFaceData E A ω R)
    (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
    (S : Type uS') [Ring S] (G : GradedRingStr S)
    (Htilde : DgNerveDiagram.{uS', _, uM'} (resolutionSemiBase F) S G)
    (Hdiag : H0Diagram.{uS', 0, uM'} X.toSemiBase S G)
    (cDesc : DescentComparison π Htilde Hdiag)
    (HprimeCh : ChDiagram.{uS', 0, uM'} X.toSemiBase S G)
    (reg : ∀ (v : X.cell 0) (p : P.gen v),
      Set (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
    (orient : ∀ (v : X.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R) : Prop :=
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  (∀ v : X.cell 0,
    DegenerateSystemConditions E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v)
      R (reg v) (orient v)) →
  boundaryLifting π →
  hornLifting π →
  IsEverywhereRegular A.toCornerAtlas →
  (∃ cCount : DescentComparison π Htilde HprimeCh.toH0Diagram,
    ∃ φ : H0DiagramIso Hdiag HprimeCh.toH0Diagram,
      (∀ v : (resolutionSemiBase F).cell 0,
        DgModule.ChainHomotopic
          ((φ.vertexIso (π.app 0 v)).toFun.comp (cDesc.vertexIso v).toFun)
          (cCount.vertexIso v).toFun) ∧
      (∀ ψ : H0DiagramIso Hdiag HprimeCh.toH0Diagram,
        (∀ v : (resolutionSemiBase F).cell 0,
          DgModule.ChainHomotopic
            ((ψ.vertexIso (π.app 0 v)).toFun.comp (cDesc.vertexIso v).toFun)
            (cCount.vertexIso v).toFun) →
        H0DiagramIso.Equiv φ ψ))

end Prop784

/-! ## Section 4: Lemmas 7.8.1-7.8.3 — Subatlas, shrinking, and universal coefficients -/

section Invariance

universe uS1 uM1 uS2 uM2

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-! ### Lemma 7.8.1: Passing to a subatlas preserves `H(X)` (p. 72) -/

/-- Subatlas data `B ⊆ A` between two `H`-equivariant implicit atlases on the same equivariant
flow category diagram `E`: injective equivariant inclusions of index sets `B.index t -> A.index t`
such that each chart atlas of `B` is identified with the restricted subatlas of `A` via
`IsRestriction`. -/
structure EquivariantSubatlas {E : EquivariantFlowCategoryDiagram Z P H}
    (B A : EquivariantCornerAtlas E) where
  /-- Inclusion of seed index sets `B_bar(t) -> A_bar(t)`. -/
  incl : ∀ t : FlowTriple P, B.index t → A.index t
  /-- Each seed inclusion is injective. -/
  incl_injective : ∀ t : FlowTriple P, Function.Injective (incl t)
  /-- Equivariance of the seed inclusion with respect to `barAct`. -/
  incl_barAct : ∀ (g : H) (t : FlowTriple P) (a : B.index t),
    incl (E.gen.triple g t) (B.barAct g t a) = A.barAct g t (incl t a)
  /-- Chart homeomorphisms identifying `B` with the subatlas of `A`. -/
  chartHomeo : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram B.index t s)),
    (B.atlas t s).atlas.charts.space I ≃ₜ
      (A.atlas t s).atlas.charts.space
        (I.image (fun a : cornerIndex E.toFlowCategoryDiagram B.index t s =>
          (⟨a.1, incl a.1.1.triple a.2⟩ : cornerIndex E.toFlowCategoryDiagram A.index t s)))
  /-- Each stratum atlas of `B` is a restriction of that of `A` along the induced index map. -/
  isRestriction : ∀ (t : FlowTriple P) (s : E.X.Strata t),
    IsRestriction (B.atlas t s).atlas.toPre (A.atlas t s).atlas.toPre
      (fun a : cornerIndex E.toFlowCategoryDiagram B.index t s =>
        (⟨a.1, incl a.1.1.triple a.2⟩ : cornerIndex E.toFlowCategoryDiagram A.index t s))
      (fun x y => x = y) (chartHomeo t s)
  /-- Chart stratifications agree under `chartHomeo`. -/
  chartLevel_eq : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram B.index t s))
    (y : (B.atlas t s).atlas.charts.space I),
    ((A.atlas t s).chartLevel _ (chartHomeo t s I y)).1 = ((B.atlas t s).chartLevel I y).1

/-- Compatibility of coherent orientations `omegaB` on a subatlas `B ⊆ A` with `omegaA` on `A`. -/
structure SubatlasOrientationCompat {E : EquivariantFlowCategoryDiagram Z P H}
    {B A : EquivariantCornerAtlas E} (sub : EquivariantSubatlas B A)
    (ωB : CornerAtlas.EquivariantCoherentOrientation E B)
    (ωA : CornerAtlas.EquivariantCoherentOrientation E A) where
  fiberIso : ∀ (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
    ↥((ωB.O t (FModule.Strata.top E.X t h)).fiber x) ≃ₗ[ℤ]
      ↥((ωA.O t (FModule.Strata.top E.X t h)).fiber x)
  omega_compat : ∀ (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
    fiberIso t h x (ωB.ω t h x) = ωA.ω t h x
  /-- `fiberIso` is induced by the chart homeomorphisms of the subatlas, at every zero
  (boundary and corner points included): germs of representing relief cycles are compared at
  interior points of the charts. -/
  fiberIso_chart : ∀ (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h))
    (I : Finset (cornerIndex E.toFlowCategoryDiagram B.index t (FModule.Strata.top E.X t h)))
    (y : (B.atlas t (FModule.Strata.top E.X t h)).atlas.Regular I)
    (foot : GA.Foot (B.atlas t (FModule.Strata.top E.X t h)).atlas.transitions ∅ I y.val
      ((B.atlas t (FModule.Strata.top E.X t h)).atlas.base x))
    (f : C((B.atlas t (FModule.Strata.top E.X t h)).atlas.Regular I,
      (A.atlas t (FModule.Strata.top E.X t h)).atlas.Regular (I.image (fun a : cornerIndex E.toFlowCategoryDiagram B.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, sub.incl a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h))))))
    (_ : Function.Injective f)
    (_ : ∀ y', (f y').val = sub.chartHomeo t (FModule.Strata.top E.X t h) I y'.val)
    (foot₂ : GA.Foot (A.atlas t (FModule.Strata.top E.X t h)).atlas.transitions ∅
      (I.image (fun a : cornerIndex E.toFlowCategoryDiagram B.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, sub.incl a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h)))) (f y).val ((A.atlas t (FModule.Strata.top E.X t h)).atlas.base x))
    (φ : C(GA.E (B.atlas t (FModule.Strata.top E.X t h)).atlas.lab I,
      GA.E (A.atlas t (FModule.Strata.top E.X t h)).atlas.lab (I.image (fun a : cornerIndex E.toFlowCategoryDiagram B.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, sub.incl a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h))))))
    (_ : ObsMatches (B.atlas t (FModule.Strata.top E.X t h)).atlas.lab (A.atlas t (FModule.Strata.top E.X t h)).atlas.lab
      (fun a : cornerIndex E.toFlowCategoryDiagram B.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, sub.incl a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h))) I φ)
    (v : ↥((ωB.O t (FModule.Strata.top E.X t h)).fiber x))
    (w : ↥(GA.ObsLine (B.atlas t (FModule.Strata.top E.X t h)).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (A.atlas t (FModule.Strata.top E.X t h)).atlas.lab (I.image (fun a : cornerIndex E.toFlowCategoryDiagram B.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, sub.incl a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h)))) ℤ)),
    PushesTo φ 0 0 (n := GA.dimE (B.atlas t (FModule.Strata.top E.X t h)).atlas.lab I)
        (m := GA.dimE (A.atlas t (FModule.Strata.top E.X t h)).atlas.lab (I.image (fun a : cornerIndex E.toFlowCategoryDiagram B.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, sub.incl a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h))))) w w' →
    GermPush f y
      (ωB.isOrientation t (FModule.Strata.top E.X t h) I x y foot v w)
      (ωA.isOrientation t (FModule.Strata.top E.X t h) _ x (f y) foot₂
        (fiberIso t h x v) w')

/-- **Statement of Lemma 7.8.1** (p. 72): passing to an equivariant subatlas `B ⊆ A` preserves
the descended diagram `H(X)` up to canonical isomorphism `H0DiagramIso H_A H_B` (unique up to
`H0DiagramIso.Equiv` among isomorphisms compatible with the induced resolution map
`iota : Z_tilde^B -> Z_tilde^A`). -/
def Lemma781Statement {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase}
    {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (B A : EquivariantCornerAtlas E)
    (sub : EquivariantSubatlas B A)
    (ωB : CornerAtlas.EquivariantCoherentOrientation E B)
    (ωA : CornerAtlas.EquivariantCoherentOrientation E A)
    (_hω : SubatlasOrientationCompat sub ωB ωA)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (FB : ResolutionFaceData E B ωB R) (FA : ResolutionFaceData E A ωA R)
    (πB : SemiMap (resolutionSemiBase FB) X.toSemiBase)
    (πA : SemiMap (resolutionSemiBase FA) X.toSemiBase)
    (ι : SemiMap (resolutionSemiBase FB) (resolutionSemiBase FA))
    (S : Type uS1) [Ring S] (G : GradedRingStr S)
    (HtildeB : DgNerveDiagram.{uS1, _, uM1} (resolutionSemiBase FB) S G)
    (HtildeA : DgNerveDiagram.{uS1, _, uM1} (resolutionSemiBase FA) S G)
    (HB : H0Diagram.{uS1, 0, uM1} X.toSemiBase S G)
    (HA : H0Diagram.{uS1, 0, uM1} X.toSemiBase S G)
    (cB : DescentComparison πB HtildeB HB)
    (cA : DescentComparison πA HtildeA HA)
    (reg : ∀ (v : X.cell 0) (p : P.gen v),
      Set (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
    (orient : ∀ (v : X.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R) : Prop :=
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  (∀ v : X.cell 0,
    DegenerateSystemConditions E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v)
      R (reg v) (orient v)) →
  DegenerateEdgesTrivial HB →
  DegenerateEdgesTrivial HA →
  boundaryLifting πB → hornLifting πB →
  boundaryLifting πA → hornLifting πA →
  ∀ (hπ : ∀ {n : ℕ} (ρ : (resolutionSemiBase FB).cell n), πA.app n (ι.app n ρ) = πB.app n ρ),
  ∀ (compat : H0DiagramIso HtildeB.toH0Diagram (HtildeA.toH0Diagram.pullback ι)),
  ∃ φ : H0DiagramIso HA HB,
    (∀ v : (resolutionSemiBase FB).cell 0,
      DgModule.ChainHomotopic
        ((φ.vertexIso (πB.app 0 v)).toFun.comp
          ((DgModule.ChainMap.cast (congrArg HA.obj (hπ v))).comp
            ((cA.vertexIso (ι.app 0 v)).toFun.comp (compat.vertexIso v).toFun)))
        (cB.vertexIso v).toFun) ∧
    (∀ ψ : H0DiagramIso HA HB,
      (∀ v : (resolutionSemiBase FB).cell 0,
        DgModule.ChainHomotopic
          ((ψ.vertexIso (πB.app 0 v)).toFun.comp
            ((DgModule.ChainMap.cast (congrArg HA.obj (hπ v))).comp
              ((cA.vertexIso (ι.app 0 v)).toFun.comp (compat.vertexIso v).toFun)))
          (cB.vertexIso v).toFun) →
      H0DiagramIso.Equiv φ ψ)

/-! ### Lemma 7.8.2: Shrinking the charts preserves `H(X)` (pp. 72-73) -/

/-- Chart-shrinking data `A' <= A` between two `H`-equivariant implicit atlases on `E`
(Lemma 7.8.2, p. 72): `A'` has the same seed index sets (via `indexEquiv`) and each thickening
`X'_I` embeds as an open subset of `X_I` (`Continuous`, `Injective`, `IsOpenMap`) compatibly with
labels, group actions, Kuranishi coordinates `s_I`, footprints `U'_{IJ} ⊆ U_{IJ}`, regular loci
`X'^{reg}_I ⊆ X^{reg}_I`, boundaries, transition maps, base maps, and strata levels. -/
structure EquivariantAtlasShrinking {E : EquivariantFlowCategoryDiagram Z P H}
    (A' A : EquivariantCornerAtlas E) where
  /-- Identification of seed index sets `A'_bar(t) ≃ A_bar(t)`. -/
  indexEquiv : ∀ t : FlowTriple P, A'.index t ≃ A.index t
  /-- Equivariance of `indexEquiv` with respect to `barAct`. -/
  indexEquiv_barAct : ∀ (g : H) (t : FlowTriple P) (a : A'.index t),
    indexEquiv (E.gen.triple g t) (A'.barAct g t a) = A.barAct g t (indexEquiv t a)
  /-- Open inclusions `X'_I -> X_I` of the shrunk thickenings. -/
  shrinkEmb : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A'.index t s)),
    (A'.atlas t s).atlas.charts.space I →
      (A.atlas t s).atlas.charts.space
        (I.image (fun a : cornerIndex E.toFlowCategoryDiagram A'.index t s =>
          (⟨a.1, indexEquiv a.1.1.triple a.2⟩ : cornerIndex E.toFlowCategoryDiagram A.index t s)))
  /-- Each `shrinkEmb` is continuous, injective, and an open map (i.e. an open embedding). -/
  shrinkEmb_continuous : ∀ t s I, Continuous (shrinkEmb t s I)
  shrinkEmb_injective : ∀ t s I, Function.Injective (shrinkEmb t s I)
  shrinkEmb_isOpenMap : ∀ t s I, IsOpenMap (shrinkEmb t s I)
  /-- Labels match on corresponding indices. -/
  label_eq : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (a : cornerIndex E.toFlowCategoryDiagram A'.index t s),
    labelAt (A.atlas t s).atlas.lab ⟨a.1, indexEquiv a.1.1.triple a.2⟩ =
      labelAt (A'.atlas t s).atlas.lab a
  /-- Compatibility with the covering group actions. -/
  act_compat : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A'.index t s))
    (g : GA.Gamma (A'.atlas t s).atlas.lab I)
    (g' : GA.Gamma (A.atlas t s).atlas.lab
      (I.image (fun a : cornerIndex E.toFlowCategoryDiagram A'.index t s =>
        (⟨a.1, indexEquiv a.1.1.triple a.2⟩ : cornerIndex E.toFlowCategoryDiagram A.index t s)))),
    (∀ a : ↥I, HEq (g' ⟨⟨a.1.1, indexEquiv a.1.1.1.triple a.1.2⟩,
        Finset.mem_image_of_mem _ a.2⟩) (g a)) →
      ∀ y, shrinkEmb t s I ((A'.atlas t s).atlas.charts.act I g y) =
        (A.atlas t s).atlas.charts.act _ g' (shrinkEmb t s I y)
  /-- Restriction of Kuranishi coordinates `s_I`. -/
  coord_compat : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A'.index t s))
    (a : ↥I) (y : (A'.atlas t s).atlas.charts.space I),
    let f : cornerIndex E.toFlowCategoryDiagram A'.index t s →
        cornerIndex E.toFlowCategoryDiagram A.index t s :=
      fun b => ⟨b.1, indexEquiv b.1.1.triple b.2⟩
    HEq ((A.atlas t s).atlas.charts.coord (I.image f)
        ⟨f a.1, Finset.mem_image_of_mem f a.2⟩
        (shrinkEmb t s I y))
      ((A'.atlas t s).atlas.charts.coord I a y)
  /-- Shrunk footprints lie inside the original footprints (`U'_{IJ} ⊆ U_{IJ}`). -/
  foot_subset : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I J : Finset (cornerIndex E.toFlowCategoryDiagram A'.index t s)),
    I ⊆ J → ∀ y : (A'.atlas t s).atlas.charts.space I,
      y ∈ (A'.atlas t s).atlas.charts.foot I J →
      shrinkEmb t s I y ∈ (A.atlas t s).atlas.charts.foot
        (I.image (fun a => ⟨a.1, indexEquiv a.1.1.triple a.2⟩))
        (J.image (fun a => ⟨a.1, indexEquiv a.1.1.triple a.2⟩))
  /-- Shrunk regular loci lie inside the original regular loci (`X'^{reg}_I ⊆ X^{reg}_I`). -/
  reg_subset : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A'.index t s))
    (y : (A'.atlas t s).atlas.charts.space I),
    y ∈ (A'.atlas t s).atlas.charts.reg I →
      shrinkEmb t s I y ∈ (A.atlas t s).atlas.charts.reg _
  /-- Restriction of transition maps `psi_{IJ}`. -/
  transition_compat : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I J : Finset (cornerIndex E.toFlowCategoryDiagram A'.index t s))
    (y : (A'.atlas t s).atlas.charts.space J) (x : (A'.atlas t s).atlas.charts.space I),
    GA.Foot (A'.atlas t s).atlas.transitions I J y x →
      GA.Foot (A.atlas t s).atlas.transitions
        (I.image (fun a => ⟨a.1, indexEquiv a.1.1.triple a.2⟩))
        (J.image (fun a => ⟨a.1, indexEquiv a.1.1.triple a.2⟩))
        (shrinkEmb t s J y) (shrinkEmb t s I x)
  /-- Agreement on the base space `X_empty`. -/
  base_compat : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (x : CornerSpace E.toFlowCategoryDiagram t s),
    HEq (shrinkEmb t s ∅ ((A'.atlas t s).atlas.base x)) ((A.atlas t s).atlas.base x)
  /-- Compatibility with chart stratification levels. -/
  chartLevel_eq : ∀ (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A'.index t s))
    (y : (A'.atlas t s).atlas.charts.space I),
    ((A.atlas t s).chartLevel _ (shrinkEmb t s I y)).1 = ((A'.atlas t s).chartLevel I y).1

/-- Compatibility of coherent orientations `omega'` on a shrunk atlas `A'` with `omega` on `A`. -/
structure ShrinkingOrientationCompat {E : EquivariantFlowCategoryDiagram Z P H}
    {A' A : EquivariantCornerAtlas E} (shr : EquivariantAtlasShrinking A' A)
    (ω' : CornerAtlas.EquivariantCoherentOrientation E A')
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) where
  fiberIso : ∀ (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
    ↥((ω'.O t (FModule.Strata.top E.X t h)).fiber x) ≃ₗ[ℤ]
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x)
  omega_compat : ∀ (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
    fiberIso t h x (ω'.ω t h x) = ω.ω t h x
  /-- `fiberIso` is induced by the open embeddings of the shrunk thickenings, at every zero
  (boundary and corner points included). -/
  fiberIso_chart : ∀ (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h))
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A'.index t (FModule.Strata.top E.X t h)))
    (y : (A'.atlas t (FModule.Strata.top E.X t h)).atlas.Regular I)
    (foot : GA.Foot (A'.atlas t (FModule.Strata.top E.X t h)).atlas.transitions ∅ I y.val
      ((A'.atlas t (FModule.Strata.top E.X t h)).atlas.base x))
    (f : C((A'.atlas t (FModule.Strata.top E.X t h)).atlas.Regular I,
      (A.atlas t (FModule.Strata.top E.X t h)).atlas.Regular (I.image (fun a : cornerIndex E.toFlowCategoryDiagram A'.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, shr.indexEquiv a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h))))))
    (_ : Function.Injective f)
    (_ : ∀ y', (f y').val = shr.shrinkEmb t (FModule.Strata.top E.X t h) I y'.val)
    (foot₂ : GA.Foot (A.atlas t (FModule.Strata.top E.X t h)).atlas.transitions ∅
      (I.image (fun a : cornerIndex E.toFlowCategoryDiagram A'.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, shr.indexEquiv a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h)))) (f y).val ((A.atlas t (FModule.Strata.top E.X t h)).atlas.base x))
    (φ : C(GA.E (A'.atlas t (FModule.Strata.top E.X t h)).atlas.lab I,
      GA.E (A.atlas t (FModule.Strata.top E.X t h)).atlas.lab (I.image (fun a : cornerIndex E.toFlowCategoryDiagram A'.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, shr.indexEquiv a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h))))))
    (_ : ObsMatches (A'.atlas t (FModule.Strata.top E.X t h)).atlas.lab (A.atlas t (FModule.Strata.top E.X t h)).atlas.lab
      (fun a : cornerIndex E.toFlowCategoryDiagram A'.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, shr.indexEquiv a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h))) I φ)
    (v : ↥((ω'.O t (FModule.Strata.top E.X t h)).fiber x))
    (w : ↥(GA.ObsLine (A'.atlas t (FModule.Strata.top E.X t h)).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (A.atlas t (FModule.Strata.top E.X t h)).atlas.lab (I.image (fun a : cornerIndex E.toFlowCategoryDiagram A'.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, shr.indexEquiv a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h)))) ℤ)),
    PushesTo φ 0 0 (n := GA.dimE (A'.atlas t (FModule.Strata.top E.X t h)).atlas.lab I)
        (m := GA.dimE (A.atlas t (FModule.Strata.top E.X t h)).atlas.lab (I.image (fun a : cornerIndex E.toFlowCategoryDiagram A'.index t (FModule.Strata.top E.X t h) =>
        (⟨a.1, shr.indexEquiv a.1.1.triple a.2⟩ :
          cornerIndex E.toFlowCategoryDiagram A.index t (FModule.Strata.top E.X t h))))) w w' →
    GermPush f y
      (ω'.isOrientation t (FModule.Strata.top E.X t h) I x y foot v w)
      (ω.isOrientation t (FModule.Strata.top E.X t h) _ x (f y) foot₂
        (fiberIso t h x v) w')

/-- **Statement of Lemma 7.8.2** (pp. 72-73): shrinking the charts of an equivariant implicit
atlas `A` to `A'` preserves the descended diagram `H(X)` up to canonical isomorphism
`H0DiagramIso H_A H_{A'}` (unique up to `H0DiagramIso.Equiv` among isomorphisms compatible with
the natural resolution map `sMap : Z_tilde^{A'} -> Z_tilde^A`). -/
def Lemma782Statement {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase}
    {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A' A : EquivariantCornerAtlas E)
    (shr : EquivariantAtlasShrinking A' A)
    (ω' : CornerAtlas.EquivariantCoherentOrientation E A')
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (_hω : ShrinkingOrientationCompat shr ω' ω)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (F' : ResolutionFaceData E A' ω' R) (FA : ResolutionFaceData E A ω R)
    (π' : SemiMap (resolutionSemiBase F') X.toSemiBase)
    (πA : SemiMap (resolutionSemiBase FA) X.toSemiBase)
    (sMap : SemiMap (resolutionSemiBase F') (resolutionSemiBase FA))
    (S : Type uS1) [Ring S] (G : GradedRingStr S)
    (Htilde' : DgNerveDiagram.{uS1, _, uM1} (resolutionSemiBase F') S G)
    (HtildeA : DgNerveDiagram.{uS1, _, uM1} (resolutionSemiBase FA) S G)
    (H' : H0Diagram.{uS1, 0, uM1} X.toSemiBase S G)
    (HA : H0Diagram.{uS1, 0, uM1} X.toSemiBase S G)
    (c' : DescentComparison π' Htilde' H')
    (cA : DescentComparison πA HtildeA HA)
    (reg : ∀ (v : X.cell 0) (p : P.gen v),
      Set (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
    (orient : ∀ (v : X.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R) : Prop :=
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  (∀ v : X.cell 0,
    DegenerateSystemConditions E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v)
      R (reg v) (orient v)) →
  DegenerateEdgesTrivial H' →
  DegenerateEdgesTrivial HA →
  boundaryLifting π' → hornLifting π' →
  boundaryLifting πA → hornLifting πA →
  ∀ (hπ : ∀ {n : ℕ} (ρ : (resolutionSemiBase F').cell n), πA.app n (sMap.app n ρ) = π'.app n ρ),
  ∀ (compat : H0DiagramIso Htilde'.toH0Diagram (HtildeA.toH0Diagram.pullback sMap)),
  ∃ φ : H0DiagramIso HA H',
    (∀ v : (resolutionSemiBase F').cell 0,
      DgModule.ChainHomotopic
        ((φ.vertexIso (π'.app 0 v)).toFun.comp
          ((DgModule.ChainMap.cast (congrArg HA.obj (hπ v))).comp
            ((cA.vertexIso (sMap.app 0 v)).toFun.comp (compat.vertexIso v).toFun)))
        (c'.vertexIso v).toFun) ∧
    (∀ ψ : H0DiagramIso HA H',
      (∀ v : (resolutionSemiBase F').cell 0,
        DgModule.ChainHomotopic
          ((ψ.vertexIso (π'.app 0 v)).toFun.comp
            ((DgModule.ChainMap.cast (congrArg HA.obj (hπ v))).comp
              ((cA.vertexIso (sMap.app 0 v)).toFun.comp (compat.vertexIso v).toFun)))
          (c'.vertexIso v).toFun) →
      H0DiagramIso.Equiv φ ψ)

/-! ### Lemma 7.8.3: Universal coefficients / change of base ring `R -> R'` (p. 73) -/

/-- Coefficientwise base change `R[[T]] -> R'[[T]]` induced by a ring homomorphism
`phi : R ->+* R'`. -/
def novikovMapBaseChange {R R' T : Type*} [Semiring R] [Semiring R']
    (φ : R →+* R') (x : T → R) : T → R' :=
  fun t => φ (x t)

/-- Explicit base-change data witnessing `H_R ⊗_{R[[H]]} R'[[H]]` along a graded ring homomorphism
`Phi : S_R ->+* S_{R'}` induced by `phi : R ->+* R'`: a target diagram `H_bc` over `(S_{R'}, G_{R'})`
equipped with degree-0 `Phi`-semilinear chain maps from `H_R` compatible with edge maps up to
homotopy. -/
structure BaseChangeDiagramData {Y : SemiBase}
    {SR : Type uS1} [Ring SR] {GR : GradedRingStr SR}
    {SR' : Type uS2} [Ring SR'] {GR' : GradedRingStr SR'}
    (Φ : SR →+* SR')
    (HR : H0Diagram.{uS1, _, uM1} Y SR GR)
    (Hbc : H0Diagram.{uS2, _, uM2} Y SR' GR') where
  /-- `Phi` preserves the grading pieces of the Novikov rings. -/
  ring_homogeneous : ∀ {i : ℤ} {s : SR}, s ∈ GR.piece i → Φ s ∈ GR'.piece i
  /-- Base-change comparison map `H_R(v) -> H_bc(v)` at each vertex. -/
  vertexMap : ∀ v : Y.cell 0,
    (HR.obj v).toGradedModule.carrier →+ (Hbc.obj v).toGradedModule.carrier
  /-- `Phi`-semilinearity at each vertex. -/
  vertexMap_smul : ∀ (v : Y.cell 0) (s : SR) (x : (HR.obj v).toGradedModule.carrier),
    vertexMap v (s • x) = Φ s • vertexMap v x
  /-- Degree-0 homogeneity at each vertex. -/
  vertexMap_homogeneous : ∀ (v : Y.cell 0) {i : ℤ} {x : (HR.obj v).toGradedModule.carrier},
    x ∈ (HR.obj v).toGradedModule.piece i → vertexMap v x ∈ (Hbc.obj v).toGradedModule.piece i
  /-- Commutation with differentials at each vertex. -/
  vertexMap_diff : ∀ (v : Y.cell 0) (x : (HR.obj v).toGradedModule.carrier),
    vertexMap v ((HR.obj v).d.toLinearMap x) = (Hbc.obj v).d.toLinearMap (vertexMap v x)
  /-- Commutation with edge maps up to `Phi`-semilinear degree-`-1` chain homotopy. -/
  edge_compat : ∀ e : Y.cell 1,
    ∃ h : (HR.obj (Y.vertex e)).toGradedModule.carrier →+
        (Hbc.obj (Y.lastVertex e)).toGradedModule.carrier,
      (∀ (s : SR) (x : (HR.obj (Y.vertex e)).toGradedModule.carrier), h (s • x) = Φ s • h x) ∧
      (∀ {i : ℤ} {x : (HR.obj (Y.vertex e)).toGradedModule.carrier},
        x ∈ (HR.obj (Y.vertex e)).toGradedModule.piece i →
          h x ∈ (Hbc.obj (Y.lastVertex e)).toGradedModule.piece (i + -1)) ∧
      (∀ x : (HR.obj (Y.vertex e)).toGradedModule.carrier,
        vertexMap (Y.lastVertex e) ((HR.edge e).toHom.toLinearMap x) -
          (Hbc.edge e).toHom.toLinearMap (vertexMap (Y.vertex e) x) =
        (Hbc.obj (Y.lastVertex e)).d.toLinearMap (h x) +
          h ((HR.obj (Y.vertex e)).d.toLinearMap x))

/-- **Statement of Lemma 7.8.3 (Universal coefficients)** (p. 73): given a homomorphism of
commutative base rings `phi : R ->+* R'` and the induced graded homomorphism `Phi : S_R ->+* S_{R'}`
on Novikov rings `R[[H]] -> R'[[H]]`, let `H_R` and `H_{R'}` be descended diagrams for `(E, A, omega)`
over `R` and `R'`, and let `H_R_bc` represent the base change `H_R ⊗_{R[[H]]} R'[[H]]` along `Phi`
(matching the natural resolution base-change map `b : Z_tilde^R -> Z_tilde^{R'}`). Then there is a
canonical isomorphism `H0DiagramIso H_{R'} H_R_bc` in `H^0(Ch_{S_{R'}})` (unique up to
`H0DiagramIso.Equiv` among compatible isomorphisms). -/
def Lemma783Statement {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase}
    {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (R' : Type) [CommRing R']
    (φ : R →+* R') (Γ : GradedActionGroup H)
    (FR : ResolutionFaceData E A ω R) (FR' : ResolutionFaceData E A ω R')
    (πR : SemiMap (resolutionSemiBase FR) X.toSemiBase)
    (πR' : SemiMap (resolutionSemiBase FR') X.toSemiBase)
    (bMap : SemiMap (resolutionSemiBase FR) (resolutionSemiBase FR'))
    (SR : Type uS1) [Ring SR] (GR : GradedRingStr SR)
    (SR' : Type uS2) [Ring SR'] (GR' : GradedRingStr SR')
    (Φ : SR →+* SR')
    (HtildeR : DgNerveDiagram.{uS1, _, uM1} (resolutionSemiBase FR) SR GR)
    (HtildeR_bc : DgNerveDiagram.{uS2, _, uM2} (resolutionSemiBase FR) SR' GR')
    (HtildeR' : DgNerveDiagram.{uS2, _, uM2} (resolutionSemiBase FR') SR' GR')
    (HR : H0Diagram.{uS1, 0, uM1} X.toSemiBase SR GR)
    (HR' : H0Diagram.{uS2, 0, uM2} X.toSemiBase SR' GR')
    (HR_bc : H0Diagram.{uS2, 0, uM2} X.toSemiBase SR' GR')
    (_bcData : BaseChangeDiagramData Φ HR HR_bc)
    (cR' : DescentComparison πR' HtildeR' HR')
    (cBC : DescentComparison πR HtildeR_bc HR_bc)
    (reg : ∀ (v : X.cell 0) (p : P.gen v),
      Set (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
    (orientR : ∀ (v : X.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R) : Prop :=
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  (∀ v : X.cell 0,
    DegenerateSystemConditions E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v)
      R (reg v) (orientR v)) →
  (∀ v : X.cell 0,
    DegenerateSystemConditions E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v)
      R' (reg v) (fun p x => φ (orientR v p x))) →
  DegenerateEdgesTrivial HR' →
  DegenerateEdgesTrivial HR_bc →
  boundaryLifting πR → hornLifting πR →
  boundaryLifting πR' → hornLifting πR' →
  ∀ (hπ : ∀ {n : ℕ} (ρ : (resolutionSemiBase FR).cell n), πR'.app n (bMap.app n ρ) = πR.app n ρ),
  Nonempty (BaseChangeDiagramData Φ HtildeR.toH0Diagram HtildeR_bc.toH0Diagram) →
  ∀ (compat : H0DiagramIso HtildeR_bc.toH0Diagram (HtildeR'.toH0Diagram.pullback bMap)),
  ∃ ψ : H0DiagramIso HR' HR_bc,
    (∀ v : (resolutionSemiBase FR).cell 0,
      DgModule.ChainHomotopic
        ((ψ.vertexIso (πR.app 0 v)).toFun.comp
          ((DgModule.ChainMap.cast (congrArg HR'.obj (hπ v))).comp
            ((cR'.vertexIso (bMap.app 0 v)).toFun.comp (compat.vertexIso v).toFun)))
        (cBC.vertexIso v).toFun) ∧
    (∀ ψ' : H0DiagramIso HR' HR_bc,
      (∀ v : (resolutionSemiBase FR).cell 0,
        DgModule.ChainHomotopic
          ((ψ'.vertexIso (πR.app 0 v)).toFun.comp
            ((DgModule.ChainMap.cast (congrArg HR'.obj (hπ v))).comp
              ((cR'.vertexIso (bMap.app 0 v)).toFun.comp (compat.vertexIso v).toFun)))
          (cBC.vertexIso v).toFun) →
      H0DiagramIso.Equiv ψ ψ')

end Invariance

end ImplicitAtlas.Full.FA
end

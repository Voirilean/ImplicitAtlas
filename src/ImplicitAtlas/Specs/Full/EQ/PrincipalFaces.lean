import Mathlib
import ImplicitAtlas.Specs.Full.EQ.BorelDress
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.PrincipalFaces.ProdAction

/-!
# S¹-MF-sets, their chains and the forgetful, mixed and diagonal products
(Pardon, arXiv:1309.2370v6, §8.7.2, Definitions 8.7.8–8.7.9, formulas (8.7.6)–(8.7.11),
Lemma 8.7.10, pp. 84–86)

An S¹-MF-set `Y` is an MF-set `{M_i}` (modelled by `FaceIndex`/`MFSet` of `ManifoldFaces`),
together with a principal `S¹`-bundle `(ES¹)_Y → (BS¹)_Y` with `(BS¹)_Y` an increasing union of
compact polyhedra (`PLBundle`, `PolyExhaustion`), and for every `i` a pullback square of PL maps
(8.7.6)

```
M_i --c_i--> (ES¹)_Y
 |q_i            |
 v               v
N_i --g_i--> (BS¹)_Y
```
with `N_i` a PL manifold with cells whose stratification is pulled back to `M_i`
(`CircleStructure`, `CircleStructure.Valid`), compatibly with the face identifications.

* `principalPullback`, `principalGenerator`: the pullback `N ×_B E` and the generators (8.7.7);
* `cChain`, `cDiff`, `cHomology`: the complex `C^{S¹,Y}_•(X)` (generators in degree `dim N_i`);
* `forgetMap`: the natural map (8.7.8) to `C^{Y}_{•+1}(X)` remembering `M_i` (the other forgetful
  functor, remembering `N_i`, is `CircleStructure.Nface`);
* `mixMap`, `diagMap`: the products (8.7.9), (8.7.10), with the degrees `p + q` and
  `diagonalProductDegree p q = p + q + 1`;
* `CircleMFSet.IsSaturated` (Definition 8.7.9): `(ES¹)_Y` contractible and every pullback diagram
  whose positive-codimension faces are strictly filled by members is isomorphic to a member.  Only
  here do contractibility and the fillings of all faces of positive codimension appear;
* `CircleSaturatedComparison` (Lemma 8.7.10): a *statement*, never assumed.

Nothing is assumed about `I`; `X` is an arbitrary `S¹`-space.
-/

open Set Filter Topology
open scoped TensorProduct DirectSum

noncomputable section
namespace ImplicitAtlas.Full.EQ

/-! ## The pullback square (8.7.6) and the generators (8.7.7) -/

/-- The fibre product `N ×_B E` of `g : N → B` and `p : E → B`; its points are the pairs
`(n, e)` with `g n = p e` (the pullback square (8.7.6)). -/
abbrev principalPullback {N E B : Type} (p : E → B) (g : N → B) : Type :=
  {z : N × E // g z.1 = p z.2}

/-- A generator (8.7.7): an `S¹`-equivariant map `f : M → X × E` (diagonal action on the
target) whose second component is the given map `c : M → E` of (8.7.6) (so the outer square
coincides with (8.7.6)); the lower square is the induced map of the orbit spaces. -/
def principalGenerator {M X E : Type} [TopologicalSpace M] [TopologicalSpace X]
    [TopologicalSpace E] (m : Rotation M) (a : Rotation X) (b : Rotation E) (c : M → E)
    (f : M → X × E) : Prop :=
  Continuous f ∧ (∀ z, (f z).2 = c z) ∧
    ∀ t z, f (m.act t z) = (a.act t (f z).1, b.act t (f z).2)

/-- Degree of the product (8.7.10) of two equivariant generators for the diagonal action:
`dim (M × M')/S¹ = dim N + dim N' + 1`. -/
def diagonalProductDegree (p q : ℤ) : ℤ := p + q + 1

/-- Degree of the mixed product (8.7.9): `dim (M × N') = dim M + dim N'`. -/
def mixedProductDegree (p q : ℤ) : ℤ := p + q

/-- Degree shift of the forgetful map (8.7.8): `dim M_i = dim N_i + 1`. -/
def forgetDegree (p : ℤ) : ℤ := p + 1

/-! ## PL structures on the bundle -/

/-- An increasing union of compact polyhedra (Pardon Def. 8.7.8): pieces `B_n ⊆ B`, each with
an embedding into a Euclidean space. -/
structure PolyExhaustion (B : Type) where
  amb : ℕ → ℕ
  piece : ℕ → Set B
  emb : (n : ℕ) → piece n → Euc (amb n)

namespace PolyExhaustion

variable {B : Type} (P : PolyExhaustion B)

/-- The pieces form an increasing exhaustion by compact polyhedra, each embedded, with PL
inclusions `B_n ⊆ B_{n+1}`. -/
def Valid : Prop :=
  ∃ hmono : Monotone P.piece,
    (⋃ n, P.piece n) = univ ∧ (∀ n, Function.Injective (P.emb n)) ∧
    (∀ n, IsCompactPolyhedron (range (P.emb n))) ∧
    ∀ n, IsPLMap (P.emb n) (fun x => P.emb (n + 1) ⟨x.1, hmono (Nat.le_succ n) x.2⟩)

/-- The topology of `B` is the colimit topology of the pieces. -/
def IsColimitTopology [TopologicalSpace B] : Prop :=
  ∀ U : Set B, IsOpen U ↔
    ∀ n, IsOpen[TopologicalSpace.induced (P.emb n) inferInstance]
      ((Subtype.val : P.piece n → B) ⁻¹' U)

/-- A map `f : X → B` from a space embedded in `Euc a` is PL: it lands in one piece, where it
is piecewise affine. -/
def IsPLInto {X : Type} {a : ℕ} (e : X → Euc a) (f : X → B) : Prop :=
  ∃ n, ∃ h : ∀ x, f x ∈ P.piece n, IsPLMap e (fun x => P.emb n ⟨f x, h x⟩)

end PolyExhaustion

/-- The product of two exhaustions (pieces `B_n × B'_n`). -/
def PolyExhaustion.prod {B B' : Type} (P : PolyExhaustion B) (P' : PolyExhaustion B') :
    PolyExhaustion (B × B') where
  amb n := P.amb n + P'.amb n
  piece n := P.piece n ×ˢ P'.piece n
  emb n x := Fin.append (P.emb n ⟨x.1.1, x.2.1⟩) (P'.emb n ⟨x.1.2, x.2.2⟩)

/-- A point of the standard PL structure on `S¹`: the perimeter parametrisation of the boundary
of the square `[-1,1]²`; the group operations of `S¹` are piecewise affine for it. -/
def perimeterPoint (u : ℝ) : Euc 2 :=
  let s := Int.fract u
  if s < 1 / 4 then ![1, 8 * s - 1]
  else if s < 1 / 2 then ![1 - 8 * (s - 1 / 4), 1]
  else if s < 3 / 4 then ![-1, 1 - 8 * (s - 1 / 2)]
  else ![-1 + 8 * (s - 3 / 4), -1]

/-- The embedding `S¹ → Euc 2` defining the standard PL structure on `S¹`. -/
def circlePerimeter (t : Circle) : Euc 2 := perimeterPoint (Complex.arg (t : ℂ) / (2 * Real.pi))

/-- The data of the principal bundle `(ES¹)_Y → (BS¹)_Y` of an S¹-MF-set, with the exhaustions
by compact polyhedra of the base and of the total space. -/
structure PLBundle where
  E : Type
  B : Type
  [topE : TopologicalSpace E]
  [topB : TopologicalSpace B]
  rot : Rotation E
  proj : E → B
  Eexh : PolyExhaustion E
  Bexh : PolyExhaustion B

attribute [instance] PLBundle.topE PLBundle.topB

/-- Definition 8.7.8: `(BS¹)_Y` and `(ES¹)_Y` are increasing unions of compact polyhedra with
the colimit topologies, `proj` is a principal `S¹`-bundle which is PL, with `(ES¹)_n` the preimage
of `(BS¹)_n`, and the action of `S¹` (with its standard PL structure) is PL.  Contractibility of
`(ES¹)_Y` is *not* required (only for saturation). -/
def PLBundle.Valid (P : PLBundle) : Prop :=
  P.Eexh.Valid ∧ P.Bexh.Valid ∧ P.Eexh.IsColimitTopology ∧ P.Bexh.IsColimitTopology ∧
  IsPrincipalBundle P.rot P.proj ∧
  ∃ hpiece : ∀ n, P.Eexh.piece n = P.proj ⁻¹' P.Bexh.piece n,
    (∀ n, IsPLMap (P.Eexh.emb n)
      (fun x => P.Bexh.emb n ⟨P.proj x.1, (Set.ext_iff.mp (hpiece n) x.1).mp x.2⟩)) ∧
    ∀ n, ∃ hinv : ∀ t (x : P.E), x ∈ P.Eexh.piece n → P.rot.act t x ∈ P.Eexh.piece n,
      IsPLMap (fun p : Circle × P.Eexh.piece n =>
          (Fin.append (circlePerimeter p.1) (P.Eexh.emb n p.2) : Euc (2 + P.Eexh.amb n)))
        (fun p => P.Eexh.emb n ⟨P.rot.act p.1 p.2.1, hinv p.1 p.2.1 p.2.2⟩)

/-- The diagonal product bundle `(ES¹)_Y × (ES¹)_{Y'} → ((ES¹)_Y × (ES¹)_{Y'})/S¹`; the
exhaustion of the quotient base `Bexh` is the (non-canonical) PL structure of the quotient. -/
def PLBundle.diag (P P' : PLBundle) (Bexh : PolyExhaustion (BorelSpace P.rot P'.rot)) :
    PLBundle where
  E := P.E × P'.E
  B := BorelSpace P.rot P'.rot
  rot := P.rot.prod P'.rot
  proj := borelProjection P.rot P'.rot
  Eexh := P.Eexh.prod P'.Eexh
  Bexh := Bexh

/-! ## The structure of an S¹-MF-set over an MF-set -/

section Structure

variable {I : Type}

/-- The raw data of an S¹-MF-set over the MF-set `M = {M_i}` and the bundle `P`: the PL
manifolds with cells `N_i`, their face inclusions, the identification `σ` of the strata of `M_i`
with those of `N_i` (the stratification of `M_i` is pulled back from `N_i`), the circle action
`rotM` on `M_i`, and the maps of the diagram (8.7.6). -/
structure CircleStructure (M : FaceIndex I) (P : PLBundle) where
  Nobj : I → PLCellsData
  Nincl : (i : I) → (s : (M.obj i).S) → (Nobj (M.child i s)).space → (Nobj i).space
  σ : (i : I) → (M.obj i).S ≃o (Nobj i).S
  rotM : (i : I) → Rotation (M.obj i).space
  c : (i : I) → (M.obj i).space → P.E
  q : (i : I) → (M.obj i).space → (Nobj i).space
  g : (i : I) → (Nobj i).space → P.B

variable {M : FaceIndex I} {P : PLBundle}

/-- The other forgetful functor: the members `N_i` with the faces of `N_i`. -/
def CircleStructure.Nface (S : CircleStructure M P) : FaceIndex I where
  obj := S.Nobj
  child := fun i t => M.child i ((S.σ i).symm t)
  incl := fun i t => S.Nincl i ((S.σ i).symm t)
  parentFace := fun i t u =>
    S.σ i (M.parentFace i ((S.σ i).symm t) ((S.σ (M.child i ((S.σ i).symm t))).symm u))

/-- The circle action on `M_i` as a plain function. -/
def CircleStructure.act (S : CircleStructure M P) (i : I) :
    Circle → (M.obj i).space → (M.obj i).space := (S.rotM i).act

/-- `f : M_i → X × (ES¹)_Y` is a generator (8.7.7) over `c_i` for the action `a` on `X`. -/
def CircleStructure.IsGenerator (S : CircleStructure M P) {X : Type} [TopologicalSpace X]
    (a : Rotation X) (i : I) (f : (M.obj i).space → X × P.E) : Prop :=
  principalGenerator (S.rotM i) a P.rot (S.c i) f

/-- Pardon Def. 8.7.8, (8.7.6): `N_i` is a PL manifold with cells (the faces of the `N_i` form an
MF-set), the maps `c_i`, `g_i`, `q_i` are PL, the square is a pullback (`(q_i, c_i)` is a
homeomorphism onto `N_i ×_{BS¹} ES¹`), the circle acts on `M_i` equivariantly for `c_i` and
fibrewise for `q_i`, the stratification of `M_i` is pulled back from `N_i` (with
`dim M_i^{≤s} = dim N_i^{≤σ s} + 1`), and everything is compatible with the face identifications. -/
def CircleStructure.Valid (S : CircleStructure M P) : Prop :=
  S.Nface.Valid ∧ strictFaces S.Nface ∧
  (∀ i, P.Eexh.IsPLInto (M.obj i).emb (S.c i) ∧ P.Bexh.IsPLInto (S.Nobj i).emb (S.g i) ∧
    IsPLMap (M.obj i).emb (fun x => (S.Nobj i).emb (S.q i x))) ∧
  (∀ i, ∃ h : ∀ x, S.g i (S.q i x) = P.proj (S.c i x),
    IsHomeomorph (fun x => (⟨(S.q i x, S.c i x), h x⟩ : principalPullback P.proj (S.g i)))) ∧
  (∀ i x, (S.Nobj i).strat (S.q i x) = S.σ i ((M.obj i).strat x)) ∧
  (∀ i s, (M.obj i).dim s = (S.Nobj i).dim (S.σ i s) + 1) ∧
  (∀ i t x, S.c i ((S.rotM i).act t x) = P.rot.act t (S.c i x)) ∧
  (∀ i t x, S.q i ((S.rotM i).act t x) = S.q i x) ∧
  (∀ i s t x, M.incl i s ((S.rotM (M.child i s)).act t x) = (S.rotM i).act t (M.incl i s x)) ∧
  (∀ i s x, S.c i (M.incl i s x) = S.c (M.child i s) x) ∧
  (∀ i s x, S.q i (M.incl i s x) = S.Nincl i s (S.q (M.child i s) x))

end Structure

/-- An S¹-MF-set (Pardon Def. 8.7.8): an MF-set, a PL principal bundle, and the diagram
(8.7.6) for every member. -/
structure CircleMFSet (I : Type) where
  M : MFSet I
  P : PLBundle
  S : CircleStructure M.toFaceIndex P
  validP : P.Valid
  valid : S.Valid

/-- The forgetful functor to MF-sets remembering `M_i`. -/
def CircleMFSet.forget {I : Type} (Y : CircleMFSet I) : MFSet I := Y.M

/-! ## Orientations: the bundle `M_i → N_i` -/

/-- `θ` is a local angle on `U` for the circle action `m`: it increases by `s` along the
action by `exp(2πi s)` (for `|s| < 1/2`) as long as one stays in `U`. -/
def IsLocalAngle {X : Type} [TopologicalSpace X] (m : Rotation X) (U : Set X) (θ : X → ℝ) :
    Prop :=
  ∀ x ∈ U, ∀ s : ℝ, |s| < 1 / 2 → m.act (Circle.exp (2 * Real.pi * s)) x ∈ U →
    θ (m.act (Circle.exp (2 * Real.pi * s)) x) = θ x + s

/-- `εM` is the orientation of the total space `M` of the circle bundle `q : M → N` induced by
the orientation `εN` of the base: in a chart of `N` followed by a local angle of the circle (base
coordinates first, then the fibre coordinate, the circle being oriented by increasing angle), the
signs differ by the sign of the determinant of the transition.  (The other convention, fibre
first, changes (8.7.8) by `(-1)^{dim N}`.) -/
def IsBundleOrientation (Mc Nc : PLCellsData) (m : Rotation Mc.space) (q : Mc.space → Nc.space)
    (εN : Orientation Nc.carrier) (εM : Orientation Mc.carrier) : Prop :=
  ∀ (cN : BallChart Nc.carrier) (cM : BallChart Mc.carrier) (h : cM.k = cN.k + 1)
    (z : Mc.space) (U : Set Mc.space) (θ : Mc.space → ℝ) (g : Euc cM.k →ₗ[ℝ] Euc cM.k),
    z ∈ U → U ∈ 𝓝 z → IsLocalAngle m U θ →
    (∀ x ∈ U, Nc.emb (q x) ∈ cN.dom ∧ Mc.emb x ∈ cM.dom) →
    IsLinearGerm g (fun x => cM.map (Mc.emb x))
      (fun x => castVec h.symm (Fin.snoc (α := fun _ => ℝ) (cN.map (Nc.emb (q x))) (θ x))) U z →
    εM.sign cM = εN.sign cN * signOf (LinearMap.det g)

/-! ## The chain complex `C^{S¹,Y}_•(X)` -/

section Chains

variable {I : Type} {M : FaceIndex I} {P : PLBundle} (S : CircleStructure M P)
  (X : Type) [TopologicalSpace X] (a : Rotation X)

/-- The generators of degree `n` (8.7.7): a member `i` with an equivariant diagram
`f : M_i → X × (ES¹)_Y` over `c_i`; the degree is `dim N_i`. -/
def CGen (n : ℕ) : Type :=
  {p : (i : I) × ((M.obj i).space → X × P.E) //
    principalGenerator (S.rotM p.1) a P.rot (S.c p.1) p.2 ∧ (S.Nobj p.1).topDim = n}

/-- The orientation module of `N_i` carried by each generator. -/
abbrev COr (i : I) : Type := OrMod (S.Nobj i).carrier

/-- The group of chains of degree `n`. -/
abbrev cChain (n : ℕ) : Type := DirectSum (CGen S X a n) (fun p => COr S p.1.1)

open Classical in
/-- The orientation map along the face `s`. -/
def cFaceOr (i : I) (s : (M.obj i).S) : COr S i →ₗ[ℤ] COr S (M.child i s) :=
  specLinearMap (IsFaceOrientation (S.Nincl i s))

open Classical in
/-- The boundary of a generator: the sum over the faces `s` of codimension one, restricting the
diagram and the orientation (differential "the obvious sum over all codimension one faces"). -/
def cDiffGen (n : ℕ) (p : CGen S X a (n + 1)) : COr S p.1.1 →ₗ[ℤ] cChain S X a n :=
  ∑ᶠ s : (M.obj p.1.1).S,
    if h : principalGenerator (S.rotM (M.child p.1.1 s)) a P.rot (S.c (M.child p.1.1 s))
        (p.1.2 ∘ M.incl p.1.1 s) ∧
        (S.Nobj (M.child p.1.1 s)).topDim + 1 = (S.Nobj p.1.1).topDim then
      (DirectSum.lof ℤ (CGen S X a n) (fun r => COr S r.1.1)
        ⟨⟨M.child p.1.1 s, p.1.2 ∘ M.incl p.1.1 s⟩, by
          refine ⟨h.1, ?_⟩
          have h1 := h.2
          have h2 := p.2.2
          change (S.Nobj (M.child p.1.1 s)).topDim = n
          omega⟩) ∘ₗ cFaceOr S p.1.1 s
    else 0

open Classical in
/-- The differential of `C^{S¹,Y}_•(X)`. -/
def cDiff (n : ℕ) : cChain S X a (n + 1) →ₗ[ℤ] cChain S X a n :=
  DirectSum.toModule ℤ (CGen S X a (n + 1)) (cChain S X a n) (fun p => cDiffGen S X a n p)

/-- Cycles of degree `n` (everything in degree zero). -/
def cCycles : (n : ℕ) → Submodule ℤ (cChain S X a n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (cDiff S X a n)

/-- Boundaries of degree `n`. -/
def cBoundaries (n : ℕ) : Submodule ℤ (cChain S X a n) := LinearMap.range (cDiff S X a n)

/-- The homology `H^{S¹,Y}_n(X)`. -/
abbrev cHomology (n : ℕ) : Type :=
  (cCycles S X a n) ⧸ (cBoundaries S X a n).comap (cCycles S X a n).subtype

open Classical in
/-- The forgetful map (8.7.8) on a generator: remember `M_i` and the map `M_i → X`; the
orientation of `N_i` induces that of `M_i` (`IsBundleOrientation`); degree `dim N_i + 1`. -/
def forgetGen (n : ℕ) (p : CGen S X a n) : COr S p.1.1 →ₗ[ℤ] mfChain M X (n + 1) :=
  if h : Continuous (Prod.fst ∘ p.1.2) ∧ (M.obj p.1.1).topDim = n + 1 then
    (DirectSum.lof ℤ (MFGen M X (n + 1)) (fun r => MFOr M r.1.1)
      ⟨⟨p.1.1, ⟨Prod.fst ∘ p.1.2, h.1⟩⟩, h.2⟩) ∘ₗ
      specLinearMap (IsBundleOrientation (M.obj p.1.1) (S.Nobj p.1.1) (S.rotM p.1.1)
        (S.q p.1.1))
  else 0

open Classical in
/-- The natural map (8.7.8) `C^{S¹,Y}_n(X) → C^{Y}_{n+1}(X)`. -/
def forgetMap (n : ℕ) : cChain S X a n →ₗ[ℤ] mfChain M X (n + 1) :=
  DirectSum.toModule ℤ (CGen S X a n) (mfChain M X (n + 1)) (fun p => forgetGen S X a n p)

end Chains


/-! ## The mixed product (8.7.9) and the diagonal product (8.7.10) -/

section Products

variable {I I' : Type}

/-- The S¹-MF-structure of the mixed product of an MF-set `Y` and an S¹-MF-set: the members
`M_i × M'_j` with `S¹` acting trivially on `M_i`, hence `N_{(i,j)} = M_i × N'_j` (Pardon, after
Def. 8.7.8: "it also makes sense to take the product of an S¹-MF-set and an MF-set"). -/
def mixStructure (Y : FaceIndex I) {M' : FaceIndex I'} {P : PLBundle}
    (S : CircleStructure M' P) : CircleStructure (Y.prod M') P where
  Nobj p := (Y.obj p.1).prod (S.Nobj p.2)
  Nincl p s x := (Y.incl p.1 s.1 x.1, S.Nincl p.2 s.2 x.2)
  σ p :=
    { toEquiv := Equiv.prodCongr (Equiv.refl _) (S.σ p.2).toEquiv
      map_rel_iff' := by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩
        change (a1, (S.σ p.2) a2) ≤ (b1, (S.σ p.2) b2) ↔ (a1, a2) ≤ (b1, b2)
        simp only [Prod.mk_le_mk]
        exact and_congr Iff.rfl (S.σ p.2).le_iff_le }
  rotM p := prodTrivialLeftRotation (Y.obj p.1) (M'.obj p.2) (S.rotM p.2)
  c p x := S.c p.2 x.2
  q p x := (x.1, S.q p.2 x.2)
  g p y := S.g p.2 y.2

variable {M' : FaceIndex I'} {P : PLBundle} (Y : FaceIndex I) (S : CircleStructure M' P)
  (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (a' : Rotation X')

open Classical in
/-- (8.7.9) on generators: `(M_i → X) ⊗ (M'_j → X' × ES¹) ↦ (M_i × M'_j → (X × X') × ES¹)`, the
orientation of `N_{(i,j)} = M_i × N'_j` being the product orientation; degree `p + q`. -/
def mixGen (p q : ℕ) (u : MFGen Y X p) (v : CGen S X' a' q) :
    MFOr Y u.1.1 ⊗[ℤ] COr S v.1.1 →ₗ[ℤ]
      cChain (mixStructure Y S) (X × X') ((Rotation.trivial X).prod a') (p + q) :=
  if h : (mixStructure Y S).IsGenerator ((Rotation.trivial X).prod a') (u.1.1, v.1.1)
      (fun z => ((u.1.2 z.1, (v.1.2 z.2).1), (v.1.2 z.2).2)) then
    (DirectSum.lof ℤ (CGen (mixStructure Y S) (X × X') ((Rotation.trivial X).prod a') (p + q))
      (fun r => COr (mixStructure Y S) r.1.1)
      ⟨⟨(u.1.1, v.1.1), fun z => ((u.1.2 z.1, (v.1.2 z.2).1), (v.1.2 z.2).2)⟩, h, by
        change (Y.obj u.1.1).topDim + (S.Nobj v.1.1).topDim = p + q
        rw [u.2, v.2.2]⟩) ∘ₗ
      specTensorMap (IsProductOrientation (M := Y.obj u.1.1) (M' := S.Nobj v.1.1))
  else 0

open Classical in
/-- The natural map (8.7.9) `C^Y_p(X) ⊗ C^{S¹,Y'}_q(X') → C^{S¹,Y×Y'}_{p+q}(X × X')`. -/
def mixMap (p q : ℕ) :
    mfChain Y X p ⊗[ℤ] cChain S X' a' q →ₗ[ℤ]
      cChain (mixStructure Y S) (X × X') ((Rotation.trivial X).prod a') (p + q) :=
  (DirectSum.toModule ℤ (MFGen Y X p × CGen S X' a' q)
    (cChain (mixStructure Y S) (X × X') ((Rotation.trivial X).prod a') (p + q))
    (fun uv => mixGen Y S X X' a' p q uv.1 uv.2)) ∘ₗ
    (TensorProduct.directSum ℤ ℤ (fun u : MFGen Y X p => MFOr Y u.1.1)
      (fun v : CGen S X' a' q => COr S v.1.1)).toLinearMap

end Products

section Diagonal

variable {I I' : Type} {M : FaceIndex I} {M' : FaceIndex I'} {P P' : PLBundle}
  (S : CircleStructure M P) (S' : CircleStructure M' P')
  (Bexh : PolyExhaustion (BorelSpace P.rot P'.rot))
  (Z : CircleStructure (M.prod M') (P.diag P' Bexh))

/-- `Z` is the diagonal product of `S` and `S'` (Pardon, after Def. 8.7.8): the members are
`M_i × M'_j` with the diagonal circle action, over the bundle `(ES¹)_Y × (ES¹)_{Y'}` with the
diagonal action, the map to it being the product of the maps `c_i` and `c'_j`.  The quotient
`N_{(i,j)} = (M_i × M'_j)/S¹` and its PL structure are part of `Z`. -/
def CircleStructure.IsDiagonalProduct : Prop :=
  (∀ i j t x, Z.act (i, j) t x = (S.act i t x.1, S'.act j t x.2)) ∧
  (∀ i j x, Z.c (i, j) x = (S.c i x.1, S'.c j x.2))

/-- The orientation of `N_{(i,j)} = (M_i × M'_j)/S¹` determined by those of `N_i` and `N'_j`:
orient `M_i` and `M'_j` by the bundle convention, take the product orientation, and let it
induce the orientation of the quotient by the bundle convention. -/
def IsDiagonalOrientation (i : I) (j : I') (εN : Orientation (S.Nobj i).carrier)
    (εN' : Orientation (S'.Nobj j).carrier) (εZ : Orientation (Z.Nobj (i, j)).carrier) : Prop :=
  ∃ (εM : Orientation (M.obj i).carrier) (εM' : Orientation (M'.obj j).carrier)
    (εMM : Orientation ((M.obj i).prod (M'.obj j)).carrier),
    IsBundleOrientation (M.obj i) (S.Nobj i) (S.rotM i) (S.q i) εN εM ∧
    IsBundleOrientation (M'.obj j) (S'.Nobj j) (S'.rotM j) (S'.q j) εN' εM' ∧
    IsProductOrientation εM εM' εMM ∧
    IsBundleOrientation ((M.obj i).prod (M'.obj j)) (Z.Nobj (i, j)) (Z.rotM (i, j))
      (Z.q (i, j)) εZ εMM

variable (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (a : Rotation X)
  (a' : Rotation X')

open Classical in
/-- (8.7.10) on generators: two equivariant generators give the generator
`M_i × M'_j → (X × X') × ((ES¹)_Y × (ES¹)_{Y'})` for the diagonal action; its degree is
`dim N_{(i,j)} = p + q + 1` (`diagonalProductDegree`). -/
def diagGen (p q : ℕ) (u : CGen S X a p) (v : CGen S' X' a' q) :
    COr S u.1.1 ⊗[ℤ] COr S' v.1.1 →ₗ[ℤ]
      cChain Z (X × X') (a.prod a') (p + q + 1) :=
  if h : Z.IsGenerator (a.prod a') (u.1.1, v.1.1)
      (fun z => (((u.1.2 z.1).1, (v.1.2 z.2).1), ((u.1.2 z.1).2, (v.1.2 z.2).2))) ∧
      (Z.Nobj (u.1.1, v.1.1)).topDim = p + q + 1 then
    (DirectSum.lof ℤ (CGen Z (X × X') (a.prod a') (p + q + 1)) (fun r => COr Z r.1.1)
      ⟨⟨(u.1.1, v.1.1),
        fun z => (((u.1.2 z.1).1, (v.1.2 z.2).1), ((u.1.2 z.1).2, (v.1.2 z.2).2))⟩, h⟩) ∘ₗ
      specTensorMap (IsDiagonalOrientation S S' Bexh Z u.1.1 v.1.1)
  else 0

open Classical in
/-- The natural map (8.7.10)
`C^{S¹,Y}_p(X) ⊗ C^{S¹,Y'}_q(X') → C^{S¹,Y×Y'}_{p+q+1}(X × X')`. -/
def diagMap (p q : ℕ) :
    cChain S X a p ⊗[ℤ] cChain S' X' a' q →ₗ[ℤ] cChain Z (X × X') (a.prod a') (p + q + 1) :=
  (DirectSum.toModule ℤ (CGen S X a p × CGen S' X' a' q)
    (cChain Z (X × X') (a.prod a') (p + q + 1))
    (fun uv => diagGen S S' Bexh Z X X' a a' p q uv.1 uv.2)) ∘ₗ
    (TensorProduct.directSum ℤ ℤ (fun u : CGen S X a p => COr S u.1.1)
      (fun v : CGen S' X' a' q => COr S' v.1.1)).toLinearMap

end Diagonal

/-! ## Morphisms of S¹-MF-sets over a fixed bundle -/

section Morphisms

variable {I I' : Type} {M : FaceIndex I} {M' : FaceIndex I'} {P : PLBundle}
  (S : CircleStructure M P) (S' : CircleStructure M' P)

/-- Raw data of a morphism of S¹-MF-sets over the same bundle `(ES¹)_Y → (BS¹)_Y` (as in the
proof of Lemma 8.7.10): a morphism of the underlying MF-sets and the induced bijections of the
members `N_i`. -/
structure CircleHom where
  toM : M.Hom M'
  cellMapN : (i : I) → (S.Nobj i).space ≃ (S'.Nobj (toM.toFun i)).space

/-- A morphism is valid when `toM` is, the induced maps of the `N_i` are isomorphisms of
stratified PL spaces compatible with the strata of `M_i`, and the maps commute with `c`, `q` and
the circle actions. -/
def CircleHom.Valid (φ : CircleHom S S') : Prop :=
  φ.toM.Valid ∧
  (∀ i, IsCellsIso (S.Nobj i) (S'.Nobj (φ.toM.toFun i)) (φ.cellMapN i)
    ((S.σ i).symm.trans ((φ.toM.stratMap i).trans (S'.σ (φ.toM.toFun i))))) ∧
  (∀ i x, S'.c (φ.toM.toFun i) (φ.toM.cellMap i x) = S.c i x) ∧
  (∀ i x, S'.q (φ.toM.toFun i) (φ.toM.cellMap i x) = φ.cellMapN i (S.q i x)) ∧
  (∀ i t x, φ.toM.cellMap i ((S.rotM i).act t x) =
    (S'.rotM (φ.toM.toFun i)).act t (φ.toM.cellMap i x))

variable (X : Type) [TopologicalSpace X] (a : Rotation X)

open Classical in
/-- The image of a generator under a morphism. -/
def cPushGen (φ : CircleHom S S') (n : ℕ) (p : CGen S X a n) :
    COr S p.1.1 →ₗ[ℤ] cChain S' X a n :=
  if h : principalGenerator (S'.rotM (φ.toM.toFun p.1.1)) a P.rot
      (S'.c (φ.toM.toFun p.1.1)) (p.1.2 ∘ (φ.toM.cellMap p.1.1).symm) ∧
      (S'.Nobj (φ.toM.toFun p.1.1)).topDim = n then
    (DirectSum.lof ℤ (CGen S' X a n) (fun r => COr S' r.1.1)
      ⟨⟨φ.toM.toFun p.1.1, p.1.2 ∘ (φ.toM.cellMap p.1.1).symm⟩, h⟩) ∘ₗ
      specLinearMap (IsTransportedOrientation (φ.cellMapN p.1.1))
  else 0

open Classical in
/-- The map on chains induced by a morphism. -/
def cPush (φ : CircleHom S S') (n : ℕ) : cChain S X a n →ₗ[ℤ] cChain S' X a n :=
  DirectSum.toModule ℤ (CGen S X a n) (cChain S' X a n) (fun p => cPushGen S S' X a φ n p)

/-- `β` is the map on homology induced by `φ`. -/
def IsInducedCircleHomologyMap (φ : CircleHom S S') (n : ℕ)
    (β : cHomology S X a n →ₗ[ℤ] cHomology S' X a n) : Prop :=
  ∃ hc : ∀ z ∈ cCycles S X a n, cPush S S' X a φ n z ∈ cCycles S' X a n,
    ∀ z : cCycles S X a n,
      β (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨cPush S S' X a φ n z, hc z z.2⟩

end Morphisms

/-! ## Saturation (Definition 8.7.9) and the simplex model -/

/-- Pardon Def. 8.7.9: an S¹-MF-set is saturated if `(ES¹)_Y` is contractible and every pullback
diagram (8.7.11), given by a PL manifold with cells `N` with a PL map to `(BS¹)_Y`, together with
strictly transitive identifications of the faces of positive codimension with members of `Y`
(compatible with the maps to `(BS¹)_Y`), is isomorphic to a member `i ∈ Y` by an isomorphism
respecting these identifications.  (`M` is the pullback of `(ES¹)_Y` along `N → (BS¹)_Y`; the
pullback square is determined by `N` and the map.) -/
def CircleMFSet.IsSaturated {I : Type} (Y : CircleMFSet I) : Prop :=
  ContractibleSpace Y.P.E ∧
  ∀ (N : PLCellsData) (F : BoundaryFilling Y.S.Nface N) (gN : N.space → Y.P.B),
    N.IsPLCells → F.Valid → F.Strict → Y.P.Bexh.IsPLInto N.emb gN →
    (∀ (s : N.S) (h : N.dim s < N.topDim) x, gN (F.incl s h x) = Y.S.g (F.idx s h) x) →
    ∃ (i : I) (e : (Y.S.Nobj i).space ≃ N.space) (σ : (Y.S.Nobj i).S ≃o N.S),
      IsCellsIso (Y.S.Nobj i) N e σ ∧ (∀ x, gN (e x) = Y.S.g i x) ∧
      ∀ (s : N.S) (h : N.dim s < N.topDim), ∃ hc : Y.S.Nface.child i (σ.symm s) = F.idx s h,
        (∀ x, e (Y.S.Nface.incl i (σ.symm s) (cast (congrArg Y.S.Nface.cell hc.symm) x)) =
          F.incl s h x) ∧
        ∀ t, σ (Y.S.Nface.parentFace i (σ.symm s) (cast (congrArg Y.S.Nface.face hc.symm) t)) =
          F.parentFace s h t

/-- The index set of the S¹-simplex model `{Δ^n}_{n≥0, f : Δ^n → (BS¹)_Y}` of the proof of
Lemma 8.7.10: a dimension `n` and a PL map `f : Δ^n → (BS¹)_Y`. -/
abbrev SimplexIndex (P : PLBundle) : Type :=
  (n : ℕ) × {f : (simplexCells n).space → P.B // P.Bexh.IsPLInto (simplexCells n).emb f}

/-- The structure `Δ` is the S¹-simplex model (Example 8.7.5 over `(BS¹)_Y`): the member
`(n, f)` has `N = Δ^n` with its simplicial strata and the map `f` to the base, the faces being
the simplicial faces. -/
def IsCircleSimplexModel {P : PLBundle} {M : FaceIndex (SimplexIndex P)}
    (Δ : CircleStructure M P) : Prop :=
  ∃ (φ : ∀ i, (Δ.Nobj i).space ≃ (simplexCells i.1).space)
    (e : ∀ i, (Δ.Nobj i).S ≃o (simplexCells i.1).S),
    (∀ i, IsCellsIso (Δ.Nobj i) (simplexCells i.1) (φ i) (e i)) ∧
    (∀ i x, Δ.g i x = i.2.1 (φ i x)) ∧
    ∀ (i : SimplexIndex P) (s : (Δ.Nobj i).S),
      ∃ ψ : Fin ((Δ.Nface.child i s).1 + 1) ↪o Fin (i.1 + 1),
        Finset.univ.map ψ.toEmbedding = (e i s).1 ∧
        (∀ x : Δ.Nface.cell (Δ.Nface.child i s), (φ i (Δ.Nface.incl i s x)).1 =
          fun j => ∑ k, if ψ k = j then (φ (Δ.Nface.child i s) x).1 k else 0) ∧
        ∀ t : (Δ.Nobj (Δ.Nface.child i s)).S,
          (e i (Δ.Nface.parentFace i s t)).1 =
            (e (Δ.Nface.child i s) t).1.map ψ.toEmbedding

/-! ## Statements (never assumed) -/

section Statements

/-- (8.7.8) is a chain map: with the convention of `IsBundleOrientation` (base coordinates
first), the boundary of the total space of a circle bundle over `N` is the circle bundle over the
boundary of `N`, with the same sign. -/
def ForgetIsChainMap : Prop :=
  ∀ {I : Type} (Y : CircleMFSet I) (X : Type) [TopologicalSpace X] (a : Rotation X) (n : ℕ),
    (mfDiff Y.M.toFaceIndex X (n + 1)).comp (forgetMap Y.S X a (n + 1)) =
      (forgetMap Y.S X a n).comp (cDiff Y.S X a n)

/-- **Pardon Lemma 8.7.10** (statement).  Let `Y` be a saturated S¹-MF-set, `Δ` the S¹-simplex
model over the same bundle, and `X` an `S¹`-space.
* (the argument of (8.7.13)) a valid morphism `Δ → Y` exists, induces an isomorphism
  `H^{S¹,Δ}_n(X) → H^{S¹,Y}_n(X)` on homology, and this map is independent of the morphism;
* `H^{S¹,Y}_n(X)` is isomorphic to the equivariant singular homology `H^{S¹}_n(X)` of the Dress
  model of `X × (ES¹)_Y → (X × (ES¹)_Y)/S¹` (`equivHomology`);
* for a saturated MF-set `Y'` and a valid morphism `φ : M_Y → Y'` of MF-sets (the forgetful image
  of `Y` need *not* be saturated), the composite `C^{S¹,Y}_•(X) → C^{M_Y}_{•+1}(X) → C^{Y'}_{•+1}(X)`
  (`forgetMap` followed by `mfPush`) induces the Gysin map `π!` of `BorelDress`
  (`gysinHomologyMap`) on homology, under isomorphisms `Θ`, `B` of the homology groups.

The canonical normalisation of the isomorphisms `Θ` and `B` (the identification of the generators
of the simplex models with singular simplices) is not part of this statement. -/
def CircleSaturatedComparison : Prop :=
  ∀ {I : Type} (Y : CircleMFSet I), Y.IsSaturated →
    ∀ (ΔM : MFSet (SimplexIndex Y.P)) (Δ : CircleStructure ΔM.toFaceIndex Y.P),
      Δ.Valid → IsCircleSimplexModel Δ →
      ∀ (X : Type) [TopologicalSpace X] (a : Rotation X) (n : ℕ),
        (∃ ψ : CircleHom Δ Y.S, ψ.Valid) ∧
        (∀ ψ : CircleHom Δ Y.S, ψ.Valid →
          ∃ β, IsInducedCircleHomologyMap Δ Y.S X a ψ n β ∧ Function.Bijective β) ∧
        (∀ (ψ ψ' : CircleHom Δ Y.S) (β β' : cHomology Δ X a n →ₗ[ℤ] cHomology Y.S X a n),
          ψ.Valid → ψ'.Valid → IsInducedCircleHomologyMap Δ Y.S X a ψ n β →
            IsInducedCircleHomologyMap Δ Y.S X a ψ' n β' → β = β') ∧
        Nonempty (borelEquivHomology a Y.P.rot (∅ : Set X) n ≃ₗ[ℤ] cHomology Y.S X a n) ∧
        ∀ {I' : Type} (Y' : MFSet I'), Y'.toFaceIndex.IsSaturated →
          ∀ φ : Y.M.toFaceIndex.Hom Y'.toFaceIndex, φ.Valid →
            ∃ (Θ : borelEquivHomology a Y.P.rot (∅ : Set X) n ≃ₗ[ℤ] cHomology Y.S X a n)
              (B : singHomology X (∅ : Set X) (n + 1) ≃ₗ[ℤ]
                mfHomology Y'.toFaceIndex X (n + 1)),
              ∃ hc : ∀ z ∈ cCycles Y.S X a n,
                  mfPush X φ (n + 1) (forgetMap Y.S X a n z) ∈ mfCycles Y'.toFaceIndex X (n + 1),
                ∀ (y : borelEquivHomology a Y.P.rot (∅ : Set X) n) (z : cCycles Y.S X a n),
                  Θ y = Submodule.Quotient.mk z →
                    (Submodule.Quotient.mk
                        ⟨mfPush X φ (n + 1) (forgetMap Y.S X a n z), hc z z.2⟩ :
                      mfHomology Y'.toFaceIndex X (n + 1)) =
                      B (gysinHomologyMap a Y.P.rot (∅ : Set X) n y)

end Statements

end ImplicitAtlas.Full.EQ
end

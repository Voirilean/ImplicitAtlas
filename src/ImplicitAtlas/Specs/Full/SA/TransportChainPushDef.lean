import Mathlib
import ImplicitAtlas.Specs.Full.SA.TransportChainDef

/-!
# Pardon Def. A.9.11 · 推前链映射 `transportChainMap`（定义，SPEC）

SA04TB 拆卡 S1：本模块只含数据定义与待证陈述（`Prop` 值 Claim）。证明见 Impl 子模块
`ImplicitAtlas.Impl.Full.SA.TransportChainPush.BoundaryKept` / `.Boundary` / `.ChainMap`；
父卡汇点模块 `ImplicitAtlas.Specs.Full.SA.TransportChainPush` 只 import 这些模块。

依赖 `ImplicitAtlas.Specs.Full.SA.TransportChainDef`（SA04TA：`transportMin`、`transportEdge`、
`transportGroup`、`transportBoundary`、`transportComplex`）。

* 数据定义（具体构造，不含占位证明）：`transportPushCoefficient`、`transportPush`、
  `transportChainMapDegree`、`transportChainMap`。
* 待证陈述（`Prop` 值定义，与锁定 target 中七个定理的陈述逐字相同）：
  `transportPushKeptClaim`、`transportPushCollapsedClaim`、`transportPushBoundaryClaim`、
  `transportChainMapDegreeClaim`、`transportChainMapFClaim`、`transportChainMapIdClaim`、
  `transportChainMapCompClaim`、`transportChainMapAgreeClaim`。
-/
noncomputable section
-- `Prop`-valued claims legitimately bind hypotheses (`h`, `happ`) they do not "use".
set_option linter.unusedVariables false
open CategoryTheory
namespace ImplicitAtlas.Full.SA

/-! ### 数据定义 -/

/-- Coefficient pushed forward along the image face `a.imageFace S h` (Pardon Def. A.9.11):
apply `u` at the minimal vertex `transportMin S`, then transport inside `G` along the single edge
from `a.vertex (transportMin S)` to the minimal vertex `transportMin (a.imageFace S h)` of the
image face (all vertices of a face share a closure point). -/
def transportPushCoefficient (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G) {p : ℕ}
    (S : nerveFaces P p) (h : Set.InjOn a.vertex S.val) :
    ↥(F.fiber (transportMin S)) →ₗ[R] ↥(G.fiber (transportMin (a.imageFace S h))) :=
  (transportEdge R G (a.vertex (transportMin S)) (transportMin (a.imageFace S h))
    (by
      letI := nerveOrder Q
      obtain ⟨y, hy⟩ := (a.imageFace S h).2.2
      exact ⟨y, hy _ (Finset.mem_image.mpr ⟨transportMin S, transportMin_mem S, rfl⟩),
        hy _ (transportMin_mem _)⟩)).comp (u.app (transportMin S)).hom

open Classical in
/-- Pardon Def. A.9.11: pushforward of chains, of degree `0` (sends `C_p(F)` to `C_p(G)`).
On a generator `(S, x)`: `0` if `a.vertex` collapses `S`, otherwise `pullSign a.vertex S.val`
times the generator `(a.imageFace S h, transportPushCoefficient R u S h x)`. -/
def transportPush (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q} {F : NerveTransport R P}
    {G : NerveTransport R Q} (u : TransportMap a F G) (p : ℕ) :
    transportGroup R F p →ₗ[R] transportGroup R G p := by
  letI := nerveOrder P
  letI := nerveOrder Q
  exact DirectSum.toModule R _ _ fun S : nerveFaces P p =>
    if h : Set.InjOn a.vertex S.val then
      (pullSign a.vertex S.val : R) • (DirectSum.lof R (nerveFaces Q p)
        (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T))) (a.imageFace S h)).comp
        (transportPushCoefficient R u S h)
    else 0

/-- Degree-wise components of the chain map of Def. A.9.11: `transportPush R u (p+1)` in degree
`-(p+1)`, `transportPush R u 0` in degree `0`, and `0` in positive degrees. -/
def transportChainMapDegree (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G) (n : ℤ) :
    (transportComplex R F).X n ⟶ (transportComplex R G).X n :=
  match n with
  | Int.negSucc p => ModuleCat.ofHom (transportPush R u (p+1))
  | Int.ofNat 0 => ModuleCat.ofHom (transportPush R u 0)
  | Int.ofNat (_+1) => 0

open Classical in
/-- Pardon Def. A.9.11: the chain map induced by a transport map `u`, i.e. the (unique) morphism of
cochain complexes whose components are `transportChainMapDegree R u`. Existence of such a morphism
is asserted by `transportChainMapDegreeClaim` (equivalent to `transportPushBoundaryClaim`); until
that is proven, `Classical.choice` selects the morphism (or `0` if none exists), so the definition
is total and proof-free. -/
def transportChainMap (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G) :
    transportComplex R F ⟶ transportComplex R G :=
  if h : ∃ φ : transportComplex R F ⟶ transportComplex R G,
      ∀ n : ℤ, φ.f n = transportChainMapDegree R u n then h.choose else 0

/-! ### 待证陈述（`Prop` 值定义，证明留给后续 PROOF 卡） -/

/-- Def. A.9.11 (待证): coordinate formula on a non-degenerate face. -/
def transportPushKeptClaim (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G) (p : ℕ) (r : R)
    (S : nerveFaces P p) (x : ↥(F.fiber (transportMin S))) (h : Set.InjOn a.vertex S.val) : Prop :=
  letI := nerveOrder P
  letI := nerveOrder Q
  transportPush R u p (r • DirectSum.lof R (nerveFaces P p)
      (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S x) =
    (r * (pullSign a.vertex S.val : R)) • DirectSum.lof R (nerveFaces Q p)
      (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T))) (a.imageFace S h)
      (transportPushCoefficient R u S h x)

/-- Def. A.9.11 (待证): degenerate faces are sent to zero. -/
def transportPushCollapsedClaim (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G) (p : ℕ)
    (S : nerveFaces P p) (x : ↥(F.fiber (transportMin S))) (h : ¬ Set.InjOn a.vertex S.val) : Prop :=
  transportPush R u p (DirectSum.lof R (nerveFaces P p)
    (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S x) = 0

/-- Def. A.9.11 (待证): the pushforward commutes with the boundary (on generators). -/
def transportPushBoundaryClaim (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G) (p : ℕ)
    (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S))) : Prop :=
  transportPush R u p (transportBoundary R F p (DirectSum.lof R (nerveFaces P (p+1))
      (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) =
    transportBoundary R G p (transportPush R u (p+1) (DirectSum.lof R (nerveFaces P (p+1))
      (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x))

/-- Def. A.9.11 (待证): `transportChainMap R u` is the chain map with components
`transportChainMapDegree R u` in every degree. -/
def transportChainMapDegreeClaim (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G) : Prop :=
  ∀ n : ℤ, (transportChainMap R u).f n = transportChainMapDegree R u n

/-- Def. A.9.11 (待证): coordinate formula for the chain map in degree `-(p+1)`. -/
def transportChainMapFClaim (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G) (p : ℕ) : Prop :=
  (transportChainMap R u).f (Int.negSucc p) = ModuleCat.ofHom (transportPush R u (p+1))

/-- 待证 (恒等): a transport map that is pointwise the identity on actual vertices
induces the identity chain map. -/
def transportChainMapIdClaim (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {P : Pieces X} {a : NerveArrow P P} {F : NerveTransport R P} (u : TransportMap a F F)
    (h : ∀ w : ↥P.parts, w.val.Nonempty → a.vertex w = w)
    (happ : ∀ (w : ↥P.parts) (hw : w.val.Nonempty),
      u.app w = eqToHom (congrArg F.fiber (h w hw).symm)) : Prop :=
  transportChainMap R u = 𝟙 (transportComplex R F)

/-- 待证 (复合): composition of transport maps induces composition of chain maps. -/
def transportChainMapCompClaim (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
    {a : NerveArrow P Q} {b : NerveArrow Q U} {c : NerveArrow P U}
    {F : NerveTransport R P} {G : NerveTransport R Q} {H : NerveTransport R U}
    (u : TransportMap a F G) (v : TransportMap b G H) (w : TransportMap c F H)
    (h : ∀ x : ↥P.parts, x.val.Nonempty → c.vertex x = b.vertex (a.vertex x))
    (happ : ∀ (x : ↥P.parts) (hx : x.val.Nonempty),
      w.app x = u.app x ≫ v.app (a.vertex x) ≫ eqToHom (congrArg H.fiber (h x hx).symm)) : Prop :=
  transportChainMap R w = transportChainMap R u ≫ transportChainMap R v

/-- Def. A.9.11 (待证, 顶点相等性): two transport maps that agree on the actual vertices
(vertices of nonempty pieces) induce the same chain map. -/
def transportChainMapAgreeClaim (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y} {a b : NerveArrow P Q}
    {F : NerveTransport R P} {G : NerveTransport R Q} (u : TransportMap a F G)
    (v : TransportMap b F G)
    (h : ∀ w : ↥P.parts, w.val.Nonempty → a.vertex w = b.vertex w)
    (happ : ∀ (w : ↥P.parts) (hw : w.val.Nonempty),
      u.app w = v.app w ≫ eqToHom (congrArg G.fiber (h w hw).symm)) : Prop :=
  transportChainMap R u = transportChainMap R v

end ImplicitAtlas.Full.SA
end
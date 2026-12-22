import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.SA.TransportChainPush

/-!
# Pardon Def. A.9.11 · 带局部系数的逐神经链复形与推前（SA04T 汇点模块）

Pardon, Def. A.9.11 and (A.9.9), pp. 132–133. For a partition `P : Pieces X` and a coefficient
system `F : NerveTransport R P` on its closed-cover nerve, `transportComplex R F` is the genuinely
`ℤ`-graded (cochain-indexed) chain complex with `C_{p+1}(F) = transportGroup R F (p+1)` in degree
`-(p+1)` (the direct sum over `(p+1)`-faces of the fibre at the least vertex `transportMin`) and
zero in nonnegative degrees. For `u : TransportMap a F G`, `transportChainMap R u` is the induced
pushforward of Def. A.9.11.

This sink module collects the two completed sub-cards and adds a few directly reusable interface
lemmas; it contains no new construction.

* Chain complex (SA04TA, `ImplicitAtlas.Specs.Full.SA.TransportChainDef`):
  `transportMin`, `transportEdge`, `transportGroup`, `transportBoundary`, `transportBoundary_lof`,
  `transportBoundary_sq` (`d² = 0`: triangle coherence of the edges + sign cancellation of paired
  deletions), `transportComplex`, `transportComplex_positive`, `transportComplex_X_negSucc`,
  `transportComplex_d_zero/_succ/_nonneg`.
* Pushforward (SA04TB, `ImplicitAtlas.Specs.Full.SA.TransportChainPushDef` and its Impl modules):
  `transportPushCoefficient`, `transportPush`, `transportChainMapDegree`, `transportChainMap`;
  coordinate formulas `transportPush_kept` / `transportPush_collapsed`, differential compatibility
  `transportPush_boundary`, `transportChainMap_f`, identity `transportChainMap_id`, composition
  `transportChainMap_comp`, agreement on actual vertices `transportChainMap_agree`.
* Interface added here: `transportChainMap_comm` / `transportChainMap_boundary` (differential
  compatibility of the chain map in every degree), `transportChainMap_f_zero` /
  `transportChainMap_f_ofNat` (components in degrees `0` and `n ≥ 1`), `transportChainMap_kept` /
  `transportChainMap_collapsed` (coordinate formula of the chain map on a generator), and the
  specialized identity / composition laws `transportChainMap_id_of_identity` /
  `transportChainMap_comp_comp`.
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}

/-! ### 锁定 target 的三项（主线已定义，此处确认签名） -/

/-- Def. A.9.9–11: the chain complex of `F` (SA04TA `transportComplex`). -/
example (F : NerveTransport R P) : CochainComplex (ModuleCat.{0} R) ℤ := transportComplex R F

/-- Def. A.9.11: the pushforward chain map of `u` (SA04TB `transportChainMap`). -/
example {F : NerveTransport R P} {G : NerveTransport R Q} {a : NerveArrow P Q}
    (u : TransportMap a F G) : transportComplex R F ⟶ transportComplex R G :=
  transportChainMap R u

/-- The complex is concentrated in nonpositive degrees. -/
example (F : NerveTransport R P) (n : ℤ) (h : 0 < n) : Subsingleton ((transportComplex R F).X n) :=
  transportComplex_positive R F n h

/-! ### 微分相容（Def. A.9.11）：链映射在每一次与微分交换 -/

/-- Def. A.9.11: `transportChainMap R u` commutes with the differentials in every degree `n`
(this is the chain-map condition of Def. A.9.11, extracted from `transportChainMap_f` and
`transportPush_boundary`). -/
theorem transportChainMap_comm {a : NerveArrow P Q} {F : NerveTransport R P}
    {G : NerveTransport R Q} (u : TransportMap a F G) (n : ℤ) :
    (transportChainMap R u).f n ≫ (transportComplex R G).d n (n + 1) =
      (transportComplex R F).d n (n + 1) ≫ (transportChainMap R u).f (n + 1) :=
  (transportChainMap R u).comm n (n + 1)

/-- The same compatibility, written with the boundary operators `transportBoundary` in degrees
`-(p+2) → -(p+1)`. -/
theorem transportChainMap_boundary {a : NerveArrow P Q} {F : NerveTransport R P}
    {G : NerveTransport R Q} (u : TransportMap a F G) (p : ℕ) :
    (transportChainMap R u).f (Int.negSucc (p + 1)) ≫ ModuleCat.ofHom (transportBoundary R G (p + 1)) =
      ModuleCat.ofHom (transportBoundary R F (p + 1)) ≫ (transportChainMap R u).f (Int.negSucc p) := by
  have h := transportChainMap_comm R u (Int.negSucc (p + 1))
  rw [transportComplex_d_succ R F p, transportComplex_d_succ R G p] at h
  exact h

/-! ### 各次的分量 -/

/-- Component of the chain map in degree `0`: `transportPush R u 0`. -/
theorem transportChainMap_f_zero {a : NerveArrow P Q} {F : NerveTransport R P}
    {G : NerveTransport R Q} (u : TransportMap a F G) :
    (transportChainMap R u).f 0 = ModuleCat.ofHom (transportPush R u 0) :=
  transportChainMap_degree R u 0

/-- Component of the chain map in positive degrees `n ≥ 1`: zero. -/
theorem transportChainMap_f_ofNat {a : NerveArrow P Q} {F : NerveTransport R P}
    {G : NerveTransport R Q} (u : TransportMap a F G) (n : ℕ) :
    (transportChainMap R u).f (Int.ofNat (n + 1)) = 0 :=
  transportChainMap_degree R u _

/-! ### 坐标公式（(A.9.9)） -/

/-- Coordinate formula for the chain map on a nondegenerate `(p+1)`-face: the generator
`(S, r·x)` is sent to `r · pullSign` times the generator `(a(S), u(x))` of the image face
(the coefficient is pushed at `transportMin S` and transported inside `G` to the least vertex
of the image face). -/
theorem transportChainMap_kept {a : NerveArrow P Q} {F : NerveTransport R P}
    {G : NerveTransport R Q} (u : TransportMap a F G) (p : ℕ) (r : R)
    (S : nerveFaces P (p + 1)) (x : ↥(F.fiber (transportMin S)))
    (h : Set.InjOn a.vertex S.val) :
    letI := nerveOrder P
    letI := nerveOrder Q
    (transportChainMap R u).f (Int.negSucc p) (r • DirectSum.lof R (nerveFaces P (p + 1))
      (fun T : nerveFaces P (p + 1) => ↥(F.fiber (transportMin T))) S x) =
      (r * (pullSign a.vertex S.val : R)) • DirectSum.lof R (nerveFaces Q (p + 1))
        (fun T : nerveFaces Q (p + 1) => ↥(G.fiber (transportMin T))) (a.imageFace S h)
        (transportPushCoefficient R u S h x) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  rw [transportChainMap_f R u p]
  exact transportPush_kept R u (p + 1) r S x h

/-- Degenerate `(p+1)`-faces (where `a.vertex` is not injective) are sent to zero. -/
theorem transportChainMap_collapsed {a : NerveArrow P Q} {F : NerveTransport R P}
    {G : NerveTransport R Q} (u : TransportMap a F G) (p : ℕ)
    (S : nerveFaces P (p + 1)) (x : ↥(F.fiber (transportMin S)))
    (h : ¬ Set.InjOn a.vertex S.val) :
    letI := nerveOrder P
    letI := nerveOrder Q
    (transportChainMap R u).f (Int.negSucc p) (DirectSum.lof R (nerveFaces P (p + 1))
      (fun T : nerveFaces P (p + 1) => ↥(F.fiber (transportMin T))) S x) = 0 := by
  letI := nerveOrder P
  letI := nerveOrder Q
  rw [transportChainMap_f R u p]
  exact transportPush_collapsed R u (p + 1) S x h

/-! ### 恒等律与复合律的常用特例 -/

/-- Identity law (Def. A.9.11): a transport map over `NerveArrow.identity P` that is pointwise the
identity induces the identity chain map (special case of `transportChainMap_id`). -/
theorem transportChainMap_id_of_identity {F : NerveTransport R P}
    (u : TransportMap (NerveArrow.identity P) F F)
    (happ : ∀ w : ↥P.parts, u.app w = 𝟙 (F.fiber w)) :
    transportChainMap R u = 𝟙 (transportComplex R F) :=
  transportChainMap_id R u (fun w _ => rfl) (fun w hw => by
    rw [happ w, eqToHom_refl])

/-- Composition law (Def. A.9.11): if `w` over `a.comp b` is pointwise the composite of `u` and
`v`, then `transportChainMap R w` is the composite of the chain maps (special case of
`transportChainMap_comp`). -/
theorem transportChainMap_comp_comp {a : NerveArrow P Q} {b : NerveArrow Q U}
    {F : NerveTransport R P} {G : NerveTransport R Q} {H : NerveTransport R U}
    (u : TransportMap a F G) (v : TransportMap b G H) (w : TransportMap (a.comp b) F H)
    (happ : ∀ x : ↥P.parts, w.app x = u.app x ≫ v.app (a.vertex x)) :
    transportChainMap R w = transportChainMap R u ≫ transportChainMap R v := by
  refine transportChainMap_comp R u v w (fun x _ => rfl) ?_
  intro x hx
  rw [happ x, eqToHom_refl, Category.comp_id]

end ImplicitAtlas.Full.SA
end

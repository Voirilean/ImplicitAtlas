import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.SA.PartitionCoefficients
import ImplicitAtlas.Specs.Full.SA.TransportChains
import ImplicitAtlas.Specs.Full.SA.ConstantNerveSystem

/-!
# Pardon Def. A.9.11 · 局部系数导出系统、改变平凡化与推前（SA04W）

Pardon v6, pp. 132–133, Defs. A.9.9–11 and (A.9.9).

* `localNerveSystem R A : InverseComplex R A.Refines` assembles the transport complexes of
  `TransportChainDef` over all refinements of the base partition, with transition maps the
  pushforwards `transportChainMap R (A.step h)` of `TransportChains`; identity and composition
  are needed only at the actual vertices (`transportChainMap_id` / `transportChainMap_comp`).
* `localSteenrod R A := derivedLimit (localNerveSystem R A)` is the actual derived inverse limit
  (Def. A.9.5); `localSteenrodH R A d` is its degree `d` cohomology (`H^d = H_{-d}`, chain-indexed).
* Pushforward (Def. A.9.11): `LocalLift` is the data over a continuous map `f` — for every target
  refinement a source refinement, a nerve arrow over `f` and a transport map, coherent with
  refinements. `LocalLift.comparison`, `LocalLift.pushforward`, `LocalLift.pushforwardH` are the
  levelwise map and the derived pushforward. Fibre-level coherence (`TransportSquareStatement`),
  existence from fibre data (`LocalLiftExistenceStatement`), independence of choices on empty pieces
  (`LocalPushIndependentStatement`) and composition (`LocalPushCompStatement`) are separate
  propositions. Identity is proved.
* Change of trivialization: over the common refinements of two base partitions,
  `ChangeTrivialization` compares the two systems; the arrow between the derived limits is the
  roof `limitRestriction ≫ alongMap`, and `BaseChangeStatement` asserts the cofinal zigzag (A.9.6):
  the roof induces a unique comparison on cohomology, an isomorphism under cofinality on both
  sides. `ChangeTrivializationExistenceStatement` lists the existence of the data, after both
  systems are pulled back to a common refinement of their bases (`AdaptedPartition.refineBase`).
* Constant model: `ConstantModelStatement` compares the local system of the constant adapted
  partition with `nerveSystem` through the generators `(S, r) ↦ r · S`.
* Closed subspaces: `Pieces.restrict` and `RestrictedModelStatement` provide a compatible model
  for the relative cone.

Every conclusion is a `Prop`; no definition uses a conclusion as a hypothesis.
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}

/-! ### 逆系统与导出逆极限（Def. A.9.11, (A.9.9)） -/

/-- Def. A.9.11 (A.9.9): the inverse system over all refinements of the base partition. The
transition map along `V ≤ W` is the pushforward `transportChainMap R (A.step h)` of Def. A.9.11;
identity and composition are needed only at the actual vertices. -/
def localNerveSystem (A : AdaptedPartition R X) : InverseComplex R A.Refines where
  obj P := transportComplex R (A.transport P)
  step h := transportChainMap R (A.step h)
  step_id P := transportChainMap_id R (A.step (le_refl P))
    (fun w hw => (AdaptedPartition.coarse_id w hw).symm) (fun w hw => A.step_id w hw)
  step_comp := fun {V W Z : A.Refines} (h : V ≤ W) (k : W ≤ Z) =>
    (transportChainMap_comp R (A.step k) (A.step h) (A.step (h.trans k))
      (fun x hx => (AdaptedPartition.coarse_comp (show V.val ≤ W.val from h)
        (show W.val ≤ Z.val from k) x hx).symm)
      (fun x hx => (A.step_comp h k x hx).symm)).symm

@[simp] theorem localNerveSystem_obj (A : AdaptedPartition R X) (P : A.Refines) :
    (localNerveSystem R A).obj P = transportComplex R (A.transport P) := rfl

@[simp] theorem localNerveSystem_step (A : AdaptedPartition R X) {V W : A.Refines} (h : V ≤ W) :
    (localNerveSystem R A).step h = transportChainMap R (A.step h) := rfl

/-- Def. A.9.11: the actual derived inverse limit (Def. A.9.5) over all refinements of the base. -/
def localSteenrod (A : AdaptedPartition R X) : CochainComplex (ModuleCat.{0} R) ℤ :=
  derivedLimit (localNerveSystem R A)

/-- Degree `d` local Steenrod cohomology. The complexes are chain-indexed: `H^d = H_{-d}`. -/
def localSteenrodH (A : AdaptedPartition R X) (d : ℤ) : ModuleCat.{0} R :=
  (derivedLimit (localNerveSystem R A)).homology (-d)

theorem localSteenrodH_eq (A : AdaptedPartition R X) (d : ℤ) :
    localSteenrodH R A d = (localSteenrod R A).homology (-d) := rfl

/-- The index category is directed and cofinal in the partitions (Pardon A.9.7). -/
theorem localNerveSystem_directed (A : AdaptedPartition R X) :
    DirectedIndices A.Refines := A.directed

theorem localNerveSystem_cofinal (A : AdaptedPartition R X) :
    CofinalIndices A.forget := A.cofinal

/-! ### 推前数据（Def. A.9.11） -/

/-- The identity transport map over the identity nerve arrow. -/
def TransportMap.id (F : NerveTransport R P) : TransportMap (NerveArrow.identity P) F F where
  app v := 𝟙 (F.fiber v)
  naturality v w h k := by simp only [Category.comp_id, Category.id_comp]; rfl

variable (A : AdaptedPartition R X) (B : AdaptedPartition R Y) (f : C(X,Y))

/-- Def. A.9.11 (pushforward data along `f`): for every refinement `Q` of the target base a source
refinement `src Q`, a nerve arrow over `f` and a transport map, coherent with refinements. -/
structure LocalLift (src : B.Refines →o A.Refines) where
  arrow : ∀ Q : B.Refines, NerveArrow ((src Q).val) Q.val
  over : ∀ (Q : B.Refines) (v : ↥(src Q).val.parts), Set.MapsTo f v.val ((arrow Q).vertex v).val
  push : ∀ Q : B.Refines, TransportMap (arrow Q) (A.transport (src Q)) (B.transport Q)
  coherent : ∀ {Q Q' : B.Refines} (h : Q ≤ Q'),
    transportChainMap R (A.step (src.mono h)) ≫ transportChainMap R (push Q) =
      transportChainMap R (push Q') ≫ transportChainMap R (B.step h)

/-- The levelwise comparison: the pushforward chain maps on the common refinements. -/
def LocalLift.comparison {src : B.Refines →o A.Refines} (L : LocalLift R A B f src) :
    InverseComplex.Hom ((localNerveSystem R A).reindex src) (localNerveSystem R B) where
  app Q := transportChainMap R (L.push Q)
  comm h := L.coherent h

/-- Def. A.9.11: the derived pushforward along `f`. -/
def LocalLift.pushforward {src : B.Refines →o A.Refines} (L : LocalLift R A B f src) :
    localSteenrod R A ⟶ localSteenrod R B :=
  (localNerveSystem R A).alongMap src (L.comparison R)

/-- The induced map on local Steenrod cohomology. -/
def LocalLift.pushforwardH {src : B.Refines →o A.Refines} (L : LocalLift R A B f src) (d : ℤ) :
    localSteenrodH R A d ⟶ localSteenrodH R B d :=
  HomologicalComplex.homologyMap (L.pushforward R) (-d)

/-- The identity lift of an adapted partition. -/
def LocalLift.identity (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    (A : AdaptedPartition R X) :
    LocalLift R A A (ContinuousMap.id X) (⟨id, monotone_id⟩ : A.Refines →o A.Refines) where
  arrow Q := NerveArrow.identity Q.val
  over Q v x hx := hx
  push Q := TransportMap.id R (A.transport Q)
  coherent := by
    intro Q Q' h
    show transportChainMap R (A.step h) ≫
        transportChainMap R (TransportMap.id R (A.transport Q)) =
      transportChainMap R (TransportMap.id R (A.transport Q')) ≫ transportChainMap R (A.step h)
    rw [transportChainMap_id_of_identity R (TransportMap.id R (A.transport Q)) (fun w => rfl),
      transportChainMap_id_of_identity R (TransportMap.id R (A.transport Q')) (fun w => rfl)]
    simp

theorem LocalLift.pushforward_id (A : AdaptedPartition R X) :
    (LocalLift.identity R X A).pushforward R = 𝟙 (localSteenrod R A) := by
  have h : (LocalLift.identity R X A).comparison R =
      InverseComplex.Hom.id (localNerveSystem R A) := by
    apply InverseComplex.Hom.ext
    funext Q
    exact transportChainMap_id_of_identity R (TransportMap.id R (A.transport Q)) (fun w => rfl)
  show (localNerveSystem R A).alongMap _ _ = 𝟙 _
  rw [h]
  exact derivedLimitMap_id (localNerveSystem R A)

section AlongComp
variable {I J K : Type} [Preorder I] [Preorder J] [Preorder K]

/-- Composition of derived-limit maps along composed index maps (no cofinality needed). -/
theorem InverseComplex.alongMap_comp (F : InverseComplex R I) (u : J →o I)
    {G : InverseComplex R J} (a : InverseComplex.Hom (F.reindex u) G) (v : K →o J)
    {H : InverseComplex R K} (b : InverseComplex.Hom (G.reindex v) H) :
    F.alongMap (u.comp v) ((a.reindex v).comp b) = F.alongMap u a ≫ G.alongMap v b := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
end AlongComp

/-! ### 待证陈述（推前） -/

/-- 待证 (坐标相容): if the fibre maps of four transport maps commute at every actual vertex of the
common coarser source, and the two vertex routes agree there, then the chain maps commute. This is
the criterion producing the `coherent` field of a `LocalLift` from fibre-level data (Def. A.9.11). -/
def TransportSquareStatement (R : Type) [CommRing R] : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {P' P : Pieces X} {Q' Q : Pieces Y}
    {a : NerveArrow P' P} {b : NerveArrow Q' Q} {α : NerveArrow P' Q'} {β : NerveArrow P Q}
    {F' : NerveTransport R P'} {F : NerveTransport R P} {G' : NerveTransport R Q'}
    {G : NerveTransport R Q} (u : TransportMap a F' F) (v : TransportMap b G' G)
    (p : TransportMap α F' G') (q : TransportMap β F G)
    (h : ∀ (x : ↥P'.parts), x.val.Nonempty → β.vertex (a.vertex x) = b.vertex (α.vertex x)),
    (∀ (x : ↥P'.parts) (hx : x.val.Nonempty),
      u.app x ≫ q.app (a.vertex x) ≫
          eqToHom (congrArg G.fiber (h x hx) : G.fiber (β.vertex (a.vertex x)) =
            G.fiber (b.vertex (α.vertex x))) =
        p.app x ≫ v.app (α.vertex x)) →
    transportChainMap R u ≫ transportChainMap R q = transportChainMap R p ≫ transportChainMap R v

/-- 待证 (存在性另列): fibre maps at every level that commute with the edges and with the
refinements at the actual vertices assemble into a lift (Def. A.9.11). This is the form in which
a sheaf morphism `F → f*G` produces a pushforward. -/
def LocalLiftExistenceStatement (R : Type) [CommRing R] : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : AdaptedPartition R X)
    (B : AdaptedPartition R Y) (src : B.Refines →o A.Refines)
    (arrow : ∀ Q : B.Refines, NerveArrow ((src Q).val) Q.val)
    (g : ∀ (Q : B.Refines) (v : ↥(src Q).val.parts),
      (A.transport (src Q)).fiber v ⟶ (B.transport Q).fiber ((arrow Q).vertex v)),
    (∀ (Q : B.Refines) (v w : ↥(src Q).val.parts) (h : (closure v.val ∩ closure w.val).Nonempty)
      (k : (closure ((arrow Q).vertex v).val ∩ closure ((arrow Q).vertex w).val).Nonempty),
      ((A.transport (src Q)).edge v w h).hom ≫ g Q w =
        g Q v ≫ ((B.transport Q).edge ((arrow Q).vertex v) ((arrow Q).vertex w) k).hom) →
    (∀ {Q Q' : B.Refines} (h : Q ≤ Q') (v : ↥(src Q').val.parts) (_hv : v.val.Nonempty),
      ∃ e : (arrow Q).vertex ((NerveArrow.refine (src.mono h)).vertex v) =
          (NerveArrow.refine h).vertex ((arrow Q').vertex v),
      (A.step (src.mono h)).app v ≫ g Q ((NerveArrow.refine (src.mono h)).vertex v) ≫
          eqToHom (congrArg (B.transport Q).fiber e) =
        g Q' v ≫ (B.step h).app ((arrow Q').vertex v)) →
    ∃ (push : ∀ Q : B.Refines, TransportMap (arrow Q) (A.transport (src Q)) (B.transport Q)),
      (∀ {Q Q' : B.Refines} (h : Q ≤ Q'),
        transportChainMap R (A.step (src.mono h)) ≫ transportChainMap R (push Q) =
          transportChainMap R (push Q') ≫ transportChainMap R (B.step h)) ∧
      ∀ (Q : B.Refines) (v : ↥(src Q).val.parts), (push Q).app v = g Q v

/-- 待证 (选择比较): two lifts over the same source map whose vertex maps and fibre maps agree at
every actual vertex induce the same derived pushforward: the pushforward does not depend on the
trivializations chosen on empty pieces. -/
def LocalPushIndependentStatement (R : Type) [CommRing R] : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : AdaptedPartition R X)
    (B : AdaptedPartition R Y) (f : C(X,Y)) (src : B.Refines →o A.Refines)
    (a b : LocalLift R A B f src),
    (∀ (Q : B.Refines) (v : ↥(src Q).val.parts) (_hv : v.val.Nonempty),
      ∃ e : (a.arrow Q).vertex v = (b.arrow Q).vertex v,
        (a.push Q).app v = (b.push Q).app v ≫ eqToHom (congrArg (B.transport Q).fiber e.symm)) →
    a.pushforward R = b.pushforward R

/-- 待证 (复合): if the source refinements and the fibre maps of `c` compose those of `a` and `b`
levelwise, then the derived pushforward composes. -/
def LocalPushCompStatement (R : Type) [CommRing R] : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : AdaptedPartition R X) (B : AdaptedPartition R Y) (C : AdaptedPartition R Z)
    (f : C(X,Y)) (g : C(Y,Z)) (u : B.Refines →o A.Refines) (v : C.Refines →o B.Refines)
    (a : LocalLift R A B f u) (b : LocalLift R B C g v) (c : LocalLift R A C (g.comp f) (u.comp v)),
    (∀ W : C.Refines, transportChainMap R (c.push W) =
      transportChainMap R (a.push (v W)) ≫ transportChainMap R (b.push W)) →
    c.pushforward R = a.pushforward R ≫ b.pushforward R

/-! ### 改变平凡化：共同细化与共尾锯齿 -/

/-- Common refinements of two base partitions. -/
abbrev AdaptedPartition.CommonRefinements (R : Type) [CommRing R] (A B : AdaptedPartition R X) :
    Type :=
  {T : Pieces X // A.base ≤ T ∧ B.base ≤ T}

/-- The common refinement as a refinement of the first base. -/
def AdaptedPartition.toLeft (A B : AdaptedPartition R X) :
    AdaptedPartition.CommonRefinements R A B →o A.Refines :=
  ⟨fun T => ⟨T.val, T.property.1⟩, fun _ _ h => h⟩

/-- The common refinement as a refinement of the second base. -/
def AdaptedPartition.toRight (A B : AdaptedPartition R X) :
    AdaptedPartition.CommonRefinements R A B →o B.Refines :=
  ⟨fun T => ⟨T.val, T.property.2⟩, fun _ _ h => h⟩

theorem AdaptedPartition.common_directed (A B : AdaptedPartition R X) :
    DirectedIndices (AdaptedPartition.CommonRefinements R A B) :=
  ⟨⟨A.base.commonRefinement B.base, Pieces.le_commonRefinement_left _ _,
    Pieces.le_commonRefinement_right _ _⟩,
    fun V W => ⟨⟨V.val.commonRefinement W.val,
      V.property.1.trans (Pieces.le_commonRefinement_left _ _),
      V.property.2.trans (Pieces.le_commonRefinement_left _ _)⟩,
      Pieces.le_commonRefinement_left _ _, Pieces.le_commonRefinement_right _ _⟩⟩

theorem AdaptedPartition.toLeft_cofinal (A B : AdaptedPartition R X) :
    CofinalIndices (AdaptedPartition.toLeft R A B) := fun Q =>
  ⟨⟨Q.val.commonRefinement B.base, Q.property.trans (Pieces.le_commonRefinement_left _ _),
    Pieces.le_commonRefinement_right _ _⟩, Pieces.le_commonRefinement_left _ _⟩

theorem AdaptedPartition.toRight_cofinal (A B : AdaptedPartition R X) :
    CofinalIndices (AdaptedPartition.toRight R A B) := fun Q =>
  ⟨⟨A.base.commonRefinement Q.val, Pieces.le_commonRefinement_left _ _,
    Q.property.trans (Pieces.le_commonRefinement_right _ _)⟩, Pieces.le_commonRefinement_right _ _⟩

/-- Def. A.9.11 (change of trivialization): over every common refinement of the two base partitions
a transport map between the two coefficient systems on the same closed-cover nerve, coherent with
refinements. -/
structure ChangeTrivialization (A B : AdaptedPartition R X) where
  map : ∀ T : AdaptedPartition.CommonRefinements R A B,
    TransportMap (NerveArrow.identity T.val)
      (A.transport (AdaptedPartition.toLeft R A B T)) (B.transport (AdaptedPartition.toRight R A B T))
  coherent : ∀ {T T' : AdaptedPartition.CommonRefinements R A B} (h : T ≤ T'),
    transportChainMap R (A.step ((AdaptedPartition.toLeft R A B).mono h)) ≫
        transportChainMap R (map T) =
      transportChainMap R (map T') ≫
        transportChainMap R (B.step ((AdaptedPartition.toRight R A B).mono h))

/-- The levelwise comparison between the two systems restricted to the common refinements. -/
def ChangeTrivialization.comparison (A B : AdaptedPartition R X) (c : ChangeTrivialization R A B) :
    InverseComplex.Hom ((localNerveSystem R A).reindex (AdaptedPartition.toLeft R A B))
      ((localNerveSystem R B).reindex (AdaptedPartition.toRight R A B)) where
  app T := transportChainMap R (c.map T)
  comm h := c.coherent h

/-- The roof over the common refinements: no strict inverse-system map between the two systems is
assumed; the comparison goes through the derived limits of the restrictions. -/
def ChangeTrivialization.roof (A B : AdaptedPartition R X) (c : ChangeTrivialization R A B) :
    localSteenrod R A ⟶ derivedLimit ((localNerveSystem R B).reindex (AdaptedPartition.toRight R A B)) :=
  (localNerveSystem R A).alongMap (AdaptedPartition.toLeft R A B) (c.comparison R)

/-- 待证 (改变平凡化, A.9.6 共尾锯齿): under the derived-limit cofinality on the `B`-side the roof
induces a unique comparison on cohomology; if moreover the `A`-side is cofinal and the change of
trivialization is a quasi-isomorphism on every common refinement, the comparison is an isomorphism.
All hypotheses are displayed; none is hidden in a definition. -/
def BaseChangeStatement (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (A B : AdaptedPartition R X) (c : ChangeTrivialization R A B) (d : ℤ),
    DirectedIndices B.Refines →
    DirectedIndices (AdaptedPartition.CommonRefinements R A B) →
    CofinalIndices (AdaptedPartition.toRight R A B) →
    DerivedLimitCofinality R B.Refines (AdaptedPartition.CommonRefinements R A B) →
    ∃! φ : localSteenrodH R A d ⟶ localSteenrodH R B d,
      φ ≫ HomologicalComplex.homologyMap
          (limitRestriction (localNerveSystem R B) (AdaptedPartition.toRight R A B)) (-d) =
        HomologicalComplex.homologyMap (c.roof R) (-d) ∧
      (DirectedIndices A.Refines →
        CofinalIndices (AdaptedPartition.toLeft R A B) →
        DerivedLimitCofinality R A.Refines (AdaptedPartition.CommonRefinements R A B) →
        (∀ (T : AdaptedPartition.CommonRefinements R A B) (n : ℤ),
          IsIso (HomologicalComplex.homologyMap (transportChainMap R (c.map T)) n)) →
        IsIso φ)

/-- A chart on `S` is a chart on every subset of `S`. -/
def StalkChart.restrict {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {F : HA.OpenModule R X} {S T : Set X} {M : ModuleCat.{0} R}
    (C : StalkChart F S M) (h : T ⊆ S) : StalkChart F T M where
  coord x hx := C.coord x (h hx)
  locally U s x hx hxU := by
    obtain ⟨V, hv, e⟩ := C.locally U s x (h hx) hxU
    exact ⟨V, hv, fun y k hy hyV => e y (h k) hy hyV⟩
  realized m x hx := by
    obtain ⟨U, hxU, s, e⟩ := C.realized m x (h hx)
    exact ⟨U, hxU, s, fun y k hy => e y (h k) hy⟩

/-- Def. A.9.11 (pull back to a finer base): the same coefficients and descent datum read over a
finer base partition `P`; the chart of a piece of `P` is the chart of the base piece containing it. -/
def AdaptedPartition.refineBase {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    (A : AdaptedPartition R X) (P : Pieces X) (h : A.base ≤ P) : AdaptedPartition R X where
  coeff := A.coeff
  base := P
  model v := A.model (A.key ⟨P, h⟩ v)
  chart v := (A.chart (A.key ⟨P, h⟩ v)).restrict (A.incl ⟨P, h⟩ v)
  descent a b x y ha hb ka kb :=
    A.descent _ _ x y (A.incl ⟨P, h⟩ a ha) (A.incl ⟨P, h⟩ b hb)
      (A.incl ⟨P, h⟩ a ka) (A.incl ⟨P, h⟩ b kb)

/-- 待证 (存在性另列): the comparison data of `AdaptedPartition.Comparable` produces, after both
descent data are pulled back to a common refinement `P` of their base partitions (Def. A.9.11),
a change of trivialization whose maps at the actual vertices of every common refinement are
isomorphisms (the isomorphisms `i` of `CompareOn`).  The pull back is needed: `Comparable` gives
the isomorphisms over `P` only, and over the original bases they need not exist. -/
def ChangeTrivializationExistenceStatement (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] :
    Prop :=
  ∀ (A B : AdaptedPartition R X) (e : A.coeff = B.coeff), A.Comparable B e →
    ∃ (P : Pieces X) (h : A.base ≤ P) (k : B.base ≤ P),
      ∃ c : ChangeTrivialization R (A.refineBase P h) (B.refineBase P k),
        ∀ (T : AdaptedPartition.CommonRefinements R (A.refineBase P h) (B.refineBase P k))
          (v : ↥T.val.parts), v.val.Nonempty → IsIso ((c.map T).app v)

/-! ### 与常系数 C 模型相容 -/

/-- 待证 (常系数模型): for the canonical adapted partition of the constant sheaf `R`, the local system
is levelwise isomorphic to the constant-coefficient nerve system of (A.9.9) reindexed along
`forget`; the comparison sends the generator `(S, r)` to `r · S`. -/
def ConstantModelStatement (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] : Prop :=
  ∃ e : InverseComplex.Hom (localNerveSystem R (constantAdaptation R X (ModuleCat.of R R)))
      ((nerveSystem R X).reindex (constantAdaptation R X (ModuleCat.of R R)).forget),
    ∀ (p : ℕ) (P : (constantAdaptation R X (ModuleCat.of R R)).Refines)
      (S : nerveFaces P.val (p+1)) (r : R),
      nerveCoordinates R P.val (p+1) ((e.app P).f (Int.negSucc p)
        (DirectSum.lof R (nerveFaces P.val (p+1))
          (fun T : nerveFaces P.val (p+1) =>
            ↥(((constantAdaptation R X (ModuleCat.of R R)).transport P).fiber (transportMin T))) S r)) =
        r • Finsupp.single S (1 : R)

/-! ### 闭子空间与限制系数 -/

open Classical in
/-- Restriction of a partition to a subspace: the pieces are the traces `E ∩ Z`. -/
def Pieces.restrict (Z : Set X) (P : Pieces X) : Pieces ↥Z where
  parts := P.parts.image (fun E => (Subtype.val : ↥Z → X) ⁻¹' E)
  pairwiseDisjoint := by
    intro E hE F hF ne
    obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp hF
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (P.pairwiseDisjoint hE' hF'
        (fun e => ne (congrArg (fun s => (Subtype.val : ↥Z → X) ⁻¹' s) e))) hx hy
  covers x := by
    obtain ⟨E, hE, hx⟩ := P.covers x.val
    exact ⟨_, Finset.mem_image.mpr ⟨E, hE, rfl⟩, hx⟩

open Classical in
omit [TopologicalSpace X] in
theorem Pieces.restrict_mono {P Q : Pieces X} (h : P ≤ Q) (Z : Set X) :
    Pieces.restrict Z P ≤ Pieces.restrict Z Q := by
  intro E hE
  obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨D', hD', hsub⟩ := h E' hE'
  exact ⟨_, Finset.mem_image.mpr ⟨D', hD', rfl⟩, Set.preimage_mono hsub⟩

/-- Restriction of a refinement: the trace partition refines the trace of the base. -/
def AdaptedPartition.restrictSource (R : Type) [CommRing R] [TopologicalSpace X]
    (A : AdaptedPartition R X) (Z : Set X) :
    A.Refines →o {T : Pieces ↥Z // Pieces.restrict Z A.base ≤ T} :=
  ⟨fun P => ⟨Pieces.restrict Z P.val, Pieces.restrict_mono P.property Z⟩,
    fun _ _ h => Pieces.restrict_mono h Z⟩

/-- 待证 (闭子空间与限制系数): for a closed subspace `Z`, the restricted coefficients carry an
adapted partition whose base is the restriction of `A.base`, and the inclusion of `Z` admits a lift
over the restriction of refinements, whose vertex maps take each nonempty trace back to a piece with
that trace. The parent card uses `L.pushforward R : localSteenrod R A' ⟶ localSteenrod R A` for the
relative cone. Existence is asserted separately from the construction. -/
def RestrictedModelStatement (R : Type) [CommRing R] : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (A : AdaptedPartition R X) (Z : Set X), IsClosed Z →
    ∃ (coeff : LocalModuleSheaf R ↥Z)
      (model : ↥(Pieces.restrict Z A.base).parts → ModuleCat.{0} R)
      (chart : ∀ a : ↥(Pieces.restrict Z A.base).parts,
        StalkChart coeff.presheaf (closure a.val) (model a))
      (descent : ∀ a b x y (ha : x ∈ closure a.val) (hb : x ∈ closure b.val)
        (ka : y ∈ closure a.val) (kb : y ∈ closure b.val),
        ((chart a).coord x ha).symm ≪≫ (chart b).coord x hb =
          ((chart a).coord y ka).symm ≪≫ (chart b).coord y kb),
      ∃ L : LocalLift R
          (⟨coeff, Pieces.restrict Z A.base, model, chart, descent⟩ : AdaptedPartition R ↥Z) A
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥Z, X))) (AdaptedPartition.restrictSource R A Z),
        ∀ (P : A.Refines) (v : ↥(Pieces.restrict Z P.val).parts), v.val.Nonempty →
          (Subtype.val : ↥Z → X) ⁻¹' ((L.arrow P).vertex v).val = v.val

end ImplicitAtlas.Full.SA
end

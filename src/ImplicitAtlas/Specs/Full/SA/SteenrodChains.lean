import ImplicitAtlas.Specs.Full.SA.LocalNerveSystem
import ImplicitAtlas.Specs.Full.SA.RelativeSteenrodCone

/-!
# Steenrod chains (Pardon, Appendix A, p.133, (A.9.9)–(A.9.10), Def. A.9.11)

* Constant coefficients: `SteenrodH R X d` is the homology in chain degree `(-d : ℤ)` of the
  derived inverse limit `derivedLimit (nerveSystem R X)` of (A.9.9) (SA02, SA03); the chain
  complex is chain indexed, so every homology degree is an integer and `H_d = H_{-d}`.
  The per-piece basis is `nerveBasis` (SA03, re-exported by the import) and the pushforward
  of a continuous map is `steenrodPush` (SA03); `steenrodPushH` is its action on homology.
* Relative model (Def. A.9.11): `relativeSteenrodChainsH` is the homology of the mapping cone
  of the pushforward along the inclusion of a subspace, with the absolute-to-relative map,
  the connecting map and the long exact sequence of the pair.
* Locally constant coefficients (Def. A.9.11): `localSteenrod`/`localSteenrodH` (SA04W,
  re-exported) and the relative local model `relativeLocalSteenrodH`.  All remaining claims
  of the appendix (existence and independence of the pushforward, functoriality, the
  comparison under a change of trivialization, compatibility with the constant model, the
  relative model over a closed subspace, and the finite CW identification) are collected, as
  propositions and not as hypotheses of definitions, in `SteenrodChainsStatement`.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R]

/-! ### 常系数 Steenrod 链 (A.9.9) -/

/-- Def. A.9.11 (A.9.9): Steenrod homology of `X` in degree `d` with constant coefficients
`R`, the homology of the derived inverse limit of the partition nerves.  The complex `C•(X)`
is chain indexed, so `H_d = H_{-d}` and every degree is an integer. -/
def SteenrodH (X : Type) [TopologicalSpace X] (d : ℤ) : ModuleCat.{0} R :=
  (derivedLimit (nerveSystem R X)).homology (-d)

/-- `SteenrodH` is literally the homology of the derived inverse limit. -/
theorem SteenrodH_eq (X : Type) [TopologicalSpace X] (d : ℤ) :
    SteenrodH R X d = (derivedLimit (nerveSystem R X)).homology (-d) := rfl

/-- Def. A.9.11: the covariant pushforward on Steenrod homology induced by a continuous map
`f : X → Y` (the map `f⋆` of (A.9.9), induced by pulling partitions back along `f`). -/
def steenrodPushH {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) (d : ℤ) : SteenrodH R X d ⟶ SteenrodH R Y d :=
  HomologicalComplex.homologyMap (steenrodPush R f) (-d)

/-- Functoriality: the identity map acts trivially. -/
theorem steenrodPushH_id (X : Type) [TopologicalSpace X] (d : ℤ) :
    steenrodPushH R (ContinuousMap.id X) d = 𝟙 _ := by
  unfold steenrodPushH
  rw [steenrodPush_id R X, HomologicalComplex.homologyMap_id]
  rfl

/-- Functoriality: the pushforward composes (A.9.11). -/
theorem steenrodPushH_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : ContinuousMap X Y) (g : ContinuousMap Y Z) (d : ℤ) :
    steenrodPushH R (g.comp f) d = steenrodPushH R f d ≫ steenrodPushH R g d := by
  unfold steenrodPushH
  rw [steenrodPush_comp R f g, HomologicalComplex.homologyMap_comp]

/-! ### 相对模型：映射锥与连接映射 (Def. A.9.11) -/

/-- The inclusion of a subspace `Z ⊆ X` (a closed subspace in the relative theory). -/
def steenrodSubspaceInclusion {X : Type} [TopologicalSpace X] (Z : Set X) :
    ContinuousMap ↥Z X :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Def. A.9.11: relative Steenrod homology of the pair `(X, Z)`, the homology of the
mapping cone of the pushforward along the inclusion. -/
def relativeSteenrodChainsH {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    ModuleCat.{0} R :=
  relativeSteenrodH R (steenrodPush R (steenrodSubspaceInclusion Z)) d

/-- The canonical map from absolute to relative Steenrod homology. -/
def steenrodChainsToRelative {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    SteenrodH R X d ⟶ relativeSteenrodChainsH R Z d :=
  steenrodToRelative R (steenrodPush R (steenrodSubspaceInclusion Z)) d

/-- Def. A.9.11: the connecting map of the pair `(X, Z)`, of degree one. -/
def steenrodChainsConnecting {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    relativeSteenrodChainsH R Z d ⟶ SteenrodH R ↥Z (d-1) :=
  steenrodConnecting R (steenrodPush R (steenrodSubspaceInclusion Z)) d

/-- Long exact sequence of the pair `(X, Z)`: absolute part. -/
theorem steenrodChains_exact_absolute {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    ∃ z : steenrodPushH R (steenrodSubspaceInclusion Z) d ≫ steenrodChainsToRelative R Z d = 0,
      (ShortComplex.mk _ _ z).Exact :=
  steenrod_exact_absolute R (steenrodPush R (steenrodSubspaceInclusion Z)) d

/-- Long exact sequence of the pair `(X, Z)`: relative part. -/
theorem steenrodChains_exact_relative {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    ∃ z : steenrodChainsToRelative R Z d ≫ steenrodChainsConnecting R Z d = 0,
      (ShortComplex.mk _ _ z).Exact :=
  steenrod_exact_relative R (steenrodPush R (steenrodSubspaceInclusion Z)) d

/-- Long exact sequence of the pair `(X, Z)`: subspace part in degree `d - 1`. -/
theorem steenrodChains_exact_subspace {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    ∃ z : steenrodChainsConnecting R Z d ≫ steenrodPushH R (steenrodSubspaceInclusion Z) (d-1) = 0,
      (ShortComplex.mk _ _ z).Exact :=
  steenrod_exact_subspace R (steenrodPush R (steenrodSubspaceInclusion Z)) d

/-! ### 局部常值系数模型的相对部分 (Def. A.9.11) -/

/-- Def. A.9.11: relative local Steenrod homology, the homology of the mapping cone of a
derived pushforward of `LocalLift`; for the inclusion of a closed subspace the lift is
produced by `RestrictedModelStatement`. -/
def relativeLocalSteenrodH {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : AdaptedPartition R X} {B : AdaptedPartition R Y} {f : ContinuousMap X Y}
    {src : B.Refines →o A.Refines} (L : LocalLift R A B f src) (d : ℤ) : ModuleCat.{0} R :=
  relativeSteenrodH R (L.pushforward R) d

/-! ### 汇总陈述 -/

/-- (A.9.9)–(A.9.11), constant coefficients and the relative model: the per-piece basis, the
functoriality of the pushforward and the long exact sequence of a pair.  These conjuncts are
proved in `Impl/Full/SA/SteenrodChains/Basic.lean`. -/
def SteenrodChainsConstantStatement (R : Type) [CommRing R] : Prop :=
  (∀ {X : Type} [TopologicalSpace X] (P : Pieces X) (p : ℕ),
      Nonempty (((nerveSystem R X).obj P).X (-(p : ℤ)) ≃ₗ[R] (nerveFaces P p →₀ R))) ∧
  (∀ {X : Type} [TopologicalSpace X] (d : ℤ),
      steenrodPushH R (ContinuousMap.id X) d = 𝟙 _) ∧
  (∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : ContinuousMap X Y) (g : ContinuousMap Y Z) (d : ℤ),
      steenrodPushH R (g.comp f) d = steenrodPushH R f d ≫ steenrodPushH R g d) ∧
  (∀ {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ),
      ∃ z₁ : steenrodPushH R (steenrodSubspaceInclusion Z) d ≫
          steenrodChainsToRelative R Z d = 0,
      ∃ z₂ : steenrodChainsToRelative R Z d ≫ steenrodChainsConnecting R Z d = 0,
      ∃ z₃ : steenrodChainsConnecting R Z d ≫
          steenrodPushH R (steenrodSubspaceInclusion Z) (d-1) = 0,
        (ShortComplex.mk _ _ z₁).Exact ∧ (ShortComplex.mk _ _ z₂).Exact ∧
          (ShortComplex.mk _ _ z₃).Exact)

/-- Def. A.9.11, locally constant coefficients (SA04W): existence and choice-independence of
the pushforward, its functoriality, the comparison under a change of trivialization (A.9.6,
cofinal zig-zag, essentially unique up to quasi-isomorphism), the compatibility with the
constant model, and the relative model over a closed subspace. -/
def SteenrodLocalStatement (R : Type) [CommRing R] : Prop :=
  TransportSquareStatement R ∧ LocalLiftExistenceStatement R ∧
    LocalPushIndependentStatement R ∧ LocalPushCompStatement R ∧
    (∀ (X : Type) [TopologicalSpace X], BaseChangeStatement R X) ∧
    (∀ (X : Type) [TopologicalSpace X], ChangeTrivializationExistenceStatement R X) ∧
    (∀ (X : Type) [TopologicalSpace X], ConstantModelStatement R X) ∧
    RestrictedModelStatement R

/-- The unaugmented singular chain complex of `X` with coefficients in `R`: the alternating
face map complex of the free `R`-modules on the singular simplices (the model of the upstream
project `VirtualFundamentalClass`). -/
def singularChainComplex (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} R) ℕ :=
  ((TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (ModuleCat.free R) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _).obj (TopCat.of X))

/-- Ordinary singular homology of `X` with coefficients in `R`, in degree `k : ℕ`. -/
def singularH (X : Type) [TopologicalSpace X] (k : ℕ) : ModuleCat.{0} R :=
  (singularChainComplex R X).homology k

/-- A topological space is a *finite CW complex* if it is homeomorphic to a skeleton `K.sk n₀`
of a Mathlib `CWComplex` (presented by its sequence of skeletons) with only finitely many cells:
finitely many cells are attached in each dimension below `n₀`, and none from dimension `n₀` on.
Such a space is compact; an infinite discrete space is not a finite CW complex. -/
def IsFiniteCWComplex (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (K : CWComplex) (n₀ : ℕ),
    Nonempty (X ≃ₜ (K.sk n₀ : Type)) ∧
      (∀ n < n₀, Finite (K.attachCells n).cells) ∧ ∀ n ≥ n₀, IsEmpty (K.attachCells n).cells

/-- A.9 (p.129): Steenrod homology coincides with singular homology on finite CW complexes
(`IsFiniteCWComplex`).  The identification is asserted only under this
hypothesis. -/
def SteenrodFiniteCWStatement (R : Type) [CommRing R] : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsFiniteCWComplex X → ∀ k : ℕ,
    Nonempty (SteenrodH R X k ≃ₗ[R] singularH R X k)

/-- The card's summary statement: the constant-coefficient and relative parts (proved), the
locally constant model (SA04W statements) and the finite CW identification. -/
def SteenrodChainsStatement (R : Type) [CommRing R] : Prop :=
  SteenrodChainsConstantStatement R ∧ SteenrodLocalStatement R ∧ SteenrodFiniteCWStatement R

end ImplicitAtlas.Full.SA
end

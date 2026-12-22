import Mathlib
import VirtualFundamentalClass.Specs.BundleOrientation
import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.SA.ThomEuler.Standard

/-!
# SA06B · Pardon, Definition 5.3.2 and Remark 5.3.3 (arXiv:1309.2370v6, pp. 44–45)

Orientation local system `o_E` of a rank `r` real vector bundle, relative Čech cohomology with
local coefficients, the characterisation of the Thom class, and the Euler class with and without
compact support.  Definitions are constructed here; claims which still need a proof are recorded
as `…Statement : Prop` and are nowhere assumed.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Bundle
open scoped DirectSum Topology

noncomputable section
namespace ImplicitAtlas.Full.SA

/-! ## The support of a section (used by the parent card) -/

section Support
variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]

/-- `s⁻¹(Z)`; for a section of a bundle and the zero section `Z` this is the zero set. -/
def sectionSupport (Z : Set Y) (s : C(B, Y)) : Set B := s ⁻¹' Z

/-- The map of the complements `B ∖ s⁻¹(Z) → Y ∖ Z` induced by `s`. -/
def relativeSection (Z : Set Y) (s : C(B, Y)) :
    C(↥((sectionSupport Z s)ᶜ : Set B), ↥(Zᶜ : Set Y)) :=
  ⟨fun x => ⟨s x.val, x.property⟩, (s.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A homotopy `H` has compact zero track over the unit interval. -/
def compactZeroTrack (Z : Set Y) (H : C(B × ℝ, Y)) : Prop :=
  IsCompact {y : B × ℝ | y.2 ∈ Set.Icc (0 : ℝ) 1 ∧ H y ∈ Z}

end Support

/-! ## The sheaf of locally constant functions -/

section Constant
variable {R : Type} [CommRing R] {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- Locally constant `M`-valued functions on an open set. -/
def locallyConstantSections (M : ModuleCat.{0} R) (U : Opens X) : Submodule R (U → M) where
  carrier := {f | IsLocallyConstant f}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' hf hg := hf.comp₂ hg (· + ·)
  smul_mem' a _ hf := hf.comp (a • ·)

/-- The constant local system with value `M`, in its concrete model by functions. -/
def locallyConstantOpen (X : Type) [TopologicalSpace X] (M : ModuleCat.{0} R) :
    HA.OpenModule R X where
  obj U := ModuleCat.of R (locallyConstantSections M U)
  res U V h := ModuleCat.ofHom
    { toFun := fun f => ⟨fun x => f.1 (Set.inclusion h x),
        f.2.comp_continuous (continuous_inclusion h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

/-- Pullback of locally constant functions along a continuous map. -/
def locallyConstantPull (M : ModuleCat.{0} R) (k : C(Z, X)) :
    (locallyConstantOpen X M).Hom (HA.directOpen k (locallyConstantOpen Z M)) where
  app U := ModuleCat.ofHom
    { toFun := fun f => ⟨fun z => f.1 ⟨k z.1, z.2⟩,
        f.2.comp_continuous ((k.continuous.comp continuous_subtype_val).subtype_mk _)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

end Constant

/-! ## Orientation of a fibre: the local homology `H_r(V, V ∖ 0)` -/

section Fibre
variable (R : Type) [CommRing R] (r : ℕ)

/-- The origin as a compact subset. -/
def originCompact (V : Type) [AddCommGroup V] [TopologicalSpace V] : KSet V :=
  ⟨{0}, isCompact_singleton⟩

/-- `o_V := H_r(V, V ∖ 0; R)` (Definition A.6.2 at the origin). -/
def vectorOrientation (V : Type) [AddCommGroup V] [TopologicalSpace V] : ModuleCat.{0} R :=
  HA.localOrientation R r (originCompact V)

/-- A linear homeomorphism transports local orientations. -/
def orientationMap {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W) :
    vectorOrientation R r V ⟶ vectorOrientation R r W :=
  HomologicalComplex.homologyMap
    (HA.pairMap R ({0} : Set V)ᶜ ({0} : Set W)ᶜ ⟨L, L.continuous⟩
      (fun x hx h => hx (L.injective (h.trans (map_zero L).symm)))) r

/-- The orientation module of the model fibre `ℝ^r`. -/
abbrev modelOrientation : ModuleCat.{0} R := vectorOrientation R r (VFC.Rn r)

/-- The class of the standard simplex, the generator of `o_{ℝ^r}` for the standard basis. -/
def standardGenerator : modelOrientation R r :=
  (HA.singularPair R ({0}ᶜ : Set (VFC.Rn r))).homologyπ r
    (Classical.choose (exists_standardCycle R r))

theorem standardGenerator_bijective :
    Function.Bijective (fun a : R => a • standardGenerator R r) :=
  (Classical.choose_spec (exists_standardCycle R r)).2

/-- `o_{ℝ^r}` is free of rank one. -/
theorem modelOrientation_free : Nonempty (modelOrientation R r ≅ ModuleCat.of R R) :=
  ⟨((LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (standardGenerator R r))
    (standardGenerator_bijective R r)).symm).toModuleIso⟩

-- Below, `o_V` is only used as a module: keep the definitional unfolding into singular chains
-- out of elaboration.
attribute [irreducible] vectorOrientation

end Fibre

/-! ## The orientation local system of a vector bundle (Definition 5.3.2) -/

section Orientation
variable (R : Type) [CommRing R] (r : ℕ)
variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

/-- Transport of the orientation of the fibre to the model, in a linear local trivialization. -/
def fibreTransport
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet) :
    vectorOrientation R r (E b) ⟶ modelOrientation R r :=
  orientationMap R r (e.continuousLinearEquivAt ℝ b hb)

/-- A family of fibre orientations over `g : X → B` is locally constant in every trivialization
of the atlas. -/
def IsOrientationFamily {X : Type} [TopologicalSpace X] (g : C(X, B)) (U : Opens X)
    (σ : ∀ x : U, vectorOrientation R r (E (g x.1))) : Prop :=
  ∀ (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (x₀ : U), g x₀.1 ∈ e.baseSet →
    ∃ v : modelOrientation R r, ∀ᶠ x : U in 𝓝 x₀, ∀ h : g x.1 ∈ e.baseSet,
      (fibreTransport R r e (g x.1) h).hom (σ x) = v

/-- The module of locally constant families. -/
def orientationFamilies {X : Type} [TopologicalSpace X] (g : C(X, B)) (U : Opens X) :
    Submodule R (∀ x : U, vectorOrientation R r (E (g x.1))) where
  carrier := {σ | IsOrientationFamily R r g U σ}
  zero_mem' := by
    intro e _ x₀ _
    refine ⟨0, Filter.Eventually.of_forall fun x h => ?_⟩
    exact map_zero (fibreTransport R r e (g x.1) h).hom
  add_mem' := by
    intro σ τ hσ hτ e _ x₀ hx₀
    obtain ⟨v, hv⟩ := hσ e x₀ hx₀
    obtain ⟨w, hw⟩ := hτ e x₀ hx₀
    refine ⟨v + w, ?_⟩
    filter_upwards [hv, hw] with x h₁ h₂ h
    exact (map_add (fibreTransport R r e (g x.1) h).hom (σ x) (τ x)).trans
      (congrArg₂ (· + ·) (h₁ h) (h₂ h))
  smul_mem' := by
    intro a σ hσ e _ x₀ hx₀
    obtain ⟨v, hv⟩ := hσ e x₀ hx₀
    refine ⟨a • v, ?_⟩
    filter_upwards [hv] with x h₁ h
    exact (map_smul (fibreTransport R r e (g x.1) h).hom a (σ x)).trans
      (congrArg (a • ·) (h₁ h))

/-- `g⁻¹ o_E` in its concrete model: locally constant families of orientations of `E_{g x}`. -/
def orientationAlong {X : Type} [TopologicalSpace X] (g : C(X, B)) : HA.OpenModule R X where
  obj U := ModuleCat.of R (orientationFamilies R r (E := E) g U)
  res U V h := ModuleCat.ofHom
    { toFun := fun σ => ⟨fun x => σ.1 (Set.inclusion h x), by
        intro e _ x₀ hx₀
        obtain ⟨v, hv⟩ := σ.2 e (Set.inclusion h x₀) hx₀
        exact ⟨v, (continuous_inclusion h).continuousAt.eventually hv⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

/-- The orientation local system `o_E` on the base. -/
def orientationSheaf (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] : HA.OpenModule R B :=
  orientationAlong R r (E := E) (ContinuousMap.id B)

/-- `o_E` and its pullbacks are sheaves. -/
theorem orientationAlong_isSheaf {X : Type} [TopologicalSpace X] (g : C(X, B)) :
    HA.OpenSheafCondition (orientationAlong R r (E := E) g) := by
  intro A U s hs
  have cover : ∀ x : (⨆ a, U a : Opens X), ∃ a, x.1 ∈ U a := fun x => Opens.mem_iSup.mp x.2
  choose a ha using cover
  let t : ∀ x : (⨆ a, U a : Opens X), vectorOrientation R r (E (g x.1)) :=
    fun x => (s (a x)).1 ⟨x.1, ha x⟩
  have eqn (x : (⨆ a, U a : Opens X)) (j : A) (hx : x.1 ∈ U j) : t x = (s j).1 ⟨x.1, hx⟩ :=
    congrFun (congrArg Subtype.val (hs (a x) j)) ⟨x.1, ha x, hx⟩
  have ht : IsOrientationFamily R r g (⨆ a, U a) t := by
    intro e _ x₀ hx₀
    have hj := ha x₀
    obtain ⟨v, hv⟩ := (s (a x₀)).2 e ⟨x₀.1, hj⟩ hx₀
    refine ⟨v, ?_⟩
    have hle : U (a x₀) ≤ ⨆ a, U a := le_iSup U (a x₀)
    have hopen : Topology.IsOpenEmbedding (Set.inclusion hle) :=
      Topology.IsOpenEmbedding.inclusion hle
        ((U (a x₀)).2.preimage continuous_subtype_val)
    have key : ∀ᶠ x : (⨆ a, U a : Opens X) in 𝓝 (Set.inclusion hle ⟨x₀.1, hj⟩),
        ∀ h : g x.1 ∈ e.baseSet,
        (fibreTransport R r e (g x.1) h).hom (t x) = v := by
      rw [← hopen.map_nhds_eq, Filter.eventually_map]
      filter_upwards [hv] with y hy h
      rw [eqn (Set.inclusion hle y) (a x₀) y.2]
      exact hy h
    exact key
  refine ⟨⟨t, ht⟩, fun j => ?_, fun t' ht' => ?_⟩
  · apply Subtype.ext
    funext x
    exact eqn ⟨x.1, le_iSup U j x.2⟩ j x.2
  · apply Subtype.ext
    funext x
    exact (congrFun (congrArg Subtype.val (ht' (a x))) ⟨x.1, ha x⟩).trans (eqn x (a x) (ha x)).symm

/-- Pullback of families along a continuous map. -/
def orientationPull {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (g : C(X, B))
    (f : C(Z, X)) :
    (orientationAlong R r (E := E) g).Hom
      (HA.directOpen f (orientationAlong R r (E := E) (g.comp f))) where
  app U := ModuleCat.ofHom
    { toFun := fun σ => ⟨fun z => σ.1 ⟨f z.1, z.2⟩, by
        intro e _ z₀ hz₀
        obtain ⟨v, hv⟩ := σ.2 e ⟨f z₀.1, z₀.2⟩ hz₀
        refine ⟨v, ?_⟩
        have hc : Continuous fun z : (⟨f ⁻¹' U.unop.1, U.unop.2.preimage f.continuous⟩ :
            Opens Z) => (⟨f z.1, z.2⟩ : U.unop) :=
          (f.continuous.comp continuous_subtype_val).subtype_mk _
        exact hc.continuousAt.eventually hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The comparison of `o_E` with the constant local system in a local trivialization. -/
def trivializationCoeff {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (g : C(X, B)) (f : C(Z, X)) (hf : ∀ z, g (f z) ∈ e.baseSet) :
    (orientationAlong R r (E := E) g).Hom
      (HA.directOpen f (locallyConstantOpen Z (modelOrientation R r))) where
  app U := ModuleCat.ofHom
    { toFun := fun σ => ⟨fun z =>
        (fibreTransport R r e (g (f z.1)) (hf z.1)).hom (σ.1 ⟨f z.1, z.2⟩), by
        change IsLocallyConstant fun z : (⟨f ⁻¹' U.unop.1,
            U.unop.2.preimage f.continuous⟩ : Opens Z) =>
          (fibreTransport R r e (g (f z.1)) (hf z.1)).hom (σ.1 ⟨f z.1, z.2⟩)
        rw [IsLocallyConstant.iff_eventually_eq]
        intro z₀
        obtain ⟨v, hv⟩ := σ.2 e ⟨f z₀.1, z₀.2⟩ (hf z₀.1)
        have hc : Continuous fun z : (⟨f ⁻¹' U.unop.1, U.unop.2.preimage f.continuous⟩ :
            Opens Z) => (⟨f z.1, z.2⟩ : U.unop) :=
          (f.continuous.comp continuous_subtype_val).subtype_mk _
        have h₀ := hv.self_of_nhds (hf z₀.1)
        filter_upwards [hc.continuousAt.eventually hv] with z hz
        exact (hz (hf z.1)).trans h₀.symm⟩
      map_add' := fun σ τ => by
        apply Subtype.ext
        funext z
        exact map_add (fibreTransport R r e (g (f z.1)) (hf z.1)).hom _ _
      map_smul' := fun a σ => by
        apply Subtype.ext
        funext z
        exact map_smul (fibreTransport R r e (g (f z.1)) (hf z.1)).hom a _ }
  naturality _ _ _ := rfl

/-! ### Claims about `o_E` -/

/-- The stalk of `g⁻¹ o_E` at `x` is the orientation module of the fibre `E_{g x}`. -/
def OrientationStalkStatement {X : Type} [TopologicalSpace X] (g : C(X, B)) : Prop :=
  ∀ x : X,
    (∀ v : vectorOrientation R r (E (g x)), ∃ (U : Opens X) (hx : x ∈ U)
      (σ : orientationFamilies R r (E := E) g U), σ.1 ⟨x, hx⟩ = v) ∧
    ∀ (U : Opens X) (σ : orientationFamilies R r (E := E) g U) (hx : x ∈ U),
      σ.1 ⟨x, hx⟩ = 0 → ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
        (orientationAlong R r (E := E) g).res U V h σ = 0

/-- `o_E` is a local system of rank one, in the sense of the local coefficient card. -/
def OrientationLocallyConstantStatement (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] :
    Prop :=
  ∀ b : B, ∃ U : Opens B, b ∈ U ∧
    Nonempty ((HA.restrictOpen (orientationSheaf R r E) U).diagram ≅
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram)

/-- Over a trivializing open set, transport is an isomorphism onto the constant system. -/
def OrientationTrivializationStatement {X : Type} [TopologicalSpace X] (g : C(X, B)) : Prop :=
  ∀ (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (W : Opens X) (hW : ∀ x ∈ W, g x ∈ e.baseSet),
    Function.Bijective
      ((trivializationCoeff R r e (g.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (ContinuousMap.id W) (fun z => hW z.1 z.2)).app (op ⊤)).hom

/-- The sheaf inverse image `f⁻¹ o_E` (A.3.5) agrees with the concrete model, by the map which
pulls a section of `o_E` back pointwise. -/
def OrientationPullbackStatement {X : Type} [TopologicalSpace X] (f : C(X, B)) : Prop :=
  ∃ φ : (HA.inverseOpen f (orientationSheaf R r E)).diagram ≅
      (orientationAlong R r (E := E) f).diagram,
    ∀ (U : Opens X) (V : Opens B) (h : f '' U.1 ⊆ V.1)
      (σ : (orientationSheaf R r E).obj V) (x : U),
      (φ.hom.app (op U)
        (HA.inverseOpenSection f (orientationSheaf R r E) U V h σ)).1 x =
        (show orientationFamilies R r (E := E) (ContinuousMap.id B) V from σ).1
          ⟨f x.1, h ⟨x.1, x.2, rfl⟩⟩

end Orientation

/-! ## Relative Čech cohomology with local coefficients -/

section Relative

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cover of `X` together with a subfamily covering the open set `A`. -/
structure PairCover (X : Type) [TopologicalSpace X] (A : Opens X) where
  cover : HA.OpenCechCover X
  sub : Set cover.ι
  sub_le : ∀ a ∈ sub, cover.set a ≤ A
  sub_covers : ∀ x ∈ A, ∃ a ∈ sub, x ∈ cover.set a

/-- Add to a cover the members `U_a ∩ A`, for `a` in a family `T` covering `A`. -/
def PairCover.adjoin (V : HA.OpenCechCover X) (A : Opens X) (T : Set V.ι)
    (hT : ∀ x ∈ A, ∃ a ∈ T, x ∈ V.set a) : PairCover X A where
  cover :=
    { ι := V.ι ⊕ T
      set := Sum.elim V.set (fun a => V.set a.1 ⊓ A)
      covers := fun x => (V.covers x).elim fun a ha => ⟨Sum.inl a, ha⟩ }
  sub := Set.range Sum.inr
  sub_le := by
    rintro _ ⟨a, rfl⟩
    exact inf_le_right
  sub_covers x hx := by
    obtain ⟨a, ha, hxa⟩ := hT x hx
    exact ⟨Sum.inr ⟨a, ha⟩, ⟨_, rfl⟩, hxa, hx⟩

/-- The preimage of an open set, in the form used by `HA.directOpen`. -/
def preOpen (f : C(X, Y)) (U : Opens Y) : Opens X := ⟨f ⁻¹' U.1, U.2.preimage f.continuous⟩

/-- The identity coefficient map. -/
def idCoeff (F : HA.OpenModule R X) : F.Hom (HA.directOpen (ContinuousMap.id X) F) where
  app U := 𝟙 (F.obj U.unop)
  naturality U V i := by
    exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {F : HA.OpenModule R X} {G : HA.OpenModule R Y}

theorem le_preOpen_patch (f : C(X, Y)) {V : HA.OpenCechCover Y} {W : HA.OpenCechCover X}
    (g : W.ι → V.ι) (hg : ∀ b, W.set b ≤ preOpen f (V.set (g b))) {n : ℕ} (t : Fin n → W.ι) :
    HA.cechPatch W t ≤ preOpen f (HA.cechPatch V (g ∘ t)) :=
  fun _ hx i => hg (t i) (hx i)

/-- The map of Čech cochains induced by a map of spaces, a map of indices and a map of
coefficients. -/
def pairPull (f : C(X, Y)) (φ : G.Hom (HA.directOpen f F)) (V : HA.OpenCechCover Y)
    (W : HA.OpenCechCover X) (g : W.ι → V.ι) (hg : ∀ b, W.set b ≤ preOpen f (V.set (g b)))
    (p : ℕ) : HA.CechCochains G V p →ₗ[R] HA.CechCochains F W p where
  toFun c t := (F.res (preOpen f (HA.cechPatch V (g ∘ t))) (HA.cechPatch W t)
      (le_preOpen_patch f g hg t)).hom ((φ.app (op (HA.cechPatch V (g ∘ t)))).hom (c (g ∘ t)))
  map_add' c c' := by
    funext t
    simp only [Pi.add_apply, map_add]
  map_smul' a c := by
    funext t
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

theorem coeff_res (f : C(X, Y)) (φ : G.Hom (HA.directOpen f F)) {U V : Opens Y} (h : V ≤ U)
    (x : G.obj U) :
    (φ.app (op V)).hom ((G.res U V h).hom x) =
      (F.res (preOpen f U) (preOpen f V) (fun _ hz => h hz)).hom ((φ.app (op U)).hom x) :=
  HA.ModuleDiagram.hom_res_apply φ h x

theorem pairPull_d (f : C(X, Y)) (φ : G.Hom (HA.directOpen f F)) (V : HA.OpenCechCover Y)
    (W : HA.OpenCechCover X) (g : W.ι → V.ι) (hg : ∀ b, W.set b ≤ preOpen f (V.set (g b)))
    (p : ℕ) (c : HA.CechCochains G V p) :
    HA.cechD F W p (pairPull f φ V W g hg p c) =
      pairPull f φ V W g hg (p + 1) (HA.cechD G V p c) := by
  funext t
  change ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      (F.res _ _ _).hom ((F.res _ _ _).hom ((φ.app _).hom (c (g ∘ (t ∘ i.succAbove))))) =
    (F.res _ _ _).hom ((φ.app _).hom (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      (G.res _ _ _).hom (c ((g ∘ t) ∘ i.succAbove))))
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [coeff_res f φ]
  exact (F.res_res_apply _ _ _).trans (F.res_res_apply _ _ _).symm

theorem pairPull_alt (f : C(X, Y)) (φ : G.Hom (HA.directOpen f F)) (V : HA.OpenCechCover Y)
    (W : HA.OpenCechCover X) (g : W.ι → V.ι) (hg : ∀ b, W.set b ≤ preOpen f (V.set (g b)))
    (p : ℕ) (c : HA.CechCochains G V p) (hc : c ∈ HA.cechAlt G V p) :
    pairPull f φ V W g hg p c ∈ HA.cechAlt F W p := by
  refine ⟨fun t ht => ?_, fun σ t => ?_⟩
  · have hgt : ¬ Function.Injective (g ∘ t) := fun h => ht h.of_comp
    change (F.res _ _ _).hom ((φ.app _).hom (c (g ∘ t))) = 0
    rw [hc.1 _ hgt, map_zero, map_zero]
  · change (F.res _ _ _).hom ((F.res _ _ _).hom ((φ.app _).hom (c ((g ∘ t) ∘ σ)))) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (F.res _ _ _).hom ((φ.app _).hom (c (g ∘ t)))
    have h := hc.2 σ (g ∘ t)
    rw [← map_zsmul (F.res _ _ _).hom, ← map_zsmul (φ.app _).hom, ← h]
    refine (F.res_res_apply _ _ _).trans ?_
    exact (F.res_res_apply _ _ _).symm.trans
      (congrArg (fun w => (F.res _ _ _).hom w) (coeff_res f φ _ _).symm)

/-- Cochains vanishing on all tuples of indices from the subfamily. -/
def relVanishing (F : HA.OpenModule R X) (V : HA.OpenCechCover X) (S : Set V.ι) (p : ℕ) :
    Submodule R (HA.CechCochains F V p) where
  carrier := {c | ∀ t, (∀ i, t i ∈ S) → c t = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb t ht := by rw [Pi.add_apply, ha t ht, hb t ht, add_zero]
  smul_mem' a c hc t ht := by rw [Pi.smul_apply, hc t ht, smul_zero]

/-- Relative alternating cocycles of one pair cover. -/
def relCocycles {A : Opens X} (F : HA.OpenModule R X) (V : PairCover X A) (p : ℕ) :
    Submodule R (HA.CechCochains F V.cover p) :=
  HA.cechCocycles F V.cover p ⊓ relVanishing F V.cover V.sub p

/-- Relative coboundaries of one pair cover. -/
def relCoboundaries {A : Opens X} (F : HA.OpenModule R X) (V : PairCover X A) :
    (p : ℕ) → Submodule R (HA.CechCochains F V.cover p)
  | 0 => ⊥
  | p + 1 => Submodule.map (HA.cechD F V.cover p)
      (HA.cechAlt F V.cover p ⊓ relVanishing F V.cover V.sub p)

/-- A map of pair covers over `f`: indices, inclusions and preservation of the subfamily. -/
structure PairCoverMap (f : C(X, Y)) {A : Opens X} {A' : Opens Y} (V : PairCover Y A')
    (W : PairCover X A) where
  toFun : W.cover.ι → V.cover.ι
  le : ∀ b, W.cover.set b ≤ preOpen f (V.cover.set (toFun b))
  maps_sub : ∀ b ∈ W.sub, toFun b ∈ V.sub

section Maps
variable {f : C(X, Y)} {A : Opens X} {A' : Opens Y} {V : PairCover Y A'} {W : PairCover X A}

/-- The cochain map of a map of pair covers. -/
def PairCoverMap.pull (m : PairCoverMap f V W) (φ : G.Hom (HA.directOpen f F)) (p : ℕ) :
    HA.CechCochains G V.cover p →ₗ[R] HA.CechCochains F W.cover p :=
  pairPull f φ V.cover W.cover m.toFun m.le p

theorem PairCoverMap.pull_vanishing (m : PairCoverMap f V W) (φ : G.Hom (HA.directOpen f F))
    (p : ℕ) (c : HA.CechCochains G V.cover p) (hc : c ∈ relVanishing G V.cover V.sub p) :
    m.pull φ p c ∈ relVanishing F W.cover W.sub p := by
  intro t ht
  change (F.res _ _ _).hom ((φ.app _).hom (c (m.toFun ∘ t))) = 0
  have h0 : c (m.toFun ∘ t) = 0 := hc _ (fun i => m.maps_sub _ (ht i))
  rw [h0, map_zero, map_zero]

theorem PairCoverMap.pull_cocycles (m : PairCoverMap f V W) (φ : G.Hom (HA.directOpen f F))
    (p : ℕ) (c : HA.CechCochains G V.cover p) (hc : c ∈ relCocycles G V p) :
    m.pull φ p c ∈ relCocycles F W p := by
  obtain ⟨⟨halt, hd⟩, hvan⟩ := hc
  refine ⟨⟨pairPull_alt f φ _ _ _ _ p c halt, ?_⟩, m.pull_vanishing φ p c hvan⟩
  change HA.cechD F W.cover p (pairPull f φ V.cover W.cover m.toFun m.le p c) = 0
  have hd' : HA.cechD G V.cover p c = 0 := hd
  rw [pairPull_d, hd', map_zero]

theorem PairCoverMap.pull_coboundaries (m : PairCoverMap f V W)
    (φ : G.Hom (HA.directOpen f F)) (p : ℕ) (c : HA.CechCochains G V.cover p)
    (hc : c ∈ relCoboundaries G V p) : m.pull φ p c ∈ relCoboundaries F W p := by
  cases p with
  | zero =>
    have h0 : c = 0 := (Submodule.mem_bot R).mp hc
    rw [h0, map_zero]
    exact zero_mem _
  | succ p =>
    obtain ⟨b, ⟨halt, hvan⟩, rfl⟩ := hc
    refine ⟨m.pull φ p b, ⟨pairPull_alt f φ _ _ _ _ p b halt, m.pull_vanishing φ p b hvan⟩, ?_⟩
    exact pairPull_d f φ _ _ _ _ p b

end Maps

/-- `⨁_V C^p(V; F)` over all pair covers. -/
def RelAmbient (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) : Type 1 :=
  ⨁ V : PairCover X A, HA.CechCochains F V.cover p

instance (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) : AddCommGroup (RelAmbient F A p) :=
  inferInstanceAs (AddCommGroup (⨁ V : PairCover X A, HA.CechCochains F V.cover p))

instance (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) : Module R (RelAmbient F A p) :=
  inferInstanceAs (Module R (⨁ V : PairCover X A, HA.CechCochains F V.cover p))

open Classical in
/-- Inclusion of the cochains of one pair cover. -/
def relIn (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) (V : PairCover X A) :
    HA.CechCochains F V.cover p →ₗ[R] RelAmbient F A p :=
  DirectSum.lof R (PairCover X A) (fun V => HA.CechCochains F V.cover p) V

/-- All relative cocycles. -/
def relZ (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) : Submodule R (RelAmbient F A p) :=
  ⨆ V : PairCover X A, Submodule.map (relIn F A p V) (relCocycles F V p)

/-- The relations of the direct limit: coboundaries and refinements. -/
def relB (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) : Submodule R (RelAmbient F A p) :=
  (⨆ V : PairCover X A, Submodule.map (relIn F A p V) (relCoboundaries F V p)) ⊔
  Submodule.span R {y | ∃ (V W : PairCover X A) (m : PairCoverMap (ContinuousMap.id X) V W)
    (z : HA.CechCochains F V.cover p), z ∈ relCocycles F V p ∧
    y = relIn F A p W (m.pull (idCoeff F) p z) - relIn F A p V z}

/-- `Ȟ^p(X, A; F)`: the direct limit over pair covers of relative Čech cohomology.  For the
closed set `Z = X ∖ A` this is the cohomology `H^p_Z(X; F)` with supports in `Z`, and for
`A = ∅` it is absolute cohomology. -/
abbrev RelCechH (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) : Type 1 :=
  ↥(relZ F A p) ⧸ (relB F A p).comap (relZ F A p).subtype

/-- The class of a relative cocycle of one pair cover. -/
def relClass (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) (V : PairCover X A)
    (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p) : RelCechH F A p :=
  Submodule.Quotient.mk ⟨relIn F A p V c, Submodule.mem_iSup_of_mem V ⟨c, hc, rfl⟩⟩

/-! ### Pullback along maps of pairs -/

section Pull
variable (f : C(X, Y)) {A : Opens X} {A' : Opens Y} (hf : ∀ x ∈ A, f x ∈ A')

/-- The preimage of a pair cover under a map of pairs. -/
def PairCover.comap (V : PairCover Y A') : PairCover X A :=
  PairCover.adjoin (V.cover.comap f) A V.sub (fun x hx => V.sub_covers (f x) (hf x hx))

/-- The tautological map from a pair cover to its preimage. -/
def PairCover.comapMap (V : PairCover Y A') : PairCoverMap f V (PairCover.comap f hf V) where
  toFun := Sum.elim id Subtype.val
  le := by
    rintro (a | a)
    · exact fun _ h => h
    · exact inf_le_left
  maps_sub := by
    rintro _ ⟨a, rfl⟩
    exact a.2

variable {f hf} in
/-- Preimages of pair covers are functorial for refinements. -/
def PairCoverMap.comap {V W : PairCover Y A'} (m : PairCoverMap (ContinuousMap.id Y) V W) :
    PairCoverMap (ContinuousMap.id X) (PairCover.comap f hf V) (PairCover.comap f hf W) where
  toFun := Sum.map m.toFun (fun a => ⟨m.toFun a.1, m.maps_sub _ a.2⟩)
  le := by
    rintro (b | b)
    · exact fun x hx => m.le b hx
    · exact fun x hx => ⟨m.le _ hx.1, hx.2⟩
  maps_sub := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, rfl⟩

theorem pairPull_index_congr (φ : G.Hom (HA.directOpen f F)) (V : HA.OpenCechCover Y)
    (W : HA.OpenCechCover X) (g g' : W.ι → V.ι) (hg : ∀ b, W.set b ≤ preOpen f (V.set (g b)))
    (hg' : ∀ b, W.set b ≤ preOpen f (V.set (g' b))) (e : g = g') (p : ℕ) :
    pairPull f φ V W g hg p = pairPull f φ V W g' hg' p := by
  subst e
  rfl

theorem comap_refine_square (φ : G.Hom (HA.directOpen f F)) {V W : PairCover Y A'}
    (m : PairCoverMap (ContinuousMap.id Y) V W) (p : ℕ) (z : HA.CechCochains G V.cover p) :
    (PairCover.comapMap f hf W).pull φ p (m.pull (idCoeff G) p z) =
      (m.comap (f := f) (hf := hf)).pull (idCoeff F) p
        ((PairCover.comapMap f hf V).pull φ p z) := by
  have hle : ∀ b, (PairCover.comap f hf W).cover.set b ≤
      preOpen f (V.cover.set (m.toFun ((PairCover.comapMap f hf W).toFun b))) :=
    fun b x hx => m.le _ ((PairCover.comapMap f hf W).le b hx)
  have left : (PairCover.comapMap f hf W).pull φ p (m.pull (idCoeff G) p z) =
      pairPull f φ V.cover (PairCover.comap f hf W).cover
        (m.toFun ∘ (PairCover.comapMap f hf W).toFun) hle p z := by
    funext t
    change (F.res _ _ _).hom ((φ.app _).hom ((G.res _ _ _).hom _)) = (F.res _ _ _).hom _
    rw [coeff_res f φ]
    exact F.res_res_apply _ _ _
  have right : (m.comap (f := f) (hf := hf)).pull (idCoeff F) p
        ((PairCover.comapMap f hf V).pull φ p z) =
      pairPull f φ V.cover (PairCover.comap f hf W).cover
        ((PairCover.comapMap f hf V).toFun ∘ (m.comap (f := f) (hf := hf)).toFun)
        (fun b x hx => (PairCover.comapMap f hf V).le _ ((m.comap (f := f) (hf := hf)).le b hx))
        p z := by
    funext t
    exact F.res_res_apply _ _ _
  rw [left, right]
  have e : m.toFun ∘ (PairCover.comapMap f hf W).toFun =
      (PairCover.comapMap f hf V).toFun ∘ (m.comap (f := f) (hf := hf)).toFun := by
    funext b
    cases b <;> rfl
  exact LinearMap.congr_fun (pairPull_index_congr f φ _ _ _ _ hle _ e p) z

open Classical in
/-- The map of pullback on the ambient modules. -/
def relPullAmbient (φ : G.Hom (HA.directOpen f F)) (p : ℕ) :
    RelAmbient G A' p →ₗ[R] RelAmbient F A p :=
  DirectSum.toModule R (PairCover Y A') (RelAmbient F A p) fun V =>
    relIn F A p (PairCover.comap f hf V) ∘ₗ (PairCover.comapMap f hf V).pull φ p

theorem relPullAmbient_in (φ : G.Hom (HA.directOpen f F)) (p : ℕ) (V : PairCover Y A')
    (c : HA.CechCochains G V.cover p) :
    relPullAmbient f hf φ p (relIn G A' p V c) =
      relIn F A p (PairCover.comap f hf V) ((PairCover.comapMap f hf V).pull φ p c) := by
  classical
  unfold relPullAmbient relIn
  exact DirectSum.toModule_lof (R := R) _ _

theorem relPullAmbient_cocycles (φ : G.Hom (HA.directOpen f F)) (p : ℕ) :
    ∀ z ∈ relZ G A' p, relPullAmbient f hf φ p z ∈ relZ F A p := by
  have h : relZ G A' p ≤ (relZ F A p).comap (relPullAmbient f hf φ p) := by
    refine iSup_le fun V => ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [Submodule.mem_comap, relPullAmbient_in]
    exact Submodule.mem_iSup_of_mem (PairCover.comap f hf V)
      ⟨_, (PairCover.comapMap f hf V).pull_cocycles φ p c hc, rfl⟩
  exact fun z hz => h hz

theorem relPullAmbient_relations (φ : G.Hom (HA.directOpen f F)) (p : ℕ) :
    ∀ z ∈ relB G A' p, relPullAmbient f hf φ p z ∈ relB F A p := by
  have h : relB G A' p ≤ (relB F A p).comap (relPullAmbient f hf φ p) := by
    refine sup_le (iSup_le fun V => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, hc, rfl⟩
      rw [Submodule.mem_comap, relPullAmbient_in]
      exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (PairCover.comap f hf V)
        ⟨_, (PairCover.comapMap f hf V).pull_coboundaries φ p c hc, rfl⟩)
    · rintro _ ⟨V, W, m, z, hz, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, relPullAmbient_in, relPullAmbient_in,
        comap_refine_square f hf φ m]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨PairCover.comap f hf V, PairCover.comap f hf W, m.comap, _,
          (PairCover.comapMap f hf V).pull_cocycles φ p z hz, rfl⟩)
  exact fun z hz => h hz

/-- `f^* : Ȟ^p(Y, A'; G) → Ȟ^p(X, A; F)` for a map of pairs with a coefficient map. -/
def relPull (φ : G.Hom (HA.directOpen f F)) (p : ℕ) : RelCechH G A' p →ₗ[R] RelCechH F A p :=
  HA.subQuotMap (relPullAmbient f hf φ p) (relPullAmbient_cocycles f hf φ p)
    (relPullAmbient_relations f hf φ p)

end Pull

/-! ### Forgetting the relative condition -/

open Classical in
/-- Inclusion of the cochains of one cover into the ambient module of A.4.3. -/
def openCechIn (F : HA.OpenModule R X) (p : ℕ) (V : HA.OpenCechCover X) :
    HA.CechCochains F V p →ₗ[R] HA.CechAmbient F p :=
  DirectSum.lof R (HA.OpenCechCover X) (fun V => HA.CechCochains F V p) V

open Classical in
/-- Forget the subfamily of a pair cover. -/
def toOpenAmbient (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) :
    RelAmbient F A p →ₗ[R] HA.CechAmbient F p :=
  DirectSum.toModule R (PairCover X A) (HA.CechAmbient F p) fun V =>
    openCechIn F p V.cover

theorem toOpenAmbient_in (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) (V : PairCover X A)
    (c : HA.CechCochains F V.cover p) :
    toOpenAmbient F A p (relIn F A p V c) = openCechIn F p V.cover c := by
  classical
  unfold toOpenAmbient relIn
  exact DirectSum.toModule_lof (R := R) _ _

theorem toOpenAmbient_cocycles (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) :
    ∀ z ∈ relZ F A p, toOpenAmbient F A p z ∈ HA.cechZ Set.univ F p := by
  have h : relZ F A p ≤ (HA.cechZ Set.univ F p).comap (toOpenAmbient F A p) := by
    refine iSup_le fun V => ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [Submodule.mem_comap, toOpenAmbient_in]
    exact Submodule.mem_iSup_of_mem V.cover
      (Submodule.mem_iSup_of_mem (Set.mem_univ _) ⟨c, hc.1, rfl⟩)
  exact fun z hz => h hz

theorem toOpenAmbient_relations (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) :
    ∀ z ∈ relB F A p, toOpenAmbient F A p z ∈ HA.cechRel Set.univ F p := by
  have h : relB F A p ≤ (HA.cechRel Set.univ F p).comap (toOpenAmbient F A p) := by
    refine sup_le (iSup_le fun V => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, hc, rfl⟩
      rw [Submodule.mem_comap, toOpenAmbient_in]
      refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem V.cover
        (Submodule.mem_iSup_of_mem (Set.mem_univ _) ⟨c, ?_, rfl⟩))
      cases p with
      | zero => exact hc
      | succ p => exact Submodule.map_mono inf_le_left hc
    · rintro _ ⟨V, W, m, z, hz, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, toOpenAmbient_in, toOpenAmbient_in]
      refine Submodule.mem_sup_right (Submodule.subset_span
        ⟨V.cover, W.cover, Set.mem_univ _, Set.mem_univ _,
          ⟨m.toFun, fun b => m.le b⟩, z, hz.1, ?_⟩)
      rfl
  exact fun z hz => h hz

/-- The natural map `Ȟ^p(X, A; F) → Ȟ^p(X; F)` into the Čech cohomology of A.4.3. -/
def toOpenCechH (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) :
    RelCechH F A p →ₗ[R] HA.openCechH F p :=
  HA.subQuotMap (toOpenAmbient F A p) (toOpenAmbient_cocycles F A p)
    (toOpenAmbient_relations F A p)

/-! ### Compact supports -/

section Compact
variable [T2Space X]

/-- The complement of a compact set. -/
def compactCompl (K : KSet X) : Opens X := ⟨K.1ᶜ, K.2.isClosed.isOpen_compl⟩

/-- Indices of the compactly supported direct limit. -/
abbrev CompactIndex (X : Type) [TopologicalSpace X] [T2Space X] :=
  Σ K : KSet X, PairCover X (compactCompl K)

/-- `⨁_{K, V} C^p(V; F)`. -/
def CompactAmbient (F : HA.OpenModule R X) (p : ℕ) : Type 1 :=
  ⨁ i : CompactIndex X, HA.CechCochains F i.2.cover p

instance (F : HA.OpenModule R X) (p : ℕ) : AddCommGroup (CompactAmbient F p) :=
  inferInstanceAs (AddCommGroup (⨁ i : CompactIndex X, HA.CechCochains F i.2.cover p))

instance (F : HA.OpenModule R X) (p : ℕ) : Module R (CompactAmbient F p) :=
  inferInstanceAs (Module R (⨁ i : CompactIndex X, HA.CechCochains F i.2.cover p))

open Classical in
/-- Inclusion of the cochains for one compact set and one pair cover. -/
def compactIn (F : HA.OpenModule R X) (p : ℕ) (i : CompactIndex X) :
    HA.CechCochains F i.2.cover p →ₗ[R] CompactAmbient F p :=
  DirectSum.lof R (CompactIndex X) (fun i => HA.CechCochains F i.2.cover p) i

/-- All compactly supported relative cocycles. -/
def compactZ (F : HA.OpenModule R X) (p : ℕ) : Submodule R (CompactAmbient F p) :=
  ⨆ i : CompactIndex X, Submodule.map (compactIn F p i) (relCocycles F i.2 p)

/-- Coboundaries, refinements and enlargements of the compact set. -/
def compactB (F : HA.OpenModule R X) (p : ℕ) : Submodule R (CompactAmbient F p) :=
  (⨆ i : CompactIndex X, Submodule.map (compactIn F p i) (relCoboundaries F i.2 p)) ⊔
  Submodule.span R {y | ∃ (i j : CompactIndex X) (_ : i.1.1 ⊆ j.1.1)
    (m : PairCoverMap (ContinuousMap.id X) i.2 j.2) (z : HA.CechCochains F i.2.cover p),
    z ∈ relCocycles F i.2 p ∧
    y = compactIn F p j (m.pull (idCoeff F) p z) - compactIn F p i z}

/-- `Ȟ^p_c(X; F) = colim_{K compact} Ȟ^p(X, X ∖ K; F)`. -/
abbrev CompactH (F : HA.OpenModule R X) (p : ℕ) : Type 1 :=
  ↥(compactZ F p) ⧸ (compactB F p).comap (compactZ F p).subtype

open Classical in
/-- The ambient map of `Ȟ^p(X, X ∖ K; F) → Ȟ^p_c(X; F)`. -/
def toCompactAmbient (F : HA.OpenModule R X) (p : ℕ) (K : KSet X) :
    RelAmbient F (compactCompl K) p →ₗ[R] CompactAmbient F p :=
  DirectSum.toModule R (PairCover X (compactCompl K)) (CompactAmbient F p) fun V =>
    compactIn F p ⟨K, V⟩

theorem toCompactAmbient_in (F : HA.OpenModule R X) (p : ℕ) (K : KSet X)
    (V : PairCover X (compactCompl K)) (c : HA.CechCochains F V.cover p) :
    toCompactAmbient F p K (relIn F _ p V c) = compactIn F p ⟨K, V⟩ c := by
  classical
  unfold toCompactAmbient relIn
  exact DirectSum.toModule_lof (R := R) _ _

theorem toCompactAmbient_cocycles (F : HA.OpenModule R X) (p : ℕ) (K : KSet X) :
    ∀ z ∈ relZ F (compactCompl K) p, toCompactAmbient F p K z ∈ compactZ F p := by
  have h : relZ F (compactCompl K) p ≤ (compactZ F p).comap (toCompactAmbient F p K) := by
    refine iSup_le fun V => ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [Submodule.mem_comap, toCompactAmbient_in]
    exact Submodule.mem_iSup_of_mem (⟨K, V⟩ : CompactIndex X) ⟨c, hc, rfl⟩
  exact fun z hz => h hz

theorem toCompactAmbient_relations (F : HA.OpenModule R X) (p : ℕ) (K : KSet X) :
    ∀ z ∈ relB F (compactCompl K) p, toCompactAmbient F p K z ∈ compactB F p := by
  have h : relB F (compactCompl K) p ≤ (compactB F p).comap (toCompactAmbient F p K) := by
    refine sup_le (iSup_le fun V => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, hc, rfl⟩
      rw [Submodule.mem_comap, toCompactAmbient_in]
      exact Submodule.mem_sup_left
        (Submodule.mem_iSup_of_mem (⟨K, V⟩ : CompactIndex X) ⟨c, hc, rfl⟩)
    · rintro _ ⟨V, W, m, z, hz, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, toCompactAmbient_in,
        toCompactAmbient_in]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨⟨K, V⟩, ⟨K, W⟩, Set.Subset.rfl, m, z, hz, rfl⟩)
  exact fun z hz => h hz

/-- `Ȟ^p(X, X ∖ K; F) → Ȟ^p_c(X; F)`. -/
def toCompactH (F : HA.OpenModule R X) (p : ℕ) (K : KSet X) :
    RelCechH F (compactCompl K) p →ₗ[R] CompactH F p :=
  HA.subQuotMap (toCompactAmbient F p K) (toCompactAmbient_cocycles F p K)
    (toCompactAmbient_relations F p K)

open Classical in
/-- Forget the compact support. -/
def compactForgetAmbient (F : HA.OpenModule R X) (p : ℕ) :
    CompactAmbient F p →ₗ[R] HA.CechAmbient F p :=
  DirectSum.toModule R (CompactIndex X) (HA.CechAmbient F p) fun i =>
    openCechIn F p i.2.cover

theorem compactForgetAmbient_in (F : HA.OpenModule R X) (p : ℕ) (i : CompactIndex X)
    (c : HA.CechCochains F i.2.cover p) :
    compactForgetAmbient F p (compactIn F p i c) = openCechIn F p i.2.cover c := by
  classical
  unfold compactForgetAmbient compactIn
  exact DirectSum.toModule_lof (R := R) _ _

theorem compactForgetAmbient_cocycles (F : HA.OpenModule R X) (p : ℕ) :
    ∀ z ∈ compactZ F p, compactForgetAmbient F p z ∈ HA.cechZ Set.univ F p := by
  have h : compactZ F p ≤ (HA.cechZ Set.univ F p).comap (compactForgetAmbient F p) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [Submodule.mem_comap, compactForgetAmbient_in]
    exact Submodule.mem_iSup_of_mem i.2.cover
      (Submodule.mem_iSup_of_mem (Set.mem_univ _) ⟨c, hc.1, rfl⟩)
  exact fun z hz => h hz

theorem compactForgetAmbient_relations (F : HA.OpenModule R X) (p : ℕ) :
    ∀ z ∈ compactB F p, compactForgetAmbient F p z ∈ HA.cechRel Set.univ F p := by
  have h : compactB F p ≤ (HA.cechRel Set.univ F p).comap (compactForgetAmbient F p) := by
    refine sup_le (iSup_le fun i => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, hc, rfl⟩
      rw [Submodule.mem_comap, compactForgetAmbient_in]
      refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem i.2.cover
        (Submodule.mem_iSup_of_mem (Set.mem_univ _) ⟨c, ?_, rfl⟩))
      cases p with
      | zero => exact hc
      | succ p => exact Submodule.map_mono inf_le_left hc
    · rintro _ ⟨i, j, _, m, z, hz, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, compactForgetAmbient_in,
        compactForgetAmbient_in]
      refine Submodule.mem_sup_right (Submodule.subset_span
        ⟨i.2.cover, j.2.cover, Set.mem_univ _, Set.mem_univ _,
          ⟨m.toFun, fun b => m.le b⟩, z, hz.1, ?_⟩)
      rfl
  exact fun z hz => h hz

/-- The natural map `Ȟ^p_c(X; F) → Ȟ^p(X; F)` forgetting supports. -/
def compactForget (F : HA.OpenModule R X) (p : ℕ) : CompactH F p →ₗ[R] HA.openCechH F p :=
  HA.subQuotMap (compactForgetAmbient F p) (compactForgetAmbient_cocycles F p)
    (compactForgetAmbient_relations F p)

theorem compactForget_toCompactH (F : HA.OpenModule R X) (p : ℕ) (K : KSet X)
    (x : RelCechH F (compactCompl K) p) :
    compactForget F p (toCompactH F p K x) = toOpenCechH F _ p x := by
  have h : compactForgetAmbient F p ∘ₗ toCompactAmbient F p K =
      toOpenAmbient F (compactCompl K) p := by
    classical
    refine DirectSum.linearMap_ext R fun V => LinearMap.ext fun c => ?_
    change compactForgetAmbient F p (toCompactAmbient F p K (relIn F _ p V c)) =
      toOpenAmbient F _ p (relIn F _ p V c)
    rw [toCompactAmbient_in, compactForgetAmbient_in, toOpenAmbient_in]
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun h z.1))

open Classical in
/-- The canonical cochain map from the supported-sections model of A.4.3 (`F_K`) to the relative
model: enlarge the cover by its traces on `X ∖ K` and forget that the cocycle is supported. -/
def compactCompareAmbient (F : HA.OpenModule R X) (p : ℕ) :
    HA.CompactCechAmbient F p →ₗ[R] CompactAmbient F p :=
  DirectSum.toModule R (KSet X × HA.OpenCechCover X) (CompactAmbient F p) fun KV =>
    compactIn F p ⟨KV.1, PairCover.adjoin KV.2 (compactCompl KV.1) Set.univ
        (fun x _ => (KV.2.covers x).imp fun _ h => ⟨Set.mem_univ _, h⟩)⟩ ∘ₗ
      pairPull (ContinuousMap.id X) (idCoeff F) KV.2 _ (Sum.elim id Subtype.val)
        (by
          rintro (a | a)
          · exact fun _ h => h
          · exact inf_le_left) p ∘ₗ
      HA.cechMap (HA.supportedInclusion F KV.1) (HA.CoverRefinement.refl KV.2) p

/-- Claim: the two models of compactly supported Čech cohomology agree on a locally compact
metrizable space. -/
def CompactComparisonStatement (F : HA.OpenModule R X) [LocallyCompactSpace X]
    [MetrizableSpace X] : Prop :=
  HA.OpenSheafCondition F → ∀ p : ℕ,
    HA.InducesIso (HA.compactCechZ F p) (HA.compactCechRel F p) (compactZ F p) (compactB F p)
      (compactCompareAmbient F p)

end Compact

end Relative

/-! ## The Thom class (Definition 5.3.2) -/

section Thom
variable (R : Type) [CommRing R] (r : ℕ)

/-- `ℝ^r ∖ 0`. -/
def punctured : Opens (VFC.Rn r) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The cover of `(ℝ^r, ℝ^r ∖ 0)` by the whole space and the `2r` open half spaces
`±x_i > 0`, the latter covering the punctured space. -/
@[reducible]
def halfSpaceCover : PairCover (VFC.Rn r) (punctured r) where
  cover :=
    { ι := Option (Fin r × Bool)
      set := fun a => match a with
        | none => ⊤
        | some (i, true) =>
            ⟨{v | 0 < v i}, isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous⟩
        | some (i, false) =>
            ⟨{v | v i < 0}, isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const⟩
      covers := fun _ => ⟨none, trivial⟩ }
  sub := Set.range some
  sub_le := by
    rintro _ ⟨⟨i, b⟩, rfl⟩ v hv (h : v = 0)
    subst h
    cases b
    · exact lt_irrefl (0 : ℝ) hv
    · exact lt_irrefl (0 : ℝ) hv
  sub_covers := by
    intro v hv
    have h0 : ∃ i, v i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (show v = 0 from PiLp.ext h)
    obtain ⟨i, hi⟩ := h0
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨some (i, false), ⟨_, rfl⟩, h⟩
    · exact ⟨some (i, true), ⟨_, rfl⟩, h⟩

/-- Constant functions, as a linear map into the locally constant sections. -/
def constantSections (U : Opens (VFC.Rn r)) :
    modelOrientation R r →ₗ[R] locallyConstantSections (modelOrientation R r) U where
  toFun a := ⟨fun _ => a, IsLocallyConstant.const a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The alternating cochain with value `g` on `(ℝ^r, x₁ > 0, …, x_r > 0)`. -/
def halfSpaceCochain (g : modelOrientation R r) :
    HA.CechCochains (locallyConstantOpen (VFC.Rn r) (modelOrientation R r))
      (halfSpaceCover r).cover r :=
  fun t => constantSections R r (HA.cechPatch (halfSpaceCover r).cover t)
    ((halfSpaceMatrix r t).det • g)

theorem halfSpaceCochain_mem (g : modelOrientation R r) :
    halfSpaceCochain R r g ∈
      relCocycles (locallyConstantOpen (VFC.Rn r) (modelOrientation R r)) (halfSpaceCover r) r := by
  have hzero (t : Fin (r + 1) → Option (Fin r × Bool)) (h0 : (halfSpaceMatrix r t).det = 0) :
      halfSpaceCochain R r g t = 0 := by
    unfold halfSpaceCochain
    rw [h0, zero_smul, map_zero]
  refine ⟨⟨⟨fun t ht => ?_, fun σ t => ?_⟩, ?_⟩, fun t ht => ?_⟩
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, t a = t b ∧ a ≠ b := by
      simp only [Function.Injective, not_forall] at ht
      obtain ⟨a, b, hab, hne⟩ := ht
      exact ⟨a, b, hab, hne⟩
    refine hzero t (Matrix.det_zero_of_column_eq hne fun k => ?_)
    change (if t a = halfSpaceTop r k then (1 : ℤ) else 0) =
      if t b = halfSpaceTop r k then 1 else 0
    rw [hab]
  · have h : (halfSpaceMatrix r (t ∘ σ)).det =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (halfSpaceMatrix r t).det := by
      have h' : halfSpaceMatrix r (t ∘ σ) = (halfSpaceMatrix r t).submatrix id σ := by
        ext j k
        rfl
      rw [h', Matrix.det_permute']
      simp
    change constantSections R r (HA.cechPatch (halfSpaceCover r).cover t)
        ((halfSpaceMatrix r (t ∘ σ)).det • g) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
        constantSections R r (HA.cechPatch (halfSpaceCover r).cover t)
          ((halfSpaceMatrix r t).det • g)
    rw [h, mul_smul, map_zsmul]
  · change HA.cechD _ _ r (halfSpaceCochain R r g) = 0
    funext t
    rcases isEmpty_or_nonempty (HA.cechPatch (halfSpaceCover r).cover t) with he | ⟨⟨v, hv⟩⟩
    · haveI := he
      exact Subtype.ext (funext fun x => (he.false x).elim)
    · change ∑ i : Fin (r + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          constantSections R r (HA.cechPatch (halfSpaceCover r).cover t)
            ((halfSpaceMatrix r (t ∘ i.succAbove)).det • g) = 0
      simp only [← map_zsmul, ← map_sum, smul_smul, ← Finset.sum_smul]
      have hopp : ∀ k m j, t k = some (j, false) → t m = some (j, true) → False := by
        intro k m j hk hm
        have h1 : v ∈ (halfSpaceCover r).cover.set (t k) := hv k
        have h2 : v ∈ (halfSpaceCover r).cover.set (t m) := hv m
        rw [hk] at h1
        rw [hm] at h2
        exact lt_asymm (show v j < 0 from h1) (show 0 < v j from h2)
      rw [halfSpace_boundary_det r t hopp, zero_smul, map_zero]
  · refine hzero t (Matrix.det_eq_zero_of_row_eq_zero 0 fun k => ?_)
    change (if t k = none then (1 : ℤ) else 0) = 0
    refine if_neg fun hk => ?_
    obtain ⟨p, hp⟩ := ht k
    rw [hk] at hp
    exact Option.some_ne_none _ hp

/-- The class in `Ȟ^r(ℝ^r, ℝ^r ∖ 0; o)` of the half space cocycle with value `g`. -/
def halfSpaceClass (g : modelOrientation R r) :
    RelCechH (locallyConstantOpen (VFC.Rn r) (modelOrientation R r)) (punctured r) r :=
  relClass _ _ _ (halfSpaceCover r) (halfSpaceCochain R r g) (halfSpaceCochain_mem R r g)

/-- The tautological class of `H^r(ℝ^r, ℝ^r ∖ 0; o_{ℝ^r})`: its value is the orientation
`standardGenerator` on the cocycle for the same standard basis.  The sign convention is that a
Čech cochain is evaluated on an ordered simplex `[x₀, …, x_r]` subordinate to the cover by
`c(α x₀, …, α x_r)`, without further sign. -/
def tautologicalClass :
    RelCechH (locallyConstantOpen (VFC.Rn r) (modelOrientation R r)) (punctured r) r :=
  halfSpaceClass R r (standardGenerator R r)

variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

/-- The bundle projection. -/
def bundleProj : C(TotalSpace (VFC.Rn r) E, B) :=
  ⟨TotalSpace.proj, FiberBundle.continuous_proj (VFC.Rn r) E⟩

/-- The zero section, as a subset of the total space. -/
def zeroSectionSet : Set (TotalSpace (VFC.Rn r) E) := {x | x.2 = 0}

theorem isOpen_compl_zeroSectionSet : IsOpen (zeroSectionSet r (E := E))ᶜ := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let e := trivializationAt (VFC.Rn r) E x.proj
  have key : ∀ y ∈ e.source, (y.2 = 0 ↔ (e y).2 = 0) := by
    intro y hy
    have hb : y.proj ∈ e.baseSet := e.mem_source.mp hy
    have h : (e y).2 = e.continuousLinearEquivAt ℝ y.proj hb y.2 := by
      have h' := congrArg Prod.snd (e.apply_eq_prod_continuousLinearEquivAt ℝ y.proj hb y.2)
      exact h'
    rw [h]
    exact (e.continuousLinearEquivAt ℝ y.proj hb).map_eq_zero_iff.symm
  have hxs : x ∈ e.source :=
    e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.proj)
  refine ⟨e.source ∩ e ⁻¹' (Set.univ ×ˢ ({0} : Set (VFC.Rn r))ᶜ), ?_,
    e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_univ.prod isOpen_compl_singleton),
    hxs, Set.mem_univ _, fun h => hx ((key x hxs).mpr h)⟩
  rintro y ⟨hy, _, h⟩ h0
  exact h ((key y hy).mp h0)

/-- `E ∖ 0`. -/
def zeroComplement : Opens (TotalSpace (VFC.Rn r) E) :=
  ⟨(zeroSectionSet r (E := E))ᶜ, isOpen_compl_zeroSectionSet r⟩

/-- `H^r(E, E ∖ 0; p^* o_E)`, the group containing the Thom class. -/
abbrev ThomGroup (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] : Type 1 :=
  RelCechH (orientationAlong R r (E := E) (bundleProj r (E := E))) (zeroComplement r (E := E)) r

/-- The chart `U × ℝ^r → E` of a local trivialization. -/
def trivialChart
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet) :
    C(↥U × VFC.Rn r, TotalSpace (VFC.Rn r) E) :=
  ⟨fun y => ⟨y.1.1, e.symm y.1.1 y.2⟩,
    e.continuousOn_symm.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun y => ⟨hU y.1.2, Set.mem_univ _⟩)⟩

/-- `U × (ℝ^r ∖ 0)`. -/
def chartPunctured (U : Opens B) : Opens (↥U × VFC.Rn r) :=
  ⟨{y | y.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩

theorem trivialChart_maps
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet) :
    ∀ y ∈ chartPunctured r U, trivialChart r e U hU y ∈ zeroComplement r (E := E) := by
  intro y hy h
  have hb : y.1.1 ∈ e.baseSet := hU y.1.2
  have h' : (e.continuousLinearEquivAt ℝ y.1.1 hb).symm y.2 = 0 := by
    rw [e.symm_continuousLinearEquivAt_eq hb]
    exact h
  exact hy ((e.continuousLinearEquivAt ℝ y.1.1 hb).symm.map_eq_zero_iff.mp h')

/-- The defining property of the Thom class (Definition 5.3.2): in every local trivialization
`U × ℝ^r` it is the pullback of the tautological class of `(ℝ^r, ℝ^r ∖ 0)`. -/
def IsThomClass (τ : ThomGroup R r E) : Prop :=
  ∀ (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet),
    relPull (trivialChart r e U hU) (trivialChart_maps r e U hU)
        (trivializationCoeff R r e (bundleProj r) (trivialChart r e U hU)
          (fun y => hU y.1.2)) r τ =
      relPull (⟨Prod.snd, continuous_snd⟩ : C(↥U × VFC.Rn r, VFC.Rn r))
        (A := chartPunctured r U) (A' := punctured r) (fun _ hy => hy)
        (locallyConstantPull (modelOrientation R r) ⟨Prod.snd, continuous_snd⟩) r
        (tautologicalClass R r)

/-- Claim: over a metrizable base (in particular over a manifold) there is exactly one Thom
class. -/
def ThomClassStatement (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] [MetrizableSpace B] : Prop :=
  ∃! τ : ThomGroup R r E, IsThomClass R r τ

/-! ## Euler classes (Definition 5.3.2 and Remark 5.3.3) -/

/-- A continuous section of the bundle. -/
structure BundleSection (E : B → Type) [∀ b, Zero (E b)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] where
  val : ∀ b, E b
  continuous_total : Continuous fun b => (⟨b, val b⟩ : TotalSpace (VFC.Rn r) E)

/-- The section as a map into the total space. -/
def BundleSection.toMap (s : BundleSection r E) : C(B, TotalSpace (VFC.Rn r) E) :=
  ⟨fun b => ⟨b, s.val b⟩, s.continuous_total⟩

/-- `s⁻¹(0)`. -/
def BundleSection.zeroSet (s : BundleSection r E) : Set B :=
  sectionSupport (zeroSectionSet r (E := E)) (s.toMap r)

theorem BundleSection.zeroSet_eq (s : BundleSection r E) : s.zeroSet r = {b | s.val b = 0} := rfl

/-- `B ∖ s⁻¹(0)`. -/
def BundleSection.nonzeroOpen (s : BundleSection r E) : Opens B :=
  ⟨(s.zeroSet r)ᶜ, (isOpen_compl_zeroSectionSet r (E := E)).preimage (s.toMap r).continuous⟩

/-- `s^* τ ∈ H^r(B, B ∖ s⁻¹(0); o_E)`, the Euler class with supports in the zero set. -/
def eulerSupported (τ : ThomGroup R r E) (s : BundleSection r E) :
    RelCechH (orientationSheaf R r E) (s.nonzeroOpen r) r :=
  relPull (s.toMap r) (A := s.nonzeroOpen r) (A' := zeroComplement r (E := E)) (fun _ h => h)
    (orientationPull R r (bundleProj r) (s.toMap r)) r τ

/-- The Euler class `e(E) = s^* τ_E ∈ H^r(B; o_E)`, computed with the section `s`. -/
def eulerClass (τ : ThomGroup R r E) (s : BundleSection r E) :
    HA.openCechH (orientationSheaf R r E) r :=
  toOpenCechH _ _ r (eulerSupported R r τ s)

/-- The Euler class with compact support `e_c(E, s) ∈ H^r_c(B; o_E)`, for compact `s⁻¹(0)`. -/
def compactEulerClass [T2Space B] (τ : ThomGroup R r E) (s : BundleSection r E)
    (hs : IsCompact (s.zeroSet r)) : CompactH (orientationSheaf R r E) r :=
  toCompactH _ r ⟨s.zeroSet r, hs⟩ (eulerSupported R r τ s)

/-- Forgetting supports sends `e_c(E, s)` to the Euler class computed with `s`. -/
theorem compactForget_compactEulerClass [T2Space B] (τ : ThomGroup R r E)
    (s : BundleSection r E) (hs : IsCompact (s.zeroSet r)) :
    compactForget _ r (compactEulerClass R r τ s hs) = eulerClass R r τ s :=
  compactForget_toCompactH _ r _ _

/-- Claim: the Euler class does not depend on the section. -/
def EulerIndependenceStatement (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] [MetrizableSpace B] : Prop :=
  ∀ τ : ThomGroup R r E, IsThomClass R r τ → ∀ s s' : BundleSection r E,
    eulerClass R r τ s = eulerClass R r τ s'

/-- A homotopy of sections. -/
structure SectionHomotopy (E : B → Type) [∀ b, Zero (E b)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] where
  val : ∀ y : B × ℝ, E y.1
  continuous_total : Continuous fun y : B × ℝ => (⟨y.1, val y⟩ : TotalSpace (VFC.Rn r) E)

/-- The homotopy as a map into the total space. -/
def SectionHomotopy.toMap (H : SectionHomotopy r E) : C(B × ℝ, TotalSpace (VFC.Rn r) E) :=
  ⟨fun y => ⟨y.1, H.val y⟩, H.continuous_total⟩

/-- The section at time `t`. -/
def SectionHomotopy.slice (H : SectionHomotopy r E) (t : ℝ) : BundleSection r E :=
  ⟨fun b => H.val (b, t), H.continuous_total.comp (continuous_id.prod_mk continuous_const)⟩

/-- A compact zero track has compact zero sets at all times in `[0, 1]`. -/
theorem SectionHomotopy.isCompact_zeroSet (H : SectionHomotopy r E)
    (hH : compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r)) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsCompact ((H.slice r t).zeroSet r) := by
  have h : (H.slice r t).zeroSet r = Prod.fst ''
      ({y : B × ℝ | y.2 ∈ Set.Icc (0 : ℝ) 1 ∧ H.toMap r y ∈ zeroSectionSet r (E := E)} ∩
        {y | y.2 = t}) := by
    ext b
    constructor
    · intro hb
      exact ⟨(b, t), ⟨⟨ht, hb⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨b', t'⟩, ⟨⟨_, hy⟩, (rfl : t' = t)⟩, rfl⟩
      exact hy
  rw [h]
  exact (hH.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

/-- Claim: `e_c` is invariant under homotopies with compact zero track. -/
def CompactEulerHomotopyStatement (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] [MetrizableSpace B] : Prop :=
  ∀ τ : ThomGroup R r E, IsThomClass R r τ → ∀ (H : SectionHomotopy r E)
    (hH : compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r)),
    compactEulerClass R r τ (H.slice r 0)
        (H.isCompact_zeroSet r hH 0 ⟨le_rfl, zero_le_one⟩) =
      compactEulerClass R r τ (H.slice r 1)
        (H.isCompact_zeroSet r hH 1 ⟨zero_le_one, le_rfl⟩)

/-! ### Remark 5.3.3 -/

/-- The diagonal section `v ↦ v` of the trivial bundle `ℝ^r × ℝ^r → ℝ^r`. -/
def diagonalSection : BundleSection r (Bundle.Trivial (VFC.Rn r) (VFC.Rn r)) where
  val v := v
  continuous_total :=
    (Bundle.Trivial.homeomorphProd (VFC.Rn r) (VFC.Rn r)).symm.continuous.comp
      (continuous_id.prod_mk continuous_id)

theorem isCompact_zeroSet_diagonalSection :
    IsCompact ((diagonalSection r).zeroSet r) := by
  have h : (diagonalSection r).zeroSet r = {0} := rfl
  rw [h]
  exact isCompact_singleton

/-- Claim (Remark 5.3.3): `e_c` can be nonzero although the bundle is trivial. -/
def TrivialBundleEulerStatement : Prop :=
  Nontrivial R → ∀ τ : ThomGroup R r (Bundle.Trivial (VFC.Rn r) (VFC.Rn r)),
    IsThomClass R r τ →
      compactEulerClass R r τ (diagonalSection r) (isCompact_zeroSet_diagonalSection r) ≠ 0

end Thom

end ImplicitAtlas.Full.SA
end

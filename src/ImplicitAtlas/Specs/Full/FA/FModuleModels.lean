import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore

/-!
# The three coefficient categories of F-modules (Pardon §7.1, pp. 53–54)

Definition 7.1.4 asks for a monoidal category `C` with an initial object `0` such that
`X ⊗ 0 = 0 = 0 ⊗ X` (`AbsorbingInitial`).  Pardon uses three such categories:

* (i) topological spaces with the Cartesian product ("F-module spaces");
* (ii) partially ordered sets with the product order ("F-module posets");
* (iii) cochain complexes of `R`-modules with the (super) tensor product, whose symmetric
  monoidal structure carries the Koszul sign `d (x ⊗ y) = d x ⊗ y + (-1)^{|x|} x ⊗ d y`
  ("F-module complexes").

Here the monoidal structures are made concrete:

* for (i), (ii) the monoidal structure is the Cartesian one (`monoidalOfHasFiniteProducts`);
  `TopCat.tensorHomeo` / `PartOrd.tensorEquiv` identify the underlying type of `X ⊗ Y` with
  `X × Y`, `TopCat.isInitialObj_iff` / `PartOrd.isInitialObj_iff` identify the initial objects
  with the empty space / poset;
* for (iii), `SuperComplex R` is `ℤ`-graded cochain complexes of `R`-modules.  Mathlib's
  `HomologicalComplex.monoidalCategory` (the super tensor product, with `TensorSigns`
  `n ↦ (-1)^n`, so `d (x ⊗ y) = d x ⊗ y + (-1)^{|x|} x ⊗ d y`) needs the index type in the
  universe of the morphisms of the coefficient category, whereas `ℤ : Type` and
  `ModuleCat.{u} R` has morphisms in `Type u`.  We therefore use Mathlib's structure on complexes
  indexed by `ULift.{u} ℤ` (`SuperComplex.Lift`, with an explicit `TensorSigns` instance) and
  transport it to `ℤ`-indexed complexes along the reindexing equivalence
  `SuperComplex.reindexEquiv`.  The explicit Koszul rule is in
  `Impl/Full/FA/FModuleModels/Koszul.lean`.

The auxiliary instances for the coefficient category `ModuleCat.{u} R` needed by Mathlib's
construction (additivity of `curriedTensor`, preservation of colimits by tensoring) are local to
this file.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section
namespace ImplicitAtlas.Full.FA

universe u

/-! ### (i) Topological spaces with the Cartesian product -/

instance : MonoidalCategory TopCat.{u} := monoidalOfHasFiniteProducts TopCat.{u}

/-- The underlying space of `X ⊗ Y` in `TopCat` is the product space `X × Y`. -/
def TopCat.tensorHomeo (X Y : TopCat.{u}) : ↥(X ⊗ Y) ≃ₜ (↥X × ↥Y) :=
  TopCat.homeoOfIso (TopCat.prodIsoProd X Y)

/-- A space is an initial object of `TopCat` exactly when it is empty. -/
theorem TopCat.isInitialObj_iff (X : TopCat.{u}) : IsInitialObj X ↔ IsEmpty X := by
  constructor
  · rintro ⟨h⟩
    exact ⟨fun x => (h.to (TopCat.of (ULift.{u} Empty)) x).down.elim⟩
  · intro hX
    exact ⟨IsInitial.ofUniqueHom
      (fun Y => ContinuousMap.mk (fun x => isEmptyElim x)
        ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩)
      (fun Y m => ContinuousMap.ext fun x => isEmptyElim x)⟩

instance : AbsorbingInitial TopCat.{u} where
  tensor_initial X := by
    have h0 : IsEmpty (⊥_ TopCat.{u}) := (TopCat.isInitialObj_iff _).mp ⟨initialIsInitial⟩
    exact (TopCat.isInitialObj_iff _).mpr (TopCat.tensorHomeo X (⊥_ TopCat.{u})).toEquiv.isEmpty
  initial_tensor X := by
    have h0 : IsEmpty (⊥_ TopCat.{u}) := (TopCat.isInitialObj_iff _).mp ⟨initialIsInitial⟩
    exact (TopCat.isInitialObj_iff _).mpr (TopCat.tensorHomeo (⊥_ TopCat.{u}) X).toEquiv.isEmpty

/-! ### (ii) Partially ordered sets with the product order -/

namespace PartOrd

/-- The product of two partially ordered sets, with its two projections. -/
def prodFan (X Y : PartOrd.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := PartOrd.of (↥X × ↥Y)) (OrderHom.fst : ↥X × ↥Y →o ↥X)
    (OrderHom.snd : ↥X × ↥Y →o ↥Y)

/-- The product order makes `prodFan X Y` a limit cone. -/
def prodFanIsLimit (X Y : PartOrd.{u}) : IsLimit (prodFan X Y) :=
  BinaryFan.IsLimit.mk (prodFan X Y)
    (fun {T} f g => (OrderHom.prod f g : ↥T →o ↥X × ↥Y))
    (fun f g => rfl) (fun f g => rfl)
    (fun f g m h₁ h₂ => by
      apply OrderHom.ext
      funext t
      exact Prod.ext (congrArg (fun k : _ →o _ => k t) h₁) (congrArg (fun k : _ →o _ => k t) h₂))

/-- The one-point poset is terminal. -/
def isTerminalPUnit : IsTerminal (PartOrd.of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun Y => (OrderHom.const ↥Y PUnit.unit : ↥Y →o PUnit))
    (fun _ _ => OrderHom.ext _ _ (funext fun _ => rfl))

/-- The empty poset (the empty type with the trivial order). -/
abbrev EmptyPoset : Type u := ULift.{u} Empty

instance : PartialOrder EmptyPoset where
  le a _ := a.down.elim
  lt a _ := a.down.elim
  le_refl a := a.down.elim
  le_trans a := a.down.elim
  lt_iff_le_not_le a := a.down.elim
  le_antisymm a := a.down.elim

/-- The empty poset is initial. -/
def isInitialEmpty : IsInitial (PartOrd.of EmptyPoset.{u}) :=
  IsInitial.ofUniqueHom (fun Y => (⟨fun e => e.down.elim, fun a => a.down.elim⟩ : EmptyPoset →o ↥Y))
    (fun _ _ => OrderHom.ext _ _ (funext fun e => e.down.elim))

end PartOrd

instance : HasTerminal PartOrd.{u} := PartOrd.isTerminalPUnit.hasTerminal
instance : HasInitial PartOrd.{u} := PartOrd.isInitialEmpty.hasInitial
instance (X Y : PartOrd.{u}) : HasLimit (pair X Y) :=
  HasLimit.mk ⟨PartOrd.prodFan X Y, PartOrd.prodFanIsLimit X Y⟩
instance : HasBinaryProducts PartOrd.{u} :=
  hasBinaryProducts_of_hasLimit_pair PartOrd.{u}

instance : MonoidalCategory PartOrd.{u} := monoidalOfHasFiniteProducts PartOrd.{u}

/-- An isomorphism of posets is an order isomorphism. -/
def PartOrd.orderIsoOfIso {X Y : PartOrd.{u}} (e : X ≅ Y) : ↥X ≃o ↥Y :=
  let f : ↥X →o ↥Y := e.hom
  let g : ↥Y →o ↥X := e.inv
  have hl : ∀ x, g (f x) = x := fun x =>
    congrArg (fun k : ↥X →o ↥X => k x) (e.hom_inv_id : g.comp f = OrderHom.id)
  have hr : ∀ y, f (g y) = y := fun y =>
    congrArg (fun k : ↥Y →o ↥Y => k y) (e.inv_hom_id : f.comp g = OrderHom.id)
  { toFun := f
    invFun := g
    left_inv := hl
    right_inv := hr
    map_rel_iff' := by
      intro a b
      constructor
      · intro h
        change f a ≤ f b at h
        have := g.monotone h
        rwa [hl a, hl b] at this
      · intro h
        exact f.monotone h }

/-- The underlying poset of `X ⊗ Y` in `PartOrd` is the product poset `X × Y`. -/
def PartOrd.tensorEquiv (X Y : PartOrd.{u}) : ↥(X ⊗ Y) ≃o (↥X × ↥Y) :=
  PartOrd.orderIsoOfIso
    (IsLimit.conePointUniqueUpToIso (prodIsProd X Y) (PartOrd.prodFanIsLimit X Y))

/-- A poset is an initial object of `PartOrd` exactly when it is empty. -/
theorem PartOrd.isInitialObj_iff (X : PartOrd.{u}) : IsInitialObj X ↔ IsEmpty X := by
  constructor
  · rintro ⟨h⟩
    let f : ↥X →o EmptyPoset.{u} := h.to (PartOrd.of EmptyPoset.{u})
    exact ⟨fun x => (f x).down.elim⟩
  · intro hX
    exact ⟨IsInitial.ofUniqueHom
      (fun Y => (⟨fun x => isEmptyElim x, fun a => isEmptyElim a⟩ : ↥X →o ↥Y))
      (fun _ _ => OrderHom.ext _ _ (funext fun x => isEmptyElim x))⟩

instance : AbsorbingInitial PartOrd.{u} where
  tensor_initial X := by
    have h0 : IsEmpty (⊥_ PartOrd.{u}) := (PartOrd.isInitialObj_iff _).mp ⟨initialIsInitial⟩
    exact (PartOrd.isInitialObj_iff _).mpr (PartOrd.tensorEquiv X (⊥_ PartOrd.{u})).toEquiv.isEmpty
  initial_tensor X := by
    have h0 : IsEmpty (⊥_ PartOrd.{u}) := (PartOrd.isInitialObj_iff _).mp ⟨initialIsInitial⟩
    exact (PartOrd.isInitialObj_iff _).mpr (PartOrd.tensorEquiv (⊥_ PartOrd.{u}) X).toEquiv.isEmpty

/-! ### (iii) Complexes with the Koszul-signed tensor product -/

/-- Cochain complexes of `R`-modules indexed by `ℤ`. -/
abbrev SuperComplex (R : Type u) [CommRing R] : Type _ :=
  HomologicalComplex (ModuleCat.{u} R) (ComplexShape.up ℤ)

namespace SuperComplex

/-- Koszul signs for the shape `up (ULift ℤ)`: `ε' n = (-1)^n`. -/
instance instTensorSigns : (ComplexShape.up (ULift.{u} ℤ)).TensorSigns where
  ε' := MonoidHom.mk' (fun n : Multiplicative (ULift.{u} ℤ) => Int.negOnePow n.toAdd.down)
    (fun a b => by simp [Int.negOnePow_add])
  rel_add p q r (hpq : p + 1 = q) := by
    show p + r + 1 = q + r
    rw [← hpq]
    apply ULift.ext
    simp only [ULift.add_down, ULift.one_down]
    ring
  add_rel p q r (hpq : p + 1 = q) := by
    show r + p + 1 = r + q
    rw [← hpq]
    apply ULift.ext
    simp only [ULift.add_down, ULift.one_down]
    ring
  ε'_succ p q (hpq : p + 1 = q) := by
    rw [← hpq]
    change Int.negOnePow (p + 1).down = -Int.negOnePow p.down
    rw [ULift.add_down, ULift.one_down, Int.negOnePow_succ]

end SuperComplex

namespace SuperComplex

section Reindex
variable {V : Type*} [Category V] [HasZeroMorphisms V]

theorem rel_up_iff (i j : ℤ) :
    (ComplexShape.up (ULift.{u} ℤ)).Rel (ULift.up i) (ULift.up j) ↔ (ComplexShape.up ℤ).Rel i j :=
  ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩

/-- Reindex a complex indexed by `ULift ℤ` to one indexed by `ℤ`. -/
def toInt (K : HomologicalComplex V (ComplexShape.up (ULift.{u} ℤ))) :
    HomologicalComplex V (ComplexShape.up ℤ) where
  X n := K.X (ULift.up n)
  d i j := K.d (ULift.up i) (ULift.up j)
  shape i j h := K.shape _ _ (fun h' => h ((rel_up_iff i j).1 h'))
  d_comp_d' i j k hij hjk :=
    K.d_comp_d' _ _ _ ((rel_up_iff i j).2 hij) ((rel_up_iff j k).2 hjk)

/-- Reindex a complex indexed by `ℤ` to one indexed by `ULift ℤ`. -/
def toLift (K : HomologicalComplex V (ComplexShape.up ℤ)) :
    HomologicalComplex V (ComplexShape.up (ULift.{u} ℤ)) where
  X n := K.X n.down
  d i j := K.d i.down j.down
  shape i j h := K.shape _ _ (fun h' => h ((rel_up_iff i.down j.down).2 h'))
  d_comp_d' i j k hij hjk :=
    K.d_comp_d' _ _ _ ((rel_up_iff i.down j.down).1 hij) ((rel_up_iff j.down k.down).1 hjk)

/-- The reindexing functor `ULift ℤ → ℤ`. -/
def toIntFunctor : HomologicalComplex V (ComplexShape.up (ULift.{u} ℤ)) ⥤
    HomologicalComplex V (ComplexShape.up ℤ) where
  obj := toInt
  map f := { f := fun n => f.f (ULift.up n), comm' := fun i j _ => f.comm _ _ }

/-- The reindexing functor `ℤ → ULift ℤ`. -/
def toLiftFunctor : HomologicalComplex V (ComplexShape.up ℤ) ⥤
    HomologicalComplex V (ComplexShape.up (ULift.{u} ℤ)) where
  obj := toLift
  map f := { f := fun n => f.f n.down, comm' := fun i j _ => f.comm _ _ }

/-- Complexes indexed by `ℤ` and by `ULift ℤ` are equivalent categories. -/
def reindexEquiv : HomologicalComplex V (ComplexShape.up ℤ) ≌
    HomologicalComplex V (ComplexShape.up (ULift.{u} ℤ)) where
  functor := toLiftFunctor
  inverse := toIntFunctor
  unitIso := NatIso.ofComponents (fun K => Iso.refl K) (by
    intros; refine HomologicalComplex.hom_ext _ _ fun n => ?_; simp [toLiftFunctor, toIntFunctor])
  counitIso := NatIso.ofComponents (fun K => Iso.refl K) (by
    intros; refine HomologicalComplex.hom_ext _ _ fun n => ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp := by
    intros; refine HomologicalComplex.hom_ext _ _ fun n => ?_
    exact Category.id_comp _

instance : (toLiftFunctor (V := V)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
instance : (toIntFunctor (V := V)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

end Reindex

end SuperComplex

section
variable (R : Type u) [CommRing R]

local instance : (curriedTensor (ModuleCat.{u} R)).Additive := ⟨by
  intro X Y f g
  ext Z
  simp [MonoidalPreadditive.add_whiskerRight]⟩

local instance (X : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} R)).obj X) :=
  have : PreservesColimitsOfSize.{u, u} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => Iso.refl _) (by intros; simp [tensorLeft]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{u} R)).obj X)⟩

local instance (X : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} R)).flip.obj X) :=
  have : PreservesColimitsOfSize.{u, u} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => β_ X Y)
      (by intros; simp [BraidedCategory.braiding_naturality_right]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{u} R)).flip.obj X)⟩

/-- Complexes of `R`-modules indexed by `ULift ℤ`; Mathlib's monoidal structure on complexes
needs the index type in the universe of the morphisms. -/
abbrev SuperComplex.Lift : Type _ :=
  HomologicalComplex (ModuleCat.{u} R) (ComplexShape.up (ULift.{u} ℤ))

instance SuperComplex.Lift.instMonoidalCategory : MonoidalCategory (SuperComplex.Lift R) :=
  HomologicalComplex.monoidalCategory (ModuleCat.{u} R) (ComplexShape.up (ULift.{u} ℤ))

theorem SuperComplex.Lift.whiskerLeft_zero (K : SuperComplex.Lift R) {L M : SuperComplex.Lift R} :
    K ◁ (0 : L ⟶ M) = 0 := by
  change HomologicalComplex.mapBifunctorMap (𝟙 K) 0 (curriedTensor (ModuleCat.{u} R))
    (ComplexShape.up (ULift.{u} ℤ)) = 0
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  refine HomologicalComplex.mapBifunctor.hom_ext (fun i₁ i₂ h => ?_)
  simp [HomologicalComplex.ι_mapBifunctorMap]

theorem SuperComplex.Lift.zero_whiskerRight {K L : SuperComplex.Lift R} (M : SuperComplex.Lift R) :
    (0 : K ⟶ L) ▷ M = 0 := by
  change HomologicalComplex.mapBifunctorMap 0 (𝟙 M) (curriedTensor (ModuleCat.{u} R))
    (ComplexShape.up (ULift.{u} ℤ)) = 0
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  refine HomologicalComplex.mapBifunctor.hom_ext (fun i₁ i₂ h => ?_)
  simp [HomologicalComplex.ι_mapBifunctorMap]

theorem SuperComplex.Lift.isZero_tensor_right (K : SuperComplex.Lift R) {L : SuperComplex.Lift R}
    (hL : IsZero L) : IsZero (K ⊗ L) := by
  rw [IsZero.iff_id_eq_zero]
  have h0 : 𝟙 L = 0 := (IsZero.iff_id_eq_zero L).1 hL
  calc 𝟙 (K ⊗ L) = K ◁ 𝟙 L := (MonoidalCategory.whiskerLeft_id K L).symm
    _ = K ◁ (0 : L ⟶ L) := by rw [h0]
    _ = 0 := SuperComplex.Lift.whiskerLeft_zero R K

theorem SuperComplex.Lift.isZero_tensor_left {K : SuperComplex.Lift R} (hK : IsZero K)
    (L : SuperComplex.Lift R) : IsZero (K ⊗ L) := by
  rw [IsZero.iff_id_eq_zero]
  have h0 : 𝟙 K = 0 := (IsZero.iff_id_eq_zero K).1 hK
  calc 𝟙 (K ⊗ L) = 𝟙 K ▷ L := (MonoidalCategory.id_whiskerRight K L).symm
    _ = (0 : K ⟶ K) ▷ L := by rw [h0]
    _ = 0 := SuperComplex.Lift.zero_whiskerRight R L

/-- The super tensor product of `ℤ`-graded complexes: the monoidal structure of Mathlib on
complexes indexed by `ULift ℤ`, transported along the reindexing equivalence. -/
instance : MonoidalCategory (SuperComplex R) :=
  Monoidal.transport (SuperComplex.reindexEquiv (V := ModuleCat.{u} R)).symm

theorem SuperComplex.isZero_tensor_right (K : SuperComplex R) {L : SuperComplex R}
    (hL : IsZero L) : IsZero (K ⊗ L) :=
  Functor.map_isZero SuperComplex.toIntFunctor
    (SuperComplex.Lift.isZero_tensor_right R _ (Functor.map_isZero SuperComplex.toLiftFunctor hL))

theorem SuperComplex.isZero_tensor_left {K : SuperComplex R} (hK : IsZero K)
    (L : SuperComplex R) : IsZero (K ⊗ L) :=
  Functor.map_isZero SuperComplex.toIntFunctor
    (SuperComplex.Lift.isZero_tensor_left R (Functor.map_isZero SuperComplex.toLiftFunctor hK) _)

theorem SuperComplex.isZero_iff_forall (K : SuperComplex R) :
    IsZero K ↔ ∀ n : ℤ, IsZero (K.X n) := by
  constructor
  · intro h n
    exact Functor.map_isZero (HomologicalComplex.eval _ _ n) h
  · intro h
    rw [IsZero.iff_id_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    simpa using (IsZero.iff_id_eq_zero _).1 (h n)

theorem ModuleCat.isZero_iff_subsingleton' (M : ModuleCat.{u} R) :
    IsZero M ↔ Subsingleton M := by
  constructor
  · intro h
    have h0 : 𝟙 M = 0 := (IsZero.iff_id_eq_zero M).1 h
    have hx : ∀ x : M, x = 0 := fun x => by
      have := congrArg (fun f : M ⟶ M => f.hom x) h0
      simpa using this
    exact ⟨fun x y => (hx x).trans (hx y).symm⟩
  · intro h
    exact ModuleCat.isZero_of_subsingleton M

/-- A complex of `R`-modules is initial exactly when all its degrees are trivial modules. -/
theorem SuperComplex.isInitialObj_iff (K : SuperComplex R) :
    IsInitialObj K ↔ ∀ n : ℤ, Subsingleton (K.X n) := by
  constructor
  · rintro ⟨h⟩ n
    exact (ModuleCat.isZero_iff_subsingleton' R _).1
      ((SuperComplex.isZero_iff_forall R K).1 h.isZero n)
  · intro h
    exact ⟨((SuperComplex.isZero_iff_forall R K).2
      fun n => (ModuleCat.isZero_iff_subsingleton' R _).2 (h n)).isInitial⟩

instance : AbsorbingInitial (SuperComplex R) where
  tensor_initial X :=
    ⟨(SuperComplex.isZero_tensor_right R X (initialIsInitial.isZero)).isInitial⟩
  initial_tensor X :=
    ⟨(SuperComplex.isZero_tensor_left R (initialIsInitial.isZero) X).isInitial⟩

end

end ImplicitAtlas.Full.FA
end

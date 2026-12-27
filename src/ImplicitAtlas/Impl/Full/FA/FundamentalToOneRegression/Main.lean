import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Homology

/-!
# Regression lemmas for `ResolutionFundamentalData.fundamental_to_one`

The field asks `[[E]]` to send every *closed* lift of the fundamental cycle to `1`, on the support
of `f*X` only (Pardon, arXiv:1309.2370v6, Definition 7.5.3 (vi); the support of `C_•(E;B)⁺` lies
in `supp X`, remark after Definition 7.3.3).

* `exists_closed_lift`: closed lifts exist, so the condition constrains `[[E]]` on the support.
* `fundamentalMap_eq_of_closed_lifts`: `[[E]]` takes the same value on all closed lifts of the same
  element, so the condition is a condition on the homology class.
* `nonempty_resolutionData`: with all flow spaces empty the data exists over the edge of the point.
  (With the former field, which also asked for the value `1` outside the support, it did not.)
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression

open ImplicitAtlas.Full ImplicitAtlas.Full.FA CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ImplicitAtlas.Full.HA.CompactCech.SelfProof (cocycle_lift_of_bijective boundary_of_bijective)

/-! ### Closed lifts of the fundamental cycle -/

section General

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]
  (ρ : ResolutionFundamentalData E A ω n R)
  (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))

theorem homologyMap_π_bijective (i : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (ρ.replacement.π.app t) i).hom := by
  haveI : IsIso (HomologicalComplex.homologyMap (ρ.replacement.π.app t) i) := ρ.replacement.qis t i
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (ρ.replacement.π.app t) i)

/-- The fundamental cycle has a closed lift to the cofibrant replacement. -/
theorem exists_closed_lift :
    ∃ w : (ρ.replacement.Q.obj t).X 0, ((ρ.replacement.Q.obj t).d 0 1).hom w = 0 ∧
      ((ρ.replacement.π.app t).f 0).hom w = ρ.fundamentalCycle t := by
  obtain ⟨y, x', hy, h⟩ := cocycle_lift_of_bijective (ρ.replacement.π.app t) (-1) 0 1
    (by norm_num) (by norm_num) (homologyMap_π_bijective ρ t 0) (ρ.fundamentalCycle t)
    (ρ.fundamentalCycle_closed t)
  obtain ⟨b, hb⟩ := ρ.replacement.surj t (-1) x'
  refine ⟨y + ((ρ.replacement.Q.obj t).d (-1) 0).hom b, ?_, ?_⟩
  · have hdd : ((ρ.replacement.Q.obj t).d 0 1).hom
        (((ρ.replacement.Q.obj t).d (-1) 0).hom b) = 0 :=
      congrArg (fun f : (ρ.replacement.Q.obj t).X (-1) ⟶ (ρ.replacement.Q.obj t).X 1 => f.hom b)
        ((ρ.replacement.Q.obj t).d_comp_d (-1) 0 1)
    rw [map_add, hdd, add_zero]
    exact hy
  · have hc : ((ρ.replacement.π.app t).f 0).hom (((ρ.replacement.Q.obj t).d (-1) 0).hom b) =
        ((ρ.obstruction.obj t).d (-1) 0).hom (((ρ.replacement.π.app t).f (-1)).hom b) :=
      (congrArg (fun f : (ρ.replacement.Q.obj t).X (-1) ⟶ (ρ.obstruction.obj t).X 0 => f.hom b)
        ((ρ.replacement.π.app t).comm (-1) 0)).symm
    have hb' : ((ρ.replacement.π.app t).f (-1)).hom b = x' := hb
    rw [map_add, hc, hb', add_comm]
    exact h

/-- `[[E]]` does not depend on the choice of a closed lift. -/
theorem fundamentalMap_eq_of_closed_lifts (w w' : (ρ.replacement.Q.obj t).X 0)
    (hw : ((ρ.replacement.Q.obj t).d 0 1).hom w = 0)
    (hw' : ((ρ.replacement.Q.obj t).d 0 1).hom w' = 0)
    (h : ((ρ.replacement.π.app t).f 0).hom w = ((ρ.replacement.π.app t).f 0).hom w') :
    ((ρ.fundamentalMap.app t).f 0).hom w = ((ρ.fundamentalMap.app t).f 0).hom w' := by
  obtain ⟨y, hy⟩ := boundary_of_bijective (ρ.replacement.π.app t) (-1) 0 1 (by norm_num)
    (by norm_num) (homologyMap_π_bijective ρ t 0) (w - w')
    (show ((ρ.replacement.Q.obj t).d 0 1).hom (w - w') = 0 by rw [map_sub, hw, hw', sub_zero]) 0
    (show ((ρ.obstruction.obj t).d (-1) 0).hom 0 = ((ρ.replacement.π.app t).f 0).hom (w - w') by
      rw [map_zero, map_sub, h, sub_self])
  have hy' : ((ρ.replacement.Q.obj t).d (-1) 0).hom y = w - w' := hy
  haveI := ρ.const_vanish t (-1) (by norm_num)
  have hy0 : ((ρ.fundamentalMap.app t).f (-1)).hom y = 0 := Subsingleton.elim _ _
  have hc : ((ρ.fundamentalMap.app t).f 0).hom (((ρ.replacement.Q.obj t).d (-1) 0).hom y) =
      ((ρ.const.obj t).d (-1) 0).hom (((ρ.fundamentalMap.app t).f (-1)).hom y) :=
    (congrArg (fun f : (ρ.replacement.Q.obj t).X (-1) ⟶ (ρ.const.obj t).X 0 => f.hom y)
      ((ρ.fundamentalMap.app t).comm (-1) 0)).symm
  rw [← sub_eq_zero, ← map_sub, ← hy', hc, hy0, map_zero]

end General

/-! ### The instance with empty flow spaces -/

/-- The point. -/
def X : SimpBase.{0} where
  cell _ := PUnit
  map _ _ _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- One generator, of degree and action zero. -/
def P : Generators.{0, 0} X.toSemiBase where
  gen _ := PUnit
  grade _ _ := 0
  action _ _ := 0

theorem hom_of_isEmpty {A B : TopCat.{0}} (h : IsEmpty A) (f g : A ⟶ B) : f = g := by
  ext x
  exact h.elim x

def fromEmpty (A B : TopCat.{0}) (h : IsEmpty A) : A ⟶ B :=
  show C(A, B) from ⟨fun x => h.elim x, by
    haveI := h
    exact continuous_of_discreteTopology⟩

theorem tensor_empty (A B : TopCat.{0}) (h : IsEmpty A) : IsEmpty (A ⊗ B : TopCat) := by
  haveI := h
  exact (TopCat.tensorHomeo A B).toEquiv.isEmpty

/-- The F-module space with all spaces empty. -/
def W : FModule TopCat.{0} P where
  obj _ := TopCat.of Empty
  prod _ _ _ _ _ := fromEmpty _ _ (tensor_empty _ _ (inferInstanceAs (IsEmpty Empty)))
  face _ _ _ _ := fromEmpty _ _ (inferInstanceAs (IsEmpty Empty))
  assoc _ _ _ _ := hom_of_isEmpty
    (tensor_empty _ _ (tensor_empty _ _ (inferInstanceAs (IsEmpty Empty)))) _ _
  face_face _ _ _ _ _ _ _ := hom_of_isEmpty (inferInstanceAs (IsEmpty Empty)) _ _
  prod_face_left _ _ _ _ _ _ := hom_of_isEmpty
    (tensor_empty _ _ (inferInstanceAs (IsEmpty Empty))) _ _
  prod_face_right _ _ _ _ _ _ := by
    refine hom_of_isEmpty ?_ _ _
    exact ⟨fun x => ((TopCat.tensorHomeo _ _) x).2.elim⟩

section Empty

variable {Z : SemiBase.{0}} {Q : Generators.{0, 0} Z} {V : FModule TopCat.{0} Q}
  (hV : ∀ t, IsEmpty (V.obj t))

include hV

/-- No triple lies in the support of an F-module of empty spaces. -/
theorem not_supp (t : FlowTriple Q) : ¬ V.Supp t := fun hs =>
  FModule.Supp.minimal V (fun _ => False)
    (fun t ht => ht ((TopCat.isInitialObj_iff _).mpr (hV t)))
    (fun _ _ _ _ _ a _ => a) (fun _ _ _ _ a => a) t hs

theorem noStratum {t : FlowTriple Q} (s : V.Strata t) : False :=
  not_supp hV t ((FModule.Strata.nonempty_iff V t).1 ⟨s⟩)

/-- Discharges a goal quantified over strata of an empty diagram. -/
local macro "vac " h:term:max : tactic =>
  `(tactic| (intros; exact (noStratum $h (by assumption)).elim))

def emptyDiagram : FlowCategoryDiagram Z Q where
  X := V
  compactSpace t := by
    haveI := hV t
    infer_instance
  t2Space t := by
    haveI := hV t
    infer_instance
  strataFinite t := by
    haveI : IsEmpty (V.Strata t) := ⟨noStratum hV⟩
    infer_instance
  stratification t :=
    { level := fun x => ((hV t).false x).elim
      upper_open := fun s => (noStratum hV s).elim
      boundary := ∅
      boundary_downward := fun _ _ _ h => h.elim
      dim := fun s => (noStratum hV s).elim }
  stratification_boundary t := by
    ext s
    exact (noStratum hV s).elim
  stratification_dim t s := (noStratum hV s).elim
  stratumHomeo t s := (noStratum hV s).elim
  level_face _ _ _ _ x := ((hV _).false x).elim
  level_prod _ _ _ _ _ x _ := ((hV _).false x).elim
  finiteness n σ := by
    have h : ∀ (p : Q.gen (Z.vertex σ)) (q : Q.gen (Z.lastVertex σ)),
        ¬ Nonempty (V.space σ p q) := by
      rintro p q ⟨x⟩
      unfold FModule.space at x
      split at x
      · exact (hV _).false x
      · exact x.elim
    refine ⟨fun p M => ?_, ⟨0, fun p q hq => (h p q hq).elim⟩⟩
    have e : {q : Q.gen (Z.lastVertex σ) | Nonempty (V.space σ p q) ∧
        Q.action _ q < Q.action _ p + M} = ∅ :=
      Set.eq_empty_iff_forall_not_mem.mpr fun q hq => h p q hq.1
    rw [e]
    exact Set.finite_empty

omit hV in
def trivialAction : GeneratorAction Z Q PUnit where
  act _ _ p := p
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  free _ g _ _ := Subsingleton.elim g 1
  gr _ := 0
  a _ := 0
  grade_act _ _ _ := by simp
  action_act _ _ _ := by simp
  gr_hom _ _ := by simp
  a_hom _ _ := by simp

def emptyE : EquivariantFlowCategoryDiagram Z Q PUnit where
  toFlowCategoryDiagram := emptyDiagram hV
  gen := trivialAction
  act _ _ x := ((hV _).false x).elim
  act_one _ x := ((hV _).false x).elim
  act_mul _ _ _ x := ((hV _).false x).elim
  act_face _ _ _ _ x := ((hV _).false x).elim
  act_prod _ _ _ _ _ x _ := ((hV _).false x).elim
  strataAct _ {t} s := (noStratum hV s).elim
  strataAct_one {t} s := (noStratum hV s).elim
  strataAct_mul _ _ {t} s := (noStratum hV s).elim
  strataAct_level _ _ x := ((hV _).false x).elim
  strataAct_mono _ {t} s _ _ := (noStratum hV s).elim

theorem emptyIdentification (C : CornerAtlas (emptyE hV).toFlowCategoryDiagram) :
    Nonempty (CornerIdentification C) :=
  ⟨{ restr := by vac hV
     face := by vac hV
     prod := by vac hV
     restr_isRestriction := by vac hV
     restr_level := by vac hV
     face_isRestriction := by vac hV
     face_level := by vac hV
     prod_isRestrictionOfProd := by vac hV
     prod_level := by vac hV
     restr_trans := by vac hV
     face_restr := by vac hV
     prod_restr := by vac hV
     face_face := by vac hV
     prod_face_left := by vac hV
     prod_face_right := by vac hV
     prod_assoc := by vac hV }⟩

def emptyC : CornerAtlas (emptyE hV).toFlowCategoryDiagram where
  index _ := Empty
  atlas t s := (noStratum hV s).elim
  baseStrata_eq t s := (noStratum hV s).elim

def emptyA : EquivariantCornerAtlas (emptyE hV) where
  toCornerAtlas := emptyC hV
  identification := (emptyIdentification hV (emptyC hV)).some
  barAct _ _ a := a.elim
  barAct_one _ a := a.elim
  barAct_mul _ _ _ a := a.elim
  strataAct_translate _ t s := (noStratum hV s).elim
  lift _ t s _ := (noStratum hV s).elim
  lift_spec _ t s _ := (noStratum hV s).elim
  chartAct _ t s _ := (noStratum hV s).elim
  chartAct_isRestriction _ t s := (noStratum hV s).elim
  chartAct_level _ t s _ _ := (noStratum hV s).elim
  chartAct_one t s _ _ := (noStratum hV s).elim
  chartAct_mul _ _ t s _ _ := (noStratum hV s).elim
  chartAct_restr _ t s _ _ _ _ _ _ := (noStratum hV s).elim
  chartAct_face _ _ _ _ _ _ s _ _ := (noStratum hV s).elim
  chartAct_prod _ _ _ _ _ _ _ _ sA _ _ _ _ := (noStratum hV sA).elim

def emptyOm : CornerAtlas.EquivariantCoherentOrientation (emptyE hV) (emptyA hV) where
  O t s := (noStratum hV s).elim
  isOrientation t s := (noStratum hV s).elim
  orientationCompatible t s := (noStratum hV s).elim
  locallyOrientable t s := (noStratum hV s).elim
  d t s := (noStratum hV s).elim
  boundaryIso t s := (noStratum hV s).elim
  boundaryReadout t s := (noStratum hV s).elim
  boundarySection t s := (noStratum hV s).elim
  normalData t s := (noStratum hV s).elim
  ω t h := (not_supp hV t h).elim
  ω_section t h := (not_supp hV t h).elim
  prodIso _ _ _ _ _ h₁ := (not_supp hV _ h₁).elim
  faceIso _ _ _ _ h' := (not_supp hV _ h').elim
  prod_law t h := (not_supp hV t h).elim
  face_law t h := (not_supp hV t h).elim
  doubleFace t s := (noStratum hV s).elim
  θ _ t h := (not_supp hV t h).elim
  invariant _ t h := (not_supp hV t h).elim
  identification := (emptyA hV).identification
  pinned :=
    { boundary_value := fun _ s => (noStratum hV s).elim
      face_value := fun _ _ _ _ h' => (not_supp hV _ h').elim
      prod_value := fun _ _ _ _ _ _ h₁ => (not_supp hV _ h₁).elim }
  continuous :=
    { boundary_section := fun _ s => (noStratum hV s).elim
      face_section := fun _ _ _ _ h' => (not_supp hV _ h').elim
      prod_section := fun _ _ _ _ _ h₁ => (not_supp hV _ h₁).elim }
  identification_eq := rfl
  theta_pinned :=
    { theta_value := fun _ t h => (not_supp hV t h).elim
      theta_section := fun _ t h => (not_supp hV t h).elim }

end Empty

/-! ### The unitor of the super tensor product -/

section Unitor

variable (R : Type) [CommRing R]

local instance : (curriedTensor (ModuleCat.{0} R)).Additive := ⟨by
  intro X Y f g
  ext Z
  simp [MonoidalPreadditive.add_whiskerRight]⟩

local instance (X : ModuleCat.{0} R) :
    Limits.PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).obj X) :=
  have : Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => Limits.preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => Iso.refl _) (by intros; simp [tensorLeft]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{0} R)).obj X)⟩

local instance (X : ModuleCat.{0} R) :
    Limits.PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).flip.obj X) :=
  have : Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => Limits.preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => β_ X Y)
      (by intros; simp [BraidedCategory.braiding_naturality_right]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{0} R)).flip.obj X)⟩

theorem lift_leftUnitor_inv (K : SuperComplex.Lift R) (i : ULift.{0} ℤ) :
    (λ_ K).inv.f i = (λ_ (K.X i)).inv ≫
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up (ULift.{0} ℤ)) 0
        (𝟙_ (ModuleCat.{0} R))).inv ▷ K.X i) ≫
      HomologicalComplex.ιTensorObj (𝟙_ (SuperComplex.Lift R)) K 0 i i (zero_add i) := by
  exact HomologicalComplex.leftUnitor'_inv K i

end Unitor

/-! ### Zero and constant F-modules of complexes -/

section Complexes

variable {R : Type} [CommRing R] {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}

theorem sub_of_isZero_module {M : ModuleCat.{0} R} (h : IsZero M) : Subsingleton M := by
  have e : 𝟙 M = 0 := h.eq_of_src _ _
  have zero : ∀ x : M, x = 0 := fun x => by
    have := congrArg (fun f : M ⟶ M => f.hom x) e
    simpa using this
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem sub_of_isZero {K : SuperComplex R} (h : IsZero K) (i : ℤ) : Subsingleton (K.X i) :=
  sub_of_isZero_module ((SuperComplex.isZero_iff_forall R K).1 h i)

theorem eq_of_isZero {K : SuperComplex R} (h : IsZero K) {i : ℤ} (x y : K.X i) : x = y :=
  @Subsingleton.elim _ (sub_of_isZero h i) x y

theorem heq_of_isZero {K : SuperComplex R} (hK : IsZero K) {i j : ℤ} (hij : i = j)
    (x : K.X i) (y : K.X j) : HEq x y := by
  subst hij
  exact heq_of_eq (eq_of_isZero hK x y)

theorem isZero_shiftCx (k : ℤ) {C : SuperComplex R} (h : IsZero C) :
    IsZero (AugmentedFlow.shiftCx k C) :=
  (SuperComplex.isZero_iff_forall R _).2 fun n => (SuperComplex.isZero_iff_forall R C).1 h (n - k)

theorem isZero_mappingCylinder {K L : SuperComplex R} (g : K ⟶ L) (hK : IsZero K)
    (hL : IsZero L) : IsZero (mappingCylinder g) := by
  refine (SuperComplex.isZero_iff_forall R _).2 fun n => ?_
  haveI := sub_of_isZero hK (n + 1)
  haveI := sub_of_isZero hK n
  haveI := sub_of_isZero hL n
  have : Subsingleton (cylTerm K L n) := by
    unfold cylTerm
    infer_instance
  have : Subsingleton ((mappingCylinder g).X n) := this
  exact ModuleCat.isZero_of_subsingleton _

/-- The F-module with prescribed zero values. -/
def zeroFModule (M : FlowTriple Q → SuperComplex R) (h : ∀ t, IsZero (M t)) :
    FModule (SuperComplex R) Q where
  obj := M
  prod _ _ _ _ _ := 0
  face _ _ _ _ := 0
  assoc _ _ _ _ := (h _).eq_of_tgt _ _
  face_face _ _ _ _ _ _ _ := (h _).eq_of_tgt _ _
  prod_face_left _ _ _ _ _ _ := (h _).eq_of_tgt _ _
  prod_face_right _ _ _ _ _ _ := (h _).eq_of_tgt _ _

theorem zero_not_supp (V : FModule (SuperComplex R) Q) (h : ∀ t, IsZero (V.obj t))
    (t : FlowTriple Q) : ¬ V.Supp t := fun hs =>
  FModule.Supp.minimal V (fun _ => False)
    (fun t ht => ht ⟨(h t).isInitial⟩)
    (fun _ _ _ _ _ a _ => a) (fun _ _ _ _ a => a) t hs

def zeroChains (V : FModule (SuperComplex R) Q) (h : ∀ t, IsZero (V.obj t))
    (deg : FlowTriple Q → ℤ) : Resolution.ChainSystemData V deg where
  chain _ := 0
  products _ _ := 0
  products_mem _ _ q hq := by simp at hq
  faces _ _ := 0
  faces_mem _ _ _ := rfl
  boundary t := eq_of_isZero (h t) _ _
  products_eq _ t _ _ _ _ := eq_of_isZero (h t) _ _
  faces_eq _ t _ _ _ := eq_of_isZero (h t) _ _

theorem constR_left_unit :
    ((λ_ (𝟙_ (SuperComplex R))).hom ▷ 𝟙_ (SuperComplex R)) ≫ (λ_ (𝟙_ (SuperComplex R))).hom =
      (α_ (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R))).hom ≫
        (𝟙_ (SuperComplex R) ◁ (λ_ (𝟙_ (SuperComplex R))).hom) ≫
          (λ_ (𝟙_ (SuperComplex R))).hom := by
  monoidal

/-- `R` in degree zero on every triple, with multiplication as products and identities as faces. -/
def constData (R : Type) [CommRing R] (Q : Generators.{0, 0} Y) : FModuleData (SuperComplex R) Q where
  obj _ := 𝟙_ (SuperComplex R)
  prod _ _ _ _ _ := (λ_ (𝟙_ (SuperComplex R))).hom
  face _ _ _ _ := 𝟙 (𝟙_ (SuperComplex R))

theorem constData_prodMap {T A B : FlowTriple Q} (d : ProdDatum T A B) :
    (constData R Q).prodMap d = (λ_ (𝟙_ (SuperComplex R))).hom := by
  rcases d with ⟨k, q, hl, hr, rfl, rfl⟩
  change tensorHom (𝟙 (𝟙_ (SuperComplex R))) (𝟙 (𝟙_ (SuperComplex R))) ≫
    (λ_ (𝟙_ (SuperComplex R))).hom = _
  rw [MonoidalCategory.tensor_id, Category.id_comp]

theorem constData_faceMap {T X : FlowTriple Q} (d : FaceDatum T X) :
    (constData R Q).faceMap d = 𝟙 (𝟙_ (SuperComplex R)) := by
  rcases d with ⟨k, h0, hn, rfl⟩
  change 𝟙 (𝟙_ (SuperComplex R)) ≫ 𝟙 (𝟙_ (SuperComplex R)) = _
  rw [Category.id_comp]

def constModule (R : Type) [CommRing R] (Q : Generators.{0, 0} Y) :
    FModule (SuperComplex R) Q where
  toFModuleData := constData R Q
  assoc d1 d2 d3 d4 := by
    rw [constData_prodMap, constData_prodMap, constData_prodMap, constData_prodMap]
    exact constR_left_unit
  face_face a b c d _ _ _ := by
    rw [constData_faceMap, constData_faceMap, constData_faceMap, constData_faceMap]
  prod_face_left d e d' e' _ _ := by
    rw [constData_prodMap, constData_prodMap, constData_faceMap, constData_faceMap]
    change (𝟙 (𝟙_ (SuperComplex R)) ▷ 𝟙_ (SuperComplex R)) ≫ (λ_ (𝟙_ (SuperComplex R))).hom =
      (λ_ (𝟙_ (SuperComplex R))).hom ≫ 𝟙 (𝟙_ (SuperComplex R))
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  prod_face_right d e d' e' _ _ := by
    rw [constData_prodMap, constData_prodMap, constData_faceMap, constData_faceMap]
    change (𝟙_ (SuperComplex R) ◁ 𝟙 (𝟙_ (SuperComplex R))) ≫ (λ_ (𝟙_ (SuperComplex R))).hom =
      (λ_ (𝟙_ (SuperComplex R))).hom ≫ 𝟙 (𝟙_ (SuperComplex R))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

def constEquiv (R : Type) [CommRing R] : R ≃ₗ[R] (𝟙_ (SuperComplex R)).X 0 :=
  ((HomologicalComplex.singleObjXSelf (ComplexShape.up (ULift.{0} ℤ)) (ULift.up 0)
    (𝟙_ (ModuleCat.{0} R))).symm).toLinearEquiv

theorem constModule_vanish (i : ℤ) (hi : i ≠ 0) :
    Subsingleton ((𝟙_ (SuperComplex R)).X i) :=
  sub_of_isZero_module (HomologicalComplex.isZero_single_obj_X
    (ComplexShape.up (ULift.{0} ℤ)) (ULift.up 0) (𝟙_ (ModuleCat.{0} R)) (ULift.up i)
    (fun h => hi (congrArg ULift.down h)))

theorem constModule_inv (y : (𝟙_ (SuperComplex R)).X 0) :
    ((λ_ (𝟙_ (SuperComplex R))).inv.f 0).hom y =
      FreeResolution.tensorElem (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) 0 0 0 rfl
        (constEquiv R 1) y := by
  have h1 : (λ_ (𝟙_ (SuperComplex R))).inv.f 0 =
      ((λ_ (𝟙_ (SuperComplex.Lift R))).inv ≫
        (𝟙 (𝟙_ (SuperComplex.Lift R)) ▷ 𝟙_ (SuperComplex.Lift R))).f (ULift.up 0) := rfl
  rw [h1, MonoidalCategory.id_whiskerRight, Category.comp_id, lift_leftUnitor_inv]
  rfl

theorem constModule_prod (a b : R) :
    ((λ_ (𝟙_ (SuperComplex R))).hom.f 0).hom
        (FreeResolution.tensorElem (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) 0 0 0 rfl
          (constEquiv R a) (constEquiv R b)) = constEquiv R (a * b) := by
  have smul1 : ∀ c : R, constEquiv R c = c • constEquiv R 1 := fun c => by
    rw [← map_smul, smul_eq_mul, mul_one]
  have key : FreeResolution.tensorElem (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) 0 0 0 rfl
      (constEquiv R a) (constEquiv R b) =
        ((λ_ (𝟙_ (SuperComplex R))).inv.f 0).hom (constEquiv R (a * b)) := by
    rw [constModule_inv]
    unfold FreeResolution.tensorElem
    congr 1
    rw [smul1 a, smul1 b, smul1 (a * b), TensorProduct.smul_tmul, smul_smul]
  rw [key]
  have := congrArg (fun f : 𝟙_ (SuperComplex R) ⟶ 𝟙_ (SuperComplex R) =>
    (f.f 0).hom (constEquiv R (a * b))) (λ_ (𝟙_ (SuperComplex R))).inv_hom_id
  exact this

theorem isPinnedFace_of_isZero {W : FModule (SuperComplex R) Q} {K : FlowTriple Q → SuperComplex R}
    (e : ∀ t, W.obj t ≅ K t) (hK : ∀ t, IsZero (K t)) {T X : FlowTriple Q} (d : FaceDatum T X)
    (f : K X ⟶ K T) : ResolutionPinning.IsPinnedFace W e d f :=
  (hK T).eq_of_tgt _ _

theorem isPinnedProd_of_isZero {W : FModule (SuperComplex R) Q} {K : FlowTriple Q → SuperComplex R}
    (e : ∀ t, W.obj t ≅ K t) (hK : ∀ t, IsZero (K t)) {T A B : FlowTriple Q}
    (d : ProdDatum T A B) (μ : HA.tensorCx (K A) (K B) ⟶ K T) :
    ResolutionPinning.IsPinnedProd W e d μ :=
  fun _ _ _ _ _ _ => eq_of_isZero (hK T) _ _

end Complexes

/-! ### The resolution data -/

theorem isEmpty_W (t : FlowTriple P) : IsEmpty (W.obj t) := inferInstanceAs (IsEmpty Empty)

/-- The constant map of the edge to the point. -/
def f₁ : SemiMap (SemiBase.stdSimplex 1) X.toSemiBase where
  app _ _ := PUnit.unit
  comm _ _ _ := rfl

theorem isEmpty_fW (t : FlowTriple (Generators.pullback f₁.toHom P)) :
    IsEmpty ((W.pullback f₁.toHom).obj t) := inferInstanceAs (IsEmpty Empty)

abbrev E₀ := emptyE isEmpty_W
abbrev A₀ := emptyA isEmpty_W
abbrev Om₀ := emptyOm isEmpty_W

def Γ₀ : GradedActionGroup PUnit where
  gr _ := 0
  a _ := 0
  gr_mul _ _ := by simp
  a_mul _ _ := by simp

local macro "vac" : tactic =>
  `(tactic| (intros; exact (noStratum isEmpty_fW (by assumption)).elim))

theorem pullbackIdentification :
    Nonempty (PullbackIdentification A₀ Om₀ f₁.toHom (emptyA isEmpty_fW) (emptyOm isEmpty_fW)) :=
  ⟨{ κ := fun t =>
      { toEquiv := @Equiv.equivOfIsEmpty _ _ ⟨fun s => noStratum isEmpty_fW s⟩
          ⟨fun s => noStratum isEmpty_W s⟩
        map_rel_iff' := fun {a} => (noStratum isEmpty_fW a).elim }
     κ_stratum := by vac
     κ_level := fun t x => ((isEmpty_fW t).false x).elim
     e := by vac
     e_point := by vac
     index_eq := fun _ => rfl
     r := by vac
     r_bijective := by vac
     r_spec := by vac
     h := by vac
     h_restriction := by vac
     h_level := by vac
     gen_act := fun _ _ _ => rfl
     gen_gr := rfl
     gen_a := rfl
     act_eq := fun _ t x => ((isEmpty_fW t).false x).elim
     strataAct_eq := by vac
     barAct_eq := fun _ _ a => Empty.elim a
     chartAct_eq := by vac
     θ := by vac
     θ_ω := fun t hF => (not_supp isEmpty_fW t hF).elim
     θ_act := fun _ t hF => (not_supp isEmpty_fW t hF).elim
     θ_interior := by vac
     θ_boundary := by vac }⟩

def atlasData : ResolutionAtlasData E₀ A₀ Om₀ 1 where
  toSemiMap := f₁
  pullbackDiagram := emptyE isEmpty_fW
  pullbackAtlas := emptyA isEmpty_fW
  pullbackOrientation := emptyOm isEmpty_fW
  pullback_fmodule := rfl
  B _ := ∅
  B_finite _ := Set.finite_empty
  B_invariant _ _ := Set.image_empty _
  pullback_pinned := pullbackIdentification

section Data

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

def subB : CornerAtlas (emptyE isEmpty_fW).toFlowCategoryDiagram where
  index _ := ↥(∅ : Set Empty)
  atlas t s := (noStratum isEmpty_fW s).elim
  baseStrata_eq t s := (noStratum isEmpty_fW s).elim

instance (t : FlowTriple (Generators.pullback f₁.toHom P)) : Finite (subB.index t) :=
  inferInstanceAs (Finite ↥(∅ : Set Empty))

def aug : AugmentedFlow.AugmentationData subB R where
  ident := (emptyIdentification isEmpty_fW subB).some
  valid := by vac
  units := by vac
  restrValid := by vac
  faceValid := by vac
  baseLabel _ a := (a.1 : Empty).elim
  baseLabel_spec := by vac
  seed _ a := (a.1 : Empty).elim

variable (t : FlowTriple (Generators.pullback f₁.toHom P))

theorem augCoherent : AugmentedFlow.Coherent (aug R) t := by
  constructor <;> vac

theorem augObsCoherent : AugmentedFlow.ObsCoherent (aug R) t := by
  constructor <;> vac

theorem augPushCoherent : AugmentedFlow.PushCoherent (aug R) t := by
  constructor
  vac

theorem hzA : IsZero (AugmentedFlow.augRel (augCoherent R t)) ∧
    IsZero (AugmentedFlow.augBd (augCoherent R t)) ∧
    IsZero (AugmentedFlow.augObs (augObsCoherent R t)) :=
  AugmentedFlow.augmented_isZero_of_not_supp (not_supp isEmpty_fW t) _ _

theorem hzrel : IsZero (AugmentedFlow.shiftCx (-t.vdim)
    (AugmentedFlow.augRel (augCoherent R t))) := isZero_shiftCx _ (hzA R t).1

theorem hzbd : IsZero (AugmentedFlow.shiftCx (-t.vdim)
    (AugmentedFlow.augBd (augCoherent R t))) := isZero_shiftCx _ (hzA R t).2.1

theorem hzobs : IsZero (AugmentedFlow.augObs (augObsCoherent R t)) := (hzA R t).2.2

theorem ezVac {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (F : HA.Diagram R S) (G : HA.Diagram R T) (hS : S → False) : HA.EZCommutes F G := by
  intro n x
  have h : ∀ p q, Subsingleton (HA.flagColumn (F.tensor G) p q) := fun p q => by
    have : IsEmpty (HA.BarFlag (S × T) p) := ⟨fun σ => hS (σ 0).1⟩
    exact ⟨fun x y => DFinsupp.ext fun i => isEmptyElim i⟩
  have : Subsingleton (HA.flagSum (F.tensor G) (n + 1)) :=
    ⟨fun x y => DFinsupp.ext fun p => @Subsingleton.elim _ (h p _) _ _⟩
  exact Subsingleton.elim _ _

def relF : FModule (SuperComplex R) (Generators.pullback f₁.toHom P) :=
  zeroFModule _ (hzrel R)

def bdF : FModule (SuperComplex R) (Generators.pullback f₁.toHom P) :=
  zeroFModule _ (hzbd R)

def obsF : FModule (SuperComplex R) (Generators.pullback f₁.toHom P) :=
  zeroFModule _ (hzobs R)

def bdArr : bdF R ⟶ relF R where
  app t := AugmentedFlow.shiftMap (AugmentedFlow.augArrow (augCoherent R t)) (-t.vdim)
  comm_prod _ _ _ _ _ := (hzrel R _).eq_of_tgt _ _
  comm_face _ _ _ _ := (hzrel R _).eq_of_tgt _ _

def faceD {T X : FlowTriple (Generators.pullback f₁.toHom P)} (d : FaceDatum T X) :
    ResolutionPinning.FaceData (aug R) (augCoherent R) (augObsCoherent R) (augPushCoherent R) d where
  face := by
    constructor
    vac
  obsFace := by
    constructor
    vac
  sStar := by
    unfold AugmentedFlow.SStarFace
    exact (hzobs R _).eq_of_tgt _ _

def prodInput {T A B : FlowTriple (Generators.pullback f₁.toHom P)} (d : ProdDatum T A B) :
    AugmentedFlow.ProductInput (aug R) d where
  atlas := by vac
  isProduct := by vac
  units := by vac
  exterior := by vac
  valid := by vac
  ident := by vac
  ident_idx := by vac
  ident_chart := by vac
  ident_gam := by vac
  ident_obs := by vac

def prodD {T A B : FlowTriple (Generators.pullback f₁.toHom P)} (d : ProdDatum T A B) :
    ResolutionPinning.ProdData (aug R) (augCoherent R) (augObsCoherent R) (augPushCoherent R) d where
  input := prodInput R d
  prod := by
    constructor
    vac
  obs := by
    constructor
    vac
  ez := ezVac R _ _ fun s => noStratum isEmpty_fW s
  ezObs := ezVac R _ _ fun s => noStratum isEmpty_fW s
  sStar := by
    unfold AugmentedFlow.SStarProd
    exact (hzobs R _).eq_of_tgt _ _

def chainData : ResolutionChainData E₀ A₀ Om₀ 1 R where
  toResolutionAtlasData := atlasData
  subAtlasB := subB
  subAtlasB_index _ := Equiv.refl _
  subAtlasB_chartHomeo t s := (noStratum isEmpty_fW s).elim
  subAtlasB_isRestriction t s := (noStratum isEmpty_fW s).elim
  subAtlasB_chartLevel t s := (noStratum isEmpty_fW s).elim
  subAtlasB_orientData t s := (noStratum isEmpty_fW s).elim
  augData := aug R
  augData_ident_restr t s := (noStratum isEmpty_fW s).elim
  augData_ident_face _ s := (noStratum isEmpty_fW s).elim
  augData_ident_prod _ s := (noStratum isEmpty_fW s).elim
  augCoh := augCoherent R
  augObsCoh := augObsCoherent R
  augPushCoh := augPushCoherent R
  obsLabel α := Empty.elim α.2.1
  obsLabel_spec t s := (noStratum isEmpty_fW s).elim
  obsLabel_act _ α := Empty.elim α.2.1
  cycle α := Empty.elim α.2.1
  cycle_invariant _ α := Empty.elim α.2.1
  augData_baseLabel _ a := (a.1 : Empty).elim
  augData_seed _ a := (a.1 : Empty).elim
  relFModule := relF R
  relIso t := (show IsZero ((relF R).obj t) from hzrel R t).iso (hzrel R t)
  relSupp t ht := (zero_not_supp (relF R) (hzrel R) t ht).elim
  chainSystem := zeroChains (relF R) (hzrel R) _
  relAct _ _ := 0
  relAct_one t := heq_of_eq ((hzrel R t).eq_of_src _ _)
  relAct_mul g h t := heq_of_eq ((hzrel R t).eq_of_src _ _)
  relAct_pinned g t :=
    ⟨fun s => (noStratum isEmpty_fW s).elim, ⟨by vac, by vac, by vac, by vac⟩, by
      unfold ResolutionPinning.RelActNatural; vac, (hzrel R _).eq_of_tgt _ _⟩
  chain_invariant g t := heq_of_isZero (hzrel R _)
    (show FreeResolution.cochainDegree t =
      FreeResolution.cochainDegree ((emptyE isEmpty_fW).gen.triple g t) from rfl) _ _
  bdFModule := bdF R
  bdIso t := (show IsZero ((bdF R).obj t) from hzbd R t).iso (hzbd R t)
  bdArrow := bdArr R
  bdArrow_eq t := (hzbd R t).eq_of_src _ _
  faceData d := faceD R d
  prodData d := prodD R d
  virtualPinned :=
    { rel_face := fun _ => isPinnedFace_of_isZero _ (hzrel R) _ _
      rel_prod := fun _ => isPinnedProd_of_isZero _ (hzrel R) _ _
      bd_face := fun _ => isPinnedFace_of_isZero _ (hzbd R) _ _
      bd_prod := fun _ => isPinnedProd_of_isZero _ (hzbd R) _ _ }
  mu _ := 0
  mu_closed _ := map_zero _
  d_chain _ := (map_zero _).trans (map_zero _).symm
  coneIso t h := (not_supp isEmpty_fW t h).elim
  pair_class t h := (not_supp isEmpty_fW t h).elim
  coneIso_pinned t h := (not_supp isEmpty_fW t h).elim

instance (t : FlowTriple (Generators.pullback (chainData R).toSemiMap.toHom P)) :
    Finite ((chainData R).subAtlasB.index t) :=
  inferInstanceAs (Finite ↥(∅ : Set Empty))

def replacementData : (obsF R).CofibrantReplacement where
  Q := obsF R
  Qcof :=
    { obj := fun t i => by
        haveI : Subsingleton (((obsF R).obj t).X i) := sub_of_isZero (hzobs R t) i
        exact Module.Projective.of_free
      boundary := fun t h => (zero_not_supp (obsF R) (hzobs R) t h).elim }
  π := FModule.Hom.id _
  surj _ _ x := ⟨x, rfl⟩
  qis t i := by
    change IsIso ((Hf R i).map (𝟙 ((obsF R).obj t)))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  supp _ := Iff.rfl
  cyl t := by
    refine ⟨(obsF R).obj t, fun i => ?_, 𝟙 _, (show IsZero ((obsF R).obj t) from hzobs R t).iso
      (isZero_mappingCylinder _ (hzobs R t) (hzobs R t)), (hzobs R t).eq_of_tgt _ _⟩
    haveI : Subsingleton (((obsF R).obj t).X i) := sub_of_isZero (hzobs R t) i
    exact Module.Projective.of_free

def fundamentalData : ResolutionFundamentalData E₀ A₀ Om₀ 1 R where
  toResolutionChainData := chainData R
  obstruction := obsF R
  obsIso t := (show IsZero ((obsF R).obj t) from hzobs R t).iso (hzobs R t)
  obstructionPinned :=
    { face := fun _ => isPinnedFace_of_isZero _ (hzobs R) _ _
      prod := fun _ => isPinnedProd_of_isZero _ (hzobs R) _ _ }
  obstruction_supp t h := (zero_not_supp (obsF R) (hzobs R) t h).elim
  obstruction_strata t := by
    haveI : IsEmpty (FModule.Strata (obsF R) t) := ⟨fun s =>
      zero_not_supp (obsF R) (hzobs R) t ((FModule.Strata.nonempty_iff (obsF R) t).1 ⟨s⟩)⟩
    infer_instance
  replacement := replacementData R
  sStarData :=
    { app := fun t => AugmentedFlow.sStar (augPushCoherent R t) (augCoherent R t)
        (augObsCoherent R t)
      comm_prod := fun _ _ _ _ _ => (hzobs R _).eq_of_tgt _ _
      comm_face := fun _ _ _ _ => (hzobs R _).eq_of_tgt _ _ }
  sStarData_eq t := (hzobs R t).eq_of_tgt _ _
  lamSystem := zeroChains (obsF R) (hzobs R) _
  pi_lamTilde t := eq_of_isZero (hzobs R t) _ _
  replacementAct _ _ := 0
  replacementAct_one t := heq_of_eq ((hzobs R t).eq_of_src _ _)
  replacementAct_mul g h t := heq_of_eq ((hzobs R t).eq_of_src _ _)
  replacementAct_face _ T _ _ _ _ :=
    (show IsZero ((obsF R).obj _) from hzobs R _).eq_of_tgt _ _
  replacementAct_prod _ T _ _ _ _ _ _ :=
    (show IsZero ((obsF R).obj _) from hzobs R _).eq_of_tgt _ _
  replacementAct_π g t :=
    ⟨fun s => (noStratum isEmpty_fW s).elim, ⟨by vac, by vac, by vac, by vac⟩, by
      unfold ResolutionPinning.ObsActNatural; vac, (hzobs R _).eq_of_tgt _ _⟩
  lamTilde_invariant g t := heq_of_isZero (hzobs R _)
    (show FreeResolution.cochainDegree t =
      FreeResolution.cochainDegree ((emptyE isEmpty_fW).gen.triple g t) from rfl) _ _
  const := constModule R _
  constIso _ := constEquiv R
  const_vanish _ i hi := constModule_vanish i hi
  const_prod _ _ _ _ _ a b := constModule_prod a b
  const_face _ _ _ _ _ := rfl
  fundamentalCycle _ := 0
  fundamentalCycle_closed _ := map_zero _
  fundamentalCycle_eq_cycleOn t h := (not_supp isEmpty_fW t h).elim
  fundamentalMap :=
    { app := fun _ => 0
      comm_prod := fun t k q hl hr =>
        (SuperComplex.isZero_tensor_left R (hzobs R _) _).eq_of_src _ _
      comm_face := fun _ _ _ _ => by rw [zero_comp]; exact comp_zero.symm }
  fundamental_to_one t h := (not_supp isEmpty_fW t h).elim
  fundamental_invariant _ _ _ := rfl

end Data

/-- Regression: the resolution data exists for empty flow spaces over the edge of the point. -/
theorem nonempty_resolutionData : Nonempty (ResolutionData E₀ A₀ Om₀ ℤ 1) :=
  ⟨fundamentalData ℤ⟩

end ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression

end

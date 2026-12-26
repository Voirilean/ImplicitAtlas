import ImplicitAtlas.Specs.Full.FA.FlowDescent

/-! Counterexample to the statement of card XT3_FLOER_RESOLUTION: with all flow spaces empty there
is no resolution data over the edge of the point, because `fundamental_to_one` is also demanded on
triples outside the support, where the obstruction complex vanishes. -/
noncomputable section
namespace XT3FloerResolutionCounterexample
open ImplicitAtlas.Full ImplicitAtlas.Full.FA CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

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

/-- No triple lies in the support of an F-module of empty spaces. -/
theorem not_supp {Z : SemiBase.{0}} {Q : Generators.{0, 0} Z} (V : FModule TopCat.{0} Q)
    (h : ∀ t, IsEmpty (V.obj t)) (t : FlowTriple Q) : ¬ V.Supp t := fun hs =>
  FModule.Supp.minimal V (fun _ => False)
    (fun t ht => ht ((TopCat.isInitialObj_iff _).mpr (h t)))
    (fun _ _ _ _ _ a _ => a) (fun _ _ _ _ a => a) t hs

theorem isEmpty_strata (t : FlowTriple P) : IsEmpty (W.Strata t) :=
  ⟨fun s => not_supp W (fun _ => inferInstanceAs (IsEmpty Empty)) t
    ((FModule.Strata.nonempty_iff W t).1 ⟨s⟩)⟩

def D : FlowCategoryDiagram X.toSemiBase P where
  X := W
  compactSpace _ := inferInstanceAs (CompactSpace Empty)
  t2Space _ := inferInstanceAs (T2Space Empty)
  strataFinite t := by
    haveI := isEmpty_strata t
    infer_instance
  stratification t :=
    { level := fun x => (x : Empty).elim
      upper_open := fun s => ((isEmpty_strata t).false s).elim
      boundary := ∅
      boundary_downward := fun _ _ _ h => h.elim
      dim := fun s => ((isEmpty_strata t).false s).elim }
  stratification_boundary t := by
    ext s
    exact ((isEmpty_strata t).false s).elim
  stratification_dim t s := ((isEmpty_strata t).false s).elim
  stratumHomeo t s := ((isEmpty_strata t).false s).elim
  level_face _ _ _ _ x := (x : Empty).elim
  level_prod _ _ _ _ _ x _ := (x : Empty).elim
  finiteness n σ := by
    have h : ∀ (p : P.gen (X.toSemiBase.vertex σ)) (q : P.gen (X.toSemiBase.lastVertex σ)),
        ¬ Nonempty (W.space σ p q) := by
      rintro p q ⟨x⟩
      unfold FModule.space at x
      split at x
      · exact (x : Empty).elim
      · exact x.elim
    refine ⟨fun p M => ?_, ⟨0, fun p q hq => (h p q hq).elim⟩⟩
    have e : {q : P.gen (X.toSemiBase.lastVertex σ) | Nonempty (W.space σ p q) ∧
        P.action _ q < P.action _ p + M} = ∅ :=
      Set.eq_empty_iff_forall_not_mem.mpr fun q hq => h p q hq.1
    rw [e]
    exact Set.finite_empty

def G : GeneratorAction X.toSemiBase P PUnit where
  act _ _ p := p
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  free _ g _ _ := Subsingleton.elim g 1
  gr _ := 0
  a _ := 0
  grade_act _ _ _ := by simp [P]
  action_act _ _ _ := by simp [P]
  gr_hom _ _ := by simp
  a_hom _ _ := by simp

def E : EquivariantFlowCategoryDiagram X.toSemiBase P PUnit where
  toFlowCategoryDiagram := D
  gen := G
  act _ _ x := (x : Empty).elim
  act_one _ x := (x : Empty).elim
  act_mul _ _ _ x := (x : Empty).elim
  act_face _ _ _ _ x := (x : Empty).elim
  act_prod _ _ _ _ _ x _ := (x : Empty).elim
  strataAct _ {t} s := ((isEmpty_strata t).false s).elim
  strataAct_one {t} s := ((isEmpty_strata t).false s).elim
  strataAct_mul _ _ {t} s := ((isEmpty_strata t).false s).elim
  strataAct_level _ _ x := (x : Empty).elim
  strataAct_mono _ {t} s _ _ := ((isEmpty_strata t).false s).elim

theorem noS (t : FlowTriple P) (s : E.X.Strata t) : False := (isEmpty_strata t).false s

def C : CornerAtlas E.toFlowCategoryDiagram where
  index _ := Empty
  atlas t s := (noS t s).elim
  baseStrata_eq t s := (noS t s).elim

def A : EquivariantCornerAtlas E where
  toCornerAtlas := C
  identification :=
    { restr := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      face := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      prod := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      restr_isRestriction := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      restr_level := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      face_isRestriction := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      face_level := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      prod_isRestrictionOfProd := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      prod_level := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      restr_trans := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      face_restr := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      prod_restr := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      face_face := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      prod_face_left := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      prod_face_right := by intros; exact ((isEmpty_strata _).false (by assumption)).elim
      prod_assoc := by intros; exact ((isEmpty_strata _).false (by assumption)).elim }
  barAct _ _ a := a.elim
  barAct_one _ a := a.elim
  barAct_mul _ _ _ a := a.elim
  strataAct_translate _ t s := (noS t s).elim
  lift _ t s _ := (noS t s).elim
  lift_spec _ t s _ := (noS t s).elim
  chartAct _ t s _ := (noS t s).elim
  chartAct_isRestriction _ t s := (noS t s).elim
  chartAct_level _ t s _ _ := (noS t s).elim
  chartAct_one t s _ _ := (noS t s).elim
  chartAct_mul _ _ t s _ _ := (noS t s).elim
  chartAct_restr _ t s _ _ _ _ _ _ := (noS t s).elim
  chartAct_face _ _ _ _ _ _ s _ _ := (noS _ s).elim
  chartAct_prod _ _ _ _ _ _ _ _ sA _ _ _ _ := (noS _ sA).elim

theorem noSupp (t : FlowTriple P) : ¬ E.X.Supp t :=
  not_supp W (fun _ => inferInstanceAs (IsEmpty Empty)) t

def Om : CornerAtlas.EquivariantCoherentOrientation E A where
  O t s := (noS t s).elim
  isOrientation t s := (noS t s).elim
  orientationCompatible t s := (noS t s).elim
  locallyOrientable t s := (noS t s).elim
  d t s := (noS t s).elim
  boundaryIso t s := (noS t s).elim
  boundaryReadout t s := (noS t s).elim
  boundarySection t s := (noS t s).elim
  normalData t s := (noS t s).elim
  ω t h := (noSupp t h).elim
  ω_section t h := (noSupp t h).elim
  prodIso _ _ _ _ _ h₁ := (noSupp _ h₁).elim
  faceIso _ _ _ _ h' := (noSupp _ h').elim
  prod_law t h := (noSupp t h).elim
  face_law t h := (noSupp t h).elim
  doubleFace t s := (noS t s).elim
  θ _ t h := (noSupp t h).elim
  invariant _ t h := (noSupp t h).elim

def Γ : GradedActionGroup PUnit where
  gr _ := 0
  a _ := 0
  gr_mul _ _ := by simp
  a_mul _ _ := by simp

/-- The obstruction complex vanishes off the support, so there is no resolution data. -/
theorem no_resolutionData (ρ : ResolutionData E A Om ℤ 1) : False := by
  let t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P) :=
    ⟨1, topStdSimplex 1, PUnit.unit, PUnit.unit, Or.inl Nat.one_pos⟩
  have hns : ¬ ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t := by
    refine not_supp _ (fun u => ?_) t
    rw [ρ.pullback_fmodule]
    exact inferInstanceAs (IsEmpty Empty)
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hz : IsZero (ρ.obstruction.obj t) :=
    (AugmentedFlow.augmented_isZero_of_not_supp hns (ρ.augCoh t) (ρ.augObsCoh t)).2.2.of_iso
      (ρ.obsIso t)
  have h0 : IsZero ((ρ.obstruction.obj t).X 0) :=
    (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.up ℤ) 0).map_isZero hz
  have hzero : ∀ x : (ρ.obstruction.obj t).X 0, x = 0 := by
    intro x
    have e : 𝟙 ((ρ.obstruction.obj t).X 0) = 0 := h0.eq_of_src _ _
    exact congrArg (fun f => f.hom x) e
  have h1 := ρ.fundamental_to_one t 0 (by rw [map_zero]; exact (hzero _).symm)
  rw [map_zero] at h1
  have h2 : (ρ.constIso t).symm 0 = (ρ.constIso t).symm ((ρ.constIso t) 1) := by rw [h1]
  rw [map_zero, LinearEquiv.symm_apply_apply] at h2
  exact zero_ne_one h2

/-- The statement of the card is false. -/
theorem refutes :
    ¬ ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (_ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      ∀ (n : ℕ) (σ : X.cell n), ∃ ρ : ResolutionData E A ω R n,
        ρ.toSemiMap.app n (topStdSimplex n) = σ := by
  intro h
  obtain ⟨ρ, -⟩ := h X P PUnit E A Om ℤ Γ ⟨rfl, rfl⟩ ⟨PUnit.unit⟩ 1 PUnit.unit
  exact no_resolutionData ρ

end XT3FloerResolutionCounterexample

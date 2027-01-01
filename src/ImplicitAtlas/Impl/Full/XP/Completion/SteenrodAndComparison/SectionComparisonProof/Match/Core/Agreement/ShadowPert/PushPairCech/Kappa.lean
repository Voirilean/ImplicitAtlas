import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech.Pull
import ImplicitAtlas.Impl.Full.DR.CompactDual.Gamma

/-!
# The comparison from rigid Čech cohomology to compact Čech cohomology

A rigid cover `V` together with a finite compact cover `C` refining it through labels gives a map
`H^q(Tot K(V)) → ˇH^q(X; F)`.  The map does not depend on the compact cover or the labels, is
compatible with refinements of `V`, and therefore descends to the direct limit over rigid covers.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.DR.CompactDual

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (F G : HA.KComplex ℚ X)

/-- A finite compact cover refining a rigid cover `V` through labels. -/
structure PullData (V : RigidCover X) where
  /-- The number of pieces. -/
  m : ℕ
  /-- The compact cover. -/
  C : CompactCover X m
  /-- The label of each piece. -/
  f : Fin m → RigidIndex X
  /-- Each piece lies in the closure of the open set of its label. -/
  sub : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))

/-- The map on cohomology attached to one datum. -/
def repMap (q : ℤ) {V : RigidCover X} (a : PullData V) :
    (RigidCech.kSystem F V).total.homology q →ₗ[ℚ] HA.CompactCech.compactCechH F q :=
  (HA.CompactCech.refinementRelations F q).mkQ ∘ₗ HA.CompactCech.coverIn F q a.C ∘ₗ
    (HomologicalComplex.homologyMap (pullC F a.C V a.f a.sub) q).hom

theorem repMap_apply (q : ℤ) {V : RigidCover X} (a : PullData V)
    (x : (RigidCech.kSystem F V).total.homology q) :
    repMap F q a x = (HA.CompactCech.refinementRelations F q).mkQ (HA.CompactCech.coverIn F q a.C
      (HomologicalComplex.homologyMap (pullC F a.C V a.f a.sub) q x)) := rfl

/-- Restricting a datum along a refinement of compact covers does not change the map. -/
theorem repMap_restrict (q : ℤ) {V : RigidCover X} (a d : PullData V) (g : Fin a.m → Fin d.m)
    (h : d.C.Refines a.C g) (hf : ∀ j, d.f (g j) = a.f j) : repMap F q d = repMap F q a := by
  have h1 : pullC F d.C V d.f d.sub ≫ HA.CompactCech.cechRefine d.C a.C g h F =
      pullC F a.C V a.f a.sub := by
    unfold pullC
    rw [Category.assoc, toC_refine, ← Category.assoc]
    congr 1
    exact faceDatum_comp F _ _ _ _ _ _ g d.f a.f (funext hf) _ _ _
  apply LinearMap.ext
  intro x
  rw [repMap_apply, repMap_apply, HA.CompactCech.coverIn_refine d.C a.C g h F q]
  refine congrArg (fun z => (HA.CompactCech.refinementRelations F q).mkQ
    (HA.CompactCech.coverIn F q a.C z)) ?_
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, h1]

/-- Two compact covers side by side. -/
def unionCover {m m' : ℕ} (C : CompactCover X m) (C' : CompactCover X m') :
    CompactCover X (m + m') where
  piece := Fin.addCases (motive := fun _ => KSet X) C.piece C'.piece
  cover x := by
    obtain ⟨i, hi⟩ := C.cover x
    exact ⟨Fin.castAdd m' i, by rw [Fin.addCases_left]; exact hi⟩

/-- The disjoint union of two data for the same rigid cover. -/
def unionData {V : RigidCover X} (a b : PullData V) : PullData V where
  m := a.m + b.m
  C := unionCover a.C b.C
  f := Fin.addCases (motive := fun _ => RigidIndex X) a.f b.f
  sub := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · change ((Fin.addCases (motive := fun _ => KSet X) a.C.piece b.C.piece
        (Fin.castAdd b.m j))).1 ⊆ _
      rw [Fin.addCases_left, Fin.addCases_left]
      exact a.sub j
    · change ((Fin.addCases (motive := fun _ => KSet X) a.C.piece b.C.piece
        (Fin.natAdd a.m j))).1 ⊆ _
      rw [Fin.addCases_right, Fin.addCases_right]
      exact b.sub j

/-- The map attached to a datum does not depend on the datum. -/
theorem repMap_eq (q : ℤ) {V : RigidCover X} (a b : PullData V) : repMap F q a = repMap F q b := by
  have ha : repMap F q (unionData a b) = repMap F q a := by
    refine repMap_restrict F q a (unionData a b) (Fin.castAdd b.m) (fun j => ?_)
      (fun j => Fin.addCases_left (motive := fun _ => RigidIndex X) (left := a.f) (right := b.f) j)
    change (a.C.piece j).1 ⊆ (Fin.addCases (motive := fun _ => KSet X) a.C.piece b.C.piece
      (Fin.castAdd b.m j)).1
    rw [Fin.addCases_left]
  have hb : repMap F q (unionData a b) = repMap F q b := by
    refine repMap_restrict F q b (unionData a b) (Fin.natAdd a.m) (fun j => ?_)
      (fun j => Fin.addCases_right (motive := fun _ => RigidIndex X) (left := a.f) (right := b.f) j)
    change (b.C.piece j).1 ⊆ (Fin.addCases (motive := fun _ => KSet X) a.C.piece b.C.piece
      (Fin.natAdd a.m j)).1
    rw [Fin.addCases_right]
  exact ha.symm.trans hb

/-- A datum for a finer rigid cover is a datum for a coarser one. -/
def PullData.ofLe {V W : RigidCover X} (h : V ≤ W) (a : PullData W) : PullData V :=
  ⟨a.m, a.C, a.f, fun j => (a.sub j).trans (closure_mono (h (a.f j)))⟩

theorem repMap_kRefine (q : ℤ) {V W : RigidCover X} (h : V ≤ W) (a : PullData W)
    (x : (RigidCech.kSystem F V).total.homology q) :
    repMap F q a (HomologicalComplex.homologyMap (RigidCech.kRefine F h).total q x) =
      repMap F q (a.ofLe h) x := by
  have h1 : (RigidCech.kRefine F h).total ≫ pullC F a.C W a.f a.sub =
      pullC F a.C V a.f (a.ofLe h).sub := by
    unfold pullC
    rw [← Category.assoc, pull_kRefine F a.C V a.f h a.sub (a.ofLe h).sub]
  rw [repMap_apply, repMap_apply]
  refine congrArg (fun z => (HA.CompactCech.refinementRelations F q).mkQ
    (HA.CompactCech.coverIn F q a.C z)) ?_
  change (HomologicalComplex.homologyMap (pullC F a.C W a.f a.sub) q)
      (HomologicalComplex.homologyMap (RigidCech.kRefine F h).total q x) =
    HomologicalComplex.homologyMap (pullC F a.C V a.f (a.ofLe h).sub) q x
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, h1]

/-- The compact cover by the closures of the fibres of a rigid cover. -/
def canonData (V : RigidCover X) : PullData V :=
  let s := V.finite_values.toFinset
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hs : ∀ j, ∃ y, V.U y = (e j).val := fun j =>
    V.finite_values.mem_toFinset.1 (e j).property
  { m := s.card
    C :=
      { piece := fun j => ⟨closure {x | V.U x = (e j).val}, isClosed_closure.isCompact⟩
        cover := fun x => by
          refine ⟨e.symm ⟨V.U x, V.finite_values.mem_toFinset.2 ⟨x, rfl⟩⟩, subset_closure ?_⟩
          change V.U x = (e (e.symm _)).val
          rw [e.apply_symm_apply] }
    f := fun j => Classical.choose (hs j)
    sub := fun j x hx => by
      have h := Classical.choose_spec (hs j)
      change x ∈ closure (V.U (Classical.choose (hs j)))
      rw [h]
      exact subset_closure (V.closedFiber _ hx) }

/-- The map on the cohomology of one rigid cover. -/
def repCanon (q : ℤ) (V : RigidCover X) :
    (RigidCech.kSystem F V).total.homology q →ₗ[ℚ] HA.CompactCech.compactCechH F q :=
  repMap F q (canonData V)

theorem repCanon_refine (q : ℤ) {V W : RigidCover X} (h : V ≤ W)
    (x : (RigidCech.kSystem F V).total.homology q) :
    repCanon F q W (HomologicalComplex.homologyMap (RigidCech.kRefine F h).total q x) =
      repCanon F q V x := by
  rw [repCanon, repMap_kRefine, repCanon, repMap_eq F q ((canonData W).ofLe h) (canonData V)]

/-! ## Representatives in the direct limit -/

theorem kCech_exists_rep (q : ℤ) (y : (RigidCech.kCech F).X q) :
    ∃ (V : RigidCover X) (w : (RigidCech.kSystem F V).total.X q),
      (RigidCech.kCechIn F V).f q w = y := by
  have hc := isColimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) q)
    (colimit.isColimit (RigidCech.kCechFunctor F))
  exact Concrete.isColimit_exists_rep _ hc y

theorem kCech_eq_zero (q : ℤ) (V : RigidCover X) (w : (RigidCech.kSystem F V).total.X q)
    (hw : (RigidCech.kCechIn F V).f q w = 0) :
    ∃ (W : RigidCover X) (h : V ≤ W), (RigidCech.kRefine F h).total.f q w = 0 := by
  have hc := isColimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) q)
    (colimit.isColimit (RigidCech.kCechFunctor F))
  obtain ⟨W, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq
    (RigidCech.kCechFunctor F ⋙ HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) q)
    hc (i := V) (j := V) w 0
    (hw.trans (map_zero ((RigidCech.kCechIn F V).f q).hom).symm)
  refine ⟨W, leOfHom f, hfg.trans ?_⟩
  exact map_zero ((RigidCech.kRefine F (leOfHom g)).total.f q).hom

theorem kRefine_total_trans {V W Y : RigidCover X} (h : V ≤ W) (g : W ≤ Y) :
    (RigidCech.kRefine F (h.trans g)).total =
      (RigidCech.kRefine F h).total ≫ (RigidCech.kRefine F g).total := by
  rw [RigidCech.kRefine_comp, FaceSystem.Hom.total_comp]

theorem kRefine_in_apply (q : ℤ) {V W : RigidCover X} (h : V ≤ W)
    (w : (RigidCech.kSystem F V).total.X q) :
    (RigidCech.kCechIn F W).f q ((RigidCech.kRefine F h).total.f q w) =
      (RigidCech.kCechIn F V).f q w := by
  have h1 := congrArg (fun φ => φ.f q w) (RigidCech.kCechIn_refine F h)
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using h1

theorem homology_in_refine (q : ℤ) {V W : RigidCover X} (h : V ≤ W)
    (z : (RigidCech.kSystem F V).total.homology q) :
    HomologicalComplex.homologyMap (RigidCech.kCechIn F W) q
        (HomologicalComplex.homologyMap (RigidCech.kRefine F h).total q z) =
      HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, RigidCech.kCechIn_refine]

theorem homology_exists_rep (q : ℤ) (y : (RigidCech.kCech F).homology q) :
    ∃ (V : RigidCover X) (z : (RigidCech.kSystem F V).total.homology q),
      HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z = y := by
  obtain ⟨c, rfl⟩ := Gamma.homologyπ_surjective q y
  obtain ⟨V, w, hw⟩ := kCech_exists_rep F q ((RigidCech.kCech F).iCycles q c)
  have hd : (RigidCech.kCechIn F V).f (q + 1)
      ((RigidCech.kSystem F V).total.d q (q + 1) w) = 0 := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.Hom.comm, ModuleCat.comp_apply, hw,
      Gamma.d_iCycles_apply]
  obtain ⟨W, h, h0⟩ := kCech_eq_zero F (q + 1) V _ hd
  have hz : (RigidCech.kSystem F W).total.d q (q + 1)
      ((RigidCech.kRefine F h).total.f q w) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]
    exact h0
  obtain ⟨c', hc'⟩ := Gamma.exists_cycle q _ hz
  refine ⟨W, (RigidCech.kSystem F W).total.homologyπ q c', ?_⟩
  rw [Gamma.map_homologyπ]
  refine congrArg ((RigidCech.kCech F).homologyπ q) ?_
  apply (ModuleCat.mono_iff_injective ((RigidCech.kCech F).iCycles q)).1 inferInstance
  rw [Gamma.iCycles_map, hc', kRefine_in_apply, hw]

theorem homology_eq_zero (q : ℤ) (V : RigidCover X)
    (z : (RigidCech.kSystem F V).total.homology q)
    (hz : HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z = 0) :
    ∃ (W : RigidCover X) (h : V ≤ W),
      HomologicalComplex.homologyMap (RigidCech.kRefine F h).total q z = 0 := by
  obtain ⟨c, rfl⟩ := Gamma.homologyπ_surjective q z
  rw [Gamma.map_homologyπ, Gamma.homologyπ_eq_zero_iff] at hz
  obtain ⟨y, hy⟩ := hz
  rw [Gamma.iCycles_map] at hy
  obtain ⟨U, b, hb⟩ := kCech_exists_rep F (q - 1) y
  obtain ⟨T, hVT, hUT⟩ : ∃ T, V ≤ T ∧ U ≤ T :=
    ⟨V.common U, V.le_common_left U, V.le_common_right U⟩
  set c0 := (RigidCech.kSystem F V).total.iCycles q c with hc0
  have h0 : (RigidCech.kCechIn F T).f q
      ((RigidCech.kSystem F T).total.d (q - 1) q ((RigidCech.kRefine F hUT).total.f (q - 1) b) -
        (RigidCech.kRefine F hVT).total.f q c0) = 0 := by
    rw [map_sub, sub_eq_zero, kRefine_in_apply, ← hy, ← ModuleCat.comp_apply,
      ← HomologicalComplex.Hom.comm, ModuleCat.comp_apply, kRefine_in_apply, hb]
  obtain ⟨W, hTW, h1⟩ := kCech_eq_zero F q T _ h0
  rw [map_sub, sub_eq_zero] at h1
  refine ⟨W, hVT.trans hTW, ?_⟩
  rw [Gamma.map_homologyπ, Gamma.homologyπ_eq_zero_iff, Gamma.iCycles_map, ← hc0]
  refine ⟨(RigidCech.kRefine F (hUT.trans hTW)).total.f (q - 1) b, ?_⟩
  rw [kRefine_total_trans F hUT hTW, kRefine_total_trans F hVT hTW, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, ← h1,
    ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

/-- The value on the direct limit may be computed on any representative. -/
theorem repCanon_wd (q : ℤ) {V V' : RigidCover X}
    (z : (RigidCech.kSystem F V).total.homology q)
    (z' : (RigidCech.kSystem F V').total.homology q)
    (h : HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z =
      HomologicalComplex.homologyMap (RigidCech.kCechIn F V') q z') :
    repCanon F q V z = repCanon F q V' z' := by
  obtain ⟨T, hVT, hVT'⟩ : ∃ T, V ≤ T ∧ V' ≤ T :=
    ⟨V.common V', V.le_common_left V', V.le_common_right V'⟩
  have h0 : HomologicalComplex.homologyMap (RigidCech.kCechIn F T) q
      (HomologicalComplex.homologyMap (RigidCech.kRefine F hVT).total q z -
        HomologicalComplex.homologyMap (RigidCech.kRefine F hVT').total q z') = 0 := by
    rw [map_sub, sub_eq_zero, homology_in_refine, homology_in_refine, h]
  obtain ⟨W, hTW, h1⟩ := homology_eq_zero F q T _ h0
  rw [map_sub, sub_eq_zero] at h1
  have h2 := congrArg (repCanon F q W) h1
  rwa [repCanon_refine, repCanon_refine, repCanon_refine, repCanon_refine] at h2

theorem kappa_exists (q : ℤ) :
    ∃ κ : (RigidCech.kCech F).homology q →ₗ[ℚ] HA.CompactCech.compactCechH F q,
      ∀ (V : RigidCover X) (z : (RigidCech.kSystem F V).total.homology q),
        κ (HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z) = repCanon F q V z := by
  choose V z h using homology_exists_rep F q
  have key : ∀ (W : RigidCover X) (w : (RigidCech.kSystem F W).total.homology q),
      repCanon F q (V (HomologicalComplex.homologyMap (RigidCech.kCechIn F W) q w))
        (z (HomologicalComplex.homologyMap (RigidCech.kCechIn F W) q w)) = repCanon F q W w :=
    fun W w => repCanon_wd F q _ _ (h _)
  refine ⟨
    { toFun := fun y => repCanon F q (V y) (z y)
      map_add' := fun a b => ?_
      map_smul' := fun r a => ?_ }, key⟩
  · obtain ⟨Va, za, rfl⟩ := homology_exists_rep F q a
    obtain ⟨Vb, zb, rfl⟩ := homology_exists_rep F q b
    obtain ⟨T, ha, hb⟩ : ∃ T, Va ≤ T ∧ Vb ≤ T :=
      ⟨Va.common Vb, Va.le_common_left Vb, Va.le_common_right Vb⟩
    have e : HomologicalComplex.homologyMap (RigidCech.kCechIn F Va) q za +
        HomologicalComplex.homologyMap (RigidCech.kCechIn F Vb) q zb =
        HomologicalComplex.homologyMap (RigidCech.kCechIn F T) q
          (HomologicalComplex.homologyMap (RigidCech.kRefine F ha).total q za +
            HomologicalComplex.homologyMap (RigidCech.kRefine F hb).total q zb) := by
      rw [map_add, homology_in_refine, homology_in_refine]
    change repCanon F q (V _) (z _) = repCanon F q (V _) (z _) + repCanon F q (V _) (z _)
    rw [e, key, key, key, map_add, repCanon_refine, repCanon_refine]
  · obtain ⟨Va, za, rfl⟩ := homology_exists_rep F q a
    have e : r • HomologicalComplex.homologyMap (RigidCech.kCechIn F Va) q za =
        HomologicalComplex.homologyMap (RigidCech.kCechIn F Va) q (r • za) := by
      rw [map_smul]
    change repCanon F q (V _) (z _) = r • repCanon F q (V _) (z _)
    rw [e, key, key, map_smul]

/-- The comparison from rigid Čech cohomology to compact Čech cohomology. -/
def kappa (q : ℤ) :
    (RigidCech.kCech F).homology q →ₗ[ℚ] HA.CompactCech.compactCechH F q :=
  Classical.choose (kappa_exists F q)

theorem kappa_in (q : ℤ) (V : RigidCover X) (z : (RigidCech.kSystem F V).total.homology q) :
    kappa F q (HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z) = repCanon F q V z :=
  Classical.choose_spec (kappa_exists F q) V z

/-- The value of `kappa` on a representative may be computed with any datum. -/
theorem kappa_rep (q : ℤ) {V : RigidCover X} (a : PullData V)
    (z : (RigidCech.kSystem F V).total.homology q) :
    kappa F q (HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z) =
      repMap F q a z := by
  rw [kappa_in, repCanon, repMap_eq F q (canonData V) a]

theorem kappa_natural (u : HA.KArrow F G) (q : ℤ) (y : (RigidCech.kCech F).homology q) :
    HA.CompactCech.coefficient u q (kappa F q y) =
      kappa G q ((HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.kMap u) q).hom y) := by
  obtain ⟨V, z, rfl⟩ := homology_exists_rep F q y
  have e : (HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.kMap u) q).hom
      (HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z) =
      HomologicalComplex.homologyMap (RigidCech.kCechIn G V) q
        (HomologicalComplex.homologyMap
          (faceMap u (rigidFaces V) (rigidFaces_antitone V)).total q z) := by
    change (HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.kMap u) q)
        (HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q z) = _
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, kCechIn_kMap,
      HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]
    rfl
  rw [e, kappa_rep F q (canonData V), kappa_rep G q ((⟨(canonData V).m, (canonData V).C,
    (canonData V).f, (canonData V).sub⟩ : PullData V)), repMap_apply, repMap_apply,
    HA.CompactCech.cechHMap_in]
  refine congrArg (fun z => (HA.CompactCech.refinementRelations G q).mkQ
    (HA.CompactCech.coverIn G q (canonData V).C z)) ?_
  have h1 := pullC_coeff F G (canonData V).C V (canonData V).f u (canonData V).sub
  have h2 := congrArg (fun φ : (RigidCech.kSystem F V).total ⟶
    HA.CompactCech.compactTotal (canonData V).C G => HomologicalComplex.homologyMap φ q z) h1
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at h2
  exact h2.symm

theorem kappa_aug (q : ℤ) (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    kappa F q ((HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.kAug F) q).hom z) =
      HA.CompactCech.augment F q z := by
  set V : RigidCover X := RigidCover.whole
  have e : (HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.kAug F) q).hom z =
      HomologicalComplex.homologyMap (RigidCech.kCechIn F V) q
        (HomologicalComplex.homologyMap (kAugV F V) q z) := by
    change (HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.kAug F) q) z = _
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, kAugV_in]
  rw [e, kappa_rep F q (canonData V), repMap_apply,
    HA.CompactCech.cechAugmentH_cover F (canonData V).C q z]
  refine congrArg (fun z => (HA.CompactCech.refinementRelations F q).mkQ
    (HA.CompactCech.coverIn F q (canonData V).C z)) ?_
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, kAugV_pullC]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech
end

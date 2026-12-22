import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.GA.Restriction

/-!
# Supporting constructions for the VA05 specification

Homology of an index translation, restriction of orientation frames to a subatlas, the map
of chart lines along an injective map of regular loci, morphisms of the vanishing subsheaves
and the correspondence of Čech classes under a finite-fibre pushforward.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Translation of the cochain degree -/

section Translate
variable {R : Type} [CommRing R]

def translateHomologyIso (K : CochainComplex (ModuleCat.{0} R) ℤ) (d : ℤ) :
    (Offset.translate d K).homology 0 ≅ K.homology d :=
  (Offset.translate d K).homologyIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    (K.homologyIsoSc' (d + -1) (d + 0) (d + 1) (by simp [sub_eq_add_neg])
      (by simp)).symm ≪≫
    eqToIso (congrArg (fun n => K.homology n) (add_zero d))

end Translate

/-! ## Restriction of the obstruction data to a set of indices -/

section Reindex
variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι) (S : Set ι) (I : Finset ↥S)
  (R : Type) [CommRing R]

theorem dimE_restrict : GA.dimE (L.restrict S) I = GA.dimE L (GA.upSet S I) := by
  unfold GA.dimE GA.upSet
  rw [Finset.sum_map]
  rfl

def reindex : GA.E (L.restrict S) I ≃ₜ GA.E L (GA.upSet S I) where
  toFun f b := f ⟨⟨b.val, (GA.mem_upSet.1 b.property).1⟩, (GA.mem_upSet.1 b.property).2⟩
  invFun g a := g ⟨a.val.val, GA.mem_upSet.2 ⟨a.val.property, a.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

def reindexMap : C(GA.E (L.restrict S) I, GA.E L (GA.upSet S I)) :=
  ⟨reindex L S I, (reindex L S I).continuous⟩

def reindexInv : C(GA.E L (GA.upSet S I), GA.E (L.restrict S) I) :=
  ⟨(reindex L S I).symm, (reindex L S I).symm.continuous⟩

theorem reindexMap_mapsTo : Set.MapsTo (reindexMap L S I) ({0}ᶜ : Set (GA.E (L.restrict S) I))
    ({0}ᶜ : Set (GA.E L (GA.upSet S I))) := by
  intro x hx h
  apply hx
  have h0 : reindex L S I x = reindex L S I 0 := Set.mem_singleton_iff.mp h
  exact Set.mem_singleton_iff.mpr ((reindex L S I).injective h0)

theorem reindexInv_mapsTo : Set.MapsTo (reindexInv L S I) ({0}ᶜ : Set (GA.E L (GA.upSet S I)))
    ({0}ᶜ : Set (GA.E (L.restrict S) I)) := by
  intro x hx h
  apply hx
  have h0 : (reindex L S I).symm x = (reindex L S I).symm 0 := Set.mem_singleton_iff.mp h
  exact Set.mem_singleton_iff.mpr ((reindex L S I).symm.injective h0)

def obsPairIso :
    HA.singularPair R ({0}ᶜ : Set (GA.E (L.restrict S) I)) ≅
      HA.singularPair R ({0}ᶜ : Set (GA.E L (GA.upSet S I))) where
  hom := HA.pairMap R _ _ (reindexMap L S I) (reindexMap_mapsTo L S I)
  inv := HA.pairMap R _ _ (reindexInv L S I) (reindexInv_mapsTo L S I)
  hom_inv_id := by
    rw [HA.pairMap_comp, ← HA.pairMap_id R ({0}ᶜ : Set (GA.E (L.restrict S) I)) (fun _ h => h)]
    exact RelativePartial.pairCongr fun m => (reindex L S I).symm_apply_apply m
  inv_hom_id := by
    rw [HA.pairMap_comp,
      ← HA.pairMap_id R ({0}ᶜ : Set (GA.E L (GA.upSet S I))) (fun _ h => h)]
    exact RelativePartial.pairCongr fun m => (reindex L S I).apply_symm_apply m

/-- The obstruction orientation line of the restricted labels. -/
def obsReindex : GA.ObsLine (L.restrict S) I R ≃ₗ[R] GA.ObsLine L (GA.upSet S I) R :=
  (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ)
      (GA.dimE (L.restrict S) I)).mapIso (obsPairIso L S I R)) ≪≫
    eqToIso (congrArg
      (fun n => (HA.singularPair R ({0}ᶜ : Set (GA.E L (GA.upSet S I)))).homology n)
      (dimE_restrict L S I))).toLinearEquiv

end Reindex

section Frames
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (S : Set ι)
  (hv : GA.RestrictionValid A S) (R : Type) [CommRing R]

theorem unitsAt_restrict (h : GA.UnitsAt A.lab R) : GA.UnitsAt (A.restrict S hv).lab R :=
  fun a => h a.val

theorem restrict_boundary : (A.restrict S hv).boundary = A.boundary := rfl

theorem regDim_restrict (I : Finset ↥S) :
    GA.regDim (A.restrict S hv) I = GA.regDim A (GA.upSet S I) := by
  unfold GA.regDim
  exact congrArg (fun n : ℕ => (d + (n : ℤ)).toNat) (dimE_restrict A.lab S I)

open Classical in
private theorem chartLine_degree (J : Finset ι) (y : A.Regular J) (n m : ℕ) (h : n = m) :
    (if hx : y.val ∈ A.charts.bd J then
        (HA.singularPair R ({⟨y, hx⟩}ᶜ : Set (GA.BoundaryRegular A J))).homology (n - 1)
      else (HA.singularPair R ({y}ᶜ : Set (A.Regular J))).homology n) =
    (if hx : y.val ∈ A.charts.bd J then
        (HA.singularPair R ({⟨y, hx⟩}ᶜ : Set (GA.BoundaryRegular A J))).homology (m - 1)
      else (HA.singularPair R ({y}ᶜ : Set (A.Regular J))).homology m) := by
  subst h
  rfl

theorem chartLine_restrict (I : Finset ↥S) (y : (A.restrict S hv).Regular I) :
    GA.chartLine (A.restrict S hv) I y R = GA.chartLine A (GA.upSet S I) y R :=
  chartLine_degree A R (GA.upSet S I) y _ _ (regDim_restrict A S hv I)

theorem restrict_foot {I : Finset ↥S} {x : X} {y : (A.restrict S hv).charts.space I}
    (p : GA.Foot (A.restrict S hv).transitions ∅ I y ((A.restrict S hv).base x)) :
    GA.Foot A.transitions ∅ (GA.upSet S I) y (A.base x) := by
  obtain ⟨_, z, q⟩ := p
  refine ⟨Finset.empty_subset _, ?_, q⟩
  have z' : y ∈ GA.extraZero (A.charts.restrict S) ∅ I := z
  rw [GA.extraZero_restrict] at z'
  exact z'

/-- The frames `e` restricted to the subatlas indexed by `S`. -/
def restrictFrames (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O) :
    GA.OrientationIdentification (A.restrict S hv) R O :=
  fun I x y p =>
    (e (GA.upSet S I) x y (restrict_foot A S hv p)).trans
      (LinearEquiv.arrowCongr (obsReindex A.lab S I R).symm
        (eqToIso (chartLine_restrict A S hv R I y)).toLinearEquiv.symm)

end Frames

/-! ## Chart lines along injective maps of regular loci -/

section ChartPush
variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (C : GA.Atlas Z ι d)
  (R : Type) [CommRing R] (I : Finset ι) (g : C(A.Regular I, C.Regular I))
  (inj : Function.Injective g)
  (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (g y).val ∈ C.charts.bd I)
  (hn : GA.regDim A I = GA.regDim C I)

def boundaryRegularMap : C(GA.BoundaryRegular A I, GA.BoundaryRegular C I) where
  toFun y := ⟨g y.val, (hbd y.val).1 y.property⟩
  continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _

open Classical in
/-- The map of local homology lines induced by `g` at `y`. -/
def chartPush (y : A.Regular I) :
    GA.chartLine A I y R →ₗ[R] GA.chartLine C I (g y) R :=
  if hy : y.val ∈ A.charts.bd I then
    (eqToHom (GA.chartLine_of_bd A I y hy R) ≫
      HomologicalComplex.homologyMap
        (HA.pairMap R ({⟨y, hy⟩}ᶜ : Set (GA.BoundaryRegular A I))
          ({⟨g y, (hbd y).1 hy⟩}ᶜ : Set (GA.BoundaryRegular C I))
          (boundaryRegularMap A C I g hbd) (fun z hz h => hz (by
            have h' : g z.val = g y :=
              congrArg Subtype.val (Set.mem_singleton_iff.mp h)
            exact Set.mem_singleton_iff.mpr (Subtype.ext (inj h')))))
        (GA.regDim A I - 1) ≫
      eqToHom (congrArg (fun n => (HA.singularPair R
        ({⟨g y, (hbd y).1 hy⟩}ᶜ : Set (GA.BoundaryRegular C I))).homology (n - 1)) hn) ≫
      eqToHom (GA.chartLine_of_bd C I (g y) ((hbd y).1 hy) R).symm).hom
  else
    (eqToHom (GA.chartLine_of_not_bd A I y hy R) ≫
      HomologicalComplex.homologyMap
        (HA.pairMap R ({y}ᶜ : Set (A.Regular I)) ({g y}ᶜ : Set (C.Regular I)) g
          (fun _ hz h => hz (Set.mem_singleton_iff.mpr (inj (Set.mem_singleton_iff.mp h)))))
        (GA.regDim A I) ≫
      eqToHom (congrArg (fun n => (HA.singularPair R
        ({g y}ᶜ : Set (C.Regular I))).homology n) hn) ≫
      eqToHom (GA.chartLine_of_not_bd C I (g y) (fun h => hy ((hbd y).2 h)) R).symm).hom

end ChartPush

/-! ## Morphisms of the vanishing subsheaves -/

section Vanishing
variable {X R : Type} [TopologicalSpace X] [CommRing R]

/-- A morphism of orientation sheaves preserves vanishing on `B`. -/
def mapVanishing {O O' : GA.OrientationSystem X R} (φ : O.openModule.Hom O'.openModule)
    (B : Set X) : (vanishingOpen O B).Hom (vanishingOpen O' B) where
  app U := ModuleCat.ofHom
    (((φ.app U).hom.comp (vanishingSubmodule O B U.unop).subtype).codRestrict
      (vanishingSubmodule O' B U.unop) (fun a x hx hB => by
        have h := HA.openGerm_map φ U.unop x hx a.val
        exact h.symm.trans ((congrArg _ (a.property x hx hB)).trans (map_zero _))))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (φ.naturality i) a.val

/-- Functoriality of the direct image of open presheaves. -/
def directOpenMap {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) {F G : HA.OpenModule R Y}
    (u : F.Hom G) : (HA.directOpen f F).Hom (HA.directOpen f G) where
  app U := u.app (op (Opens.comap f U.unop))
  naturality U V i := u.naturality (homOfLE (show
    Opens.comap f V.unop ≤ Opens.comap f U.unop from
      fun _ hy => leOfHom i.unop hy)).op

end Vanishing

/-! ## Classes on a pushforward and on the source (Lemma A.4.8) -/

section Closed
variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  (f : C(Y, X)) (F : HA.OpenModule R Y)

/-- A section of `f_* F` around `K` gives a section of `F` around `f⁻¹ K`. -/
def aroundPreimage (S : Set X) :
    HA.aroundSections (HA.directOpen f F) S ⟶ HA.aroundSections F (f ⁻¹' S) :=
  colimit.desc (HA.openAroundDiagram (HA.directOpen f F) S)
    { pt := HA.aroundSections F (f ⁻¹' S)
      ι := {
        app := fun U => colimit.ι (HA.openAroundDiagram F (f ⁻¹' S))
          (op ⟨⟨f ⁻¹' U.unop.1.1, U.unop.1.2.preimage f.continuous⟩,
            Set.preimage_mono U.unop.2⟩)
        naturality := fun U V i => by
          refine Eq.trans ?_ (Category.comp_id _).symm
          exact colimit.w (HA.openAroundDiagram F (f ⁻¹' S))
            (homOfLE (show
              (⟨⟨f ⁻¹' V.unop.1.1, V.unop.1.2.preimage f.continuous⟩,
                Set.preimage_mono V.unop.2⟩ : HA.OpenAround (f ⁻¹' S)) ≤
              ⟨⟨f ⁻¹' U.unop.1.1, U.unop.1.2.preimage f.continuous⟩,
                Set.preimage_mono U.unop.2⟩ from
              fun _ hy => leOfHom i.unop hy)).op } }

/-- The compact cover of `Y` obtained by taking preimages. -/
def pullbackCover {n : ℕ} (C : CompactCover X n) : CompactCover Y n where
  piece i := ⟨f ⁻¹' (C.piece i).1, ((C.piece i).2.isClosed.preimage f.continuous).isCompact⟩
  cover y := C.cover (f y)

/-- The classes `a'` on `(X, f_* F)` and `a` on `(Y, F)` are given by cocycles on a compact
cover of `X` and on its preimage which correspond simplex by simplex. -/
def PushCorresponds (q : ℤ)
    (a' : HA.compactCechH (HA.CompactCech.moduleKComplex
      (HA.alphaToCompact (HA.directOpen f F))) q)
    (a : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F)) q) : Prop :=
  ∃ (n : ℕ) (C : CompactCover X n)
    (η : (HA.compactTotal C (HA.CompactCech.moduleKComplex
      (HA.alphaToCompact (HA.directOpen f F)))).cycles q)
    (η' : (HA.compactTotal (pullbackCover f C) (HA.CompactCech.moduleKComplex
      (HA.alphaToCompact F))).cycles q),
    (∀ (p : ℕ) (T : {T : Finset (Fin n) // T.card = p + 1}),
      ((HA.compactTotal (pullbackCover f C) (HA.CompactCech.moduleKComplex
        (HA.alphaToCompact F))).iCycles q η' :) p T =
      (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (aroundPreimage f F (C.overlap T.val).1)).f (q - (p : ℤ))).hom
        ((((HA.compactTotal C (HA.CompactCech.moduleKComplex
          (HA.alphaToCompact (HA.directOpen f F)))).iCycles q η :) p T))) ∧
    a' = (HA.refinementRelations _ q).mkQ (HA.CompactCech.coverIn _ q C
      (((HA.compactTotal C _).homologyπ q).hom η)) ∧
    a = (HA.refinementRelations _ q).mkQ (HA.CompactCech.coverIn _ q (pullbackCover f C)
      (((HA.compactTotal (pullbackCover f C) _).homologyπ q).hom η'))

end Closed

end ImplicitAtlas.Full.VA
end

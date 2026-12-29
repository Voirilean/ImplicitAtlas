import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Specs.Full.VA.OrientedComparison

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1200000
section Vertex

open ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented
  (vertexIncl_injective vertexIncl_surjective)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R)

/-- The bar construction of the empty subatlas has exactly one vertex.
Its inclusion is an isomorphism on chains over every compact support. -/
theorem vertex_iso [IsEmpty κ] (K : KSet X) :
    IsIso (HA.vertexIncl (relDiagram T R hT K) ∅) := by
  let D := relDiagram T R hT K
  haveI : ∀ m, IsIso ((HA.vertexIncl D ∅).f m) := by
    intro m
    haveI : Mono ((HA.vertexIncl D ∅).f m) :=
      (ModuleCat.mono_iff_injective _).mpr (vertexIncl_injective D ∅ m)
    haveI : Epi ((HA.vertexIncl D ∅).f m) :=
      (ModuleCat.epi_iff_surjective _).mpr (vertexIncl_surjective D ∅
        (fun a => le_of_eq (Subsingleton.elim _ _))
        (fun a _ _ ha => False.elim (ha (Subsingleton.elim _ _))) m)
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isIso_of_components (HA.vertexIncl D ∅)

end Vertex


section SliceVertex

open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R)

def sliceBack : C(↥(deform T ∅ ∅), SliceSpace T ∅) :=
  ⟨fun m => (⟨m.val.2.2,m.property.2.1⟩,0),
    (continuous_subtype_val.snd.snd.subtype_mk _).prod_mk continuous_const⟩

theorem slice_back (x : ↥(deform T ∅ ∅)) :
    sliceMap T ∅ (sliceBack T x) = x := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

theorem back_slice (x : SliceSpace T ∅) :
    sliceBack T (sliceMap T ∅ x) = x :=
  Prod.ext rfl (Subsingleton.elim _ _)

variable (R) in
theorem slice_raw_iso (K : KSet X) : IsIso (sliceRawMap T R ∅ K) := by
  let g := HA.pairMap R (VA.supp T ∅ ∅ K)ᶜ (sliceSupport T ∅ K)ᶜ (sliceBack T) (by
    intro x hx he
    exact hx (by simpa only [sliceSupport, Set.mem_preimage, slice_back] using he))
  refine ⟨g, ?_, ?_⟩
  · unfold g sliceRawMap
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (back_slice T)
  · unfold g sliceRawMap
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (slice_back T)

omit [IsEmpty κ] [Fintype κ] [DecidableEq κ] in
theorem fixed_of_iso (L : GA.Labels.{0,0} κ) (I : Finset κ)
    (C D : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ : GA.Gamma L I → (C ⟶ C)) (σ : GA.Gamma L I → (D ⟶ D))
    (f : C ⟶ D) (h : ∀ g, ρ g ≫ f = f ≫ σ g) [IsIso f] :
    IsIso (fixedMap R L I C ρ D σ f h) := by
  have hi (g) : σ g ≫ inv f = inv f ≫ ρ g := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← h g, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have he (u : C ⟶ C) (hu : ∀ g, ρ g ≫ u = u ≫ ρ g) (e : u = 𝟙 C) :
      fixedMap R L I C ρ C ρ u hu = 𝟙 _ := by
    subst u
    exact fixedMap_id R L I C ρ
  have he' (u : D ⟶ D) (hu : ∀ g, σ g ≫ u = u ≫ σ g) (e : u = 𝟙 D) :
      fixedMap R L I D σ D σ u hu = 𝟙 _ := by
    subst u
    exact fixedMap_id R L I D σ
  refine ⟨fixedMap R L I D σ C ρ (inv f) hi, ?_, ?_⟩
  · rw [fixedMap_comp]
    exact he _ _ (IsIso.hom_inv_id f)
  · rw [fixedMap_comp]
    exact he' _ _ (IsIso.inv_hom_id f)

variable (R) in
theorem slice_iso (K : KSet X) : IsIso (sliceChainMap T R ∅ K) := by
  haveI := slice_raw_iso R T K
  exact fixed_of_iso T.lab Finset.univ _ _ (sliceChainAct T R ∅ K)
    (deformChainAct T R ∅ ∅ K) (sliceRawMap T R ∅ K) (sliceRawMap_equivariant T R ∅ K)

theorem vertex_slice_iso (K : KSet X) (N : ℕ)
    (hN : (chainIndex (chainShift T)).f N = 0) :
    IsIso (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) N ≫
      relVertexClass T R hT ∅ K N hN) := by
  haveI := slice_iso R T K
  haveI := vertex_iso T hT K
  unfold relVertexClass
  infer_instance


abbrev sliceN := GA.regDim T ∅ + GA.dimE T.lab (Finset.univ \ ∅)

omit [IsEmpty κ] in
theorem sliceN_index (hd : 0 ≤ d) : (chainIndex (chainShift T)).f (sliceN T) = 0 := by
  change d + (GA.dimE T.lab Finset.univ : ℤ) - (sliceN T : ℤ) = 0
  have h0 : GA.dimE T.lab ∅ = 0 := by simp [GA.dimE]
  simp only [sliceN, GA.regDim, Finset.sdiff_empty, h0, Nat.cast_zero, add_zero, Nat.cast_add,
    Int.toNat_of_nonneg hd, sub_self]

def sliceToZero (K : KSet X) (hd : 0 ≤ d) :
    (sliceChains T R ∅ K).homology (sliceN T) ≅ ((virtualRel T R hT).obj K).homology 0 :=
  letI := vertex_slice_iso T hT K (sliceN T) (sliceN_index T hd)
  asIso (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) (sliceN T) ≫
    relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd))

/-- Compute the orientation coefficient at every compact support directly
from the unique slice representative of the given virtual zeroth class. -/
theorem slice_value (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (z : ((virtualRel T R hT).obj K).homology 0)
    (w : GA.ObsLine T.lab ∅ R) (v : GA.ObsLine T.lab (Finset.univ \ ∅) R) :
    HomologicalComplex.homologyMap
        (evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (obsCross T R u ∅ w v) ≫
          toPoint (sliceSupport T ∅ K) (y, 0) (slice_point_mem T ∅ K x hx y p))
        (sliceN T) ((sliceToZero T hT K hd).inv z) =
      HA.pointCross R u.leibniz y (0 : GA.E T.lab (Finset.univ \ ∅))
        (GA.regDim T ∅) (GA.dimE T.lab (Finset.univ \ ∅))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) w) ⊗ₜ[R] v) := by
  let f := sliceToZero T hT K hd
  have hz : relVertexClass T R hT ∅ K _ (sliceN_index T hd)
      (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) _ (f.inv z)) = z :=
    congrArg (fun g => g.hom z) f.inv_hom_id
  have h := hj.2 ∅ K x hx y p hy (sliceN_index T hd) (f.inv z) w v
  rw [hz] at h
  exact h

end SliceVertex


section CoeffAt
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open Opposite
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {F : HA.KComplex R X} {H J : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (moduleKComplex H))
    (i : H.Hom J)

omit [CompactSpace X] [T2Space X] in
theorem read_single (K : KSet X) (q : ℤ) (hq : q = 0)
    (a : ((HA.degreeZero F).obj K).X q) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (J.obj K) q hq).hom
      (((moduleKArrow i).app K).f q ((j.app K).f q a)) =
    (i.app (op K)) (zerothMap j K
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 ((F.obj K).homology 0) q hq).hom a)) := by
  subst q
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)).hom
      (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (i.app (op K))).f 0
        ((j.app K).f 0 a)) =
    (i.app (op K)) (zerothMap j K
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).hom a))
  have he : ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (i.app (op K))).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (H.obj K)).hom ≫
      i.app (op K) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)).inv :=
    HomologicalComplex.single_map_f_self _ _ _
  rw [he, zerothMap]
  simp only [ModuleCat.comp_apply, ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply,
    ImplicitAtlas.Full.XP.CechAlpha.inv_hom_apply]
  exact ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)) _

def coeffAt {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero F)).X (p : ℤ))
    (S : {S : Finset (Fin m) // S.card = p + 1}) : (F.obj (C.overlap S.val)).homology 0 :=
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    ((F.obj (C.overlap S.val)).homology 0) ((p : ℤ) - p) (sub_self _)).hom (w p S)

theorem coeffAt_top {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero F)).X (p : ℤ))
    (z : ∀ S : {S : Finset (Fin m) // S.card = p + 1}, ↥(J.obj (C.overlap S.val)))
    (hw : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)).f p).hom w =
        topChain J C p z)
    (S : {S : Finset (Fin m) // S.card = p + 1}) :
    (i.app (op (C.overlap S.val))) (zerothMap j _ (coeffAt C w S)) = z S := by
  have h := congrFun (congrFun hw p) S
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HA.CompactCech.cechCoeffMap_apply, topChain, dif_pos] at h
  rw [coeffAt, ← read_single, h]
  exact ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (J.obj (C.overlap S.val)) ((p : ℤ) - p) (sub_self _)) (z S)

end CoeffAt


section OpenAt
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open Opposite

variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {F : HA.KComplex R X} (O : GA.OrientationSystem X R) (B : Set X)
    (j : HA.KArrow (HA.degreeZero F) (orientationComplex O B))

omit [CompactSpace X] [T2Space X] in
theorem value_around {K : KSet X} (x : X) (hx : x ∈ K.1)
    (V : TopologicalSpace.Opens X) (hV : K.1 ⊆ V.1)
    (a : (orientationSections O B).obj K) (b : O.openModule.obj V)
    (he : (HA.alphaToCompactMap (vanishingIncl O B)).app (op K) a =
      HA.aroundι O.openModule V K hV b) :
    valueAt O B K x hx a = HA.openGerm O.openModule V x (hV hx) b := by
  let L : KSet X := ⟨{x}, isCompact_singleton⟩
  have hL : L ≤ K := Set.singleton_subset_iff.mpr hx
  let i := HA.alphaToCompactMap (vanishingIncl O B)
  have h : (orientationSections O B).res K L hL ≫ i.app (op L) =
      i.app (op K) ≫ (HA.alphaToCompact O.openModule).res K L hL :=
    i.naturality (homOfLE hL).op
  change ((orientationSections O B).res K L hL ≫ i.app (op L)) a = _
  erw [h, ModuleCat.comp_apply, he,
    ← ModuleCat.comp_apply, HA.aroundι_res]
  rfl

theorem value_germ {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero F)).X (p : ℤ))
    (V : HA.OpenCechCover X) (g : Fin m → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X))
    (z : HA.CechCochains O.openModule V p)
    (hw : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow
            (HA.alphaToCompactMap (vanishingIncl O B)))).f p).hom w =
        topChain (HA.alphaToCompact O.openModule) C p (germFamily O.openModule V C g hg p z))
    (S : {S : Finset (Fin m) // S.card = p + 1}) (x : X) (hx : x ∈ (C.overlap S.val).1) :
    let a := g ∘ S.val.orderEmbOfFin S.property
    valueAt O B (C.overlap S.val) x hx (zerothMap j _ (coeffAt C w S)) =
      HA.openGerm O.openModule (HA.cechPatch V a) x
        (fun k => hg _ (hx _ (Finset.orderEmbOfFin_mem S.val S.property k))) (z a) := by
  intro a
  exact value_around O B x hx (HA.cechPatch V a)
    (fun _ ha k => hg _ (ha _ (Finset.orderEmbOfFin_mem S.val S.property k))) _ _
    (coeffAt_top j (HA.alphaToCompactMap (vanishingIncl O B)) C w _ hw S)

end OpenAt


section SliceOpen
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R)

/-- On each overlap the slice representative of a comparison cochain
is determined by the germs of its open realization via the actual frames. -/
theorem slice_germ (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero (virtualRel T R hT))).X (p : ℤ))
    (V : HA.OpenCechCover X) (g : Fin m → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X))
    (z : HA.CechCochains O.openModule V p)
    (hw : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow
            (HA.alphaToCompactMap (vanishingIncl O T.boundary)))).f p).hom w =
        topChain (HA.alphaToCompact O.openModule) C p (germFamily O.openModule V C g hg p z))
    (S : {S : Finset (Fin m) // S.card = p + 1}) (x : X) (hx : x ∈ (C.overlap S.val).1)
    (y : T.Regular ∅) (hyx : GA.Foot T.transitions ∅ ∅ y.val (T.base x))
    (hy : y.val ∉ T.charts.bd ∅)
    (t : GA.ObsLine T.lab ∅ R) (v : GA.ObsLine T.lab (Finset.univ \ ∅) R) :
    let K := C.overlap S.val
    let a := g ∘ S.val.orderEmbOfFin S.property
    let η := HA.openGerm O.openModule (HA.cechPatch V a) x
      (fun k => hg _ (hx _ (Finset.orderEmbOfFin_mem S.val S.property k))) (z a)
    HomologicalComplex.homologyMap
        (evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (obsCross T R u ∅ t v) ≫
          toPoint (sliceSupport T ∅ K) (y, 0) (slice_point_mem T ∅ K x hx y hyx))
        (sliceN T) ((sliceToZero T hT K hd).inv (coeffAt C w S)) =
      HA.pointCross R u.leibniz y (0 : GA.E T.lab (Finset.univ \ ∅))
        (GA.regDim T ∅) (GA.dimE T.lab (Finset.univ \ ∅))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y hyx η t) ⊗ₜ[R] v) := by
  intro K a η
  have h := slice_value T hT O u e j hj hd K x hx y hyx hy (coeffAt C w S) t v
  have he : valueAt O T.boundary K x hx (zerothMap j K (coeffAt C w S)) = η :=
    value_germ O T.boundary j C w V g hg z hw S x hx
  rw [he] at h
  exact h

end SliceOpen

#print axioms vertex_iso
#print axioms slice_back
#print axioms back_slice
#print axioms slice_raw_iso
#print axioms fixed_of_iso
#print axioms slice_iso
#print axioms vertex_slice_iso
#print axioms sliceN_index
#print axioms slice_value
#print axioms read_single
#print axioms coeffAt_top
#print axioms value_around
#print axioms value_germ
#print axioms slice_germ
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


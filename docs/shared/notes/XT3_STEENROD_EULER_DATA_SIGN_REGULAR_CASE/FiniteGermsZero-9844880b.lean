import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof

open CategoryTheory
open ImplicitAtlas (CompactCover KSet)
open ImplicitAtlas.Full ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (hcl hcl_boundary homologyMap_hcl hcl_surj)

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

section Staircase
set_option maxHeartbeats 850000

variable {R : Type} [CommRing R]
    {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (d : ℤ)

theorem map_cocycle (f : K ⟶ L) (a : LinearMap.ker (K.d d (d+1)).hom) :
    (f.f d).hom a.val ∈ LinearMap.ker (L.d d (d+1)).hom := by
  change (L.d d (d+1)).hom ((f.f d).hom a.val) = 0
  rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply]
  exact (congrArg (f.f (d+1)).hom (show (K.d d (d+1)).hom a.val = 0 from a.property)).trans
    (map_zero _)

theorem staircase_eq (f : K ⟶ M) (g : L ⟶ M)
    (a : LinearMap.ker (K.d d (d+1)).hom) (w : LinearMap.ker (L.d d (d+1)).hom)
    (b : M.X (d-1)) (hb : (M.d (d-1) d).hom b = (f.f d).hom a.val - (g.f d).hom w.val) :
    (HomologicalComplex.homologyMap f d).hom (hcl K d a) =
      (HomologicalComplex.homologyMap g d).hom (hcl L d w) := by
  rw [homologyMap_hcl f d a (map_cocycle d f a), homologyMap_hcl g d w (map_cocycle d g w)]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hcl_boundary M (d-1) d _ b hb

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] [IsEmpty ι] {v : ℤ}
    (T : GA.Atlas X ι v) (hT : GA.UnitsAt T.lab R)

theorem empty_index_comparison : HA.comparison (VA.virtualRel T R hT) := by
  have ho : GA.LocallyOrientable T := by
    apply GA.locallyOrientableOver_of_subsingleton
    intro I
    exact ⟨fun g h => funext fun i => (isEmptyElim i.val : False).elim⟩
  exact (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved
    X ι v T R hT ho).2.2.2

variable {F G : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) G)
    (q : (F.obj ⟨Set.univ, isCompact_univ⟩).homology d ≃ₗ[R] HA.compactCechH G d)
    (hq : VA.comparisonSquare F G j d q)

/- Give a finite-cover witness for the actual comparison square by exhibiting
a coboundary in the truncated compact double complex. -/
include hq in
theorem staircase_compare (hp : HA.comparison F) {m : ℕ} (C : CompactCover X m)
    (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d d (d+1)).hom)
    (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d d (d+1)).hom)
    (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X (d-1))
    (hb : ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d (d-1) d).hom b =
      ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f d).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f d).hom w.val) :
    q (hcl _ d a) =
      (HA.CompactCech.refinementRelations G d).mkQ (HA.CompactCech.coverIn G d C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) d).hom (hcl _ d w))) := by
  obtain ⟨z,hz,he⟩ := hq (hcl _ d a)
  rw [← he, ← HA.CompactCech.cechHMap_in j C]
  apply congrArg (HA.CompactCech.coefficient j d)
  apply (hp d).2.2.1
  erw [hz, HA.CompactCech.cechAugmentH_cover F C d, HA.CompactCech.cechHMap_in, HA.CompactCech.cechHMap_in]
  have eq := staircase_eq d (HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F))
    (HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)) a w b hb
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at eq
  rw [eq]
  rfl

theorem staircase_germs {p : ℕ} {J : HA.OpenModule R X}
    (j : HA.KArrow (HA.degreeZero F) G)
    (q : (F.obj ⟨Set.univ, isCompact_univ⟩).homology (p : ℤ) ≃ₗ[R] HA.compactCechH G (p : ℤ))
    (hq : VA.comparisonSquare F G j (p : ℤ) q)
    (i : HA.KArrow G (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)))
    (Φ : HA.openCechH J p →ₗ[R] HA.compactCechH
      (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison J p Φ)
    (hp : HA.comparison F) {m : ℕ} (C : CompactCover X m)
    (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d (p : ℤ) (p+1)).hom)
    (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)
    (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X ((p : ℤ)-1))
    (hb : ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d ((p : ℤ)-1) p).hom b =
      ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f p).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f p).hom w.val)
    (V : HA.OpenCechCover X) (z : HA.CechCochains J V p) (hz : z ∈ HA.cechCocycles J V p)
    (g : Fin m → V.ι) (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X))
    (he : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i).f p).hom w.val =
      HA.CompactCech.topChain (HA.alphaToCompact J) C p (HA.CompactCech.germFamily J V C g hg p z)) :
    HA.CompactCech.coefficient i (p : ℤ) (q (hcl _ _ a)) = Φ (HA.CompactCech.openClass J V p z hz) := by
  let f := HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i
  have h := map_cocycle (p : ℤ) f w
  have h₀ := h
  unfold f at h₀
  rw [he] at h₀
  rw [staircase_compare _ j q hq hp C a w b hb, HA.CompactCech.cechHMap_in, hΦ V z hz C g hg h₀]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    homologyMap_hcl f _ w h, ImplicitAtlas.Full.XP.CechAlpha.cocycleClass_eq]
  exact congrArg (fun x => (HA.CompactCech.refinementRelations _ _).mkQ
    (HA.CompactCech.coverIn _ _ C (hcl _ _ x))) (Subtype.ext he)

open NormConeSeq

theorem boundary_after_refinement {m : ℕ} (C : CompactCover X m)
    (u v : (HA.CompactCech.compactTotal C F).homology d)
    (h : (HA.CompactCech.refinementRelations F d).mkQ (HA.CompactCech.coverIn F d C u) =
      (HA.CompactCech.refinementRelations F d).mkQ (HA.CompactCech.coverIn F d C v)) :
    ∃ (m' : ℕ) (D : CompactCover X m') (f : Fin m' → Fin m) (hf : C.Refines D f),
      HomologicalComplex.homologyMap (HA.CompactCech.cechRefine C D f hf F) d u =
      HomologicalComplex.homologyMap (HA.CompactCech.cechRefine C D f hf F) d v := by
  let a : CoverIndex X := ⟨m,C⟩
  have he : (coverSys F d).ι a (u-v) = 0 := by
    rw [map_sub, sub_eq_zero]
    apply (eqvH F d).symm.injective
    rw [eqvH_symm_ι, eqvH_symm_ι]
    exact h
  obtain ⟨b, f, h0⟩ := (coverSys F d).zero_exact a (u-v) he
  rw [map_sub, sub_eq_zero] at h0
  exact ⟨b.1, b.2, f.1, f.2, h0⟩

theorem finite_lift (hp : HA.comparison F)
    (a : (F.obj ⟨Set.univ, isCompact_univ⟩).homology d) :
    ∃ (m : ℕ) (C : CompactCover X m) (w : (HA.CompactCech.compactTotal C (zeroKComplex F)).homology d),
      HomologicalComplex.homologyMap (HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C
        (HA.truncArrow F)) d a =
      HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)) d w := by
  obtain ⟨z, hz⟩ := (hp d).2.2.2
    (HA.CompactCech.coefficient (HA.truncArrow F) d (HA.CompactCech.augment F d a))
  let L := zeroKComplex F
  obtain ⟨i, u, hu⟩ := (coverSys L d).exists_rep (eqvH L d z)
  have he : z = (HA.CompactCech.refinementRelations L d).mkQ (HA.CompactCech.coverIn L d i.2 u) := by
    rw [← eqvH_symm_ι L d i u, ← hu, LinearEquiv.symm_apply_apply]
  erw [he, HA.CompactCech.cechHMap_in, HA.CompactCech.cechAugmentH_cover F i.2 d, HA.CompactCech.cechHMap_in] at hz
  obtain ⟨m, C, f, hf, e⟩ := boundary_after_refinement d i.2 _ _ hz
  refine ⟨m, C, HomologicalComplex.homologyMap (HA.CompactCech.cechRefine i.2 C f hf L) d u, ?_⟩
  rw [HA.CompactCech.CechCoeffAux.homologyMap_coeff_refine, HA.CompactCech.CechCoeffAux.homologyMap_coeff_refine,
    ← ModuleCat.comp_apply (HomologicalComplex.homologyMap (HA.CompactCech.cechAugmentation i.2 F) d),
    ← HomologicalComplex.homologyMap_comp, HA.CompactCech.cechAugmentation_refine] at e
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]
  exact e.symm

theorem finite_staircase (hp : HA.comparison F)
    (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d d (d+1)).hom) :
    ∃ (m : ℕ) (C : CompactCover X m)
      (w : LinearMap.ker ((HA.CompactCech.compactTotal C (zeroKComplex F)).d d (d+1)).hom)
      (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X (d-1)),
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d (d-1) d).hom b =
        ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f d).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f d).hom w.val := by
  obtain ⟨m, C, u, hu⟩ := finite_lift d hp (hcl _ d a)
  obtain ⟨w,rfl⟩ := hcl_surj _ _ u
  let f := HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)
  let g := HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)
  erw [homologyMap_hcl f d a (map_cocycle d f a), homologyMap_hcl g d w (map_cocycle d g w)]
    at hu
  have he := sub_eq_zero.mpr hu
  rw [← map_sub] at he
  exact ⟨m, C, w, ImplicitAtlas.Full.XP.CechAlpha.boundary_of_hcl _ (d-1) d (by omega) _ he⟩


/-- For the empty index atlas and an arbitrary cycle, including a singular point
generator, display an actual top-row representative and a finite-cover
coboundary witnessing its comparison with the augmentation. -/
theorem finite_representative
    (j : HA.KArrow (HA.degreeZero (VA.virtualRel T R hT)) G)
    (q : ((VA.virtualRel T R hT).obj ⟨Set.univ, isCompact_univ⟩).homology d ≃ₗ[R]
      HA.compactCechH G d) (hq : VA.comparisonSquare (VA.virtualRel T R hT) G j d q)
    (z : ((VA.virtualRel T R hT).obj ⟨Set.univ, isCompact_univ⟩).homology d) :
    let F := VA.virtualRel T R hT
    ∃ (m : ℕ) (C : CompactCover X m)
      (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d d (d+1)).hom)
      (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d d (d+1)).hom)
      (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X (d-1)),
      hcl _ d a = z ∧
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d (d-1) d).hom b =
        ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f d).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f d).hom w.val ∧
      q z = (HA.CompactCech.refinementRelations G d).mkQ (HA.CompactCech.coverIn G d C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) d).hom (hcl _ d w))) := by
  intro F
  have hp := empty_index_comparison (R := R) T hT
  obtain ⟨a, rfl⟩ := hcl_surj _ _ z
  obtain ⟨m, C, w, b, hb⟩ := finite_staircase d hp a
  exact ⟨m,C,a,w,b,rfl,hb,staircase_compare d j q hq hp C a w b hb⟩


open ImplicitAtlas.Full.XP.CechAlpha (top_surj delta top_inj d_top' wit_exists cov)

theorem realize_germs {p m : ℕ} (C : CompactCover X m) {J : HA.OpenModule R X}
    (y : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.moduleKComplex (HA.alphaToCompact J))).d
      (p : ℤ) (p+1)).hom) :
    ∃ (W : Fin m → TopologicalSpace.Opens X) (hW : ∀ i, (C.piece i).1 ⊆ (W i : Set X))
      (z : HA.cechCocycles J (cov C W hW) p),
      y.val = HA.CompactCech.topChain (HA.alphaToCompact J) C p
        (HA.CompactCech.germFamily J (cov C W hW) C id hW p z.1) := by
  obtain ⟨x, hx⟩ := top_surj J C p y.val
  have hx0 : delta J C p x = 0 := by
    apply top_inj J C (p+1)
    rw [map_zero, ← d_top', hx]
    exact y.property
  obtain ⟨_, W, hW, z, he, _⟩ := wit_exists J C x hx0
  rw [← he] at hx
  exact ⟨W,hW,z,hx.symm⟩

theorem comparison_germs {p m : ℕ} (C : CompactCover X m) {J : HA.OpenModule R X}
    (j : HA.KArrow (HA.degreeZero F) G)
    (i : HA.KArrow G (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)))
    (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d (p : ℤ) (p+1)).hom) :
    ∃ (W : Fin m → TopologicalSpace.Opens X) (hW : ∀ k, (C.piece k).1 ⊆ (W k : Set X))
      (z : HA.cechCocycles J (cov C W hW) p),
      ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i).f p).hom w.val =
      HA.CompactCech.topChain (HA.alphaToCompact J) C p
        (HA.CompactCech.germFamily J (cov C W hW) C id hW p z.1) := by
  let f := HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i
  exact realize_germs (J := J) (p := p) C ⟨_, map_cocycle _ f w⟩


theorem realize_comparison {p : ℕ} {J : HA.OpenModule R X}
    (j : HA.KArrow (HA.degreeZero (VA.virtualRel T R hT)) G)
    (i : HA.KArrow G (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)))
    (q : ((VA.virtualRel T R hT).obj ⟨Set.univ, isCompact_univ⟩).homology (p : ℤ) ≃ₗ[R]
      HA.compactCechH G (p : ℤ))
    (hq : VA.comparisonSquare (VA.virtualRel T R hT) G j (p : ℤ) q)
    (u : ((VA.virtualRel T R hT).obj ⟨Set.univ, isCompact_univ⟩).homology (p : ℤ)) :
    let F := VA.virtualRel T R hT
    ∃ (m : ℕ) (C : CompactCover X m)
      (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d (p : ℤ) (p+1)).hom)
      (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)
      (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X ((p : ℤ)-1))
      (W : Fin m → TopologicalSpace.Opens X) (hW : ∀ k, (C.piece k).1 ⊆ (W k : Set X))
      (z : HA.cechCocycles J (cov C W hW) p),
      hcl _ (p : ℤ) a = u ∧
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d ((p : ℤ)-1) p).hom b =
        ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f p).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f p).hom w.val ∧
      ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i).f p).hom w.val =
        HA.CompactCech.topChain (HA.alphaToCompact J) C p
          (HA.CompactCech.germFamily J (cov C W hW) C id hW p z.1) ∧
      ∀ Φ, HA.CompactCech.IsOpenCompactComparison J p Φ →
        HA.CompactCech.coefficient i (p : ℤ) (q u) = Φ (HA.CompactCech.openClass J (cov C W hW) p z.1 z.2) := by
  intro F
  obtain ⟨m,C,a,w,b,ha,hb,_⟩ := finite_representative (p : ℤ) T hT j q hq u
  obtain ⟨W,hW,z,hz⟩ := comparison_germs C j i w
  refine ⟨m,C,a,w,b,W,hW,z,ha,hb,hz,?_⟩
  intro Φ hΦ
  rw [← ha]
  exact staircase_germs j q hq i Φ hΦ (empty_index_comparison T hT) C a w b hb
    (cov C W hW) z.1 z.2 id hW hz


open ImplicitAtlas.Full.XP.CechAlpha (liftSub iCycles_liftSub)

def singleCycle {Y : ModuleCat.{0} R} (x : Y) :
    LinearMap.ker (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj Y).d 0 (0+1)).hom :=
  ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).inv x, by
    rw [LinearMap.mem_ker]
    rfl⟩

omit [CompactSpace X] [T2Space X] in
theorem zero_projection (F : HA.KComplex R X) (K : KSet X)
    (z : (F.obj K).homology 0) :
    (HomologicalComplex.homologyMap ((HA.zeroArrow F).app K) 0).hom
      (hcl _ 0 (singleCycle z)) =
    (HomologicalComplex.homologyMap ((HA.truncArrow F).app K) 0).hom z := by
  obtain ⟨a, rfl⟩ := hcl_surj (F.obj K) 0 z
  let u := (HA.zeroArrow F).app K
  let v := (HA.truncArrow F).app K
  let t := singleCycle (hcl (F.obj K) 0 a)
  refine (homologyMap_hcl u 0 t (map_cocycle _ u t)).trans ?_
  refine Eq.trans ?_ (homologyMap_hcl v 0 a (map_cocycle _ v a)).symm
  refine congrArg (hcl _ 0) (Subtype.ext ?_)
  have h := congrArg (fun f => f.hom (liftSub (F.obj K) 0 a))
    (HA.CompactCech.degreeZeroInclusion_cycles F K)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, iCycles_liftSub] at h
  exact h

omit [CompactSpace X] [T2Space X] in
theorem zero_section {H : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex H)) (K : KSet X)
    (z : (F.obj K).homology 0) :
    (HomologicalComplex.homologyMap (j.app K) 0).hom (hcl _ 0 (singleCycle z)) =
    hcl _ 0 (singleCycle ((VA.zerothMap j K).hom z)) := by
  refine (homologyMap_hcl _ _ _ (map_cocycle _ (j.app K) (singleCycle z))).trans ?_
  refine congrArg (hcl _ 0) (Subtype.ext ?_)
  change (j.app K).f 0 ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv z) =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (H.obj K)).inv ((VA.zerothMap j K) z)
  rw [← ModuleCat.comp_apply, VA.zerothMap,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, ModuleCat.comp_apply]
  rfl

/-- In degree zero the finite staircase collapses. The given comparison is the
augmentation of the compact section computed by the chart identification. -/
theorem compare_zero {H : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex H))
    (q : (F.obj ⟨Set.univ, isCompact_univ⟩).homology 0 ≃ₗ[R]
      HA.compactCechH (HA.CompactCech.moduleKComplex H) 0)
    (hq : VA.comparisonSquare F (HA.CompactCech.moduleKComplex H) j 0 q)
    (hp : HA.comparison F) (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology 0) :
    q z = HA.CompactCech.augment (HA.CompactCech.moduleKComplex H) 0
      (hcl _ 0 (singleCycle ((VA.zerothMap j ⟨Set.univ, isCompact_univ⟩).hom z))) := by
  let K : KSet X := ⟨Set.univ, isCompact_univ⟩
  obtain ⟨w, hw, he⟩ := hq z
  have h : w = HA.CompactCech.augment (HA.degreeZero F) 0 (hcl _ 0 (singleCycle z)) := by
    apply (hp 0).2.2.1
    erw [hw, ImplicitAtlas.Full.EQ.augment_natural, ImplicitAtlas.Full.EQ.augment_natural,
      zero_projection F K]
  rw [← he, h, ImplicitAtlas.Full.EQ.augment_natural]
  exact congrArg (HA.CompactCech.augment (HA.CompactCech.moduleKComplex H) 0) (zero_section j K z)

end Staircase

#print axioms map_cocycle
#print axioms staircase_eq
#print axioms empty_index_comparison
#print axioms staircase_compare
#print axioms staircase_germs
#print axioms boundary_after_refinement
#print axioms finite_lift
#print axioms finite_staircase
#print axioms finite_representative
#print axioms realize_germs
#print axioms comparison_germs
#print axioms realize_comparison
#print axioms zero_projection
#print axioms zero_section
#print axioms compare_zero
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


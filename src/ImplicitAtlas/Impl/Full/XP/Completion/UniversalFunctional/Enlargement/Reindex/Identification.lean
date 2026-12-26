import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Atlas
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification.Restrict
import ImplicitAtlas.Impl.Full.VA.OrientedComparison.Coefficients
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonComp

/-!
Pardon, arXiv:1309.2370v6, Lemma 4.3.2 and Definition 5.1.1: the local description (4.3.2) of
the orientation identification is preserved by the identification of the subatlases `(A|_T)|_{S'}`
and `A|_S`.
-/
open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.GA.UniversalIdent

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Orientation lines of relabelled obstruction spaces -/

section Lines

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {L : GA.Labels.{0, 0} ι}
  {M : GA.Labels.{0, 0} κ} {I : Finset ι} {K : Finset κ} (ψ : FinIso L I M K)
  (R : Type) [CommRing R]

def obsMapC : C(GA.E L I, GA.E M K) := ⟨obsEq ψ, (obsEq ψ).continuous⟩

theorem obsMapC_mapsTo : Set.MapsTo (obsMapC ψ) ({0}ᶜ : Set (GA.E L I)) ({0}ᶜ : Set (GA.E M K)) :=
  fun _ hv h0 => hv ((obsEq ψ).map_eq_zero_iff.mp h0)

theorem obsLineIso_heq (a : GA.ObsLine L I R) :
    HEq ((obsLineIso ψ R).hom a)
      (HA.pointMap R (0 : GA.E L I) (0 : GA.E M K) (GA.dimE L I) (obsMapC ψ)
        (obsMapC_mapsTo ψ) a) := by
  have e : (obsLineIso ψ R).hom a =
      (eqToHom (congrArg (fun k => (HA.singularPair R ({0}ᶜ : Set (GA.E M K))).homology k)
        (dimE_eq ψ))).hom
        (HA.pointMap R (0 : GA.E L I) (0 : GA.E M K) (GA.dimE L I) (obsMapC ψ)
          (obsMapC_mapsTo ψ) a) := by
    unfold obsLineIso
    rfl
  rw [e]
  exact heq_eqToHom _ _

/-- Evaluation of the dual orientation line commutes with the relabelling. -/
theorem twist_eval {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) (ω : GA.ObsLine L I R)
    (n : ℕ) (t : C.X n ⊗[R] Module.Dual R (GA.ObsLine L I R)) :
    TensorProduct.rid R (D.X n)
        (TensorProduct.map LinearMap.id
          (Module.Dual.eval R (GA.ObsLine M K R) ((obsLineIso ψ R).hom ω))
          (twistMap ψ R C D f n t)) =
      (f.f n).hom (TensorProduct.rid R (C.X n)
        (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L I R) ω) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c l =>
    have h : (dualObsMap ψ R l) ((obsLineIso ψ R).hom ω) = l ω :=
      congrArg l ((obsLineIso ψ R).toLinearEquiv.symm_apply_apply ω)
    unfold twistMap
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.rid_tmul,
      Module.Dual.eval_apply, map_smul, h]

end Lines

/-! ## Naturality along a map of atlases over the same space -/

section General

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas X κ d} (φ : AtlasMap P Q)

theorem mem_compl_emb (I : Finset ι) (a : ι) :
    a ∈ Finset.univ \ I ↔ φ.idx a ∈ Finset.univ \ φ.intervalEmb I := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ← φ.mem_intervalEmb]

abbrev finI (I : Finset ι) : FinIso P.lab I Q.lab (φ.intervalEmb I) :=
  φ.fin I (φ.intervalEmb I) (φ.mem_intervalEmb I)

abbrev finC (I : Finset ι) :
    FinIso P.lab (Finset.univ \ I) Q.lab (Finset.univ \ φ.intervalEmb I) :=
  φ.fin _ _ (mem_compl_emb φ I)

abbrev finU : FinIso P.lab Finset.univ Q.lab Finset.univ := φ.fin _ _ φ.mem_univ

def regMap (I : Finset ι) : C(P.Regular I, Q.Regular (φ.intervalEmb I)) :=
  ⟨fun y => ⟨φ.chart I _ (φ.mem_intervalEmb I) y.val, φ.chart_reg I _ _ y.val y.property⟩,
    Continuous.subtype_mk ((φ.chart I _ _).continuous.comp continuous_subtype_val) _⟩

/-- The map of diagonal slices. -/
def sliceIncl (I : Finset ι) : C(SliceSpace P I, SliceSpace Q (φ.intervalEmb I)) :=
  ContinuousMap.prodMap (regMap φ I) (obsMapC (finC φ I))

theorem slice_dmap (I : Finset ι) (m : SliceSpace P I) :
    sliceMap Q (φ.intervalEmb I) (sliceIncl φ I m) = dmap φ I I (sliceMap P I m) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext b
    obtain ⟨a, rfl⟩ := (finU φ).idx.surjective b
    refine Eq.trans ?_ (obsEq_apply (finU φ) (sliceVec P I m.1 m.2) a).symm
    show sliceVec Q (φ.intervalEmb I) (regMap φ I m.1) (obsEq (finC φ I) m.2) ((finU φ).idx a) =
      φ.obs a.val (sliceVec P I m.1 m.2 a)
    unfold sliceVec
    by_cases ha : a.val ∈ I
    · have hb : φ.idx a.val ∈ φ.intervalEmb I := (φ.mem_intervalEmb I a.val).1 ha
      rw [dif_pos ha]
      refine (dif_pos hb).trans ?_
      exact φ.chart_coord I _ (φ.mem_intervalEmb I) ⟨a.val, ha⟩ m.1.val
    · have hb : φ.idx a.val ∉ φ.intervalEmb I := fun h => ha ((φ.mem_intervalEmb I a.val).2 h)
      rw [dif_neg ha]
      refine (dif_neg hb).trans ?_
      exact obsEq_apply (finC φ I) m.2
        ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha⟩⟩
  · funext b
    obtain ⟨a, rfl⟩ := φ.idx.surjective b
    show sliceTime (φ.intervalEmb I) (φ.idx a) = sliceTime I (φ.idx.symm (φ.idx a))
    rw [φ.idx.symm_apply_apply]
    unfold sliceTime
    exact if_congr (φ.mem_intervalEmb I a).symm rfl rfl

variable (hs : SuppIff φ) (R : Type) [CommRing R]

include hs in
theorem slice_supp (I : Finset ι) (Z : KSet X) (m : SliceSpace P I) :
    sliceIncl φ I m ∈ sliceSupport Q (φ.intervalEmb I) Z ↔ m ∈ sliceSupport P I Z := by
  show sliceMap Q (φ.intervalEmb I) (sliceIncl φ I m) ∈
      supp Q (φ.intervalEmb I) (φ.intervalEmb I) Z ↔ sliceMap P I m ∈ supp P I I Z
  rw [slice_dmap]
  exact hs I I Z _

def sliceRaw (I : Finset ι) (Z : KSet X) :
    HA.singularPair R (sliceSupport P I Z)ᶜ ⟶
      HA.singularPair R (sliceSupport Q (φ.intervalEmb I) Z)ᶜ :=
  HA.pairMap R _ _ (sliceIncl φ I) (fun m hm h => hm ((slice_supp φ hs I Z m).1 h))

theorem sliceRaw_equivariant (I : Finset ι) (Z : KSet X) (g : GA.Gamma P.lab Finset.univ) :
    sliceChainAct P R I Z g ≫ sliceRaw φ hs R I Z =
      sliceRaw φ hs R I Z ≫ sliceChainAct Q R (φ.intervalEmb I) Z (gamEq (finU φ) g) := by
  unfold sliceChainAct sliceRaw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  refine RelativePartial.pairCongr fun m => Prod.ext (Subtype.ext ?_) ?_
  · show φ.chart I _ (φ.mem_intervalEmb I)
        (P.charts.act I (GA.gammaRes P.lab (Finset.subset_univ I) g) m.1.val) =
      Q.charts.act (φ.intervalEmb I)
        (GA.gammaRes Q.lab (Finset.subset_univ (φ.intervalEmb I)) (gamEq (finU φ) g))
        (φ.chart I _ (φ.mem_intervalEmb I) m.1.val)
    rw [φ.chart_act I _ (φ.mem_intervalEmb I), gamEq_gammaRes]
  · have hg : gamEq (finC φ I) (GA.gammaRes P.lab Finset.sdiff_subset g) =
        GA.gammaRes Q.lab Finset.sdiff_subset (gamEq (finU φ) g) :=
      gamEq_gammaRes φ (Finset.univ \ I) (Finset.univ \ φ.intervalEmb I) (mem_compl_emb φ I) g
    show obsEq (finC φ I) (GA.rhoI P.lab (Finset.univ \ I)
          (GA.gammaRes P.lab Finset.sdiff_subset g) m.2) =
      GA.rhoI Q.lab (Finset.univ \ φ.intervalEmb I)
        (GA.gammaRes Q.lab Finset.sdiff_subset (gamEq (finU φ) g)) (obsEq (finC φ I) m.2)
    rw [← hg]
    exact (obsEq_rho (finC φ I) _ _).symm

/-- The map of invariant slice chains. -/
def sliceTw (I : Finset ι) (Z : KSet X) :
    sliceChains P R I Z ⟶ sliceChains Q R (φ.intervalEmb I) Z :=
  fixedTransport (finU φ) R _ (sliceChainAct P R I Z) _
    (sliceChainAct Q R (φ.intervalEmb I) Z) (sliceRaw φ hs R I Z)
    (sliceRaw_equivariant φ hs R I Z)

theorem slice_natural (I : Finset ι) (Z : KSet X) :
    sliceTw φ hs R I Z ≫ sliceChainMap Q R (φ.intervalEmb I) Z =
      sliceChainMap P R I Z ≫ twisted φ hs R I I Z := by
  unfold sliceTw sliceChainMap twisted
  apply fixedTransport_natural
  unfold sliceRaw sliceRawMap raw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => slice_dmap φ I m

theorem eval_natural (I : Finset ι) (Z : KSet X) (ω : GA.ObsLine P.lab Finset.univ R)
    (m : SliceSpace P I) (hm : m ∈ sliceSupport P I Z)
    (hm' : sliceIncl φ I m ∈ sliceSupport Q (φ.intervalEmb I) Z)
    (hfg : Set.MapsTo (sliceIncl φ I) {m}ᶜ {sliceIncl φ I m}ᶜ) :
    sliceTw φ hs R I Z ≫
        evalChains Q.lab Finset.univ _ (sliceChainAct Q R (φ.intervalEmb I) Z)
          ((obsLineIso (finU φ) R).hom ω) ≫
        toPoint (sliceSupport Q (φ.intervalEmb I) Z) (sliceIncl φ I m) hm' =
      (evalChains P.lab Finset.univ _ (sliceChainAct P R I Z) ω ≫
          toPoint (sliceSupport P I Z) m hm) ≫
        HA.pairMap R _ _ (sliceIncl φ I) hfg := by
  have e1 : sliceTw φ hs R I Z ≫
        evalChains Q.lab Finset.univ _ (sliceChainAct Q R (φ.intervalEmb I) Z)
          ((obsLineIso (finU φ) R).hom ω) =
      evalChains P.lab Finset.univ _ (sliceChainAct P R I Z) ω ≫ sliceRaw φ hs R I Z := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact twist_eval (finU φ) R (sliceRaw φ hs R I Z) ω n
      (fixedVal R P.lab Finset.univ _ (sliceChainAct P R I Z) n z)
  have e2 : sliceRaw φ hs R I Z ≫
        toPoint (sliceSupport Q (φ.intervalEmb I) Z) (sliceIncl φ I m) hm' =
      toPoint (sliceSupport P I Z) m hm ≫ HA.pairMap R _ _ (sliceIncl φ I) hfg := by
    unfold sliceRaw toPoint
    erw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  rw [← Category.assoc, e1, Category.assoc, e2, ← Category.assoc]

theorem ext_inv_natural {m m' : ℤ} (e : m = m') {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : C ⟶ D) (n : ℕ) (h1 : (chainIndex m).f n = 0) (h2 : (chainIndex m').f n = 0) :
    (C.extendHomologyIso (chainIndex m) h1).inv ≫
        HomologicalComplex.homologyMap ((HA.regradeFunctor R m).map f ≫
          eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj D) e)) 0 =
      HomologicalComplex.homologyMap f n ≫ (D.extendHomologyIso (chainIndex m') h2).inv := by
  subst e
  rw [eqToHom_refl, Category.comp_id, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact HomologicalComplex.extendHomologyIso_hom_naturality f (chainIndex m) h1

variable (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)

theorem relVertex_natural (I : Finset ι) (Z : KSet X) (N : ℕ)
    (hN : (chainIndex (chainShift P)).f N = 0) (hN' : (chainIndex (chainShift Q)).f N = 0)
    (z : (twistedChains P R I I Z).homology N) :
    (HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app Z) 0).hom
        ((relVertexClass P R hP I Z N hN).hom z) =
      (relVertexClass Q R hQ (φ.intervalEmb I) Z N hN').hom
        ((HomologicalComplex.homologyMap (twisted φ hs R I I Z) N).hom z) := by
  have key : relVertexClass P R hP I Z N hN ≫
        HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app Z) 0 =
      HomologicalComplex.homologyMap (twisted φ hs R I I Z) N ≫
        relVertexClass Q R hQ (φ.intervalEmb I) Z N hN' := by
    have h1 : HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram P R hP Z) I) 0 ≫
          HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app Z) 0 =
        HomologicalComplex.homologyMap (part φ hs R I I Z) 0 ≫
          HomologicalComplex.homologyMap
            (HA.vertexIncl (relDiagram Q R hQ Z) (φ.intervalEmb I)) 0 := by
      refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans ?_
      refine (congrArg (fun f => HomologicalComplex.homologyMap f 0)
        (phi_vertex φ hs R hP hQ Z I)).trans ?_
      exact HomologicalComplex.homologyMap_comp _ _ _
    have h2 := ext_inv_natural R φ.total_eq (twisted φ hs R I I Z) N hN hN'
    unfold relVertexClass
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun m => _ ≫ m) h1).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun m => m ≫ _) h2).trans ?_
    exact Category.assoc _ _ _
  have r := congrArg (fun f => f.hom z) key
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at r
  exact r

theorem zerothMap_comp_apply {F F' : HA.KComplex R X} {G : HA.CompactModule R X}
    (ψ : HA.KArrow F' F) (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (K : KSet X) :
    zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap ψ) j) K =
      HomologicalComplex.homologyMap (ψ.app K) 0 ≫ zerothMap j K := by
  unfold zerothMap
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F'.obj K).homology 0)).inv ≫
      (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (HomologicalComplex.homologyMap (ψ.app K) 0)).f 0 ≫ (j.app K).f 0) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)).hom = _
  rw [HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem obsDecomposition_natural (uP : GA.NormalProductLaws P R) (uQ : GA.NormalProductLaws Q R)
    (I : Finset ι) (o : GA.ObsLine P.lab Finset.univ R) :
    GA.obsDecomposition Q R uQ (φ.intervalEmb I) Finset.univ (Finset.subset_univ _)
        ((obsLineIso (finU φ) R).hom o) =
      TensorProduct.map (obsLineIso (finI φ I) R).hom.hom (obsLineIso (finC φ I) R).hom.hom
        (GA.obsDecomposition P R uP I Finset.univ (Finset.subset_univ I) o) := by
  unfold GA.obsDecomposition
  simp only [LinearEquiv.trans_apply]
  have hc : ∀ w : GA.E P.lab Finset.univ,
      GA.NormalProduct.coordinates Q.lab (Finset.subset_univ (φ.intervalEmb I))
          (obsEq (finU φ) w) =
        (obsEq (finI φ I)
            (GA.NormalProduct.coordinates P.lab (Finset.subset_univ I) w).1,
          obsEq (finC φ I)
            (GA.NormalProduct.coordinates P.lab (Finset.subset_univ I) w).2) := by
    intro w
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · obtain ⟨a, rfl⟩ := (finI φ I).idx.surjective b
      refine Eq.trans ?_ (obsEq_apply (finI φ I) _ a).symm
      exact obsEq_apply (finU φ) w ⟨a.val, Finset.mem_univ _⟩
    · obtain ⟨a, rfl⟩ := (finC φ I).idx.surjective b
      refine Eq.trans ?_ (obsEq_apply (finC φ I) _ a).symm
      exact obsEq_apply (finU φ) w ⟨a.val, Finset.mem_univ _⟩
  exact obsAbstract (R := R) uP.leibniz
    (GA.NormalProduct.coordinates P.lab (Finset.subset_univ I))
    (GA.NormalProduct.coordinates Q.lab (Finset.subset_univ (φ.intervalEmb I)))
    (obsEq (finU φ)).toHomeomorph (obsEq (finI φ I)).toHomeomorph
    (obsEq (finC φ I)).toHomeomorph hc 0 0 0 0 0 0
    (GA.NormalProduct.coordinates_zero _ (Finset.subset_univ I))
    (GA.NormalProduct.coordinates_zero _ (Finset.subset_univ (φ.intervalEmb I)))
    (map_zero (obsEq (finU φ))) (map_zero (obsEq (finI φ I))) (map_zero (obsEq (finC φ I)))
    (GA.dimE P.lab Finset.univ) (GA.dimE P.lab I) (GA.dimE P.lab (Finset.univ \ I))
    (GA.dimE Q.lab Finset.univ) (GA.dimE Q.lab (φ.intervalEmb I))
    (GA.dimE Q.lab (Finset.univ \ φ.intervalEmb I))
    (GA.NormalProduct.sum_dim _ (Finset.subset_univ I))
    (GA.NormalProduct.sum_dim _ (Finset.subset_univ (φ.intervalEmb I)))
    (dimE_eq (finU φ)) (dimE_eq (finI φ I)) (dimE_eq (finC φ I))
    (uP.obs I _ (Finset.subset_univ I)) (uQ.obs _ _ (Finset.subset_univ (φ.intervalEmb I)))
    (obsLineIso (finU φ) R).hom.hom (obsLineIso (finI φ I) R).hom.hom
    (obsLineIso (finC φ I) R).hom.hom
    (obsMapC_mapsTo (finU φ)) (obsMapC_mapsTo (finI φ I)) (obsMapC_mapsTo (finC φ I))
    (obsLineIso_heq (finU φ) R) (obsLineIso_heq (finI φ I) R) (obsLineIso_heq (finC φ I) R) o

theorem obsCross_natural (uP : GA.NormalProductLaws P R) (uQ : GA.NormalProductLaws Q R)
    (I : Finset ι) (w : GA.ObsLine P.lab I R) (v : GA.ObsLine P.lab (Finset.univ \ I) R) :
    obsCross Q R uQ (φ.intervalEmb I) ((obsLineIso (finI φ I) R).hom w)
        ((obsLineIso (finC φ I) R).hom v) =
      (obsLineIso (finU φ) R).hom (obsCross P R uP I w v) := by
  unfold obsCross
  rw [LinearEquiv.symm_apply_eq, obsDecomposition_natural φ R uP uQ I,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]

end General

/-! ## The local formula at arbitrary names of the degrees -/

section Formula

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)

theorem formula_at
    (j : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (hj : IsRelativeOrientationIdentification A R h O u e j) (I : Finset ι) (K : KSet X) (x : X)
    (hx : x ∈ K.1) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
    (hy : y.val ∉ A.charts.bd I) (k l : ℕ) (hk : GA.regDim A I = k)
    (hl : GA.dimE A.lab (Finset.univ \ I) = l)
    (hN : (chainIndex (chainShift A)).f (k + l) = 0)
    (c : (sliceChains A R I K).homology (k + l)) (w : GA.ObsLine A.lab I R)
    (v : HA.pointH R (0 : GA.E A.lab (Finset.univ \ I)) l) :
    (HomologicalComplex.homologyMap
        (evalChains A.lab Finset.univ _ (sliceChainAct A R I K)
            (obsCross A R u I w (castL (0 : GA.E A.lab (Finset.univ \ I)) hl.symm v)) ≫
          toPoint (sliceSupport A I K) (y, 0) (slice_point_mem A I K x hx y p)) (k + l)).hom c =
      HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I)) k l
        (castL y hk ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
          (e I x y p ((valueAt O A.boundary K x hx).hom
            ((zerothMap j K).hom ((relVertexClass A R h I K (k + l) hN).hom
              ((HomologicalComplex.homologyMap (sliceChainMap A R I K) (k + l)).hom c)))) w))
          ⊗ₜ[R] v) := by
  subst hk hl
  exact hj.2 I K x hx y p hy hN c w v

end Formula

/-! ## The two subatlases -/

section Concrete

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (S T : Finset ι) (hST : S ⊆ T)
  (hv : GA.RestrictionValid A (↑T : Set ι)) (hvS : GA.RestrictionValid A (↑S : Set ι))
  (hv' : GA.RestrictionValid (A.restrict (↑T : Set ι) hv)
    (↑(sub S T) : Set ↥(↑T : Set ι)))

/-- The regular loci of the two subatlases are homeomorphic. -/
def regHomeo (I : Finset ↥(↑(sub S T) : Set ↥(↑T : Set ι))) :
    (atlasT A S T hv hv').Regular I ≃ₜ
      (atlasS A S hvS).Regular ((fwd A S T hST hv hvS hv').intervalEmb I) where
  toFun := regMap (fwd A S T hST hv hvS hv') I
  invFun y :=
    ⟨castSpace A.charts (upEq S T hST I _
        ((fwd A S T hST hv hvS hv').mem_intervalEmb I)).symm y.val,
      (castSpace_reg A.charts _ _).2 y.property⟩
  left_inv y := Subtype.ext (castSpace_castSpace A.charts _ _ y.val)
  right_inv y := Subtype.ext (castSpace_castSpace A.charts _ _ y.val)
  continuous_toFun := (regMap (fwd A S T hST hv hvS hv') I).continuous
  continuous_invFun :=
    Continuous.subtype_mk ((castSpace A.charts _).continuous.comp continuous_subtype_val) _

variable (R : Type) [CommRing R]

theorem frames_cast (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    {J J₂ : Finset ι} (h : J = J₂) (x : X) (y : A.Regular J) (g : C(A.Regular J, A.Regular J₂))
    (hg : ∀ z, (g z).val = castSpace A.charts h z.val)
    (p : GA.Foot A.transitions ∅ J y.val (A.base x))
    (p₂ : GA.Foot A.transitions ∅ J₂ (g y).val (A.base x)) (hy : y.val ∉ A.charts.bd J)
    (hy₂ : (g y).val ∉ A.charts.bd J₂) (s : O.fiber x) (w : GA.ObsLine A.lab J R)
    (w₂ : GA.ObsLine A.lab J₂ R) (hw : HEq w₂ w) (hm : Set.MapsTo g {y}ᶜ {g y}ᶜ) :
    HEq ((eqToHom (GA.chartLine_of_not_bd A J₂ (g y) hy₂ R)).hom (e J₂ x (g y) p₂ s w₂))
      (HA.pointMap R y (g y) (GA.regDim A J) g hm
        ((eqToHom (GA.chartLine_of_not_bd A J y hy R)).hom (e J x y p s w))) := by
  subst h
  have hid : g = ContinuousMap.id _ := ContinuousMap.ext fun z => Subtype.ext (hg z)
  subst hid
  obtain rfl := eq_of_heq hw
  refine HEq.trans ?_ (heq_of_eq (ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_pointMap_id
    _ _ _ _ (fun _ => rfl) hm _).symm)
  rfl

theorem obs_cast {J J₂ : Finset ι} (h : J = J₂) {V : Type} [TopologicalSpace V]
    (F : C(V, GA.E A.lab J)) (G : C(V, GA.E A.lab J₂))
    (hFG : ∀ v (b : ι) (hb : b ∈ J), G v ⟨b, h ▸ hb⟩ = F v ⟨b, hb⟩) (v0 : V) (n : ℕ)
    (hF : Set.MapsTo F {v0}ᶜ {0}ᶜ) (hG : Set.MapsTo G {v0}ᶜ {0}ᶜ) (a : HA.pointH R v0 n) :
    HEq (HA.pointMap R v0 (0 : GA.E A.lab J₂) n G hG a)
      (HA.pointMap R v0 (0 : GA.E A.lab J) n F hF a) := by
  subst h
  have hGF : G = F := ContinuousMap.ext fun v => funext fun b => hFG v b.val b.property
  subst hGF
  rfl

/-- The frames of the two subatlases correspond. -/
theorem fwd_frames (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (I : Finset ↥(↑(sub S T) : Set ↥(↑T : Set ι))) (x : X)
    (y : (atlasT A S T hv hv').Regular I)
    (p : GA.Foot (atlasT A S T hv hv').transitions ∅ I y.val ((atlasT A S T hv hv').base x))
    (p₂ : GA.Foot (atlasS A S hvS).transitions ∅
      ((fwd A S T hST hv hvS hv').intervalEmb I)
      (regMap (fwd A S T hST hv hvS hv') I y).val ((atlasS A S hvS).base x))
    (hy : y.val ∉ (atlasT A S T hv hv').charts.bd I)
    (hy₂ : (regMap (fwd A S T hST hv hvS hv') I y).val ∉
      (atlasS A S hvS).charts.bd ((fwd A S T hST hv hvS hv').intervalEmb I))
    (s : O.fiber x) (w : GA.ObsLine (atlasT A S T hv hv').lab I R)
    (hm : Set.MapsTo (regMap (fwd A S T hST hv hvS hv') I) {y}ᶜ
      {regMap (fwd A S T hST hv hvS hv') I y}ᶜ) :
    HEq ((eqToHom (GA.chartLine_of_not_bd (atlasS A S hvS)
          ((fwd A S T hST hv hvS hv').intervalEmb I)
          (regMap (fwd A S T hST hv hvS hv') I y) hy₂ R)).hom
        (restrictFrames A (↑S : Set ι) hvS R O e ((fwd A S T hST hv hvS hv').intervalEmb I) x
          (regMap (fwd A S T hST hv hvS hv') I y) p₂ s
          ((obsLineIso (finI (fwd A S T hST hv hvS hv') I) R).hom w)))
      (HA.pointMap R y (regMap (fwd A S T hST hv hvS hv') I y)
        (GA.regDim (atlasT A S T hv hv') I) (regMap (fwd A S T hST hv hvS hv') I) hm
        ((eqToHom (GA.chartLine_of_not_bd (atlasT A S T hv hv') I y hy R)).hom
          (restrictFrames (A.restrict (↑T : Set ι) hv) (↑(sub S T) : Set ↥(↑T : Set ι)) hv' R O
            (restrictFrames A (↑T : Set ι) hv R O e) I x y p s w))) := by
  set φ := fwd A S T hST hv hvS hv' with hφ
  let J : Finset ι := GA.upSet (↑T : Set ι) (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I)
  let J₂ : Finset ι := GA.upSet (↑S : Set ι) (φ.intervalEmb I)
  have hJ : J = J₂ := upEq S T hST I _ (φ.mem_intervalEmb I)
  let y0 : A.Regular J := ⟨y.val, y.property⟩
  let g : C(A.Regular J, A.Regular J₂) :=
    ⟨fun z => ⟨castSpace A.charts hJ z.val, (castSpace_reg A.charts hJ z.val).2 z.property⟩,
      Continuous.subtype_mk ((castSpace A.charts hJ).continuous.comp continuous_subtype_val) _⟩
  have p0 : GA.Foot A.transitions ∅ J y0.val (A.base x) :=
    restrict_foot A (↑T : Set ι) hv
      (restrict_foot (A.restrict (↑T : Set ι) hv) (↑(sub S T) : Set ↥(↑T : Set ι)) hv' p)
  have p1 : GA.Foot A.transitions ∅ J₂ (g y0).val (A.base x) :=
    restrict_foot A (↑S : Set ι) hvS p₂
  let w1 : GA.ObsLine A.lab (GA.upSet (↑T : Set ι)
      (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I)) R :=
    obsReindex A.lab (↑T : Set ι) (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I) R
      (obsReindex (A.restrict (↑T : Set ι) hv).lab (↑(sub S T) : Set ↥(↑T : Set ι)) I R w)
  let w2 : GA.ObsLine A.lab (GA.upSet (↑S : Set ι) (φ.intervalEmb I)) R :=
    obsReindex A.lab (↑S : Set ι) (φ.intervalEmb I) R ((obsLineIso (finI φ I) R).hom w)
  have hw : HEq w2 w1 := by
    let n0 := GA.dimE (atlasT A S T hv hv').lab I
    let rU := ImplicitAtlas.Full.VA.reindexMap (A.restrict (↑T : Set ι) hv).lab
      (↑(sub S T) : Set ↥(↑T : Set ι)) I
    let rT := ImplicitAtlas.Full.VA.reindexMap A.lab (↑T : Set ι)
      (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I)
    let rφ := obsMapC (finI φ I)
    let rS := ImplicitAtlas.Full.VA.reindexMap A.lab (↑S : Set ι) (φ.intervalEmb I)
    have hU := ImplicitAtlas.Full.VA.reindexMap_mapsTo (A.restrict (↑T : Set ι) hv).lab
      (↑(sub S T) : Set ↥(↑T : Set ι)) I
    have hT := ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab (↑T : Set ι)
      (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I)
    have hf := obsMapC_mapsTo (finI φ I)
    have hS := ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab (↑S : Set ι) (φ.intervalEmb I)
    have e1 : HEq w1 (HA.pointMap R _ _ n0 (rT.comp rU) (hT.comp hU) w) := by
      refine (rho_heq (A := A) (S := (↑T : Set ι)) _ _).trans (HEq.trans
        (heq_pointMap (R := R) rfl rfl rT hT hT
          (ImplicitAtlas.Full.VA.dimE_restrict (A.restrict (↑T : Set ι) hv).lab
            (↑(sub S T) : Set ↥(↑T : Set ι)) I).symm
          (rho_heq (A := A.restrict (↑T : Set ι) hv) (S := (↑(sub S T) : Set ↥(↑T : Set ι))) I w))
        (heq_of_eq (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp (R := R)
          _ _ _ _ rU rT hU hT w).symm))
    have e2 : HEq w2 (HA.pointMap R _ _ n0 (rS.comp rφ) (hS.comp hf) w) := by
      refine (rho_heq (A := A) (S := (↑S : Set ι)) _ _).trans (HEq.trans
        (heq_pointMap (R := R) rfl rfl rS hS hS (dimE_eq (finI φ I)).symm
          (obsLineIso_heq (finI φ I) R w))
        (heq_of_eq (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp (R := R)
          _ _ _ _ rφ rS hf hS w).symm))
    have hFG : ∀ (v : GA.E (atlasT A S T hv hv').lab I) (b : ι) (hb : b ∈ J),
        (rS.comp rφ) v ⟨b, (show b ∈ J₂ from hJ ▸ hb)⟩ = (rT.comp rU) v ⟨b, hb⟩ := by
      intro v b hb
      obtain ⟨hbT, h2⟩ := GA.mem_upSet.1 hb
      obtain ⟨hbs, h3⟩ := GA.mem_upSet.1 h2
      exact obsEq_apply (finI φ I) v ⟨⟨⟨b, hbT⟩, hbs⟩, h3⟩
    exact e2.trans ((obs_cast A R hJ (rT.comp rU) (rS.comp rφ) hFG 0 n0 (hT.comp hU)
      (hS.comp hf) w).trans e1.symm)
  have key := frames_cast A R O e hJ x y0 g (fun _ => rfl) p0 p1 hy hy₂ s w1 w2 hw hm
  have left : HEq ((eqToHom (GA.chartLine_of_not_bd (atlasS A S hvS) (φ.intervalEmb I)
        (regMap φ I y) hy₂ R)).hom
        (restrictFrames A (↑S : Set ι) hvS R O e (φ.intervalEmb I) x (regMap φ I y) p₂ s
          ((obsLineIso (finI φ I) R).hom w)))
      ((eqToHom (GA.chartLine_of_not_bd A J₂ (g y0) hy₂ R)).hom (e J₂ x (g y0) p1 s w2)) := by
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    exact kap_symm_heq hvS (φ.intervalEmb I) (regMap φ I y) _
  have right : HEq ((eqToHom (GA.chartLine_of_not_bd (atlasT A S T hv hv') I y hy R)).hom
        (restrictFrames (A.restrict (↑T : Set ι) hv) (↑(sub S T) : Set ↥(↑T : Set ι)) hv' R O
          (restrictFrames A (↑T : Set ι) hv R O e) I x y p s w))
      ((eqToHom (GA.chartLine_of_not_bd A J y0 hy R)).hom (e J x y0 p0 s w1)) := by
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    refine (kap_symm_heq hv' I y _).trans ?_
    exact kap_symm_heq hv (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I) y _
  have hdeg : GA.regDim (atlasT A S T hv hv') I = GA.regDim A J :=
    (regDim_r (A := A.restrict (↑T : Set ι) hv) hv' I).trans
      (regDim_r (A := A) hv _)
  refine left.trans (key.trans ?_)
  exact (heq_pointMap (R := R) (X := A.Regular J) (Y := A.Regular J₂) rfl rfl g hm hm hdeg
    right).symm

end Concrete

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
end

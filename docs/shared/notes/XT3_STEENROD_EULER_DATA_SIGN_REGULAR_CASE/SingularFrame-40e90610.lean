import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Aux
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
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

theorem mem_zero [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) (x : X) :
    (0, 0, T.base x) ∈ deform T ∅ ∅ := by
  have h : T.base x ∈ T.charts.reg ∅ := by rw [hr]; trivial
  refine ⟨Finset.Subset.refl _, h, fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun a => isEmptyElim a, ?_⟩
  dsimp only
  rw [Subsingleton.elim (VA.positiveIndex (0 : κ → ℝ)) ∅]
  exact ⟨T.base x, h, (T.compatible.1 ∅ _ _).2 rfl⟩

/-- The deformation space of an everywhere regular atlas with no indices is X.
Both extra coordinates are unique. -/
def zero_deformation [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) :
    X ≃ₜ ↥(deform T ∅ ∅) where
  toFun x := ⟨(0, 0, T.base x), mem_zero T hr x⟩
  invFun p := T.base.symm p.val.2.2
  left_inv x := T.base.symm_apply_apply x
  right_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (Prod.ext (Subsingleton.elim _ _) (T.base.apply_symm_apply _)))
  continuous_toFun := (continuous_const.prod_mk (continuous_const.prod_mk
    T.base.continuous)).subtype_mk _
  continuous_invFun := T.base.symm.continuous.comp continuous_subtype_val.snd.snd

theorem zero_deformation_supp [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (K : KSet X) (x : X) :
    zero_deformation T hr x ∈ VA.supp T ∅ ∅ K ↔ x ∈ K.1 := by
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    have h : T.base y = T.base x := (T.compatible.1 ∅ _ _).1 hxy
    exact (T.base.injective h) ▸ hy
  · intro hx
    exact ⟨rfl, x, hx, (T.compatible.1 ∅ _ _).2 rfl⟩

variable (R) in
/-- The ordinary map of pairs from X to the deformation space. -/
def zero_pair [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) (K : KSet X) :
    HA.singularPair R K.1ᶜ ≅ HA.singularPair R (VA.supp T ∅ ∅ K)ᶜ where
  hom := HA.pairMap R _ _ (toContinuousMap (zero_deformation T hr))
    (fun {x} hx h => hx ((zero_deformation_supp T hr K x).mp h))
  inv := HA.pairMap R _ _ (toContinuousMap (zero_deformation T hr).symm) (by
    intro y hy h
    apply hy
    simpa only [Homeomorph.apply_symm_apply] using
      (zero_deformation_supp T hr K ((zero_deformation T hr).symm y)).mpr h)
  hom_inv_id := by
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (fun x => (zero_deformation T hr).symm_apply_apply x)
  inv_hom_id := by
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (fun y => (zero_deformation T hr).apply_symm_apply y)

open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl

omit [DecidableEq κ] in
/-- With empty index, evaluation on any basis vector is an isomorphism of
chain complexes: the acting group is trivial and the dual factor has rank one. -/
theorem fixed_eval_iso [IsEmpty κ] (L : GA.Labels.{0,0} κ)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L Finset.univ → (C ⟶ C))
    (h1 : ρ 1 = 𝟙 C) (b : R ≃ₗ[R] GA.ObsLine L Finset.univ R) :
    IsIso (fixedEval R L Finset.univ C ρ (b 1)) := by
  let φ := b.symm.toLinearMap
  have hφ : ∀ t : GA.ObsLine L Finset.univ R, φ t • b 1 = t := by
    intro t
    rw [← map_smul, smul_eq_mul, mul_one]
    exact b.apply_symm_apply t
  haveI : ∀ m, IsIso ((fixedEval R L Finset.univ C ρ (b 1)).f m) := by
    intro m
    let f := (fixedEval R L Finset.univ C ρ (b 1)).f m
    let val := fixedVal R L Finset.univ C ρ m
    have hval (x : (fixedChains R L Finset.univ C ρ).X m) :
        val x = (f.hom x) ⊗ₜ[R] φ := tensor_decomp R L Finset.univ (b 1) φ hφ _ _
    haveI : Mono f := (ModuleCat.mono_iff_injective _).mpr (by
      intro x y h
      apply fixedVal_injective R L Finset.univ C ρ m
      exact (hval x).trans ((congrArg (fun z => z ⊗ₜ[R] φ) h).trans (hval y).symm))
    haveI : Epi f := (ModuleCat.epi_iff_surjective _).mpr (by
      intro x
      have hm : (x ⊗ₜ[R] φ) ∈ LinearMap.range val := by
        unfold val
        rw [fixedVal_range]
        intro g
        rw [Subsingleton.elim g 1, diagonal_one R L _ C ρ h1]
        rfl
      obtain ⟨z, hz⟩ := hm
      refine ⟨z, ?_⟩
      change Twisted.contract R _ (b 1) (C.X m) (val z) = x
      rw [hz, Twisted.contract_tmul, show φ (b 1) = 1 from b.symm_apply_apply 1, one_smul])
    exact isIso_of_mono_of_epi f
  exact HomologicalComplex.Hom.isIso_of_components _

end Vertex

section SupportVertex
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

/-- Untwist the unique vertex on every compact support, using an arbitrary basis. -/
def supportEval (K : KSet X) :
    twistedChains T R ∅ ∅ K ⟶ HA.singularPair R K.1ᶜ :=
  evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ K) (b 1) ≫
    (zero_pair R T hr K).inv

theorem supportEval_iso (K : KSet X) : IsIso (supportEval T hr b K) := by
  haveI := fixed_eval_iso T.lab _ (deformChainAct T R ∅ ∅ K)
    (deformChainAct_one T R ∅ ∅ K) b
  change IsIso (fixedEval R T.lab Finset.univ _
    (deformChainAct T R ∅ ∅ K) (b 1) ≫ (zero_pair R T hr K).inv)
  infer_instance

theorem supportEval_res (K L : KSet X) (h : L.1 ⊆ K.1) :
    twistedRestrict T R ∅ ∅ K L h ≫ supportEval T hr b L =
      supportEval T hr b K ≫ HA.pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X)
        (fun _ hx hy => hx (h hy)) := by
  unfold supportEval twistedRestrict
  rw [← Category.assoc,
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.fixedMap_evalChains,
    Category.assoc, Category.assoc]
  congr 1
  dsimp only [rawRestrict, zero_pair]
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

attribute [local instance] supportEval_iso

theorem inverseEval_res (K L : KSet X) (h : L.1 ⊆ K.1) :
    HA.pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X) (fun _ hx hy => hx (h hy)) ≫
      inv (supportEval T hr b L) =
    inv (supportEval T hr b K) ≫ twistedRestrict T R ∅ ∅ K L h := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← supportEval_res,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

def supportPartial :
    HA.KArrow (HA.supportKComplex R (chainShift T) X) (partialRel T R ∅ ∅) where
  app K := (HA.regradeFunctor R (chainShift T)).map (inv (supportEval T hr b K))
  naturality K L h := by
    let F := HA.regradeFunctor R (chainShift T)
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (inverseEval_res T hr b K L h)).trans
      (F.map_comp _ _))

def partialVertex :
    HA.KArrow (partialRel T R ∅ ∅) (virtualRel T R hT) where
  app K := HA.vertexIncl (relDiagram T R hT K) ∅
  naturality K L h := HA.vertexIncl_naturality (relDiagramRes T R hT K L h) ∅

/-- The cochain comparison on the entire compact support system, before
taking either Čech totalization or degree zero. -/
def supportVertex :
    HA.KArrow (HA.supportKComplex R (chainShift T) X) (virtualRel T R hT) :=
  HA.KArrow.comp (supportPartial T hr b) (partialVertex T hT)

theorem supportVertex_iso (K : KSet X) : IsIso ((supportVertex T hT hr b).app K) := by
  haveI := vertex_iso T hT K
  change IsIso ((HA.regradeFunctor R (chainShift T)).map (inv (supportEval T hr b K)) ≫
    HA.vertexIncl (relDiagram T R hT K) ∅)
  infer_instance


def supportAt (m : ℤ) (h : chainShift T = m) :
    HA.KArrow (HA.supportKComplex R m X) (virtualRel T R hT) :=
  h ▸ supportVertex T hT hr b

theorem supportAt_lift (m : ℤ) (h : chainShift T = m) (K : KSet X)
    (N : ℕ) (i : ℤ) (e : (chainIndex m).f N = i) (z : (HA.singularPair R K.1ᶜ).X N) :
    ((supportAt T hT hr b m h).app K).f i
      (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex m) e).inv z) =
      (HA.vertexIncl (relDiagram T R hT K) ∅).f i
        (((twistedChains T R ∅ ∅ K).extendXIso (chainIndex (chainShift T))
          (show (chainIndex (chainShift T)).f N = i by rw [h,e])).inv
          ((inv (supportEval T hr b K)).f N z)) := by
  subst m
  let g := inv (supportEval T hr b K)
  have eq : ((HA.singularPair R K.1ᶜ).extendXIso (chainIndex (chainShift T)) e).inv ≫
      (HomologicalComplex.extendMap g (chainIndex (chainShift T))).f i =
      g.f N ≫ ((twistedChains T R ∅ ∅ K).extendXIso (chainIndex (chainShift T)) e).inv := by
    rw [HomologicalComplex.extendMap_f g (chainIndex (chainShift T)) e,
      Iso.inv_hom_id_assoc]
  exact congrArg ((HA.vertexIncl (relDiagram T R hT K) ∅).f i).hom
    (ConcreteCategory.congr_hom eq z)

theorem empty_shift : chainShift T = d := by
  simp [chainShift, GA.dimE, show (Finset.univ : Finset κ) = ∅ from Subsingleton.elim _ _]

end SupportVertex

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


section Diagonal
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
variable {R X : Type} [CommRing R] [TopologicalSpace X] (F : HA.KComplex R X)

theorem row_injective (K : KSet X) (i : ℤ) :
    Function.Injective (((HA.zeroArrow F).app K).f i).hom := by
  by_cases hi : i = 0
  · subst i
    let C := F.obj K
    let T := C.truncGE 0
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (C.homology 0)
    have hj : (ComplexShape.embeddingUpIntGE 0).f 0 = 0 := by
      rw [ComplexShape.embeddingUpIntGE_f, zero_add, Nat.cast_zero]
    haveI : QuasiIsoAt (C.πTruncGE 0) 0 :=
      HomologicalComplex.quasiIsoAt_πTruncGE C (ComplexShape.embeddingUpIntGE 0) hj
    have hmono : Function.Injective (HomologicalComplex.homologyMap (C.πTruncGE 0) 0).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    have hπ := (ModuleCat.epi_iff_surjective (C.homologyπ 0)).mp inferInstance
    intro x y h
    obtain ⟨a, ha⟩ := hπ (e.hom x)
    obtain ⟨b, hb⟩ := hπ (e.hom y)
    have haux (u : C.cycles 0) (v : ((HA.CompactCech.zeroKComplex F).obj K).X 0)
        (hu : C.homologyπ 0 u = e.hom v) :
        T.iCycles 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) =
          (((HA.zeroArrow F).app K).f 0).hom v := by
      have h1 : T.iCycles 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) =
          (C.πTruncGE 0).f 0 (C.iCycles 0 u) :=
        ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (C.πTruncGE 0) 0) u
      have h2 : (C.πTruncGE 0).f 0 (C.iCycles 0 u) =
          (((HA.zeroArrow F).app K).f 0).hom (e.inv (C.homologyπ 0 u)) :=
        (ConcreteCategory.congr_hom (HA.CompactCech.degreeZeroInclusion_cycles F K) u).symm
      rw [h1, h2, hu, ← ModuleCat.comp_apply, e.hom_inv_id]
      rfl
    have hab : HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 a =
        HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 b :=
      (ModuleCat.mono_iff_injective (T.iCycles 0)).mp inferInstance
        ((haux a x ha).trans (h.trans (haux b y hb).symm))
    have hnat (u : C.cycles 0) :
        (HomologicalComplex.homologyMap (C.πTruncGE 0) 0).hom (C.homologyπ 0 u) =
          T.homologyπ 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (C.πTruncGE 0) 0) u
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    rw [← ha, ← hb]
    apply hmono
    rw [hnat,hnat,hab]
  · have h := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      ((F.obj K).homology 0) i hi).eq_of_src (𝟙 _) 0
    have h0 (x : ((HA.CompactCech.zeroKComplex F).obj K).X i) : x = 0 := ConcreteCategory.congr_hom h x
    exact fun x y _ => (h0 x).trans (h0 y).symm

end Diagonal
section ReadRow
variable {R X : Type} [CommRing R] [TopologicalSpace X] {G : HA.KComplex R X}
theorem row_value (K : KSet X) (k : ℤ) (hk : k = 0)
    (x : ((HA.degreeZero G).obj K).X k) (y : (G.obj K).X k)
    (z : (G.obj K).cycles 0)
    (hy : ((G.obj K).XIsoOfEq hk).hom y = (G.obj K).iCycles 0 z)
    (hx : (((HA.zeroArrow G).app K).f k).hom x =
      (((HA.truncArrow G).app K).f k).hom y) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      ((G.obj K).homology 0) k hk).hom x = (G.obj K).homologyπ 0 z := by
  subst k
  change y = (G.obj K).iCycles 0 z at hy
  subst y
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((G.obj K).homology 0)
  have h : x = e.inv ((G.obj K).homologyπ 0 z) := by
    apply row_injective G K 0
    exact hx.trans (ConcreteCategory.congr_hom (HA.CompactCech.degreeZeroInclusion_cycles G K) z).symm
  change e.hom x = _
  rw [h, ← ModuleCat.comp_apply, e.inv_hom_id]
  rfl



end ReadRow

section ReadVertex
open ImplicitAtlas.Full.VA
variable {R : Type} [CommRing R]

theorem extend_cycle_rep (D : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ)
    (p : ℕ) (e : (chainIndex m).f p = 0) (z : D.cycles p) :
    ∃ t : (D.extend (chainIndex m)).cycles 0,
      (D.extend (chainIndex m)).iCycles 0 t = (D.extendXIso (chainIndex m) e).inv (D.iCycles p z) ∧
      (D.extend (chainIndex m)).homologyπ 0 t =
        (D.extendHomologyIso (chainIndex m) e).inv (D.homologyπ p z) := by
  let E := D.extendCyclesIso (chainIndex m) e
  let t := E.inv z
  have ht : E.hom t = z := by
    unfold t
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  refine ⟨t,?_,?_⟩
  · have h : (D.extendXIso (chainIndex m) e).hom ((D.extend (chainIndex m)).iCycles 0 t) =
        D.iCycles p z := (ConcreteCategory.congr_hom
          (D.extendCyclesIso_hom_iCycles (chainIndex m) e) t).symm.trans
            (congrArg (D.iCycles p).hom ht)
    rw [← h]
    exact (ConcreteCategory.congr_hom (D.extendXIso (chainIndex m) e).hom_inv_id ((D.extend (chainIndex m)).iCycles 0 t)).symm
  · have h : (D.extendHomologyIso (chainIndex m) e).hom
        ((D.extend (chainIndex m)).homologyπ 0 t) = D.homologyπ p z :=
      (ConcreteCategory.congr_hom (D.homologyπ_extendHomologyIso_hom (chainIndex m) e) t).trans
        (congrArg (D.homologyπ p).hom ht)
    rw [← h]
    exact (ConcreteCategory.congr_hom (D.extendHomologyIso (chainIndex m) e).hom_inv_id ((D.extend (chainIndex m)).homologyπ 0 t)).symm

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

theorem vertex_row (K : KSet X) (p : ℕ) (k : ℤ) (hk : k = 0)
    (e : (chainIndex d).f p = k)
    (z : (HA.singularPair R K.1ᶜ).cycles p)
    (x : ((HA.degreeZero (virtualRel T R hT)).obj K).X k)
    (hx : (((HA.zeroArrow (virtualRel T R hT)).app K).f k).hom x =
      (((HA.truncArrow (virtualRel T R hT)).app K).f k).hom
        (((supportAt T hT hr b d (empty_shift T)).app K).f k
          (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex d) e).inv
            ((HA.singularPair R K.1ᶜ).iCycles p z)))) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (((virtualRel T R hT).obj K).homology 0) k hk).hom x =
      relVertexClass T R hT ∅ K p (by rw [empty_shift,e,hk])
        (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) p
          ((HA.singularPair R K.1ᶜ).homologyπ p z)) := by
  cases hk
  let D := twistedChains T R ∅ ∅ K
  let g := inv (supportEval T hr b K)
  let v := HA.vertexIncl (relDiagram T R hT K) ∅
  let a := HomologicalComplex.cyclesMap g p z
  let he : (chainIndex (chainShift T)).f p = 0 := by rw [empty_shift,e]
  obtain ⟨t,ht,hπ⟩ := extend_cycle_rep D (chainShift T) p he a
  let c := HomologicalComplex.cyclesMap v 0 t
  have h : ((supportAt T hT hr b d (empty_shift T)).app K).f 0
      (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex d) e).inv
        ((HA.singularPair R K.1ᶜ).iCycles p z)) = ((virtualRel T R hT).obj K).iCycles 0 c := by
    rw [supportAt_lift]
    have ha : D.iCycles p a = g.f p ((HA.singularPair R K.1ᶜ).iCycles p z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g p) z
    rw [ha] at ht
    exact ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i v 0) t).trans
      (congrArg (v.f 0).hom ht)).symm
  refine (row_value K 0 rfl x _ c h hx).trans ?_
  have hπ' : (D.extend (chainIndex (chainShift T))).homologyπ 0 t =
      (D.extendHomologyIso (chainIndex (chainShift T)) he).inv
        (HomologicalComplex.homologyMap g p ((HA.singularPair R K.1ᶜ).homologyπ p z)) :=
    hπ.trans (congrArg (D.extendHomologyIso (chainIndex (chainShift T)) he).inv.hom
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g p) z).symm)
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality v 0) t).symm.trans
    (congrArg (HomologicalComplex.homologyMap v 0).hom hπ')

end ReadVertex

section UntwistSlice
open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso slice_raw_iso slice_iso

def liftSingular (K : KSet X) :
    HA.singularPair R K.1ᶜ ⟶ sliceChains T R ∅ K :=
  inv (supportEval T hr b K) ≫ inv (sliceChainMap T R ∅ K)

variable (R) in
def asSlice (K : KSet X) :
    HA.singularPair R K.1ᶜ ⟶ HA.singularPair R (sliceSupport T ∅ K)ᶜ :=
  (zero_pair R T hr K).hom ≫ inv (sliceRawMap T R ∅ K)

theorem liftSingular_eval (K : KSet X) :
    liftSingular T hr b K ≫ evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1) =
      asSlice R T hr K := by
  let E := supportEval T hr b K
  let i := sliceChainMap T R ∅ K
  let g := sliceRawMap T R ∅ K
  let e := evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1)
  let f := evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ K) (b 1)
  have he : i ≫ f = e ≫ g :=
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.fixedMap_evalChains
      T.lab Finset.univ _ _ _ _ g (sliceRawMap_equivariant T R ∅ K) (b 1)
  have hf : E ≫ (zero_pair R T hr K).hom = f := by
    unfold E supportEval
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (inv E ≫ inv i) ≫ e = (zero_pair R T hr K).hom ≫ inv g
  rw [IsIso.eq_comp_inv, Category.assoc, Category.assoc, ← he, IsIso.inv_hom_id_assoc,
    ← hf, IsIso.inv_hom_id_assoc]

theorem liftSingular_vertex (hd : 0 ≤ d) (K : KSet X)
    (a : (HA.singularPair R K.1ᶜ).homology (sliceN T)) :
    (sliceToZero T hT K hd).inv
      (relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd)
        (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a)) =
      HomologicalComplex.homologyMap (liftSingular T hr b K) (sliceN T) a := by
  let z := HomologicalComplex.homologyMap (liftSingular T hr b K) (sliceN T) a
  have he : liftSingular T hr b K ≫ sliceChainMap T R ∅ K = inv (supportEval T hr b K) := by
    rw [liftSingular, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hz : HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) (sliceN T) z =
      HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a := by
    unfold z
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, he]
  rw [← hz]
  change (sliceToZero T hT K hd).inv ((sliceToZero T hT K hd).hom z) = z
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
  rfl

theorem liftSingular_eval_all (K : KSet X) (ω : GA.ObsLine T.lab Finset.univ R)
    (N : ℕ) (a : (HA.singularPair R K.1ᶜ).homology N) :
    HomologicalComplex.homologyMap (evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) ω) N
        (HomologicalComplex.homologyMap (liftSingular T hr b K) N a) =
      b.symm ω • HomologicalComplex.homologyMap (asSlice R T hr K) N a := by
  let z := HomologicalComplex.homologyMap (liftSingular T hr b K) N a
  have h := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_smul
    R T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1) (b.symm ω) N z
  have he : b.symm ω • b 1 = ω := by rw [← map_smul, smul_eq_mul,mul_one,b.apply_symm_apply]
  rw [he] at h
  refine h.trans (congrArg (b.symm ω • ·) ?_)
  have heq := congrArg (fun g => HomologicalComplex.homologyMap g N) (liftSingular_eval T hr b K)
  dsimp only at heq
  rw [HomologicalComplex.homologyMap_comp] at heq
  exact ConcreteCategory.congr_hom heq a

theorem singular_frame (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (a : (HA.singularPair R K.1ᶜ).homology (sliceN T))
    (w : GA.ObsLine T.lab ∅ R) (v : GA.ObsLine T.lab (Finset.univ \ ∅) R) :
    let z := relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a)
    b.symm (obsCross T R u ∅ w v) • HomologicalComplex.homologyMap
        (asSlice R T hr K ≫ toPoint (sliceSupport T ∅ K) (y, 0)
          (slice_point_mem T ∅ K x hx y p)) (sliceN T) a =
      HA.pointCross R u.leibniz y (0 : GA.E T.lab (Finset.univ \ ∅))
        (GA.regDim T ∅) (GA.dimE T.lab (Finset.univ \ ∅))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) w) ⊗ₜ[R] v) := by
  intro z
  refine Eq.trans ?_ (slice_value T hT O u e j hj hd K x hx y p hy z w v)
  unfold z
  rw [liftSingular_vertex, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    ModuleCat.comp_apply,ModuleCat.comp_apply,liftSingular_eval_all,map_smul]


def zeroSlice : C(X, SliceSpace T ∅) :=
  (sliceBack T).comp (toContinuousMap (zero_deformation T hr))

theorem zeroSlice_mem (K : KSet X) (x : X) :
    zeroSlice T hr x ∈ sliceSupport T ∅ K ↔ x ∈ K.1 := by
  change sliceMap T ∅ (sliceBack T (zero_deformation T hr x)) ∈ VA.supp T ∅ ∅ K ↔ _
  rw [slice_back,zero_deformation_supp]

variable (R) in
theorem asSlice_pair (K : KSet X) :
    asSlice R T hr K = HA.pairMap R K.1ᶜ (sliceSupport T ∅ K)ᶜ (zeroSlice T hr)
      (fun x hx he => hx ((zeroSlice_mem T hr K x).mp he)) := by
  unfold asSlice
  rw [IsIso.comp_inv_eq]
  dsimp only [zero_pair,sliceRawMap]
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr (fun x => (slice_back T (zero_deformation T hr x)).symm)

theorem zeroSlice_point (K : KSet X) (x : X) (hx : x ∈ K.1)
    (y : T.Regular ∅) (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) :
    Set.MapsTo (zeroSlice T hr) K.1ᶜ {(y,(0 : GA.E T.lab (Finset.univ \ ∅)))}ᶜ := by
  intro a ha he
  have e : zeroSlice T hr a = (y,0) := he
  exact ha ((zeroSlice_mem T hr K a).mp
    (by rw [e]; exact slice_point_mem T ∅ K x hx y p))

variable (R) in
theorem asSlice_point (K : KSet X) (x : X) (hx : x ∈ K.1)
    (y : T.Regular ∅) (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) :
    asSlice R T hr K ≫ toPoint (sliceSupport T ∅ K) (y,0) (slice_point_mem T ∅ K x hx y p) =
      HA.pairMap R _ _ (zeroSlice T hr) (zeroSlice_point T hr K x hx y p) := by
  rw [asSlice_pair, toPoint, HA.pairMap_comp]
  rfl

end UntwistSlice
#print axioms vertex_iso
#print axioms mem_zero
#print axioms zero_deformation_supp
#print axioms fixed_eval_iso
#print axioms supportEval_iso
#print axioms supportEval_res
#print axioms inverseEval_res
#print axioms supportVertex_iso
#print axioms supportAt_lift
#print axioms empty_shift
#print axioms slice_back
#print axioms back_slice
#print axioms slice_raw_iso
#print axioms fixed_of_iso
#print axioms slice_iso
#print axioms vertex_slice_iso
#print axioms sliceN_index
#print axioms slice_value
#print axioms row_injective
#print axioms row_value
#print axioms extend_cycle_rep
#print axioms vertex_row
#print axioms liftSingular_eval
#print axioms liftSingular_vertex
#print axioms liftSingular_eval_all
#print axioms singular_frame
#print axioms zeroSlice_mem
#print axioms asSlice_pair
#print axioms zeroSlice_point
#print axioms asSlice_point
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


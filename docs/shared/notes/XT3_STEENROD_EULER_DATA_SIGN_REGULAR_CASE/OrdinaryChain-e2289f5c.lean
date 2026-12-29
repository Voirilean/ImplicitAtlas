import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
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

open ImplicitAtlas.Full.VA.Offset in
theorem offset_post (m : ℤ) {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) :
    Offset.map d m (𝟙 C) ≫ (HA.regradeFunctor R m).map f = Offset.map d m f := by
  apply HomologicalComplex.Hom.ext
  funext q
  change component d m (𝟙 C) q ≫ (HomologicalComplex.extendMap f (chainIndex m)).f q =
    component d m f q
  by_cases h : q ≤ m
  · unfold component
    rw [dif_pos h, dif_pos h, HomologicalComplex.extendMap_f f (chainIndex m) (targetEq m h)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.id_f, Category.id_comp]
  · exact (HA.regrade_isZero_of_lt R m q D (by omega)).eq_of_tgt _ _

/-- Unshift the singular cycle before pushing it. -/
def unshift (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    ((HA.regradeFunctor R (d+m)).obj C).homology d →ₗ[R] C.homology m :=
  ((translateHomologyIso _ d).inv ≫
    HomologicalComplex.homologyMap (Offset.map d m (𝟙 C)) 0 ≫
    (C.extendHomologyIso (chainIndex m) (show (chainIndex (m : ℤ)).f m = 0 from
      sub_self _)).hom).hom

variable (R) in
def evaluated [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (v₀ : GA.ObsLine T.lab Finset.univ R) :
    twistedChains T R ∅ ∅ (fullSupport X) ⟶ HA.singularPair R (fullSupport X).1ᶜ :=
  evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ (fullSupport X)) v₀ ≫
    (zero_pair R T hr (fullSupport X)).inv

theorem evaluated_iso [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) :
    IsIso (evaluated R T hr (b 1)) := by
  haveI := fixed_eval_iso T.lab _ (deformChainAct T R ∅ ∅ (fullSupport X))
    (deformChainAct_one T R ∅ ∅ (fullSupport X)) b
  change IsIso (fixedEval R T.lab Finset.univ _
    (deformChainAct T R ∅ ∅ (fullSupport X)) (b 1) ≫ (zero_pair R T hr (fullSupport X)).inv)
  infer_instance

open ImplicitAtlas.Full.VA.Offset in
theorem offset_iso (d m : ℤ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    IsIso (Offset.map d m (𝟙 C)) := by
  haveI : ∀ q, IsIso ((Offset.map d m (𝟙 C)).f q) := by
    intro q
    change IsIso (component d m (𝟙 C) q)
    by_cases h : q ≤ m
    · rw [component, dif_pos h, HomologicalComplex.id_f]
      infer_instance
    · have hs := HA.regrade_isZero_of_lt R (d+m) (d+q) C (by omega)
      have ht := HA.regrade_isZero_of_lt R m q C (by omega)
      rw [hs.eq_of_src (component d m (𝟙 C) q) (hs.iso ht).hom]
      infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

def unshiftEquiv (d : ℤ) (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    ↥(((HA.regradeFunctor R (d+m)).obj C).homology d) ≃ₗ[R] C.homology m := by
  haveI := offset_iso d m C
  let e := (translateHomologyIso ((HA.regradeFunctor R (d+m)).obj C) d).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ 0).mapIso (asIso (Offset.map d m (𝟙 C))) ≪≫
      (C.extendHomologyIso (chainIndex m) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _))
  exact e.toLinearEquiv

theorem unshift_equiv_apply (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ)
    (x : ((HA.regradeFunctor R (d+m)).obj C).homology d) :
    unshiftEquiv d m C x = unshift (d := d) m C x := rfl

/-- The empty-atlas form of the duality map used in Lemma 5.2.6.
Choose a generator of the obstruction orientation line to express H₀. -/
def ordinary [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) :
    HA.compactCechH G d ≃ₗ[R]
      (HA.singularPair R (fullSupport X).1ᶜ).homology (GA.dimE T.lab Finset.univ) := by
  haveI := vertex_iso T hT (fullSupport X)
  haveI := evaluated_iso T hr b
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let V := (HomologicalComplex.homologyFunctor _ _ d).mapIso (asIso f)
  let E := (HomologicalComplex.homologyFunctor _ _ (GA.dimE T.lab Finset.univ)).mapIso
    (asIso (evaluated R T hr (b 1)))
  exact q.symm.trans (V.toLinearEquiv.symm.trans
    ((unshiftEquiv d _ (twistedChains T R ∅ ∅ (fullSupport X))).trans E.toLinearEquiv))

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

section RegradingCycle
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.XP.CechAlpha (iCycles_liftSub liftSub hcl)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
variable {R : Type} [CommRing R]
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℕ) (d : ℤ)

theorem degreeCast {j k l : ℤ} (e : (chainIndex l).f m = j)
    (e' : (chainIndex l).f m = k) (h : j = k) :
    ((C.extend (chainIndex l)).XIsoOfEq h).inv ≫ (C.extendXIso (chainIndex l) e).hom =
      (C.extendXIso (chainIndex l) e').hom := by
  cases h
  exact Category.id_comp (C.extendXIso (chainIndex l) e).hom

theorem offset_strip (n : ℕ) (hn : n = m)
    (e : (chainIndex (d+m)).f n = d+0) (e' : (chainIndex (m : ℤ)).f n = 0) :
    (C.extendXIso (chainIndex (d+m)) e).hom ≫ HomologicalComplex.Hom.f (𝟙 C) n ≫
      (C.extendXIso (chainIndex (m : ℤ)) e').inv =
    (C.extendXIso (chainIndex (d+m)) (show (chainIndex (d+m)).f m = d+0 by
        subst n; exact e)).hom ≫
      (C.extendXIso (chainIndex (m : ℤ)) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _)).inv := by
  subst n
  rw [HomologicalComplex.id_f, Category.id_comp]

theorem offset_zero :
    (((HA.regradeFunctor R (d+m)).obj C).XIsoOfEq (add_zero d)).inv ≫
      (Offset.map d (m : ℤ) (𝟙 C)).f 0 ≫
      (C.extendXIso (chainIndex (m : ℤ)) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _)).hom =
      (C.extendXIso (chainIndex (d+m))
        (show (chainIndex (d+m)).f m = d from add_sub_cancel_right d (m : ℤ))).hom := by
  have h : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  change _ ≫ Offset.component d (m : ℤ) (𝟙 C) 0 ≫ _ = _
  unfold Offset.component
  rw [dif_pos h, offset_strip C m d ((m : ℤ) - 0).toNat (by simp), Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact degreeCast C m _ _ (add_zero d)

theorem cast_d (K : CochainComplex (ModuleCat.{0} R) ℤ) {i j k : ℤ} (h : i = j) :
    (K.XIsoOfEq h).inv ≫ K.d i k = K.d j k := by
  subst j
  simp

theorem regrade_class (a : ((HA.regradeFunctor R (d+m)).obj C).cycles d)
    (b : C.cycles m)
    (h : (C.extendXIso (chainIndex (d+m))
        (show (chainIndex (d+m)).f m = d from add_sub_cancel_right d (m : ℤ))).hom
      (((HA.regradeFunctor R (d+m)).obj C).iCycles d a) = C.iCycles m b) :
    unshift (d := d) m C (((HA.regradeFunctor R (d+m)).obj C).homologyπ d a) =
      C.homologyπ m b := by
  let K := (HA.regradeFunctor R (d+m)).obj C
  let E := Offset.translate d K
  let f := Offset.map d (m : ℤ) (𝟙 C)
  let x := (K.XIsoOfEq (add_zero d)).inv (K.iCycles d a)
  have h0 : E.d 0 1 x = 0 := by
    change K.d (d+0) (d+1) x = 0
    unfold x
    rw [← ModuleCat.comp_apply]

    rw [cast_d, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  let z := liftSub E 0 ⟨x,h0⟩
  have hz : E.iCycles 0 z = x := iCycles_liftSub E 0 ⟨x,h0⟩
  have ht : (translateHomologyIso K d).inv (K.homologyπ d a) = E.homologyπ 0 z := by
    have he := translateHomologyIso_cycle K d z a (by
      change _ = (K.XIsoOfEq (add_zero d)).hom (E.iCycles 0 z)
      rw [hz]
      unfold x
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl)
    rw [← he, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  let e : (chainIndex (m : ℤ)).f m = 0 := sub_self _
  let t := (HomologicalComplex.cyclesMap f 0).hom z
  have hb : (C.extendCyclesIso (chainIndex m) e).hom t = b := by
    apply (ModuleCat.mono_iff_injective (C.iCycles m)).mp inferInstance
    rw [← ModuleCat.comp_apply, HomologicalComplex.extendCyclesIso_hom_iCycles, ModuleCat.comp_apply]
    have he : (C.extend (chainIndex m)).iCycles 0 t = f.f 0 x :=
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 0) z).trans (congrArg (f.f 0).hom hz)
    rw [he]
    exact (ConcreteCategory.congr_hom (offset_zero C m d) (K.iCycles d a)).trans h
  have hm := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f 0) z
  have hh := ConcreteCategory.congr_hom (C.homologyπ_extendHomologyIso_hom (chainIndex m) e) t
  change (C.extendHomologyIso (chainIndex m) e).hom
    (HomologicalComplex.homologyMap f 0 ((translateHomologyIso K d).inv (K.homologyπ d a))) = _
  rw [ht]
  exact (congrArg (C.extendHomologyIso (chainIndex m) e).hom.hom hm).trans
    (hh.trans (congrArg (C.homologyπ m).hom hb))

end RegradingCycle


section BasisCycle
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

variable (R) in
def from_origin [IsEmpty κ] (x : X) :
    vectorPair R T.lab Finset.univ ⟶ HA.singularPair R (fullSupport X).1ᶜ :=
  HA.pairMap R _ _ (ContinuousMap.const _ x)
    (fun {v} hv => False.elim (hv (Subsingleton.elim v 0)))

theorem vector_chain_single (x : (vectorPair R T.lab Finset.univ).X 0) :
    ∃ c : R, x = c • ((HA.singularPairProj R {(0 : GA.E T.lab Finset.univ)}ᶜ).f 0).hom
      (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : GA.E T.lab Finset.univ))
        (1 : R) : HA.singularChain R _ 0) := by
  let E := GA.E T.lab Finset.univ
  let a := ((HA.singularPairProj R {(0 : E)}ᶜ).f 0)
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective a).mp inferInstance x
  change (C(HA.stdSimplex 0, E) →₀ R) at y
  let t := ContinuousMap.const (HA.stdSimplex 0) (0 : E)
  refine ⟨y t, ?_⟩
  rw [← map_smul]
  refine hy.symm.trans (congrArg a.hom ?_)
  change y = y t • Finsupp.single t 1
  apply Finsupp.ext
  intro u
  have e : u = t := ContinuousMap.ext (fun _ => Subsingleton.elim _ _)
  rw [e,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

theorem vector_point_coeff (x : X)
    (u : C(HA.stdSimplex 0, X)) (hu : ∀ a, u a = x)
    (v : (vectorPair R T.lab Finset.univ).homology 0) :
    ∃ (c : R) (z : (HA.singularPair R (fullSupport X).1ᶜ).cycles 0),
      (HA.singularPair R (fullSupport X).1ᶜ).iCycles 0 z =
        c • ((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
          (Finsupp.single u 1 : HA.singularChain R X 0) ∧
      (HA.singularPair R (fullSupport X).1ᶜ).homologyπ 0 z =
        (HomologicalComplex.homologyMap (from_origin R T x) 0).hom v := by
  let D := vectorPair R T.lab Finset.univ
  obtain ⟨w, rfl⟩ := exists_rep R D 0 v
  obtain ⟨c,hc⟩ := vector_chain_single T ((D.iCycles 0).hom w)
  let t := ContinuousMap.const (HA.stdSimplex 0) (0 : GA.E T.lab Finset.univ)
  let g := ContinuousMap.const (GA.E T.lab Finset.univ) x
  let h : Set.MapsTo g {(0 : GA.E T.lab Finset.univ)}ᶜ (fullSupport X).1ᶜ :=
    fun {a} ha => False.elim (ha (Subsingleton.elim _ _))
  refine ⟨c,(HomologicalComplex.cyclesMap (from_origin R T x) 0).hom w,?_,by rw [map_class]⟩
  rw [map_cycle, hc, map_smul]
  apply congrArg (c • ·)
  have e : g.comp t = u := ContinuousMap.ext (fun a => (hu a).symm)
  have eq := ConcreteCategory.congr_hom
    (congrArg (fun m => m.f 0) (HA.pairMap_proj R _ _ g h))
    (Finsupp.single t 1 : HA.singularChain R _ 0)
  have eq' : (((HA.singularFunctor R).map (X := TopCat.of (GA.E T.lab Finset.univ))
      (Y := TopCat.of X) g).f 0).hom (Finsupp.single t 1 : HA.singularChain R _ 0) =
      (Finsupp.single u 1 : HA.singularChain R X 0) := by
    rw [← e]
    unfold HA.singularFunctor
    show Finsupp.lmapDomain R R _ (Finsupp.single t 1) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  exact eq.trans (congrArg (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom) eq')

end BasisCycle

section SupportPoint
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.XP.CechAlpha (hcl iCycles_liftSub liftSub)
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

/-- Compact Čech class of the singular point generator via the comparison q. -/
def dualPoint (x : X) : HA.compactCechH G d :=
  (ordinary T hT hr q b).symm
    ((HomologicalComplex.homologyMap (from_origin R T x) (GA.dimE T.lab Finset.univ)).hom (b 1))

theorem ordinary_vertex (z : ((partialRel T R ∅ ∅).obj (fullSupport X)).homology d) :
    ordinary T hT hr q b
        (q ((HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅) d).hom z)) =
      (HomologicalComplex.homologyMap (supportEval T hr b (fullSupport X))
          (GA.dimE T.lab Finset.univ)).hom
        (unshift (d := d) _ (twistedChains T R ∅ ∅ (fullSupport X)) z) := by
  haveI := vertex_iso T hT (fullSupport X)
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let V := (HomologicalComplex.homologyFunctor _ _ d).mapIso (asIso f)
  let E := (HomologicalComplex.homologyFunctor _ _ (GA.dimE T.lab Finset.univ)).mapIso
    (asIso (supportEval T hr b (fullSupport X)))
  let U := unshiftEquiv d (GA.dimE T.lab Finset.univ) (twistedChains T R ∅ ∅ (fullSupport X))
  change E.toLinearEquiv (U (V.toLinearEquiv.symm (q.symm (q (V.toLinearEquiv z))))) = E.toLinearEquiv (U z)
  rw [q.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem ordinary_chain
    (a : LinearMap.ker (((virtualRel T R hT).obj (fullSupport X)).d d (d+1)).hom)
    (z : (HA.singularPair R (fullSupport X).1ᶜ).cycles (GA.dimE T.lab Finset.univ))
    (ha : a.val = (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅).f d
        (((twistedChains T R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift T))
            (show (chainIndex (chainShift T)).f (GA.dimE T.lab Finset.univ) = d from
              add_sub_cancel_right d _)).inv
          ((inv (supportEval T hr b (fullSupport X))).f (GA.dimE T.lab Finset.univ)
            ((HA.singularPair R (fullSupport X).1ᶜ).iCycles (GA.dimE T.lab Finset.univ) z)))) :
    ordinary T hT hr q b (q (hcl _ d a)) =
      (HA.singularPair R (fullSupport X).1ᶜ).homologyπ (GA.dimE T.lab Finset.univ) z := by
  let D := twistedChains T R ∅ ∅ (fullSupport X)
  let K := (HA.regradeFunctor R (chainShift T)).obj D
  let N := GA.dimE T.lab Finset.univ
  let ev := supportEval T hr b (fullSupport X)
  let i := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let e : (chainIndex (chainShift T)).f N = d := add_sub_cancel_right d _
  let t := HomologicalComplex.cyclesMap (inv ev) N z
  let v := (D.extendCyclesIso (chainIndex (chainShift T)) e).inv t
  have hu : (D.extendXIso (chainIndex (chainShift T)) e).hom (K.iCycles d v) = D.iCycles N t := by
    have h := ConcreteCategory.congr_hom (D.extendCyclesIso_hom_iCycles (chainIndex (chainShift T)) e) v
    have hv : (D.extendCyclesIso (chainIndex (chainShift T)) e).hom v = t := by
      unfold v
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl
    exact h.symm.trans (congrArg (D.iCycles N).hom hv)
  have hav : K.iCycles d v = (D.extendXIso (chainIndex (chainShift T)) e).inv
      ((inv ev).f N ((HA.singularPair R (fullSupport X).1ᶜ).iCycles N z)) := by
    have ht : D.iCycles N t = (inv ev).f N ((HA.singularPair R (fullSupport X).1ᶜ).iCycles N z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (inv ev) N) z
    rw [← ht, ← hu, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  have hv : liftSub _ d a = HomologicalComplex.cyclesMap i d v := by
    apply ImplicitAtlas.Full.XP.CechAlpha.iCycles_inj
    rw [iCycles_liftSub,ha]
    exact ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i i d) v).trans
      (congrArg (i.f d).hom hav)).symm
  have hac : hcl _ d a = (HomologicalComplex.homologyMap i d).hom (K.homologyπ d v) :=
    (congrArg (((virtualRel T R hT).obj (fullSupport X)).homologyπ d).hom hv).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality i d) v).symm
  rw [hac,ordinary_vertex, regrade_class D N d v t hu]
  have ht := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (inv ev) N) z
  change (HomologicalComplex.homologyMap ev N).hom (D.homologyπ N t) = _
  have ht' : (HomologicalComplex.homologyMap (inv ev) N).hom
      ((HA.singularPair R (fullSupport X).1ᶜ).homologyπ N z) = D.homologyπ N t := ht
  rw [← ht', ← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id,
    HomologicalComplex.homologyMap_id]
  rfl


theorem point_basis (x : X) (u : C(HA.stdSimplex 0,X)) (hu : ∀ a, u a = x)
    (m : ℕ) (hm : m = 0) (e : (chainIndex d).f m = d)
    (v : (vectorPair R T.lab Finset.univ).homology m) :
    let D := HA.singularPair R (fullSupport X).1ᶜ
    ∃ (c : R) (z : D.cycles m),
      c • (D.extendXIso (chainIndex d) (show (chainIndex d).f 0 = d by
        change d-((0:ℕ):ℤ) = d; simp)).inv
          (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
            (Finsupp.single u 1 : HA.singularChain R X 0)) =
        (D.extendXIso (chainIndex d) e).inv (D.iCycles m z) ∧
      D.homologyπ m z = (HomologicalComplex.homologyMap (from_origin R T x) m).hom v := by
  subst m
  intro D
  obtain ⟨c,z,hz,hv⟩ := vector_point_coeff T x u hu v
  refine ⟨c,z,?_,hv⟩
  rw [hz,map_smul]

theorem dual_of_chain (x : X) (u : C(HA.stdSimplex 0,X)) (hu : ∀ a, u a = x)
    (a : LinearMap.ker (((virtualRel T R hT).obj (fullSupport X)).d d (d+1)).hom)
    (ha : a.val = ((supportAt T hT hr b d (empty_shift T)).app (fullSupport X)).f d
      (((HA.singularPair R (fullSupport X).1ᶜ).extendXIso (chainIndex d)
          (show (chainIndex d).f 0 = d by change d-((0:ℕ):ℤ) = d; simp)).inv
        (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
          (Finsupp.single u 1 : HA.singularChain R X 0)))) :
    ∃ c : R, dualPoint T hT hr q b x = q (hcl _ d (c • a)) := by
  let m := GA.dimE T.lab Finset.univ
  have hm : m = 0 := by
    simp [m,GA.dimE,show (Finset.univ : Finset κ) = ∅ from Subsingleton.elim _ _]
  have e : (chainIndex d).f m = d := by change d-(m:ℤ) = d; rw [hm]; simp
  obtain ⟨c,z,hz,hv⟩ := point_basis T x u hu m hm e (b 1)
  refine ⟨c,?_⟩
  apply (ordinary T hT hr q b).injective
  rw [dualPoint, LinearEquiv.apply_symm_apply]
  refine hv.symm.trans (ordinary_chain T hT hr q b (c • a) z ?_).symm
  change c • a.val = _
  rw [ha,← map_smul,hz]
  exact supportAt_lift T hT hr b d (empty_shift T) (fullSupport X) m d e _
end SupportPoint
#print axioms vertex_iso
#print axioms mem_zero
#print axioms zero_deformation_supp
#print axioms fixed_eval_iso
#print axioms offset_post
#print axioms evaluated_iso
#print axioms offset_iso
#print axioms unshift_equiv_apply
#print axioms supportEval_iso
#print axioms supportEval_res
#print axioms inverseEval_res
#print axioms supportVertex_iso
#print axioms supportAt_lift
#print axioms empty_shift
#print axioms degreeCast
#print axioms offset_strip
#print axioms offset_zero
#print axioms cast_d
#print axioms regrade_class
#print axioms vector_chain_single
#print axioms vector_point_coeff
#print axioms ordinary_vertex
#print axioms ordinary_chain
#print axioms point_basis
#print axioms dual_of_chain
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


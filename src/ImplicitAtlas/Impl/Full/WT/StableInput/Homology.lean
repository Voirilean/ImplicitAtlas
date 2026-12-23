import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# WT01: comparison of integral second homology

The class `β` of the Gromov–Witten input lives in the homology of the singular chain functor of
HA06, while the first Chern pairing of GW01 is defined on the explicit singular chains of AN.
This file constructs the natural map between them, induced by the identification of the two
models of the standard simplex.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped NNReal

noncomputable section

namespace ImplicitAtlas.Full.WT

open AN.SingHom

variable (X : TopCat.{0})

/-- The standard simplex of AN mapped to the topological simplex of the singular set. -/
def simplexMap (n : ℕ) : C(stdSimplex ℝ (Fin (n + 1)), SimplexCategory.toTopObj (SimplexCategory.mk n)) where
  toFun x := ⟨fun i => ⟨x.1 i, x.2.1 i⟩, by
    change ∑ i : Fin (n + 1), (⟨x.1 i, x.2.1 i⟩ : ℝ≥0) = 1
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    exact x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _

theorem toTopMap_simplexMap (n : ℕ) (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))) :
    SimplexCategory.toTopMap (SimplexCategory.δ i) (simplexMap n x) =
      simplexMap (n + 1) (faceMap n i x) := by
  apply Subtype.ext
  funext k
  have h1 : (SimplexCategory.toTopMap (SimplexCategory.δ i) (simplexMap n x)).1 k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => Fin.succAbove i j = k),
        (⟨x.1 j, x.2.1 j⟩ : ℝ≥0) := by
    unfold SimplexCategory.toTopMap
    dsimp only
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  refine h1.trans (NNReal.coe_injective ?_)
  change ((∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => Fin.succAbove i j = k),
      (⟨x.1 j, x.2.1 j⟩ : ℝ≥0) : ℝ≥0) : ℝ) =
    Fin.insertNth (α := fun _ => ℝ) i 0 x.1 k
  induction k using Fin.succAboveCases i with
  | x =>
    rw [Fin.insertNth_apply_same, Finset.filter_false_of_mem, Finset.sum_empty, NNReal.coe_zero]
    exact fun j _ => Fin.succAbove_ne i j
  | p l =>
    have h : Finset.univ.filter (fun j : Fin (n + 1) => Fin.succAbove i j = Fin.succAbove i l) =
        {l} := by
      ext j
      simp [Fin.succAbove_right_inj]
    rw [h, Finset.sum_singleton, Fin.insertNth_apply_succAbove]
    rfl

/-- The singular chains of the HA06 functor. -/
abbrev haChains := (HA.singularFunctor ℤ).obj X

/-- The singular simplices underlying the chains of HA06. -/
abbrev haSimplex (n : ℕ) := (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))

/-- A simplex of the singular set as an AN simplex. -/
def anSimplex (n : ℕ) (σ : haSimplex X n) : Simplex n X :=
  ContinuousMap.comp (show C(SimplexCategory.toTopObj (SimplexCategory.mk n), X) from σ) (simplexMap n)

/-- The degreewise map of chains. -/
def chainMap (n : ℕ) : (haChains X).X n →ₗ[ℤ] Chain n X :=
  show (haSimplex X n →₀ ℤ) →ₗ[ℤ] (Simplex n X →₀ ℤ) from
    Finsupp.lmapDomain ℤ ℤ (anSimplex X n)

theorem chainMap_single (n : ℕ) (σ : haSimplex X n) (a : ℤ) :
    chainMap X n (Finsupp.single σ a) = Finsupp.single (anSimplex X n σ) a :=
  Finsupp.mapDomain_single

theorem anSimplex_face (n : ℕ) (i : Fin (n + 2)) (σ : haSimplex X (n + 1)) :
    anSimplex X n ((TopCat.toSSet.obj X).δ i σ) = (anSimplex X (n + 1) σ).comp (faceMap n i) := by
  refine ContinuousMap.ext fun x => ?_
  change (show C(SimplexCategory.toTopObj (SimplexCategory.mk (n + 1)), X) from σ)
      (SimplexCategory.toTopMap (SimplexCategory.δ i) (simplexMap n x)) = _
  rw [toTopMap_simplexMap]
  rfl

theorem haD_single (n : ℕ) (σ : haSimplex X (n + 1)) (a : ℤ) :
    ((haChains X).d (n + 1) n).hom (Finsupp.single σ a) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        (Finsupp.single ((TopCat.toSSet.obj X).δ i σ) a : haSimplex X n →₀ ℤ) := by
  have h := AlternatingFaceMapComplex.obj_d_eq
    (((SimplicialObject.whiskering _ _).obj (ModuleCat.free ℤ)).obj (TopCat.toSSet.obj X)) n
  change ((AlternatingFaceMapComplex.obj
    (((SimplicialObject.whiskering _ _).obj (ModuleCat.free ℤ)).obj
      (TopCat.toSSet.obj X))).d (n + 1) n).hom (Finsupp.single σ a) = _
  rw [h, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1 : ℤ) ^ (i : ℕ) • (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.obj X).δ i)
      (Finsupp.single σ a)) = _
  congr 1
  exact Finsupp.mapDomain_single

theorem boundary_chainMap (n : ℕ) (c : (haChains X).X (n + 1)) :
    boundaryPos n (chainMap X (n + 1) c) = chainMap X n (((haChains X).d (n + 1) n).hom c) := by
  have key : (boundaryPos n).comp (chainMap X (n + 1)) =
      (chainMap X n).comp ((haChains X).d (n + 1) n).hom := by
    change (boundaryPos n).comp (show (haSimplex X (n+1) →₀ ℤ) →ₗ[ℤ] Chain (n+1) X from
        chainMap X (n + 1)) = (chainMap X n).comp ((haChains X).d (n + 1) n).hom
    refine Finsupp.lhom_ext fun σ a => ?_
    change boundaryPos n (chainMap X (n + 1) (Finsupp.single σ a)) =
      chainMap X n (((haChains X).d (n + 1) n).hom (Finsupp.single σ a))
    rw [chainMap_single, boundaryPos_single, haD_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, chainMap_single, anSimplex_face, Finsupp.smul_single, smul_eq_mul]
  exact LinearMap.congr_fun key c

/-- A cycle of the HA06 complex gives a cycle of AN. -/
theorem chainMap_cycle (z : (haChains X).cycles 2) :
    chainMap X 2 (((haChains X).iCycles 2).hom z) ∈ relCycles (∅ : Set X) 2 := by
  have h : ((haChains X).d 2 1).hom (((haChains X).iCycles 2).hom z) = 0 := by
    change (((haChains X).iCycles 2) ≫ (haChains X).d 2 1).hom z = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  have e := boundary_chainMap X 1 (((haChains X).iCycles 2).hom z)
  rw [h, map_zero] at e
  change boundary 2 (chainMap X 2 (((haChains X).iCycles 2).hom z)) ∈ relChains (∅ : Set X) 1
  change boundaryPos 1 (chainMap X 2 (((haChains X).iCycles 2).hom z)) ∈ relChains (∅ : Set X) 1
  rw [e]
  exact Submodule.zero_mem _

/-- The class in AN homology of a cycle of the HA06 complex. -/
def cycleClassAdd : (haChains X).cycles 2 →+ AN.SingHom.Homology 2 X :=
  AddMonoidHom.mk' (fun z => relClass _ (chainMap_cycle X z)) fun x y => by
    change relClass _ _ = relClass _ _ + relClass _ _
    unfold relClass
    rw [← Submodule.Quotient.mk_add]
    congr 1
    refine Subtype.ext ?_
    change chainMap X 2 (((haChains X).iCycles 2).hom (x + y)) =
      chainMap X 2 (((haChains X).iCycles 2).hom x) +
        chainMap X 2 (((haChains X).iCycles 2).hom y)
    rw [map_add, map_add]

/-- `cycleClassAdd` as a linear map for the module structure carried by the cycles object. -/
def cycleClassLinear :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) ((haChains X).cycles 2) (AN.SingHom.Homology 2 X) _ _
      ((haChains X).cycles 2).isModule (instModuleIntRelHomology 2 (∅ : Set X)) :=
  letI := ((haChains X).cycles 2).isModule
  { toFun := cycleClassAdd X
    map_add' := fun x y => map_add (cycleClassAdd X) x y
    map_smul' := fun r x => by
      refine (congrArg (cycleClassAdd X)
        (int_smul_eq_zsmul ((haChains X).cycles 2).isModule r x)).trans ?_
      refine (map_zsmul (cycleClassAdd X) r x).trans ?_
      exact (int_smul_eq_zsmul (instModuleIntRelHomology 2 (∅ : Set X)) r _).symm }

/-- `cycleClassAdd` as a morphism of modules. -/
def cycleClass : (haChains X).cycles 2 ⟶ ModuleCat.of ℤ (AN.SingHom.Homology 2 X) :=
  @ModuleCat.ofHom ℤ _ ((haChains X).cycles 2) (AN.SingHom.Homology 2 X) _
    ((haChains X).cycles 2).isModule _ (instModuleIntRelHomology 2 (∅ : Set X))
    (cycleClassLinear X)

theorem cycleClass_apply (z : (haChains X).cycles 2) :
    (cycleClass X).hom z = cycleClassAdd X z := rfl

theorem toCycles_cycleClass : (haChains X).toCycles 3 2 ≫ cycleClass X = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
  change (cycleClass X).hom (((haChains X).toCycles 3 2).hom w) = 0
  rw [cycleClass_apply]
  have h : ((haChains X).iCycles 2).hom (((haChains X).toCycles 3 2).hom w) =
      ((haChains X).d 3 2).hom w := by
    change (((haChains X).toCycles 3 2) ≫ (haChains X).iCycles 2).hom w = _
    rw [HomologicalComplex.toCycles_i]
  change relClass _ (chainMap_cycle X _) = 0
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  change chainMap X 2 (((haChains X).iCycles 2).hom (((haChains X).toCycles 3 2).hom w)) ∈
    relBoundaries (∅ : Set X) 2
  rw [h, ← boundary_chainMap]
  exact Submodule.mem_sup_left ⟨chainMap X 3 w, rfl⟩

/-- **The comparison map** from the second homology of the HA06 singular chains to the integral
singular homology of AN. -/
def comparisonHom : (haChains X).homology 2 ⟶ ModuleCat.of ℤ (AN.SingHom.Homology 2 X) :=
  ((haChains X).homologyIsCokernel 3 2 (by simp)).desc
    (CokernelCofork.ofπ (f := (haChains X).toCycles 3 2)
      (cycleClass X) (toCycles_cycleClass X))

/-- The comparison map on elements. -/
def toSingHom (β : (haChains X).homology 2) : AN.SingHom.Homology 2 X :=
  (comparisonHom X).hom β

theorem homologyπ_comparisonHom :
    (haChains X).homologyπ 2 ≫ comparisonHom X = cycleClass X :=
  ((haChains X).homologyIsCokernel 3 2 (by simp)).fac
    (CokernelCofork.ofπ (f := (haChains X).toCycles 3 2)
      (cycleClass X) (toCycles_cycleClass X)) WalkingParallelPair.one

/-- On the class of a cycle the comparison is the class of the image chain. -/
theorem toSingHom_homologyπ (z : (haChains X).cycles 2) :
    toSingHom X (((haChains X).homologyπ 2).hom z) = cycleClassAdd X z := by
  change ((haChains X).homologyπ 2 ≫ comparisonHom X).hom z = _
  rw [homologyπ_comparisonHom, cycleClass_apply]

end ImplicitAtlas.Full.WT

end

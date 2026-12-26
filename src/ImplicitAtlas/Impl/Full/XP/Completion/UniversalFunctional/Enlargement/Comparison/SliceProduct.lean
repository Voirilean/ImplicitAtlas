import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Specs.Full.VA.VirtualExtension
import ImplicitAtlas.Impl.Full.HA.PointCrossAssoc.Basic
import ImplicitAtlas.Impl.Full.VA.ExteriorDeformationProduct.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification.Restrict

/-!
Pardon, arXiv:1309.2370v6, (5.1.2)–(5.1.3) with (4.2.13).

On a vertex `(I, I)` the enlargement sends a slice class `c` of the subatlas to the slice class
`c' = c × [fundamental class of the new obstruction coordinates]` of the full atlas, and the
local pairing formula for `c` implies the same formula for `c'`.

At the chain level `c'` is the lattice-path product `DeformationProduct.productMap` for the map
of slices `((y, v), ν) ↦ (y, v ⊕ ν)`; naturality of that product identifies its image with
`adjoinRel` of the image of `c`. The local formula is associativity of the point cross product.
-/

open CategoryTheory TopologicalSpace Set
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.NormalProduct
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh
open scoped Classical

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Generic facts -/

section Generic
variable (R : Type) [CommRing R]

theorem pointCross_heq' (l : HA.RelativeShuffleLeibniz R) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] {x x' : U} {y y' : V} (hx : x = x') (hy : y = y') {p p' q q' : ℕ}
    (hp : p = p') (hq : q = q') {a : HA.pointH R x p} {a' : HA.pointH R x' p'}
    (ha : HEq a a') {b : HA.pointH R y q} {b' : HA.pointH R y' q'} (hb : HEq b b') :
    HEq (HA.pointCross R l x y p q (a ⊗ₜ[R] b))
      (HA.pointCross R l x' y' p' q' (a' ⊗ₜ[R] b')) := by
  subst hx hy hp hq
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  rfl

theorem degCast_heq' {Y : Type} [TopologicalSpace Y] (y : Y) {r s : ℕ} (h : r = s)
    (a : HA.pointH R y r) : HEq (degCast R y h a) a := by
  subst h
  rfl

theorem relCast_heq_pointH {Y : Type} [TopologicalSpace Y] (y : Y) {r s : ℕ} (h : r = s)
    (a : HA.pointH R y r) : HEq (HA.relCast R (congrArg (HA.pointH R y) h) a) a := by
  subst h
  rfl

theorem π_map {κ : Type} {c : ComplexShape κ} {P Q : HomologicalComplex (ModuleCat.{0} R) c}
    (f : P ⟶ Q) (i : κ) (z : P.cycles i) :
    (HomologicalComplex.homologyMap f i).hom ((P.homologyπ i).hom z) =
      (Q.homologyπ i).hom ((HomologicalComplex.cyclesMap f i).hom z) :=
  congrArg (fun m => m.hom z) (HomologicalComplex.homologyπ_naturality f i)

theorem i_map {κ : Type} {c : ComplexShape κ} {P Q : HomologicalComplex (ModuleCat.{0} R) c}
    (f : P ⟶ Q) (i : κ) (z : P.cycles i) :
    (Q.iCycles i).hom ((HomologicalComplex.cyclesMap f i).hom z) =
      (f.f i).hom ((P.iCycles i).hom z) :=
  congrArg (fun m => m.hom z) (HomologicalComplex.cyclesMap_i f i)

theorem i_inj {κ : Type} {c : ComplexShape κ} (P : HomologicalComplex (ModuleCat.{0} R) c)
    (i : κ) : Function.Injective (P.iCycles i).hom :=
  (ModuleCat.mono_iff_injective (P.iCycles i)).mp inferInstance

theorem line_split_right {M T : Type} [AddCommGroup M] [Module R M] [AddCommGroup T]
    [Module R T] (α : T ≃ₗ[R] R) (z : M ⊗[R] T) :
    TensorProduct.rid R M (TensorProduct.map LinearMap.id α.toLinearMap z) ⊗ₜ[R] α.symm 1 = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x t =>
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      TensorProduct.smul_tmul]
    congr 1
    apply α.injective
    rw [map_smul, α.apply_symm_apply, smul_eq_mul, mul_one]
    rfl
  | add a b ha hb => rw [map_add, map_add, TensorProduct.add_tmul, ha, hb]

theorem line_split_left {M T : Type} [AddCommGroup M] [Module R M] [AddCommGroup T]
    [Module R T] (α : T ≃ₗ[R] R) (z : T ⊗[R] M) :
    α.symm 1 ⊗ₜ[R] TensorProduct.lid R M (TensorProduct.map α.toLinearMap LinearMap.id z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t x =>
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply,
      ← TensorProduct.smul_tmul]
    congr 1
    apply α.injective
    rw [map_smul, α.apply_symm_apply, smul_eq_mul, mul_one]
    rfl
  | add a b ha hb => rw [map_add, map_add, TensorProduct.tmul_add, ha, hb]

/-- A functional on the dual of a free line: contraction recovers the tensor. -/
theorem split_dual {M T : Type} [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T]
    (α : T ≃ₗ[R] R) (z : M ⊗[R] Module.Dual R T) :
    TensorProduct.rid R M (TensorProduct.map LinearMap.id (Module.Dual.eval R T (α.symm 1)) z)
      ⊗ₜ[R] (α.toLinearMap : Module.Dual R T) = z := by
  have expand : ∀ v : T, v = α v • α.symm 1 := fun v => by
    apply α.injective
    rw [map_smul, α.apply_symm_apply, smul_eq_mul, mul_one]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x l =>
    have hl : l (α.symm 1) • (α.toLinearMap : Module.Dual R T) = l := by
      apply LinearMap.ext
      intro v
      conv_rhs => rw [expand v]
      rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
      exact mul_comm _ _
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      Module.Dual.eval_apply, TensorProduct.smul_tmul, hl]
  | add x y hx hy => rw [map_add, map_add, TensorProduct.add_tmul, hx, hy]

/-- Tensoring with a closed element of degree zero is a chain map. -/
def crossCycle (P Q : CochainComplex (ModuleCat.{0} R) ℤ) (b : Q.X 0)
    (hb : (Q.d 0 1).hom b = 0) : P ⟶ HA.tensorCx P Q where
  f i := ModuleCat.ofHom ((HA.tensorIn P Q i i 0 (add_zero i)).comp
    ((TensorProduct.mk R (P.X i) (Q.X 0)).flip b))
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [HA.tensorCx_d]
    show HA.tensorD P Q i (HA.tensorIn P Q i i 0 (add_zero i) (x ⊗ₜ[R] b)) =
      HA.tensorIn P Q (i+1) (i+1) 0 (add_zero _) (((P.d i (i+1)).hom x) ⊗ₜ[R] b)
    rw [HA.tensorD_in]
    have hb' : Q.d 0 (0+1) b = 0 := hb
    rw [hb', TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]

theorem crossCycle_f (P Q : CochainComplex (ModuleCat.{0} R) ℤ) (b : Q.X 0)
    (hb : (Q.d 0 1).hom b = 0) (i : ℤ) (x : P.X i) :
    ((crossCycle R P Q b hb).f i).hom x = HA.tensorIn P Q i i 0 (add_zero i) (x ⊗ₜ[R] b) := rfl

theorem crossCycle_natural {P P' Q : CochainComplex (ModuleCat.{0} R) ℤ} (f : P ⟶ P')
    (b : Q.X 0) (hb : (Q.d 0 1).hom b = 0) :
    f ≫ crossCycle R P' Q b hb = crossCycle R P Q b hb ≫ HA.tensorMap f (𝟙 Q) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (HA.tensorMapAux_in f (𝟙 Q) i i 0 (add_zero i) x b).symm

/-- A product of cycles pushed to a punctured space represents the pushed point product. -/
theorem class_push_cross (l : HA.RelativeShuffleLeibniz R) {U V W : Type} [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace W] (x : U) (y : V) (w : W) (f : C(U × V, W))
    (hf : Set.MapsTo f (HA.relativeShuffleSet ({x}ᶜ : Set U) ({y}ᶜ : Set V)) ({w}ᶜ : Set W))
    (hm : Set.MapsTo f {(x, y)}ᶜ {w}ᶜ) (p q M : ℕ) (hM : M = p + q)
    (a : (HA.singularPair R ({x}ᶜ : Set U)).cycles p)
    (b : (HA.singularPair R ({y}ᶜ : Set V)).cycles q)
    (c : (HA.singularPair R ({w}ᶜ : Set W)).cycles M)
    (hc : HEq (((HA.singularPair R ({w}ᶜ : Set W)).iCycles M).hom c)
      (((HA.pairMap R _ _ f hf).f (p + q)).hom
        (HA.relativeShuffle R ({x}ᶜ : Set U) ({y}ᶜ : Set V) p q
          (((HA.singularPair R ({x}ᶜ : Set U)).iCycles p).hom a)
          (((HA.singularPair R ({y}ᶜ : Set V)).iCycles q).hom b)))) :
    HEq (((HA.singularPair R ({w}ᶜ : Set W)).homologyπ M).hom c)
      (HA.pointMap R (x, y) w (p + q) f hm
        (HA.pointCross R l x y p q
          (((HA.singularPair R ({x}ᶜ : Set U)).homologyπ p).hom a ⊗ₜ[R]
            ((HA.singularPair R ({y}ᶜ : Set V)).homologyπ q).hom b))) := by
  subst hM
  refine heq_of_eq ?_
  rw [HA.pointCross_rep]
  unfold HA.pointMap
  refine Eq.trans ?_ (HA.Impl.LocalCross.homologyMap_cast R (HA.pointShuffleSet x y) rfl f hf hm
    (p + q) _).symm
  change _ = (HomologicalComplex.homologyMap (HA.pairMap R _ _ f hf) (p + q)).hom
    (((HA.singularPair R _).homologyπ (p + q)).hom
      (HA.LocalProduct.shuffleCycle R ({x}ᶜ : Set U) ({y}ᶜ : Set V) p q l a b))
  rw [π_map]
  congr 1
  apply i_inj R
  rw [i_map, HA.LocalProduct.shuffleCycle_rep]
  exact eq_of_heq hc

/-- The point product of two cycle classes, pushed to the total space of a linear splitting,
is the class of the product cycle. -/
theorem pointMap_pointCross_prod (l : HA.RelativeShuffleLeibniz R) {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)
    (x : (HA.singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (HA.singularPair R ({0}ᶜ : Set F)).cycles q)
    (hm : Set.MapsTo (ExteriorDual.prodMapC Φ) {((0 : E), (0 : F))}ᶜ {0}ᶜ) :
    HEq (HA.pointMap R ((0 : E), (0 : F)) (0 : G) (p + q) (ExteriorDual.prodMapC Φ) hm
        (HA.pointCross R l (0 : E) (0 : F) p q
          (((HA.singularPair R ({0}ᶜ : Set E)).homologyπ p).hom x ⊗ₜ[R]
            ((HA.singularPair R ({0}ᶜ : Set F)).homologyπ q).hom y)))
      (ExteriorDual.prodClass R Φ p q n h x y) := by
  subst h
  rw [ExteriorDual.prodClass_apply]
  refine (class_push_cross R l (0 : E) (0 : F) (0 : G) (ExteriorDual.prodMapC Φ)
    (ExteriorDual.prod_mapsTo Φ) hm p q (p + q) rfl x y _ (heq_of_eq ?_)).symm
  rw [ExteriorDual.prodCycle_rep]
  rfl

end Generic

/-! ## The map of slices -/

section Geometry
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I : Finset ↥S)

/-- Old normal coordinates and the new obstruction coordinates. -/
def glue (v : GA.E (A.lab.restrict S) (Finset.univ \ I))
    (ν : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) :
    GA.E A.lab (Finset.univ \ GA.upSet S I) := fun a =>
  if h : a.val ∈ S then
    v ⟨⟨a.val, h⟩, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hI =>
      (Finset.mem_sdiff.1 a.2).2 (GA.mem_upSet.2 ⟨h, hI⟩)⟩⟩
  else
    ν ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hu => h (GA.mem_upSet.1 hu).1⟩⟩

def glueC : C(GA.E (A.lab.restrict S) (Finset.univ \ I) ×
      GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
    GA.E A.lab (Finset.univ \ GA.upSet S I)) where
  toFun m := glue A S I m.1 m.2
  continuous_toFun := by
    refine continuous_pi fun a => ?_
    by_cases h : a.val ∈ S
    · simp only [glue, dif_pos h]
      exact (continuous_apply _).comp continuous_fst
    · simp only [glue, dif_neg h]
      exact (continuous_apply _).comp continuous_snd

/-- The map of slices underlying the product. -/
def joinMap : C(SliceSpace (A.restrict S g) I ×
      GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
    SliceSpace A (GA.upSet S I)) where
  toFun m := (m.1.1, glueC A S I (m.1.2, m.2))
  continuous_toFun := Continuous.prod_mk (continuous_fst.comp continuous_fst)
    ((glueC A S I).continuous.comp
      (Continuous.prod_mk (continuous_snd.comp continuous_fst) continuous_snd))

theorem compat (m : SliceSpace (A.restrict S g) I)
    (ν : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) :
    sliceMap A (GA.upSet S I) (joinMap A S g I (m, ν)) =
      extendDeformation A S g I I (Finset.Subset.refl I)
        (sliceMap (A.restrict S g) I m, ν) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    show sliceVec A (GA.upSet S I) m.1 (glue A S I m.2 ν) a =
      Adjoin.vec S A.lab (sliceVec (A.restrict S g) I m.1 m.2) ν a
    by_cases h : a.val ∈ S
    · rw [Adjoin.vec_in S A.lab _ _ a h]
      by_cases hI : (⟨a.val, h⟩ : ↥S) ∈ I
      · have hu : a.val ∈ GA.upSet S I := GA.mem_upSet.2 ⟨h, hI⟩
        unfold sliceVec
        rw [dif_pos hu, dif_pos hI]
        rfl
      · have hu : a.val ∉ GA.upSet S I := fun k => hI (by
          obtain ⟨_, hh⟩ := GA.mem_upSet.1 k
          exact hh)
        unfold sliceVec
        rw [dif_neg hu, dif_neg hI]
        exact dif_pos h
    · rw [Adjoin.vec_out S A.lab _ _ a h]
      have hu : a.val ∉ GA.upSet S I := fun k => h (GA.mem_upSet.1 k).1
      unfold sliceVec
      rw [dif_neg hu]
      exact dif_neg h
  · funext a
    show sliceTime (GA.upSet S I) a = Adjoin.times S (sliceTime I) a
    by_cases h : a ∈ S
    · rw [Adjoin.times_in S _ h]
      unfold sliceTime
      exact if_congr ⟨fun k => by
        obtain ⟨_, hh⟩ := GA.mem_upSet.1 k
        exact hh, fun k => GA.mem_upSet.2 ⟨h, k⟩⟩ rfl rfl
    · rw [Adjoin.times_out S _ h]
      unfold sliceTime
      exact if_neg fun k => h (GA.mem_upSet.1 k).1

theorem sliceMap_injective' (J : Finset ι) : Function.Injective (sliceMap A J) := by
  intro m m' h
  have h' := congrArg Subtype.val h
  have hy : m.1.val = m'.1.val := congrArg (fun z => z.2.2) h'
  have hv : sliceVec A J m.1 m.2 = sliceVec A J m'.1 m'.2 := congrArg (fun z => z.1) h'
  refine Prod.ext (Subtype.ext hy) (funext fun a => ?_)
  have ha := (Finset.mem_sdiff.1 a.2).2
  have k := congrFun hv ⟨a.val, Finset.mem_univ _⟩
  unfold sliceVec at k
  rw [dif_neg ha, dif_neg ha] at k
  exact k

theorem join_equivariant (γ : GA.Gamma A.lab Finset.univ) (m : SliceSpace (A.restrict S g) I)
    (ν : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) :
    joinMap A S g I (sliceAct (A.restrict S g) I (Adjoin.oldGroup S A.lab γ) m,
      GA.rhoMap A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
        (GA.gammaCompl A.lab (Finset.subset_univ (GA.upSet S Finset.univ)) γ) ν) =
    sliceAct A (GA.upSet S I) γ (joinMap A S g I (m, ν)) := by
  apply sliceMap_injective' A
  rw [compat, sliceMap_equivariant, sliceMap_equivariant, compat]
  exact extendDeformation_equivariant A S g I I (Finset.Subset.refl I)
    (sliceMap (A.restrict S g) I m) ν γ

theorem act_mapsTo {κ : Type} [DecidableEq κ] [Fintype κ] {d' : ℤ} (B : GA.Atlas X κ d')
    (J : Finset κ) (K : KSet X) (γ : GA.Gamma B.lab Finset.univ) :
    Set.MapsTo (sliceAct B J γ) (sliceSupport B J K)ᶜ (sliceSupport B J K)ᶜ :=
  fun m hm h => hm (by
    have h' : sliceMap B J (sliceAct B J γ m) ∈ supp B J J K := h
    rw [sliceMap_equivariant] at h'
    exact (deformAct_mem_supp_iff B J J γ K _).mp h')

theorem join_mapsTo (K : KSet X) :
    Set.MapsTo (joinMap A S g I)
      (HA.relativeShuffleSet (sliceSupport (A.restrict S g) I K)ᶜ
        ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
      (sliceSupport A (GA.upSet S I) K)ᶜ := by
  rintro ⟨m, ν⟩ hz h
  have h1 : sliceMap A (GA.upSet S I) (joinMap A S g I (m, ν)) ∈
      supp A (GA.upSet S I) (GA.upSet S I) K := h
  rw [compat, extendDeformation_supp] at h1
  rcases hz with hz | hz
  · exact hz.1 h1.1
  · exact hz.2 h1.2

theorem upI_sub : GA.upSet S I ⊆ GA.upSet S Finset.univ :=
  GA.upSet_subset (Finset.subset_univ I)

theorem glue_psiE (v : GA.E (A.lab.restrict S) (Finset.univ \ I))
    (ν : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) :
    glue A S I v ν = psiE A (upI_sub S I)
      (GA.eDown A.lab I Finset.univ v, ν) := by
  funext a
  by_cases h : a.val ∈ S
  · have hu : a.val ∈ GA.upSet S Finset.univ := GA.mem_upSet.2 ⟨h, Finset.mem_univ _⟩
    refine (dif_pos h).trans ?_
    change _ = dite (a.val ∈ GA.upSet S Finset.univ) _ _
    rw [dif_pos hu]
    rfl
  · have hu : a.val ∉ GA.upSet S Finset.univ := fun k => h (GA.mem_upSet.1 k).1
    refine (dif_neg h).trans ?_
    change _ = dite (a.val ∈ GA.upSet S Finset.univ) _ _
    rw [dif_neg hu]

theorem glue_zero : glue A S I 0 0 = 0 := by
  funext a
  unfold glue
  split <;> rfl

theorem glue_eq_zero (v : GA.E (A.lab.restrict S) (Finset.univ \ I))
    (ν : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
    (h : glue A S I v ν = 0) : v = 0 ∧ ν = 0 := by
  constructor
  · funext a
    have hS := a.val.property
    have hu : a.val.val ∉ GA.upSet S I := fun k => by
      obtain ⟨_, hh⟩ := GA.mem_upSet.1 k
      exact (Finset.mem_sdiff.1 a.2).2 hh
    have k := congrFun h ⟨a.val.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu⟩⟩
    unfold glue at k
    rw [dif_pos hS] at k
    exact k
  · funext a
    have hu := (Finset.mem_sdiff.1 a.2).2
    have hS : a.val ∉ S := fun k => hu (GA.mem_upSet.2 ⟨k, Finset.mem_univ _⟩)
    have hu' : a.val ∉ GA.upSet S I := fun k => hS (GA.mem_upSet.1 k).1
    have k := congrFun h ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu'⟩⟩
    unfold glue at k
    rw [dif_neg hS] at k
    exact k

end Geometry

/-! ## The product of chains -/

section Product
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I : Finset ↥S) (K : KSet X)

/-- The product of slice chains of the subatlas with the chains of the new coordinates. -/
def prodMap :
    HA.tensorCx
        ((HA.regradeFunctor R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
          (sliceChains (A.restrict S g) R I K))
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
        (sliceChains A R (GA.upSet S I) K) :=
  DeformationProduct.productMap R A.lab S (sliceSupport (A.restrict S g) I K)ᶜ
    (sliceAct (A.restrict S g) I) (act_mapsTo (A.restrict S g) I K)
    (sliceSupport A (GA.upSet S I) K)ᶜ (sliceAct A (GA.upSet S I))
    (act_mapsTo A (GA.upSet S I) K)
    (joinMap A S g I) (join_mapsTo A S g I K) (join_equivariant A S g I)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)

theorem prodMap_natural :
    prodMap A R S g I K ≫
        (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
          (sliceChainMap A R (GA.upSet S I) K) =
      HA.tensorMap
          ((HA.regradeFunctor R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).map
            (sliceChainMap (A.restrict S g) R I K))
          ((HA.regradeFunctor R
              (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).map
            (𝟙 (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) ≫
        adjoinRel A R S g I I (Finset.Subset.refl I) K := by
  exact DeformationProduct.productMap_natural R A.lab S
    (sliceSupport (A.restrict S g) I K)ᶜ (sliceAct (A.restrict S g) I)
    (act_mapsTo (A.restrict S g) I K) (sliceSupport A (GA.upSet S I) K)ᶜ
    (sliceAct A (GA.upSet S I)) (act_mapsTo A (GA.upSet S I) K)
    (joinMap A S g I) (join_mapsTo A S g I K) (join_equivariant A S g I)
    (supp (A.restrict S g) I I K)ᶜ (adjoinOldAct A S g I I) (adjoinOldAct_mapsTo A S g I I K)
    (supp A (GA.upSet S I) (GA.upSet S I) K)ᶜ (adjoinNewAct A S I I)
    (adjoinNewAct_mapsTo A S I I K) (extendDeformation A S g I I (Finset.Subset.refl I))
    (extendDeformation_mapsTo A S g I I (Finset.Subset.refl I) K)
    (fun γ p v => extendDeformation_equivariant A S g I I (Finset.Subset.refl I) p v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    (sliceMap (A.restrict S g) I) (fun _ hm h => hm h)
    (sliceMap A (GA.upSet S I)) (fun _ hm h => hm h)
    (fun y v => compat A S g I y v)
    (sliceChainMap (A.restrict S g) R I K) (sliceChainMap A R (GA.upSet S I) K)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem prodMap_component (p q : ℕ) (i j t : ℤ) (hij : i + j = t)
    (hi : (ImplicitAtlas.chainIndex (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).f p = i)
    (hj : (ImplicitAtlas.chainIndex
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).f q = j)
    (ht : (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).f (p + q) = t)
    (x : (sliceChains (A.restrict S g) R I K).X p)
    (y : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q) :
    fixedVal R A.lab Finset.univ (HA.singularPair R (sliceSupport A (GA.upSet S I) K)ᶜ)
        (sliceChainAct A R (GA.upSet S I) K) (p + q)
        ((((sliceChains A R (GA.upSet S I) K).extendXIso
            (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) ht).hom).hom
          (((prodMap A R S g I K).f t).hom (HA.tensorIn _ _ t i j hij
            (((((sliceChains (A.restrict S g) R I K).extendXIso
                (ImplicitAtlas.chainIndex
                  (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))) hi).inv).hom x) ⊗ₜ[R]
              ((((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso
                (ImplicitAtlas.chainIndex
                  (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hj).inv).hom
                  y))))) =
      HA.shiftSign R ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) *
          ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q : ℤ))) •
        DeformationProduct.rawPair R A.lab S (sliceSupport (A.restrict S g) I K)ᶜ
          (sliceSupport A (GA.upSet S I) K)ᶜ (joinMap A S g I) (join_mapsTo A S g I K) p q
          (fixedVal R (A.lab.restrict S) Finset.univ
            (HA.singularPair R (sliceSupport (A.restrict S g) I K)ᶜ)
            (sliceChainAct (A.restrict S g) R I K) p x)
          (fixedVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
            (vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q y) := by
  subst hi hj ht
  exact DeformationProduct.productMap_component R A.lab S
    (sliceSupport (A.restrict S g) I K)ᶜ (sliceAct (A.restrict S g) I)
    (act_mapsTo (A.restrict S g) I K) (sliceSupport A (GA.upSet S I) K)ᶜ
    (sliceAct A (GA.upSet S I)) (act_mapsTo A (GA.upSet S I) K)
    (joinMap A S g I) (join_mapsTo A S g I K) (join_equivariant A S g I)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g) p q x y

theorem rawPair_gen (p q : ℕ)
    (x0 : (HA.singularPair R (sliceSupport (A.restrict S g) I K)ᶜ).X p)
    (y0 : (vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q)
    (φ : Module.Dual R (GA.ObsLine (A.lab.restrict S) Finset.univ R))
    (ψ : Module.Dual R
      (GA.ObsLine A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) :
    DeformationProduct.rawPair R A.lab S (sliceSupport (A.restrict S g) I K)ᶜ
        (sliceSupport A (GA.upSet S I) K)ᶜ (joinMap A S g I) (join_mapsTo A S g I K) p q
        (x0 ⊗ₜ[R] φ) (y0 ⊗ₜ[R] ψ) =
      ((HA.pairMap R _ _ (joinMap A S g I) (join_mapsTo A S g I K)).f (p + q)).hom
        (HA.relativeShuffle R (sliceSupport (A.restrict S g) I K)ᶜ
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q x0 y0)
        ⊗ₜ[R] adjoinDual A.lab R S φ ψ := by
  change TensorProduct.map _ LinearMap.id
    (adjoinRaw A.lab R S (sliceSupport (A.restrict S g) I K)ᶜ p q (x0 ⊗ₜ[R] φ) (y0 ⊗ₜ[R] ψ)) = _
  rw [adjoinRaw_tmul]
  rfl

end Product

/-! ## Orientation lines -/

section Lines
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (u : GA.NormalProductLaws A R)
  (S : Set ι) [Fintype ↥S]

theorem obsCross_heq (I' : Finset ι) (p : ℕ) (hp : GA.dimE A.lab I' = p)
    (oa : GA.ObsLine A.lab I' R) (b : HA.pointH R (0 : GA.E A.lab I') p) (h : HEq oa b)
    (v' : GA.ObsLine A.lab (Finset.univ \ I') R)
    (hm : Set.MapsTo (⟨(coordinates A.lab (Finset.subset_univ I')).symm,
        (coordinates A.lab (Finset.subset_univ I')).symm.continuous⟩ :
        C(GA.E A.lab I' × GA.E A.lab (Finset.univ \ I'), GA.E A.lab Finset.univ))
      {((0 : GA.E A.lab I'), (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ {0}ᶜ) :
    HEq (VA.obsCross A R u I' oa v')
      (HA.pointMap R ((0 : GA.E A.lab I'), (0 : GA.E A.lab (Finset.univ \ I')))
        (0 : GA.E A.lab Finset.univ) (p + GA.dimE A.lab (Finset.univ \ I'))
        ⟨(coordinates A.lab (Finset.subset_univ I')).symm,
          (coordinates A.lab (Finset.subset_univ I')).symm.continuous⟩ hm
        (HA.pointCross R u.leibniz (0 : GA.E A.lab I') (0 : GA.E A.lab (Finset.univ \ I')) p
          (GA.dimE A.lab (Finset.univ \ I')) (b ⊗ₜ[R] v'))) := by
  subst hp
  obtain rfl := eq_of_heq h
  unfold VA.obsCross
  rw [obsDecomposition_symm_tmul]
  unfold coordsSymm
  exact GA.UniversalIdent.heq_pointMap rfl rfl _ _ _
    (sum_dim A.lab (Finset.subset_univ I')) (degCast_heq' R _ _ _)

/-- The product of dual lines takes the product of the two values on the product of the
orientation classes. -/
theorem adjoinDual_obsCross (a : GA.ObsLine (A.lab.restrict S) Finset.univ R)
    (v' : GA.ObsLine A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)
    (φ : Module.Dual R (GA.ObsLine (A.lab.restrict S) Finset.univ R))
    (ψ : Module.Dual R
      (GA.ObsLine A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) :
    adjoinDual A.lab R S φ ψ
        (VA.obsCross A R u (GA.upSet S Finset.univ)
          (obsReindex A.lab S Finset.univ R a) v') = φ a * ψ v' := by
  obtain ⟨x, hx⟩ := HA.LocalProduct.class_surjective
    (HA.singularPair R ({0}ᶜ : Set (GA.E (A.lab.restrict S) Finset.univ)))
    (GA.dimE (A.lab.restrict S) Finset.univ) a
  obtain ⟨y, hy⟩ := HA.LocalProduct.class_surjective
    (HA.singularPair R ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) v'
  have key : VA.obsCross A R u (GA.upSet S Finset.univ)
        (obsReindex A.lab S Finset.univ R a) v' =
      ExteriorDual.prodClass R (adjoinEquiv A.lab S) _ _ _ (adjoin_dimE A.lab S) x y := by
    apply eq_of_heq
    let c : C(GA.E A.lab (GA.upSet S Finset.univ) ×
          GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
        GA.E A.lab Finset.univ) :=
      ⟨(coordinates A.lab (Finset.subset_univ (GA.upSet S Finset.univ))).symm,
        (coordinates A.lab (Finset.subset_univ (GA.upSet S Finset.univ))).symm.continuous⟩
    let r := reindexMap A.lab S Finset.univ
    have hr : Set.MapsTo r {(0 : GA.E (A.lab.restrict S) Finset.univ)}ᶜ
        {(0 : GA.E A.lab (GA.upSet S Finset.univ))}ᶜ := reindexMap_mapsTo A.lab S Finset.univ
    have hid : Set.MapsTo (ContinuousMap.id
          (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
        {(0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))}ᶜ {0}ᶜ :=
      fun _ h => h
    have hcr : c.comp (ContinuousMap.prodMap r (ContinuousMap.id _)) =
        ExteriorDual.prodMapC (adjoinEquiv A.lab S) := by
      refine ContinuousMap.ext fun w => ?_
      funext z
      change (coordinates A.lab (Finset.subset_univ (GA.upSet S Finset.univ))).symm
        (r w.1, w.2) z = Adjoin.vec S A.lab w.1 w.2 z
      by_cases h : z.val ∈ S
      · have hu : z.val ∈ GA.upSet S Finset.univ := GA.mem_upSet.2 ⟨h, Finset.mem_univ _⟩
        rw [Adjoin.vec_in S A.lab _ _ z h]
        refine (dif_pos hu).trans ?_
        rfl
      · have hu : z.val ∉ GA.upSet S Finset.univ := fun k => h (GA.mem_upSet.1 k).1
        rw [Adjoin.vec_out S A.lab _ _ z h]
        exact dif_neg hu
    have hadj : Set.MapsTo (ExteriorDual.prodMapC (adjoinEquiv A.lab S))
        {((0 : GA.E (A.lab.restrict S) Finset.univ),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ {0}ᶜ := by
      intro w hw h0
      apply hw
      have h0' : adjoinEquiv A.lab S w = adjoinEquiv A.lab S 0 := by
        rw [map_zero]
        exact h0
      exact (adjoinEquiv A.lab S).injective h0'
    have hc : Set.MapsTo c
        {((0 : GA.E A.lab (GA.upSet S Finset.univ)),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ {0}ᶜ := by
      intro w hw h0
      apply hw
      have h0' : (coordinates A.lab (Finset.subset_univ (GA.upSet S Finset.univ))).symm w = 0 := h0
      rw [← coords_symm_zero A (GA.upSet S Finset.univ) Finset.univ
        (Finset.subset_univ _)] at h0'
      exact (coordinates A.lab (Finset.subset_univ (GA.upSet S Finset.univ))).symm.injective h0'
    have hprod : Set.MapsTo (ContinuousMap.prodMap r (ContinuousMap.id
          (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
        {((0 : GA.E (A.lab.restrict S) Finset.univ),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ
        {((0 : GA.E A.lab (GA.upSet S Finset.univ)),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ := by
      intro w hw h0
      apply hadj hw
      rw [← hcr]
      change c (ContinuousMap.prodMap r (ContinuousMap.id _) w) = 0
      rw [show ContinuousMap.prodMap r (ContinuousMap.id _) w = (0, 0) from h0]
      exact coords_symm_zero A _ _ _
    refine (obsCross_heq A R u (GA.upSet S Finset.univ)
      (GA.dimE (A.lab.restrict S) Finset.univ) (dimE_restrict A.lab S Finset.univ).symm
      (obsReindex A.lab S Finset.univ R a)
      (HA.pointMap R (0 : GA.E (A.lab.restrict S) Finset.univ)
        (0 : GA.E A.lab (GA.upSet S Finset.univ)) (GA.dimE (A.lab.restrict S) Finset.univ) r hr a)
      (GA.UniversalIdent.rho_heq (A := A) Finset.univ a) v' hc).trans ?_
    have hnat := HA.Impl.LocalCross.pointCross_natural R u.leibniz
      (0 : GA.E (A.lab.restrict S) Finset.univ)
      (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (0 : GA.E A.lab (GA.upSet S Finset.univ))
      (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      r (ContinuousMap.id _) hr hid hprod (GA.dimE (A.lab.restrict S) Finset.univ)
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) a v'
    rw [pointMap_id' R _ _ hid v'] at hnat
    rw [← hnat, ← HA.Impl.LocalCross.pointMap_comp R _ _ _ _ _ _ hprod hc,
      GA.UniversalIdent.pointMap_congr _ _ _ hcr _ hadj, ← hx, ← hy]
    exact pointMap_pointCross_prod R u.leibniz (adjoinEquiv A.lab S) _ _ _
      (adjoin_dimE A.lab S) x y hadj
  rw [key, ← hx, ← hy]
  exact ExteriorDual.prodDual_apply R (adjoinEquiv A.lab S) _ _ _ (adjoin_dimE A.lab S)
    (finrank_obstruction _ _) (finrank_obstruction _ _) φ ψ x y

/-- Every normal element of the smaller interval is a product. -/
theorem vOf_surjective {I I' : Finset ι} (hII' : I ⊆ I')
    (v : GA.ObsLine A.lab (Finset.univ \ I) R) :
    ∃ (n : GA.ObsLine A.lab (I' \ I) R) (v' : GA.ObsLine A.lab (Finset.univ \ I') R),
      v = vOf A R u hII' n v' := by
  obtain ⟨α⟩ := PartialPurity.obsLine_free A.lab I R
  obtain ⟨β⟩ := PartialPurity.obsLine_free A.lab (Finset.univ \ I') R
  let w0 := α.symm 1
  let q := VA.obsCross A R u I w0 v
  let m := TensorProduct.rid R _ (TensorProduct.map LinearMap.id β.toLinearMap
    (GA.obsDecomposition A R u I' Finset.univ (Finset.subset_univ I') q))
  let n0 := TensorProduct.lid R _ (TensorProduct.map α.toLinearMap LinearMap.id
    (GA.obsDecomposition A R u I I' hII' m))
  refine ⟨n0, β.symm 1, ?_⟩
  have h1 : VA.obsCross A R u I' m (β.symm 1) = q := by
    unfold VA.obsCross
    rw [LinearEquiv.symm_apply_eq]
    exact line_split_right R β _
  have h2 : (GA.obsDecomposition A R u I I' hII').symm (w0 ⊗ₜ[R] n0) = m := by
    rw [LinearEquiv.symm_apply_eq]
    exact line_split_left R α _
  have h3 : VA.obsCross A R u I w0 (vOf A R u hII' n0 (β.symm 1)) = q := by
    rw [obsCross_assoc, h2, h1]
  have h4 : w0 ⊗ₜ[R] vOf A R u hII' n0 (β.symm 1) = w0 ⊗ₜ[R] v :=
    (GA.obsDecomposition A R u I Finset.univ (Finset.subset_univ I)).symm.injective h3
  have h5 := congrArg (fun z => TensorProduct.lid R _
    (TensorProduct.map α.toLinearMap LinearMap.id z)) h4
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, w0, LinearEquiv.apply_symm_apply, one_smul] at h5
  exact h5.symm

end Lines

/-! ## Evaluation of the product -/

section Eval
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (u : GA.NormalProductLaws A R)
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I : Finset ↥S) (K : KSet X)

theorem eval_product (N M : ℕ)
    (hm : (ImplicitAtlas.chainIndex
      (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).f N = 0)
    (hn : (ImplicitAtlas.chainIndex
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).f
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) = 0)
    (hM : (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).f M = 0)
    (h : M = N + GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
    (x : (sliceChains (A.restrict S g) R I K).X N)
    (y : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
    (a : GA.ObsLine (A.lab.restrict S) Finset.univ R)
    (v' : GA.ObsLine A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R) :
    HEq
      (((evalChains A.lab Finset.univ _ (sliceChainAct A R (GA.upSet S I) K)
          (VA.obsCross A R u (GA.upSet S Finset.univ)
            (obsReindex A.lab S Finset.univ R a) v')).f M).hom
        ((((sliceChains A R (GA.upSet S I) K).extendXIso
            (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hM).hom).hom
          (((prodMap A R S g I K).f 0).hom (HA.tensorIn _ _ 0 0 0 (add_zero 0)
            (((((sliceChains (A.restrict S g) R I K).extendXIso
                (ImplicitAtlas.chainIndex
                  (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))) hm).inv).hom x) ⊗ₜ[R]
              ((((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso
                (ImplicitAtlas.chainIndex
                  (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hn).inv).hom
                  y))))))
      (((HA.pairMap R _ _ (joinMap A S g I) (join_mapsTo A S g I K)).f
          (N + GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom
        (HA.relativeShuffle R (sliceSupport (A.restrict S g) I K)ᶜ
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) N
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          (((evalChains (A.lab.restrict S) Finset.univ _
              (sliceChainAct (A.restrict S g) R I K) a).f N).hom x)
          (((vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) v').f
              (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y))) := by
  subst h
  refine heq_of_eq ?_
  obtain ⟨α⟩ := PartialPurity.obsLine_free (A.lab.restrict S) Finset.univ R
  obtain ⟨β⟩ := PartialPurity.obsLine_free A.lab
    (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R
  have hc := prodMap_component A R S g I K N
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) 0 0 0 (add_zero 0)
    hm hn hM x y
  have sign : HA.shiftSign R ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) *
      ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))) = 1 := by
    rw [sub_self, mul_zero]
    simp [HA.shiftSign, HA.parityOf]
  rw [sign, one_smul,
    ← split_dual R α (fixedVal R (A.lab.restrict S) Finset.univ
      (HA.singularPair R (sliceSupport (A.restrict S g) I K)ᶜ)
      (sliceChainAct (A.restrict S g) R I K) N x),
    ← split_dual R β (fixedVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
      (vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) y),
    rawPair_gen] at hc
  have ea : ((evalChains (A.lab.restrict S) Finset.univ _
        (sliceChainAct (A.restrict S g) R I K) a).f N).hom x =
      α a • TensorProduct.rid R _ (TensorProduct.map LinearMap.id
        (Module.Dual.eval R _ (α.symm 1))
        (fixedVal R (A.lab.restrict S) Finset.univ
          (HA.singularPair R (sliceSupport (A.restrict S g) I K)ᶜ)
          (sliceChainAct (A.restrict S g) R I K) N x)) := by
    rw [evalChains_apply]
    conv_lhs => rw [← split_dual R α (fixedVal R (A.lab.restrict S) Finset.univ
      (HA.singularPair R (sliceSupport (A.restrict S g) I K)ᶜ)
      (sliceChainAct (A.restrict S g) R I K) N x)]
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul]
    rfl
  have ev : ((vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) v').f
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y =
      β v' • TensorProduct.rid R _ (TensorProduct.map LinearMap.id
        (Module.Dual.eval R _ (β.symm 1))
        (fixedVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
          (vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) y)) := by
    rw [vectorEval_apply]
    conv_lhs => rw [← split_dual R β (fixedVal R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
      (vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) y)]
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul]
    rfl
  rw [evalChains_apply, hc, TensorProduct.map_tmul, TensorProduct.rid_tmul, ea, ev]
  simp only [LinearMap.id_apply, Module.Dual.eval_apply]
  rw [adjoinDual_obsCross]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, LinearEquiv.coe_coe]
  rw [mul_comm]

end Eval

/-! ## The statement -/

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
        (u : GA.NormalProductLaws A R) (u' : GA.NormalProductLaws (A.restrict S g) R)
        (I : Finset ↥S) (K : KSet X) (x : X) (hx : x ∈ K.1),
      ∀ (y : (A.restrict S g).Regular I)
        (p : GA.Foot (A.restrict S g).transitions ∅ I y.val ((A.restrict S g).base x))
        (hy : y.val ∉ (A.restrict S g).charts.bd I) (hyA : y.val ∉ A.charts.bd (GA.upSet S I))
        (hN : (chainIndex (chainShift (A.restrict S g))).f (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I)) = 0)
        (hN' : (chainIndex (chainShift A)).f (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I)) = 0)
        (c : (sliceChains (A.restrict S g) R I K).homology (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I)))
        (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).cycles 0)
        (t : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homology (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
        (hk : (chainIndex (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).f (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) = 0),
        IsVectorFundamental R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) t →
        ((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ 0).hom z =
          (((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendHomologyIso
            (chainIndex (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hk).inv).hom t →
      ∀ (xc : ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K).cycles 0),
        (((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K).homologyπ 0).hom xc =
          (relVertexClass (A.restrict S g) R (unitsAt_restrict A S g R h) I K _ hN).hom
            ((HomologicalComplex.homologyMap (sliceChainMap (A.restrict S g) R I K) (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))).hom c) →
      ∀ (w : ((virtualRel A R h).obj K).cycles 0),
        (((virtualRel A R h).obj K).iCycles 0).hom w =
          ((extendVirtualRel A R h S g (unitsAt_restrict A S g R h) K).f 0).hom
            (HA.tensorIn ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K)
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) 0 0 0 (by omega)
              (((((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K).iCycles 0).hom xc) ⊗ₜ[R]
                (((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles 0).hom z))) →
      ∃ c' : (sliceChains A R (GA.upSet S I) K).homology (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I)),
        (((virtualRel A R h).obj K).homologyπ 0).hom w =
          (relVertexClass A R h (GA.upSet S I) K _ hN').hom
            ((HomologicalComplex.homologyMap (sliceChainMap A R (GA.upSet S I) K) (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I))).hom c') ∧
        ∀ (η : GA.ObsLine A.lab (GA.upSet S I) R →ₗ[R] GA.chartLine A (GA.upSet S I) y R),
          (∀ (w₁ : GA.ObsLine (A.restrict S g).lab I R) (v₁ : GA.ObsLine (A.restrict S g).lab (Finset.univ \ I) R),
            (HomologicalComplex.homologyMap
                (evalChains (A.restrict S g).lab Finset.univ _ (sliceChainAct (A.restrict S g) R I K)
                    (obsCross (A.restrict S g) R u' I w₁ v₁) ≫
                  toPoint (sliceSupport (A.restrict S g) I K) (y, 0) (slice_point_mem (A.restrict S g) I K x hx y p))
                (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))).hom c =
              HA.pointCross R u'.leibniz y (0 : GA.E (A.restrict S g).lab (Finset.univ \ I))
                (GA.regDim (A.restrict S g) I) (GA.dimE (A.restrict S g).lab (Finset.univ \ I))
                ((eqToHom (GA.chartLine_of_not_bd (A.restrict S g) I y hy R)).hom
                  ((GA.UniversalIdent.kap g I y).symm
                    (η (obsReindex A.lab S I R w₁))) ⊗ₜ[R] v₁)) →
          ∀ (w₂ : GA.ObsLine A.lab (GA.upSet S I) R)
            (v₂ : GA.ObsLine A.lab (Finset.univ \ GA.upSet S I) R),
            (HomologicalComplex.homologyMap
                (evalChains A.lab Finset.univ _ (sliceChainAct A R (GA.upSet S I) K)
                    (obsCross A R u (GA.upSet S I) w₂ v₂) ≫
                  toPoint (sliceSupport A (GA.upSet S I) K) (y, 0)
                    (slice_point_mem A (GA.upSet S I) K x hx y (restrict_foot A S g p)))
                (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I))).hom c' =
              HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ GA.upSet S I))
                (GA.regDim A (GA.upSet S I)) (GA.dimE A.lab (Finset.univ \ GA.upSet S I))
                ((eqToHom (GA.chartLine_of_not_bd A (GA.upSet S I) y hyA R)).hom (η w₂) ⊗ₜ[R] v₂) := by
  intro X _ _ _ ι _ _ d A R _ h O _ _ _ S _ g u u' I K x hx y p hy hyA hN hN' c z t hk ht hz xc hxc
    w hw
  obtain ⟨c0, hc0⟩ := HA.LocalProduct.class_surjective (sliceChains (A.restrict S g) R I K) _ c
  -- degrees
  have hdeg : GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I) =
      (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I)) +
        GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) := by
    have h1 : (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) -
        ((GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I) : ℕ) : ℤ) =
        0 := hN
    have h2 : (d + (GA.dimE A.lab Finset.univ : ℤ)) -
        ((GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I) : ℕ) : ℤ) =
        0 := hN'
    have h3 := adjoin_degree A S g
    omega
  -- the fundamental cycle in the original grading
  let y0 := (((vectorChains R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendCyclesIso
    (ImplicitAtlas.chainIndex
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hk).hom).hom z
  have hzi : ((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles
        0).hom z =
      ((((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso
        (ImplicitAtlas.chainIndex
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hk).inv).hom
        (((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y0)) := by
    have k := congrArg (fun m => m.hom z) (HomologicalComplex.extendCyclesIso_hom_iCycles
      (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (ImplicitAtlas.chainIndex
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hk)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
    refine Eq.trans ?_ (congrArg _ k.symm)
    exact (congrArg (fun m => m.hom (((vectorMinus R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles 0).hom z))
      (Iso.hom_inv_id ((vectorChains R A.lab
        (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso
        (ImplicitAtlas.chainIndex
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hk))).symm
  have hy0 : ((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y0 = t := by
    have k := congrArg (fun m => m.hom z) (HomologicalComplex.homologyπ_extendHomologyIso_hom
      (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (ImplicitAtlas.chainIndex
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hk)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
    refine k.symm.trans ((congrArg _ hz).trans ?_)
    exact congrArg (fun m => m.hom t) (Iso.inv_hom_id
      ((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendHomologyIso
        (ImplicitAtlas.chainIndex
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hk))
  have hdb : ((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).d 0 1).hom
      (((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles 0).hom
        z) = 0 :=
    congrArg (fun m => m.hom z) ((vectorMinus R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles_d 0 1)
  -- the product
  let b := ((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles 0).hom z
  let Φ := crossCycle R
      ((HA.regradeFunctor R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
        (sliceChains (A.restrict S g) R I K))
      (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) b hdb ≫
    prodMap A R S g I K
  have hm : (ImplicitAtlas.chainIndex (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).f
      (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I)) = 0 := hN
  have hM : (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).f
      (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I)) = 0 := hN'
  let a1 := (((sliceChains (A.restrict S g) R I K).extendCyclesIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))) hm).inv).hom c0
  let c1 := (((sliceChains A R (GA.upSet S I) K).extendCyclesIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hM).hom).hom
      ((HomologicalComplex.cyclesMap Φ 0).hom a1)
  have ha1 : (((HA.regradeFunctor R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
        (sliceChains (A.restrict S g) R I K)).iCycles 0).hom a1 =
      ((((sliceChains (A.restrict S g) R I K).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))) hm).inv).hom
        (((sliceChains (A.restrict S g) R I K).iCycles _).hom c0)) :=
    congrArg (fun m => m.hom c0) (HomologicalComplex.extendCyclesIso_inv_iCycles
      (sliceChains (A.restrict S g) R I K)
      (ImplicitAtlas.chainIndex (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))) hm)
  have hc1 : ((sliceChains A R (GA.upSet S I) K).iCycles _).hom c1 =
      ((((sliceChains A R (GA.upSet S I) K).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hM).hom).hom
        ((Φ.f 0).hom ((((HA.regradeFunctor R
          (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
          (sliceChains (A.restrict S g) R I K)).iCycles 0).hom a1))) := by
    have k := congrArg (fun m => m.hom ((HomologicalComplex.cyclesMap Φ 0).hom a1))
      (HomologicalComplex.extendCyclesIso_hom_iCycles (sliceChains A R (GA.upSet S I) K)
        (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hM)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
    refine k.trans ?_
    exact congrArg _ (i_map R Φ 0 a1)
  refine ⟨((sliceChains A R (GA.upSet S I) K).homologyπ _).hom c1, ?_, ?_⟩
  · -- the class of the enlarged cycle
    have regrade_cycle : ∀ (m : ℤ) (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (f : P ⟶ Q) (n : ℕ)
        (hn : (ImplicitAtlas.chainIndex m).f n = 0) (s : P.cycles n),
        (((Q.extendHomologyIso (ImplicitAtlas.chainIndex m) hn).inv).hom
          ((HomologicalComplex.homologyMap f n).hom ((P.homologyπ n).hom s))) =
        (((HA.regradeFunctor R m).obj Q).homologyπ 0).hom
          ((HomologicalComplex.cyclesMap ((HA.regradeFunctor R m).map f) 0).hom
            (((P.extendCyclesIso (ImplicitAtlas.chainIndex m) hn).inv).hom s)) := by
      intro m P Q f n hn s
      rw [π_map]
      have k := congrArg (fun q => q.hom ((HomologicalComplex.cyclesMap f n).hom s))
        (HomologicalComplex.homologyπ_extendHomologyIso_inv Q (ImplicitAtlas.chainIndex m) hn)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
      refine k.trans (congrArg _ (i_inj R _ 0 ?_))
      have e1 := congrArg (fun q => q.hom ((HomologicalComplex.cyclesMap f n).hom s))
        (HomologicalComplex.extendCyclesIso_inv_iCycles Q (ImplicitAtlas.chainIndex m) hn)
      have e2 := congrArg (fun q => q.hom s)
        (HomologicalComplex.extendCyclesIso_inv_iCycles P (ImplicitAtlas.chainIndex m) hn)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
      refine e1.trans (Eq.trans ?_ (i_map R ((HA.regradeFunctor R m).map f) 0 _).symm)
      rw [i_map]
      refine Eq.trans ?_ (congrArg _ e2.symm)
      have hf : ((HA.regradeFunctor R m).map f).f 0 =
          (P.extendXIso (ImplicitAtlas.chainIndex m) hn).hom ≫ f.f n ≫
            (Q.extendXIso (ImplicitAtlas.chainIndex m) hn).inv :=
        HomologicalComplex.extendMap_f f (ImplicitAtlas.chainIndex m) hn
      rw [hf]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      refine congrArg _ (congrArg _ ?_)
      exact (congrArg (fun q => q.hom ((P.iCycles n).hom s)) (Iso.inv_hom_id
        (P.extendXIso (ImplicitAtlas.chainIndex m) hn))).symm
    let F := (HA.regradeFunctor R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).map
      (sliceChainMap (A.restrict S g) R I K)
    let H := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
      (sliceChainMap A R (GA.upSet S I) K)
    let T := crossCycle R ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) b hdb ≫
      extendVirtualRel A R h S g (unitsAt_restrict A S g R h) K
    let Ψ := crossCycle R ((partialRel (A.restrict S g) R I I).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) b hdb ≫
      adjoinRel A R S g I I (Finset.Subset.refl I) K
    have hT : HA.vertexIncl (relDiagram (A.restrict S g) R (unitsAt_restrict A S g R h) K) I ≫ T =
        Ψ ≫ HA.vertexIncl (relDiagram A R h K) (GA.upSet S I) := by
      have n1 := crossCycle_natural R
        (HA.vertexIncl (relDiagram (A.restrict S g) R (unitsAt_restrict A S g R h) K) I) b hdb
      have n2 := extendVirtualRel_vertex A R h S g (unitsAt_restrict A S g R h) K I
      exact (Category.assoc _ _ _).symm.trans ((congrArg
        (fun q => q ≫ extendVirtualRel A R h S g (unitsAt_restrict A S g R h) K) n1).trans
        ((Category.assoc _ _ _).trans ((congrArg
          (fun q => crossCycle R ((partialRel (A.restrict S g) R I I).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) b hdb ≫ q)
          n2).trans (Category.assoc _ _ _).symm)))
    have hΦ : Φ ≫ H = F ≫ Ψ := by
      have e1 : prodMap A R S g I K ≫ H =
          HA.tensorMap F (𝟙 _) ≫ adjoinRel A R S g I I (Finset.Subset.refl I) K := by
        refine (prodMap_natural A R S g I K).trans ?_
        rw [CategoryTheory.Functor.map_id]
        rfl
      dsimp only [Φ, Ψ]
      rw [Category.assoc, e1, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun q => q ≫ adjoinRel A R S g I I (Finset.Subset.refl I) K)
        (crossCycle_natural R F b hdb).symm
    have hw' : w = (HomologicalComplex.cyclesMap T 0).hom xc := by
      apply i_inj R
      rw [i_map]
      exact hw
    have hxc' : (((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K).homologyπ
          0).hom xc =
        (HomologicalComplex.homologyMap
          (HA.vertexIncl (relDiagram (A.restrict S g) R (unitsAt_restrict A S g R h) K) I) 0).hom
          ((((partialRel (A.restrict S g) R I I).obj K).homologyπ 0).hom
            ((HomologicalComplex.cyclesMap F 0).hom a1)) := by
      rw [hxc, ← hc0]
      unfold relVertexClass
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact congrArg _ (regrade_cycle _ _ _ (sliceChainMap (A.restrict S g) R I K) _ hm c0)
    have key : (((virtualRel A R h).obj K).homologyπ 0).hom w =
        (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h K) (GA.upSet S I)) 0).hom
          (((((partialRel A R (GA.upSet S I) (GA.upSet S I)).obj K).homologyπ 0)).hom
            ((HomologicalComplex.cyclesMap (F ≫ Ψ) 0).hom a1)) := by
      rw [hw', ← π_map, hxc']
      have k0 : HomologicalComplex.homologyMap
            (HA.vertexIncl (relDiagram (A.restrict S g) R (unitsAt_restrict A S g R h) K) I ≫ T) 0 =
          HomologicalComplex.homologyMap
            (Ψ ≫ HA.vertexIncl (relDiagram A R h K) (GA.upSet S I)) 0 := by rw [hT]
      have k := congrArg (fun q => q.hom
        ((((partialRel (A.restrict S g) R I I).obj K).homologyπ 0).hom
          ((HomologicalComplex.cyclesMap F 0).hom a1))) k0
      simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at k
      refine k.trans (congrArg _ ?_)
      erw [π_map]
      refine congrArg _ ?_
      dsimp only [Ψ]
      simp only [HomologicalComplex.cyclesMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
      rfl
    rw [key]
    unfold relVertexClass
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine congrArg _ ?_
    rw [← hΦ]
    refine Eq.trans ?_ (regrade_cycle _ _ _ (sliceChainMap A R (GA.upSet S I) K) _ hM c1).symm
    refine congrArg _ ?_
    rw [HomologicalComplex.cyclesMap_comp]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine congrArg _ ?_
    dsimp only [c1]
    exact (congrArg (fun q => q.hom ((HomologicalComplex.cyclesMap Φ 0).hom a1))
      (Iso.hom_inv_id ((sliceChains A R (GA.upSet S I) K).extendCyclesIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hM))).symm
  · -- the local formula
    intro η hη w₂ v₂
    have hII' : GA.upSet S I ⊆ GA.upSet S Finset.univ := upI_sub S I
    obtain ⟨n, v', rfl⟩ := vOf_surjective A R u hII' v₂
    let w₁ := (obsReindex A.lab S I R).symm w₂
    let bb := (GA.UniversalIdent.rhoN (A := A) (R := R) I Finset.univ).symm n
    let a : GA.ObsLine (A.lab.restrict S) Finset.univ R :=
      VA.obsCross (A.restrict S g) R u' I w₁ bb
    have hω : VA.obsCross A R u (GA.upSet S I) w₂ (vOf A R u hII' n v') =
        VA.obsCross A R u (GA.upSet S Finset.univ)
          (obsReindex A.lab S Finset.univ R a) v' := by
      rw [obsCross_assoc]
      have e1 : (GA.obsDecomposition A R u (GA.upSet S I) (GA.upSet S Finset.univ) hII').symm
          (w₂ ⊗ₜ[R] n) = obsReindex A.lab S Finset.univ R a := by
        rw [LinearEquiv.symm_apply_eq]
        refine Eq.trans ?_ (GA.UniversalIdent.obs_natural g u u' I Finset.univ
          (Finset.subset_univ I) a).symm
        have e2 : GA.obsDecomposition (A.restrict S g) R u' I Finset.univ (Finset.subset_univ I) a =
            w₁ ⊗ₜ[R] bb :=
          LinearEquiv.apply_symm_apply _ _
        rw [e2, TensorProduct.map_tmul]
        congr 1
        · exact (LinearEquiv.apply_symm_apply _ _).symm
        · exact (LinearEquiv.apply_symm_apply _ _).symm
      rw [e1]
    rw [hω]
    erw [π_map]
    have p₀ : GA.Foot A.transitions ∅ (GA.upSet S I) y.val (A.base x) := restrict_foot A S g p
    let ζ := (HomologicalComplex.cyclesMap
      (evalChains (A.restrict S g).lab Finset.univ _ (sliceChainAct (A.restrict S g) R I K) a ≫
        toPoint (sliceSupport (A.restrict S g) I K) (y, 0)
          (slice_point_mem (A.restrict S g) I K x hx y p))
      (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))).hom c0
    let ηz := (HomologicalComplex.cyclesMap
      (vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) v')
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y0
    have hηz : ((vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom ηz = v' := by
      dsimp only [ηz]
      rw [← π_map, hy0]
      exact ht v'
    have hmj : Set.MapsTo (joinMap A S g I)
        {(((y, 0) : SliceSpace (A.restrict S g) I),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ
        {((y, 0) : SliceSpace A (GA.upSet S I))}ᶜ := by
      intro m hm' h0
      apply hm'
      have h1 : m.1.1 = y := congrArg Prod.fst h0
      have h2 : glue A S I m.1.2 m.2 = 0 := congrArg Prod.snd h0
      obtain ⟨h3, h4⟩ := glue_eq_zero A S I _ _ h2
      exact Prod.ext (Prod.ext h1 h3) h4
    have hsh : Set.MapsTo (joinMap A S g I)
        (HA.relativeShuffleSet
          ({((y, 0) : SliceSpace (A.restrict S g) I)}ᶜ)
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
        {((y, 0) : SliceSpace A (GA.upSet S I))}ᶜ := by
      intro m hm'
      apply hmj
      rw [HA.pointShuffleSet] at hm'
      exact hm'
    -- the class of the evaluated product
    have hclass := class_push_cross R u.leibniz
      ((y, 0) : SliceSpace (A.restrict S g) I)
      (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      ((y, 0) : SliceSpace A (GA.upSet S I)) (joinMap A S g I) hsh hmj
      (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I)) hdeg ζ ηz
      ((HomologicalComplex.cyclesMap
        (evalChains A.lab Finset.univ _ (sliceChainAct A R (GA.upSet S I) K)
            (VA.obsCross A R u (GA.upSet S Finset.univ)
              (obsReindex A.lab S Finset.univ R a) v') ≫
          toPoint (sliceSupport A (GA.upSet S I) K) (y, 0)
            (slice_point_mem A (GA.upSet S I) K x hx y p₀))
        (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I))).hom c1)
      (by
        erw [i_map, hc1]
        have hEP := eval_product A R u S g I K _ _ hm hk hM hdeg
          (((sliceChains (A.restrict S g) R I K).iCycles _).hom c0)
          (((vectorChains R A.lab
            (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom y0) a v'
        have eΦ : (Φ.f 0).hom ((((HA.regradeFunctor R
              (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
              (sliceChains (A.restrict S g) R I K)).iCycles 0).hom a1) =
            ((prodMap A R S g I K).f 0).hom (HA.tensorIn _ _ 0 0 0 (add_zero 0)
              (((((sliceChains (A.restrict S g) R I K).extendXIso
                  (ImplicitAtlas.chainIndex
                    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))) hm).inv).hom
                  (((sliceChains (A.restrict S g) R I K).iCycles _).hom c0)) ⊗ₜ[R]
                ((((vectorChains R A.lab
                    (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso
                  (ImplicitAtlas.chainIndex
                    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))
                    hk).inv).hom
                    (((vectorChains R A.lab
                      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom y0)))) := by
          rw [ha1, ← hzi]
          rfl
        rw [eΦ]
        -- push the point restriction through the product
        have push : ∀ (m M : ℕ) (e : M = m)
            (s : (HA.singularPair R (sliceSupport A (GA.upSet S I) K)ᶜ).X M)
            (s' : (HA.singularPair R (sliceSupport A (GA.upSet S I) K)ᶜ).X m), HEq s s' →
            HEq (((toPoint (R := R) (sliceSupport A (GA.upSet S I) K) (y, 0)
                (slice_point_mem A (GA.upSet S I) K x hx y p₀)).f M).hom s)
              (((toPoint (R := R) (sliceSupport A (GA.upSet S I) K) (y, 0)
                (slice_point_mem A (GA.upSet S I) K x hx y p₀)).f m).hom s') := by
          intro m M e s s' hs
          subst e
          obtain rfl := eq_of_heq hs
          rfl
        refine (push _ _ hdeg _ _ hEP).trans (heq_of_eq ?_)
        dsimp only [ζ, ηz]
        rw [i_map, i_map]
        simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
        have hid : Set.MapsTo (ContinuousMap.id (SliceSpace (A.restrict S g) I))
            (sliceSupport (A.restrict S g) I K)ᶜ {((y, 0) : SliceSpace (A.restrict S g) I)}ᶜ :=
          fun q hq h0 => hq (by
            have e0 : q = (y, 0) := h0
            exact e0 ▸ slice_point_mem (A.restrict S g) I K x hx y p)
        have hnat := adjoin_pairMap_shuffle R (sliceSupport (A.restrict S g) I K)ᶜ
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
          ({((y, 0) : SliceSpace (A.restrict S g) I)}ᶜ)
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
          (ContinuousMap.id _) (ContinuousMap.id _) hid (fun _ h => h)
          (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          (((evalChains (A.lab.restrict S) Finset.univ _
              (sliceChainAct (A.restrict S g) R I K) a).f _).hom
            (((sliceChains (A.restrict S g) R I K).iCycles _).hom c0))
          (((vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) v').f _).hom
            (((vectorChains R A.lab
              (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom y0))
        have hid0 : HA.pairMap R
              ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
              ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
              (ContinuousMap.id _) (fun _ h => h) = 𝟙 _ :=
          HA.pairMap_id R _ _
        rw [hid0] at hnat
        refine Eq.trans ?_ (congrArg _ hnat)
        have comp : HA.pairMap R _ _ (joinMap A S g I) (join_mapsTo A S g I K) ≫
              toPoint (sliceSupport A (GA.upSet S I) K) (y, 0)
                (slice_point_mem A (GA.upSet S I) K x hx y p₀) =
            HA.pairMap R _ _ ((ContinuousMap.id (SliceSpace (A.restrict S g) I)).prodMap
                (ContinuousMap.id _))
              (HA.relativeShuffleSet_mapsTo (ContinuousMap.id _) (ContinuousMap.id _) hid
                (fun _ h => h)) ≫
              HA.pairMap R _ _ (joinMap A S g I) hsh := by
          unfold toPoint
          rw [HA.pairMap_comp, HA.pairMap_comp]
          exact RelativePartial.pairCongr fun m => rfl
        have step : ∀ (m : ℕ)
            (z : (HA.singularPair R (HA.relativeShuffleSet (sliceSupport (A.restrict S g) I K)ᶜ
              ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X m),
            ((toPoint (R := R) (sliceSupport A (GA.upSet S I) K) (y, 0)
                (slice_point_mem A (GA.upSet S I) K x hx y p₀)).f m).hom
              (((HA.pairMap R _ _ (joinMap A S g I) (join_mapsTo A S g I K)).f m).hom z) =
            ((HA.pairMap R _ _ (joinMap A S g I) hsh).f m).hom
              (((HA.pairMap R _ _ ((ContinuousMap.id (SliceSpace (A.restrict S g) I)).prodMap
                  (ContinuousMap.id _))
                (HA.relativeShuffleSet_mapsTo (ContinuousMap.id _) (ContinuousMap.id _) hid
                  (fun _ h => h))).f m).hom z) := fun m z =>
          LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (HomologicalComplex.congr_hom comp m)) z
        exact step _ _)
    -- associativity of the point product
    have hL1 : ((HA.singularPair R ({((y, 0) : SliceSpace (A.restrict S g) I)}ᶜ)).homologyπ
          (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))).hom ζ =
        HA.pointCross R u.leibniz y (0 : GA.E (A.restrict S g).lab (Finset.univ \ I))
          (GA.regDim (A.restrict S g) I) (GA.dimE (A.restrict S g).lab (Finset.univ \ I))
          ((eqToHom (GA.chartLine_of_not_bd (A.restrict S g) I y hy R)).hom
            ((GA.UniversalIdent.kap g I y).symm
              (η (obsReindex A.lab S I R w₁))) ⊗ₜ[R] bb) := by
      dsimp only [ζ]
      rw [← π_map]
      erw [hc0]
      exact hη w₁ bb
    rw [hL1, hηz] at hclass
    apply eq_of_heq
    refine hclass.trans ?_
    let χ := (eqToHom (GA.chartLine_of_not_bd (A.restrict S g) I y hy R)).hom
      ((GA.UniversalIdent.kap g I y).symm (η (obsReindex A.lab S I R w₁)))
    let α : C(((A.restrict S g).Regular I × GA.E (A.lab.restrict S) (Finset.univ \ I)) ×
          GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
        (A.restrict S g).Regular I × (GA.E (A.lab.restrict S) (Finset.univ \ I) ×
          GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) :=
      ⟨fun w => (w.1.1, (w.1.2, w.2)), (continuous_fst.comp continuous_fst).prod_mk
        ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩
    have hα : Set.MapsTo α
        {((y, (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ
        {(y, ((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))}ᶜ := by
      intro m hm' h0
      apply hm'
      have h1 : m.1.1 = y := congrArg Prod.fst h0
      have h2 : m.1.2 = 0 := congrArg (fun z => z.2.1) h0
      have h3 : m.2 = 0 := congrArg (fun z => z.2.2) h0
      exact Prod.ext (Prod.ext h1 h2) h3
    let β : C((A.restrict S g).Regular I × (GA.E (A.lab.restrict S) (Finset.univ \ I) ×
          GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
        SliceSpace A (GA.upSet S I)) :=
      ContinuousMap.prodMap (ContinuousMap.id (A.Regular (GA.upSet S I))) (glueC A S I)
    have hglue : Set.MapsTo (glueC A S I)
        {((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ {0}ᶜ := by
      intro m hm' h0
      apply hm'
      obtain ⟨h3, h4⟩ := glue_eq_zero A S I m.1 m.2 h0
      exact Prod.ext h3 h4
    have hβ : Set.MapsTo β
        {(y, ((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))}ᶜ
        {((y, 0) : SliceSpace A (GA.upSet S I))}ᶜ := by
      intro m hm' h0
      apply hm'
      have h1 : m.1 = y := congrArg Prod.fst h0
      have h2 : glueC A S I m.2 = 0 := congrArg Prod.snd h0
      obtain ⟨h3, h4⟩ := glue_eq_zero A S I m.2.1 m.2.2 h2
      exact Prod.ext h1 (Prod.ext h3 h4)
    have hjoin : joinMap A S g I = β.comp α := ContinuousMap.ext fun m => rfl
    have hassoc := HA.Impl.PointCrossAssoc.pointCross_assoc R u.leibniz y
      (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))
      (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (GA.regDim (A.restrict S g) I) (GA.dimE (A.restrict S g).lab (Finset.univ \ I))
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) χ bb v' α
      (fun _ => rfl) hα
    rw [GA.UniversalIdent.pointMap_congr _ _ _ hjoin _ (hβ.comp hα),
      HA.Impl.LocalCross.pointMap_comp R _ _ _ _ _ _ hα hβ]
    have hQ := HA.Impl.LocalCross.pointCross_natural R u.leibniz y
      ((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
        (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
      (y : A.Regular (GA.upSet S I)) (0 : GA.E A.lab (Finset.univ \ GA.upSet S I))
      (ContinuousMap.id (A.Regular (GA.upSet S I))) (glueC A S I) (fun _ h => h) hglue hβ
      (GA.regDim (A.restrict S g) I)
      (GA.dimE (A.restrict S g).lab (Finset.univ \ I) +
        GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) χ
      (HA.pointCross R u.leibniz (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))
        (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (GA.dimE (A.restrict S g).lab (Finset.univ \ I))
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (bb ⊗ₜ[R] v'))
    erw [pointMap_id' R _ _ _ χ] at hQ
    have hstep : HEq (HA.pointMap R
          (y, ((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
            (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
          ((y, 0) : SliceSpace A (GA.upSet S I))
          (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I) +
            GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) β hβ
          (HA.pointMap R
            ((y, (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))),
              (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
            (y, ((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
              (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) _ α hα
            (HA.pointCross R u.leibniz
              (y, (0 : GA.E (A.lab.restrict S) (Finset.univ \ I)))
              (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))
              (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (HA.pointCross R u.leibniz y (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))
                (GA.regDim (A.restrict S g) I)
                (GA.dimE (A.restrict S g).lab (Finset.univ \ I)) (χ ⊗ₜ[R] bb) ⊗ₜ[R] v'))))
        (HA.pointMap R
          (y, ((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
            (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
          ((y, 0) : SliceSpace A (GA.upSet S I))
          (GA.regDim (A.restrict S g) I + (GA.dimE (A.restrict S g).lab (Finset.univ \ I) +
            GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) β hβ
          (HA.pointCross R u.leibniz y
            ((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
              (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
            (GA.regDim (A.restrict S g) I)
            (GA.dimE (A.restrict S g).lab (Finset.univ \ I) +
              GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (χ ⊗ₜ[R] HA.pointCross R u.leibniz
              (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))
              (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (GA.dimE (A.restrict S g).lab (Finset.univ \ I))
              (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (bb ⊗ₜ[R] v')))) := by
      refine GA.UniversalIdent.heq_pointMap rfl rfl _ _ _ (Nat.add_assoc _ _ _) ?_
      rw [hassoc]
      exact relCast_heq_pointH R _ (Nat.add_assoc _ _ _).symm _
    refine hstep.trans ((heq_of_eq hQ).trans ?_)
    have hv : HEq (HA.pointMap R
          ((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
            (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
          (0 : GA.E A.lab (Finset.univ \ GA.upSet S I))
          (GA.dimE (A.restrict S g).lab (Finset.univ \ I) +
            GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (glueC A S I) hglue
          (HA.pointCross R u.leibniz (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))
            (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (GA.dimE (A.restrict S g).lab (Finset.univ \ I))
            (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (bb ⊗ₜ[R] v')))
        (vOf A R u hII' n v') := by
      let eD : C(GA.E (A.lab.restrict S) (Finset.univ \ I),
          GA.E A.lab (GA.upSet S Finset.univ \ GA.upSet S I)) :=
        ⟨GA.eDown A.lab I Finset.univ,
          (GA.eDown A.lab I Finset.univ).continuous⟩
      have heD : Set.MapsTo eD {(0 : GA.E (A.lab.restrict S) (Finset.univ \ I))}ᶜ {0}ᶜ :=
        GA.UniversalIdent.eDown_mapsTo I Finset.univ
      have hid : Set.MapsTo (ContinuousMap.id
            (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
          {(0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))}ᶜ {0}ᶜ :=
        fun _ h => h
      let ps : C(GA.E A.lab (GA.upSet S Finset.univ \ GA.upSet S I) ×
            GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
          GA.E A.lab (Finset.univ \ GA.upSet S I)) :=
        ⟨psiE A hII', (psiE A hII').continuous⟩
      have hps : Set.MapsTo ps
          {((0 : GA.E A.lab (GA.upSet S Finset.univ \ GA.upSet S I)),
            (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ {0}ᶜ :=
        psiE_mapsTo A hII'
      have hpair : Set.MapsTo (ContinuousMap.prodMap eD (ContinuousMap.id
            (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
          {((0 : GA.E (A.lab.restrict S) (Finset.univ \ I)),
            (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ
          {((0 : GA.E A.lab (GA.upSet S Finset.univ \ GA.upSet S I)),
            (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))}ᶜ := by
        intro m hm' h0
        apply hm'
        have h1 : eD m.1 = 0 := congrArg Prod.fst h0
        have h2 : m.2 = 0 := congrArg Prod.snd h0
        have h3 : m.1 = 0 := by
          by_contra hne
          exact heD hne h1
        exact Prod.ext h3 h2
      have hcomp : glueC A S I = ps.comp (ContinuousMap.prodMap eD (ContinuousMap.id _)) :=
        ContinuousMap.ext fun m => glue_psiE A S I m.1 m.2
      have hnat := HA.Impl.LocalCross.pointCross_natural R u.leibniz
        (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))
        (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (0 : GA.E A.lab (GA.upSet S Finset.univ \ GA.upSet S I))
        (0 : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        eD (ContinuousMap.id _) heD hid hpair
        (GA.dimE (A.restrict S g).lab (Finset.univ \ I))
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) bb v'
      rw [pointMap_id' R _ _ hid v'] at hnat
      rw [GA.UniversalIdent.pointMap_congr _ _ _ hcomp _ (hps.comp hpair),
        HA.Impl.LocalCross.pointMap_comp R _ _ _ _ _ _ hpair hps, hnat]
      have hn' : HEq (HA.pointMap R (0 : GA.E (A.lab.restrict S) (Finset.univ \ I))
          (0 : GA.E A.lab (GA.upSet S Finset.univ \ GA.upSet S I))
          (GA.dimE (A.restrict S g).lab (Finset.univ \ I)) eD heD bb) n := by
        have k := GA.UniversalIdent.rhoN_heq (A := A) (R := R) I Finset.univ bb
        have e : GA.UniversalIdent.rhoN (A := A) (R := R) I Finset.univ bb = n :=
          LinearEquiv.apply_symm_apply _ _
        rw [e] at k
        exact k.symm
      unfold vOf
      refine GA.UniversalIdent.heq_pointMap rfl rfl _ _ _ ?_ ?_
      · rw [dim_split A hII']
        exact congrArg (fun k => k + _)
          (GA.UniversalIdent.dimE_sdiff' (A := A) I Finset.univ)
      · refine HEq.trans ?_ (degCast_heq' R _ _ _).symm
        exact pointCross_heq' R u.leibniz rfl rfl
          (GA.UniversalIdent.dimE_sdiff' (A := A) I Finset.univ) rfl hn' HEq.rfl
    have hχ : HEq χ ((eqToHom (GA.chartLine_of_not_bd A (GA.upSet S I) y hyA R)).hom (η w₂)) := by
      refine (GA.UniversalIdent.heq_eqToHom _ _).trans (HEq.trans ?_
        (GA.UniversalIdent.heq_eqToHom _ _).symm)
      have e : obsReindex A.lab S I R w₁ = w₂ := LinearEquiv.apply_symm_apply _ _
      rw [e]
      exact GA.UniversalIdent.kap_symm_heq g I y (η w₂)
    refine pointCross_heq' R u.leibniz rfl rfl (GA.UniversalIdent.regDim_r g I) ?_ hχ hv
    rw [dim_split A hII']
    exact congrArg (fun k => k + _) (GA.UniversalIdent.dimE_sdiff' (A := A) I Finset.univ)

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct
end

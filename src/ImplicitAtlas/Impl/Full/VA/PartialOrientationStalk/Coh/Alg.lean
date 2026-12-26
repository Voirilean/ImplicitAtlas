import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Geometry
import ImplicitAtlas.Impl.Full.HA.PointCrossAssoc.Basic
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic

/-!
# Algebra of the coefficient line and of the normal factor

Evaluation of fixed twisted chains on the obstruction line, the action of the groups trivial on
`I`, and the associativity of the obstruction line decompositions.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.NormalProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Evaluation on the coefficient line -/

section Eval
variable (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0, 0} ι) (J : Finset ι)
  (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C))

theorem evalChains_apply (ω : GA.ObsLine L J R) (n : ℕ) (z : (fixedChains R L J C ρ).X n) :
    ((evalChains L J C ρ ω).f n).hom z =
      TensorProduct.rid R (C.X n)
        (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
          (fixedVal R L J C ρ n z)) := rfl

theorem evalChains_fixedMap (D : ChainComplex (ModuleCat.{0} R) ℕ)
    (σ : GA.Gamma L J → (D ⟶ D)) (f : C ⟶ D) (hf : ∀ g, ρ g ≫ f = f ≫ σ g)
    (ω : GA.ObsLine L J R) :
    fixedMap R L J C ρ D σ f hf ≫ evalChains L J D σ ω = evalChains L J C ρ ω ≫ f := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  change ((evalChains L J D σ ω).f n).hom (((fixedMap R L J C ρ D σ f hf).f n).hom z) =
    (f.f n).hom (((evalChains L J C ρ ω).f n).hom z)
  rw [evalChains_apply, evalChains_apply, fixedMap_val]
  generalize fixedVal R L J C ρ n z = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c φ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The evaluation is invariant under the diagonal action. -/
theorem evalChains_act (ω : GA.ObsLine L J R) (g : GA.Gamma L J) :
    evalChains L J C ρ ω =
      evalChains L J C ρ ((GA.obsLineAction (R := R) L J g⁻¹).hom ω) ≫ ρ g := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  change ((evalChains L J C ρ ω).f n).hom z =
    ((ρ g).f n).hom (((evalChains L J C ρ
      ((GA.obsLineAction (R := R) L J g⁻¹).hom ω)).f n).hom z)
  rw [evalChains_apply, evalChains_apply]
  conv_lhs => rw [← fixedVal_invariant R L J C ρ n z g]
  generalize fixedVal R L J C ρ n z = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c φ =>
    change TensorProduct.rid R (C.X n)
        (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
          (((ρ g).f n).hom c ⊗ₜ[R] dualObs R L J g φ)) = _
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem evalChains_smul (ω : GA.ObsLine L J R) (r : R) (n : ℕ)
    (c : (fixedChains R L J C ρ).homology n) :
    (HomologicalComplex.homologyMap (evalChains L J C ρ (r • ω)) n).hom c =
      r • (HomologicalComplex.homologyMap (evalChains L J C ρ ω) n).hom c := by
  obtain ⟨z, rfl⟩ := HA.LocalProduct.class_surjective (fixedChains R L J C ρ) n c
  have hπ : ∀ (f : fixedChains R L J C ρ ⟶ C),
      (HomologicalComplex.homologyMap f n).hom
          (((fixedChains R L J C ρ).homologyπ n).hom z) =
        (C.homologyπ n).hom ((HomologicalComplex.cyclesMap f n).hom z) := fun f =>
    congrArg (fun m => m.hom z) (HomologicalComplex.homologyπ_naturality f n)
  have hi : ∀ (f : fixedChains R L J C ρ ⟶ C),
      (C.iCycles n).hom ((HomologicalComplex.cyclesMap f n).hom z) =
        (f.f n).hom (((fixedChains R L J C ρ).iCycles n).hom z) := fun f =>
    congrArg (fun m => m.hom z) (HomologicalComplex.cyclesMap_i f n)
  have e : (HomologicalComplex.cyclesMap (evalChains L J C ρ (r • ω)) n).hom z =
      r • (HomologicalComplex.cyclesMap (evalChains L J C ρ ω) n).hom z := by
    refine (ModuleCat.mono_iff_injective (C.iCycles n)).1 inferInstance ?_
    rw [map_smul, hi, hi, evalChains_apply, evalChains_apply, map_smul]
    generalize fixedVal R L J C ρ n _ = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul c φ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
      change (r • (Module.Dual.eval R (GA.ObsLine L J R) ω) φ) • c = _
      rw [smul_assoc]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  rw [hπ, hπ, e, map_smul]

end Eval

/-! ## Casts of degrees and the point cross product -/

section Cross
variable (R : Type) [CommRing R]

/-- Change of the total degree along an equality. -/
def degCast {Y : Type} [TopologicalSpace Y] (y : Y) {r s : ℕ} (h : r = s) :
    pointH R y r ≃ₗ[R] pointH R y s := by
  subst h
  exact LinearEquiv.refl R _

theorem degCast_rfl {Y : Type} [TopologicalSpace Y] (y : Y) (r : ℕ) (a : pointH R y r) :
    degCast R y (rfl : r = r) a = a := rfl

theorem pointMap_degCast {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (y : Y) (z : Z)
    {r s : ℕ} (h : r = s) (f : C(Y, Z)) (hf : MapsTo f {y}ᶜ {z}ᶜ) (a : pointH R y r) :
    pointMap R y z s f hf (degCast R y h a) = degCast R z h (pointMap R y z r f hf a) := by
  subst h
  rfl

theorem inverseCross_symm_tmul (l : HA.RelativeShuffleLeibniz R) {U V : Type}
    [TopologicalSpace U] [TopologicalSpace V] (x : U) (v : V) (r m n : ℕ) (hr : r = m + n)
    (hb : Function.Bijective (HA.pointCross R l x v m n)) (a : pointH R x m)
    (b : pointH R v n) :
    (inverseCross R l (x, v) x v rfl r m n hr hb).symm (a ⊗ₜ[R] b) =
      degCast R (x, v) hr.symm (HA.pointCross R l x v m n (a ⊗ₜ[R] b)) := by
  subst hr
  rfl

/-- The point cross product of a regular interior point with the origin of an obstruction
space is bijective. -/
theorem pointCross_reg_bijective (l : HA.RelativeShuffleLeibniz R) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι) (y : A.Regular I)
    (hy : y.val ∉ A.charts.bd I) :
    Function.Bijective (HA.pointCross R l y (0 : GA.E A.lab J) (GA.regDim A I)
      (GA.dimE A.lab J)) := by
  obtain ⟨e, he⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.interior_chart A I y hy
  have hn : Module.finrank ℝ (GA.E A.lab J) = GA.dimE A.lab J := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort J (fun a => A.lab.dim a)
  let f : GA.E A.lab J ≃L[ℝ] EuclideanSpace ℝ (Fin (GA.dimE A.lab J)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hn, finrank_euclideanSpace_fin])
  haveI : T2Space (A.Regular I) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg I})
  exact ImplicitAtlas.Full.HA.Impl.LocalCross.pointCrossLocalIso R l y (0 : GA.E A.lab J) _ _ e
    f.toHomeomorph.toPartialHomeomorph he trivial

end Cross

/-! ## Scalars on a free line -/

theorem end_line_scalar {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (e : R ≃ₗ[R] M) (f : M →ₗ[R] M) : ∀ m, f m = (e.symm (f (e 1))) • m := by
  intro m
  have hm : m = (e.symm m) • e 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  conv_lhs => rw [hm, map_smul]
  conv_rhs => rw [hm]
  rw [smul_smul, mul_comm, ← smul_smul]
  congr 1
  rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

/-! ## The obstruction line -/

section Obs
variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (u : GA.NormalProductLaws A R)

theorem coords_symm_zero (I J : Finset ι) (h : I ⊆ J) :
    (coordinates A.lab h).symm (0, 0) = 0 := by
  rw [← coordinates_zero A.lab h, Homeomorph.symm_apply_apply]

/-- `pointMap` of the inverse coordinates of the splitting. -/
def coordsSymm (I J : Finset ι) (h : I ⊆ J) (n : ℕ) :
    pointH R ((0 : GA.E A.lab I), (0 : GA.E A.lab (J \ I))) n →ₗ[R]
      pointH R (0 : GA.E A.lab J) n :=
  pointMap R _ _ n ⟨(coordinates A.lab h).symm, (coordinates A.lab h).symm.continuous⟩
    (fun w hw e => hw (by
      have e' : (coordinates A.lab h).symm w = 0 := e
      rw [← coords_symm_zero A I J h] at e'
      exact (coordinates A.lab h).symm.injective e'))

theorem obsDecomposition_symm_tmul (I J : Finset ι) (h : I ⊆ J)
    (a : GA.ObsLine A.lab I R) (b : GA.ObsLine A.lab (J \ I) R) :
    (GA.obsDecomposition A R u I J h).symm (a ⊗ₜ[R] b) =
      coordsSymm R A I J h (GA.dimE A.lab J)
        (degCast R ((0 : GA.E A.lab I), (0 : GA.E A.lab (J \ I))) (sum_dim A.lab h).symm
          (HA.pointCross R u.leibniz (0 : GA.E A.lab I) (0 : GA.E A.lab (J \ I))
            (GA.dimE A.lab I) (GA.dimE A.lab (J \ I)) (a ⊗ₜ[R] b))) := by
  have key : ∀ (w : GA.E A.lab I × GA.E A.lab (J \ I))
      (hw : w = (0, 0)) (z : pointH R w (GA.dimE A.lab J)),
      (inverseCross R u.leibniz w (0 : GA.E A.lab I) (0 : GA.E A.lab (J \ I)) hw
          (GA.dimE A.lab J) (GA.dimE A.lab I) (GA.dimE A.lab (J \ I)) (sum_dim A.lab h)
          (u.obs I J h)).symm (a ⊗ₜ[R] b) = z →
        pointMap R w (0 : GA.E A.lab J) (GA.dimE A.lab J)
            ⟨(coordinates A.lab h).symm, (coordinates A.lab h).symm.continuous⟩
            (fun v hv e => hv (by
              have e' : (coordinates A.lab h).symm v = 0 := e
              rw [← coords_symm_zero A I J h, ← hw] at e'
              exact (coordinates A.lab h).symm.injective e')) z =
          coordsSymm R A I J h (GA.dimE A.lab J)
            (degCast R ((0 : GA.E A.lab I), (0 : GA.E A.lab (J \ I))) (sum_dim A.lab h).symm
              (HA.pointCross R u.leibniz (0 : GA.E A.lab I) (0 : GA.E A.lab (J \ I))
                (GA.dimE A.lab I) (GA.dimE A.lab (J \ I)) (a ⊗ₜ[R] b))) := by
    intro w hw z hz
    subst hw
    rw [inverseCross_symm_tmul] at hz
    rw [← hz]
    rfl
  unfold GA.obsDecomposition
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  exact key _ (coordinates_zero A.lab h) _ rfl

end Obs

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh

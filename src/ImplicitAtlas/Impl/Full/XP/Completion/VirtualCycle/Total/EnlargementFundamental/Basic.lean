import ImplicitAtlas.Specs.Full.VA.VirtualTotal
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.VA.ExteriorDeformationProduct.Basic

/-!
The fundamental classes of the old and the new obstruction coordinates multiply to the
fundamental class of the whole obstruction space.
Pardon, arXiv:1309.2370v6, Definition 4.2.4 and (4.2.13)–(4.2.14).

The witness is the product chain of the two representatives. After the fixed-chain
inclusion it equals one pure tensor: the product cycle of two cycles representing bases
of the old and new orientation lines, times the product of the dual bases. Closedness and
the evaluation on the orientation line both follow from this identity.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementFundamental

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

section Line

variable {R : Type} [CommRing R] {T : Type} [AddCommGroup T] [Module R T] (α : T ≃ₗ[R] R)

/-- Every vector of a free line is its coordinate times the basis vector. -/
theorem line_expand (v : T) : v = α v • α.symm 1 := by
  apply α.injective
  rw [map_smul, α.apply_symm_apply, smul_eq_mul, mul_one]

include α in
/-- A functional with value one on `t` reconstructs every vector of a free line. -/
theorem line_reconstruct (φ : Module.Dual R T) (t : T) (h : φ t = 1) (v : T) :
    φ v • t = v := by
  apply α.injective
  have e1 : α t * φ (α.symm 1) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← line_expand α t, h]
  have e2 : φ v = α v * φ (α.symm 1) := by
    rw [← smul_eq_mul, ← map_smul, ← line_expand α v]
  rw [map_smul, smul_eq_mul, e2, mul_assoc, mul_comm (φ (α.symm 1)), e1, mul_one]

/-- A tensor with coefficient in the dual of a free line is its contraction with the basis
vector, tensored with the dual basis. -/
theorem split_line {M : Type} [AddCommGroup M] [Module R M] (z : M ⊗[R] Module.Dual R T) :
    TensorProduct.rid R M (TensorProduct.map LinearMap.id (Module.Dual.eval R T (α.symm 1)) z)
      ⊗ₜ[R] (α.toLinearMap : Module.Dual R T) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x l =>
    have hl : l (α.symm 1) • (α.toLinearMap : Module.Dual R T) = l := by
      apply LinearMap.ext
      intro v
      conv_rhs => rw [line_expand α v]
      rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
      exact mul_comm _ _
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      Module.Dual.eval_apply, TensorProduct.smul_tmul, hl]
  | add x y hx hy => rw [map_add, map_add, TensorProduct.add_tmul, hx, hy]

end Line

/-- A chain with vanishing differential is the inclusion of a cycle. -/
theorem exists_cycle (R : Type) [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (X : K.X n) (hX : (K.d n ((ComplexShape.down ℕ).next n)).hom X = 0) :
    ∃ c : K.cycles n, (K.iCycles n).hom c = X := by
  let k : ModuleCat.of R R ⟶ K.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X n) X)
  have hk : k ≫ K.d n ((ComplexShape.down ℕ).next n) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    show (K.d n ((ComplexShape.down ℕ).next n)).hom ((1 : R) • X) = 0
    rw [one_smul]
    exact hX
  refine ⟨(K.liftCycles k _ rfl hk).hom (1 : R), ?_⟩
  refine (congrArg (fun m => m.hom (1 : R)) (K.liftCycles_i k _ rfl hk)).trans ?_
  show (1 : R) • X = X
  exact one_smul _ _

section Main

variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
  (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S]

/-- The fixed-chain inclusion of a product chain, in every bidegree. -/
theorem fixedVal_chainProduct (p q : ℕ)
    (x : (vectorChains R (L.restrict S) Finset.univ).X p)
    (y : (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q) :
    fixedVal R L Finset.univ (vectorPair R L Finset.univ) (vectorAction R L Finset.univ)
        (p + q) (vectorChainProduct R L S p q x y) =
      HA.shiftSign R ((GA.dimE (L.restrict S) Finset.univ : ℤ) *
          ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q : ℤ))) •
        DeformationProduct.rawPair R L S ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
          ({0}ᶜ : Set (GA.E L Finset.univ)) (ExteriorDual.prodMapC (adjoinEquiv L S))
          (ExteriorDual.prod_mapsTo (adjoinEquiv L S)) p q
          (fixedVal R (L.restrict S) Finset.univ (vectorPair R (L.restrict S) Finset.univ)
            (vectorAction R (L.restrict S) Finset.univ) p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
            (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (vectorAction R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q y) :=
  DeformationProduct.productMap_component R L S _ _ _ _ _ _ _ _ _ _ _ _ _ p q x y

/-- The twisted product of two pure tensors. -/
theorem rawPair_tmul (p q : ℕ) (x : (vectorPair R (L.restrict S) Finset.univ).X p)
    (y : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q)
    (u : Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))
    (v : Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) :
    DeformationProduct.rawPair R L S ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
        ({0}ᶜ : Set (GA.E L Finset.univ)) (ExteriorDual.prodMapC (adjoinEquiv L S))
        (ExteriorDual.prod_mapsTo (adjoinEquiv L S)) p q (x ⊗ₜ[R] u) (y ⊗ₜ[R] v) =
      ((HA.pairMap R _ _ (ExteriorDual.prodMapC (adjoinEquiv L S))
          (ExteriorDual.prod_mapsTo (adjoinEquiv L S))).f (p + q)).hom
        (HA.relativeShuffle R ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
          ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q x y)
        ⊗ₜ[R] adjoinDual L R S u v := by
  change TensorProduct.map _ LinearMap.id
    (adjoinRaw L R S ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ)) p q
      (x ⊗ₜ[R] u) (y ⊗ₜ[R] v)) = _
  rw [adjoinRaw_tmul]
  rfl

theorem core : EnlargementFundamentalStatement R L S := by
  intro _ a b ha hb
  obtain ⟨α⟩ := PartialPurity.obsLine_free (L.restrict S) Finset.univ R
  obtain ⟨β⟩ := PartialPurity.obsLine_free L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R
  obtain ⟨γ⟩ := PartialPurity.obsLine_free L Finset.univ R
  -- cycles of the two pairs representing the chosen bases
  let x := (HomologicalComplex.cyclesMap
    (vectorEval R (L.restrict S) Finset.univ (α.symm 1))
    (GA.dimE (L.restrict S) Finset.univ)).hom a
  let y := (HomologicalComplex.cyclesMap
    (vectorEval R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) (β.symm 1))
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom b
  have hx : ((vectorPair R (L.restrict S) Finset.univ).homologyπ
      (GA.dimE (L.restrict S) Finset.univ)).hom x = α.symm 1 := by
    refine Eq.trans ?_ (ha (α.symm 1))
    exact (congrArg (fun k => k.hom a) (HomologicalComplex.homologyπ_naturality
      (vectorEval R (L.restrict S) Finset.univ (α.symm 1))
      (GA.dimE (L.restrict S) Finset.univ))).symm
  have hy : ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y = β.symm 1 := by
    refine Eq.trans ?_ (hb (β.symm 1))
    exact (congrArg (fun k => k.hom b) (HomologicalComplex.homologyπ_naturality
      (vectorEval R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) (β.symm 1))
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))).symm
  have hA : fixedVal R (L.restrict S) Finset.univ (vectorPair R (L.restrict S) Finset.univ)
        (vectorAction R (L.restrict S) Finset.univ) (GA.dimE (L.restrict S) Finset.univ)
        (((vectorChains R (L.restrict S) Finset.univ).iCycles _).hom a) =
      ((vectorPair R (L.restrict S) Finset.univ).iCycles _).hom x ⊗ₜ[R]
        (α.toLinearMap : Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)) := by
    have ix : ((vectorPair R (L.restrict S) Finset.univ).iCycles
          (GA.dimE (L.restrict S) Finset.univ)).hom x =
        ((vectorEval R (L.restrict S) Finset.univ (α.symm 1)).f
          (GA.dimE (L.restrict S) Finset.univ)).hom
          (((vectorChains R (L.restrict S) Finset.univ).iCycles _).hom a) :=
      congrArg (fun k => k.hom a) (HomologicalComplex.cyclesMap_i
        (vectorEval R (L.restrict S) Finset.univ (α.symm 1))
        (GA.dimE (L.restrict S) Finset.univ))
    rw [ix]
    exact (split_line α _).symm
  have hB : fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
        (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (vectorAction R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (((vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom b) =
      ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom y ⊗ₜ[R]
        (β.toLinearMap : Module.Dual R
          (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) := by
    have iy : ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles
          (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y =
        ((vectorEval R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) (β.symm 1)).f
          (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom
          (((vectorChains R L
            (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom b) :=
      congrArg (fun k => k.hom b) (HomologicalComplex.cyclesMap_i
        (vectorEval R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) (β.symm 1))
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
    rw [iy]
    exact (split_line β _).symm
  -- the product cycle and the product of the dual bases
  let z := ExteriorDual.prodCycle R (adjoinEquiv L S) (GA.dimE (L.restrict S) Finset.univ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (GA.dimE L Finset.univ)
    (adjoin_dimE L S) x y
  let φ : Module.Dual R (GA.ObsLine L Finset.univ R) :=
    adjoinDual L R S α.toLinearMap β.toLinearMap
  have hφ : φ (((vectorPair R L Finset.univ).homologyπ (GA.dimE L Finset.univ)).hom z) = 1 := by
    refine (ExteriorDual.prodDual_apply R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S)
      (finrank_obstruction _ _) (finrank_obstruction _ _) α.toLinearMap β.toLinearMap
      x y).trans ?_
    refine (congrArg₂ (fun s t => α s * β t) hx hy).trans ?_
    rw [α.apply_symm_apply, β.apply_symm_apply, mul_one]
  have hz : ((vectorPair R L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom z =
      HA.relCast R (congrArg (vectorPair R L Finset.univ).X (adjoin_dimE L S))
        (((HA.pairMap R _ _ (ExteriorDual.prodMapC (adjoinEquiv L S))
            (ExteriorDual.prod_mapsTo (adjoinEquiv L S))).f
              (GA.dimE (L.restrict S) Finset.univ +
                GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom
          (HA.relativeShuffle R ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
            ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
            (GA.dimE (L.restrict S) Finset.univ)
            (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (((vectorPair R (L.restrict S) Finset.univ).iCycles _).hom x)
            (((vectorPair R L
              (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom y))) :=
    ExteriorDual.prodCycle_rep R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) x y
  obtain ⟨X, hXdef⟩ : ∃ X : (vectorChains R L Finset.univ).X (GA.dimE L Finset.univ),
      X = HA.relCast R (congrArg (vectorChains R L Finset.univ).X (adjoin_dimE L S))
        (vectorChainProduct R L S _ _
          (((vectorChains R (L.restrict S) Finset.univ).iCycles _).hom a)
          (((vectorChains R L
            (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom b)) :=
    ⟨_, rfl⟩
  have sign : HA.shiftSign R (0 : ℤ) = 1 := by
    simp [HA.shiftSign, HA.parityOf]
  -- the only identity needed: the product chain is one pure tensor
  have hX : fixedVal R L Finset.univ (vectorPair R L Finset.univ)
        (vectorAction R L Finset.univ) (GA.dimE L Finset.univ) X =
      ((vectorPair R L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom z ⊗ₜ[R] φ := by
    rw [hXdef]
    refine (DeformationProduct.fixedVal_relCast R L Finset.univ (vectorPair R L Finset.univ)
      (vectorAction R L Finset.univ) (adjoin_dimE L S) _).trans ?_
    rw [fixedVal_chainProduct, sub_self, mul_zero, sign, one_smul, hA, hB, rawPair_tmul,
      TensorProduct.map_tmul, hz]
    rfl
  have hd : ((vectorChains R L Finset.univ).d (GA.dimE L Finset.univ)
      ((ComplexShape.down ℕ).next (GA.dimE L Finset.univ))).hom X = 0 := by
    apply fixedVal_injective R L Finset.univ (vectorPair R L Finset.univ)
      (vectorAction R L Finset.univ)
    rw [map_zero]
    change TensorProduct.map ((vectorPair R L Finset.univ).d (GA.dimE L Finset.univ)
        ((ComplexShape.down ℕ).next (GA.dimE L Finset.univ))).hom LinearMap.id
      (fixedVal R L Finset.univ (vectorPair R L Finset.univ)
        (vectorAction R L Finset.univ) (GA.dimE L Finset.univ) X) = 0
    rw [hX, TensorProduct.map_tmul]
    have closed : ((vectorPair R L Finset.univ).d (GA.dimE L Finset.univ)
          ((ComplexShape.down ℕ).next (GA.dimE L Finset.univ))).hom
        (((vectorPair R L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom z) = 0 :=
      congrArg (fun k => k.hom z) ((vectorPair R L Finset.univ).iCycles_d
        (GA.dimE L Finset.univ) ((ComplexShape.down ℕ).next (GA.dimE L Finset.univ)))
    rw [closed, TensorProduct.zero_tmul]
  obtain ⟨c, hc⟩ := exists_cycle R (vectorChains R L Finset.univ) (GA.dimE L Finset.univ) X hd
  refine ⟨c, hc.trans hXdef, fun v => ?_⟩
  have ic : (HomologicalComplex.cyclesMap (vectorEval R L Finset.univ v)
      (GA.dimE L Finset.univ)).hom c = φ v • z := by
    apply (ModuleCat.mono_iff_injective
      ((vectorPair R L Finset.univ).iCycles (GA.dimE L Finset.univ))).mp inferInstance
    rw [map_smul]
    refine (congrArg (fun m => m.hom c) (HomologicalComplex.cyclesMap_i
      (vectorEval R L Finset.univ v) (GA.dimE L Finset.univ))).trans ?_
    change ((vectorEval R L Finset.univ v).f (GA.dimE L Finset.univ)).hom
      (((vectorChains R L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom c) = _
    rw [hc]
    change TensorProduct.rid R _ (TensorProduct.map LinearMap.id
      (Module.Dual.eval R (GA.ObsLine L Finset.univ R) v)
      (fixedVal R L Finset.univ (vectorPair R L Finset.univ)
        (vectorAction R L Finset.univ) (GA.dimE L Finset.univ) X)) = _
    rw [hX, TensorProduct.map_tmul, TensorProduct.rid_tmul]
    rfl
  refine (congrArg (fun m => m.hom c) (HomologicalComplex.homologyπ_naturality
    (vectorEval R L Finset.univ v) (GA.dimE L Finset.univ))).trans ?_
  change ((vectorPair R L Finset.univ).homologyπ (GA.dimE L Finset.univ)).hom
    ((HomologicalComplex.cyclesMap (vectorEval R L Finset.univ v)
      (GA.dimE L Finset.univ)).hom c) = v
  rw [ic, map_smul]
  exact line_reconstruct γ φ _ hφ v

end Main

/-- Fourth conjunct of `VirtualTotalStatement`. -/
theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
    ∀ (S : Set ι) [Fintype ↥S], GA.RestrictionValid A S →
      EnlargementFundamentalStatement R A.lab S := by
  intro X _ _ _ ι _ _ d A R _ _ S _ _
  exact core R A.lab S

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementFundamental
end

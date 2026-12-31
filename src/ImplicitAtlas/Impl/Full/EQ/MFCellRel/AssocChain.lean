import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocAlg
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdStep
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ExternalNatural
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.Basic

/-! Pardon, arXiv:1309.2370v6, §7.3: associativity of the product steps as an identity of chain
maps between the regraded fixed chain complexes. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace
  (Matching timesRight timesLeft)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc (assocData prodAssocLaw)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {R : Type} [CommRing R]

/-- A square of chain maps commutes with the associator up to `s` when it does so on pure
tensors. -/
theorem assoc_ext {A B C D E G : HA.ComplexOf R} (F12 : HA.tensorCx A B ⟶ D)
    (F3 : HA.tensorCx D C ⟶ G) (F23 : HA.tensorCx B C ⟶ E) (F1 : HA.tensorCx A E ⟶ G) (s : R)
    (h : ∀ (m i j k : ℤ) (hn : i + j + k = m) (x : A.X i) (y : B.X j) (z : C.X k),
      (F3.f m).hom (HA.tensorIn D C m (i + j) k hn
          ((F12.f (i + j)).hom (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y)) ⊗ₜ[R] z)) =
        s • (F1.f m).hom (HA.tensorIn A E m i (j + k) (by omega)
          (x ⊗ₜ[R] (F23.f (j + k)).hom (HA.tensorIn B C (j + k) j k rfl (y ⊗ₜ[R] z))))) :
    HA.tensorMap F12 (𝟙 C) ≫ F3 =
      s • ((assocIso A B C).hom ≫ HA.tensorMap (𝟙 A) F23 ≫ F1) := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  change (F3.f m).hom (HA.tensorMapAux F12 (𝟙 C) m w) =
    s • (F1.f m).hom (HA.tensorMapAux (𝟙 A) F23 m (((assocIso A B C).hom.f m).hom w))
  refine left_induction (A := A) (B := B) (C := C) (n := m)
    (P := fun w => (F3.f m).hom (HA.tensorMapAux F12 (𝟙 C) m w) =
      s • (F1.f m).hom (HA.tensorMapAux (𝟙 A) F23 m (((assocIso A B C).hom.f m).hom w)))
    ?_ ?_ (fun i j k hn x y z => ?_) w
  · simp only [map_zero, smul_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb, smul_add]
  · have hα : ((assocIso A B C).hom.f m).hom
        (HA.tensorIn (HA.tensorCx A B) C m (i + j) k hn
          (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
        HA.tensorIn A (HA.tensorCx B C) m i (j + k) (by omega)
          (x ⊗ₜ[R] HA.tensorIn B C (j + k) j k rfl (y ⊗ₜ[R] z)) :=
      assocIso_spec A B C m i j k hn x y z
    beta_reduce
    rw [hα, HA.tensorMapAux_in, HA.tensorMapAux_in]
    exact h m i j k hn x y z

section Assoc
variable {I1 I2 I3 J12 J23 J : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Y3 : MFSet I3}
  {Z12 : MFSet J12} {Z23 : MFSet J23} {Z : MFSet J}
  {A1 A2 A3 B12 B23 B X1 X2 X3 V12 V23 V4 : Type} [TopologicalSpace X1] [TopologicalSpace X2]
  [TopologicalSpace X3] [TopologicalSpace V12] [TopologicalSpace V23] [TopologicalSpace V4]
  {T1 : Set X1} {T2 : Set X2} {T3 : Set X3} {U12 : Set V12} {U23 : Set V23} {U4 : Set V4}
  {ι1 ι2 ι3 ι12 ι23 ι4 : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι2] [Fintype ι2]
  [DecidableEq ι3] [Fintype ι3] [DecidableEq ι12] [Fintype ι12] [DecidableEq ι23]
  [Fintype ι23] [DecidableEq ι4] [Fintype ι4]
  {L1 : GA.Labels.{0,0} ι1} {L2 : GA.Labels.{0,0} ι2} {L3 : GA.Labels.{0,0} ι3}
  {LB12 : GA.Labels.{0,0} ι12} {LB23 : GA.Labels.{0,0} ι23} {LB4 : GA.Labels.{0,0} ι4}
  {N12 N23 N3 N1 : Type} [Fintype N12] [Fintype N23] [Fintype N3] [Fintype N1]
  {M1 : MFPairModel Y1 A1 T1 R} {M2 : MFPairModel Y2 A2 T2 R} {M3 : MFPairModel Y3 A3 T3 R}
  {P12 : MFPairModel Z12 B12 U12 R} {P23 : MFPairModel Z23 B23 U23 R}
  {N4 : MFPairModel Z B U4 R}
  {act1 : GA.Gamma L1 Finset.univ → (M1.C ⟶ M1.C)}
  {act2 : GA.Gamma L2 Finset.univ → (M2.C ⟶ M2.C)}
  {act3 : GA.Gamma L3 Finset.univ → (M3.C ⟶ M3.C)}
  {act12 : GA.Gamma LB12 Finset.univ → (P12.C ⟶ P12.C)}
  {act23 : GA.Gamma LB23 Finset.univ → (P23.C ⟶ P23.C)}
  {act4 : GA.Gamma LB4 Finset.univ → (N4.C ⟶ N4.C)}
  {col1 col2 col3 col12 col23 col4 : ℤ} {ε12 ε23 ε3 ε1 : ℕ → R}
  {μ12 : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z12.toFaceIndex} {h12 : μ12.Valid}
  {μ23 : (Y2.toFaceIndex.prod Y3.toFaceIndex).Hom Z23.toFaceIndex} {h23 : μ23.Valid}
  {ν : (Z12.toFaceIndex.prod Y3.toFaceIndex).Hom Z.toFaceIndex} {hν : ν.Valid}
  {ν' : (Y1.toFaceIndex.prod Z23.toFaceIndex).Hom Z.toFaceIndex} {hν' : ν'.Valid}

/-- Associativity of the product steps on the regraded fixed chain complexes. -/
theorem assoc_chain
    {κ12 : StepData R Z12 Z12 (A1 ⊕ₗ A2) B12 (X1 × X2) V12 (prodSub T1 T2) U12
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace LB12) N12}
    {κ3 : StepData R Z Z (B12 ⊕ₗ A3) B (V12 × X3) V4 (prodSub U12 T3) U4
      ((CellSteps.obsSpace LB12).prod (CellSteps.obsSpace L3)) (CellSteps.obsSpace LB4) N3}
    {κ23 : StepData R Z23 Z23 (A2 ⊕ₗ A3) B23 (X2 × X3) V23 (prodSub T2 T3) U23
      ((CellSteps.obsSpace L2).prod (CellSteps.obsSpace L3)) (CellSteps.obsSpace LB23) N23}
    {κ1 : StepData R Z Z (A1 ⊕ₗ B23) B (X1 × V23) V4 (prodSub T1 U23) U4
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace LB23)) (CellSteps.obsSpace LB4) N1}
    (F12 : ProdStepFormula μ12 h12 L1 L2 LB12 κ12 M1 M2 P12 act1 act2 act12 col1 col2 col12 ε12)
    (F23 : ProdStepFormula μ23 h23 L2 L3 LB23 κ23 M2 M3 P23 act2 act3 act23 col2 col3 col23 ε23)
    (F3 : ProdStepFormula ν hν LB12 L3 LB4 κ3 P12 M3 N4 act12 act3 act4 col12 col3 col4 ε3)
    (F1 : ProdStepFormula ν' hν' L1 LB23 LB4 κ1 M1 P23 N4 act1 act23 act4 col1 col23 col4 ε1)
    (hc : (ν.comp (prodHom κ12.φ (FaceIndex.Hom.id Y3.toFaceIndex))).comp
        (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex)) =
      ((ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κ23.φ)).comp
        (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
          (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex))
    (σ : N12 ⊕ N3 ≃ Empty ⊕ (N23 ⊕ N1))
    (hm : letI := M1.horiz.indexOrder; letI := M2.horiz.indexOrder; letI := M3.horiz.indexOrder
      Matching R
      ((timesRight (A2 := A3) κ12 T3 (CellSteps.obsSpace L3) Z Z
        (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z)).comp κ3)
      ((assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 (CellSteps.obsSpace L1)
        (CellSteps.obsSpace L2) (CellSteps.obsSpace L3) Z Z (FaceIndex.Hom.id Z.toFaceIndex)
        (valid_id Z)).comp
        ((timesLeft (A1 := A1) κ23 T1 (CellSteps.obsSpace L1) Z Z
          (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z)).comp κ1)) σ)
    (s : R)
    (hε : ∀ q r, ε3 r * ε12 q * (-1 : R) ^ (κ12.degree * (r + (CellSteps.obsSpace L3).dim)) =
      s * (ε1 (q + r + κ23.degree) * ε23 r)) :
    HA.tensorMap F12.comp (𝟙 _) ≫ F3.comp =
      s • ((assocIso _ _ _).hom ≫ HA.tensorMap (𝟙 _) F23.comp ≫ F1.comp) := by
  refine assoc_ext F12.comp F3.comp F23.comp F1.comp s fun m i j k h u v z => ?_
  by_cases hi : i ≤ col1
  swap
  · have hu : u = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f u)
        ((HA.regrade_isZero_of_lt R col1 i
          (VA.fixedChains R L1 Finset.univ M1.C act1) (by omega)).eq_of_src (𝟙 _) 0)
    simp only [hu, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  by_cases hj : j ≤ col2
  swap
  · have hv : v = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f v)
        ((HA.regrade_isZero_of_lt R col2 j
          (VA.fixedChains R L2 Finset.univ M2.C act2) (by omega)).eq_of_src (𝟙 _) 0)
    simp only [hv, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  by_cases hk : k ≤ col3
  swap
  · have hz : z = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f z)
        ((HA.regrade_isZero_of_lt R col3 k
          (VA.fixedChains R L3 Finset.univ M3.C act3) (by omega)).eq_of_src (𝟙 _) 0)
    simp only [hz, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = col1 - (p : ℤ) := ⟨(col1 - i).toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = col2 - (q : ℤ) := ⟨(col2 - j).toNat, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = col3 - (r : ℤ) := ⟨(col3 - k).toNat, by omega⟩
  subst h
  obtain ⟨x, rfl⟩ : ∃ x, u = (HA.regradeIso R col1
      (VA.fixedChains R L1 Finset.univ M1.C act1) p).inv.hom x :=
    ⟨(HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1) p).hom.hom u,
      ((HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1)
        p).toLinearEquiv.symm_apply_apply u).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = (HA.regradeIso R col2
      (VA.fixedChains R L2 Finset.univ M2.C act2) q).inv.hom y :=
    ⟨(HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2) q).hom.hom v,
      ((HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2)
        q).toLinearEquiv.symm_apply_apply v).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w, z = (HA.regradeIso R col3
      (VA.fixedChains R L3 Finset.univ M3.C act3) r).inv.hom w :=
    ⟨(HA.regradeIso R col3 (VA.fixedChains R L3 Finset.univ M3.C act3) r).hom.hom z,
      ((HA.regradeIso R col3 (VA.fixedChains R L3 Finset.univ M3.C act3)
        r).toLinearEquiv.symm_apply_apply z).symm⟩
  letI := M1.horiz.indexOrder
  letI := M2.horiz.indexOrder
  letI := M3.horiz.indexOrder
  letI := P12.horiz.indexOrder
  letI := P23.horiz.indexOrder
  letI := N4.horiz.indexOrder
  have d12 := F12.deg_eq
  have d23 := F23.deg_eq
  have d3 := F3.deg_eq
  have d1 := F1.deg_eq
  have hlaw : p + (q + r + κ23.degree) + κ1.degree = p + q + κ12.degree + r + κ3.degree := by
    omega
  set u := (HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1) p).inv.hom x
    with hu
  set v := (HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2) q).inv.hom y
    with hv
  set zz := (HA.regradeIso R col3 (VA.fixedChains R L3 Finset.univ M3.C act3) r).inv.hom w
    with hzz
  -- the two inner products
  set z12 := (F12.comp.f (col1 - (p : ℤ) + (col2 - (q : ℤ)))).hom
    (HA.tensorIn _ _ _ (col1 - (p : ℤ)) (col2 - (q : ℤ)) rfl (u ⊗ₜ[R] v)) with hz12
  set z23 := (F23.comp.f (col2 - (q : ℤ) + (col3 - (r : ℤ)))).hom
    (HA.tensorIn _ _ _ (col2 - (q : ℤ)) (col3 - (r : ℤ)) rfl (v ⊗ₜ[R] zz)) with hz23
  have h12d : col1 - (p : ℤ) + (col2 - (q : ℤ)) =
      col12 - ((p + q + κ12.degree : ℕ) : ℤ) := by push_cast; omega
  have h23d : col2 - (q : ℤ) + (col3 - (r : ℤ)) =
      col23 - ((q + r + κ23.degree : ℕ) : ℤ) := by push_cast; omega
  set w12 := (HA.regradeIso R col12 (VA.fixedChains R LB12 Finset.univ P12.C act12)
    (p + q + κ12.degree)).hom.hom (HA.castX _ h12d z12) with hw12
  set w23 := (HA.regradeIso R col23 (VA.fixedChains R LB23 Finset.univ P23.C act23)
    (q + r + κ23.degree)).hom.hom (HA.castX _ h23d z23) with hw23
  have pF12 : readFixed LB12 P12 act12 (p + q + κ12.degree) w12 =
      ε12 q • canonicalProd R μ12 h12 κ12 (Fintype.equivFin N12).symm p q
        (readFixed L1 M1 act1 p x ⊗ₜ[R] readFixed L2 M2 act2 q y) :=
    F12.pinned (Fintype.equivFin N12).symm p q x y
  have pF23 : readFixed LB23 P23 act23 (q + r + κ23.degree) w23 =
      ε23 r • canonicalProd R μ23 h23 κ23 (Fintype.equivFin N23).symm q r
        (readFixed L2 M2 act2 q y ⊗ₜ[R] readFixed L3 M3 act3 r w) :=
    F23.pinned (Fintype.equivFin N23).symm q r y w
  have w12inv : (HA.regradeIso R col12 (VA.fixedChains R LB12 Finset.univ P12.C act12)
      (p + q + κ12.degree)).inv.hom w12 = HA.castX _ h12d z12 :=
    (HA.regradeIso R col12 (VA.fixedChains R LB12 Finset.univ P12.C act12)
      (p + q + κ12.degree)).toLinearEquiv.symm_apply_apply _
  have w23inv : (HA.regradeIso R col23 (VA.fixedChains R LB23 Finset.univ P23.C act23)
      (q + r + κ23.degree)).inv.hom w23 = HA.castX _ h23d z23 :=
    (HA.regradeIso R col23 (VA.fixedChains R LB23 Finset.univ P23.C act23)
      (q + r + κ23.degree)).toLinearEquiv.symm_apply_apply _
  set t := p + q + κ12.degree + r + κ3.degree with ht
  have hm4 : col1 - (p : ℤ) + (col2 - (q : ℤ)) + (col3 - (r : ℤ)) = col4 - (t : ℤ) := by
    push_cast [ht]; omega
  -- the left composite
  set zL := (F3.comp.f (col1 - (p : ℤ) + (col2 - (q : ℤ)) + (col3 - (r : ℤ)))).hom
    (HA.tensorIn _ _ _ (col1 - (p : ℤ) + (col2 - (q : ℤ))) (col3 - (r : ℤ)) rfl
      (z12 ⊗ₜ[R] zz)) with hzL
  have hm3 : col1 - (p : ℤ) + (col2 - (q : ℤ)) + (col3 - (r : ℤ)) =
      col12 - ((p + q + κ12.degree : ℕ) : ℤ) + (col3 - (r : ℤ)) := by push_cast; omega
  set z3 := (F3.comp.f (col12 - ((p + q + κ12.degree : ℕ) : ℤ) + (col3 - (r : ℤ)))).hom
    (HA.tensorIn _ _ _ (col12 - ((p + q + κ12.degree : ℕ) : ℤ)) (col3 - (r : ℤ)) rfl
      ((HA.regradeIso R col12 (VA.fixedChains R LB12 Finset.univ P12.C act12)
        (p + q + κ12.degree)).inv.hom w12 ⊗ₜ[R] zz)) with hz3
  have h3d : col12 - ((p + q + κ12.degree : ℕ) : ℤ) + (col3 - (r : ℤ)) =
      col4 - (t : ℤ) := by push_cast [ht]; omega
  have pF3 : readFixed LB4 N4 act4 t
      ((HA.regradeIso R col4 (VA.fixedChains R LB4 Finset.univ N4.C act4) t).hom.hom
        (HA.castX _ h3d z3)) =
      ε3 r • canonicalProd R ν hν κ3 (Fintype.equivFin N3).symm (p + q + κ12.degree) r
        (readFixed LB12 P12 act12 (p + q + κ12.degree) w12 ⊗ₜ[R]
          readFixed L3 M3 act3 r w) :=
    F3.pinned (Fintype.equivFin N3).symm (p + q + κ12.degree) r w12 w
  have e3 : z3 = HA.castX _ hm3 zL := by
    rw [hz3, w12inv]
    exact map_in_cast F3.comp hm3 h12d rfl rfl rfl z12 zz
  rw [e3, castX_castX] at pF3
  -- the right composite
  set zR := (F1.comp.f (col1 - (p : ℤ) + (col2 - (q : ℤ)) + (col3 - (r : ℤ)))).hom
    (HA.tensorIn _ _ _ (col1 - (p : ℤ)) (col2 - (q : ℤ) + (col3 - (r : ℤ))) (by omega)
      (u ⊗ₜ[R] z23)) with hzR
  have hm1 : col1 - (p : ℤ) + (col2 - (q : ℤ)) + (col3 - (r : ℤ)) =
      col1 - (p : ℤ) + (col23 - ((q + r + κ23.degree : ℕ) : ℤ)) := by push_cast; omega
  set z1 := (F1.comp.f (col1 - (p : ℤ) + (col23 - ((q + r + κ23.degree : ℕ) : ℤ)))).hom
    (HA.tensorIn _ _ _ (col1 - (p : ℤ)) (col23 - ((q + r + κ23.degree : ℕ) : ℤ)) rfl
      (u ⊗ₜ[R] (HA.regradeIso R col23 (VA.fixedChains R LB23 Finset.univ P23.C act23)
        (q + r + κ23.degree)).inv.hom w23)) with hz1
  have h1d : col1 - (p : ℤ) + (col23 - ((q + r + κ23.degree : ℕ) : ℤ)) =
      col4 - ((p + (q + r + κ23.degree) + κ1.degree : ℕ) : ℤ) := by push_cast; omega
  have pF1 : readFixed LB4 N4 act4 (p + (q + r + κ23.degree) + κ1.degree)
      ((HA.regradeIso R col4 (VA.fixedChains R LB4 Finset.univ N4.C act4)
        (p + (q + r + κ23.degree) + κ1.degree)).hom.hom (HA.castX _ h1d z1)) =
      ε1 (q + r + κ23.degree) • canonicalProd R ν' hν' κ1 (Fintype.equivFin N1).symm p
        (q + r + κ23.degree)
        (readFixed L1 M1 act1 p x ⊗ₜ[R]
          readFixed LB23 P23 act23 (q + r + κ23.degree) w23) :=
    F1.pinned (Fintype.equivFin N1).symm p (q + r + κ23.degree) x w23
  have e1 : z1 = HA.castX _ hm1 zR := by
    rw [hz1, w23inv]
    exact map_in_cast F1.comp hm1 rfl h23d (by omega) rfl u z23
  rw [e1, castX_castX] at pF1
  change zL = s • zR
  apply castX_injective ((HA.regradeFunctor R col4).obj
    (VA.fixedChains R LB4 Finset.univ N4.C act4)) hm4
  apply (HA.regradeIso R col4 (VA.fixedChains R LB4 Finset.univ N4.C act4)
    t).toLinearEquiv.injective
  apply readFixed_injective LB4 N4 act4 t
  show readFixed LB4 N4 act4 t ((HA.regradeIso R col4 _ t).hom.hom (HA.castX _ hm4 zL)) =
    readFixed LB4 N4 act4 t ((HA.regradeIso R col4 _ t).hom.hom (HA.castX _ hm4 (s • zR)))
  rw [map_smul, map_smul, map_smul]
  refine pF3.trans (Eq.symm ?_)
  rw [← readFixed_pairCast hlaw (hm1.trans h1d) hm4, pF1, pF12, pF23]
  have law := LinearMap.congr_fun (prodAssocLaw R T1 T2 T3 (CellSteps.obsSpace L1)
    (CellSteps.obsSpace L2) (CellSteps.obsSpace L3) μ12 h12 κ12 ν hν κ3 μ23 h23 κ23 ν' hν' κ1
    (ν.comp (prodHom κ12.φ (FaceIndex.Hom.id Y3.toFaceIndex)))
    (valid_comp hν (valid_prodHom _ _ κ12.valid (valid_id Y3)))
    (ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κ23.φ))
    (valid_comp hν' (valid_prodHom _ _ (valid_id Y1) κ23.valid))
    (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z) (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z)
    (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z) σ rfl rfl hc hm (Fintype.equivFin N12).symm
    (Fintype.equivFin N3).symm (Fintype.equivFin N23).symm (Fintype.equivFin N1).symm p q r hlaw)
    ((readFixed L1 M1 act1 p x ⊗ₜ[R] readFixed L2 M2 act2 q y) ⊗ₜ[R]
      readFixed L3 M3 act3 r w)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul] at law
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul]
  rw [law]
  simp only [smul_smul]
  congr 1
  linear_combination -(hε q r)

end Assoc

end ImplicitAtlas.Impl.Full.EQ.MFCellRel

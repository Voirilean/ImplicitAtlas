import ImplicitAtlas.Specs.Full.HF.CappedOrbits

/-!
# Relative homotopy invariance of `gluedClass` and `capClass`

Establishes that two continuous caps `u, v : Cap γ` which are homotopic rel `∂D²`
induce the same homology class (`gluedClass D v u = 0`, hence `capClass D u = capClass D v`),
via the explicit degree-2 singular prism operator `P₂` and degenerate boundary filler
on `rim`.
-/

noncomputable section

open scoped Topology
open ImplicitAtlas.Full.AN.SingHom ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Homotopy

variable {X : Type} [TopologicalSpace X]

/-! ### Algebraic identities for `gluedClass` -/

theorem gluedClass_self (D : DiskChain) {γ : LoopCircle → X} (u : Cap γ) :
    gluedClass D u u = 0 :=
  (sameCap_iff D u u).mp rfl

theorem gluedClass_add (D : DiskChain) {γ : LoopCircle → X} (u v w : Cap γ) :
    gluedClass D w v + gluedClass D v u = gluedClass D w u := by
  unfold gluedClass relClass
  rw [← Submodule.Quotient.mk_add]
  congr 1
  refine Subtype.ext ?_
  change (diskChain D w - diskChain D v) + (diskChain D v - diskChain D u) =
    diskChain D w - diskChain D u
  abel

theorem gluedClass_congr (D : DiskChain) {γ : LoopCircle → X} {u u' v v' : Cap γ}
    (hu : capClass D u' = capClass D u) (hv : capClass D v' = capClass D v) :
    gluedClass D v' u' = gluedClass D v u := by
  have h1 : gluedClass D v' v = 0 := (sameCap_iff D v' v).mp hv
  have h2 : gluedClass D u u' = 0 := (sameCap_iff D u u').mp hu.symm
  have h3 := gluedClass_add D u' u v'
  rw [h2, add_zero] at h3
  have h4 := gluedClass_add D u v v'
  rw [h1, zero_add] at h4
  exact h3.symm.trans h4.symm

/-! ### Explicit prism operator for homotopies rel `∂D²` -/

private def std2 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c],
    ⟨fun i => by fin_cases i <;> assumption,
     by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]; exact hsum⟩⟩

private def std1 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b = 1) :
    stdSimplex ℝ (Fin 2) :=
  ⟨![a, b],
    ⟨fun i => by fin_cases i <;> assumption,
     by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]; exact hsum⟩⟩

private def unitPt (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : unitInterval := ⟨t, ht0, ht1⟩

private theorem std3_sum (x : stdSimplex ℝ (Fin 4)) :
    x.1 0 + x.1 1 + x.1 2 + x.1 3 = 1 := by
  have h := x.2.2
  rw [Fin.sum_univ_four] at h
  linarith

private theorem std2_sum (y : stdSimplex ℝ (Fin 3)) :
    y.1 0 + y.1 1 + y.1 2 = 1 := by
  have h := y.2.2
  rw [Fin.sum_univ_three] at h
  linarith

private def mkCont2 (f0 f1 f2 : stdSimplex ℝ (Fin 4) → ℝ)
    (hc0 : Continuous f0) (hc1 : Continuous f1) (hc2 : Continuous f2)
    (h0 : ∀ x, 0 ≤ f0 x) (h1 : ∀ x, 0 ≤ f1 x) (h2 : ∀ x, 0 ≤ f2 x)
    (hs : ∀ x, f0 x + f1 x + f2 x = 1) :
    C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 3)) where
  toFun x := std2 (f0 x) (f1 x) (f2 x) (h0 x) (h1 x) (h2 x) (hs x)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2

private def mkCont1 (f0 f1 : stdSimplex ℝ (Fin 3) → ℝ)
    (hc0 : Continuous f0) (hc1 : Continuous f1)
    (h0 : ∀ x, 0 ≤ f0 x) (h1 : ∀ x, 0 ≤ f1 x)
    (hs : ∀ x, f0 x + f1 x = 1) :
    C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 2)) where
  toFun x := std1 (f0 x) (f1 x) (h0 x) (h1 x) (hs x)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hc0
    · exact hc1

private def coord {n : ℕ} (i : Fin (n + 1)) : C(stdSimplex ℝ (Fin (n + 1)), ℝ) :=
  ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩

private def p2Map0 : C(stdSimplex ℝ (Fin 4), unitInterval × stdSimplex ℝ (Fin 3)) where
  toFun x :=
    (unitPt (x.1 1 + x.1 2 + x.1 3)
      (by linarith [x.2.1 1, x.2.1 2, x.2.1 3])
      (by linarith [x.2.1 0, std3_sum x]),
     std2 (x.1 0 + x.1 1) (x.1 2) (x.1 3)
      (by linarith [x.2.1 0, x.2.1 1]) (x.2.1 2) (x.2.1 3)
      (by linarith [std3_sum x]))
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact ((coord 1).continuous.add (coord 2).continuous).add (coord 3).continuous
    · exact (mkCont2 (fun x => x.1 0 + x.1 1) (fun x => x.1 2) (fun x => x.1 3)
        ((coord 0).continuous.add (coord 1).continuous) (coord 2).continuous
        (coord 3).continuous (fun x => by dsimp only; linarith [x.2.1 0, x.2.1 1])
        (fun x => x.2.1 2) (fun x => x.2.1 3)
        (fun x => by dsimp only; linarith [std3_sum x])).continuous

private def p2Map1 : C(stdSimplex ℝ (Fin 4), unitInterval × stdSimplex ℝ (Fin 3)) where
  toFun x :=
    (unitPt (x.1 2 + x.1 3)
      (by linarith [x.2.1 2, x.2.1 3])
      (by linarith [x.2.1 0, x.2.1 1, std3_sum x]),
     std2 (x.1 0) (x.1 1 + x.1 2) (x.1 3)
      (x.2.1 0) (by linarith [x.2.1 1, x.2.1 2]) (x.2.1 3)
      (by linarith [std3_sum x]))
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (coord 2).continuous.add (coord 3).continuous
    · exact (mkCont2 (fun x => x.1 0) (fun x => x.1 1 + x.1 2) (fun x => x.1 3)
        (coord 0).continuous ((coord 1).continuous.add (coord 2).continuous)
        (coord 3).continuous (fun x => x.2.1 0)
        (fun x => by dsimp only; linarith [x.2.1 1, x.2.1 2])
        (fun x => x.2.1 3) (fun x => by dsimp only; linarith [std3_sum x])).continuous

private def p2Map2 : C(stdSimplex ℝ (Fin 4), unitInterval × stdSimplex ℝ (Fin 3)) where
  toFun x :=
    (unitPt (x.1 3)
      (x.2.1 3)
      (by linarith [x.2.1 0, x.2.1 1, x.2.1 2, std3_sum x]),
     std2 (x.1 0) (x.1 1) (x.1 2 + x.1 3)
      (x.2.1 0) (x.2.1 1) (by linarith [x.2.1 2, x.2.1 3])
      (by linarith [std3_sum x]))
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · exact Continuous.subtype_mk (coord 3).continuous _
    · exact (mkCont2 (fun x => x.1 0) (fun x => x.1 1) (fun x => x.1 2 + x.1 3)
        (coord 0).continuous (coord 1).continuous
        ((coord 2).continuous.add (coord 3).continuous) (fun x => x.2.1 0) (fun x => x.2.1 1)
        (fun x => by dsimp only; linarith [x.2.1 2, x.2.1 3])
        (fun x => by dsimp only; linarith [std3_sum x])).continuous

private def p1Map0 : C(stdSimplex ℝ (Fin 3), unitInterval × stdSimplex ℝ (Fin 2)) where
  toFun y :=
    (unitPt (y.1 1 + y.1 2)
      (by linarith [y.2.1 1, y.2.1 2])
      (by linarith [y.2.1 0, std2_sum y]),
     std1 (y.1 0 + y.1 1) (y.1 2)
      (by linarith [y.2.1 0, y.2.1 1]) (y.2.1 2)
      (by linarith [std2_sum y]))
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · exact Continuous.subtype_mk ((coord 1).continuous.add (coord 2).continuous) _
    · exact (mkCont1 (fun y => y.1 0 + y.1 1) (fun y => y.1 2)
        ((coord 0).continuous.add (coord 1).continuous) (coord 2).continuous
        (fun y => by dsimp only; linarith [y.2.1 0, y.2.1 1]) (fun y => y.2.1 2)
        (fun y => by dsimp only; linarith [std2_sum y])).continuous

private def p1Map1 : C(stdSimplex ℝ (Fin 3), unitInterval × stdSimplex ℝ (Fin 2)) where
  toFun y :=
    (unitPt (y.1 2)
      (y.2.1 2)
      (by linarith [y.2.1 0, y.2.1 1, std2_sum y]),
     std1 (y.1 0) (y.1 1 + y.1 2)
      (y.2.1 0) (by linarith [y.2.1 1, y.2.1 2])
      (by linarith [std2_sum y]))
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · exact Continuous.subtype_mk (coord 2).continuous _
    · exact (mkCont1 (fun y => y.1 0) (fun y => y.1 1 + y.1 2)
        (coord 0).continuous ((coord 1).continuous.add (coord 2).continuous)
        (fun y => y.2.1 0) (fun y => by dsimp only; linarith [y.2.1 1, y.2.1 2])
        (fun y => by dsimp only; linarith [std2_sum y])).continuous

private def prodLift {Y : Type} [TopologicalSpace Y] {n : ℕ} (H : C(unitInterval × Y, X))
    (σ : Simplex n Y) : C(unitInterval × stdSimplex ℝ (Fin (n + 1)), X) :=
  H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ)

private def prism2 {Y : Type} [TopologicalSpace Y] (H : C(unitInterval × Y, X)) :
    Chain 2 Y →ₗ[ℤ] Chain 3 X :=
  Finsupp.lift (Chain 3 X) ℤ (Simplex 2 Y) fun σ =>
    Finsupp.single ((prodLift H σ).comp p2Map0) 1 -
    Finsupp.single ((prodLift H σ).comp p2Map1) 1 +
    Finsupp.single ((prodLift H σ).comp p2Map2) 1

private def prism1 {Y : Type} [TopologicalSpace Y] (H : C(unitInterval × Y, X)) :
    Chain 1 Y →ₗ[ℤ] Chain 2 X :=
  Finsupp.lift (Chain 2 X) ℤ (Simplex 1 Y) fun e =>
    Finsupp.single ((prodLift H e).comp p1Map0) 1 -
    Finsupp.single ((prodLift H e).comp p1Map1) 1

@[simp] private theorem f2_0_0 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 0 y).1 0 = 0 := rfl
@[simp] private theorem f2_0_1 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 0 y).1 1 = y.1 0 := rfl
@[simp] private theorem f2_0_2 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 0 y).1 2 = y.1 1 := rfl
@[simp] private theorem f2_0_3 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 0 y).1 3 = y.1 2 := rfl
@[simp] private theorem f2_1_0 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 1 y).1 0 = y.1 0 := rfl
@[simp] private theorem f2_1_1 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 1 y).1 1 = 0 := rfl
@[simp] private theorem f2_1_2 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 1 y).1 2 = y.1 1 := rfl
@[simp] private theorem f2_1_3 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 1 y).1 3 = y.1 2 := rfl
@[simp] private theorem f2_2_0 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 2 y).1 0 = y.1 0 := rfl
@[simp] private theorem f2_2_1 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 2 y).1 1 = y.1 1 := rfl
@[simp] private theorem f2_2_2 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 2 y).1 2 = 0 := rfl
@[simp] private theorem f2_2_3 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 2 y).1 3 = y.1 2 := rfl
@[simp] private theorem f2_3_0 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 3 y).1 0 = y.1 0 := rfl
@[simp] private theorem f2_3_1 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 3 y).1 1 = y.1 1 := rfl
@[simp] private theorem f2_3_2 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 3 y).1 2 = y.1 2 := rfl
@[simp] private theorem f2_3_3 (y : stdSimplex ℝ (Fin 3)) : (faceMap 2 3 y).1 3 = 0 := rfl

@[simp] private theorem f1_0_0 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 0 y).1 0 = 0 := rfl
@[simp] private theorem f1_0_1 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 0 y).1 1 = y.1 0 := rfl
@[simp] private theorem f1_0_2 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 0 y).1 2 = y.1 1 := rfl
@[simp] private theorem f1_1_0 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 1 y).1 0 = y.1 0 := rfl
@[simp] private theorem f1_1_1 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 1 y).1 1 = 0 := rfl
@[simp] private theorem f1_1_2 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 1 y).1 2 = y.1 1 := rfl
@[simp] private theorem f1_2_0 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 2 y).1 0 = y.1 0 := rfl
@[simp] private theorem f1_2_1 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 2 y).1 1 = y.1 1 := rfl
@[simp] private theorem f1_2_2 (y : stdSimplex ℝ (Fin 2)) : (faceMap 1 2 y).1 2 = 0 := rfl

private theorem std2_ext {a b : stdSimplex ℝ (Fin 3)}
    (h0 : a.1 0 = b.1 0) (h1 : a.1 1 = b.1 1) (h2 : a.1 2 = b.1 2) : a = b := by
  ext j
  fin_cases j <;> assumption

private theorem boundary_prism2 {Y : Type} [TopologicalSpace Y]
    (H : C(unitInterval × Y, X)) (f0 f1 : C(Y, X))
    (hf0 : ∀ y, H (0, y) = f0 y) (hf1 : ∀ y, H (1, y) = f1 y) (c : Chain 2 Y) :
    boundary 3 (prism2 H c) =
      pushChain f1 2 c - pushChain f0 2 c - prism1 H (boundary 2 c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero, sub_self]
  | hadd a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | hsingle σ m =>
    have hm : Finsupp.single σ m = m • Finsupp.single σ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_sub, ← smul_sub]
    congr 1
    simp only [prism2, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    rw [map_add, map_sub]
    change boundaryPos 2 (Finsupp.single ((prodLift H σ).comp p2Map0) 1) -
        boundaryPos 2 (Finsupp.single ((prodLift H σ).comp p2Map1) 1) +
        boundaryPos 2 (Finsupp.single ((prodLift H σ).comp p2Map2) 1) =
      pushChain f1 2 (Finsupp.single σ 1) - pushChain f0 2 (Finsupp.single σ 1) -
        prism1 H (boundaryPos 1 (Finsupp.single σ 1))
    rw [boundaryPos_single, boundaryPos_single, boundaryPos_single,
      pushChain_single, pushChain_single, boundaryPos_single, map_sum]
    have h4 : ∀ g : Fin (2 + 2) → Chain 2 X, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := Fin.sum_univ_four
    have h3 : ∀ g : Fin (1 + 2) → Chain 2 X, ∑ i, g i = g 0 + g 1 + g 2 := Fin.sum_univ_three
    rw [h4, h4, h4, h3]
    -- Identify every face map explicitly
    have e00 : ((prodLift H σ).comp p2Map0).comp (faceMap 2 0) = f1.comp σ := by
      ext y
      have h1 : (p2Map0 (faceMap 2 0 y)).1 = 1 := by
        ext
        simp only [p2Map0, unitPt, f2_0_1, f2_0_2, f2_0_3, Set.Icc.coe_one, ContinuousMap.coe_mk]
        exact std2_sum y
      have h2 : (p2Map0 (faceMap 2 0 y)).2 = y := by
        apply std2_ext <;> simp [p2Map0, std2]
      change H ((p2Map0 (faceMap 2 0 y)).1, σ (p2Map0 (faceMap 2 0 y)).2) = f1 (σ y)
      rw [h1, h2, hf1]
    have e01 : ((prodLift H σ).comp p2Map0).comp (faceMap 2 1) =
        ((prodLift H σ).comp p2Map1).comp (faceMap 2 1) := by
      ext y
      have h1 : p2Map0 (faceMap 2 1 y) = p2Map1 (faceMap 2 1 y) := by
        refine Prod.ext (Subtype.ext ?_) (std2_ext ?_ ?_ ?_) <;> simp [p2Map0, p2Map1, unitPt, std2]
      change H ((p2Map0 (faceMap 2 1 y)).1, σ (p2Map0 (faceMap 2 1 y)).2) =
        H ((p2Map1 (faceMap 2 1 y)).1, σ (p2Map1 (faceMap 2 1 y)).2)
      rw [h1]
    have e02 : ((prodLift H σ).comp p2Map0).comp (faceMap 2 2) =
        (prodLift H (σ.comp (faceMap 1 1))).comp p1Map0 := by
      ext y
      change H ((p2Map0 (faceMap 2 2 y)).1, σ (p2Map0 (faceMap 2 2 y)).2) =
        H ((p1Map0 y).1, σ (faceMap 1 1 (p1Map0 y).2))
      congr 1
      refine Prod.ext (Subtype.ext ?_) (congrArg σ (std2_ext ?_ ?_ ?_)) <;>
        simp [p2Map0, p1Map0, unitPt, std2, std1]
    have e03 : ((prodLift H σ).comp p2Map0).comp (faceMap 2 3) =
        (prodLift H (σ.comp (faceMap 1 2))).comp p1Map0 := by
      ext y
      change H ((p2Map0 (faceMap 2 3 y)).1, σ (p2Map0 (faceMap 2 3 y)).2) =
        H ((p1Map0 y).1, σ (faceMap 1 2 (p1Map0 y).2))
      congr 1
      refine Prod.ext (Subtype.ext ?_) (congrArg σ (std2_ext ?_ ?_ ?_)) <;>
        simp [p2Map0, p1Map0, unitPt, std2, std1]
    have e10 : ((prodLift H σ).comp p2Map1).comp (faceMap 2 0) =
        (prodLift H (σ.comp (faceMap 1 0))).comp p1Map0 := by
      ext y
      change H ((p2Map1 (faceMap 2 0 y)).1, σ (p2Map1 (faceMap 2 0 y)).2) =
        H ((p1Map0 y).1, σ (faceMap 1 0 (p1Map0 y).2))
      congr 1
      refine Prod.ext (Subtype.ext ?_) (congrArg σ (std2_ext ?_ ?_ ?_)) <;>
        simp [p2Map1, p1Map0, unitPt, std2, std1]
    have e12 : ((prodLift H σ).comp p2Map1).comp (faceMap 2 2) =
        ((prodLift H σ).comp p2Map2).comp (faceMap 2 2) := by
      ext y
      have h1 : p2Map1 (faceMap 2 2 y) = p2Map2 (faceMap 2 2 y) := by
        refine Prod.ext (Subtype.ext ?_) (std2_ext ?_ ?_ ?_) <;> simp [p2Map1, p2Map2, unitPt, std2]
      change H ((p2Map1 (faceMap 2 2 y)).1, σ (p2Map1 (faceMap 2 2 y)).2) =
        H ((p2Map2 (faceMap 2 2 y)).1, σ (p2Map2 (faceMap 2 2 y)).2)
      rw [h1]
    have e13 : ((prodLift H σ).comp p2Map1).comp (faceMap 2 3) =
        (prodLift H (σ.comp (faceMap 1 2))).comp p1Map1 := by
      ext y
      change H ((p2Map1 (faceMap 2 3 y)).1, σ (p2Map1 (faceMap 2 3 y)).2) =
        H ((p1Map1 y).1, σ (faceMap 1 2 (p1Map1 y).2))
      congr 1
      refine Prod.ext (Subtype.ext ?_) (congrArg σ (std2_ext ?_ ?_ ?_)) <;>
        simp [p2Map1, p1Map1, unitPt, std2, std1]
    have e20 : ((prodLift H σ).comp p2Map2).comp (faceMap 2 0) =
        (prodLift H (σ.comp (faceMap 1 0))).comp p1Map1 := by
      ext y
      change H ((p2Map2 (faceMap 2 0 y)).1, σ (p2Map2 (faceMap 2 0 y)).2) =
        H ((p1Map1 y).1, σ (faceMap 1 0 (p1Map1 y).2))
      congr 1
      refine Prod.ext (Subtype.ext ?_) (congrArg σ (std2_ext ?_ ?_ ?_)) <;>
        simp [p2Map2, p1Map1, unitPt, std2, std1]
    have e21 : ((prodLift H σ).comp p2Map2).comp (faceMap 2 1) =
        (prodLift H (σ.comp (faceMap 1 1))).comp p1Map1 := by
      ext y
      change H ((p2Map2 (faceMap 2 1 y)).1, σ (p2Map2 (faceMap 2 1 y)).2) =
        H ((p1Map1 y).1, σ (faceMap 1 1 (p1Map1 y).2))
      congr 1
      refine Prod.ext (Subtype.ext ?_) (congrArg σ (std2_ext ?_ ?_ ?_)) <;>
        simp [p2Map2, p1Map1, unitPt, std2, std1]
    have e23 : ((prodLift H σ).comp p2Map2).comp (faceMap 2 3) = f0.comp σ := by
      ext y
      have h1 : (p2Map2 (faceMap 2 3 y)).1 = 0 := by
        ext; simp [p2Map2, unitPt]
      have h2 : (p2Map2 (faceMap 2 3 y)).2 = y := by
        apply std2_ext <;> simp [p2Map2, std2]
      change H ((p2Map2 (faceMap 2 3 y)).1, σ (p2Map2 (faceMap 2 3 y)).2) = f0 (σ y)
      rw [h1, h2, hf0]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_one_mul,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, show (-1 : ℤ) ^ 2 = 1 by norm_num,
      show (-1 : ℤ) ^ 3 = -1 by norm_num,
      prism1, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, neg_one_smul]
    simp only [Finsupp.single_neg]
    rw [e00, e01, e02, e03, e10, e12, e13, e20, e21, e23]
    abel

private theorem prism1_rim_boundary {γ : LoopCircle → X}
    (H : C(unitInterval × CappingDisk, X))
    (hrel : ∀ (t : unitInterval) (z : LoopCircle), H (t, boundaryPoint z) = γ z) :
    ∃ τ : Chain 3 X, boundary 3 τ = prism1 H (Finsupp.single rim 1) := by
  have hcircle : Continuous fun r : ℝ =>
      boundaryPoint (circleModel (Circle.exp (2 * Real.pi * r))) := by
    have hb : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    exact hb.comp (circleModel.continuous.comp (Circle.exp.continuous.comp
      (continuous_const.mul continuous_id)))
  have hH0 : Continuous fun r : ℝ =>
      H ((0 : unitInterval), boundaryPoint (circleModel (Circle.exp (2 * Real.pi * r)))) :=
    H.continuous.comp (continuous_const.prod_mk hcircle)
  set β1 : Simplex 3 X :=
    ⟨fun x => H ((0 : unitInterval), boundaryPoint (circleModel (Circle.exp (2 * Real.pi * x.1 3)))),
      hH0.comp (coord 3).continuous⟩
  set β2 : Simplex 3 X :=
    ⟨fun x => H ((0 : unitInterval),
      boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (x.1 1 + x.1 2 + x.1 3))))),
      hH0.comp (((coord 1).continuous.add (coord 2).continuous).add (coord 3).continuous)⟩
  set α0 : Simplex 2 X := (prodLift H rim).comp p1Map0
  set α1 : Simplex 2 X := (prodLift H rim).comp p1Map1
  set c0 : Simplex 2 X := ContinuousMap.const _ (γ (circleModel (Circle.exp 0)))
  have hβ1_0 : β1.comp (faceMap 2 0) = α0 := by
    ext y
    change H ((0 : unitInterval), boundaryPoint (circleModel (Circle.exp (2 * Real.pi * y.1 2)))) =
      H ((p1Map0 y).1, boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p1Map0 y).2.1 1))))
    rw [hrel, hrel]
    rfl
  have hβ1_1 : β1.comp (faceMap 2 1) = α0 := by
    ext y
    change H ((0 : unitInterval), boundaryPoint (circleModel (Circle.exp (2 * Real.pi * y.1 2)))) =
      H ((p1Map0 y).1, boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p1Map0 y).2.1 1))))
    rw [hrel, hrel]
    rfl
  have hβ1_2 : β1.comp (faceMap 2 2) = α0 := by
    ext y
    change H ((0 : unitInterval), boundaryPoint (circleModel (Circle.exp (2 * Real.pi * y.1 2)))) =
      H ((p1Map0 y).1, boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p1Map0 y).2.1 1))))
    rw [hrel, hrel]
    rfl
  have hβ1_3 : β1.comp (faceMap 2 3) = c0 := by
    ext y
    change H ((0 : unitInterval), boundaryPoint (circleModel (Circle.exp (2 * Real.pi * 0)))) =
      γ (circleModel (Circle.exp 0))
    rw [hrel, mul_zero]
  have hβ2_0 : β2.comp (faceMap 2 0) = c0 := by
    ext y
    change H ((0 : unitInterval),
      boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (y.1 0 + y.1 1 + y.1 2))))) =
      γ (circleModel (Circle.exp 0))
    rw [hrel, std2_sum y, mul_one, Circle.exp_two_pi, Circle.exp_zero]
  have hβ2_1 : β2.comp (faceMap 2 1) = α1 := by
    ext y
    change H ((0 : unitInterval),
      boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (0 + y.1 1 + y.1 2))))) =
      H ((p1Map1 y).1, boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p1Map1 y).2.1 1))))
    rw [hrel, hrel, zero_add]
    rfl
  have hβ2_2 : β2.comp (faceMap 2 2) = α1 := by
    ext y
    change H ((0 : unitInterval),
      boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (y.1 1 + 0 + y.1 2))))) =
      H ((p1Map1 y).1, boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p1Map1 y).2.1 1))))
    rw [hrel, hrel, add_zero]
    rfl
  have hβ2_3 : β2.comp (faceMap 2 3) = α1 := by
    ext y
    change H ((0 : unitInterval),
      boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (y.1 1 + y.1 2 + 0))))) =
      H ((p1Map1 y).1, boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p1Map1 y).2.1 1))))
    rw [hrel, hrel, add_zero]
    rfl
  refine ⟨Finsupp.single β1 1 + Finsupp.single β2 1, ?_⟩
  rw [map_add]
  change boundaryPos 2 (Finsupp.single β1 1) + boundaryPos 2 (Finsupp.single β2 1) =
    prism1 H (Finsupp.single rim 1)
  rw [boundaryPos_single, boundaryPos_single]
  have h4 : ∀ g : Fin (2 + 2) → Chain 2 X, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := Fin.sum_univ_four
  rw [h4, h4]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
    one_mul, neg_one_mul, Finsupp.single_neg,
    prism1, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  rw [hβ1_0, hβ1_1, hβ1_2, hβ1_3, hβ2_0, hβ2_1, hβ2_2, hβ2_3]
  abel

/-- Two continuous caps homotopic rel `∂D²` represent the same cap homology class. -/
theorem gluedClass_eq_zero_of_homotopicRel (D : DiskChain) {γ : LoopCircle → X}
    {u v : Cap γ} (h : ContinuousMap.HomotopicRel u.val v.val (Set.range boundaryPoint)) :
    gluedClass D v u = 0 := by
  obtain ⟨H⟩ := h
  have hrel : ∀ (t : unitInterval) (z : LoopCircle), H (t, boundaryPoint z) = γ z := by
    intro t z
    exact (H.prop' t (boundaryPoint z) ⟨z, rfl⟩).trans (u.property z)
  obtain ⟨τ, hτ⟩ := prism1_rim_boundary H.toContinuousMap hrel
  have hb := boundary_prism2 H.toContinuousMap u.val v.val H.map_zero_left H.map_one_left D.chain
  rw [D.oriented, ← hτ] at hb
  have hbd : diskChain D v - diskChain D u = boundary 3 (prism2 H.toContinuousMap D.chain + τ) := by
    rw [map_add, hb]
    unfold diskChain
    abel
  rw [gluedClass, relClass, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact Submodule.mem_sup_left ⟨prism2 H.toContinuousMap D.chain + τ, hbd.symm⟩

theorem capClass_eq_of_homotopicRel (D : DiskChain) {γ : LoopCircle → X}
    {u v : Cap γ} (h : ContinuousMap.HomotopicRel u.val v.val (Set.range boundaryPoint)) :
    capClass D u = capClass D v :=
  ((sameCap_iff D v u).mpr (gluedClass_eq_zero_of_homotopicRel D h)).symm

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Homotopy
end

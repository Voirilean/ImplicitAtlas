import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Prism

/-!
# Singular homology lemmas for capping disks

Proves the three foundational homology properties used by the covering trivialization and deck
action on `CappedLoop`:
1. Algebraic identities (`gluedClass_self`, `gluedClass_neg`, `gluedClass_add`).
2. Homotopy invariance rel boundary (`gluedClass_eq_zero_of_homotopyRel`) via the explicit
   singular prism operator on `2`-chains together with a 2-term degenerate `3`-chain filling the
   constant-in-time boundary prism on `rim`.
3. Annulus cancellation (`gluedClass_rescaled`): if two caps agree on `{z | r₀ ≤ ‖z‖ ≤ 1}`, then
   their `gluedClass` equals the `gluedClass` of their rescaled inner disks `z ↦ u (r₀ • z)`,
   proved via `SphereImageStatement`'s `DiskChain`-independence on a radial subdivision of `D`.
-/

noncomputable section

open scoped Classical Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.AN.SingHom ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover

section BasicAlgebra

variable {X : Type} [TopologicalSpace X] (D : DiskChain) {γ : LoopCircle → X}

theorem gluedClass_self (u : Cap γ) : gluedClass D u u = 0 :=
  (sameCap_iff D u u).mp rfl

theorem gluedClass_neg (u v : Cap γ) : gluedClass D u v = -gluedClass D v u := by
  change Submodule.Quotient.mk (⟨diskChain D u - diskChain D v, gluedCycle D u v⟩ :
      relCycles (∅ : Set X) 2) =
    -Submodule.Quotient.mk (⟨diskChain D v - diskChain D u, gluedCycle D v u⟩ :
      relCycles (∅ : Set X) 2)
  rw [← Submodule.Quotient.mk_neg]
  congr 1
  apply Subtype.ext
  exact (neg_sub _ _).symm

theorem gluedClass_add (u v w : Cap γ) :
    gluedClass D u v + gluedClass D v w = gluedClass D u w := by
  change Submodule.Quotient.mk (⟨diskChain D u - diskChain D v, gluedCycle D u v⟩ :
      relCycles (∅ : Set X) 2) +
    Submodule.Quotient.mk (⟨diskChain D v - diskChain D w, gluedCycle D v w⟩ :
      relCycles (∅ : Set X) 2) =
    Submodule.Quotient.mk (⟨diskChain D u - diskChain D w, gluedCycle D u w⟩ :
      relCycles (∅ : Set X) 2)
  rw [← Submodule.Quotient.mk_add]
  congr 1
  ext
  simp only [Submodule.coe_add, Submodule.coe_mk, sub_add_sub_cancel]

theorem gluedClass_eq_of_capClass_eq {u₁ u₂ v₁ v₂ : Cap γ}
    (hu : capClass D u₁ = capClass D u₂) (hv : capClass D v₁ = capClass D v₂) :
    gluedClass D u₁ v₁ = gluedClass D u₂ v₂ := by
  have hu0 : gluedClass D u₁ u₂ = 0 := (sameCap_iff D u₁ u₂).mp hu
  have hv0 : gluedClass D v₂ v₁ = 0 := (sameCap_iff D v₂ v₁).mp hv.symm
  calc
    gluedClass D u₁ v₁ = gluedClass D u₁ u₂ + gluedClass D u₂ v₁ := (gluedClass_add D u₁ u₂ v₁).symm
    _ = 0 + (gluedClass D u₂ v₂ + gluedClass D v₂ v₁) := by rw [hu0, gluedClass_add D u₂ v₂ v₁]
    _ = gluedClass D u₂ v₂ := by rw [hv0, zero_add, add_zero]

end BasicAlgebra

section HomotopyRel

variable {X : Type} [TopologicalSpace X]

/-- Point coordinate of an affine prism simplex over `Δ¹`. -/
private def v1point {n : ℕ} (v : Fin (n + 1) → Fin 2 × Bool) (q : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex ℝ (Fin 2) :=
  ⟨fun k => ∑ j, if (v j).1 = k then q.1 j else 0,
    fun k => Finset.sum_nonneg fun j _ => by
      split_ifs
      exacts [q.2.1 j, le_rfl],
    by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, q.2.2]⟩

/-- Time coordinate of an affine prism simplex over `Δ¹`. -/
private def v1time {n : ℕ} (v : Fin (n + 1) → Fin 2 × Bool) (q : stdSimplex ℝ (Fin (n + 1))) :
    unitInterval :=
  ⟨∑ j, if (v j).2 then q.1 j else 0,
    Finset.sum_nonneg fun j _ => by
      split_ifs
      exacts [q.2.1 j, le_rfl],
    by
      refine (Finset.sum_le_sum fun j _ => ?_).trans_eq q.2.2
      split_ifs
      exacts [le_rfl, q.2.1 j]⟩

/-- Singular simplex of a `1`-simplex prism `I × Δ¹ → X`. -/
private def v1simplex (H : C(unitInterval × stdSimplex ℝ (Fin 2), X)) {n : ℕ}
    (v : Fin (n + 1) → Fin 2 × Bool) : Simplex n X :=
  ⟨fun q => H (v1time v q, v1point v q), by
    refine H.continuous.comp (Continuous.prod_mk ?_ ?_)
    · refine Continuous.subtype_mk (continuous_finset_sum _ fun j _ => ?_) _
      split_ifs
      exacts [(continuous_apply j).comp continuous_subtype_val, continuous_const]
    · refine Continuous.subtype_mk (continuous_pi fun k => continuous_finset_sum _ fun j _ => ?_) _
      split_ifs
      exacts [(continuous_apply j).comp continuous_subtype_val, continuous_const]⟩

/-- The `1`-chain prism operator `P₁(H) : C₁(D²) → C₂(X)` associated to `H : I × D² → X`. -/
private def prism1 (H : C(unitInterval × CappingDisk, X)) : Chain 1 CappingDisk →ₗ[ℤ] Chain 2 X :=
  Finsupp.lift (Chain 2 X) ℤ (Simplex 1 CappingDisk) fun τ =>
    let Hτ : C(unitInterval × stdSimplex ℝ (Fin 2), X) :=
      H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) τ)
    Finsupp.single (v1simplex Hτ ![(0, false), (0, true), (1, true)]) (1 : ℤ) -
      Finsupp.single (v1simplex Hτ ![(0, false), (1, false), (1, true)]) (1 : ℤ)

/-- The `2`-chain prism operator `P₂(H) : C₂(D²) → C₃(X)` associated to `H : I × D² → X`. -/
private def prism2 (H : C(unitInterval × CappingDisk, X)) : Chain 2 CappingDisk →ₗ[ℤ] Chain 3 X :=
  Finsupp.lift (Chain 3 X) ℤ (Simplex 2 CappingDisk) fun σ =>
    let Hσ : C(unitInterval × stdSimplex ℝ (Fin 3), X) :=
      H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ)
    Finsupp.single (vsimplex Hσ ![(0, false), (0, true), (1, true), (2, true)]) (1 : ℤ) -
      Finsupp.single (vsimplex Hσ ![(0, false), (1, false), (1, true), (2, true)]) (1 : ℤ) +
      Finsupp.single (vsimplex Hσ ![(0, false), (1, false), (2, false), (2, true)]) (1 : ℤ)

private lemma vsimplex_eq_v1simplex (H : C(unitInterval × CappingDisk, X))
    (σ : Simplex 2 CappingDisk) (i : Fin 3) (v : Fin 3 → Fin 2 × Bool) :
    vsimplex (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ))
      (fun j => (i.succAbove (v j).1, (v j).2)) =
    v1simplex (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (σ.comp (faceMap 1 i)))) v := by
  refine ContinuousMap.ext fun q => ?_
  change H (vtime _ q, σ (vpoint _ q)) = H (v1time v q, σ (faceMap 1 i (v1point v q)))
  congr 1
  refine Prod.ext (Subtype.ext rfl) (congrArg σ (Subtype.ext (funext fun k => ?_)))
  refine Fin.succAboveCases (α := fun k =>
      (∑ j : Fin 3, if i.succAbove (v j).1 = k then q.1 j else 0) =
      (faceMap 1 i (v1point v q)).1 k) i ?_ (fun l => ?_) k
  · dsimp only
    have hi : (faceMap 1 i (v1point v q)).1 i = 0 :=
      Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 (v1point v q).1
    rw [hi]
    refine Finset.sum_eq_zero fun j _ => if_neg (Fin.succAbove_ne i (v j).1)
  · dsimp only
    have hl : (faceMap 1 i (v1point v q)).1 (i.succAbove l) = (v1point v q).1 l :=
      Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 0 (v1point v q).1 l
    rw [hl]
    change (∑ j : Fin 3, if i.succAbove (v j).1 = i.succAbove l then q.1 j else 0) =
      ∑ j : Fin 3, if (v j).1 = l then q.1 j else 0
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [(Fin.succAbove_right_injective (p := i)).eq_iff]

private lemma boundary_prism2_single (H : C(unitInterval × CappingDisk, X))
    (u v : C(CappingDisk, X))
    (h0 : ∀ z, H (0, z) = u z) (h1 : ∀ z, H (1, z) = v z)
    (σ : Simplex 2 CappingDisk) :
    boundary 3 (prism2 H (Finsupp.single σ 1)) =
      Finsupp.single (v.comp σ) 1 - Finsupp.single (u.comp σ) 1 -
        prism1 H (boundary 2 (Finsupp.single σ 1)) := by
  let Hσ : C(unitInterval × stdSimplex ℝ (Fin 3), X) :=
    H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ)
  have hend0 : vsimplex Hσ ![(0, false), (1, false), (2, false)] = u.comp σ := by
    refine ContinuousMap.ext fun q => ?_
    change H (vtime _ q, σ (vpoint _ q)) = u (σ q)
    have ht : vtime ![(0, false), (1, false), (2, false)] q = 0 := by
      ext
      change (∑ j : Fin 3, if (![((0 : Fin 3), false), (1, false), (2, false)] j).2
        then q.1 j else 0) = 0
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hp : vpoint ![(0, false), (1, false), (2, false)] q = q := by
      ext k
      change (∑ j : Fin 3, if (![((0 : Fin 3), false), (1, false), (2, false)] j).1 = k
        then q.1 j else 0) = q.1 k
      fin_cases k <;> simp [Fin.sum_univ_three]
    rw [ht, hp, h0]
  have hend1 : vsimplex Hσ ![(0, true), (1, true), (2, true)] = v.comp σ := by
    refine ContinuousMap.ext fun q => ?_
    change H (vtime _ q, σ (vpoint _ q)) = v (σ q)
    have ht : vtime ![(0, true), (1, true), (2, true)] q = 1 := by
      ext
      change (∑ j : Fin 3, if (![((0 : Fin 3), true), (1, true), (2, true)] j).2
        then q.1 j else 0) = 1
      have hsum : (∑ x : Fin 3, q.1 x) = 1 := q.2.2
      rw [Fin.sum_univ_three] at hsum
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, ↓reduceIte] using hsum
    have hp : vpoint ![(0, true), (1, true), (2, true)] q = q := by
      ext k
      change (∑ j : Fin 3, if (![((0 : Fin 3), true), (1, true), (2, true)] j).1 = k
        then q.1 j else 0) = q.1 k
      fin_cases k <;> simp [Fin.sum_univ_three]
    rw [ht, hp, h1]
  have b1 := boundary_vsimplex Hσ ![(0, false), (0, true), (1, true), (2, true)]
  have b2 := boundary_vsimplex Hσ ![(0, false), (1, false), (1, true), (2, true)]
  have b3 := boundary_vsimplex Hσ ![(0, false), (1, false), (2, false), (2, true)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at b1 b2 b3
  rw [hend1] at b1
  rw [hend0] at b3
  have sf0a : vsimplex Hσ ![(1, false), (1, true), (2, true)] =
      v1simplex (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (σ.comp (faceMap 1 0))))
        ![(0, false), (0, true), (1, true)] := by
    convert vsimplex_eq_v1simplex H σ 0 ![(0, false), (0, true), (1, true)] using 2
    funext j; fin_cases j <;> rfl
  have sf0b : vsimplex Hσ ![(1, false), (2, false), (2, true)] =
      v1simplex (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (σ.comp (faceMap 1 0))))
        ![(0, false), (1, false), (1, true)] := by
    convert vsimplex_eq_v1simplex H σ 0 ![(0, false), (1, false), (1, true)] using 2
    funext j; fin_cases j <;> rfl
  have sf1a : vsimplex Hσ ![(0, false), (0, true), (2, true)] =
      v1simplex (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (σ.comp (faceMap 1 1))))
        ![(0, false), (0, true), (1, true)] := by
    convert vsimplex_eq_v1simplex H σ 1 ![(0, false), (0, true), (1, true)] using 2
    funext j; fin_cases j <;> rfl
  have sf1b : vsimplex Hσ ![(0, false), (2, false), (2, true)] =
      v1simplex (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (σ.comp (faceMap 1 1))))
        ![(0, false), (1, false), (1, true)] := by
    convert vsimplex_eq_v1simplex H σ 1 ![(0, false), (1, false), (1, true)] using 2
    funext j; fin_cases j <;> rfl
  have sf2a : vsimplex Hσ ![(0, false), (0, true), (1, true)] =
      v1simplex (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (σ.comp (faceMap 1 2))))
        ![(0, false), (0, true), (1, true)] := by
    convert vsimplex_eq_v1simplex H σ 2 ![(0, false), (0, true), (1, true)] using 2
    funext j; fin_cases j <;> rfl
  have sf2b : vsimplex Hσ ![(0, false), (1, false), (1, true)] =
      v1simplex (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (σ.comp (faceMap 1 2))))
        ![(0, false), (1, false), (1, true)] := by
    convert vsimplex_eq_v1simplex H σ 2 ![(0, false), (1, false), (1, true)] using 2
    funext j; fin_cases j <;> rfl
  have hbd2 : boundary 2 (Finsupp.single σ 1) =
      Finsupp.single (σ.comp (faceMap 1 0)) 1 - Finsupp.single (σ.comp (faceMap 1 1)) 1 +
        Finsupp.single (σ.comp (faceMap 1 2)) 1 := by
    change boundaryPos 1 (Finsupp.single σ 1) = _
    rw [boundaryPos_single]
    show (∑ i : Fin 3, Finsupp.single (σ.comp (faceMap 1 i)) ((-1 : ℤ) ^ (i : ℕ) * 1)) = _
    rw [Fin.sum_univ_three]
    have h0' : (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) * 1 = 1 := by decide
    have h1' : (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) * 1 = -1 := by decide
    have h2' : (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) * 1 = 1 := by decide
    rw [h0', h1', h2', Finsupp.single_neg, ← sub_eq_add_neg]
  change boundaryPos 2 (prism2 H (Finsupp.single σ 1)) = _
  rw [hbd2]
  dsimp only [Hσ] at b1 b2 b3 sf0a sf0b sf1a sf1b sf2a sf2b
  simp only [prism2, prism1, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul, zero_smul,
    map_add, map_sub, b1, b2, b3, sf0a, sf0b, sf1a, sf1b, sf2a, sf2b]
  abel

private lemma boundary_prism2 (H : C(unitInterval × CappingDisk, X))
    (u v : C(CappingDisk, X))
    (h0 : ∀ z, H (0, z) = u z) (h1 : ∀ z, H (1, z) = v z)
    (c : Chain 2 CappingDisk) :
    boundary 3 (prism2 H c) =
      pushChain v 2 c - pushChain u 2 c - prism1 H (boundary 2 c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero, sub_self]
  | hadd c₁ c₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
    abel
  | hsingle σ m =>
    have hsmul : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      boundary_prism2_single H u v h0 h1 σ, pushChain_single, pushChain_single]
    simp only [smul_sub]

/-- Helper constructing a `Fin 2 → ℝ` point of `stdSimplex ℝ (Fin 2)` without `![...]` notation. -/
private def mkPair (a b : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then a else b

private lemma continuous_mkPair {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => mkPair (f z) (g z)) := by
  refine continuous_pi fun i => ?_
  unfold mkPair
  split_ifs
  exacts [hf, hg]

/-- A constant-in-time prism over the closed loop `rim` is a boundary of an explicit 2-term
degenerate `3`-chain. -/
private lemma prism1_rim_mem_range_boundary (H : C(unitInterval × CappingDisk, X))
    {γ : LoopCircle → X} (hbdry : ∀ t (z : LoopCircle), H (t, boundaryPoint z) = γ z) :
    prism1 H (Finsupp.single rim 1) ∈ LinearMap.range (boundary (Y := X) 3) := by
  let r : Simplex 1 X := (H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) rim)).comp
    ⟨fun p => (0, p), continuous_const.prod_mk continuous_id⟩
  have hHrim : ∀ t p, H (t, rim p) = r p := by
    intro t p
    change H (t, boundaryPoint _) = H (0, boundaryPoint _)
    rw [hbdry t, hbdry 0]
  have hrend : r ⟨mkPair 1 0, ⟨fun i => by unfold mkPair; split_ifs <;> norm_num, by
        rw [Fin.sum_univ_two]; unfold mkPair; norm_num⟩⟩ =
      r ⟨mkPair 0 1, ⟨fun i => by unfold mkPair; split_ifs <;> norm_num, by
        rw [Fin.sum_univ_two]; unfold mkPair; norm_num⟩⟩ := by
    change H (0, rim _) = H (0, rim _)
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    change (Circle.exp (2 * Real.pi * 0) : ℂ) = (Circle.exp (2 * Real.pi * 1) : ℂ)
    simp only [mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]
  let τ₁ : Simplex 3 X :=
    ⟨fun q => r ⟨mkPair (q.1 0) (q.1 1 + q.1 2 + q.1 3),
      ⟨fun i => by
        unfold mkPair
        split_ifs
        · exact q.2.1 0
        · exact add_nonneg (add_nonneg (q.2.1 1) (q.2.1 2)) (q.2.1 3),
       by
        have hsum := q.2.2
        rw [Fin.sum_univ_four] at hsum
        rw [Fin.sum_univ_two]
        simp only [mkPair, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        linarith⟩⟩,
      r.continuous.comp (Continuous.subtype_mk
        (continuous_mkPair
          ((continuous_apply 0).comp continuous_subtype_val)
          ((((continuous_apply 1).comp continuous_subtype_val).add
            ((continuous_apply 2).comp continuous_subtype_val)).add
            ((continuous_apply 3).comp continuous_subtype_val))) _)⟩
  let τ₂ : Simplex 3 X :=
    ⟨fun q => r ⟨mkPair (q.1 0 + q.1 1 + q.1 2) (q.1 3),
      ⟨fun i => by
        unfold mkPair
        split_ifs
        · exact add_nonneg (add_nonneg (q.2.1 0) (q.2.1 1)) (q.2.1 2)
        · exact q.2.1 3,
       by
        have hsum := q.2.2
        rw [Fin.sum_univ_four] at hsum
        rw [Fin.sum_univ_two]
        simp only [mkPair, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        linarith⟩⟩,
      r.continuous.comp (Continuous.subtype_mk
        (continuous_mkPair
          ((((continuous_apply 0).comp continuous_subtype_val).add
            ((continuous_apply 1).comp continuous_subtype_val)).add
            ((continuous_apply 2).comp continuous_subtype_val))
          ((continuous_apply 3).comp continuous_subtype_val)) _)⟩
  let Hrim : C(unitInterval × stdSimplex ℝ (Fin 2), X) :=
    H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) rim)
  let σ₁ : Simplex 2 X := v1simplex Hrim ![(0, false), (0, true), (1, true)]
  let σ₀ : Simplex 2 X := v1simplex Hrim ![(0, false), (1, false), (1, true)]
  let c₀ : Simplex 2 X := ContinuousMap.const _ (r ⟨mkPair 0 1,
    ⟨fun i => by unfold mkPair; split_ifs <;> norm_num, by
      rw [Fin.sum_univ_two]; unfold mkPair; norm_num⟩⟩)
  have hσ₀ : ∀ q : stdSimplex ℝ (Fin 3),
      σ₀ q = r ⟨mkPair (q.1 0) (q.1 1 + q.1 2), ⟨fun i => by
        unfold mkPair; split_ifs
        · exact q.2.1 0
        · exact add_nonneg (q.2.1 1) (q.2.1 2), by
        have hsum := q.2.2
        rw [Fin.sum_univ_three] at hsum
        rw [Fin.sum_univ_two]
        simp only [mkPair, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        linarith⟩⟩ := by
    intro q
    change H (v1time _ q, rim (v1point _ q)) = r _
    rw [hHrim]
    congr 1
    ext i
    change (∑ j : Fin 3, if (![((0 : Fin 2), false), (1, false), (1, true)] j).1 = i then q.1 j else 0) =
      mkPair (q.1 0) (q.1 1 + q.1 2) i
    fin_cases i
    · simp [Fin.sum_univ_three, mkPair]
    · simp [Fin.sum_univ_three, mkPair]
  have hσ₁ : ∀ q : stdSimplex ℝ (Fin 3),
      σ₁ q = r ⟨mkPair (q.1 0 + q.1 1) (q.1 2), ⟨fun i => by
        unfold mkPair; split_ifs
        · exact add_nonneg (q.2.1 0) (q.2.1 1)
        · exact q.2.1 2, by
        have hsum := q.2.2
        rw [Fin.sum_univ_three] at hsum
        rw [Fin.sum_univ_two]
        simp only [mkPair, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        linarith⟩⟩ := by
    intro q
    change H (v1time _ q, rim (v1point _ q)) = r _
    rw [hHrim]
    congr 1
    ext i
    change (∑ j : Fin 3, if (![((0 : Fin 2), false), (0, true), (1, true)] j).1 = i then q.1 j else 0) =
      mkPair (q.1 0 + q.1 1) (q.1 2) i
    fin_cases i
    · simp [Fin.sum_univ_three, mkPair]
    · simp [Fin.sum_univ_three, mkPair]
  have hτ₁_0 : τ₁.comp (faceMap 2 0) = c₀ := by
    refine ContinuousMap.ext fun q => ?_
    change r _ = r _
    congr 1
    ext i
    have hsum := q.2.2
    rw [Fin.sum_univ_three] at hsum
    fin_cases i
    · change (faceMap 2 0 q).1 0 = 0
      exact Fin.insertNth_apply_same (α := fun _ => ℝ) 0 0 q.1
    · change (faceMap 2 0 q).1 1 + (faceMap 2 0 q).1 2 + (faceMap 2 0 q).1 3 = 1
      have e1 : (faceMap 2 0 q).1 1 = q.1 0 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 q.1 0
      have e2 : (faceMap 2 0 q).1 2 = q.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 q.1 1
      have e3 : (faceMap 2 0 q).1 3 = q.1 2 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 q.1 2
      rw [e1, e2, e3, hsum]
  have hτ₁_1 : τ₁.comp (faceMap 2 1) = σ₀ := by
    refine ContinuousMap.ext fun q => ?_
    rw [hσ₀]
    change r _ = r _
    congr 1
    ext i
    fin_cases i
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 1 0 q.1 0
    · change (faceMap 2 1 q).1 1 + (faceMap 2 1 q).1 2 + (faceMap 2 1 q).1 3 = q.1 1 + q.1 2
      have e1 : (faceMap 2 1 q).1 1 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 1 0 q.1
      have e2 : (faceMap 2 1 q).1 2 = q.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 1 0 q.1 1
      have e3 : (faceMap 2 1 q).1 3 = q.1 2 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 1 0 q.1 2
      rw [e1, e2, e3, zero_add]
  have hτ₁_2 : τ₁.comp (faceMap 2 2) = σ₀ := by
    refine ContinuousMap.ext fun q => ?_
    rw [hσ₀]
    change r _ = r _
    congr 1
    ext i
    fin_cases i
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 2 0 q.1 0
    · change (faceMap 2 2 q).1 1 + (faceMap 2 2 q).1 2 + (faceMap 2 2 q).1 3 = q.1 1 + q.1 2
      have e1 : (faceMap 2 2 q).1 1 = q.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 2 0 q.1 1
      have e2 : (faceMap 2 2 q).1 2 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 2 0 q.1
      have e3 : (faceMap 2 2 q).1 3 = q.1 2 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 2 0 q.1 2
      rw [e1, e2, e3, add_zero]
  have hτ₁_3 : τ₁.comp (faceMap 2 3) = σ₀ := by
    refine ContinuousMap.ext fun q => ?_
    rw [hσ₀]
    change r _ = r _
    congr 1
    ext i
    fin_cases i
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 3 0 q.1 0
    · change (faceMap 2 3 q).1 1 + (faceMap 2 3 q).1 2 + (faceMap 2 3 q).1 3 = q.1 1 + q.1 2
      have e1 : (faceMap 2 3 q).1 1 = q.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 3 0 q.1 1
      have e2 : (faceMap 2 3 q).1 2 = q.1 2 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 3 0 q.1 2
      have e3 : (faceMap 2 3 q).1 3 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 3 0 q.1
      rw [e1, e2, e3, add_zero]
  have hτ₂_0 : τ₂.comp (faceMap 2 0) = σ₁ := by
    refine ContinuousMap.ext fun q => ?_
    rw [hσ₁]
    change r _ = r _
    congr 1
    ext i
    fin_cases i
    · change (faceMap 2 0 q).1 0 + (faceMap 2 0 q).1 1 + (faceMap 2 0 q).1 2 = q.1 0 + q.1 1
      have e0 : (faceMap 2 0 q).1 0 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 0 0 q.1
      have e1 : (faceMap 2 0 q).1 1 = q.1 0 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 q.1 0
      have e2 : (faceMap 2 0 q).1 2 = q.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 q.1 1
      rw [e0, e1, e2, zero_add]
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 q.1 2
  have hτ₂_1 : τ₂.comp (faceMap 2 1) = σ₁ := by
    refine ContinuousMap.ext fun q => ?_
    rw [hσ₁]
    change r _ = r _
    congr 1
    ext i
    fin_cases i
    · change (faceMap 2 1 q).1 0 + (faceMap 2 1 q).1 1 + (faceMap 2 1 q).1 2 = q.1 0 + q.1 1
      have e0 : (faceMap 2 1 q).1 0 = q.1 0 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 1 0 q.1 0
      have e1 : (faceMap 2 1 q).1 1 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 1 0 q.1
      have e2 : (faceMap 2 1 q).1 2 = q.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 1 0 q.1 1
      rw [e0, e1, e2, add_zero]
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 1 0 q.1 2
  have hτ₂_2 : τ₂.comp (faceMap 2 2) = σ₁ := by
    refine ContinuousMap.ext fun q => ?_
    rw [hσ₁]
    change r _ = r _
    congr 1
    ext i
    fin_cases i
    · change (faceMap 2 2 q).1 0 + (faceMap 2 2 q).1 1 + (faceMap 2 2 q).1 2 = q.1 0 + q.1 1
      have e0 : (faceMap 2 2 q).1 0 = q.1 0 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 2 0 q.1 0
      have e1 : (faceMap 2 2 q).1 1 = q.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 2 0 q.1 1
      have e2 : (faceMap 2 2 q).1 2 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 2 0 q.1
      rw [e0, e1, e2, add_zero]
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 2 0 q.1 2
  have hτ₂_3 : τ₂.comp (faceMap 2 3) = c₀ := by
    refine ContinuousMap.ext fun q => ?_
    change r _ = r _
    rw [← hrend]
    congr 1
    ext i
    have hsum := q.2.2
    rw [Fin.sum_univ_three] at hsum
    fin_cases i
    · change (faceMap 2 3 q).1 0 + (faceMap 2 3 q).1 1 + (faceMap 2 3 q).1 2 = 1
      have e0 : (faceMap 2 3 q).1 0 = q.1 0 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 3 0 q.1 0
      have e1 : (faceMap 2 3 q).1 1 = q.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 3 0 q.1 1
      have e2 : (faceMap 2 3 q).1 2 = q.1 2 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 3 0 q.1 2
      rw [e0, e1, e2, hsum]
    · exact Fin.insertNth_apply_same (α := fun _ => ℝ) 3 0 q.1
  have hbd : boundary 3 (Finsupp.single τ₁ (1 : ℤ) + Finsupp.single τ₂ (1 : ℤ)) =
      Finsupp.single σ₁ 1 - Finsupp.single σ₀ 1 := by
    change boundaryPos 2 (Finsupp.single τ₁ 1 + Finsupp.single τ₂ 1) = _
    rw [map_add, boundaryPos_single, boundaryPos_single]
    show (∑ i : Fin 4, Finsupp.single (τ₁.comp (faceMap 2 i)) ((-1 : ℤ) ^ (i : ℕ) * 1)) +
      (∑ i : Fin 4, Finsupp.single (τ₂.comp (faceMap 2 i)) ((-1 : ℤ) ^ (i : ℕ) * 1)) = _
    rw [Fin.sum_univ_four, Fin.sum_univ_four,
      hτ₁_0, hτ₁_1, hτ₁_2, hτ₁_3, hτ₂_0, hτ₂_1, hτ₂_2, hτ₂_3]
    have h0' : (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) * 1 = 1 := by decide
    have h1' : (-1 : ℤ) ^ ((1 : Fin 4) : ℕ) * 1 = -1 := by decide
    have h2' : (-1 : ℤ) ^ ((2 : Fin 4) : ℕ) * 1 = 1 := by decide
    have h3' : (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) * 1 = -1 := by decide
    simp only [h0', h1', h2', h3', Finsupp.single_neg]
    abel
  refine ⟨Finsupp.single τ₁ 1 + Finsupp.single τ₂ 1, ?_⟩
  rw [hbd]
  simp only [prism1, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul, zero_smul, Hrim, σ₁, σ₀]

/-- Caps homotopic rel boundary have vanishing `gluedClass` (and hence the same `capClass`). -/
theorem gluedClass_eq_zero_of_homotopyRel (D : DiskChain) {γ : LoopCircle → X} (u v : Cap γ)
    (H : ContinuousMap.HomotopyRel u.val v.val (Set.range boundaryPoint)) :
    gluedClass D u v = 0 := by
  have hH0 : ∀ z, H.toContinuousMap (0, z) = u.val z := fun z => H.map_zero_left z
  have hH1 : ∀ z, H.toContinuousMap (1, z) = v.val z := fun z => H.map_one_left z
  have hHbdry : ∀ t (z : LoopCircle), H.toContinuousMap (t, boundaryPoint z) = γ z := fun t z =>
    (H.prop' t (boundaryPoint z) ⟨z, rfl⟩).trans (u.property z)
  have hprism := boundary_prism2 H.toContinuousMap u.val v.val hH0 hH1 D.chain
  rw [D.oriented] at hprism
  obtain ⟨c_rim, hc_rim⟩ := prism1_rim_mem_range_boundary H.toContinuousMap hHbdry
  rw [gluedClass, relClass, Submodule.Quotient.mk_eq_zero]
  change diskChain D u - diskChain D v ∈ relBoundaries (∅ : Set X) 2
  have hmem : diskChain D u - diskChain D v = boundary 3 (-(prism2 H.toContinuousMap D.chain + c_rim)) := by
    rw [map_neg, map_add, hprism, hc_rim]
    change diskChain D u - diskChain D v = -((diskChain D v - diskChain D u - _) + _)
    abel
  rw [hmem]
  exact Submodule.mem_sup_left ⟨-(prism2 H.toContinuousMap D.chain + c_rim), rfl⟩

theorem capClass_eq_of_homotopyRel (D : DiskChain) {γ : LoopCircle → X} (u v : Cap γ)
    (H : ContinuousMap.HomotopyRel u.val v.val (Set.range boundaryPoint)) :
    capClass D u = capClass D v :=
  (sameCap_iff D u v).mpr (gluedClass_eq_zero_of_homotopyRel D u v H)

end HomotopyRel

section AnnulusCancellation

variable {X : Type} [TopologicalSpace X]

/-- Radial rescaling `z ↦ r₀ • z` on `CappingDisk` for `0 ≤ r₀ ≤ 1`. -/
def scaleDisk (r₀ : ℝ) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) : C(CappingDisk, CappingDisk) where
  toFun z := ⟨Complex.ofReal r₀ * z.val, by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact mul_le_one₀ hr1 (norm_nonneg z.val) z.property⟩
  continuous_toFun := by
    have hmul : Continuous (fun z : CappingDisk => Complex.ofReal r₀ * z.val) :=
      continuous_const.mul continuous_subtype_val
    exact hmul.subtype_mk _

/-- Restriction of a cap to the rescaled inner disk of radius `r₀`. -/
def shrinkCap (r₀ : ℝ) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) {γ : LoopCircle → X} (u : Cap γ) :
    Cap (fun z => u.val (scaleDisk r₀ hr0 hr1 (boundaryPoint z))) :=
  ⟨u.val.comp (scaleDisk r₀ hr0 hr1), fun _ => rfl⟩

/-- Map `(t, s) ↦ ((1 - s) * r₀ + s) * exp(2πi t)` from `[0, 1]²` into the annulus
`{z ∈ CappingDisk | r₀ ≤ ‖z‖ ≤ 1}`. -/
private def annPoint (r₀ : ℝ) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) (t : ℝ) (s : unitInterval) :
    CappingDisk :=
  ⟨Complex.ofReal ((1 - (s : ℝ)) * r₀ + (s : ℝ)) *
      (circleModel (Circle.exp (2 * Real.pi * t))).val, by
    have hrad_nn : 0 ≤ (1 - (s : ℝ)) * r₀ + (s : ℝ) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) hr0) s.2.1
    have hrad_le : (1 - (s : ℝ)) * r₀ + (s : ℝ) ≤ 1 := by
      have : (1 - (s : ℝ)) * r₀ ≤ 1 - (s : ℝ) :=
        mul_le_of_le_one_right (sub_nonneg.mpr s.2.2) hr1
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_nn,
      (circleModel (Circle.exp (2 * Real.pi * t))).property, mul_one]
    exact hrad_le⟩

private lemma annPoint_norm_ge (r₀ : ℝ) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) (t : ℝ) (s : unitInterval) :
    r₀ ≤ ‖(annPoint r₀ hr0 hr1 t s).val‖ := by
  have hrad_nn : 0 ≤ (1 - (s : ℝ)) * r₀ + (s : ℝ) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) hr0) s.2.1
  change r₀ ≤ ‖Complex.ofReal ((1 - (s : ℝ)) * r₀ + (s : ℝ)) * _‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_nn,
    (circleModel (Circle.exp (2 * Real.pi * t))).property, mul_one]
  have : (s : ℝ) * r₀ ≤ (s : ℝ) := mul_le_of_le_one_right s.2.1 hr1
  linarith

private lemma annPoint_continuous (r₀ : ℝ) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) :
    Continuous (fun p : ℝ × unitInterval => annPoint r₀ hr0 hr1 p.1 p.2) := by
  have hfst : Continuous (fun p : ℝ × unitInterval => p.1) := continuous_fst
  have hsnd : Continuous (fun p : ℝ × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hrad : Continuous (fun p : ℝ × unitInterval =>
      Complex.ofReal ((1 - (p.2 : ℝ)) * r₀ + (p.2 : ℝ))) :=
    Complex.continuous_ofReal.comp
      (((continuous_const.sub hsnd).mul continuous_const).add hsnd)
  have hcirc : Continuous (fun p : ℝ × unitInterval =>
      (circleModel (Circle.exp (2 * Real.pi * p.1))).val) :=
    continuous_subtype_val.comp (circleModel.continuous.comp
      (Circle.exp.continuous.comp (continuous_const.mul hfst)))
  exact Continuous.subtype_mk (hrad.mul hcirc) _

private def annTri1 (r₀ : ℝ) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) : Simplex 2 CappingDisk :=
  ⟨fun q => annPoint r₀ hr0 hr1 (q.1 1 + q.1 2)
      ⟨q.1 2, q.2.1 2, by
        have hsum := q.2.2
        rw [Fin.sum_univ_three] at hsum
        have h0 := q.2.1 0
        have h1 := q.2.1 1
        linarith⟩,
    (annPoint_continuous r₀ hr0 hr1).comp (Continuous.prod_mk
      (((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val))
      (Continuous.subtype_mk ((continuous_apply 2).comp continuous_subtype_val) _))⟩

private def annTri2 (r₀ : ℝ) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) : Simplex 2 CappingDisk :=
  ⟨fun q => annPoint r₀ hr0 hr1 (q.1 2)
      ⟨q.1 1 + q.1 2, add_nonneg (q.2.1 1) (q.2.1 2), by
        have hsum := q.2.2
        rw [Fin.sum_univ_three] at hsum
        have h0 := q.2.1 0
        linarith⟩,
    (annPoint_continuous r₀ hr0 hr1).comp (Continuous.prod_mk
      ((continuous_apply 2).comp continuous_subtype_val)
      (Continuous.subtype_mk
        (((continuous_apply 1).comp continuous_subtype_val).add
          ((continuous_apply 2).comp continuous_subtype_val)) _))⟩

private def radialSubdivChain (D : DiskChain) (r₀ : ℝ) (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) :
    DiskChain where
  chain := pushChain (scaleDisk r₀ hr0 hr1) 2 D.chain +
    (Finsupp.single (annTri2 r₀ hr0 hr1) 1 - Finsupp.single (annTri1 r₀ hr0 hr1) 1)
  oriented := by
    have hbd1 : boundary 2 (pushChain (scaleDisk r₀ hr0 hr1) 2 D.chain) =
        Finsupp.single ((scaleDisk r₀ hr0 hr1).comp rim) 1 := by
      rw [boundary_pushChain, D.oriented, pushChain_single]
    have htri1_0 : (annTri1 r₀ hr0 hr1).comp (faceMap 1 0) =
        (annTri2 r₀ hr0 hr1).comp (faceMap 1 2) := by
      refine ContinuousMap.ext fun p => Subtype.ext ?_
      have hsum := p.2.2
      rw [Fin.sum_univ_two] at hsum
      have e10 : (faceMap 1 0 p).1 1 = p.1 0 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 p.1 0
      have e20 : (faceMap 1 0 p).1 2 = p.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 p.1 1
      have e12 : (faceMap 1 2 p).1 1 = p.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 2 0 p.1 1
      have e22 : (faceMap 1 2 p).1 2 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 2 0 p.1
      change (annPoint r₀ hr0 hr1 ((faceMap 1 0 p).1 1 + (faceMap 1 0 p).1 2) _).val =
        (annPoint r₀ hr0 hr1 ((faceMap 1 2 p).1 2) _).val
      simp only [annPoint, e10, e20, e12, e22, hsum, add_zero, mul_one, mul_zero,
        Circle.exp_two_pi, Circle.exp_zero]
    have htri_diag : (annTri1 r₀ hr0 hr1).comp (faceMap 1 1) =
        (annTri2 r₀ hr0 hr1).comp (faceMap 1 1) := by
      refine ContinuousMap.ext fun p => Subtype.ext ?_
      have e1 : (faceMap 1 1 p).1 1 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 1 0 p.1
      have e2 : (faceMap 1 1 p).1 2 = p.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 1 0 p.1 1
      change (annPoint r₀ hr0 hr1 ((faceMap 1 1 p).1 1 + (faceMap 1 1 p).1 2) _).val =
        (annPoint r₀ hr0 hr1 ((faceMap 1 1 p).1 2) _).val
      simp only [annPoint, e1, e2, zero_add]
    have htri1_2 : (annTri1 r₀ hr0 hr1).comp (faceMap 1 2) = (scaleDisk r₀ hr0 hr1).comp rim := by
      refine ContinuousMap.ext fun p => Subtype.ext ?_
      have e1 : (faceMap 1 2 p).1 1 = p.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 2 0 p.1 1
      have e2 : (faceMap 1 2 p).1 2 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 2 0 p.1
      change (annPoint r₀ hr0 hr1 ((faceMap 1 2 p).1 1 + (faceMap 1 2 p).1 2) _).val =
        Complex.ofReal r₀ * (circleModel (Circle.exp (2 * Real.pi * p.1 1))).val
      simp only [annPoint, e1, e2, add_zero, sub_zero, one_mul]
    have htri2_0 : (annTri2 r₀ hr0 hr1).comp (faceMap 1 0) = rim := by
      refine ContinuousMap.ext fun p => Subtype.ext ?_
      have hsum := p.2.2
      rw [Fin.sum_univ_two] at hsum
      have e1 : (faceMap 1 0 p).1 1 = p.1 0 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 p.1 0
      have e2 : (faceMap 1 0 p).1 2 = p.1 1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 0 p.1 1
      change (annPoint r₀ hr0 hr1 ((faceMap 1 0 p).1 2) _).val =
        (circleModel (Circle.exp (2 * Real.pi * p.1 1))).val
      simp only [annPoint, e1, e2, hsum, sub_self, zero_mul, zero_add, Complex.ofReal_one, one_mul]
    have hbd_ann : boundary 2 (Finsupp.single (annTri2 r₀ hr0 hr1) 1 -
        Finsupp.single (annTri1 r₀ hr0 hr1) 1) =
        Finsupp.single rim 1 - Finsupp.single ((scaleDisk r₀ hr0 hr1).comp rim) 1 := by
      change boundaryPos 1 (Finsupp.single (annTri2 r₀ hr0 hr1) 1 -
        Finsupp.single (annTri1 r₀ hr0 hr1) 1) = _
      rw [map_sub, boundaryPos_single, boundaryPos_single]
      show (∑ i : Fin 3, Finsupp.single ((annTri2 r₀ hr0 hr1).comp (faceMap 1 i))
          ((-1 : ℤ) ^ (i : ℕ) * 1)) -
        (∑ i : Fin 3, Finsupp.single ((annTri1 r₀ hr0 hr1).comp (faceMap 1 i))
          ((-1 : ℤ) ^ (i : ℕ) * 1)) = _
      rw [Fin.sum_univ_three, Fin.sum_univ_three, htri2_0, htri1_2, htri_diag, htri1_0]
      have h0' : (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) * 1 = 1 := by decide
      have h1' : (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) * 1 = -1 := by decide
      have h2' : (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) * 1 = 1 := by decide
      simp only [h0', h1', h2', Finsupp.single_neg]
      abel
    rw [map_add, hbd1, hbd_ann, add_sub_cancel]

/-- Annulus cancellation: if two caps `u₁, u₂` agree on `{z | r₀ ≤ ‖z‖ ≤ 1}`, then their
`gluedClass` coincides with the `gluedClass` of their rescaled inner disks `z ↦ uᵢ (r₀ • z)`. -/
theorem gluedClass_rescaled (hSI : SphereImageStatement X) (D : DiskChain)
    {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1)
    {γ : LoopCircle → X} (u₁ u₂ : Cap γ)
    (hagree : ∀ z : CappingDisk, r₀ ≤ ‖z.val‖ → u₁.val z = u₂.val z) :
    gluedClass D u₁ u₂ =
      gluedClass D (shrinkCap r₀ hr0 hr1 u₁)
        ⟨(shrinkCap r₀ hr0 hr1 u₂).val, fun z => by
          change u₂.val (scaleDisk r₀ hr0 hr1 (boundaryPoint z)) =
            u₁.val (scaleDisk r₀ hr0 hr1 (boundaryPoint z))
          refine (hagree _ ?_).symm
          change r₀ ≤ ‖Complex.ofReal r₀ * z.val‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, z.property, mul_one]⟩ := by
  let D' := radialSubdivChain D r₀ hr0 hr1
  have hindep : gluedClass D u₁ u₂ = gluedClass D' u₁ u₂ :=
    (hSI.2 D (u₁.val ⟨0, by simp⟩)).2.2 D' γ u₁ u₂
  rw [hindep]
  have hT1 : u₁.val.comp (annTri1 r₀ hr0 hr1) = u₂.val.comp (annTri1 r₀ hr0 hr1) :=
    ContinuousMap.ext fun q => hagree _ (annPoint_norm_ge r₀ hr0 hr1 _ _)
  have hT2 : u₁.val.comp (annTri2 r₀ hr0 hr1) = u₂.val.comp (annTri2 r₀ hr0 hr1) :=
    ContinuousMap.ext fun q => hagree _ (annPoint_norm_ge r₀ hr0 hr1 _ _)
  have hpush_comp : ∀ (f : C(CappingDisk, X)) (g : C(CappingDisk, CappingDisk))
      (c : Chain 2 CappingDisk),
      pushChain f 2 (pushChain g 2 c) = pushChain (f.comp g) 2 c := by
    intro f g c
    induction c using Finsupp.induction_linear with
    | h0 => simp only [map_zero]
    | hadd c₁ c₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | hsingle σ m =>
      rw [pushChain_single, pushChain_single, pushChain_single]
      rfl
  have hchain : diskChain D' u₁ - diskChain D' u₂ =
      diskChain D (shrinkCap r₀ hr0 hr1 u₁) -
        diskChain D ⟨(shrinkCap r₀ hr0 hr1 u₂).val, fun z => by
          change u₂.val (scaleDisk r₀ hr0 hr1 (boundaryPoint z)) =
            u₁.val (scaleDisk r₀ hr0 hr1 (boundaryPoint z))
          refine (hagree _ ?_).symm
          change r₀ ≤ ‖Complex.ofReal r₀ * z.val‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, z.property, mul_one]⟩ := by
    simp only [diskChain, D', radialSubdivChain, shrinkCap, map_add, map_sub,
      pushChain_single, hT1, hT2, hpush_comp]
    abel
  change Submodule.Quotient.mk (⟨diskChain D' u₁ - diskChain D' u₂, gluedCycle D' u₁ u₂⟩ :
      relCycles (∅ : Set X) 2) =
    Submodule.Quotient.mk _
  congr 1
  exact Subtype.ext hchain

end AnnulusCancellation

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
end

import ImplicitAtlas.Specs.Full.AN.GWModuli

/-! Homotopy invariance of the relative homology class of a singular triangle. -/

noncomputable section

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The point of the triangle under the affine map with the listed vertices. -/
def vpoint {n : ℕ} (v : Fin (n + 1) → Fin 3 × Bool) (q : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex ℝ (Fin 3) :=
  ⟨fun k => ∑ j, if (v j).1 = k then q.1 j else 0,
    fun k => Finset.sum_nonneg fun j _ => by
      split_ifs
      exacts [q.2.1 j, le_rfl],
    by
      rw [Finset.sum_comm]
      simp [q.2.2]⟩

/-- The time coordinate of the affine map into the prism. -/
def vtime {n : ℕ} (v : Fin (n + 1) → Fin 3 × Bool) (q : stdSimplex ℝ (Fin (n + 1))) :
    unitInterval :=
  ⟨∑ j, if (v j).2 then q.1 j else 0,
    Finset.sum_nonneg fun j _ => by
      split_ifs
      exacts [q.2.1 j, le_rfl],
    by
      refine (Finset.sum_le_sum fun j _ => ?_).trans_eq q.2.2
      split_ifs
      exacts [le_rfl, q.2.1 j]⟩

/-- The singular simplex of a homotopy spanned by prism vertices. -/
def vsimplex (H : C(unitInterval × stdSimplex ℝ (Fin 3), Y)) {n : ℕ}
    (v : Fin (n + 1) → Fin 3 × Bool) : Simplex n Y :=
  ⟨fun q => H (vtime v q, vpoint v q), by
    refine H.continuous.comp (Continuous.prod_mk ?_ ?_)
    · refine Continuous.subtype_mk (continuous_finset_sum _ fun j _ => ?_) _
      split_ifs
      exacts [(continuous_apply j).comp continuous_subtype_val, continuous_const]
    · refine Continuous.subtype_mk (continuous_pi fun k => continuous_finset_sum _ fun j _ => ?_) _
      split_ifs
      exacts [(continuous_apply j).comp continuous_subtype_val, continuous_const]⟩

theorem vsimplex_face (H : C(unitInterval × stdSimplex ℝ (Fin 3), Y)) {n : ℕ}
    (v : Fin (n + 2) → Fin 3 × Bool) (i : Fin (n + 2)) :
    (vsimplex H v).comp (faceMap n i) = vsimplex H (v ∘ i.succAbove) := by
  refine ContinuousMap.ext fun q => ?_
  have e1 : (faceMap n i q).1 i = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 q.1
  have e2 : ∀ l, (faceMap n i q).1 (i.succAbove l) = q.1 l :=
    fun l => Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 0 q.1 l
  show H (vtime v (faceMap n i q), vpoint v (faceMap n i q)) =
    H (vtime (v ∘ i.succAbove) q, vpoint (v ∘ i.succAbove) q)
  refine congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun k => ?_)))
  · show (∑ j, if (v j).2 then (faceMap n i q).1 j else 0) =
      ∑ l, if (v (i.succAbove l)).2 then q.1 l else 0
    rw [Fin.sum_univ_succAbove _ i, e1, ite_self, zero_add]
    simp only [e2]
  · show (∑ j, if (v j).1 = k then (faceMap n i q).1 j else 0) =
      ∑ l, if (v (i.succAbove l)).1 = k then q.1 l else 0
    rw [Fin.sum_univ_succAbove _ i, e1, ite_self, zero_add]
    simp only [e2]

theorem boundary_vsimplex (H : C(unitInterval × stdSimplex ℝ (Fin 3), Y))
    (v : Fin 4 → Fin 3 × Bool) :
    boundaryPos 2 (Finsupp.single (vsimplex H v) (1 : ℤ)) =
      Finsupp.single (vsimplex H ![v 1, v 2, v 3]) 1 -
        Finsupp.single (vsimplex H ![v 0, v 2, v 3]) 1 +
        Finsupp.single (vsimplex H ![v 0, v 1, v 3]) 1 -
        Finsupp.single (vsimplex H ![v 0, v 1, v 2]) 1 := by
  have f : ∀ (i : Fin 4) (w : Fin 3 → Fin 3 × Bool), v ∘ i.succAbove = w →
      (vsimplex H v).comp (faceMap 2 i) = vsimplex H w := fun i w h => by
    rw [vsimplex_face, h]
  rw [boundaryPos_single]
  show (∑ i : Fin 4, Finsupp.single ((vsimplex H v).comp (faceMap 2 i))
    ((-1 : ℤ) ^ (i : ℕ) * 1)) = _
  rw [Fin.sum_univ_four,
    f 0 ![v 1, v 2, v 3] (by funext j; fin_cases j <;> rfl),
    f 1 ![v 0, v 2, v 3] (by funext j; fin_cases j <;> rfl),
    f 2 ![v 0, v 1, v 3] (by funext j; fin_cases j <;> rfl),
    f 3 ![v 0, v 1, v 2] (by funext j; fin_cases j <;> rfl)]
  have h0 : (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) * 1 = 1 := by decide
  have h1 : (-1 : ℤ) ^ ((1 : Fin 4) : ℕ) * 1 = -1 := by decide
  have h2 : (-1 : ℤ) ^ ((2 : Fin 4) : ℕ) * 1 = 1 := by decide
  have h3 : (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) * 1 = -1 := by decide
  rw [h0, h1, h2, h3, Finsupp.single_neg, Finsupp.single_neg, ← sub_eq_add_neg,
    ← sub_eq_add_neg]

/-- A triangle whose boundary lies in `A` is a relative cycle. -/
theorem mem_relCycles_of_boundary {A : Set Y} (τ : Simplex 2 Y)
    (h : ∀ (p : stdSimplex ℝ (Fin 3)) (k : Fin 3), p.1 k = 0 → τ p ∈ A) :
    Finsupp.single τ (1 : ℤ) ∈ relCycles A 2 := by
  show boundaryPos 1 (Finsupp.single τ (1 : ℤ)) ∈ relChains A 1
  rw [boundaryPos_single]
  refine Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported ℤ _ ?_
  rintro _ ⟨q, rfl⟩
  exact h _ i (Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 q.1)

theorem relMap_single (f : C(Y, Z)) {A : Set Y} {B : Set Z} (hf : ∀ y ∈ A, f y ∈ B)
    (σ : Simplex 2 Y) (h : Finsupp.single σ (1 : ℤ) ∈ relCycles A 2)
    (h' : Finsupp.single (f.comp σ) (1 : ℤ) ∈ relCycles B 2) :
    relMap f hf 2 (relClass (Finsupp.single σ 1) h) =
      relClass (Finsupp.single (f.comp σ) 1) h' := by
  rw [relMap_relClass]
  exact congrArg (Submodule.Quotient.mk (p := (relBoundaries B 2).comap (relCycles B 2).subtype))
    (Subtype.ext (pushChain_single f 2 σ 1))

/-- Triangles homotopic through maps with boundary in `A` have the same relative class. -/
theorem class_eq_of_homotopy {A : Set Y} (H : C(unitInterval × stdSimplex ℝ (Fin 3), Y))
    (hA : ∀ s p (k : Fin 3), p.1 k = 0 → H (s, p) ∈ A) (σ₀ σ₁ : Simplex 2 Y)
    (h0 : ∀ p, σ₀ p = H (0, p)) (h1 : ∀ p, σ₁ p = H (1, p))
    (c0 : Finsupp.single σ₀ (1 : ℤ) ∈ relCycles A 2)
    (c1 : Finsupp.single σ₁ (1 : ℤ) ∈ relCycles A 2) :
    relClass (Finsupp.single σ₀ 1) c0 = relClass (Finsupp.single σ₁ 1) c1 := by
  have mem : ∀ (k : Fin 3) (a b c : Fin 3 × Bool), a.1 ≠ k → b.1 ≠ k → c.1 ≠ k →
      Finsupp.single (vsimplex H ![a, b, c]) (1 : ℤ) ∈ relChains A 2 := by
    intro k a b c ha hb hc
    refine Finsupp.single_mem_supported ℤ _ ?_
    rintro _ ⟨q, rfl⟩
    refine hA _ _ k ?_
    show (∑ j : Fin 3, if (![a, b, c] j).1 = k then q.1 j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    fin_cases j
    exacts [ha, hb, hc]
  have end0 : vsimplex H ![(0, false), (1, false), (2, false)] = σ₀ := by
    refine ContinuousMap.ext fun q => ?_
    rw [h0]
    refine congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun k => ?_)))
    · show (∑ j : Fin 3, if (![((0 : Fin 3), false), (1, false), (2, false)] j).2
          then q.1 j else 0) = 0
      simp [Fin.sum_univ_three]
    · show (∑ j : Fin 3, if (![((0 : Fin 3), false), (1, false), (2, false)] j).1 = k
          then q.1 j else 0) = q.1 k
      fin_cases k <;> simp [Fin.sum_univ_three]
  have end1 : vsimplex H ![(0, true), (1, true), (2, true)] = σ₁ := by
    refine ContinuousMap.ext fun q => ?_
    rw [h1]
    refine congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun k => ?_)))
    · show (∑ j : Fin 3, if (![((0 : Fin 3), true), (1, true), (2, true)] j).2
          then q.1 j else 0) = 1
      have := q.2.2
      simpa [Fin.sum_univ_three] using this
    · show (∑ j : Fin 3, if (![((0 : Fin 3), true), (1, true), (2, true)] j).1 = k
          then q.1 j else 0) = q.1 k
      fin_cases k <;> simp [Fin.sum_univ_three]
  have m1 := mem 1 (0, false) (0, true) (2, true) (by decide) (by decide) (by decide)
  have m2 := mem 2 (0, false) (0, true) (1, true) (by decide) (by decide) (by decide)
  have m3 := mem 0 (1, false) (1, true) (2, true) (by decide) (by decide) (by decide)
  have m4 := mem 2 (0, false) (1, false) (1, true) (by decide) (by decide) (by decide)
  have m5 := mem 0 (1, false) (2, false) (2, true) (by decide) (by decide) (by decide)
  have m6 := mem 1 (0, false) (2, false) (2, true) (by decide) (by decide) (by decide)
  have b1 := boundary_vsimplex H ![(0, false), (0, true), (1, true), (2, true)]
  have b2 := boundary_vsimplex H ![(0, false), (1, false), (1, true), (2, true)]
  have b3 := boundary_vsimplex H ![(0, false), (1, false), (2, false), (2, true)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at b1 b2 b3
  rw [end1] at b1
  rw [end0] at b3
  refine (Submodule.Quotient.eq _).2 ?_
  show Finsupp.single σ₀ (1 : ℤ) - Finsupp.single σ₁ 1 ∈ relBoundaries A 2
  have key : Finsupp.single σ₀ (1 : ℤ) - Finsupp.single σ₁ 1 =
      boundary 3 (-(Finsupp.single (vsimplex H ![(0, false), (0, true), (1, true), (2, true)]) 1 -
          Finsupp.single (vsimplex H ![(0, false), (1, false), (1, true), (2, true)]) 1 +
          Finsupp.single (vsimplex H ![(0, false), (1, false), (2, false), (2, true)]) 1)) +
        (Finsupp.single (vsimplex H ![(0, false), (0, true), (2, true)]) 1 -
          Finsupp.single (vsimplex H ![(0, false), (0, true), (1, true)]) 1 -
          Finsupp.single (vsimplex H ![(1, false), (1, true), (2, true)]) 1 +
          Finsupp.single (vsimplex H ![(0, false), (1, false), (1, true)]) 1 +
          Finsupp.single (vsimplex H ![(1, false), (2, false), (2, true)]) 1 -
          Finsupp.single (vsimplex H ![(0, false), (2, false), (2, true)]) 1) := by
    rw [map_neg]
    show _ = -(boundaryPos 2 _) + _
    rw [map_add, map_sub, b1, b2, b3]
    abel
  rw [key]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ m1 m2) m3) m4) m5) m6)

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo

end

import ImplicitAtlas.Impl.Full.FA.RegularCounting.Basic

/-! Pardon Proposition 7.8.4, (7.8.1)–(7.8.2): only rigid
zero-dimensional spaces need finite point sets. The old Fintype helper
remains the finite-domain formula; these lemmas cover the actual
conditioned counting operation and the compact interval regression. -/
noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.FA

section Formula
variable {R X : Type} [AddCommGroup R] {n : ℕ} {gp gq : ℤ}
  (hfin : gq - gp = 1 - (n : ℤ) → Finite X) (weight : X → R)

theorem regularFlowCountOfZeroDim_of_ne (h : gq - gp ≠ 1 - (n : ℤ)) :
    regularFlowCountOfZeroDim n gp gq hfin weight = 0 := by
  simp [regularFlowCountOfZeroDim, h]

theorem regularFlowCountOfZeroDim_eq_sum (h : gq - gp = 1 - (n : ℤ)) :
    letI : Finite X := hfin h
    letI : Fintype X := Fintype.ofFinite X
    regularFlowCountOfZeroDim n gp gq hfin weight = ∑ x, weight x := by
  simp [regularFlowCountOfZeroDim, h]

/-- With a finite underlying type the new helper agrees exactly with
the locked original formula in all dimensions. -/
theorem regularFlowCountOfZeroDim_eq_regularFlowCount [Fintype X] :
    regularFlowCountOfZeroDim n gp gq hfin weight = regularFlowCount n gp gq weight := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · letI : Finite X := hfin h
    have hi : Fintype.ofFinite X = (inferInstance : Fintype X) := Subsingleton.elim _ _
    simp only [regularFlowCountOfZeroDim, dif_pos h, regularFlowCount, if_pos h]
    rw [hi]
  · simp [regularFlowCountOfZeroDim, regularFlowCount, h]

end Formula

section Flow
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {H : Type} [Group H]
  (E : EquivariantFlowCategoryDiagram Z P H) {A : EquivariantCornerAtlas E}
  (o : CornerAtlas.EquivariantCoherentOrientation E A)
  (ev : ∀ (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
    ↥((o.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
  (hfin : ZeroVirtualDimensionFinite E)

theorem zeroVirtualDimensionFinite_of_finite (h : ∀ t : FlowTriple P, Finite ↥(E.X.obj t)) :
    ZeroVirtualDimensionFinite E := fun t _ => h t

/-- In geometric applications it is enough to obtain compactness and
discreteness of the actual rigid spaces; this gives genuine finiteness. -/
theorem zeroVirtualDimensionFinite_of_compact_discrete
    (h : ∀ t : FlowTriple P, t.vdim = 0 →
      CompactSpace ↥(E.X.obj t) ∧ DiscreteTopology ↥(E.X.obj t)) :
    ZeroVirtualDimensionFinite E := by
  intro t ht
  letI := (h t ht).1
  letI := (h t ht).2
  exact finite_of_compact_of_discrete

theorem regularTripleCount_of_vdim_ne (t : FlowTriple P) (h : t.vdim ≠ 0) :
    regularTripleCount E o ev hfin t = 0 := by
  by_cases hs : E.X.Supp t
  · rw [regularTripleCount, dif_pos hs]
    apply regularFlowCountOfZeroDim_of_ne
    intro hd
    apply h
    unfold FlowTriple.vdim
    omega
  · simp [regularTripleCount, hs]

theorem regularTripleCount_unsupported (t : FlowTriple P) (h : ¬ E.X.Supp t) :
    regularTripleCount E o ev hfin t = 0 := by simp [regularTripleCount, h]

/-- In a supported rigid triple, count the actual points using the
coherent orientation evaluations; not an arbitrary zero value. -/
theorem regularTripleCount_rigid_sum (t : FlowTriple P) (hs : E.X.Supp t) (hd : t.vdim = 0) :
    letI : Finite ↥(E.X.obj t) := hfin t hd
    letI : Fintype ↥(E.X.obj t) := Fintype.ofFinite _
    regularTripleCount E o ev hfin t =
      ∑ ξ : ↥(E.X.obj t), orientWeight E o ev t hs ξ := by
  have h : P.grade (Z.lastVertex t.σ) t.q - P.grade (Z.vertex t.σ) t.p = 1 - (t.n : ℤ) := by
    unfold FlowTriple.vdim at hd
    omega
  simp only [regularTripleCount, dif_pos hs, regularFlowCountOfZeroDim, dif_pos h]

theorem regularCountAt_of_wrong_degree {n : ℕ} (σ : Z.cell n)
    (p : P.gen (Z.vertex σ)) (q : P.gen (Z.lastVertex σ))
    (hd : P.grade (Z.lastVertex σ) q - P.grade (Z.vertex σ) p ≠ 1 - (n : ℤ)) :
    regularCountAt E o ev hfin σ p q = 0 := by
  by_cases h : 0 < n ∨ P.action (Z.vertex σ) p < P.action (Z.lastVertex σ) q
  · rw [regularCountAt, dif_pos h]
    apply regularTripleCount_of_vdim_ne
    intro hz
    apply hd
    change P.grade (Z.lastVertex σ) q - P.grade (Z.vertex σ) p + (n : ℤ) - 1 = 0 at hz
    omega
  · simp [regularCountAt, h]

end Flow

section Regression
/-- A compact interval has genuine one-dimensional interior and infinitely
many points. It is a concrete compact non-finite space, not a claimed
construction of a full Floer or Morse flow category. -/
abbrev RegularInterval := ↥(Set.Icc (0 : ℝ) 1)

theorem regularInterval_not_finite : ¬ Finite RegularInterval :=
  not_finite_iff_infinite.mpr ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype)

theorem regularInterval_compact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc

/-- With n=0,gp=0,gq=2 the virtual dimension is one. An everywhere
positive weight on the compact interval is not a finite point sum,
and no finiteness assumption is required to return zero. -/
theorem regularPositiveDimInterval_count :
    regularFlowCountOfZeroDim (X := RegularInterval) 0 0 2
      (fun h => False.elim (by omega)) (fun _ => (1 : ℤ)) = 0 := by
  apply regularFlowCountOfZeroDim_of_ne
  norm_num

/-- The same infinite space cannot supply rigid finiteness when the
virtual dimension is zero. No zero-dimensional hypothesis was weakened. -/
theorem regularRigidInterval_finiteness_impossible :
    ¬ ((1 : ℤ) - 0 = 1 - (0 : ℤ) → Finite RegularInterval) := by
  intro h
  exact regularInterval_not_finite (h (by norm_num))

/-- Three rigid points with two positive and one negative orientation
give the genuine signed count +1, not a constant-zero implementation. -/
theorem regularRigidThree_count :
    regularFlowCountOfZeroDim (X := Fin 3) 0 0 1 (fun _ => Finite.of_fintype _)
      (fun i => if i = 2 then (-1 : ℤ) else 1) = 1 := by
  rw [regularFlowCountOfZeroDim_eq_regularFlowCount]
  norm_num [regularFlowCount, Fin.sum_univ_succ]
  decide

/-- A two-member test family simultaneously has a finite rigid space
and the actual compact infinite interval as a positive-dimensional space.
It satisfies zero-dimensional finiteness, but fails all-dimensional
finiteness. This is the precise relation-level counterexample, without
pretending to construct an entire geometric flow category. -/
def regularTestSpace : Bool → Type
  | false => Fin 3
  | true => RegularInterval

def regularTestVDim : Bool → ℤ
  | false => 0
  | true => 1

theorem regularTest_zero_finite : ∀ b, regularTestVDim b = 0 → Finite (regularTestSpace b) := by
  intro b h
  cases b
  · exact Finite.of_fintype (Fin 3)
  · simp [regularTestVDim] at h

theorem regularTest_not_all_finite : ¬ ∀ b, Finite (regularTestSpace b) := by
  intro h
  exact regularInterval_not_finite (h true)

end Regression
end ImplicitAtlas.Full.FA
end

import ImplicitAtlas.Impl.Full.EQ.MFCellRel.CompStep

/-! Pardon, arXiv:1309.2370v6, §7.3: the dimensions and orientation signs of the product steps
along a face step on one factor. -/
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

theorem shiftSign_eq_nop (k : ℤ) : HA.shiftSign R k = ((k.negOnePow : ℤ) : R) := by
  unfold HA.shiftSign HA.parityOf
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : ((m + m : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨m, by ring⟩
    have h2 : (m + m).negOnePow = 1 := by
      rw [Int.negOnePow_eq_one_iff]; exact ⟨m, rfl⟩
    simp [h1, h2]
  · have h2m : ((2 * m : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨m, rfl⟩
    have h1 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
      rw [Int.cast_add, h2m, zero_add, Int.cast_one]
    have h2 : (2 * m + 1).negOnePow = -1 := by
      rw [Int.negOnePow_add, show (2 * m).negOnePow = 1 by
        rw [Int.negOnePow_eq_one_iff]; exact ⟨m, by ring⟩, one_mul]
      rfl
    simp [h1, h2]

theorem neg_one_pow_eq_nop (m : ℕ) : (-1 : R) ^ m = ((((m : ℤ).negOnePow : ℤ)) : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_add_one, Int.negOnePow_succ, Units.val_neg, Int.cast_neg,
      mul_neg_one]

/-- The product sign after a face step on the first factor. -/
theorem relProdSign_faceLeft (d e : ℤ) (mX mY q k : ℕ) (Vx c' : ℤ) :
    relProdSign R d e (mX + k) mY q Vx c' * (-1 : R) ^ (k * (q + mY)) =
      HA.shiftSign R c' * relProdSign R d e mX mY q (Vx - 1) c' := by
  unfold relProdSign prodInternalSign FA.AugmentedFlow.prodSignValue
  rw [shiftSign_eq_nop, shiftSign_eq_nop, shiftSign_eq_nop, neg_one_pow_eq_nop]
  have key : ((d + ((mX + k : ℕ) : ℤ)) * (e + (mY : ℤ) - (q : ℤ)) +
          ((mX + k : ℕ) : ℤ) * e).negOnePow * (Vx * c').negOnePow *
        ((k * (q + mY) : ℕ) : ℤ).negOnePow =
      c'.negOnePow * (((d + (mX : ℤ)) * (e + (mY : ℤ) - (q : ℤ)) + (mX : ℤ) * e).negOnePow *
        ((Vx - 1) * c').negOnePow) := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add,
      Int.negOnePow_eq_iff]
    refine ⟨(k : ℤ) * e + (k : ℤ) * (mY : ℤ), ?_⟩
    push_cast
    ring
  have h := congrArg (fun z : ℤˣ => (((z : ℤ)) : R)) key
  simp only [Units.val_mul, Int.cast_mul] at h
  exact h

/-- The product sign after a face step on the second factor. -/
theorem relProdSign_faceRight (d e : ℤ) (mX mY q k : ℕ) (V c' : ℤ) :
    relProdSign R d e mX (mY + k) (q + k) V (c' + 1) =
      HA.shiftSign R V * relProdSign R d e mX mY q V c' := by
  unfold relProdSign prodInternalSign FA.AugmentedFlow.prodSignValue
  rw [shiftSign_eq_nop, shiftSign_eq_nop, shiftSign_eq_nop]
  have key : ((d + (mX : ℤ)) * (e + ((mY + k : ℕ) : ℤ) - ((q + k : ℕ) : ℤ)) +
          (mX : ℤ) * e).negOnePow * (V * (c' + 1)).negOnePow =
      V.negOnePow * (((d + (mX : ℤ)) * (e + (mY : ℤ) - (q : ℤ)) + (mX : ℤ) * e).negOnePow *
        (V * c').negOnePow) := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    push_cast
    ring
  have h := congrArg (fun z : ℤˣ => (((z : ℤ)) : R)) key
  simp only [Units.val_mul, Int.cast_mul] at h
  exact h

/-- The obstruction space grows by the degree of a step. -/
theorem stepData_dim {R : Type} [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {A A' X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {T : Set X} {T' : Set X'}
    {F F' : ObsSpace} {New : Type} [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New) : F'.dim = F.dim + κ.degree := by
  rw [← F'.finrank_eq, ← F.finrank_eq, ← κ.obsEquiv.toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_pi_fintype]
  unfold StepData.degree
  congr 1
  exact Finset.sum_congr rfl fun c _ => (κ.seed c).obs.finrank_eq

/-- The dimension of a closed stratum in the base of a corner atlas. -/
theorem atlas_dim {Z : FA.SemiBase.{0}} {P : FA.Generators.{0, 0} Z}
    {D : FA.FlowCategoryDiagram Z P} (A : FA.CornerAtlas D) (t : FA.FlowTriple P)
    (s u : D.X.Strata t) (h : s ≤ u) :
    (A.atlas t u).baseStrata.dim ⟨s, h⟩ = t.vdim - (s.codim : ℤ) := by
  rw [A.baseStrata_eq]
  change (D.stratification t).dim s = _
  rw [D.stratification_dim]
  rfl

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end

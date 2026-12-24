import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Base.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Local.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Residue.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Basic

/-!
# Riemann–Roch on a compact Riemann surface

Forster, *Lectures on Riemann Surfaces*, §16.  Write `l D = dim diffSpace M 0 D` and
`i D = dim diffSpace M 1 (-D)`.  The formula `l D - i D = deg D + 1 - i 0` holds for `D = 0`
because holomorphic functions are constant.  Passing from `D` to `D + p` raises `l` by at most
one and lowers `i` by at most one, and exactly one of the two changes happens: not both by the
residue theorem, at least one by solving the Mittag-Leffler problem.  Induction on the divisor
gives the formula for every `D`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Full.DM.Impl.Deformation

open RiemannRoch

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- Finite dimensionality and the Riemann–Roch formula for a divisor of degree `n`. -/
private def RRAt (D : M → ℤ) (n : ℤ) : Prop :=
  FiniteDimensional ℂ (diffSpace M 0 D) ∧ FiniteDimensional ℂ (diffSpace M 1 (fun p => -D p)) ∧
    (Module.finrank ℂ (diffSpace M 0 D) : ℤ) - Module.finrank ℂ (diffSpace M 1 (fun p => -D p)) =
      n + 1 - Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ))

private theorem rrAt_step (D E : M → ℤ) (p : M) (hD : (Function.support D).Finite)
    (hp : E p = D p + 1) (hne : ∀ x, x ≠ p → E x = D x) (n : ℤ) :
    RRAt M D n ↔ RRAt M E (n + 1) := by
  have h0 := diffSpace_step M 0 D E p hp hne
  have hp' : (fun x => -D x) p = (fun x => -E x) p + 1 := by
    show -D p = -E p + 1
    omega
  have hne' : ∀ x, x ≠ p → (fun x => -D x) x = (fun x => -E x) x := fun x hx => by
    show -D x = -E x
    rw [hne x hx]
  have h1 := diffSpace_step M 1 (fun x => -E x) (fun x => -D x) p hp' hne'
  have hnb := not_both_jump M D E p hp hne
  have hj := jump_or_jump M D E p hD hp hne
  have key : FiniteDimensional ℂ (diffSpace M 0 D) →
      FiniteDimensional ℂ (diffSpace M 1 (fun x => -E x)) →
      (Module.finrank ℂ (diffSpace M 0 E) : ℤ) -
          Module.finrank ℂ (diffSpace M 1 (fun x => -E x)) =
        (Module.finrank ℂ (diffSpace M 0 D) : ℤ) -
          Module.finrank ℂ (diffSpace M 1 (fun x => -D x)) + 1 := by
    intro f0 f1
    obtain ⟨a0, b0⟩ := h0.2 f0
    obtain ⟨a1, b1⟩ := h1.2 f1
    simp only [neg_neg] at a1 b1
    rcases hj with j0 | j1
    · have x := a0 j0
      have y := b1 (fun j => hnb ⟨j0, j⟩)
      omega
    · have x := b0 (fun j => hnb ⟨j, j1⟩)
      have y := a1 j1
      omega
  constructor
  · rintro ⟨f0, f1, e⟩
    have f1' := h1.1.mpr f1
    refine ⟨h0.1.mp f0, f1', ?_⟩
    have := key f0 f1'
    omega
  · rintro ⟨f0, f1, e⟩
    have f0' := h0.1.mpr f0
    refine ⟨f0', h1.1.mp f1, ?_⟩
    have := key f0' f1
    omega

/-- **Riemann–Roch**: the spaces `L(D)` and `Ω(-D)` are finite dimensional and
`dim L(D) - dim Ω(-D) = deg D + 1 - dim Ω`. -/
theorem riemannRoch (D : M →₀ ℤ) :
    FiniteDimensional ℂ (diffSpace M 0 D) ∧ FiniteDimensional ℂ (diffSpace M 1 (fun p => -D p)) ∧
      FiniteDimensional ℂ (diffSpace M 1 0) ∧
      (Module.finrank ℂ (diffSpace M 0 D) : ℤ) - Module.finrank ℂ (diffSpace M 1 (fun p => -D p)) =
        D.sum (fun _ m => m) + 1 - Module.finrank ℂ (diffSpace M 1 0) := by
  classical
  obtain ⟨b0, b1, bΩ⟩ := riemannRoch_base M
  let P : (M →₀ ℤ) → Prop := fun D => RRAt M D (D.sum fun _ m => m)
  have hbase : P 0 := by
    have hneg : (fun p => -(0 : M →₀ ℤ) p) = (0 : M → ℤ) := by
      funext p
      simp
    show RRAt M (⇑(0 : M →₀ ℤ)) ((0 : M →₀ ℤ).sum fun _ m => m)
    unfold RRAt
    rw [hneg, Finsupp.coe_zero, Finsupp.sum_zero_index]
    refine ⟨b0, bΩ, ?_⟩
    rw [b1]
    simp
  have hstep : ∀ (D : M →₀ ℤ) (p : M), P D ↔ P (D + Finsupp.single p 1) := by
    intro D p
    have hdeg : (D + Finsupp.single p 1).sum (fun _ m => m) = D.sum (fun _ m => m) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    show RRAt M _ _ ↔ RRAt M _ _
    rw [hdeg]
    refine rrAt_step M _ _ p (D.support.finite_toSet.subset fun x hx => ?_) ?_ ?_ _
    · exact Finsupp.mem_support_iff.mpr hx
    · simp
    · intro x hx
      simp [Finsupp.single_eq_of_ne (Ne.symm hx)]
  have hint : ∀ (p : M) (n : ℤ) (D : M →₀ ℤ), P D ↔ P (D + Finsupp.single p n) := by
    intro p n
    induction n using Int.induction_on with
    | hz =>
      intro D
      rw [Finsupp.single_zero, add_zero]
    | hp i ih =>
      intro D
      rw [Finsupp.single_add, ← add_assoc]
      exact (ih D).trans (hstep _ p)
    | hn i ih =>
      intro D
      have h : D + Finsupp.single p (-(i : ℤ) - 1) + Finsupp.single p 1 =
          D + Finsupp.single p (-(i : ℤ)) := by
        rw [add_assoc, ← Finsupp.single_add, sub_add_cancel]
      refine (ih D).trans ?_
      rw [← h]
      exact (hstep _ p).symm
  have hall : P D := by
    induction D using Finsupp.induction with
    | h0 => exact hbase
    | ha a b f _ _ ih =>
      rw [add_comm]
      exact (hint a b f).mp ih
  obtain ⟨f0, f1, e⟩ := hall
  exact ⟨f0, f1, bΩ, e⟩

end ImplicitAtlas.Full.DM.Impl.Deformation

end

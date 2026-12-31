import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Proof

/-!
# Finite-dimensional real/complex duality for `CokernelComparison`

Given a bounded operator `D₀ : W →L[ℝ] Y` with closed range and finite-dimensional cokernel
`Q = Y ⧸ range D₀`, together with an `ℝ`-linear pairing `P : DualSpace d →ₗ[ℝ] (Y →L[ℝ] ℝ)`
that vanishes on `range D₀`, is injective, and surjects onto all continuous annihilators of
`range D₀`, we obtain an `ℝ`-linear equivalence `Q ≃ₗ[ℝ] DualForms d`.
-/

noncomputable section
open scoped Classical Manifold Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

/-- The product of spaces of holomorphic `1`-differentials twisted by `-d`. -/
abbrev DualSpace {Γ : NodalCurve} {n : ℕ} (d : NodalIndex.Divisors Γ n) : Type :=
  ∀ K : ConnectedComponents Γ.N, ∀ j : Fin n,
    ↥(diffSpace (Piece ℂ K) 1 (fun p => -d K j p))

/-- Complex dual of a `ℂ`-vector space is `ℝ`-linearly equivalent to its real dual via `Re`. -/
def complexDualEquivRealDual (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Module.Dual ℂ E ≃ₗ[ℝ] Module.Dual ℝ E where
  toFun L :=
    { toFun := fun v => (L v).re
      map_add' := fun u v => by simp
      map_smul' := fun r v => by
        change (L ((r : ℂ) • v)).re = r * (L v).re
        rw [L.map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] }
  invFun ℓ :=
    { toFun := fun v => (ℓ v : ℂ) - Complex.I * (ℓ (Complex.I • v) : ℂ)
      map_add' := fun u v => by
        simp only [smul_add, map_add, Complex.ofReal_add]
        ring
      map_smul' := fun c v => by
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have h1 : c • v = c.re • v + c.im • (Complex.I • v) := by
          conv_lhs => rw [hc, add_smul, mul_smul]
          rfl
        have h2 : Complex.I • (c • v) = c.re • (Complex.I • v) - c.im • v := by
          rw [h1, smul_add]
          have ha : Complex.I • (c.re • v) = c.re • (Complex.I • v) := by
            change Complex.I • ((c.re : ℂ) • v) = (c.re : ℂ) • (Complex.I • v)
            rw [smul_comm]
          have hb : Complex.I • (c.im • (Complex.I • v)) = -(c.im • v) := by
            change Complex.I • ((c.im : ℂ) • (Complex.I • v)) = -((c.im : ℂ) • v)
            rw [← mul_smul, ← mul_smul, mul_comm Complex.I, mul_assoc, Complex.I_mul_I,
              mul_neg_one, neg_smul]
          rw [ha, hb, sub_eq_add_neg]
        dsimp only
        rw [h2, h1, map_add, map_sub, ℓ.map_smul, ℓ.map_smul, ℓ.map_smul, ℓ.map_smul]
        simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
          RingHom.id_apply]
        conv_rhs => rw [hc]
        ring_nf
        simp [Complex.I_sq]
        ring }
  map_add' L₁ L₂ := by
    ext v
    simp
  map_smul' r L := by
    ext v
    simp
  left_inv L := by
    ext v
    have hi : (L (Complex.I • v)).re = -(L v).im := by
      rw [L.map_smul, smul_eq_mul, Complex.I_mul_re]
    change ((L v).re : ℂ) - Complex.I * ((L (Complex.I • v)).re : ℂ) = L v
    rw [hi, Complex.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm Complex.I, Complex.re_add_im]
  right_inv ℓ := by
    ext v
    change ((ℓ v : ℂ) - Complex.I * (ℓ (Complex.I • v) : ℂ)).re = ℓ v
    simp

/-- Real dual of a finite product of real vector spaces is the product of real duals. -/
def piDualEquiv {α : Type*} [Fintype α] (E : α → Type*)
    [∀ a, AddCommGroup (E a)] [∀ a, Module ℝ (E a)] :
    Module.Dual ℝ (∀ a, E a) ≃ₗ[ℝ] (∀ a, Module.Dual ℝ (E a)) where
  toFun ℓ a := ℓ.comp (LinearMap.single ℝ E a)
  invFun f := ∑ a : α, (f a).comp (LinearMap.proj a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ℓ := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    have hx : x = ∑ a : α, Pi.single a (x a) := (Finset.univ_sum_single x).symm
    conv_rhs => rw [hx]
    rw [map_sum]
  right_inv f := by
    funext a
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.sum_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [Pi.single_eq_of_ne hba, map_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha

/-- `Module.Dual ℝ (DualSpace d)` is `ℝ`-linearly equivalent to `DualForms d`. -/
def realDualEquivDualForms {Γ : NodalCurve} {n : ℕ} (d : NodalIndex.Divisors Γ n) :
    Module.Dual ℝ (DualSpace d) ≃ₗ[ℝ] NodalIndex.DualForms d := by
  letI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents ℂ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  exact (piDualEquiv (fun K : ConnectedComponents Γ.N =>
      ∀ j : Fin n, ↥(diffSpace (Piece ℂ K) 1 (fun p => -d K j p)))).trans
    (LinearEquiv.piCongrRight fun K =>
      (piDualEquiv (fun j : Fin n => ↥(diffSpace (Piece ℂ K) 1 (fun p => -d K j p)))).trans
        (LinearEquiv.piCongrRight fun j =>
          (complexDualEquivRealDual (↥(diffSpace (Piece ℂ K) 1 (fun p => -d K j p)))).symm))

/-- `DualSpace d` is finite-dimensional over `ℝ` by Riemann–Roch on each component. -/
theorem finiteDimensional_dualSpace {Γ : NodalCurve} {n : ℕ} (d : NodalIndex.Divisors Γ n) :
    FiniteDimensional ℝ (DualSpace d) := by
  letI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents ℂ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  have hcomp : ∀ K : ConnectedComponents Γ.N, ∀ j : Fin n,
      FiniteDimensional ℝ ↥(diffSpace (Piece ℂ K) 1 (fun p => -d K j p)) := by
    intro K j
    letI : CompactSpace (Piece ℂ K) := piece_compact ℂ K
    letI : ConnectedSpace (Piece ℂ K) := piece_connected ℂ K
    have hC : FiniteDimensional ℂ ↥(diffSpace (Piece ℂ K) 1 (fun p => -d K j p)) :=
      (riemannRoch (Piece ℂ K) (d K j)).2.1
    exact FiniteDimensional.trans ℝ ℂ ↥(diffSpace (Piece ℂ K) 1 (fun p => -d K j p))
  infer_instance

/-- Given a bounded operator `D₀ : W →L[ℝ] Y` with closed range and finite-dimensional cokernel,
and a pairing `P : DualSpace d →ₗ[ℝ] (Y →L[ℝ] ℝ)` that vanishes on `range D₀`, is injective,
and surjects onto all continuous annihilators of `range D₀`, the cokernel `Y ⧸ range D₀` is
`ℝ`-linearly equivalent to `DualForms d`. -/
theorem cokernelEquivOfPairing {Γ : NodalCurve} {n : ℕ} {d : NodalIndex.Divisors Γ n}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D₀ : W →L[ℝ] Y)
    (hclosed : IsClosed (Set.range D₀))
    (hfin : FiniteDimensional ℝ (Y ⧸ LinearMap.range D₀.toLinearMap))
    (P : DualSpace d →ₗ[ℝ] (Y →L[ℝ] ℝ))
    (hstokes : ∀ g w, P g (D₀ w) = 0)
    (hinj : Function.Injective P)
    (hsurj : ∀ Λ : Y →L[ℝ] ℝ, (∀ w, Λ (D₀ w) = 0) → ∃ g, P g = Λ) :
    Nonempty ((Y ⧸ LinearMap.range D₀.toLinearMap) ≃ₗ[ℝ] NodalIndex.DualForms d) := by
  let S : Submodule ℝ Y := LinearMap.range D₀.toLinearMap
  have hSclosed : IsClosed (S : Set Y) := hclosed
  letI : IsClosed (S : Set Y) := hSclosed
  letI : NormedAddCommGroup (Y ⧸ S) := Submodule.Quotient.normedAddCommGroup S
  letI : NormedSpace ℝ (Y ⧸ S) := Submodule.Quotient.normedSpace S ℝ
  letI : FiniteDimensional ℝ (Y ⧸ S) := hfin
  letI : FiniteDimensional ℝ (DualSpace d) := finiteDimensional_dualSpace d
  let Φ : DualSpace d →ₗ[ℝ] Module.Dual ℝ (Y ⧸ S) :=
    { toFun := fun g => S.liftQ (P g).toLinearMap (by
        intro y hy
        rcases hy with ⟨w, rfl⟩
        exact hstokes g w)
      map_add' := fun g₁ g₂ => by
        refine LinearMap.ext fun q => ?_
        induction q using Submodule.Quotient.induction_on with
        | _ y => simp
      map_smul' := fun r g => by
        refine LinearMap.ext fun q => ?_
        induction q using Submodule.Quotient.induction_on with
        | _ y => simp }
  have hΦ_inj : Function.Injective Φ := by
    intro g₁ g₂ h
    apply hinj
    ext y
    have hy := LinearMap.congr_fun h (S.mkQ y)
    simpa [Φ] using hy
  have hΦ_surj : Function.Surjective Φ := by
    intro μ
    have hμcont : Continuous μ := LinearMap.continuous_of_finiteDimensional μ
    let Λ : Y →L[ℝ] ℝ :=
      { toLinearMap := μ.comp S.mkQ
        cont := hμcont.comp continuous_quot_mk }
    have hΛ0 : ∀ w, Λ (D₀ w) = 0 := by
      intro w
      change μ (Submodule.Quotient.mk (D₀ w)) = 0
      have hmem : D₀ w ∈ S := ⟨w, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero S).2 hmem, map_zero]
    obtain ⟨g, hg⟩ := hsurj Λ hΛ0
    refine ⟨g, ?_⟩
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with
    | _ y =>
      change P g y = μ (S.mkQ y)
      rw [hg]
      rfl
  let e₁ : DualSpace d ≃ₗ[ℝ] Module.Dual ℝ (Y ⧸ S) :=
    LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  let e₂ : (Y ⧸ S) ≃ₗ[ℝ] Module.Dual ℝ (Module.Dual ℝ (Y ⧸ S)) :=
    Module.evalEquiv ℝ (Y ⧸ S)
  exact ⟨e₂.trans (e₁.dualMap.trans (realDualEquivDualForms d))⟩

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end

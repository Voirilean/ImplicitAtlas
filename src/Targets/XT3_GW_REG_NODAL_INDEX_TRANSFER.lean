import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Specs.Full.AN.LinearizationRegularity
import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Proof

noncomputable section
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Full.GW.NodalIndex

theorem verify_XT3_GW_REG_NODAL_INDEX_TRANSFER :
  ∀ {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
    ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (RW : SobolevRealization B.S B.T k 2 W) (D : W →L[ℝ] Y) (m₀ : ℤ),
    (fredholmCondition D ∧ operatorIndex D = m₀) →
    let r : ℤ := Module.finrank ℝ (ι → ℝ)
    ∀ {n ℓ : ℕ} (p : Fin n → NodePair B.S ι) (q : Fin ℓ → MarkedPoint B.S)
      (T : Fin ℓ → Submodule ℝ (ι → ℝ)),
    (
      Function.Injective (fun i => (p i).plus) ∧
      Function.Injective (fun i => (p i).minus) ∧
      (∀ i j, (p i).plus ≠ (p j).minus) ∧
      Function.Injective (fun j => (q j).pt) ∧
      (∀ i j, (p i).plus ≠ (q j).pt) ∧
      (∀ i j, (p i).minus ≠ (q j).pt) ∧
      ∀ j, Module.finrank ℝ ((ι → ℝ) ⧸ T j) = 2) →
    ∀ (l rgt : Fin n → W →L[ℝ] (ι → ℝ)) (t : Fin ℓ → W →L[ℝ] (ι → ℝ)),
      (∀ i, IsPointEvaluation B.S RW.sec (p i).plusChart (p i).plus (l i).toLinearMap) →
      (∀ i, IsPointEvaluation B.S RW.sec (p i).minusChart (p i).minus (rgt i).toLinearMap) →
      (∀ j, IsPointEvaluation B.S RW.sec (q j).chart (q j).pt (t j).toLinearMap) →
    let m := m₀ - (n : ℤ)*r
    let L := continuousNodalSubspace p l rgt t T
    let D₀ := restrictedOperator D L
    IsClosed (L : Set W) ∧ FiniteDimensional ℝ (W ⧸ L) ∧
    (Module.finrank ℝ (W ⧸ L) : ℤ) = (n : ℤ)*r + 2*(ℓ : ℤ) ∧
    fredholmCondition D₀ ∧ operatorIndex D₀ = m - 2*(ℓ : ℤ) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (b : E →L[ℝ] Y) (K : (↥L × E) →L[ℝ] Y), IsCompactOperator K →
    let D₁ := D₀.coprod b + K
    let m₁ := m - 2*(ℓ : ℤ) + (Module.finrank ℝ E : ℤ)
    fredholmCondition D₁ ∧ operatorIndex D₁ = m₁ ∧
    ∀ (U' Y' Z : Type) [NormedAddCommGroup U'] [NormedSpace ℝ U'] [CompleteSpace U']
      [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (D' : U' →L[ℝ] Y') (i : (↥L × E) →L[ℝ] U') (j : Y →L[ℝ] Y')
      (h : ∀ x, D' (i x) = j (D₁ x)),
      Function.Injective i → Function.Injective j → DenseRange j →
      (∀ x, D' x ∈ Set.range j → x ∈ Set.range i) →
      ∀ R : U' →L[ℝ] Z, IsCompactOperator R →
      (∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * (‖D' x‖ + ‖R x‖)) →
        AN.LinearizationFredholm D₁ D' i j h ∧ operatorIndex D' = m₁ :=
  nodal_index_transfer

end ImplicitAtlas.Full.GW.NodalIndex
end

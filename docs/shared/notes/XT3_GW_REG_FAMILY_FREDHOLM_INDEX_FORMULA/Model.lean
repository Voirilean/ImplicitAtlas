import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.Proof
import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Proof

/-! The compact model of the linearized operator on the normalization: Sobolev
realizations, the `(0,1)` operator of a connection, the nodal and tangency
constraints, the finite dimensional summand, and its index. -/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.EL

/-- The Sobolev data of the compact normalization for one connection, with the
index of the constrained operator enlarged by a finite dimensional summand. -/
theorem exists_compactModel
    {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    {M : ClosedSymplectic V X} (J : TameJ M) (Γ : NodalCurve) (u : Γ.C → X) (β : H₂ X) (c : ℤ)
    (hu : Γ.IsSmooth 𝓘(ℝ, V) u) (hβ : PushesCurveClass Γ.surface Γ.ν u β)
    (hc : FirstChernNumber J β c)
    {A : Type} [Fintype A] (B : CompactNormalizedBundle Γ.N A (Fin (Module.finrank ℝ V)))
    (hB : NodalIndex.PullbackGeometry J Γ u B) (k : ℕ) (hk : IsStandingOrder k)
    {ℓ : ℕ} (p : Fin Γ.numNodes → NodePair B.S (Fin (Module.finrank ℝ V)))
    (q : Fin ℓ → MarkedPoint B.S)
    (T : Fin ℓ → Submodule ℝ (Fin (Module.finrank ℝ V) → ℝ))
    (hd : NodalIndex.DistinctIncidence p q T)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (W Y : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
      (D : W →L[ℝ] Y) (_ : ActsAsOperator B k RW RY D)
      (l rgt : Fin Γ.numNodes → W →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ))
      (t : Fin ℓ → W →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ)),
      (∀ i, IsPointEvaluation B.S RW.sec (p i).plusChart (p i).plus (l i).toLinearMap) ∧
      (∀ i, IsPointEvaluation B.S RW.sec (p i).minusChart (p i).minus (rgt i).toLinearMap) ∧
      (∀ j, IsPointEvaluation B.S RW.sec (q j).chart (q j).pt (t j).toLinearMap) ∧
      ∀ (b : E →L[ℝ] Y) (K : (↥(continuousNodalSubspace p l rgt t T) × E) →L[ℝ] Y),
        IsCompactOperator K →
        fredholmCondition
            ((restrictedOperator D (continuousNodalSubspace p l rgt t T)).coprod b + K) ∧
          operatorIndex
              ((restrictedOperator D (continuousNodalSubspace p l rgt t T)).coprod b + K) =
            (1 - Γ.arithmeticGenus) * (Module.finrank ℝ V : ℤ) + 2 * c - 2 * (ℓ : ℤ) +
              (Module.finrank ℝ E : ℤ) := by
  obtain ⟨-, hban, hev, hext, -, -⟩ :=
    CompactFredholm.proved.1 Γ.N A (Fin (Module.finrank ℝ V)) B k hk
  obtain ⟨⟨W, iW, sW, cW, ⟨RW⟩⟩, ⟨Y, iY, sY, cY, ⟨RY⟩⟩⟩ := hban hk
  letI := iW
  letI := sW
  letI := iY
  letI := sY
  haveI := cW
  haveI := cY
  obtain ⟨D, hD, -⟩ := hext hk W Y RW RY
  have hl : ∀ i, ∃ ev : W →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      IsPointEvaluation B.S RW.sec (p i).plusChart (p i).plus ev.toLinearMap :=
    fun i => hev hk W RW (p i).plusChart (p i).plus (p i).mem_plus
  have hr : ∀ i, ∃ ev : W →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      IsPointEvaluation B.S RW.sec (p i).minusChart (p i).minus ev.toLinearMap :=
    fun i => hev hk W RW (p i).minusChart (p i).minus (p i).mem_minus
  have ht : ∀ j, ∃ ev : W →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      IsPointEvaluation B.S RW.sec (q j).chart (q j).pt ev.toLinearMap :=
    fun j => hev hk W RW (q j).chart (q j).pt (q j).mem
  choose l hl using hl
  choose rgt hr using hr
  choose t ht using ht
  refine ⟨W, Y, iW, sW, cW, iY, sY, cY, RW, RY, D, hD, l, rgt, t, hl, hr, ht,
    fun b K hK => ?_⟩
  have h0 := NodalIndex.normalization_real_index J Γ u β c hu hβ hc B hB k hk W Y RW RY D hD
  have h1 := NodalIndex.nodal_index_transfer B k hk W Y RW D _ h0 p q T hd l rgt t hl hr ht
  obtain ⟨-, -, -, -, -, hE⟩ := h1
  have h2 := hE E b K hK
  refine ⟨h2.1, h2.2.1.trans ?_⟩
  rw [Module.finrank_fin_fun]
  ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula
end

import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components.Topology
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic

/-! Pardon B.5.2, (B.5.8), before node matching. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Full.AN.SingHom
namespace ImplicitAtlas.Full.GW.NodalIndex

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis

theorem normalization_fredholm {S : Type} (B : CompactNormalizedBundle S A ι)
    (k : ℕ) (hk : IsStandingOrder k)
    (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k-1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D) :
    fredholmCondition D :=
  ((CompactFredholm.proved.1 S A ι B k hk).2.2.2.2.2 hk W Y RW RY D hD).1

/-- Extract the actual positive fundamental cycle and the actual winding functional. -/
theorem pullback_cycle (J : TameJ M) (Γ : NodalCurve) (u : Γ.C → X) (β : H₂ X) (c : ℤ)
    (hu : PushesCurveClass Γ.surface Γ.ν u β) (hc : FirstChernNumber J β c) :
    ∃ (F : Chern.Frames J) (hf : Continuous (u ∘ Γ.ν)) (z : Chain 2 Γ.N)
      (hz : z ∈ relCycles (∅ : Set Γ.N) 2),
      AN.IsFundamentalClass Γ.surface (relClass z hz) ∧
      Module.finrank ℝ V = 2 * F.n ∧
      Chern.onChain F (pushChain ⟨u ∘ Γ.ν, hf⟩ 2 z) = (c : ℝ) := by
  obtain ⟨hf, α, hα, rfl⟩ := hu
  obtain ⟨φ, ⟨⟨F⟩, pair⟩, rfl⟩ := hc
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    ((relBoundaries (∅ : Set Γ.N) 2).comap (relCycles (∅ : Set Γ.N) 2).subtype) α
  have hx : Nonempty X := Γ.surface.nonempty.map (u ∘ Γ.ν)
  exact ⟨F, hf, z, hz, hα, F.rank hx, (pair F _
    (pushChain_relCycles ⟨u ∘ Γ.ν, hf⟩ (fun _ h => h.elim) 2 hz)).symm⟩

variable {Γ : NodalCurve}

theorem chart_rank (J : TameJ M) (u : Γ.C → X)
    (B : CompactNormalizedBundle Γ.N A ι) (hg : PullbackGeometry J Γ u B) :
    Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ V := by
  obtain ⟨z⟩ := Γ.surface.nonempty
  obtain ⟨a, _⟩ := B.S.cover z
  obtain ⟨e, _⟩ := hg.2
  exact (e a z).toLinearEquiv.finrank_eq

/-- A holomorphic line, with real dimensions, using the homological genus. -/
theorem divisor_real_index (K : ConnectedComponents Γ.N) (d : Piece ℂ K →₀ ℤ) :
    (Module.finrank ℝ (diffSpace (Piece ℂ K) 0 d) : ℤ) -
      Module.finrank ℝ (Module.Dual ℂ (diffSpace (Piece ℂ K) 1 (fun p => -d p))) =
    2 * (d.sum (fun _ m => m) + 1 - Γ.componentGenus K) := by
  letI := piece_connected ℂ K
  letI := piece_compact ℂ K
  obtain ⟨h₀, h₁, _, h⟩ := Impl.Deformation.riemannRoch (Piece ℂ K) d
  have hgen : Γ.componentGenus K = Module.finrank ℂ (diffSpace (Piece ℂ K) 1 0) := by
    change Module.finrank ℚ (VFC.HQ 1 (Piece ℂ K)) / 2 = _
    rw [(Impl.Deformation.holDiff_finrank (Piece ℂ K)).2]
    omega
  rw [hgen, ← h, ← Module.finrank_mul_finrank ℝ ℂ (diffSpace (Piece ℂ K) 0 d),
    ← Module.finrank_mul_finrank ℝ ℂ (Module.Dual ℂ (diffSpace (Piece ℂ K) 1 (fun p => -d p))),
    Complex.finrank_real_complex, Subspace.dual_finrank_eq]
  push_cast
  ring

end ImplicitAtlas.Full.GW.NodalIndex
end

import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.LocalConst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Build.Basic

/-!
# Reduction of `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY`

Assembles the five flat sub-cards (`SameStage`, `WeightLower`, `Homotopy`, `Deform`, `Build`)
to prove that every self-transport loop `t : FloerTransport m m` on a smooth end-constant
`FloerModelledDatum m` has the same orientation isomorphism as a `FloerUnitaryLoop m`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

private theorem intEquiv_apply (f : ℤ ≃ₗ[ℤ] ℤ) (z : ℤ) : f z = z * f 1 := by
  have h : f (z • (1 : ℤ)) = z • f 1 := f.map_smul z 1
  simpa [smul_eq_mul] using h

private theorem intEquiv_conj_eq (u₀ u₁ ψ : ℤ ≃ₗ[ℤ] ℤ) :
    u₀.trans (ψ.trans u₀.symm) = u₁.trans (ψ.trans u₁.symm) := by
  have hinv : ∀ u : ℤ ≃ₗ[ℤ] ℤ, u 1 * u.symm 1 = 1 := fun u => by
    have h1 := intEquiv_apply u.symm (u 1)
    rw [u.symm_apply_apply] at h1
    exact h1.symm
  apply LinearEquiv.ext
  intro z
  change u₀.symm (ψ (u₀ z)) = u₁.symm (ψ (u₁ z))
  calc u₀.symm (ψ (u₀ z))
      = ψ (u₀ z) * u₀.symm 1 := intEquiv_apply u₀.symm _
    _ = (u₀ z * ψ 1) * u₀.symm 1 := by rw [intEquiv_apply ψ (u₀ z)]
    _ = ((z * u₀ 1) * ψ 1) * u₀.symm 1 := by rw [intEquiv_apply u₀ z]
    _ = z * ψ 1 * (u₀ 1 * u₀.symm 1) := by ring
    _ = z * ψ 1 := by rw [hinv u₀, mul_one]
    _ = z * ψ 1 * (u₁ 1 * u₁.symm 1) := by rw [hinv u₁, mul_one]
    _ = ((z * u₁ 1) * ψ 1) * u₁.symm 1 := by ring
    _ = (u₁ z * ψ 1) * u₁.symm 1 := by rw [← intEquiv_apply u₁ z]
    _ = ψ (u₁ z) * u₁.symm 1 := by rw [← intEquiv_apply ψ (u₁ z)]
    _ = u₁.symm (ψ (u₁ z)) := (intEquiv_apply u₁.symm _).symm

private theorem orientation_conj_eq {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (h₁ : Module.finrank ℝ V₁ = 1) (h₂ : Module.finrank ℝ V₂ = 1)
    (e₀ e₁ : integralOrientation V₁ ≃ₗ[ℤ] integralOrientation V₂)
    (φ : integralOrientation V₂ ≃ₗ[ℤ] integralOrientation V₂) :
    e₀.trans (φ.trans e₀.symm) = e₁.trans (φ.trans e₁.symm) := by
  haveI : Nontrivial V₁ := Module.finrank_pos_iff.mp (by rw [h₁]; exact Nat.one_pos)
  haveI : Nontrivial V₂ := Module.finrank_pos_iff.mp (by rw [h₂]; exact Nat.one_pos)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁)
  obtain ⟨v₂, hv₂⟩ := exists_ne (0 : V₂)
  let α : integralOrientation V₁ ≃ₗ[ℤ] ℤ := orientationEvalEquiv h₁ v₁ hv₁
  let β : integralOrientation V₂ ≃ₗ[ℤ] ℤ := orientationEvalEquiv h₂ v₂ hv₂
  let u₀ : ℤ ≃ₗ[ℤ] ℤ := α.symm.trans (e₀.trans β)
  let u₁ : ℤ ≃ₗ[ℤ] ℤ := α.symm.trans (e₁.trans β)
  let ψ : ℤ ≃ₗ[ℤ] ℤ := β.symm.trans (φ.trans β)
  have hconj := intEquiv_conj_eq u₀ u₁ ψ
  apply LinearEquiv.ext
  intro x
  have hx := LinearEquiv.congr_fun hconj (α x)
  apply α.injective
  simpa [u₀, u₁, ψ] using hx

private theorem exists_modelledDatum_of_stage {T : FloerTarget} {p q : FloerEnd T}
    {k : ℕ} {δ : ℝ} {R : ℕ} (s : FloerStage T p q k δ R) :
    ∃ m : FloerModelledDatum T p q k δ, m.stage.path = s.path ∧ m.stage.map = s.map := by
  obtain ⟨W, Y, hW1, hW2, hY1, hY2, op, hW, hY, src, tgt, hop⟩ :=
    FloerDerivative.existence s.includeData.1
  letI := hW1
  letI := hW2
  letI := hY1
  letI := hY2
  letI := hW
  letI := hY
  exact ⟨⟨R, s, W, Y, hW, hY, op, src, tgt, hop,
    FloerOperatorFredholm.proved s.includeData.1 W Y src tgt op hop⟩, rfl, rfl⟩

theorem proved :
    ∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
      (m : FloerModelledDatum T p q k δ),
      FloerMapSmoothEndConstant m.stage.map →
      ∀ (t : FloerTransport m m),
        ∃ (L : FloerUnitaryLoop m), t.orientation h = L.toTransport.orientation h := by
  intro h T p q k δ m hm_sm t
  obtain ⟨F⟩ := t.geometric
  have hδ₀_pos : 0 < F.minWeight := F.minWeight_pos
  have hδ₀_le : F.minWeight ≤ δ := by
    have h0 := F.minWeight_le 0
    rwa [F.weight_zero] at h0
  let γ₀ : unitInterval → FloerStage T p q k F.minWeight F.R := fun s =>
    FloerStage.mk (F.stage s).path
      ((F.stage s).path.shrink (F.stage s).small hδ₀_pos (F.minWeight_le s))
      (F.stage s).map (weighted_shrink (F.stage s).weighted (F.minWeight_le s))
      (F.stage s).left (F.stage s).right
  have hγ₀_cont : @Continuous unitInterval (FloerStage T p q k F.minWeight F.R) inferInstance
      (FloerStage.standard T p q k F.minWeight F.R) γ₀ := by
    letI : TopologicalSpace (FloerPair T p q) :=
      TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k F.minWeight (fun _ => Set.univ) 0 s}
    letI : TopologicalSpace (FloerStage T p q k F.minWeight F.R) :=
      FloerStage.standard T p q k F.minWeight F.R
    exact continuous_induced_rng.mpr F.continuous_data
  obtain ⟨δ', hδ'_pos, hδ'_le_δ₀, R', endCut, u, Γ, hΓ_cont, hΓ0, hΓ1, hΓl, hΓr, hu_sm⟩ :=
    Deform.proved T p q k δ F.minWeight F.R m hm_sm hδ₀_pos hδ₀_le γ₀ hγ₀_cont
      F.path_zero F.map_zero F.path_one F.map_one
  have hδ'_le_δ : δ' ≤ δ := hδ'_le_δ₀.trans hδ₀_le
  let s_base' : FloerStage T p q k δ' m.R :=
    FloerStage.mk m.stage.path (m.stage.path.shrink m.stage.small hδ'_pos hδ'_le_δ)
      m.stage.map (weighted_shrink m.stage.weighted hδ'_le_δ) m.stage.left m.stage.right
  obtain ⟨m', hm'P, hm'U⟩ := exists_modelledDatum_of_stage s_base'
  have hΓl' : ∀ r : unitInterval, (Γ (r, 0)).path = m'.stage.path ∧ (Γ (r, 0)).map = m'.stage.map :=
    fun r => ⟨(hΓl r).1.trans hm'P.symm, (hΓl r).2.trans hm'U.symm⟩
  have hΓr' : ∀ r : unitInterval, (Γ (r, 1)).path = m'.stage.path ∧ (Γ (r, 1)).map = m'.stage.map :=
    fun r => ⟨(hΓr r).1.trans hm'P.symm, (hΓr r).2.trans hm'U.symm⟩
  obtain ⟨t₀, t₁, ⟨F₀, hF₀w, hF₀s⟩, ⟨F₁, hF₁w, hF₁s⟩, ht₀₁⟩ :=
    Homotopy.proved SameStage.proved h T p q k δ' R' m' Γ hΓ_cont hΓl' hΓr'
  obtain ⟨L, hL⟩ := Build.proved T p q k δ m hm_sm endCut u hu_sm
  obtain ⟨e₀, he₀⟩ := WeightLower.proved SameStage.proved h T p q k δ δ' hδ'_pos hδ'_le_δ m m'
    hm'P hm'U t t₀ F F₀
    (fun s => hδ'_le_δ₀.trans (F.minWeight_le s)) hF₀w
    (fun s => ⟨((hF₀s s).1.trans (hΓ0 s).1).symm, ((hF₀s s).2.trans (hΓ0 s).2).symm⟩)
  obtain ⟨e₁, he₁⟩ := WeightLower.proved SameStage.proved h T p q k δ δ' hδ'_pos hδ'_le_δ m m'
    hm'P hm'U L.toTransport t₁ L.family F₁
    (fun s => by rw [L.weight_const s]; exact hδ'_le_δ) hF₁w
    (fun s => ⟨(hL s).1.trans ((hF₁s s).1.trans (hΓ1 s).1).symm,
      (hL s).2.trans ((hF₁s s).2.trans (hΓ1 s).2).symm⟩)
  have hrank : Module.finrank ℝ (determinantModel m.op) = 1 :=
    determinantModel_rank m.op m.fredholm
  have hrank' : Module.finrank ℝ (determinantModel m'.op) = 1 :=
    determinantModel_rank m'.op m'.fredholm
  haveI : FiniteDimensional ℝ (determinantModel m.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hrank]; exact Nat.one_pos)
  haveI : FiniteDimensional ℝ (determinantModel m'.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hrank']; exact Nat.one_pos)
  refine ⟨L, ?_⟩
  rw [he₀, he₁, ht₀₁]
  exact orientation_conj_eq hrank hrank' e₀ e₁ (t₁.orientation h)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement
end

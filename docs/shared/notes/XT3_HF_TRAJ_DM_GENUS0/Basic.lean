import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AfterBridge
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Remark

/-!
# Genus-0 universal curve metrics and holomorphic charts (`XT3_HF_TRAJ_DM_GENUS0`)

Constructs `(curves0, points0, charts0)` at every stable genus-0 slot `(0, 2 + r)`
(`DM.stableRange 0 (2 + r)`, i.e. `r ≥ 1`) by restricting the integrated rational
Deligne–Mumford construction `CurveFamilies.rational_families` (which uses no
higher-genus compactness or higher-genus nodal classification), and shows that every
extension `(C : DM.CurveMetrics, A : DM.CurveCharts)` agreeing on all stable genus-0
slots satisfies `TrajectoriesSplit.Genus0DMData C A`:
* `DM.atlasComparison`, `GW.CurvePatchHolomorphic`, `DM.lastSectionComparison`,
  `DM.rigidCurveComparison`, `DM.localRemarking`, `DM.reorderClass` continuity
  (including `r = 0` via `CurveFamilies.reorder_cont`), and `GW.intoUniversal`
  fibre continuity.
-/

noncomputable section

open ImplicitAtlas.Full
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0.Basic

private lemma atlasComparison_congr {C₁ C₂ : CurveMetrics} {g n : ℕ}
    {P₁ P₂ : StableClasses g n → CurvePatch g n}
    (hc : C₁.curves g n = C₂.curves g n)
    (hp : C₁.points g n = C₂.points g n)
    (hP : P₁ = P₂)
    (h : atlasComparison C₁ P₁) :
    atlasComparison C₂ P₂ := by
  subst hP
  unfold atlasComparison patchTopology at h ⊢
  rw [← hc, ← hp]
  exact h

private lemma lastSectionComparison_congr {C₁ C₂ : CurveMetrics} {g n : ℕ}
    (hc : C₁.curves g (n + 1) = C₂.curves g (n + 1))
    (hp : C₁.points g n = C₂.points g n)
    (h : lastSectionComparison C₁ g n) :
    lastSectionComparison C₂ g n := by
  unfold lastSectionComparison at h ⊢
  rw [← hc, ← hp]
  exact h

private lemma rigidCurveBalls_congr {C₁ C₂ : CurveMetrics} {g n : ℕ}
    (A : StableMarked g n) (ρ : Rigidification A.val)
    (hp : C₁.points g (n + ρ.ℓ) = C₂.points g (n + ρ.ℓ)) :
    rigidCurveBalls C₁ A ρ = rigidCurveBalls C₂ A ρ := by
  unfold rigidCurveBalls
  rw [hp]

private lemma rigidCurveComparison_congr {C₁ C₂ : CurveMetrics} {g n : ℕ}
    (hc : C₁.curves g n = C₂.curves g n)
    (hp : ∀ ℓ : ℕ, C₁.points g (n + ℓ) = C₂.points g (n + ℓ))
    (h : rigidCurveComparison C₁ g n) :
    rigidCurveComparison C₂ g n := by
  have hballs : ∀ (A : StableMarked g n) (ρ : Rigidification A.val),
      rigidCurveBalls C₁ A ρ = rigidCurveBalls C₂ A ρ :=
    fun A ρ => rigidCurveBalls_congr A ρ (hp ρ.ℓ)
  unfold rigidCurveComparison at h ⊢
  simp only [← hballs, ← hc]
  exact h

/-- Existence of pure genus-0 (`g = 0`, `2 + r ≥ 3`) metrics and holomorphic charts whose every
extension to `(DM.CurveMetrics, DM.CurveCharts)` satisfies `Genus0DMData`. -/
theorem proved : Genus0UniversalStep := by
  obtain ⟨D₀, A₀, hfib, hhol, hmain, _, hrem⟩ := rational_families
  refine ⟨fun r _ => D₀.curves 0 (2 + r), fun r _ => D₀.points 0 (2 + r),
    fun r h => A₀ 0 (2 + r) h, ?_⟩
  intro C A hC hP hA
  refine
    { atlas := fun r h =>
        atlasComparison_congr (hC r h).symm (hP r h).symm (hA r h).symm (hmain (2 + r) h).1
      holomorphic := fun r h x => by
        rw [hA r h]
        exact hhol 0 (2 + r) h x
      lastSection := fun r h => by
        have h' : stableRange 0 (2 + (r + 1)) := by unfold stableRange at h ⊢; omega
        have hc' : D₀.curves 0 (2 + r + 1) = C.curves 0 (2 + r + 1) := by
          simpa [Nat.add_assoc] using (hC (r + 1) h').symm
        exact lastSectionComparison_congr hc' (hP r h).symm (hmain (2 + r) h).2.1
      rigidCurve := fun r h => by
        refine rigidCurveComparison_congr (hC r h).symm (fun ℓ => ?_) (hmain (2 + r) h).2.2.2
        have h' : stableRange 0 (2 + (r + ℓ)) := by unfold stableRange at h ⊢; omega
        rw [Nat.add_assoc 2 r ℓ]
        exact (hP (r + ℓ) h').symm
      localRemarking := fun ℓ r hℓ hr x y => by
        rw [hA ℓ hℓ, hA r hr]
        exact hrem 2 ℓ r hℓ hr x y
      reorder := fun r s σ h => by
        have h' : stableRange 0 (2 + (r + s)) := by simpa [Nat.add_assoc] using h
        have hC' : D₀.curves 0 (2 + r + s) = C.curves 0 (2 + r + s) := by
          rw [Nat.add_assoc 2 r s]
          exact (hC (r + s) h').symm
        have hcont := reorder_cont (D := D₀) (A := A₀) (g := 0) (n := 2 + r) (r := s) h
          (hmain (2 + r + s) h).1 (hrem (2 + r) s s h h) σ
        simpa [hC'] using hcont
      continuousFibres0 := fun r h M => by
        have hcont := hfib 0 (2 + r) M
        simpa [hP r h] using hcont }

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0.Basic

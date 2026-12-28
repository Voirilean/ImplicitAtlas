import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Cutoff
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.MollifyPath

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped Manifold ContDiff unitInterval

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth

theorem proved :
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
      (s : FloerStage T p q k δ R),
      Nontrivial T.E →
      ∃ (U : FloerCylinderMap T p q) (_ : U.weighted k δ)
        (γ : unitInterval → FloerStage T p q k δ R),
        @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
          (FloerStage.standard T p q k δ R) γ ∧
        (γ 0).path = s.path ∧ (γ 0).map = s.map ∧
        (γ 1).path = s.path ∧ (γ 1).map = U ∧
        floerRelativeClass U = floerRelativeClass s.map ∧
        (letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U.outward true)) ∧
        (∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
          U.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) := by
  intro T p q k δ R s _
  obtain ⟨s₁, γ₁, S₁, hS₁, hγ₁_cont, hγ₁_0, hγ₁_1, hs₁_path, hs₁_rel, hs₁_const⟩ :=
    exists_cutoff_path T p q k δ R s
  obtain ⟨U, hU_w, γ₂, hγ₂_cont, hγ₂_0p, hγ₂_0m, hγ₂_1p, hγ₂_1m, hU_rel, hU_sm, hU_const⟩ :=
    exists_mollify_path T p q k δ R s₁ S₁ (by linarith) hs₁_const
  have hγ₂_0 : γ₂ 0 = s₁ := by
    cases h0 : γ₂ 0 with
    | mk p0 _ m0 _ _ _ =>
      cases hs₁ : s₁ with
      | mk p1 _ m1 _ _ _ =>
        rw [h0, hs₁] at hγ₂_0p hγ₂_0m
        dsimp only at hγ₂_0p hγ₂_0m
        subst hγ₂_0p; subst hγ₂_0m; rfl
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  let P₁ : Path s s₁ :=
    { toFun := γ₁
      continuous_toFun := hγ₁_cont
      source' := hγ₁_0
      target' := hγ₁_1 }
  let P₂ : Path s₁ (γ₂ 1) :=
    { toFun := γ₂
      continuous_toFun := hγ₂_cont
      source' := hγ₂_0
      target' := rfl }
  let P : Path s (γ₂ 1) := P₁.trans P₂
  refine ⟨U, hU_w, P, P.continuous, ?_, ?_, ?_, ?_, hU_rel.trans hs₁_rel, hU_sm, hU_const⟩
  · rw [P.source]
  · rw [P.source]
  · rw [P.target, hγ₂_1p, hs₁_path]
  · rw [P.target, hγ₂_1m]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth

import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.LocalConst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.PathMap
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.PathHJ

/-! # Fredholm index invariance under `(H, J, u)` depending only on the relative class

This module proves Pardon (C.13.5): assuming `FloerLinearizationContinuity`, any two Floer
cylinder data with the same ends `(p, q)` and the same `floerRelativeClass` have linearizations
of the same Fredholm index.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff

private theorem operatorIndex_eq_zero_of_subsingleton_target {x : FloerOperatorDatum}
    (hsub : Subsingleton x.raw.target.E)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y} (hD : IsFloerLinearization x D) :
    operatorIndex D = 0 := by
  obtain ⟨_, _, ms, mt, _⟩ := hD
  haveI : Subsingleton W := ⟨fun w₁ w₂ => by
    obtain ⟨ξ₁, hξ₁⟩ := ms.isRealization.exists_rep w₁
    obtain ⟨ξ₂, hξ₂⟩ := ms.isRealization.exists_rep w₂
    have heq : ξ₁ = ξ₂ := funext fun _ => Subsingleton.elim _ _
    rw [heq] at hξ₁
    exact ms.isRealization.unique _ _ _ hξ₁ hξ₂⟩
  haveI : Subsingleton Y := ⟨fun y₁ y₂ => by
    obtain ⟨η₁, hη₁⟩ := mt.isRealization.exists_rep y₁
    obtain ⟨η₂, hη₂⟩ := mt.isRealization.exists_rep y₂
    have heq : η₁ = η₂ := funext fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
    rw [heq] at hη₁
    exact mt.isRealization.unique _ _ _ hη₁ hη₂⟩
  exact operatorIndex_eq_zero_of_subsingleton D

private theorem floerRelativeClass_eq_of_retraction
    {T : FloerTarget} {p q : FloerEnd T}
    {N : ℕ} {e : T.M → EuclideanSpace ℝ (Fin N)} {ε : ℝ} {r : EuclideanSpace ℝ (Fin N) → T.M}
    (hε : 0 < ε) (he : Continuous e) (hr : ∀ x, r (e x) = x)
    (hr_cont : ContinuousOn r (Metric.thickening ε (Set.range e)))
    {u U : FloerCylinderMap T p q}
    (hclose : ∀ y : PlaneCoord, dist (e (u.outward true y)) (e (U.outward true y)) < ε) :
    floerRelativeClass u = floerRelativeClass U := by
  rw [floerRelativeClass_eq_iff]
  have hdist_path : ∀ (s : unitInterval) (θ : FloerTime),
      dist (e (u.toLoopSpacePath s θ)) (e (U.toLoopSpacePath s θ)) < ε := by
    intro s θ
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
    · have hs : s = 0 := Subtype.ext hs0.symm
      rw [hs, u.toLoopSpacePath.source, U.toLoopSpacePath.source, dist_self]
      exact hε
    · rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
      · have hs : s = 1 := Subtype.ext hs1
        rw [hs, u.toLoopSpacePath.target, U.toLoopSpacePath.target, dist_self]
        exact hε
      · rw [FloerCylinderMap.toLoopSpacePath_apply, FloerCylinderMap.toLoopSpacePath_apply]
        set ρ : ℝ := 2 * (s : ℝ) - 1
        have hρ1 : -1 < ρ := by dsimp [ρ]; linarith
        have hρ2 : ρ < 1 := by dsimp [ρ]; linarith
        simp only [FloerCylinderMap.compactify, not_le.mpr hρ1, not_le.mpr hρ2, if_false]
        obtain ⟨θ₀, rfl⟩ := Quotient.exists_rep θ
        let y : PlaneCoord := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ₀, ρ / (1 - ρ ^ 2)]
        have hu : u.outward true y = u.u ((θ₀ : FloerTime), ρ / (1 - ρ ^ 2)) := rfl
        have hU : U.outward true y = U.u ((θ₀ : FloerTime), ρ / (1 - ρ ^ 2)) := rfl
        rw [← hu, ← hU]
        exact hclose y
  let H_eucl : (unitInterval × unitInterval) × FloerTime → EuclideanSpace ℝ (Fin N) := fun z =>
    (1 - (z.1.1 : ℝ)) • e (u.toLoopSpacePath z.1.2 z.2) +
      (z.1.1 : ℝ) • e (U.toLoopSpacePath z.1.2 z.2)
  have hH_mem : ∀ z, H_eucl z ∈ Metric.thickening ε (Set.range e) := by
    intro z
    rw [Metric.mem_thickening_iff]
    refine ⟨e (u.toLoopSpacePath z.1.2 z.2), ⟨_, rfl⟩, ?_⟩
    have hsub : H_eucl z - e (u.toLoopSpacePath z.1.2 z.2) =
        (z.1.1 : ℝ) • (e (U.toLoopSpacePath z.1.2 z.2) - e (u.toLoopSpacePath z.1.2 z.2)) := by
      dsimp only [H_eucl]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg z.1.1.2.1, ← dist_eq_norm, dist_comm]
    calc (z.1.1 : ℝ) * dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2))
        ≤ 1 * dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2)) :=
          mul_le_mul_of_nonneg_right z.1.1.2.2 dist_nonneg
      _ = dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2)) := one_mul _
      _ < ε := hdist_path z.1.2 z.2
  have hH_eucl_cont : Continuous H_eucl := by
    have hu_cont : Continuous (fun z : (unitInterval × unitInterval) × FloerTime =>
        u.toLoopSpacePath z.1.2 z.2) := by
      have heq : (fun z : (unitInterval × unitInterval) × FloerTime =>
          u.toLoopSpacePath z.1.2 z.2) =
          fun z => FloerCylinderMap.pathCylinder u.toLoopSpacePath (z.2, 2 * (z.1.2 : ℝ) - 1) := by
        funext z
        simp only [FloerCylinderMap.pathCylinder]
        rw [show (2 * (z.1.2 : ℝ) - 1 + 1) / 2 = (z.1.2 : ℝ) by ring,
          u.toLoopSpacePath.extend_extends' z.1.2]
      rw [heq]
      exact (FloerCylinderMap.pathCylinder_continuous u.toLoopSpacePath).comp
        (continuous_snd.prod_mk ((continuous_const.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub continuous_const))
    have hU_cont : Continuous (fun z : (unitInterval × unitInterval) × FloerTime =>
        U.toLoopSpacePath z.1.2 z.2) := by
      have heq : (fun z : (unitInterval × unitInterval) × FloerTime =>
          U.toLoopSpacePath z.1.2 z.2) =
          fun z => FloerCylinderMap.pathCylinder U.toLoopSpacePath (z.2, 2 * (z.1.2 : ℝ) - 1) := by
        funext z
        simp only [FloerCylinderMap.pathCylinder]
        rw [show (2 * (z.1.2 : ℝ) - 1 + 1) / 2 = (z.1.2 : ℝ) by ring,
          U.toLoopSpacePath.extend_extends' z.1.2]
      rw [heq]
      exact (FloerCylinderMap.pathCylinder_continuous U.toLoopSpacePath).comp
        (continuous_snd.prod_mk ((continuous_const.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub continuous_const))
    have ht_cont : Continuous (fun z : (unitInterval × unitInterval) × FloerTime => (z.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact ((continuous_const.sub ht_cont).smul (he.comp hu_cont)).add
      (ht_cont.smul (he.comp hU_cont))
  let H_map : C((unitInterval × unitInterval) × FloerTime, T.M) :=
    ⟨fun z => r (H_eucl z), hr_cont.comp_continuous hH_eucl_cont hH_mem⟩
  refine ⟨{
    toContinuousMap := ContinuousMap.curry H_map
    map_zero_left := fun s => ContinuousMap.ext fun θ => by
      change r ((1 - (0 : ℝ)) • e (u.toLoopSpacePath s θ) + (0 : ℝ) • e (U.toLoopSpacePath s θ)) = _
      simp [hr]
    map_one_left := fun s => ContinuousMap.ext fun θ => by
      change r ((1 - (1 : ℝ)) • e (u.toLoopSpacePath s θ) + (1 : ℝ) • e (U.toLoopSpacePath s θ)) = _
      simp [hr]
    prop' := fun t s hs => by
      rcases hs with rfl | rfl
      · refine ContinuousMap.ext fun θ => ?_
        change r ((1 - (t : ℝ)) • e (u.toLoopSpacePath 0 θ) + (t : ℝ) • e (U.toLoopSpacePath 0 θ)) =
          u.toLoopSpacePath 0 θ
        rw [u.toLoopSpacePath.source, U.toLoopSpacePath.source, ← add_smul, sub_add_cancel,
          one_smul, hr]
      · refine ContinuousMap.ext fun θ => ?_
        change r ((1 - (t : ℝ)) • e (u.toLoopSpacePath 1 θ) + (t : ℝ) • e (U.toLoopSpacePath 1 θ)) =
          u.toLoopSpacePath 1 θ
        rw [u.toLoopSpacePath.target, U.toLoopSpacePath.target, ← add_smul, sub_add_cancel,
          one_smul, hr]
  }⟩

/-- Pardon C.13.5: assuming `FloerLinearizationContinuity`, the Fredholm index of a Floer
linearization depends only on the relative homotopy class of the cylinder map. -/
theorem proved : FloerLinearizationContinuity → FloerLinearizationIndex := by
  intro hCont T p q k δ R R' a b hclass W Y V Z _ _ _ _ _ _ _ _ D D' hD hD'
  rcases subsingleton_or_nontrivial T.E with hsub | hnt
  · rw [operatorIndex_eq_zero_of_subsingleton_target hsub hD,
      operatorIndex_eq_zero_of_subsingleton_target hsub hD']
  · haveI := T.σ.manifold
    haveI := T.σ.finite
    haveI : Nonempty T.M := ⟨a.map.u (0, 0)⟩
    obtain ⟨N, e, ε, r, hε, he, hr, hr_sm⟩ :=
      exists_smooth_retraction_mdiff (M := T.M) T.I T.boundaryless
    let O : Set (T.M × T.M) := {z | dist (e z.1) (e z.2) < ε}
    have hOopen : IsOpen O :=
      isOpen_lt (continuous_dist.comp
        ((he.continuous.comp continuous_fst).prod_mk (he.continuous.comp continuous_snd)))
        continuous_const
    have hOdiag : ∀ m : T.M, (m, m) ∈ O := fun m => by simp [O, hε]
    obtain ⟨U_a, hU_a, hU_a_sm, hU_a_const, hU_a_O, hidx_a⟩ :=
      exists_smooth_same_index a.includeData.1 hnt O hOopen hOdiag
    obtain ⟨U_b, hU_b, hU_b_sm, hU_b_const, hU_b_O, hidx_b⟩ :=
      exists_smooth_same_index b.includeData.1 hnt O hOopen hOdiag
    have hclass_a : floerRelativeClass a.map = floerRelativeClass U_a :=
      floerRelativeClass_eq_of_retraction hε he.continuous hr hr_sm.continuousOn hU_a_O
    have hclass_b : floerRelativeClass b.map = floerRelativeClass U_b :=
      floerRelativeClass_eq_of_retraction hε he.continuous hr hr_sm.continuousOn hU_b_O
    have hclass_ab : floerRelativeClass U_a = floerRelativeClass U_b :=
      hclass_a.symm.trans (hclass.trans hclass_b)
    let sa : FloerStage T p q k δ R := FloerStage.mk a.path a.small U_a hU_a a.left a.right
    let sb_a : FloerStage T p q k δ R' := FloerStage.mk b.path b.small U_a hU_a b.left b.right
    let sb : FloerStage T p q k δ R' := FloerStage.mk b.path b.small U_b hU_b b.left b.right
    obtain ⟨Wa, Ya, _, _, _, _, Da, hDa⟩ := FloerDerivative.existence sa.includeData.1
    obtain ⟨Wb, Yb, _, _, _, _, Db, hDb⟩ := FloerDerivative.existence sb.includeData.1
    have h1 : operatorIndex D = fiberIndex sa.includeData := by
      rw [hidx_a W Y Wa Ya D Da hD hDa]
      exact fiberIndex_eq sa.includeData hDa
    have h2 : fiberIndex sa.includeData = fiberIndex sb_a.includeData :=
      fiberIndex_eq_of_same_map hCont a.path b.path a.small b.small
        a.left a.right b.left b.right U_a hU_a
    have h3 : fiberIndex sb_a.includeData = fiberIndex sb.includeData :=
      fiberIndex_eq_of_smooth_maps hCont b.path b.small b.left b.right
        U_a U_b hU_a hU_b hU_a_sm hU_b_sm hU_a_const hU_b_const hclass_ab
    have h4 : fiberIndex sb.includeData = operatorIndex D' := by
      rw [hidx_b V Z Wb Yb D' Db hD' hDb]
      exact (fiberIndex_eq sb.includeData hDb).symm
    exact h1.trans (h2.trans (h3.trans h4))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

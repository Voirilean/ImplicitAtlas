import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.PathConjugation

/-!
# Square homotopy invariance and auxiliary Banach/orientation helpers

Provides:
1. `completeSpace_of_cle`: completeness transfers across a continuous linear equivalence.
2. `pathTransport_homotopic`: homotopy invariance of `FamilyDet.pathTransport` for any
   `PathLifting` witness `h`.
3. `pathTransport_cast`: behavior of `FamilyDet.pathTransport` under `Path.cast`.
4. `square_homotopic_boundary`: for any continuous map `H : unitInterval × unitInterval → X`,
   the bottom edge `s ↦ H (s, 0)` is homotopic rel endpoints to `(left.trans top).trans right.symm`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

/-- Completeness of a normed space transfers across a continuous linear equivalence. -/
theorem completeSpace_of_cle {W W' : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (e : W ≃L[ℝ] W') : CompleteSpace W' := by
  refine ⟨fun {f} hf => ?_⟩
  have hf' : Cauchy (Filter.map e.symm f) := hf.map e.symm.toContinuousLinearMap.uniformContinuous
  obtain ⟨x, hx⟩ := CompleteSpace.complete hf'
  refine ⟨e x, ?_⟩
  have h1 : Filter.map e (Filter.map e.symm f) ≤ nhds (e x) :=
    (e.continuous.continuousAt.tendsto).comp hx
  simpa [Filter.map_map, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h1

/-- Homotopy invariance of `FamilyDet.pathTransport` for an arbitrary `PathLifting` witness. -/
theorem pathTransport_homotopic (h : PathLifting) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a b : Locus W Y} {p q : Path a b} (hpq : p.Homotopic q) :
    pathTransport h p = pathTransport h q := by
  obtain ⟨_, _, _, h₀, _, hl₀⟩ := determinantFamilyAnalysis
  have hp : pathTransport h p = pathTransport h₀ p :=
    carries_unique (pathTransport_spec h p) (pathTransport_spec h₀ p)
  have hq : pathTransport h q = pathTransport h₀ q :=
    carries_unique (pathTransport_spec h q) (pathTransport_spec h₀ q)
  rw [hp, hq]
  exact (hl₀ a b p).2.1 q hpq

/-- Behavior of `pathTransport` under `Path.cast`. -/
theorem pathTransport_cast (h : PathLifting) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a a' b b' : Locus W Y} (p : Path a b) (ha : a = a') (hb : b = b') :
    pathTransport h (p.cast ha.symm hb.symm) =
      (orientCast (congrArg Subtype.val ha)).symm.trans
        ((pathTransport h p).trans (orientCast (congrArg Subtype.val hb))) := by
  subst ha
  subst hb
  have hp : p.cast rfl rfl = p := by
    ext t
    rfl
  rw [hp]
  ext v
  simp only [orientCast_refl, LinearEquiv.refl_symm, LinearEquiv.trans_refl, LinearEquiv.refl_trans]

/-- Orientation cast along `D₁ = D₂` followed by `D₂ = D₃`. -/
theorem orientCast_trans {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D₁ D₂ D₃ : W →L[ℝ] Y} (h₁₂ : D₁ = D₂) (h₂₃ : D₂ = D₃) :
    (orientCast h₁₂).trans (orientCast h₂₃) = orientCast (h₁₂.trans h₂₃) := by
  subst h₁₂
  subst h₂₃
  rfl

/-- Compatibility of `Conjugation.orientation` with equal continuous linear equivalences. -/
theorem conj_orient_eq_of_equiv_eq {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W₁ →L[ℝ] Y₁} (hD : fredholmCondition D)
    {e₁ e₂ : W₁ ≃L[ℝ] W} {f₁ f₂ : Y₁ ≃L[ℝ] Y} (he : e₁ = e₂) (hf : f₁ = f₂)
    (c₁ : Conjugation D e₁ f₁) (c₂ : Conjugation D e₂ f₂) :
    (c₁.orientation D e₁ f₁ hD).trans
      (orientCast (by rw [he, hf] : conjugated D e₁ f₁ = conjugated D e₂ f₂)) =
      c₂.orientation D e₂ f₂ hD := by
  subst he
  subst hf
  simpa only [orientCast_refl, LinearEquiv.trans_refl] using conjugation_orientation_eq c₁ c₂ hD

section SquareBoundary

private def boundaryX (t : unitInterval) : ℝ :=
  if (t : ℝ) ≤ 1 / 4 then 0
  else if (t : ℝ) ≤ 1 / 2 then 4 * (t : ℝ) - 1
  else 1

private def boundaryY (t : unitInterval) : ℝ :=
  if (t : ℝ) ≤ 1 / 4 then 4 * (t : ℝ)
  else if (t : ℝ) ≤ 1 / 2 then 1
  else 2 - 2 * (t : ℝ)

private lemma continuous_boundaryX : Continuous boundaryX := by
  unfold boundaryX
  refine Continuous.if_le continuous_const
    (Continuous.if_le ((continuous_const.mul continuous_subtype_val).sub continuous_const)
      continuous_const continuous_subtype_val continuous_const fun t ht => by linarith)
    continuous_subtype_val continuous_const fun t ht => ?_
  have hle : (t : ℝ) ≤ 1 / 2 := by linarith
  rw [if_pos hle]
  linarith

private lemma continuous_boundaryY : Continuous boundaryY := by
  unfold boundaryY
  refine Continuous.if_le (continuous_const.mul continuous_subtype_val)
    (Continuous.if_le continuous_const
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))
      continuous_subtype_val continuous_const fun t ht => by linarith)
    continuous_subtype_val continuous_const fun t ht => ?_
  have hle : (t : ℝ) ≤ 1 / 2 := by linarith
  rw [if_pos hle]
  linarith

private lemma boundaryX_mem (t : unitInterval) : boundaryX t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold boundaryX
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · constructor <;> linarith
  · exact ⟨zero_le_one, le_rfl⟩

private lemma boundaryY_mem (t : unitInterval) : boundaryY t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold boundaryY
  split_ifs with h1 h2
  · constructor <;> linarith [t.2.1]
  · exact ⟨zero_le_one, le_rfl⟩
  · constructor <;> linarith [t.2.2]

private lemma boundaryX_zero : boundaryX 0 = 0 := by
  unfold boundaryX
  have h : ((0 : unitInterval) : ℝ) ≤ 1 / 4 := by norm_num
  rw [if_pos h]

private lemma boundaryY_zero : boundaryY 0 = 0 := by
  unfold boundaryY
  have h : ((0 : unitInterval) : ℝ) ≤ 1 / 4 := by norm_num
  rw [if_pos h]
  norm_num

private lemma boundaryX_one : boundaryX 1 = 1 := by
  unfold boundaryX
  have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 4 := by norm_num
  have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  rw [if_neg h1, if_neg h2]

private lemma boundaryY_one : boundaryY 1 = 0 := by
  unfold boundaryY
  have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 4 := by norm_num
  have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  rw [if_neg h1, if_neg h2]
  norm_num

private def squareCoord (p : unitInterval × unitInterval) : unitInterval × unitInterval :=
  (⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ) * boundaryX p.2, by
      have hx := boundaryX_mem p.2
      nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2, hx.1, hx.2],
    by
      have hx := boundaryX_mem p.2
      nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2, hx.1, hx.2]⟩,
   ⟨(p.1 : ℝ) * boundaryY p.2, by
      have hy := boundaryY_mem p.2
      nlinarith [p.1.2.1, p.1.2.2, hy.1, hy.2],
    by
      have hy := boundaryY_mem p.2
      nlinarith [p.1.2.1, p.1.2.2, hy.1, hy.2]⟩)

private lemma continuous_squareCoord : Continuous squareCoord := by
  unfold squareCoord
  refine Continuous.prod_mk ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_boundaryX.comp continuous_snd))
  · refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_boundaryY.comp continuous_snd)

/-- For any continuous square `H : unitInterval × unitInterval → X`, the bottom path
`s ↦ H (s, 0)` is homotopic rel endpoints to `(left.trans top).trans right.symm`. -/
theorem square_homotopic_boundary {X : Type*} [TopologicalSpace X]
    (H : unitInterval × unitInterval → X) (hH : Continuous H) :
    let bottom : Path (H (0, 0)) (H (1, 0)) :=
      { toFun := fun s => H (s, 0)
        continuous_toFun := hH.comp (continuous_id.prod_mk continuous_const)
        source' := rfl
        target' := rfl }
    let left : Path (H (0, 0)) (H (0, 1)) :=
      { toFun := fun r => H (0, r)
        continuous_toFun := hH.comp (continuous_const.prod_mk continuous_id)
        source' := rfl
        target' := rfl }
    let top : Path (H (0, 1)) (H (1, 1)) :=
      { toFun := fun s => H (s, 1)
        continuous_toFun := hH.comp (continuous_id.prod_mk continuous_const)
        source' := rfl
        target' := rfl }
    let right : Path (H (1, 0)) (H (1, 1)) :=
      { toFun := fun r => H (1, r)
        continuous_toFun := hH.comp (continuous_const.prod_mk continuous_id)
        source' := rfl
        target' := rfl }
    bottom.Homotopic ((left.trans top).trans right.symm) := by
  intro bottom left top right
  refine ⟨{
    toFun := fun p => H (squareCoord p)
    continuous_toFun := hH.comp continuous_squareCoord
    map_zero_left := fun t => by
      change H (squareCoord (0, t)) = H (t, 0)
      congr 1
      apply Prod.ext <;> apply Subtype.ext <;>
        simp [squareCoord]
    map_one_left := fun t => by
      change H (squareCoord (1, t)) = ((left.trans top).trans right.symm) t
      rw [Path.trans_apply]
      by_cases h2 : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos h2, Path.trans_apply]
        by_cases h1 : (t : ℝ) ≤ 1 / 4
        · have h1' : (2 : ℝ) * (t : ℝ) ≤ 1 / 2 := by linarith
          rw [dif_pos h1']
          congr 1
          apply Prod.ext <;> apply Subtype.ext
          · dsimp only [squareCoord, boundaryX]
            rw [if_pos h1]
            simp
          · dsimp only [squareCoord, boundaryY]
            rw [if_pos h1]
            simp only [Set.Icc.coe_one]
            ring
        · have h1' : ¬ (2 : ℝ) * (t : ℝ) ≤ 1 / 2 := by linarith
          rw [dif_neg h1']
          congr 1
          apply Prod.ext <;> apply Subtype.ext
          · dsimp only [squareCoord, boundaryX]
            rw [if_neg h1, if_pos h2]
            simp only [Set.Icc.coe_one]
            ring
          · dsimp only [squareCoord, boundaryY]
            rw [if_neg h1, if_pos h2]
            simp only [Set.Icc.coe_one]
            ring
      · rw [dif_neg h2, Path.symm_apply]
        have h1 : ¬ (t : ℝ) ≤ 1 / 4 := by linarith
        congr 1
        apply Prod.ext <;> apply Subtype.ext
        · dsimp only [squareCoord, boundaryX]
          rw [if_neg h1, if_neg h2]
          simp only [Set.Icc.coe_one]
          ring
        · dsimp only [squareCoord, boundaryY, unitInterval.symm]
          rw [if_neg h1, if_neg h2]
          simp only [Set.Icc.coe_one]
          ring
    prop' := fun u t ht => by
      rcases ht with rfl | rfl
      · change H (squareCoord (u, 0)) = H (0, 0)
        congr 1
        apply Prod.ext <;> apply Subtype.ext <;>
          simp [squareCoord, boundaryX_zero, boundaryY_zero]
      · change H (squareCoord (u, 1)) = H (1, 0)
        congr 1
        apply Prod.ext <;> apply Subtype.ext <;>
          simp [squareCoord, boundaryX_one, boundaryY_one] }⟩

end SquareBoundary

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower
end

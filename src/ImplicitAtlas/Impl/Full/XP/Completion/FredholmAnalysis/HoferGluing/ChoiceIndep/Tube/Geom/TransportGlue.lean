import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-!
# Global transport along a constant-path, neck-supported Floer stage curve

Given a continuous curve `γ : unitInterval → FloerStage T p r k δ R` whose Hamiltonian/almost-complex
path is constant (`P₀`) and whose cylinder maps agree outside `|s| ≤ 1` with `u₀`, constructs a
`FloerTransport m₀ m₁` together with an explicit `FloerDataFamily` along `γ` whose weight is
constant `δ`, whose path is constant `P₀`, whose maps agree with `u₀` for `1 ≤ |s|`, and whose
source and target fibre transports equal `ContinuousLinearEquiv.refl ℝ T.E` for `1 ≤ |y 1|`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom

open Filter Topology Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy

section Helpers

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

private def castDataFamilyP {m m' : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P₁) :
    FloerDataFamily m m' W Y entry exit entry' exit' P₂ :=
  hP ▸ F

private theorem castDataFamilyP_weight {m m' : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P₁) (τ : unitInterval) :
    (castDataFamilyP hP F).weight τ = F.weight τ := by
  subst hP; rfl

private theorem castDataFamilyP_stage_path {m m' : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P₁) (τ : unitInterval) :
    ((castDataFamilyP hP F).stage τ).path = (F.stage τ).path := by
  subst hP; rfl

private theorem castDataFamilyP_stage_map {m m' : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P₁) (τ : unitInterval) :
    ((castDataFamilyP hP F).stage τ).map = (F.stage τ).map := by
  subst hP; rfl

private theorem castDataFamilyP_srcTransport {m m' : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P₁)
    (τ : unitInterval) (y : PlaneCoord) :
    (castDataFamilyP hP F).srcTransport τ y = F.srcTransport τ y := by
  subst hP; rfl

private theorem castDataFamilyP_tgtTransport {m m' : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P₁)
    (τ : unitInterval) (y : PlaneCoord) :
    (castDataFamilyP hP F).tgtTransport τ y = F.tgtTransport τ y := by
  subst hP; rfl

private theorem modelAt {R : ℕ} (a : FloerStage T p q k δ R) :
    ∃ m : FloerModelledDatum T p q k δ, m.stage.path = a.path ∧ m.stage.map = a.map := by
  obtain ⟨W, Y, _, _, _, _, _, _, _, ms, mt, _⟩ :=
    FloerDerivative.existence a.includeData.1
  obtain ⟨hW, hY, D, hD, hFred⟩ := FloerDerivative.onModels a.includeData.1 W Y ms mt
  exact ⟨{
    R := R
    stage := a
    W := W
    Y := Y
    completeW := hW
    completeY := hY
    op := D
    src := ms
    tgt := mt
    models := hD
    fredholm := hFred }, rfl, rfl⟩

private theorem path_trans_val' {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b c : Locus W Y} (p₁ : Path a b) (p₂ : Path b c) (t : unitInterval) :
    (p₁.trans p₂ t).val =
      if (t : ℝ) ≤ 1 / 2 then (p₁ (clampLeft t)).val else (p₂ (clampRight t)).val := by
  rw [Path.trans_apply]
  split_ifs with h
  · congr 2
    apply Subtype.ext
    change 2 * (t : ℝ) = min (2 * (t : ℝ)) 1
    exact (min_eq_left (by linarith)).symm
  · congr 2
    apply Subtype.ext
    change 2 * (t : ℝ) - 1 = max (2 * (t : ℝ) - 1) 0
    exact (max_eq_left (by linarith)).symm

private theorem eq_rec_stage_path {δ₁ δ₂ : ℝ} {R : ℕ} (h : δ₁ = δ₂)
    (s : FloerStage T p q k δ₁ R) :
    (h ▸ s : FloerStage T p q k δ₂ R).path = s.path := by
  subst h; rfl

private theorem eq_rec_stage_map {δ₁ δ₂ : ℝ} {R : ℕ} (h : δ₁ = δ₂)
    (s : FloerStage T p q k δ₁ R) :
    (h ▸ s : FloerStage T p q k δ₂ R).map = s.map := by
  subst h; rfl

private theorem concat_stage_path_map {m m' m'' : FloerModelledDatum T p q k δ}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {entry₁ : m.W ≃L[ℝ] W₁} {exit₁ : m.Y ≃L[ℝ] Y₁}
    {entry₁' : m'.W ≃L[ℝ] W₁} {exit₁' : m'.Y ≃L[ℝ] Y₁}
    {entry₂ : m'.W ≃L[ℝ] W₂} {exit₂ : m'.Y ≃L[ℝ] Y₂}
    {entry₂' : m''.W ≃L[ℝ] W₂} {exit₂' : m''.Y ≃L[ℝ] Y₂}
    {P₁ : unitInterval → (W₁ →L[ℝ] Y₁)} {P₂ : unitInterval → (W₂ →L[ℝ] Y₂)}
    (F₁ : FloerDataFamily m m' W₁ Y₁ entry₁ exit₁ entry₁' exit₁' P₁)
    (F₂ : FloerDataFamily m' m'' W₂ Y₂ entry₂ exit₂ entry₂' exit₂' P₂)
    (τ : unitInterval) :
    ((FloerDataFamily.concat F₁ F₂).stage τ).path =
      (if (τ : ℝ) ≤ 1 / 2 then (F₁.stage (clampLeft τ)).path else (F₂.stage (clampRight τ)).path) ∧
    ((FloerDataFamily.concat F₁ F₂).stage τ).map =
      (if (τ : ℝ) ≤ 1 / 2 then (F₁.stage (clampLeft τ)).map else (F₂.stage (clampRight τ)).map) := by
  by_cases h : (τ : ℝ) ≤ 1 / 2
  · simp only [FloerDataFamily.concat, h, ↓reduceDIte, ↓reduceIte]
    exact ⟨eq_rec_stage_path _ _, eq_rec_stage_map _ _⟩
  · simp only [FloerDataFamily.concat, h, ↓reduceDIte, ↓reduceIte]
    exact ⟨eq_rec_stage_path _ _, eq_rec_stage_map _ _⟩

end Helpers

/-- Given a continuous stage path `γ : unitInterval → FloerStage T p q k δ R` with constant path
`P₀` and maps agreeing with `u₀` outside `|s| ≤ 1`, produces a `FloerTransport` and explicit
`FloerDataFamily` between any modelled data matching `γ 0` and `γ 1`, preserving constant weight
`δ`, constant path `P₀`, outside map values, and trivial fibre transports outside `|y 1| ≥ 1`. -/
theorem exists_transport_along_constOutside_stagePath
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (P₀ : FloerCylinderPath T p q) (u₀ : FloerCylinderMap T p q)
    (hpath : ∀ t : unitInterval, (γ t).path = P₀)
    (hmap_out : ∀ (t : unitInterval) (θ : FloerTime) (s : ℝ), 1 ≤ |s| →
      (γ t).map.u (θ, s) = u₀.u (θ, s))
    (m₀ m₁ : FloerModelledDatum T p q k δ)
    (h0p : m₀.stage.path = (γ 0).path) (h0m : m₀.stage.map = (γ 0).map)
    (h1p : m₁.stage.path = (γ 1).path) (h1m : m₁.stage.map = (γ 1).map) :
    ∃ (tr : FloerTransport m₀ m₁)
      (F : FloerDataFamily m₀ m₁ tr.W tr.Y tr.entry tr.exit tr.entry' tr.exit'
        (fun t => (tr.path t).1)),
      (∀ t : unitInterval, F.weight t = δ) ∧
      (∀ t : unitInterval, (F.stage t).path = P₀) ∧
      (∀ (t : unitInterval) (θ : FloerTime) (s : ℝ), 1 ≤ |s| →
        (F.stage t).map.u (θ, s) = u₀.u (θ, s)) ∧
      (∀ (t : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| →
        F.srcTransport t y = ContinuousLinearEquiv.refl ℝ T.E) ∧
      (∀ (t : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| →
        F.tgtTransport t y = ContinuousLinearEquiv.refl ℝ T.E) := by
  let rel : unitInterval → unitInterval → Prop := fun s t =>
    ∀ (m m' : FloerModelledDatum T p q k δ),
      m.stage.path = (γ s).path → m.stage.map = (γ s).map →
      m'.stage.path = (γ t).path → m'.stage.map = (γ t).map →
      ∃ (tr : FloerTransport m m')
        (F : FloerDataFamily m m' tr.W tr.Y tr.entry tr.exit tr.entry' tr.exit'
          (fun τ => (tr.path τ).1)),
        (∀ τ : unitInterval, F.weight τ = δ) ∧
        (∀ τ : unitInterval, (F.stage τ).path = P₀) ∧
        (∀ (τ : unitInterval) (θ : FloerTime) (x : ℝ), 1 ≤ |x| →
          (F.stage τ).map.u (θ, x) = u₀.u (θ, x)) ∧
        (∀ (τ : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| →
          F.srcTransport τ y = ContinuousLinearEquiv.refl ℝ T.E) ∧
        (∀ (τ : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| →
          F.tgtTransport τ y = ContinuousLinearEquiv.refl ℝ T.E)
  have htrans : ∀ s t u, rel s t → rel t u → rel s u := by
    intro s t u hst htu m m' hmp hmm hm'p hm'm
    obtain ⟨n, hnp, hnm⟩ := modelAt (γ t)
    obtain ⟨tr₁, F₁, hw₁, hp₁, hm₁, hs₁, ht₁⟩ := hst m n hmp hmm hnp hnm
    obtain ⟨tr₂, F₂, hw₂, hp₂, hm₂, hs₂, ht₂⟩ := htu n m' hnp hnm hm'p hm'm
    let tr := transportConcat tr₁ tr₂
    have hpath_eq :
        (fun τ : unitInterval =>
          if (τ : ℝ) ≤ 1 / 2 then (tr₁.path (clampLeft τ)).val
          else conjugated (tr₂.path (clampRight τ)).val
            (tr₂.entry.symm.trans tr₁.entry') (tr₂.exit.symm.trans tr₁.exit')) =
        fun τ : unitInterval => (tr.path τ).val := by
      funext τ
      dsimp only [tr, transportConcat]
      rw [path_trans_val' tr₁.path _ τ]
      rfl
    let F := castDataFamilyP hpath_eq (FloerDataFamily.concat F₁ F₂)
    refine ⟨tr, F, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ
      rw [castDataFamilyP_weight]
      change (if (τ : ℝ) ≤ 1 / 2 then F₁.weight (clampLeft τ) else F₂.weight (clampRight τ)) = δ
      split_ifs
      · exact hw₁ _
      · exact hw₂ _
    · intro τ
      rw [castDataFamilyP_stage_path, (concat_stage_path_map F₁ F₂ τ).1]
      split_ifs
      · exact hp₁ _
      · exact hp₂ _
    · intro τ θ x hx
      rw [castDataFamilyP_stage_map, (concat_stage_path_map F₁ F₂ τ).2]
      split_ifs
      · exact hm₁ _ θ x hx
      · exact hm₂ _ θ x hx
    · intro τ y hy
      rw [castDataFamilyP_srcTransport]
      change (if (τ : ℝ) ≤ 1 / 2 then F₁.srcTransport (clampLeft τ) y
        else (F₁.srcTransport 1 y).trans (F₂.srcTransport (clampRight τ) y)) =
        ContinuousLinearEquiv.refl ℝ T.E
      split_ifs
      · exact hs₁ _ y hy
      · rw [hs₁ 1 y hy, hs₂ _ y hy]
        ext v; rfl
    · intro τ y hy
      rw [castDataFamilyP_tgtTransport]
      change (if (τ : ℝ) ≤ 1 / 2 then F₁.tgtTransport (clampLeft τ) y
        else (F₁.tgtTransport 1 y).trans (F₂.tgtTransport (clampRight τ) y)) =
        ContinuousLinearEquiv.refl ℝ T.E
      split_ifs
      · exact ht₁ _ y hy
      · rw [ht₁ 1 y hy, ht₂ _ y hy]
        ext v; rfl
  have hlocal : ∀ a : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ a ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U, rel s t := by
    intro a
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    obtain ⟨V, hVopen, hx₀V, ⟨g⟩⟩ := Trivialization.proved T p q k δ (γ a).includeData
    have hγ_fib : Continuous (fun u : unitInterval => (γ u).includeData) := by
      letI := FloerStage.standard T p q k δ R
      exact FloerStage.continuous_includeData.comp hγ
    have hpre_open : IsOpen ((fun u : unitInterval => (γ u).includeData) ⁻¹' V) :=
      hVopen.preimage hγ_fib
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hpre_open a hx₀V
    let td := mkTrivOpData (γ a) V hVopen hx₀V g
    refine ⟨ball a r, isOpen_ball, mem_ball_self hr, ?_⟩
    intro s hs t ht m m' hmp hmm hm'p hm'm
    have hα_mem : ∀ τ : unitInterval,
        (1 - (τ : ℝ)) * (s : ℝ) + (τ : ℝ) * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun τ => by
      have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
      have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
      exact ⟨by nlinarith [s.2.1, t.2.1], by nlinarith [s.2.2, t.2.2]⟩
    let α : unitInterval → unitInterval := fun τ =>
      ⟨(1 - (τ : ℝ)) * (s : ℝ) + (τ : ℝ) * (t : ℝ), hα_mem τ⟩
    have hα_cont : Continuous α := Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _
    have hα_zero : α 0 = s := Subtype.ext (by simp [α])
    have hα_one : α 1 = t := Subtype.ext (by simp [α])
    have hα_ball : ∀ τ : unitInterval, α τ ∈ ball a r := fun τ => by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hs ht ⊢
      have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
      have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
      have hdiff : (α τ : ℝ) - (a : ℝ) =
          (1 - (τ : ℝ)) * ((s : ℝ) - (a : ℝ)) + (τ : ℝ) * ((t : ℝ) - (a : ℝ)) := by
        dsimp only [α]; ring
      rw [hdiff]
      calc |(1 - (τ : ℝ)) * ((s : ℝ) - (a : ℝ)) + (τ : ℝ) * ((t : ℝ) - (a : ℝ))|
          ≤ |(1 - (τ : ℝ)) * ((s : ℝ) - (a : ℝ))| + |(τ : ℝ) * ((t : ℝ) - (a : ℝ))| :=
            abs_add_le _ _
        _ = (1 - (τ : ℝ)) * |(s : ℝ) - (a : ℝ)| + (τ : ℝ) * |(t : ℝ) - (a : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hτ1, abs_of_nonneg hτ0]
        _ < (1 - (τ : ℝ)) * r + (τ : ℝ) * r := by
            by_cases hτz : (τ : ℝ) = 0
            · rw [hτz]; linarith
            · have hτp : 0 < (τ : ℝ) := lt_of_le_of_ne hτ0 (Ne.symm hτz)
              have h1 : (1 - (τ : ℝ)) * |(s : ℝ) - (a : ℝ)| ≤ (1 - (τ : ℝ)) * r :=
                mul_le_mul_of_nonneg_left hs.le hτ1
              have h2 : (τ : ℝ) * |(t : ℝ) - (a : ℝ)| < (τ : ℝ) * r :=
                mul_lt_mul_of_pos_left ht hτp
              linarith
        _ = r := by ring
    let γ' : unitInterval → FloerStage T p q k δ R := fun τ => γ (α τ)
    have hγ' : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) γ' := by
      letI := FloerStage.standard T p q k δ R
      exact hγ.comp hα_cont
    have hγ'V : ∀ τ : unitInterval, (γ' τ).includeData ∈ V := fun τ => hball (hα_ball τ)
    have h0p' : (γ' 0).path = m.stage.path := by dsimp only [γ']; rw [hα_zero, hmp]
    have h0m' : (γ' 0).map = m.stage.map := by dsimp only [γ']; rw [hα_zero, hmm]
    have h1p' : (γ' 1).path = m'.stage.path := by dsimp only [γ']; rw [hα_one, hm'p]
    have h1m' : (γ' 1).map = m'.stage.map := by dsimp only [γ']; rw [hα_one, hm'm]
    have hmV : m.stage.includeData ∈ V := by
      rw [← includeData_eq_of_path_map (γ' 0) m.stage h0p' h0m']
      exact hγ'V 0
    have hm'V : m'.stage.includeData ∈ V := by
      rw [← includeData_eq_of_path_map (γ' 1) m'.stage h1p' h1m']
      exact hγ'V 1
    let vm := mkVertexInTriv td m hmV
    let vm' := mkVertexInTriv td m' hm'V
    let tr := localEdgeTransport td vm vm' γ' hγ' hγ'V h0p' h0m' h1p' h1m'
    let F := localEdgeFamily td vm vm' γ' hγ' hγ'V h0p' h0m' h1p' h1m'
    refine ⟨tr, F, fun _ => rfl, fun τ => hpath (α τ),
      fun τ θ x hx => hmap_out (α τ) θ x hx, ?_, ?_⟩
    · intro τ y hy
      have hpt : floerPoint (γ' τ).map y = floerPoint (γ' 0).map y := by
        change (γ (α τ)).map.u ((y 0 : FloerTime), y 1) = (γ (α 0)).map.u ((y 0 : FloerTime), y 1)
        rw [hmap_out (α τ) _ _ hy, hmap_out (α 0) _ _ hy]
      have hσ : g.toTrivialization.srcTransport ⟨(γ' τ).includeData, hγ'V τ⟩ y =
          g.toTrivialization.srcTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y := by
        ext v
        have h1 := g.srcTransport_eq ⟨(γ' τ).includeData, hγ'V τ⟩ y v
        have h2 := g.srcTransport_eq ⟨(γ' 0).includeData, hγ'V 0⟩ y v
        change g.toTrivialization.srcTransport ⟨(γ' τ).includeData, hγ'V τ⟩ y v =
          g.transport.map (floerPoint (γ a).map y) (floerPoint (γ' τ).map y) v at h1
        change g.toTrivialization.srcTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y v =
          g.transport.map (floerPoint (γ a).map y) (floerPoint (γ' 0).map y) v at h2
        change g.toTrivialization.srcTransport ⟨(γ' τ).includeData, hγ'V τ⟩ y v =
          g.toTrivialization.srcTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y v
        rw [h1, h2, hpt]
      change (g.toTrivialization.srcTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y).symm.trans
        (g.toTrivialization.srcTransport ⟨(γ' τ).includeData, hγ'V τ⟩ y) =
        ContinuousLinearEquiv.refl ℝ T.E
      rw [hσ]
      ext v
      exact (g.toTrivialization.srcTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y).apply_symm_apply v
    · intro τ y hy
      have hpt : floerPoint (γ' τ).map y = floerPoint (γ' 0).map y := by
        change (γ (α τ)).map.u ((y 0 : FloerTime), y 1) = (γ (α 0)).map.u ((y 0 : FloerTime), y 1)
        rw [hmap_out (α τ) _ _ hy, hmap_out (α 0) _ _ hy]
      have hJ : (γ' τ).path.J (y 1) = (γ' 0).path.J (y 1) := by
        dsimp only [γ']
        rw [hpath (α τ), hpath (α 0)]
      have hσ : g.toTrivialization.tgtTransport ⟨(γ' τ).includeData, hγ'V τ⟩ y =
          g.toTrivialization.tgtTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y := by
        ext v
        have h1 := g.tgtTransport_eq ⟨(γ' τ).includeData, hγ'V τ⟩ y v
        have h2 := g.tgtTransport_eq ⟨(γ' 0).includeData, hγ'V 0⟩ y v
        change g.toTrivialization.tgtTransport ⟨(γ' τ).includeData, hγ'V τ⟩ y v =
          g.transport.complexMap ((γ a).path.J (y 1)) ((γ' τ).path.J (y 1))
            (floerPoint (γ a).map y) (floerPoint (γ' τ).map y) v at h1
        change g.toTrivialization.tgtTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y v =
          g.transport.complexMap ((γ a).path.J (y 1)) ((γ' 0).path.J (y 1))
            (floerPoint (γ a).map y) (floerPoint (γ' 0).map y) v at h2
        change g.toTrivialization.tgtTransport ⟨(γ' τ).includeData, hγ'V τ⟩ y v =
          g.toTrivialization.tgtTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y v
        rw [h1, h2, hpt, hJ]
      change (g.toTrivialization.tgtTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y).symm.trans
        (g.toTrivialization.tgtTransport ⟨(γ' τ).includeData, hγ'V τ⟩ y) =
        ContinuousLinearEquiv.refl ℝ T.E
      rw [hσ]
      ext v
      exact (g.toTrivialization.tgtTransport ⟨(γ' 0).includeData, hγ'V 0⟩ y).apply_symm_apply v
  exact HoferLocal.Existence.PathConnected.Basic.proved rel htrans hlocal m₀ m₁ h0p h0m h1p h1m

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom

end

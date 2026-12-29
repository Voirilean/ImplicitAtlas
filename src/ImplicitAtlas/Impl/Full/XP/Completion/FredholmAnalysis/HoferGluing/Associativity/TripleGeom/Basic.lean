import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.Assemble
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.ModelledDatum

/-!
# Continuous triple-gluing geometry family (`XT3_FA2_HOFER_GLUE_ASSOC_GEOM`)

Assembles `TripleGluingGeometryStep` by covering the unit interval `I` with open neighbourhoods
whose images under `τ ↦ (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ τ)).includeData` lie inside
local `FloerGeometricTrivialization`s, building a `TripleSegmentData` on each convex subinterval via
`TripleSegmentData.ofLocal`, patching segments via `TripleSegmentData.concat` and
`HoferLocal.Existence.PathConnected.Basic.proved`, and exporting the final `TripleGluingFamily`
via `TripleSegmentData.toTripleGluingFamily`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue (exists_modelledDatum)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
  (mkTrivOpData mkVertexInTriv includeData_eq_of_path_map)
open scoped unitInterval

private lemma tripleStage_congr_center {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c₁ c₂ : ℝ × ℝ × ℝ}
    (hc₁ : ValidTripleCenter D.R₀ R c₁) (hc₂ : ValidTripleCenter D.R₀ R c₂) (heq : c₁ = c₂) :
    (tripleStage D c₁ hc₁).path = (tripleStage D c₂ hc₂).path ∧
    (tripleStage D c₁ hc₁).map = (tripleStage D c₂ hc₂).map := by
  subst heq; exact ⟨rfl, rfl⟩

/-- Target theorem for `XT3_FA2_HOFER_GLUE_ASSOC_GEOM`: existence of a continuous triple-gluing
family joining any left-iterated and right-iterated pregluing of smooth end-constant data at large
necks. -/
theorem proved : TripleGluingGeometryStep := by
  intro T p q r s k δ D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ gL gR
  set R := tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let γ : unitInterval → FloerStage T p s k δ R := fun t => tripleStage D (c t.1) (hc t.1)
  have hγ_cont : @Continuous unitInterval (FloerStage T p s k δ R) inferInstance
      (FloerStage.standard T p s k δ R) γ := by
    letI := FloerStage.standard T p s k δ R
    exact (continuous_tripleStage D hL₁ hL₂ hL'₂ hL'₁).comp continuous_subtype_val
  have hγ_inc_cont : @Continuous unitInterval (FloerParameterFiber T p s k δ) inferInstance
      (FloerOperatorTopology T p s k δ) (fun t => (γ t).includeData) := by
    letI : TopologicalSpace (FloerStage T p s k δ R) := FloerStage.standard T p s k δ R
    letI : TopologicalSpace (FloerParameterFiber T p s k δ) := FloerOperatorTopology T p s k δ
    exact FloerStage.continuous_includeData.comp hγ_cont
  -- Assign a `FloerModelledDatum` to every `t : unitInterval`, matching `gL.dL.glued` at `0`
  -- and `gR.dR.glued` at `1`.
  let m_of : unitInterval → FloerModelledDatum T p s k δ := fun t =>
    if t = 0 then gL.dL.glued
    else if t = 1 then gR.dR.glued
    else Classical.choose (exists_modelledDatum (γ t))
  have hm_eq : ∀ t : unitInterval,
      (γ t).path = (m_of t).stage.path ∧ (γ t).map = (m_of t).stage.map := by
    intro t
    by_cases h0 : t = 0
    · subst h0
      dsimp only [m_of]
      rw [if_pos rfl]
      have hc0 : tripleCenter L₁ L₂ L'₂ L'₁ (0 : unitInterval).1 = tripleCentersL L₁ L₂ :=
        tripleCenter_zero L₁ L₂ L'₂ L'₁
      have hcongr := tripleStage_congr_center D (hc (0 : unitInterval).1)
        (hc0 ▸ hc (0 : unitInterval).1) hc0
      have hz := tripleStage_zero_eq D hL₁ hL₂ gL (hc0 ▸ hc (0 : unitInterval).1)
      exact ⟨hcongr.1.trans hz.1, hcongr.2.trans hz.2⟩
    · by_cases h1 : t = 1
      · subst h1
        have h10 : (1 : unitInterval) ≠ 0 := by
          intro h; have := congrArg Subtype.val h; norm_num at this
        dsimp only [m_of]
        rw [if_neg h10, if_pos rfl]
        have hc1 : tripleCenter L₁ L₂ L'₂ L'₁ (1 : unitInterval).1 = tripleCentersR L'₂ L'₁ :=
          tripleCenter_one L₁ L₂ L'₂ L'₁
        have hcongr := tripleStage_congr_center D (hc (1 : unitInterval).1)
          (hc1 ▸ hc (1 : unitInterval).1) hc1
        have ho := tripleStage_one_eq D hL'₂ hL'₁ gR (hc1 ▸ hc (1 : unitInterval).1)
        exact ⟨hcongr.1.trans ho.1, hcongr.2.trans ho.2⟩
      · dsimp only [m_of]
        rw [if_neg h0, if_neg h1]
        have hspec := Classical.choose_spec (exists_modelledDatum (γ t))
        exact ⟨hspec.1.symm, hspec.2.symm⟩
  -- Equivalence relation on `unitInterval`: existence of a `TripleSegmentData`.
  let rel : unitInterval → unitInterval → Prop := fun s₀ s₁ =>
    Nonempty (TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₀ s₁ (m_of s₀) (m_of s₁))
  have htrans : ∀ s₀ s₁ s₂ : unitInterval, rel s₀ s₁ → rel s₁ s₂ → rel s₀ s₂ :=
    fun _ _ _ ⟨S₁⟩ ⟨S₂⟩ => ⟨TripleSegmentData.concat S₁ S₂⟩
  have hlocal : ∀ a : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ a ∈ U ∧
      ∀ s₀ ∈ U, ∀ s₁ ∈ U, rel s₀ s₁ := by
    intro a
    obtain ⟨V, hV_open, haV, ⟨g⟩⟩ :=
      FloerLinearization.Continuity.Trivialization.proved T p s k δ (γ a).includeData
    let td := mkTrivOpData (γ a) V hV_open haV g
    letI : TopologicalSpace (FloerParameterFiber T p s k δ) := FloerOperatorTopology T p s k δ
    have hU₀_open : IsOpen {t : unitInterval | (γ t).includeData ∈ V} :=
      hV_open.preimage hγ_inc_cont
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 hU₀_open a haV
    refine ⟨ball a ρ, isOpen_ball, mem_ball_self hρ_pos, fun s₀ hs₀ s₁ hs₁ => ?_⟩
    -- Linear interpolation `α τ = (1 - τ) * s₀ + τ * s₁` inside the convex ball `ball a ρ`.
    let α : unitInterval → unitInterval := fun τ =>
      ⟨(1 - τ.1) * s₀.1 + τ.1 * s₁.1, by
        constructor
        · nlinarith [τ.2.1, τ.2.2, s₀.2.1, s₁.2.1]
        · nlinarith [τ.2.1, τ.2.2, s₀.2.2, s₁.2.2]⟩
    have hα_cont : Continuous α :=
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).subtype_mk _
    have hα0 : α 0 = s₀ := Subtype.ext (by simp [α])
    have hα1 : α 1 = s₁ := Subtype.ext (by simp [α])
    have hα_ball : ∀ τ : unitInterval, α τ ∈ ball a ρ := fun τ => by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs₀ hs₁ ⊢
      have hdiff : (α τ).1 - a.1 = (1 - τ.1) * (s₀.1 - a.1) + τ.1 * (s₁.1 - a.1) := by
        dsimp only [α]; ring
      rw [hdiff]
      have h1 : |(1 - τ.1) * (s₀.1 - a.1) + τ.1 * (s₁.1 - a.1)| ≤
          (1 - τ.1) * |s₀.1 - a.1| + τ.1 * |s₁.1 - a.1| := by
        calc |(1 - τ.1) * (s₀.1 - a.1) + τ.1 * (s₁.1 - a.1)|
            ≤ |(1 - τ.1) * (s₀.1 - a.1)| + |τ.1 * (s₁.1 - a.1)| := abs_add_le _ _
          _ = |1 - τ.1| * |s₀.1 - a.1| + |τ.1| * |s₁.1 - a.1| := by rw [abs_mul, abs_mul]
          _ = (1 - τ.1) * |s₀.1 - a.1| + τ.1 * |s₁.1 - a.1| := by
              rw [abs_of_nonneg (by linarith [τ.2.2]), abs_of_nonneg τ.2.1]
      have h2 : (1 - τ.1) * |s₀.1 - a.1| + τ.1 * |s₁.1 - a.1| < (1 - τ.1) * ρ + τ.1 * ρ := by
        by_cases hτ0 : τ.1 = 0
        · rw [hτ0]; linarith
        · have hτ_pos : 0 < τ.1 := lt_of_le_of_ne τ.2.1 (Ne.symm hτ0)
          nlinarith [τ.2.2]
      linarith
    have hγV : ∀ τ : unitInterval, (γ (α τ)).includeData ∈ V := fun τ => hρ_sub (hα_ball τ)
    have hm₀V : (m_of s₀).stage.includeData ∈ V := by
      have heq := includeData_eq_of_path_map (m_of s₀).stage (γ s₀) (hm_eq s₀).1.symm (hm_eq s₀).2.symm
      rw [heq]; exact hρ_sub hs₀
    have hm₁V : (m_of s₁).stage.includeData ∈ V := by
      have heq := includeData_eq_of_path_map (m_of s₁).stage (γ s₁) (hm_eq s₁).1.symm (hm_eq s₁).2.symm
      rw [heq]; exact hρ_sub hs₁
    let vm₀ := mkVertexInTriv td (m_of s₀) hm₀V
    let vm₁ := mkVertexInTriv td (m_of s₁) hm₁V
    exact ⟨TripleSegmentData.ofLocal D hL₁ hL₂ hL'₂ hL'₁ a g td vm₀ vm₁ α hα_cont hα0 hα1 hγV
      (hm_eq s₀).1 (hm_eq s₀).2 (hm_eq s₁).1 (hm_eq s₁).2⟩
  obtain ⟨S⟩ := HoferLocal.Existence.PathConnected.Basic.proved rel htrans hlocal
  have hm0 : m_of 0 = gL.dL.glued := by simp [m_of]
  have hm1 : m_of 1 = gR.dR.glued := by
    have h10 : (1 : unitInterval) ≠ 0 := by
      intro h; have := congrArg Subtype.val h; norm_num at this
    simp [m_of, h10]
  have S' : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ 0 1 gL.dL.glued gR.dR.glued := by
    rw [← hm0, ← hm1]; exact S
  exact ⟨TripleSegmentData.toTripleGluingFamily gL gR S'⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end

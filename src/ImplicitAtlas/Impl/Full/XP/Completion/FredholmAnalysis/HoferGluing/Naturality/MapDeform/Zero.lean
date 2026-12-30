import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Zone
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.ModelChange.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.ModelledDatum

/-! # Pointwise goal, uniform closeness and the zero-dimensional case -/

noncomputable section
set_option maxHeartbeats 1000000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open scoped Manifold ContDiff Topology

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}


open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

variable {r : FloerEnd T} {R₁ R₂ : ℕ}

def Result (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂) (t₀ : unitInterval) : Prop :=
  ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U,
        ∃ (m₁s m₁t : FloerModelledDatum T p q k δ)
          (m₂s m₂t : FloerModelledDatum T q r k δ),
          m₁s.stage.path = (γ₁ s).path ∧ m₁s.stage.map = (γ₁ s).map ∧
          m₁t.stage.path = (γ₁ t).path ∧ m₁t.stage.map = (γ₁ t).map ∧
          m₂s.stage.path = (γ₂ s).path ∧ m₂s.stage.map = (γ₂ s).map ∧
          m₂t.stage.path = (γ₂ t).path ∧ m₂t.stage.map = (γ₂ t).map ∧
          FloerGluingPairConnected m₁s m₁t m₂s m₂t


theorem eventually_near {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R) γ)
    (t₀ : unitInterval) (B : Band T) :
    ∀ᶠ t in 𝓝 t₀, Near B (γ t₀).map (γ t).map := by
  letI := FloerStage.standard T p q k δ R
  letI := Open.tau T p q k δ
  have hc : Continuous (fun t => (γ t).view) := continuous_induced_dom.comp hγ
  exact ((hc.tendsto t₀).eventually (Open.unif (γ t₀) B.dom B.isOpen B.diag)).mono
    fun _ h => h true

theorem eventually_eq_map (hT : Subsingleton T.E) {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R) γ)
    (t₀ : unitInterval) : ∀ᶠ t in 𝓝 t₀, (γ t₀).map = (γ t).map := by
  let U := fun x : T.M => (extChartAt T.I x).source
  let B : Band T := ⟨⋃ x, U x ×ˢ U x, isOpen_iUnion fun x =>
      (isOpen_extChartAt_source _).prod (isOpen_extChartAt_source _),
    fun x => mem_iUnion.mpr ⟨x,mem_extChartAt_source _,mem_extChartAt_source _⟩⟩
  filter_upwards [eventually_near hγ t₀ B] with t ht
  have h : ∀ y : PlaneCoord, (γ t₀).map.outward true y = (γ t).map.outward true y := by
    intro y
    obtain ⟨x,hx⟩ := mem_iUnion.mp (ht y)
    exact (extChartAt T.I x).injOn hx.1 hx.2 (hT.elim _ _)
  have hu : (γ t₀).map.u = (γ t).map.u := by
    apply ContinuousMap.ext
    rintro ⟨a,s⟩
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact h ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![b,s])
  cases h₁ : (γ t₀).map
  cases h₂ : (γ t).map
  simp only [h₁,h₂] at hu
  subst hu
  rfl

theorem result_zero (hT : Subsingleton T.E) (hpre : FloerGluingPreglue)
    (hlin : FloerGluingLinear)
    {γ₁ : unitInterval → FloerStage T p q k δ R₁}
    {γ₂ : unitInterval → FloerStage T q r k δ R₂}
    (hγ₁ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R₁) γ₁)
    (hγ₂ : @Continuous unitInterval _ inferInstance (FloerStage.standard T q r k δ R₂) γ₂)
    (hp₁ : ∀ t, (γ₁ t).path = (γ₁ 0).path) (hp₂ : ∀ t, (γ₂ t).path = (γ₂ 0).path)
    (hm : (γ₁ 0).path.matches (γ₂ 0).path) (t₀ : unitInterval) :
    Result γ₁ γ₂ t₀ := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp
    ((eventually_eq_map hT hγ₁ t₀).and (eventually_eq_map hT hγ₂ t₀))
  obtain ⟨m₁,h₁,e₁⟩ := exists_modelledDatum (γ₁ t₀)
  obtain ⟨m₂,h₂,e₂⟩ := exists_modelledDatum (γ₂ t₀)
  have hmatch : m₁.stage.path.matches m₂.stage.path := by
    rw [h₁,h₂,hp₁ t₀,hp₂ t₀]
    exact hm
  refine ⟨U,ho,hu,fun s hs t ht => ⟨m₁,m₁,m₂,m₂,?_,e₁.trans (hU hs).1,
    ?_,e₁.trans (hU ht).1,?_,e₂.trans (hU hs).2,?_,e₂.trans (hU ht).2,
    ModelChange.proved hpre hlin m₁ m₁ m₂ m₂ hmatch rfl rfl rfl rfl⟩⟩
  · rw [h₁,hp₁ t₀,hp₁ s]
  · rw [h₁,hp₁ t₀,hp₁ t]
  · rw [h₂,hp₂ t₀,hp₂ s]
  · rw [h₂,hp₂ t₀,hp₂ t]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end

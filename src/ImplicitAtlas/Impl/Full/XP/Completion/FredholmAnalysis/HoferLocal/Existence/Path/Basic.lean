import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic

open ImplicitAtlas.Full.EL

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Path

private theorem modelAt {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ : ℝ} {R : ℕ} (a : FloerStage T p q k δ R) :
    ∃ m : FloerModelledDatum T p q k δ, m.stage.path = a.path ∧ m.stage.map = a.map := by
  obtain ⟨W, Y, _, _, _, _, _, _, _, ms, mt, _⟩ :=
    FloerDerivative.existence a.includeData.1
  obtain ⟨hW, hY, D, hD, hFred⟩ := FloerDerivative.onModels a.includeData.1 W Y ms mt
  let m : FloerModelledDatum T p q k δ := {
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
    fredholm := hFred }
  exact ⟨m, rfl, rfl⟩

theorem proved :
   (∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m₁ m₂ m₃ : FloerModelledDatum T p q k δ),
        FloerTransport m₁ m₂ → FloerTransport m₂ m₃ → Nonempty (FloerTransport m₁ m₃)) →
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
      (γ : unitInterval → FloerStage T p q k δ R),
      @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) γ →
      ∀ (m m' : FloerModelledDatum T p q k δ),
        m.stage.path = (γ 0).path → m.stage.map = (γ 0).map →
        m'.stage.path = (γ 1).path → m'.stage.map = (γ 1).map →
        Nonempty (FloerTransport m m') := by
  intro splice T p q k δ R γ hγ
  let rel (s t : unitInterval) : Prop :=
    ∀ (m m' : FloerModelledDatum T p q k δ),
      m.stage.path = (γ s).path → m.stage.map = (γ s).map →
      m'.stage.path = (γ t).path → m'.stage.map = (γ t).map →
      Nonempty (FloerTransport m m')
  have ht : ∀ s t u, rel s t → rel t u → rel s u := by
    intro s t u hst htu m m' hp hm hp' hm'
    obtain ⟨n, hn, hn'⟩ := modelAt (γ t)
    obtain ⟨f⟩ := hst m n hp hm hn hn'
    obtain ⟨g⟩ := htu n m' hn hn' hp' hm'
    exact splice T p q k δ m n m' f g
  exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic.proved rel ht (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathLocal.Basic.proved T p q k δ R γ hγ)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Path

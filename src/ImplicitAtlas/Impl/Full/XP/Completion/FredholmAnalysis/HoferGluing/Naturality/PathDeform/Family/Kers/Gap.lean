import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Compact
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff
variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

/-- A compactness criterion for the actual cross-pairing. Only a
sequential limit at a nonzero *fixed* vector needs to be analyzed. -/
theorem pair_gap (s₀ : unitInterval) (hs₀ : γ s₀ = γ 0)
    (hle : d ≤ F.minWeight) (hle' : d ≤ F'.minWeight)
    (B : ℝ → ℝ → ((Aux U.n × V.D.W) × (Aux U'.n × Z.D.W)) →
      ((Aux U.n × V.D.W) × (Aux U'.n × Z.D.W)) → ℝ)
    (hB : ∀ x₀ z₀, V.diag s₀ x₀ = 0 → Z.diag s₀ z₀ = 0 → ‖(x₀,z₀)‖ = 1 →
      ∀ (x y : ℕ → ((Aux U.n × V.D.W) × (Aux U'.n × Z.D.W))) (c L : ℕ → ℝ),
      Tendsto x atTop (𝓝 (x₀,z₀)) → Tendsto y atTop (𝓝 (x₀,z₀)) →
      (∀ n, 2 ≤ c n) → Tendsto (fun n => L n - c n) atTop atTop →
        ∀ᶠ n in atTop, 0 < B (c n) (L n) (x n) (y n)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℝ, ∀ᶠ s in 𝓝 s₀,
      ∀ c L : ℝ, 2 ≤ c → N ≤ L-c →
      ∀ x z, V.diag s x = 0 → Z.diag s z = 0 → ‖(x,z)‖ = 1 →
      ∀ y, ‖y - (x,z)‖ ≤ ε → 0 < B c L (x,z) y := by
  by_contra h
  let e : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ (s : unitInterval) (c L : ℝ), dist s s₀ < e n ∧ 2 ≤ c ∧ (n:ℝ) ≤ L-c ∧
      ∃ x z, V.diag s x = 0 ∧ Z.diag s z = 0 ∧ ‖(x,z)‖ = 1 ∧
      ∃ y, ‖y - (x,z)‖ ≤ e n ∧ B c L (x,z) y ≤ 0 := by
    by_contra hn
    push_neg at hn
    have hn' : 0 < e n := by unfold e; positivity
    refine h ⟨e n,hn',n,?_⟩
    filter_upwards [Metric.ball_mem_nhds s₀ hn'] with s hs
    exact fun c L => hn s c L hs
  choose s c L hs hc hL x z hx hz hn y hy hbad using hex
  have ht : Tendsto s atTop (𝓝 s₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun i => (hs i).le) he)
  obtain ⟨x₀,z₀,φ,hφ,hx₀,hz₀,hn₀,hxφ,hzφ⟩ := compact_pair V Z s₀ hs₀ hle hle' s ht x z hx hz hn
  have hpair := hxφ.prod_mk_nhds hzφ
  have herr : Tendsto (fun n => y n - (x n,z n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hy he)
  have hyφ : Tendsto (y ∘ φ) atTop (𝓝 (x₀,z₀)) := by
    have hh := (herr.comp hφ.tendsto_atTop).add hpair
    rw [zero_add] at hh
    exact hh.congr fun _ => sub_add_cancel _ _
  have hlong : Tendsto (fun n => L n - c n) atTop atTop :=
    tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
  obtain ⟨n,hn'⟩ := (hB x₀ z₀ hx₀ hz₀ hn₀ _ _ (c ∘ φ) (L ∘ φ) hpair hyφ
    (fun n => hc (φ n)) (hlong.comp hφ.tendsto_atTop)).exists
  exact (hbad (φ n)).not_lt hn'

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Approx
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

section CompactKernel

/-- Compactness here uses the *center* split only. In particular, there is
no assumption on the norm of inverses for a varying family of glued data. -/
theorem compact_kernel_subseq {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : unitInterval → (E →L[ℝ] Y)) (a : unitInterval) (ha : ContinuousAt A a)
    (hf : FiniteDimensional ℝ (operatorKernel (A a)))
    (hs : ∃ Q, SplitBy (A a) Q)
    (s : ℕ → unitInterval) (ht : Tendsto s atTop (𝓝 a))
    (x : ℕ → E) (hx : ∀ n, ‖x n‖ ≤ 1) (hk : ∀ n, A (s n) (x n) = 0) :
    ∃ (y : E) (φ : ℕ → ℕ), A a y = 0 ∧ StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) := by
  obtain ⟨Q,hQ⟩ := hs
  let P := project (A a) Q
  have hP (v : E) : A a (P v) = 0 := by
    change A a (v - Q (A a v)) = 0
    rw [map_sub,hQ,sub_self]
  let b : ℕ → operatorKernel (A a) := fun n => ⟨P (x n), hP _⟩
  haveI : FiniteDimensional ℝ (operatorKernel (A a)) := hf
  haveI : FirstCountableTopology (operatorKernel (A a)) := UniformSpace.firstCountableTopology _
  have hb (n : ℕ) : b n ∈ Metric.closedBall (0 : operatorKernel (A a)) ‖P‖ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (P.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx n))
  obtain ⟨y,_,φ,hφ,hy⟩ := (isCompact_closedBall (0 : operatorKernel (A a)) ‖P‖).tendsto_subseq hb
  refine ⟨y.1,φ,y.2,hφ,?_⟩
  have hzero : Tendsto (fun n => A a (x n)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n => ‖A a - A (s n)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self,norm_zero] using (tendsto_const_nhds (x := A a) |>.sub (ha.tendsto.comp ht)).norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hdiff)
    intro n
    have hh := ((A a - A (s n)).le_opNorm (x n)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hx n))
    rwa [ContinuousLinearMap.sub_apply,hk,sub_zero] at hh
  have hr := (Q.continuous.tendsto 0).comp (hzero.comp hφ.tendsto_atTop)
  rw [map_zero] at hr
  have hsum := (continuous_subtype_val.tendsto y |>.comp hy).add hr
  rw [add_zero] at hsum
  refine hsum.congr (fun n => ?_)
  change x (φ n) - Q (A a (x (φ n))) + Q (A a (x (φ n))) = x (φ n)
  exact sub_add_cancel _ _

end CompactKernel
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff

theorem center_finite (s : unitInterval) (hs : γ s = γ 0) (hle : d ≤ F.minWeight) :
    FiniteDimensional ℝ (operatorKernel (V.diag s)) := by
  obtain ⟨hA,_⟩ := center_surj F U γ V.D V.σ V.X V.A V.B s
    (hle.trans (F.minWeight_le _)) (by rw [hs]; exact V.path_ref)
    (by rw [hs]; exact V.map_ref) (V.path s) (V.map s)
    (fun y => by rw [V.matrix,hs]) V.op V.stab
  unfold LocalFrame.diag
  rw [hA]
  exact stabilized_finite V.D.op (V.B s).toLinearMap V.D.fredholm

variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

/-- A normalized sequence in the two moving broken kernels has a nonzero
subsequential limit in the fixed reference model, even if one kernel vanishes. -/
theorem compact_pair (s₀ : unitInterval) (hs₀ : γ s₀ = γ 0)
    (hle : d ≤ F.minWeight) (hle' : d ≤ F'.minWeight)
    (s : ℕ → unitInterval) (ht : Tendsto s atTop (𝓝 s₀))
    (x : ℕ → Aux U.n × V.D.W) (z : ℕ → Aux U'.n × Z.D.W)
    (hx : ∀ n, V.diag (s n) (x n) = 0) (hz : ∀ n, Z.diag (s n) (z n) = 0)
    (hn : ∀ n, ‖(x n,z n)‖ = 1) :
    ∃ x₀ z₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ V.diag s₀ x₀ = 0 ∧ Z.diag s₀ z₀ = 0 ∧
      ‖(x₀,z₀)‖ = 1 ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) ∧ Tendsto (z ∘ φ) atTop (𝓝 z₀) := by
  obtain ⟨x₀,φ,hx₀,hφ,hxφ⟩ := compact_kernel_subseq V.diag s₀ V.cont_diag.continuousAt
    (center_finite V s₀ hs₀ hle) (V.center s₀ hs₀ hle) s ht x
    (fun n => (le_max_left _ _).trans (hn n).le) hx
  obtain ⟨z₀,ψ,hz₀,hψ,hzψ⟩ := compact_kernel_subseq Z.diag s₀ Z.cont_diag.continuousAt
    (center_finite Z s₀ hs₀ hle') (Z.center s₀ hs₀ hle') (s ∘ φ) (ht.comp hφ.tendsto_atTop)
    (z ∘ φ) (fun n => (le_max_right _ _).trans (hn (φ n)).le) (fun n => hz (φ n))
  have hxψ := hxφ.comp hψ.tendsto_atTop
  refine ⟨x₀,z₀,φ ∘ ψ,hφ.comp hψ,hx₀,hz₀,?_,hxψ,hzψ⟩
  haveI : T2Space ℝ := t2Space_of_normed
  exact tendsto_nhds_unique (hxψ.prod_mk_nhds hzψ).norm
    ((tendsto_const_nhds (x := (1:ℝ))).congr (fun n => (hn (φ (ψ n))).symm))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.VectorCohomology.Count
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.VectorCohomology.Local
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic

/-!
The first Čech cohomology of a nodal stable curve with values in vector fields vanishing at the
special points is spanned by at most `3g - 3 + n - δ` cocycles: assemble the representatives of
the branches of the normalization.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

theorem nodal_h1_bound :
    ∀ (g' n' : ℕ), stableRange g' n' → ∀ (A : StableMarked g' n'),
    A.val.curve.numNodes ≤ 3 * g' + n' - 3 →
    ∀ (s : Fin (n' + 2 * A.val.curve.numNodes) → A.val.curve.N), Function.Injective s →
      Set.range s = (A.val.curve.ν ⁻¹' Set.range A.val.mark) ∪ A.val.curve.branchPoints →
      ∀ (ι : Type) [Finite ι] (U : ι → Set A.val.curve.N), (∀ i, IsOpen (U i)) →
        (∀ x, ∃ i, x ∈ U i) →
        let Cocycle : (ι → ι → A.val.curve.N → ℂ) → Prop := fun θ =>
          (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
              ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                θ i j ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
            (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
          (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
        ∃ κ : Fin (3 * g' + n' - 3 - A.val.curve.numNodes) → ι → ι → A.val.curve.N → ℂ,
          (∀ a, Cocycle (κ a)) ∧
          ∀ θ, Cocycle θ →
            ∃ (t : Fin (3 * g' + n' - 3 - A.val.curve.numNodes) → ℂ)
              (w : ι → A.val.curve.N → ℂ),
              (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
                ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                  w i ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
                (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
              ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x) := by
  intro g n hg A hδ s hs hr ι _ U hUo hUc Cocycle
  classical
  haveI : LocallyConnectedSpace A.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI : Finite (ConnectedComponents A.val.curve.N) :=
    ImplicitAtlas.Full.DM.Impl.ElementaryContraction.finite_connectedComponents _
  haveI : Fintype (ConnectedComponents A.val.curve.N) := Fintype.ofFinite _
  obtain ⟨hst, hsum⟩ := nodal_component_budget g n hg A hδ s hs hr
  have H := fun K => nodal_h1_on_component g n A s hs hr K (hst K) ι U hUo hUc
  choose κ hκ hκ0 hsolve using H
  set m : ConnectedComponents A.val.curve.N → ℕ := fun K =>
    3 * A.val.curve.componentGenus K + (specialOn A.val K).ncard - 3 with hm
  have e : (Σ K, Fin (m K)) ≃ Fin (3 * g + n - 3 - A.val.curve.numNodes) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact hsum)
  refine ⟨fun a => κ (e.symm a).1 (e.symm a).2, fun a => hκ _ _, fun θ hθ => ?_⟩
  choose t w hw hw0 heq using fun K => hsolve K θ hθ
  refine ⟨fun a => t (e.symm a).1 (e.symm a).2, fun i x => ∑ K, w K i x, fun i => ⟨?_, ?_⟩,
    fun i j x hx => ?_⟩
  · intro p hp
    choose h hh hev using fun K => (hw K i).1 p hp
    refine ⟨fun z => ∑ K, h K z, ?_, ?_⟩
    · exact Finset.analyticAt_sum _ fun K _ => hh K
    · filter_upwards [eventually_all.2 hev] with z hz
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun K _ => hz K
  · intro k hk
    exact Finset.sum_eq_zero fun K _ => (hw K i).2 k hk
  · have hwx : ∀ l, (∑ K, w K l x) = w (ConnectedComponents.mk x) l x := fun l =>
      Finset.sum_eq_single _ (fun K _ h => hw0 K l x h.symm) fun h => absurd (Finset.mem_univ _) h
    have hκx : (∑ a, t (e.symm a).1 (e.symm a).2 * κ (e.symm a).1 (e.symm a).2 i j x) =
        ∑ b, t (ConnectedComponents.mk x) b * κ (ConnectedComponents.mk x) b i j x := by
      rw [Equiv.sum_comp e.symm (fun p : Σ K, Fin (m K) => t p.1 p.2 * κ p.1 p.2 i j x),
        ← Finset.univ_sigma_univ, Finset.sum_sigma]
      refine Finset.sum_eq_single _ (fun K _ h => Finset.sum_eq_zero fun b _ => ?_)
        fun h => absurd (Finset.mem_univ _) h
      rw [hκ0 K b i j x h.symm, mul_zero]
    dsimp only
    rw [hκx, hwx, hwx]
    exact heq _ i j x hx rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

end

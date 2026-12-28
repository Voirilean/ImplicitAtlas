import ImplicitAtlas.Specs.Full.EL.FloerOperatorDifference

/-!
# Continuity at a point of the final topology, checked stage by stage

A "distance" `N x y` on an open set of the parameter fibre which satisfies the triangle inequality
and tends to zero along every stage tends to zero for the final topology.
-/

noncomputable section
open Set Filter Topology ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ENNReal

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

theorem tendsto_of_stages (U : Set (FloerParameterFiber T p q k δ))
    (hU : @IsOpen _ (FloerOperatorTopology T p q k δ) U)
    (N : U → U → ℝ≥0∞) (htri : ∀ x y z, N x z ≤ N x y + N y z)
    (hstage : ∀ (R : ℕ) (a : FloerStage T p q k δ R) (ha : a.includeData ∈ U) (ε : ℝ≥0∞), 0 < ε →
      ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a,
        ∀ hc : c.includeData ∈ U, N ⟨_, hc⟩ ⟨_, ha⟩ < ε)
    (x₁ : U) (ε : ℝ≥0∞) (hN : N x₁ x₁ < ε) :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    ∀ᶠ x in 𝓝 x₁, N x x₁ < ε := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  set S : Set (FloerParameterFiber T p q k δ) := {x | ∃ hx : x ∈ U, N ⟨x, hx⟩ x₁ < ε} with hS
  have hSo : IsOpen S := by
    refine (FloerStage.open_iff_late S 0).2 fun R _ => ?_
    letI := FloerStage.standard T p q k δ R
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    obtain ⟨haU, hlt⟩ := ha
    have hUR : ∀ᶠ c in 𝓝 a, c.includeData ∈ U :=
      (hU.preimage (FloerStage.continuous_includeData (T := T) (p := p) (q := q) (k := k)
        (δ := δ) (R := R))).mem_nhds haU
    have hgap : 0 < ε - N ⟨_, haU⟩ x₁ := tsub_pos_of_lt hlt
    filter_upwards [hUR, hstage R a haU _ hgap] with c hc hcN
    refine ⟨hc, lt_of_le_of_lt (htri _ ⟨_, haU⟩ _) ?_⟩
    have h1 := hcN hc
    have h2 : N ⟨_, haU⟩ x₁ ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
    calc N ⟨_, hc⟩ ⟨_, haU⟩ + N ⟨_, haU⟩ x₁
        < (ε - N ⟨_, haU⟩ x₁) + N ⟨_, haU⟩ x₁ := ENNReal.add_lt_add_right h2 h1
      _ = ε := tsub_add_cancel_of_le hlt.le
  have hx₁ : (x₁ : FloerParameterFiber T p q k δ) ∈ S := ⟨x₁.2, hN⟩
  have h1 : ∀ᶠ x : U in 𝓝 x₁, (x : FloerParameterFiber T p q k δ) ∈ S :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hSo.mem_nhds hx₁)
  filter_upwards [h1] with x hx
  exact hx.2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end

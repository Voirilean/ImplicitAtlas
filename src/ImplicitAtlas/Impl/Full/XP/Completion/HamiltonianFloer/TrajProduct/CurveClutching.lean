import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointGenus

set_option synthInstance.maxHeartbeats 200000

/-!
# Clutching of Genus-0 Nodal Curves (`CurveClutching`)

Glues two genus-0 marked curves `X : MarkedCurve 0 (2 + r_a)` and `Y : MarkedCurve 0 (2 + r_b)`
by identifying `X.mark 1` with `Y.mark 0` at a new separating node.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching

section SumHolomorphic

private theorem contMDiffAt_complex_iff' {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) (x : X) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x ↔ ContinuousAt f x ∧
      ContDiffAt ℂ ω (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [contMDiffAt_iff]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    ModelWithCorners.range_eq_univ, Set.range_id, contDiffWithinAt_univ, id_eq,
    Function.comp_apply]

theorem contMDiff_inl_complex {M M' : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace M'] [ChartedSpace ℂ M'] :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.inl : M → M ⊕ M') := fun x => by
  rw [contMDiffAt_complex_iff']
  refine ⟨continuous_inl.continuousAt, contDiffAt_id.congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
  show chartAt ℂ (Sum.inl x : M ⊕ M') (Sum.inl ((chartAt ℂ x).symm w)) = w
  rw [show chartAt ℂ (Sum.inl x : M ⊕ M') =
      (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inl from rfl,
    PartialHomeomorph.lift_openEmbedding_apply, (chartAt ℂ x).right_inv hw]

theorem contMDiff_inr_complex {M M' : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace M'] [ChartedSpace ℂ M'] :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.inr : M' → M ⊕ M') := fun x => by
  rw [contMDiffAt_complex_iff']
  refine ⟨continuous_inr.continuousAt, contDiffAt_id.congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
  show chartAt ℂ (Sum.inr x : M ⊕ M') (Sum.inr ((chartAt ℂ x).symm w)) = w
  rw [show chartAt ℂ (Sum.inr x : M ⊕ M') =
      (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inr from rfl,
    PartialHomeomorph.lift_openEmbedding_apply, (chartAt ℂ x).right_inv hw]

theorem contMDiff_sum_elim_complex {M M' P : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace M'] [ChartedSpace ℂ M'] [TopologicalSpace P] [ChartedSpace ℂ P]
    {f : M → P} {g : M' → P}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.elim f g) := by
  rintro (x | x)
  · have h := (contMDiffAt_complex_iff' f x).mp (hf x)
    rw [contMDiffAt_complex_iff']
    refine ⟨(hf.continuous.sum_elim hg.continuous).continuousAt, ?_⟩
    have e1 : chartAt ℂ (Sum.inl x : M ⊕ M') (Sum.inl x) = chartAt ℂ x x := by
      rw [show chartAt ℂ (Sum.inl x : M ⊕ M') =
        (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inl from rfl,
        PartialHomeomorph.lift_openEmbedding_apply]
    rw [e1]; exact h.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  · have h := (contMDiffAt_complex_iff' g x).mp (hg x)
    rw [contMDiffAt_complex_iff']
    refine ⟨(hf.continuous.sum_elim hg.continuous).continuousAt, ?_⟩
    have e1 : chartAt ℂ (Sum.inr x : M ⊕ M') (Sum.inr x) = chartAt ℂ x x := by
      rw [show chartAt ℂ (Sum.inr x : M ⊕ M') =
        (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inr from rfl,
        PartialHomeomorph.lift_openEmbedding_apply]
    rw [e1]; exact h.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

def sumDiffeo {M₁ M₂ N₁ N₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    [TopologicalSpace N₁] [ChartedSpace ℂ N₁] [TopologicalSpace N₂] [ChartedSpace ℂ N₂]
    (e₁ : M₁ ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N₁) (e₂ : M₂ ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N₂) :
    (M₁ ⊕ M₂) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (N₁ ⊕ N₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  contMDiff_toFun := contMDiff_sum_elim_complex (contMDiff_inl_complex.comp e₁.contMDiff)
    (contMDiff_inr_complex.comp e₂.contMDiff)
  contMDiff_invFun := contMDiff_sum_elim_complex (contMDiff_inl_complex.comp e₁.symm.contMDiff)
    (contMDiff_inr_complex.comp e₂.symm.contMDiff)

end SumHolomorphic

section ClutchNodal

variable {r_a r_b : ℕ} (X : MarkedCurve 0 (2 + r_a)) (Y : MarkedCurve 0 (2 + r_b))

def xMark1 : X.curve.N := (X.curve.ν_surjective (X.mark ⟨1, by omega⟩)).choose
def yMark0 : Y.curve.N := (Y.curve.ν_surjective (Y.mark ⟨0, by omega⟩)).choose

theorem ν_xMark1 : X.curve.ν (xMark1 X) = X.mark ⟨1, by omega⟩ :=
  (X.curve.ν_surjective (X.mark ⟨1, by omega⟩)).choose_spec

theorem ν_yMark0 : Y.curve.ν (yMark0 Y) = Y.mark ⟨0, by omega⟩ :=
  (Y.curve.ν_surjective (Y.mark ⟨0, by omega⟩)).choose_spec

theorem eq_xMark1_of_ν {a : X.curve.N} (h : X.curve.ν a = X.mark ⟨1, by omega⟩) :
    a = xMark1 X := by
  by_contra hne; exact X.legal.2 ⟨1, by omega⟩ ⟨a, xMark1 X, hne, h, ν_xMark1 X⟩

theorem eq_yMark0_of_ν {b : Y.curve.N} (h : Y.curve.ν b = Y.mark ⟨0, by omega⟩) :
    b = yMark0 Y := by
  by_contra hne; exact Y.legal.2 ⟨0, by omega⟩ ⟨b, yMark0 Y, hne, h, ν_yMark0 Y⟩

def clutchRel : (X.curve.N ⊕ Y.curve.N) → (X.curve.N ⊕ Y.curve.N) → Prop
  | Sum.inl a, Sum.inl a' => X.curve.ν a = X.curve.ν a'
  | Sum.inr b, Sum.inr b' => Y.curve.ν b = Y.curve.ν b'
  | Sum.inl a, Sum.inr b => X.curve.ν a = X.mark ⟨1, by omega⟩ ∧ Y.curve.ν b = Y.mark ⟨0, by omega⟩
  | Sum.inr b, Sum.inl a => Y.curve.ν b = Y.mark ⟨0, by omega⟩ ∧ X.curve.ν a = X.mark ⟨1, by omega⟩

def clutchSetoid : Setoid (X.curve.N ⊕ Y.curve.N) where
  r := clutchRel X Y
  iseqv :=
    ⟨fun p => by cases p <;> rfl,
     fun {p q} h => by
       cases p <;> cases q
       · exact h.symm
       · exact ⟨h.2, h.1⟩
       · exact ⟨h.2, h.1⟩
       · exact h.symm,
     fun {p q r} h1 h2 => by
       cases p <;> cases q <;> cases r
       · exact h1.trans h2
       · exact ⟨h1.trans h2.1, h2.2⟩
       · exact h1.1.trans h2.2.symm
       · exact ⟨h1.1, h2.symm.trans h1.2⟩
       · exact ⟨h1.1, h2.symm.trans h1.2⟩
       · exact h1.1.trans h2.2.symm
       · exact ⟨h1.trans h2.1, h2.2⟩
       · exact h1.trans h2⟩

abbrev ClutchC := Quotient (clutchSetoid X Y)

def clutchInl (c : X.curve.C) : ClutchC X Y :=
  Quotient.mk (clutchSetoid X Y) (Sum.inl (X.curve.ν_surjective c).choose)

def clutchInr (c : Y.curve.C) : ClutchC X Y :=
  Quotient.mk (clutchSetoid X Y) (Sum.inr (Y.curve.ν_surjective c).choose)

theorem clutchInl_ν (a : X.curve.N) :
    clutchInl X Y (X.curve.ν a) = Quotient.mk (clutchSetoid X Y) (Sum.inl a) :=
  Quotient.sound ((X.curve.ν_surjective (X.curve.ν a)).choose_spec)

theorem clutchInr_ν (b : Y.curve.N) :
    clutchInr X Y (Y.curve.ν b) = Quotient.mk (clutchSetoid X Y) (Sum.inr b) :=
  Quotient.sound ((Y.curve.ν_surjective (Y.curve.ν b)).choose_spec)

theorem clutchInl_injective : Function.Injective (clutchInl X Y) := by
  intro c₁ c₂ h
  obtain ⟨a₁, rfl⟩ := X.curve.ν_surjective c₁
  obtain ⟨a₂, rfl⟩ := X.curve.ν_surjective c₂
  rw [clutchInl_ν, clutchInl_ν] at h
  exact Quotient.exact h

theorem clutchInr_injective : Function.Injective (clutchInr X Y) := by
  intro c₁ c₂ h
  obtain ⟨b₁, rfl⟩ := Y.curve.ν_surjective c₁
  obtain ⟨b₂, rfl⟩ := Y.curve.ν_surjective c₂
  rw [clutchInr_ν, clutchInr_ν] at h
  exact Quotient.exact h

theorem clutchInl_eq_clutchInr_iff {c₁ : X.curve.C} {c₂ : Y.curve.C} :
    clutchInl X Y c₁ = clutchInr X Y c₂ ↔
      c₁ = X.mark ⟨1, by omega⟩ ∧ c₂ = Y.mark ⟨0, by omega⟩ := by
  obtain ⟨a, rfl⟩ := X.curve.ν_surjective c₁
  obtain ⟨b, rfl⟩ := Y.curve.ν_surjective c₂
  rw [clutchInl_ν, clutchInr_ν]; exact Quotient.eq (r := clutchSetoid X Y)

def clutchNode : ClutchC X Y := clutchInl X Y (X.mark ⟨1, by omega⟩)

theorem clutchNode_eq_inr : clutchNode X Y = clutchInr X Y (Y.mark ⟨0, by omega⟩) :=
  (clutchInl_eq_clutchInr_iff X Y).mpr ⟨rfl, rfl⟩

theorem continuous_clutchInl : Continuous (clutchInl X Y) := by
  rw [X.curve.isQuotientMap.continuous_iff]
  have h : clutchInl X Y ∘ X.curve.ν = Quotient.mk (clutchSetoid X Y) ∘ Sum.inl :=
    funext (clutchInl_ν X Y)
  rw [h]; exact continuous_quot_mk.comp continuous_inl

theorem continuous_clutchInr : Continuous (clutchInr X Y) := by
  rw [Y.curve.isQuotientMap.continuous_iff]
  have h : clutchInr X Y ∘ Y.curve.ν = Quotient.mk (clutchSetoid X Y) ∘ Sum.inr :=
    funext (clutchInr_ν X Y)
  rw [h]; exact continuous_quot_mk.comp continuous_inr

def clutchNodalCurve : NodalCurve where
  N := X.curve.N ⊕ Y.curve.N
  C := ClutchC X Y
  ν := Quotient.mk (clutchSetoid X Y)
  isQuotientMap := { eq_coinduced := rfl, surjective := Quotient.mk_surjective }
  fibre_le_two p q r hpq hpr := by
    have h1 : clutchRel X Y p q := Quotient.exact hpq
    have h2 : clutchRel X Y p r := Quotient.exact hpr
    rcases p with a | b <;> rcases q with a' | b' <;> rcases r with a'' | b''
    · rcases X.curve.fibre_le_two a a' a'' h1 h2 with h | h | h
      · exact Or.inl (congrArg Sum.inl h)
      · exact Or.inr (Or.inl (congrArg Sum.inl h))
      · exact Or.inr (Or.inr (congrArg Sum.inl h))
    · exact Or.inl (congrArg Sum.inl ((eq_xMark1_of_ν X h2.1).trans (eq_xMark1_of_ν X (h1.symm.trans h2.1)).symm))
    · exact Or.inr (Or.inl (congrArg Sum.inl ((eq_xMark1_of_ν X h1.1).trans (eq_xMark1_of_ν X (h2.symm.trans h1.1)).symm)))
    · exact Or.inr (Or.inr (congrArg Sum.inr ((eq_yMark0_of_ν Y h1.2).trans (eq_yMark0_of_ν Y h2.2).symm)))
    · exact Or.inr (Or.inr (congrArg Sum.inl ((eq_xMark1_of_ν X h1.2).trans (eq_xMark1_of_ν X h2.2).symm)))
    · exact Or.inr (Or.inl (congrArg Sum.inr ((eq_yMark0_of_ν Y h1.1).trans (eq_yMark0_of_ν Y (h2.symm.trans h1.1)).symm)))
    · exact Or.inl (congrArg Sum.inr ((eq_yMark0_of_ν Y h2.1).trans (eq_yMark0_of_ν Y (h1.symm.trans h2.1)).symm))
    · rcases Y.curve.fibre_le_two b b' b'' h1 h2 with h | h | h
      · exact Or.inl (congrArg Sum.inr h)
      · exact Or.inr (Or.inl (congrArg Sum.inr h))
      · exact Or.inr (Or.inr (congrArg Sum.inr h))
  nodes_finite := by
    have hsub : {c : ClutchC X Y | ∃ p q : X.curve.N ⊕ Y.curve.N,
        p ≠ q ∧ Quotient.mk (clutchSetoid X Y) p = c ∧ Quotient.mk (clutchSetoid X Y) q = c} ⊆
        (clutchInl X Y '' X.curve.nodes) ∪ (clutchInr X Y '' Y.curve.nodes) ∪ {clutchNode X Y} := by
      rintro c ⟨p, q, hne, rfl, hq⟩
      have hrel : clutchRel X Y p q := Quotient.exact hq.symm
      rcases p with a | b <;> rcases q with a' | b'
      · exact Or.inl (Or.inl ⟨X.curve.ν a, ⟨a, a', fun h => hne (congrArg Sum.inl h), rfl, hrel.symm⟩,
          clutchInl_ν X Y a⟩)
      · exact Or.inr (by rw [← clutchInl_ν X Y a, hrel.1]; rfl)
      · exact Or.inr (by rw [← clutchInr_ν X Y b, hrel.1, clutchNode_eq_inr]; rfl)
      · exact Or.inl (Or.inr ⟨Y.curve.ν b, ⟨b, b', fun h => hne (congrArg Sum.inr h), rfl, hrel.symm⟩,
          clutchInr_ν X Y b⟩)
    exact (((X.curve.nodes_finite.image _).union (Y.curve.nodes_finite.image _)).union
      (Set.finite_singleton _)).subset hsub
  connected := by
    haveI : Nonempty (ClutchC X Y) := ⟨clutchNode X Y⟩
    haveI := X.curve.connected
    haveI := Y.curve.connected
    rw [connectedSpace_iff_univ]
    have hA : IsConnected (Set.range (clutchInl X Y)) := isConnected_range (continuous_clutchInl X Y)
    have hB : IsConnected (Set.range (clutchInr X Y)) := isConnected_range (continuous_clutchInr X Y)
    have hcov : Set.range (clutchInl X Y) ∪ Set.range (clutchInr X Y) = Set.univ := by
      ext c; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨p, rfl⟩ := Quotient.exists_rep c
      rcases p with a | b
      · exact Or.inl ⟨X.curve.ν a, clutchInl_ν X Y a⟩
      · exact Or.inr ⟨Y.curve.ν b, clutchInr_ν X Y b⟩
    rw [← hcov]
    exact ⟨⟨clutchNode X Y, Or.inl ⟨X.mark ⟨1, by omega⟩, rfl⟩⟩,
      hA.isPreconnected.union' ⟨clutchNode X Y, ⟨X.mark ⟨1, by omega⟩, rfl⟩,
        ⟨Y.mark ⟨0, by omega⟩, (clutchNode_eq_inr X Y).symm⟩⟩ hB.isPreconnected⟩

theorem clutchNodes_eq :
    (clutchNodalCurve X Y).nodes =
      (clutchInl X Y '' X.curve.nodes) ∪ (clutchInr X Y '' Y.curve.nodes) ∪ {clutchNode X Y} := by
  ext c; constructor
  · rintro ⟨p, q, hne, rfl, hq⟩
    have hrel : clutchRel X Y p q := Quotient.exact hq.symm
    rcases p with a | b <;> rcases q with a' | b'
    · exact Or.inl (Or.inl ⟨X.curve.ν a, ⟨a, a', fun h => hne (congrArg Sum.inl h), rfl, hrel.symm⟩,
        clutchInl_ν X Y a⟩)
    · exact Or.inr (by show Quotient.mk (clutchSetoid X Y) (Sum.inl a) ∈ _; rw [← clutchInl_ν X Y a, hrel.1]; rfl)
    · exact Or.inr (by show Quotient.mk (clutchSetoid X Y) (Sum.inr b) ∈ _; rw [← clutchInr_ν X Y b, hrel.1, clutchNode_eq_inr]; rfl)
    · exact Or.inl (Or.inr ⟨Y.curve.ν b, ⟨b, b', fun h => hne (congrArg Sum.inr h), rfl, hrel.symm⟩,
        clutchInr_ν X Y b⟩)
  · rintro ((⟨x, ⟨a, a', hne, ha, ha'⟩, rfl⟩ | ⟨y, ⟨b, b', hne, hb, hb'⟩, rfl⟩) | rfl)
    · exact ⟨Sum.inl a, Sum.inl a', Sum.inl_injective.ne hne,
        (clutchInl_ν X Y a).symm.trans (congrArg _ ha),
        (clutchInl_ν X Y a').symm.trans (congrArg _ ha')⟩
    · exact ⟨Sum.inr b, Sum.inr b', Sum.inr_injective.ne hne,
        (clutchInr_ν X Y b).symm.trans (congrArg _ hb),
        (clutchInr_ν X Y b').symm.trans (congrArg _ hb')⟩
    · refine ⟨Sum.inl (xMark1 X), Sum.inr (yMark0 Y), Sum.inl_ne_inr, ?_, ?_⟩
      · exact (clutchInl_ν X Y _).symm.trans (congrArg _ (ν_xMark1 X))
      · exact (clutchInr_ν X Y _).symm.trans ((congrArg _ (ν_yMark0 Y)).trans (clutchNode_eq_inr X Y).symm)

theorem clutchNumNodes :
    (clutchNodalCurve X Y).numNodes = X.curve.numNodes + Y.curve.numNodes + 1 := by
  unfold NodalCurve.numNodes
  rw [clutchNodes_eq]
  have hAB : Disjoint (clutchInl X Y '' X.curve.nodes) (clutchInr X Y '' Y.curve.nodes) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, _, hxy⟩
    exact X.mark_not_mem_nodes ⟨1, by omega⟩ (((clutchInl_eq_clutchInr_iff X Y).mp hxy.symm).1 ▸ hx)
  have hAC : clutchNode X Y ∉ clutchInl X Y '' X.curve.nodes := by
    rintro ⟨x, hx, h⟩; exact X.mark_not_mem_nodes ⟨1, by omega⟩ (clutchInl_injective X Y h ▸ hx)
  have hBC : clutchNode X Y ∉ clutchInr X Y '' Y.curve.nodes := by
    rintro ⟨y, hy, h⟩; rw [clutchNode_eq_inr] at h
    exact Y.mark_not_mem_nodes ⟨0, by omega⟩ (clutchInr_injective X Y h ▸ hy)
  have hfinA : (clutchInl X Y '' X.curve.nodes).Finite := X.curve.nodes_finite.image (clutchInl X Y)
  have hfinB : (clutchInr X Y '' Y.curve.nodes).Finite := Y.curve.nodes_finite.image (clutchInr X Y)
  rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr (by rintro (h | h); exact hAC h; exact hBC h))
      (hfinA.union hfinB) (Set.finite_singleton _),
    Set.ncard_singleton, Set.ncard_union_eq hAB hfinA hfinB,
    Set.ncard_image_of_injective _ (clutchInl_injective X Y),
    Set.ncard_image_of_injective _ (clutchInr_injective X Y)]

end ClutchNodal

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
end

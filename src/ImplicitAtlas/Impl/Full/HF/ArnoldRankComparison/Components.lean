import ImplicitAtlas.Impl.Full.HF.ArnoldRankComparison.Construction

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct
namespace ImplicitAtlas.Full.HF
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (F : Flow H)

/-- A genuine finite decomposition of the closed symplectic manifold
into its connected components, with the restricted Hamiltonian,
symplectic form, actual flow and ordinary singular homology maps.
This is a construction obligation, not a free integer partition or
an assertion that one base point covers a disconnected manifold. -/
structure HF08ComponentRestrictionData where
  I : Type
  [indexFinite : Fintype I]
  piece : I → Type
  [topPiece : ∀ i, TopologicalSpace (piece i)]
  [chartPiece : ∀ i, ChartedSpace E (piece i)]
  [connectedPiece : ∀ i, ConnectedSpace (piece i)]
  component : ∀ i, GW.ClosedSymplectic E (piece i)
  basepoint : ∀ i, piece i
  decomposition : X ≃ₜ Σ i, piece i
  incl : ∀ i, C(piece i, X)
  incl_actual : ∀ i p, incl i p = decomposition.symm ⟨i,p⟩
  connected_actual : ∀ i, Set.range (incl i) = connectedComponent (incl i (basepoint i))
  incl_smooth : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (incl i)
  symp_actual : ∀ i p (u v : TangentSpace 𝓘(ℝ,E) p),
    (component i).symp.omega p u v = M.symp.omega (incl i p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (incl i) p u)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (incl i) p v)
  ham : ∀ i, Hamiltonian (component i)
  ham_actual : ∀ i p t, (ham i).value p t = H.value (incl i p) t
  flow : ∀ i, Flow (ham i)
  flow_actual : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ p,
    incl i ((flow i).evolution t p) = F.evolution t (incl i p)
  regular : ∀ i, Regular (flow i)
  fixed : ↥(fixedSet F) ≃ Σ i, ↥(fixedSet (flow i))
  fixed_actual : ∀ y, incl (fixed y).1 (fixed y).2.val = y.val
  homology : ∀ k : ℕ, ∃ e : ((i : I) → ↥(VFC.HQ k (piece i))) ≃ₗ[ℚ] ↥(VFC.HQ k X),
    ∀ i (z : VFC.HQ k (piece i)), e (Pi.single i z) = VFC.push k (incl i) z

attribute [local instance] HF08ComponentRestrictionData.indexFinite
  HF08ComponentRestrictionData.topPiece HF08ComponentRestrictionData.chartPiece
  HF08ComponentRestrictionData.connectedPiece

variable (K : HF08ComponentRestrictionData M H F)

/-- The restricted one-period flow carries the actual associated loop
by the component inclusion. In particular a contractible component
periodic orbit is genuinely contractible in the original manifold. -/
theorem hf08_component_flowLoop (i : K.I) (p : K.piece i) (z : LoopCircle) :
    K.incl i (flowLoop (K.flow i) p z) = flowLoop F (K.incl i p) z := by
  unfold flowLoop
  have h := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property
  have hi : (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).val ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨h.1, by simpa using le_of_lt h.2⟩
  exact K.flow_actual i _ hi p

theorem hf08_component_fixed_incl (i : K.I) (p : ↥(fixedSet (K.flow i))) :
    K.incl i p.val ∈ fixedSet F := by
  obtain ⟨hp,u,hu⟩ := p.property
  refine ⟨?_,⟨(K.incl i).comp u, ?_⟩⟩
  · have h := K.flow_actual i 1 (by simp) p.val
    change (K.flow i).evolution 1 p.val = p.val at hp
    rw [hp] at h
    exact h.symm
  · intro z
    change K.incl i (u (boundaryPoint z)) = flowLoop F (K.incl i p.val) z
    rw [hu]
    exact hf08_component_flowLoop M H F K i p.val z

theorem hf08_component_fixed_inverse (i : K.I) (p : ↥(fixedSet (K.flow i))) :
    (K.fixed.symm ⟨i,p⟩).val = K.incl i p.val := by
  have he := K.fixed_actual (K.fixed.symm ⟨i,p⟩)
  rw [K.fixed.apply_symm_apply] at he
  exact he.symm

theorem hf08_component_betti_add
    (hfin : ∀ i k, FiniteDimensional ℚ (VFC.HQ k (K.piece i))) :
    HF08BettiSum E X = ∑ i : K.I, HF08BettiSum E (K.piece i) := by
  unfold HF08BettiSum
  calc
    (∑ k ∈ Finset.range (Module.finrank ℝ E + 1), Module.finrank ℚ (VFC.HQ k X)) =
      ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), ∑ i : K.I,
        Module.finrank ℚ (VFC.HQ k (K.piece i)) := by
      apply Finset.sum_congr rfl
      intro k _
      letI : ∀ i, FiniteDimensional ℚ (VFC.HQ k (K.piece i)) := fun i => hfin i k
      obtain ⟨e,_⟩ := K.homology k
      have he := e.finrank_eq
      rw [Module.finrank_pi_fintype] at he
      exact he.symm
    _ = ∑ i : K.I, ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
        Module.finrank ℚ (VFC.HQ k (K.piece i)) := Finset.sum_comm

theorem hf08_component_fixed_add (hr : Regular F) :
    (fixedSet F).ncard = ∑ i : K.I, (fixedSet (K.flow i)).ncard := by
  letI : Fintype ↥(fixedSet F) := (contractibleFixed_finite F hr).fintype
  letI : ∀ i, Fintype ↥(fixedSet (K.flow i)) := fun i =>
    (contractibleFixed_finite (K.flow i) (K.regular i)).fintype
  change Nat.card ↥(fixedSet F) = ∑ i : K.I, Nat.card ↥(fixedSet (K.flow i))
  rw [Nat.card_congr K.fixed, Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card]

/-- Add the actual connected component inequalities using the actual
homology maps and the actual bijection of contractible fixed points. -/
theorem hf08_component_arnold (hr : Regular F)
    (construction : ∀ i, HF08ConnectedArnoldConstruction (K.component i) (K.ham i)) :
    HF08ArnoldConclusion F ∧ HF08BettiFinite M := by
  have h : ∀ i, HF08ArnoldConclusion (K.flow i) ∧ HF08BettiFinite (K.component i) :=
    fun i => hf08_connected_arnold (K.component i) (K.ham i) (construction i) (K.flow i) (K.regular i)
  have hfin : ∀ i k, FiniteDimensional ℚ (VFC.HQ k (K.piece i)) := fun i k => (h i).2.1 k
  refine ⟨hf08_arnold_of_contractible_bound F hr ?_, ?_⟩
  · rw [hf08_component_betti_add M H F K hfin, hf08_component_fixed_add M H F K hr]
    exact Finset.sum_le_sum (fun i _ => (h i).1.2.1)
  · constructor
    · intro k
      letI : ∀ i, FiniteDimensional ℚ (VFC.HQ k (K.piece i)) := fun i => hfin i k
      obtain ⟨e,_⟩ := K.homology k
      exact FiniteDimensional.of_surjective e.toLinearMap e.surjective
    · intro k hk
      obtain ⟨e,_⟩ := K.homology k
      exact ⟨fun u v => e.symm.injective (funext fun i => ((h i).2.2 k hk).elim _ _)⟩

/-- Geometric construction statement for arbitrary closed M. Each
actual component is supplied with its own connected Floer construction,
including its own sphere group and capped orbits; not a single chosen x
on all of X. The required actual Arnold conclusion follows below. -/
def HF08ArnoldConstruction : Prop :=
  ∀ (H : Hamiltonian M) (F : Flow H), Regular F →
    ∃ K : HF08ComponentRestrictionData M H F,
      ∀ i, HF08ConnectedArnoldConstruction (K.component i) (K.ham i)

theorem hf08_arnold_of_construction (h : HF08ArnoldConstruction M)
    (hr : Regular F) : HF08ArnoldConclusion F ∧ HF08BettiFinite M := by
  obtain ⟨K,hK⟩ := h H F hr
  exact hf08_component_arnold M H F K hr hK

end ImplicitAtlas.Full.HF
end

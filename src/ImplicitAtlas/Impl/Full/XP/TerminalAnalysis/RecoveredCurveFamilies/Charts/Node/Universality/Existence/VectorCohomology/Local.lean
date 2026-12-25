import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.VectorCohomology.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic
import Mathlib

/-!
# Čech representatives on one component of the normalization

Forster §§12, 15–17.  The preimage `E` of a component `K` of the normalization is clopen, so it is
a compact connected Riemann surface.  The smooth statement `vector_h1_bound`, applied on `E` with
the special points of `K`, gives `3 g_K + n_K - 3` representatives; extending them and the
coboundaries by zero outside `E` gives holomorphic cocycles on the whole normalization.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

/-- `f` is a holomorphic vector field germ at `p`, written with the chart change factor. -/
private def HolAt (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (f : X → ℂ) (p : X) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
    ∀ᶠ z in 𝓝 (chartAt ℂ p p), f ((chartAt ℂ p).symm z) = h z * chartFactor X p z

/-- Charts and chart change factors of an open submanifold agree with the ambient ones. -/
private lemma chart_restrict {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (W : TopologicalSpace.Opens N) (p : W) :
    chartAt ℂ p p = chartAt ℂ p.val p.val ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p),
        ((chartAt ℂ p).symm z).val = (chartAt ℂ p.val).symm z ∧
          chartFactor W p z = chartFactor N p.val z := by
  refine ⟨rfl, ?_⟩
  have hW : Nonempty W := ⟨p⟩
  have hsymm : EqOn (chartAt ℂ p.val).symm (Subtype.val ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p).target :=
    (chartAt ℂ p.val).subtypeRestr_symm_eqOn hW
  have ht : (chartAt ℂ p).target ∈ 𝓝 (chartAt ℂ p p) :=
    (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)
  filter_upwards [ht] with z hz
  have h1 : ((chartAt ℂ p).symm z).val = (chartAt ℂ p.val).symm z := (hsymm hz).symm
  refine ⟨h1, ?_⟩
  unfold chartFactor
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds hz] with w hw
  have h2 : ((chartAt ℂ p).symm w).val = (chartAt ℂ p.val).symm w := (hsymm hw).symm
  rw [← h1, ← h2]
  rfl

private lemma holAt_restrict {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (W : TopologicalSpace.Opens N) (f : N → ℂ) (p : W) (h : HolAt N f p.val) :
    HolAt W (fun x => f x.val) p := by
  obtain ⟨u, hu, hev⟩ := h
  obtain ⟨hc, hr⟩ := chart_restrict W p
  refine ⟨u, hc ▸ hu, ?_⟩
  rw [← hc] at hev
  filter_upwards [hev, hr] with z hz ⟨h1, h2⟩
  rw [h1, h2]
  exact hz

open Classical in
private def ext0 {N : Type} [TopologicalSpace N] (W : TopologicalSpace.Opens N) (f : W → ℂ) :
    N → ℂ := fun x => if h : x ∈ W then f ⟨x, h⟩ else 0

private lemma ext0_mem {N : Type} [TopologicalSpace N] {W : TopologicalSpace.Opens N} (f : W → ℂ)
    {x : N} (h : x ∈ W) : ext0 W f x = f ⟨x, h⟩ := by
  classical
  exact dif_pos h

private lemma ext0_notMem {N : Type} [TopologicalSpace N] {W : TopologicalSpace.Opens N}
    (f : W → ℂ) {x : N} (h : x ∉ W) : ext0 W f x = 0 := by
  classical
  exact dif_neg h

private lemma holAt_ext0 {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (W : TopologicalSpace.Opens N) (hW : IsClosed (W : Set N)) (f : W → ℂ) (x : N)
    (h : ∀ hx : x ∈ W, HolAt W f ⟨x, hx⟩) : HolAt N (ext0 W f) x := by
  by_cases hx : x ∈ W
  · obtain ⟨u, hu, hev⟩ := h hx
    obtain ⟨hc, hr⟩ := chart_restrict W ⟨x, hx⟩
    refine ⟨u, hc ▸ hu, ?_⟩
    rw [← hc]
    filter_upwards [hev, hr] with z hz ⟨h1, h2⟩
    have h1' : ((chartAt ℂ (⟨x, hx⟩ : W)).symm z).val = (chartAt ℂ x).symm z := h1
    have h2' : chartFactor W ⟨x, hx⟩ z = chartFactor N x z := h2
    have h3 : ext0 W f ((chartAt ℂ x).symm z) = f ((chartAt ℂ (⟨x, hx⟩ : W)).symm z) := by
      rw [← h1']
      exact ext0_mem f ((chartAt ℂ (⟨x, hx⟩ : W)).symm z).2
    rw [h3, ← h2']
    exact hz
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    have hsymm : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
      (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    have hmem : (W : Set N)ᶜ ∈ 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)) := by
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact hW.isOpen_compl.mem_nhds hx
    filter_upwards [hsymm.preimage_mem_nhds hmem] with z hz
    rw [ext0_notMem f hz, zero_mul]

theorem nodal_h1_on_component :
    ∀ (g n : ℕ) (A : StableMarked g n)
      (s : Fin (n+2*A.val.curve.numNodes) → A.val.curve.N),
      Function.Injective s →
      Set.range s = (A.val.curve.ν ⁻¹' Set.range A.val.mark) ∪ A.val.curve.branchPoints →
      ∀ (K : ConnectedComponents A.val.curve.N),
        stableRange (A.val.curve.componentGenus K) (specialOn A.val K).ncard →
      ∀ (ι : Type) [Finite ι] (U : ι → Set A.val.curve.N), (∀ i, IsOpen (U i)) →
        (∀ x, ∃ i, x ∈ U i) →
      let m := 3*A.val.curve.componentGenus K+(specialOn A.val K).ncard-3
      let Cocycle : (ι → ι → A.val.curve.N → ℂ) → Prop := fun θ =>
          (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
              ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                θ i j ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
            (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
          (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
        ∃ κ : Fin m → ι → ι → A.val.curve.N → ℂ,
          (∀ a, Cocycle (κ a)) ∧
          (∀ a i j x, ConnectedComponents.mk x ≠ K → κ a i j x = 0) ∧
          ∀ θ, Cocycle θ →
            ∃ (t : Fin m → ℂ) (w : ι → A.val.curve.N → ℂ),
              (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
                ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                  w i ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
                (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
              (∀ i x, ConnectedComponents.mk x ≠ K → w i x = 0) ∧
              ∀ i j, ∀ x ∈ U i ∩ U j, ConnectedComponents.mk x = K →
                θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x) := by
  intro g n A s _ hs K hst ι _ U hU hUc m Cocycle
  classical
  have : LocallyConnectedSpace A.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ A.val.curve.N
  obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe K
  set E : Set A.val.curve.N := ConnectedComponents.mk ⁻¹' {K} with hE
  have hEc : E = connectedComponent x₀ := by
    ext y
    show ConnectedComponents.mk y = K ↔ y ∈ connectedComponent x₀
    rw [← hx₀]
    exact ConnectedComponents.coe_eq_coe'
  have hEopen : IsOpen E := hEc ▸ isOpen_connectedComponent
  have hEclosed : IsClosed E := hEc ▸ isClosed_connectedComponent
  let W : TopologicalSpace.Opens A.val.curve.N := ⟨E, hEopen⟩
  have hmemW : ∀ x, x ∈ W ↔ ConnectedComponents.mk x = K := fun x => Iff.rfl
  have : CompactSpace W := isCompact_iff_compactSpace.1 hEclosed.isCompact
  have : ConnectedSpace W := by
    refine isConnected_iff_connectedSpace.1 ?_
    show IsConnected E
    rw [hEc]
    exact isConnected_connectedComponent
  have hgen : Module.finrank ℂ (diffSpace W 1 0) = A.val.curve.componentGenus K := by
    have h := (ImplicitAtlas.Full.DM.Impl.Deformation.holDiff_finrank W).2
    have h' : A.val.curve.componentGenus K = Module.finrank ℚ (VFC.HQ 1 W) / 2 := rfl
    omega
  -- the special points of the component
  have hfin : (specialOn A.val K).Finite := by
    refine (finite_range s).subset fun x hx => ?_
    rw [hs]
    rcases hx.2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have : Finite (specialOn A.val K) := hfin.to_subtype
  have e : specialOn A.val K ≃ Fin (specialOn A.val K).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let s' : Fin (specialOn A.val K).ncard → W := fun a => ⟨(e.symm a).val, (e.symm a).2.1⟩
  have hs' : Function.Injective s' := fun a b h =>
    e.symm.injective (Subtype.ext (congrArg (fun y : W => y.val) h))
  have hs'range : ∀ a, ∃ k, s k = (s' a).val := by
    intro a
    have : (s' a).val ∈ range s := by
      rw [hs]
      rcases (e.symm a).2.2 with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact this
  have hs'surj : ∀ k, s k ∈ E → ∃ a, (s' a).val = s k := by
    intro k hk
    have hsp : s k ∈ specialOn A.val K := by
      refine ⟨hk, ?_⟩
      have : s k ∈ (A.val.curve.ν ⁻¹' range A.val.mark) ∪ A.val.curve.branchPoints :=
        hs ▸ mem_range_self k
      rcases this with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact ⟨e ⟨s k, hsp⟩, by simp [s']⟩
  let U' : ι → Set W := fun i => Subtype.val ⁻¹' U i
  obtain ⟨κ', hκ', hspan⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.vector_h1_bound
      W (A.val.curve.componentGenus K) (specialOn A.val K).ncard hst hgen s' hs' ι U'
      (fun i => (hU i).preimage continuous_subtype_val)
      (fun x => hUc x.val)
  -- extension by zero of a holomorphic field on the component
  have hext : ∀ (V : Set A.val.curve.N) (f : W → ℂ),
      (∀ p ∈ (Subtype.val ⁻¹' V : Set W), HolAt W f p) →
      (∀ a, s' a ∈ (Subtype.val ⁻¹' V : Set W) → f (s' a) = 0) →
      (∀ p ∈ V, HolAt A.val.curve.N (ext0 W f) p) ∧ (∀ k, s k ∈ V → ext0 W f (s k) = 0) := by
    intro V f hf hv
    refine ⟨fun p hp => holAt_ext0 W hEclosed f p fun hx => hf ⟨p, hx⟩ hp, fun k hk => ?_⟩
    by_cases h : s k ∈ W
    · obtain ⟨a, ha⟩ := hs'surj k h
      have hsa : s' a = ⟨s k, h⟩ := Subtype.ext ha
      rw [ext0_mem f h, ← hsa]
      exact hv a (show (s' a).val ∈ V from ha ▸ hk)
    · exact ext0_notMem f h
  refine ⟨fun a i j => ext0 W (κ' a i j), fun a => ⟨fun i j => ?_, fun i j k x hx => ?_⟩,
    fun a i j x hx => ext0_notMem _ hx, fun θ hθ => ?_⟩
  · exact hext (U i ∩ U j) (κ' a i j) ((hκ' a).1 i j).1 ((hκ' a).1 i j).2
  · by_cases h : x ∈ W
    · simp only [ext0_mem _ h]
      exact (hκ' a).2 i j k ⟨x, h⟩ hx
    · simp only [ext0_notMem _ h, add_zero]
  · have hθ' : ∀ i j, (∀ p ∈ U' i ∩ U' j, HolAt W (fun x => θ i j x.val) p) ∧
        (∀ a, s' a ∈ U' i ∩ U' j → θ i j (s' a).val = 0) := by
      intro i j
      refine ⟨fun p hp => holAt_restrict W (θ i j) p ((hθ.1 i j).1 p.val hp), fun a ha => ?_⟩
      obtain ⟨k, hk⟩ := hs'range a
      rw [← hk]
      refine (hθ.1 i j).2 k ?_
      rw [hk]
      exact ha
    obtain ⟨t, w', hw', heq⟩ := hspan (fun i j x => θ i j x.val)
      ⟨hθ', fun i j k x hx => hθ.2 i j k x.val hx⟩
    refine ⟨t, fun i => ext0 W (w' i), fun i => hext (U i) (w' i) (hw' i).1 (hw' i).2,
      fun i x hx => ext0_notMem _ hx, fun i j x hx hxK => ?_⟩
    have h : x ∈ W := hxK
    simp only [ext0_mem _ h]
    exact heq i j ⟨x, h⟩ hx

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

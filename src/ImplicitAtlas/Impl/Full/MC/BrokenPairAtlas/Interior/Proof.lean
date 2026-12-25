import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Interior.Basic
import ImplicitAtlas.Specs.Full.MC.WehrheimStatements

/-! Interior charts of the zero-parameter broken line space in index difference two. -/

noncomputable section
open scoped Manifold ContDiff Topology NNReal
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Interior

open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f), IsMorseSmale F →
      ∀ (Λ : Type) (p q : X × Λ), trajectoryDimension E f 0 p.1 q.1 = 1 →
      ∀ x : MorseSpace J f 0 Λ p q, x.pieces = 1 →
      ∃ c : CornersChart (MorseSpace J f 0 Λ p q) 1, x ∈ c.e.source ∧
        ∀ y ∈ c.e.source, c.breaks y + 1 = y.pieces ∧ c.depth y = c.breaks y + y.faceDepth := by
  intro E _ _ X _ _ M J f F hMS Λ p q hdim x hx
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : SecondCountableTopology X := secondCountable_charted E X
  have hf : IsMorse E f := hMS.1
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hf.1
  have hex := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
  obtain ⟨_, huniq, hdesc, hfixed⟩ := hex.1 J f hfs
  have hfin : (criticalLocus E f).Finite := hex.2.1 f hf
  have hcrit : ∀ z : X, z ∈ criticalLocus E f ↔ MC.gradient J f z = 0 := fun z =>
    ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.mem_criticalLocus_iff M J f hfs z
  have hfix : ∀ z ∈ criticalLocus E f, ∀ t, F.act t z = z := fun z hz => (hfixed F z).1 hz
  have hfixd : ∀ z ∈ criticalLocus E f, ∀ t, dflow F t z = z := fun z hz t => hfix z hz (-t)
  have hind : morseIndex E f p.1 = morseIndex E f q.1 + 2 := by
    unfold trajectoryDimension at hdim
    omega
  have hpq : p.1 ≠ q.1 := fun h => by
    rw [h] at hind
    omega
  obtain ⟨σ, rfl⟩ : ∃ σ : StableTrajectories J f 0 Λ p q, Quotient.mk _ σ = x :=
    Quotient.inductionOn x fun a => ⟨a, rfl⟩
  change σ.1.k = 1 at hx
  have hpc : p.1 ∈ criticalLocus E f :=
    (congrArg Prod.fst σ.2.2.1 : σ.1.crit ⟨0, Nat.succ_pos _⟩ = p.1) ▸ σ.1.critLocus _
  have hqc : q.1 ∈ criticalLocus E f :=
    (congrArg Prod.fst σ.2.2.2 : σ.1.crit (Fin.last σ.1.k) = q.1) ▸ σ.1.critLocus _
  -- an orbit joining `p` to `q` has no rest point
  have hncr : ∀ z : X, Tendsto (fun t => dflow F t z) atBot (𝓝 p.1) →
      Tendsto (fun t => dflow F t z) atTop (𝓝 q.1) → z ∉ criticalLocus E f := by
    intro z h1 h2 hz
    have e : (fun t => dflow F t z) = fun _ => z := funext (hfixd z hz)
    rw [e] at h1 h2
    have e1 : z = p.1 := tendsto_nhds_unique tendsto_const_nhds h1
    have e2 : z = q.1 := tendsto_nhds_unique tendsto_const_nhds h2
    exact hpq (e1.symm.trans e2)
  -- trajectories with one piece
  have hone : ∀ τ : StableTrajectories J f 0 Λ p q, τ.1.k = 1 → ∀ i : Fin τ.1.k,
      (∀ j, τ.1.crit j = p.1 ∨ τ.1.crit j = q.1) ∧ (∀ t, τ.1.u i t ∉ criticalLocus E f) ∧
        Tendsto (τ.1.u i) atBot (𝓝 p.1) ∧ Tendsto (τ.1.u i) atTop (𝓝 q.1) := by
    intro τ hk i
    have h0 : τ.1.crit ⟨0, Nat.succ_pos _⟩ = p.1 := congrArg Prod.fst τ.2.2.1
    have h1 : τ.1.crit (Fin.last τ.1.k) = q.1 := congrArg Prod.fst τ.2.2.2
    have hiv : i.val = 0 := by have := i.isLt; omega
    have hcs : i.castSucc = ⟨0, Nat.succ_pos _⟩ := Fin.ext hiv
    have hsu : i.succ = Fin.last τ.1.k := Fin.ext (by
      show i.val + 1 = τ.1.k
      omega)
    have hb : Tendsto (τ.1.u i) atBot (𝓝 p.1) := by
      have := (τ.1.ends i).1
      rwa [hcs, h0] at this
    have ht : Tendsto (τ.1.u i) atTop (𝓝 q.1) := by
      have := (τ.1.ends i).2
      rwa [hsu, h1] at this
    refine ⟨fun j => ?_, fun t hc => ?_, hb, ht⟩
    · have hj := j.isLt
      rcases Nat.eq_zero_or_pos j.val with e | e
      · have ej : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext e
        exact Or.inl (ej ▸ h0)
      · have ej : j = Fin.last τ.1.k := Fin.ext (by
          show j.val = τ.1.k
          omega)
        exact Or.inr (ej ▸ h1)
    · have e : τ.1.u i = fun _ => τ.1.u i t := by
        funext s
        rw [descent_shift F hdesc huniq (τ.1.u i) (τ.1.flow i) s t]
        exact hfixd _ hc _
      rw [e] at hb ht
      have e1 : τ.1.u i t = p.1 := tendsto_nhds_unique tendsto_const_nhds hb
      have e2 : τ.1.u i t = q.1 := tendsto_nhds_unique tendsto_const_nhds ht
      exact hpq (e1.symm.trans e2)
  set i0 : Fin σ.1.k := ⟨0, σ.1.positive⟩ with hi0d
  have H0 := hone σ hx i0
  set x0 : X := σ.1.u i0 0 with hx0d
  have hx0nc : x0 ∉ criticalLocus E f := H0.2.1 0
  have hu0 : ∀ t, σ.1.u i0 t = dflow F t x0 := fun t => by
    have := descent_shift F hdesc huniq (σ.1.u i0) (σ.1.flow i0) t 0
    rwa [sub_zero] at this
  -- the two invariant manifolds in terms of the descending flow
  have hst : ∀ z : X, Tendsto (fun t => dflow F t z) atBot (𝓝 p.1) ↔ z ∈ stable F p.1 := by
    intro z
    constructor
    · intro h
      have h' := h.comp (tendsto_neg_atTop_atBot (β := ℝ))
      refine h'.congr fun t => ?_
      show F.act (- -t) z = F.act t z
      rw [neg_neg]
    · intro h
      exact h.comp (tendsto_neg_atBot_atTop (β := ℝ))
  have hun : ∀ z : X, Tendsto (fun t => dflow F t z) atTop (𝓝 q.1) ↔ z ∈ unstable F q.1 := by
    intro z
    constructor
    · intro h
      have h' := h.comp (tendsto_neg_atBot_atTop (β := ℝ))
      refine h'.congr fun t => ?_
      show F.act (- -t) z = F.act t z
      rw [neg_neg]
    · intro h
      exact h.comp (tendsto_neg_atTop_atBot (β := ℝ))
  have hx0s : x0 ∈ stable F p.1 := (hst _).1 (H0.2.2.1.congr hu0)
  have hx0u : x0 ∈ unstable F q.1 := (hun _).1 (H0.2.2.2.congr hu0)
  -- the chart of the level slice
  have hslice := ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.proved E X M J f F hMS p.1 hpc
    q.1 hqc x0 hx0s hx0u hx0nc
  have hd1 : morseIndex E f p.1 - morseIndex E f q.1 - 1 = 1 := by omega
  rw [hd1] at hslice
  obtain ⟨_, e, he⟩ := hslice
  have hzb : ∀ z : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0},
      Tendsto (fun t => dflow F t z.1) atBot (𝓝 p.1) := fun z => (hst _).2 z.2.1
  have hzt : ∀ z : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0},
      Tendsto (fun t => dflow F t z.1) atTop (𝓝 q.1) := fun z => (hun _).2 z.2.2.1
  have hznc : ∀ z : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0},
      z.1 ∉ criticalLocus E f := fun z => hncr _ (hzb z) (hzt z)
  -- the trajectory through a point of the slice
  have H1 := hone σ hx
  let τ : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0} →
      MorseTrajectory J f 0 Λ := fun z =>
    { σ.1 with
      u := fun _ s => dflow F s z.1
      flow := fun _ => dflow_descent F hdesc z.1
      ends := fun i => by
        have hlt : i.val < σ.1.k := i.isLt
        have hiv : i.val = 0 := by omega
        have h0 : σ.1.crit i.castSucc = p.1 := by
          have hcs : i.castSucc = ⟨0, Nat.succ_pos _⟩ := Fin.ext hiv
          rw [hcs]
          exact congrArg Prod.fst σ.2.2.1
        have h1 : σ.1.crit i.succ = q.1 := by
          have hsu : i.succ = Fin.last σ.1.k := Fin.ext (by
            show i.val + 1 = σ.1.k
            omega)
          rw [hsu]
          exact congrArg Prod.fst σ.2.2.2
        show lineEnds (fun s => dflow F s z.1) (σ.1.crit i.castSucc) (σ.1.crit i.succ)
        rw [h0, h1]
        exact ⟨hzb z, hzt z⟩ }
  have hτs : ∀ z, Stable (τ z) := by
    intro z
    refine (stable_iff_no_constant _).2 fun i h => ?_
    obtain ⟨w, hw⟩ := h
    have hc : ∀ t, dflow F t z.1 = z.1 := fun t => by
      have h1 : dflow F t z.1 = w.1 := congrArg Prod.fst (hw t)
      have h2 : dflow F 0 z.1 = w.1 := congrArg Prod.fst (hw 0)
      rw [h1, ← h2, dflow_zero]
    have h1 := hzb z
    have h2 := hzt z
    rw [show (fun t => dflow F t z.1) = fun _ => z.1 from funext hc] at h1 h2
    have e1 : z.1 = p.1 := tendsto_nhds_unique tendsto_const_nhds h1
    have e2 : z.1 = q.1 := tendsto_nhds_unique tendsto_const_nhds h2
    exact hpq (e1.symm.trans e2)
  let Φ : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0} →
      MorseSpace J f 0 Λ p q := fun z =>
    Quotient.mk (StableTrajectories.setoid J f 0 Λ p q) ⟨τ z, hτs z, σ.2.2.1, σ.2.2.2⟩
  have hΦp : ∀ z, (Φ z).pieces = 1 := fun z => hx
  have hmemτ : ∀ z, (z.1, AN.FloerSimplex.vertex 0) ∈ (τ z).image := by
    intro z
    rw [Topo.image_eq]
    refine Or.inl (mem_iUnion.2 ⟨i0, 0, ?_⟩)
    exact Prod.ext (dflow_zero F z.1) (Subsingleton.elim _ _)
  have hΦc : Continuous Φ :=
    (ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.proved E X M J f hf).2 Λ p q _ Subtype.val
      continuous_subtype_val hznc Φ fun z => ⟨hΦp z, hmemτ z⟩
  haveI : T2Space (MorseSpace J f 0 Λ p q) :=
    ((ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.proved E X M J f hf).1 0 Λ p q).1
  have hanti : ∀ w : X, w ∉ criticalLocus E f → StrictAnti fun t => f (dflow F t w) := by
    intro w hw
    refine strictAnti_of_hasDerivAt_neg
      (fun s => hasDerivAt_f hfs (fun t => dflow F t w) (dflow_descent F hdesc w) s)
      fun s => neg_neg_of_pos ?_
    refine metric_pos J _ _ fun h0 => hw ?_
    have hc : dflow F s w ∈ criticalLocus E f := (hcrit _).2 h0
    have e1 : dflow F (-s) (dflow F s w) = w := by
      rw [← dflow_add, neg_add_cancel, dflow_zero]
    rw [hfixd _ hc (-s)] at e1
    exact e1 ▸ hc
  have hinj : ∀ z z', Φ z = Φ z' → z = z' := by
    intro z z' h
    have him : (τ z).image = (τ z').image :=
      congrArg (fun y : MorseSpace J f 0 Λ p q => y.image) h
    have hmem := hmemτ z
    rw [him, Topo.image_eq] at hmem
    rcases hmem with hm | ⟨j, hj⟩
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
      have ht' : dflow F t z'.1 = z.1 := congrArg Prod.fst ht
      have h0 : t = 0 := by
        refine (hanti z'.1 (hznc z')).injective ?_
        show f (dflow F t z'.1) = f (dflow F 0 z'.1)
        rw [ht', dflow_zero, z.2.2.2, z'.2.2.2]
      rw [h0, dflow_zero] at ht'
      exact Subtype.ext ht'.symm
    · have e1 : σ.1.crit j = z.1 := congrArg Prod.fst hj
      exact absurd (e1 ▸ σ.1.critLocus j) (hznc z)
  -- a compact ball in the slice chart
  have hx0S : x0 ∈ stable F p.1 ∧ x0 ∈ unstable F q.1 ∧ f x0 = f x0 := ⟨hx0s, hx0u, rfl⟩
  set z0 : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0} := ⟨x0, hx0S⟩ with hz0d
  have hz0 : z0 ∈ e.source := he hx0S
  set t0 := e z0 with ht0d
  obtain ⟨ε, hε, hεsub⟩ : ∃ ε > 0, Metric.closedBall t0 ε ⊆ e.target := by
    obtain ⟨d, hd, h⟩ := Metric.isOpen_iff.1 e.open_target t0 (e.map_source hz0)
    exact ⟨d / 2, half_pos hd, (Metric.closedBall_subset_ball (half_lt_self hd)).trans h⟩
  set Ψ : (Fin 1 → ℝ) → MorseSpace J f 0 Λ p q := fun t => Φ (e.symm t) with hΨd
  have hΨc : ContinuousOn Ψ (Metric.closedBall t0 ε) :=
    hΦc.comp_continuousOn (e.continuousOn_symm.mono hεsub)
  have hΨi : InjOn Ψ (Metric.closedBall t0 ε) := by
    intro a ha b hb h
    have h' := hinj _ _ h
    rw [← e.right_inv (hεsub ha), ← e.right_inv (hεsub hb), h']
  have hO : IsOpen (e.source ∩ e ⁻¹' Metric.ball t0 ε) :=
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  obtain ⟨W', hW'o, hW'⟩ := isOpen_induced_iff.1 hO
  have hx0W : x0 ∈ W' := by
    have h : z0 ∈ Subtype.val ⁻¹' W' := by
      rw [hW']
      exact ⟨hz0, Metric.mem_ball_self hε⟩
    exact h
  have hflow : ∀ᶠ z : ℝ × X in 𝓝 ((0 : ℝ), x0), dflow F z.1 z.2 ∈ W' := by
    refine (continuous_dflow F).continuousAt.preimage_mem_nhds (hW'o.mem_nhds ?_)
    show dflow F 0 x0 ∈ W'
    rw [dflow_zero]
    exact hx0W
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hflow
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨W1, hW1B, hW1o, hx0W1⟩ := mem_nhds_iff.1 hB
  set η : ℝ := δ / 2 with hηd
  have hη : 0 < η := half_pos hδ
  set W : Set X := W1 ∩ {w | f x0 < f (dflow F (-η) w)} ∩ {w | f (dflow F η w) < f x0} with hWd
  have hcw : ∀ s : ℝ, Continuous fun w : X => f (dflow F s w) := fun s =>
    hfs.continuous.comp ((continuous_dflow F).comp (continuous_const.prod_mk continuous_id))
  have hWo : IsOpen W :=
    (hW1o.inter (isOpen_lt continuous_const (hcw _))).inter (isOpen_lt (hcw _) continuous_const)
  have hx0WW : x0 ∈ W := by
    have h1 := hanti x0 hx0nc (show -η < 0 by linarith)
    have h2 := hanti x0 hx0nc hη
    simp only [dflow_zero] at h1 h2
    exact ⟨⟨hx0W1, h1⟩, h2⟩
  set U : Set (X × AN.FloerSimplex 0) := (criticalLocus E f \ {p.1, q.1})ᶜ ×ˢ univ with hUd
  have hUo : IsOpen U :=
    ((hfin.subset diff_subset).isClosed.isOpen_compl).prod isOpen_univ
  set V : Set (MorseSpace J f 0 Λ p q) :=
    {y | y.image ⊆ U ∧ y.image ∩ (W ×ˢ univ) ≠ ∅} with hVd
  have hV : IsOpen V := by
    letI : TopologicalSpace (Set (X × AN.FloerSimplex 0)) :=
      vietorisTopology (X × AN.FloerSimplex 0)
    rw [topology_eq p q]
    refine isOpen_induced_iff.2
      ⟨{K | K ⊆ U} ∩ {K | K ∩ (W ×ˢ univ) ≠ ∅}, ?_, rfl⟩
    exact IsOpen.inter
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, hUo, Or.inl rfl⟩)
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨W ×ˢ univ, hWo.prod isOpen_univ, Or.inr rfl⟩)
  have hxV : Quotient.mk _ σ ∈ V := by
    refine ⟨?_, ?_⟩
    · show σ.1.image ⊆ U
      rw [Topo.image_eq]
      rintro y (hy | ⟨j, rfl⟩)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
        exact ⟨fun h => (H1 i).2.1 t h.1, trivial⟩
      · exact ⟨fun h => h.2 ((H1 i0).1 j), trivial⟩
    · show σ.1.image ∩ (W ×ˢ univ) ≠ ∅
      refine nonempty_iff_ne_empty.1 ⟨(x0, AN.FloerSimplex.vertex 0), ?_, hx0WW, trivial⟩
      rw [Topo.image_eq]
      refine Or.inl (mem_iUnion.2 ⟨i0, 0, ?_⟩)
      exact Prod.ext rfl (Subsingleton.elim _ _)
  have hsurj : V ⊆ Ψ '' Metric.ball t0 ε := by
    intro y hy
    obtain ⟨ρ, rfl⟩ : ∃ ρ : StableTrajectories J f 0 Λ p q, Quotient.mk _ ρ = y :=
      Quotient.inductionOn y fun a => ⟨a, rfl⟩
    obtain ⟨hyU, hyW⟩ := hy
    change ρ.1.image ⊆ U at hyU
    change ρ.1.image ∩ (W ×ˢ univ) ≠ ∅ at hyW
    have hk : ρ.1.k = 1 := by
      by_contra hk
      have h2 : 1 < ρ.1.k := by
        have := ρ.1.positive
        omega
      have hsa := strictAnti_vtx F hdesc huniq hcrit hfix hfs ρ.1 ρ.2.1
      set j1 : Fin (ρ.1.k + 1) := ⟨1, by omega⟩ with hj1
      have hmem : vtx ρ.1 j1 ∈ ρ.1.image := by
        rw [Topo.image_eq]
        exact Or.inr ⟨j1, rfl⟩
      have h3 := (hyU hmem).1
      have h4 : ρ.1.crit j1 = p.1 ∨ ρ.1.crit j1 = q.1 := by
        by_contra h
        exact h3 ⟨ρ.1.critLocus j1, fun h' => h h'⟩
      rcases h4 with h4 | h4
      · have hlt := hsa (show (⟨0, Nat.succ_pos _⟩ : Fin (ρ.1.k + 1)) < j1 from Nat.zero_lt_one)
        have e1 : vtx ρ.1 j1 = vtx ρ.1 ⟨0, Nat.succ_pos _⟩ :=
          Prod.ext (h4.trans (congrArg Prod.fst ρ.2.2.1).symm) (Subsingleton.elim _ _)
        simp only [e1] at hlt
        exact lt_irrefl _ hlt
      · have hlt := hsa (show j1 < Fin.last ρ.1.k from h2)
        have e1 : vtx ρ.1 j1 = vtx ρ.1 (Fin.last ρ.1.k) :=
          Prod.ext (h4.trans (congrArg Prod.fst ρ.2.2.2).symm) (Subsingleton.elim _ _)
        simp only [e1] at hlt
        exact lt_irrefl _ hlt
    set i : Fin ρ.1.k := ⟨0, ρ.1.positive⟩ with hid
    have H := hone ρ hk i
    obtain ⟨⟨w, v'⟩, hwy, hwW⟩ := nonempty_iff_ne_empty.2 hyW
    have hw : w ∈ W := hwW.1
    have hwnc : w ∉ criticalLocus E f := by
      intro hc
      have h1 : f x0 < f (dflow F (-η) w) := hw.1.2
      have h2 : f (dflow F η w) < f x0 := hw.2
      rw [hfixd w hc] at h1 h2
      exact lt_asymm h1 h2
    obtain ⟨t1, ht1⟩ : ∃ t1, ρ.1.u i t1 = w := by
      rw [Topo.image_eq] at hwy
      rcases hwy with hm | ⟨j, hj⟩
      · obtain ⟨i', t, ht⟩ := mem_iUnion.1 hm
        have ei : i' = i := Fin.ext (by
          have := i'.isLt
          show i'.val = 0
          omega)
        refine ⟨t, ?_⟩
        rw [← ei]
        exact congrArg Prod.fst ht
      · have e1 : ρ.1.crit j = w := congrArg Prod.fst hj
        exact absurd (e1 ▸ ρ.1.critLocus j) hwnc
    have hu : ∀ s, ρ.1.u i s = dflow F (s - t1) w := fun s => by
      rw [descent_shift F hdesc huniq (ρ.1.u i) (ρ.1.flow i) s t1, ht1]
    have hg : Continuous fun s => f (dflow F s w) :=
      hfs.continuous.comp ((continuous_dflow F).comp (continuous_id.prod_mk continuous_const))
    obtain ⟨s, hs, hfs'⟩ : f x0 ∈ (fun s => f (dflow F s w)) '' Icc (-η) η :=
      intermediate_value_Icc' (by linarith) hg.continuousOn ⟨(hw.2 : _ < _).le, (hw.1.2 : _ < _).le⟩
    have hsA : s ∈ A := by
      refine hδA ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsW : dflow F s w ∈ W' :=
      hAB (show ((s, w) : ℝ × X) ∈ A ×ˢ B from ⟨hsA, hW1B hw.1.1⟩)
    have hshift : ∀ t, ρ.1.u i (t + (s + t1)) = dflow F t (dflow F s w) := fun t => by
      rw [hu, ← dflow_add]
      congr 1
      ring
    have hb : Tendsto (fun t => dflow F t (dflow F s w)) atBot (𝓝 p.1) :=
      (H.2.2.1.comp (tendsto_add_const_atBot' (s + t1))).congr hshift
    have ht : Tendsto (fun t => dflow F t (dflow F s w)) atTop (𝓝 q.1) :=
      (H.2.2.2.comp (tendsto_add_const_atTop' (s + t1))).congr hshift
    set z : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0} :=
      ⟨dflow F s w, (hst _).1 hb, (hun _).1 ht, hfs'⟩ with hzd
    have hzO : z ∈ e.source ∩ e ⁻¹' Metric.ball t0 ε := by
      rw [← hW']
      exact hsW
    refine ⟨e z, hzO.2, ?_⟩
    show Φ (e.symm (e z)) = Quotient.mk _ ρ
    rw [e.left_inv hzO.1]
    have hkk : σ.1.k = ρ.1.k := hx.trans hk.symm
    refine Quotient.sound (show TrajectoryIso (τ z) ρ.1 from
      ⟨hkk, fun i' => ⟨s + t1, fun t => ⟨Subsingleton.elim _ _, ?_⟩⟩⟩)
    have ei : Fin.cast hkk i' = i := Fin.ext (by
      have : i'.val < σ.1.k := i'.isLt
      show i'.val = 0
      omega)
    show dflow F t (dflow F s w) = ρ.1.u (Fin.cast hkk i') (t + (s + t1))
    rw [ei, hshift]
  obtain ⟨c, hxc, hsrc, hne⟩ := exists_chart Ψ t0 ε hε hΨc hΨi _ V hV hxV hsurj
  refine ⟨⟨c, ∅⟩, hxc, fun y hy => ?_⟩
  have hyV : y ∈ V := hsrc ▸ hy
  obtain ⟨t, _, htv⟩ := hsurj hyV
  have hp : y.pieces = 1 := by
    rw [← htv]
    exact hΦp _
  have hb : CornersChart.breaks ⟨c, ∅⟩ y = 0 := by
    simp [CornersChart.breaks]
  have hd : CornersChart.depth ⟨c, ∅⟩ y = 0 := by
    unfold CornersChart.depth
    have h0 : {i | c y i = 0} = ∅ := by
      refine eq_empty_of_forall_not_mem fun i hi => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hne y hyV hi
    change {i | c y i = 0}.ncard = 0
    rw [h0, ncard_empty]
  rw [hb, hd, hp, MorseSpace.faceDepth_eq_zero y (by omega : (0 : ℕ) ≤ 1)]
  exact ⟨rfl, rfl⟩

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Interior

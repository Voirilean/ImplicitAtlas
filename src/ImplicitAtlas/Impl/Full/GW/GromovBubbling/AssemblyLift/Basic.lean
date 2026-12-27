import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice
import Batteries.Tactic.OpenPrivate

/-!
# Gromov compactness assembly: rigidification lift and graph convergence

Given a rigid marked bubbling limit `S` with limit map `T` and a contraction `p` from
`S.C` (after forgetting `S.ℓ` marks) onto a stable map `b` with `T.u = b.u ∘ p`, we
construct:
1. A rigidification `ρ` of `b.domain` in the stable range (`3 ≤ ρ.ℓ`), lifted along the
   uncollapsed section `j` of `p` to smooth unmarked points `w` on `S.C`.
2. Compatibility of `p` as a contraction after adding `w` on `S.C` and `ρ.y` on `b.domain`.
3. A subsequence `φ` and approximating extra marks `M_marks k` on `a (S.idx (T.ψ (φ k)))`
   such that the combined graphs converge to `graph T.u (intoUniversal (S.C + w))` in
   `D.product g ((n + S.ℓ) + ρ.ℓ)`, and `M_marks k` is stable on `a_k.domain` by forbidding
   collapsed unstable rational components via the forgetful map to `PointedClasses g (n + ρ.ℓ)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyLift.Basic

open private stableRange_of_rigid exists_delta_of_continuous_prod graphClose_image_of_uniform
  exists_eta_forbidding_unstable addMarks_snoc_eq_addMark legalMarks_snoc
  intoUniversal_of_eq_mark from ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

/-! ### Part 1: Lifting a contraction under adding uncollapsed marks -/
section ContractionAddMarks

/-- Adding `r` marks outside the collapsed locus of a contraction `p : A → B` preserves
`DM.Contraction`. -/
private lemma contraction_addMarks {g n r : ℕ} {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C}
    (hp : DM.Contraction A B p) :
    ∀ (w : Fin r → A.curve.C) (y : Fin r → B.curve.C)
      (hw : legalMarks A.curve.ν (Sum.elim A.mark w ∘ finSumFinEquiv.symm))
      (hy : legalMarks B.curve.ν (Sum.elim B.mark y ∘ finSumFinEquiv.symm)),
      (∀ i, p (w i) = y i) →
      (∀ i (x : A.curve.N), A.curve.ν x = w i → ¬ Collapsed A.curve B.curve p x) →
      DM.Contraction (DM.addMarks A r w hw) (DM.addMarks B r y hy) p := by
  induction hp with
  | @iso A B e =>
    intro w y hw hy hpw _
    let e' : MarkedCurve.Iso (DM.addMarks A r w hw) (DM.addMarks B r y hy) :=
      { lift := e.lift
        hom := e.hom
        hom_ν := e.hom_ν
        hom_mark := fun i => by
          obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
          cases z with
          | inl a => simp [DM.addMarks, e.hom_mark]
          | inr b => simp [DM.addMarks, hpw b] }
    exact DM.Contraction.iso e'
  | @step A B₁ B p₁ p₂ h1 h2 ih =>
    intro w y hw hy hpw hnc
    obtain ⟨hquot, hmarks, K, hK, hfib, f₁, j₁, hf₁, hj₁, hfj₁, hjf₁⟩ := h1
    let E₁ : Set A.curve.N := {x : A.curve.N | ConnectedComponents.mk x = K}
    have hE₁_clopen : IsClopen E₁ := isClopen_E A K
    have hnotE : ∀ i, w i ∉ A.curve.ν '' E₁ := by
      intro i ⟨x, hxE, hxw⟩
      refine hnc i x hxw fun x' hx' => ?_
      have hx'E : x' ∈ E₁ := by
        show ConnectedComponents.mk x' = K
        rw [ConnectedComponents.coe_eq_coe'.mpr hx', hxE]
      have hp1_eq : p₁ (A.curve.ν x') = p₁ (A.curve.ν x) :=
        (hfib _ _).mpr (Or.inr ⟨⟨x', hx'E, rfl⟩, ⟨x, hxE, rfl⟩⟩)
      exact congrArg p₂ hp1_eq
    let w₁ : Fin r → B₁.curve.C := fun i => p₁ (w i)
    have hmarks_w := marks_legal hw
    have hw₁ : legalMarks B₁.curve.ν (Sum.elim B₁.mark w₁ ∘ finSumFinEquiv.symm) := by
      have hw₁_inj : Function.Injective w₁ := by
        intro i j hij
        rcases (hfib (w i) (w j)).mp hij with h | ⟨h, _⟩
        · exact hmarks_w.1 h
        · exact absurd h (hnotE i)
      have hw₁_disj : ∀ a i, B₁.mark a ≠ w₁ i := by
        intro a i h
        rw [← hmarks a] at h
        rcases (hfib (A.mark a) (w i)).mp h with h' | ⟨_, h'⟩
        · exact hmarks_w.2.1 a i h'
        · exact absurd h' (hnotE i)
      refine ⟨(B₁.legal.1.sum_elim hw₁_inj hw₁_disj).comp finSumFinEquiv.symm.injective, ?_⟩
      intro idx
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective idx
      cases z with
      | inl a =>
        simpa [Function.comp_apply] using B₁.legal.2 a
      | inr i =>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        rintro ⟨u, v, huv, hu, hv⟩
        have hu' : p₁ (A.curve.ν (j₁ u)) = p₁ (w i) := by
          have := (hjf₁ (j₁ u) (hfj₁ u).1).2
          rw [(hfj₁ u).2] at this
          exact this.symm.trans hu
        have hv' : p₁ (A.curve.ν (j₁ v)) = p₁ (w i) := by
          have := (hjf₁ (j₁ v) (hfj₁ v).1).2
          rw [(hfj₁ v).2] at this
          exact this.symm.trans hv
        have hu_eq : A.curve.ν (j₁ u) = w i :=
          (hfib _ _).mp hu' |>.resolve_right (fun h => hnotE i h.2)
        have hv_eq : A.curve.ν (j₁ v) = w i :=
          (hfib _ _).mp hv' |>.resolve_right (fun h => hnotE i h.2)
        have hj_ne : j₁ u ≠ j₁ v := fun h => huv (by rw [← (hfj₁ u).2, ← (hfj₁ v).2, h])
        exact hmarks_w.2.2 i ⟨j₁ u, j₁ v, hj_ne, hu_eq, hv_eq⟩
    have hstep : DM.ContractsOne (DM.addMarks A r w hw) (DM.addMarks B₁ r w₁ hw₁) p₁ := by
      refine ⟨hquot, fun idx => ?_, K, ?_, hfib, f₁, j₁, hf₁, hj₁, hfj₁, hjf₁⟩
      · obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective idx
        cases z with
        | inl a => simp [DM.addMarks, hmarks a]
        | inr i => simp [DM.addMarks, w₁]
      · have hsp : DM.specialOn (DM.addMarks A r w hw) K = DM.specialOn A K := by
          ext x
          constructor
          · rintro ⟨hxK, hbr | ⟨idx, hidx⟩⟩
            · exact ⟨hxK, Or.inl hbr⟩
            · obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective idx
              cases z with
              | inl a =>
                exact ⟨hxK, Or.inr ⟨a, by simpa [DM.addMarks] using hidx⟩⟩
              | inr i =>
                have hwi : w i = A.curve.ν x := by simpa [DM.addMarks] using hidx
                exact absurd ⟨x, hxK, hwi.symm⟩ (hnotE i)
          · rintro ⟨hxK, hbr | ⟨a, ha⟩⟩
            · exact ⟨hxK, Or.inl hbr⟩
            · exact ⟨hxK, Or.inr ⟨finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin r),
                by simpa [DM.addMarks] using ha⟩⟩
        rw [DM.unstableRational, hsp]
        exact hK
    have hnc₁ : ∀ i (x₁ : B₁.curve.N), B₁.curve.ν x₁ = w₁ i →
        ¬ Collapsed B₁.curve B.curve p₂ x₁ := by
      intro i x₁ hx₁ hcoll₁
      have hx₁' : p₁ (A.curve.ν (j₁ x₁)) = p₁ (w i) := by
        have := (hjf₁ (j₁ x₁) (hfj₁ x₁).1).2
        rw [(hfj₁ x₁).2] at this
        exact this.symm.trans hx₁
      have hjx_eq : A.curve.ν (j₁ x₁) = w i :=
        (hfib _ _).mp hx₁' |>.resolve_right (fun h => hnotE i h.2)
      refine hnc i (j₁ x₁) hjx_eq fun x' hx' => ?_
      have hx'_compl : x' ∈ E₁ᶜ := component_subset_compl hE₁_clopen (hfj₁ x₁).1 hx'
      have hf_mem : f₁ x' ∈ connectedComponent x₁ := by
        have := mem_component_of_mapsTo hE₁_clopen hf₁.continuousOn (hfj₁ x₁).1 hx'
        rwa [(hfj₁ x₁).2] at this
      have h1' := (hjf₁ x' hx'_compl).2
      have h2' := (hjf₁ (j₁ x₁) (hfj₁ x₁).1).2
      rw [(hfj₁ x₁).2] at h2'
      change p₂ (p₁ (A.curve.ν x')) = p₂ (p₁ (A.curve.ν (j₁ x₁)))
      rw [← h1', ← h2']
      exact hcoll₁ (f₁ x') hf_mem
    exact DM.Contraction.step hstep (ih w₁ y hw₁ hy hpw hnc₁)

end ContractionAddMarks

/-! ### Part 2: Iteratively adding `r` marks while preserving graph convergence -/

section IteratedAddMarks

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {g : ℕ}

/-- Adding one smooth unmarked point `y₀` on a rigid limit curve `P` preserves graph convergence
along a shifted subsequence. -/
private lemma add_one_graph_tendsto
    (D : GraphMetrics X) (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {m : ℕ} (P : DM.StableMarked g m)
    (hRig : Subsingleton (DM.automorphismGroup (DM.markedRelation g m) P.val))
    (u_lim : P.val.curve.C → X) (hu_lim : Continuous u_lim)
    (y₀ : P.val.curve.C) (hy₀ : y₀ ∉ P.val.curve.nodes) (hy₀m : y₀ ∉ Set.range P.val.mark)
    (C : ℕ → DM.StableMarked g m) (u : ∀ k, (C k).val.curve.C → X)
    (hclose : ∀ k : ℕ, letI := D.product g m
      graphClose (graph (u k) (intoUniversal (C k))) (graph u_lim (intoUniversal P))
        (1 / ((k : ℝ) + 1))) :
    ∃ (K₀ : ℕ) (z : ∀ k, (C (k + K₀)).val.curve.C)
      (hz : ∀ k, z k ∉ (C (k + K₀)).val.curve.nodes ∧ z k ∉ Set.range (C (k + K₀)).val.mark),
      letI := D.product g (m + 1)
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        graphClose
          (graph (u (k + K₀)) (intoUniversal ⟨addMark (C (k + K₀)) (z k) (hz k).1 (hz k).2,
            stable_addMark (C (k + K₀)) (z k) (hz k).1 (hz k).2⟩))
          (graph u_lim (intoUniversal ⟨addMark P y₀ hy₀ hy₀m,
            stable_addMark P y₀ hy₀ hy₀m⟩)) ε := by
  classical
  have hsr : DM.stableRange g m := stableRange_of_rigid P.val hRig
  obtain ⟨⟨A, hA⟩, hcf⟩ := hDM
  have hDM' : ((∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
      DM.atlasComparison D.curves (A g k h) ∧ DM.lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves) :=
    ⟨⟨A, fun g k h => ⟨(hA g k h).2.1, (hA g k h).2.2.1⟩⟩, hcf⟩
  have hadd := ChoiceAddMark.proved D.curves hDM' hReord g m hsr P hRig
  have hprod_tendsto : ∀ {k : ℕ} {v : ℕ → X} {q : ℕ → DM.PointedClasses g k}
      {v₀ : X} {q₀ : DM.PointedClasses g k},
      Tendsto v atTop (𝓝 v₀) →
      (letI := D.curves.points g k; Tendsto q atTop (𝓝 q₀)) →
      (letI := D.product g k; Tendsto (fun j => (v j, q j)) atTop (𝓝 (v₀, q₀))) := by
    intro k v q v₀ q₀ hv hq
    letI : MetricSpace (DM.PointedClasses g k) := D.curves.points g k
    have htop := D.compatible g k
    have h1 : Tendsto (fun j => (v j, q j)) atTop (𝓝 (v₀, q₀)) :=
      Filter.Tendsto.prod_mk_nhds hv hq
    change @Tendsto _ _ _ _ (@nhds _ (graphMetricTopology (D.product g k)) (v₀, q₀))
    rwa [htop]
  have hfst_cont : ∀ k, @Continuous (X × DM.PointedClasses g k) X
      (D.product g k).toUniformSpace.toTopologicalSpace _ Prod.fst := fun k => by
    letI : MetricSpace (DM.PointedClasses g k) := D.curves.points g k
    change @Continuous _ _ (graphMetricTopology (D.product g k)) _ Prod.fst
    rw [D.compatible g k]
    exact continuous_fst
  have hsnd_cont : ∀ k, @Continuous (X × DM.PointedClasses g k) (DM.PointedClasses g k)
      (D.product g k).toUniformSpace.toTopologicalSpace
      (D.curves.points g k).toUniformSpace.toTopologicalSpace Prod.snd := fun k => by
    letI : MetricSpace (DM.PointedClasses g k) := D.curves.points g k
    change @Continuous _ _ (graphMetricTopology (D.product g k)) _ Prod.snd
    rw [D.compatible g k]
    exact continuous_snd
  have hcomp_lim : ∀ {k : ℕ} (Q : DM.StableMarked g k) (f : Q.val.curve.C → X),
      Continuous f →
      letI := D.product g k
      IsCompact (graph f (intoUniversal Q)) := by
    intro k Q f hf
    letI := D.curves.points g k
    letI := Q.val.curve.compactSpace_C
    refine Eq.mpr (congrArg (fun t => @IsCompact _ t (graph f (intoUniversal Q)))
      (D.compatible g k)) ?_
    exact isCompact_range (hf.prod_mk (hcf _ _ Q))
  -- Pick `z0 k` approximating `y₀` along `C k`.
  have hz_ex : ∀ k : ℕ, ∃ z : (C k).val.curve.C,
      letI := D.product g m
      dist (u_lim y₀, intoUniversal P y₀) (u k z, intoUniversal (C k) z) < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (hclose k).2 _ ⟨y₀, rfl⟩
    exact ⟨z, hz⟩
  choose z0 hz0_dist using hz_ex
  have hinv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hz0_lim : letI := D.curves.points g m
      Tendsto (fun k => intoUniversal (C k) (z0 k)) atTop (𝓝 (intoUniversal P y₀)) := by
    have hprod : letI := D.product g m
        Tendsto (fun k => (u k (z0 k), intoUniversal (C k) (z0 k))) atTop
          (𝓝 (u_lim y₀, intoUniversal P y₀)) := by
      letI : MetricSpace (X × DM.PointedClasses g m) := D.product g m
      rw [Metric.tendsto_nhds]
      intro r hr
      filter_upwards [hinv0.eventually (Iio_mem_nhds hr)] with k hk
      rw [dist_comm]
      exact (hz0_dist k).trans hk
    letI : MetricSpace (DM.PointedClasses g m) := D.curves.points g m
    exact (@Continuous.tendsto _ _ (D.product g m).toUniformSpace.toTopologicalSpace _ _
      (hsnd_cont m) _).comp hprod
  -- Eventually `z0 k` is smooth and unmarked on `C k`.
  have hz_ev := (hadd y₀ y₀ hy₀ hy₀m C z0 z0 hz0_lim hz0_lim).1
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hz_ev
  let z : ∀ k, (C (k + K₀)).val.curve.C := fun k => z0 (k + K₀)
  have hz_ok : ∀ k, z k ∉ (C (k + K₀)).val.curve.nodes ∧ z k ∉ Set.range (C (k + K₀)).val.mark :=
    fun k => hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  let P1 : DM.StableMarked g (m + 1) :=
    ⟨addMark P y₀ hy₀ hy₀m, stable_addMark P y₀ hy₀ hy₀m⟩
  let C1 : ℕ → DM.StableMarked g (m + 1) := fun k =>
    ⟨addMark (C (k + K₀)) (z k) (hz_ok k).1 (hz_ok k).2,
      stable_addMark (C (k + K₀)) (z k) (hz_ok k).1 (hz_ok k).2⟩
  refine ⟨K₀, z, hz_ok, ?_⟩
  letI : MetricSpace (X × DM.PointedClasses g (m + 1)) := D.product g (m + 1)
  intro ε hε
  by_contra hnot
  have hfreq_fail : ∃ᶠ k in atTop,
      ¬ graphClose (graph (u (k + K₀)) (intoUniversal (C1 k)))
          (graph u_lim (intoUniversal P1)) ε :=
    Filter.not_eventually.mp hnot
  have hz_lim : letI := D.curves.points g m
      Tendsto (fun k => intoUniversal (C (k + K₀)) (z k)) atTop (𝓝 (intoUniversal P y₀)) :=
    hz0_lim.comp (tendsto_add_atTop_nat K₀)
  have hclose' : ∀ k, letI := D.product g m
      graphClose (graph (u (k + K₀)) (intoUniversal (C (k + K₀))))
        (graph u_lim (intoUniversal P)) (1 / ((k : ℝ) + 1)) := fun k => by
    letI := D.product g m
    have hle : (1 : ℝ) / (((k + K₀ : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr; exact_mod_cast Nat.le_add_right k K₀
    exact ⟨fun p hp => let ⟨q, hq, hlt⟩ := (hclose (k + K₀)).1 p hp; ⟨q, hq, lt_of_lt_of_le hlt hle⟩,
           fun q hq => let ⟨p, hp, hlt⟩ := (hclose (k + K₀)).2 q hq; ⟨p, hp, lt_of_lt_of_le hlt hle⟩⟩
  have hfail_or : ∀ k,
      ¬ graphClose (graph (u (k + K₀)) (intoUniversal (C1 k)))
          (graph u_lim (intoUniversal P1)) ε →
      (∃ w : (C (k + K₀)).val.curve.C, ∀ v : P.val.curve.C,
        ε ≤ dist (u (k + K₀) w, intoUniversal (C1 k) w) (u_lim v, intoUniversal P1 v)) ∨
      (∃ v : P.val.curve.C, ∀ w : (C (k + K₀)).val.curve.C,
        ε ≤ dist (u_lim v, intoUniversal P1 v) (u (k + K₀) w, intoUniversal (C1 k) w)) := by
    intro k h
    unfold graphClose at h
    push_neg at h
    by_cases h1 : ∃ p ∈ graph (u (k + K₀)) (intoUniversal (C1 k)),
        ∀ q ∈ graph u_lim (intoUniversal P1), ε ≤ dist p q
    · obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h1
      exact Or.inl ⟨w, fun v => hw _ ⟨v, rfl⟩⟩
    · push_neg at h1
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := h h1
      exact Or.inr ⟨v, fun w => hv _ ⟨w, rfl⟩⟩
  -- Split into Left failure frequently vs Right failure frequently.
  by_cases hfreqL : ∃ᶠ k in atTop,
      ∃ w : (C (k + K₀)).val.curve.C, ∀ v : P.val.curve.C,
        ε ≤ dist (u (k + K₀) w, intoUniversal (C1 k) w) (u_lim v, intoUniversal P1 v)
  · obtain ⟨φ, hφ_mono, hφ_fail⟩ := Filter.extraction_of_frequently_atTop hfreqL
    choose w hw_fail using hφ_fail
    have hv_ex : ∀ j, ∃ v : P.val.curve.C,
        letI := D.product g m
        dist (u (φ j + K₀) (w j), intoUniversal (C (φ j + K₀)) (w j))
          (u_lim v, intoUniversal P v) < 1 / ((φ j : ℝ) + 1) := by
      intro j
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (hclose' (φ j)).1 _ ⟨w j, rfl⟩
      exact ⟨v, hv⟩
    choose v hv_dist using hv_ex
    have hsub_ex : ∃ (v₀ : P.val.curve.C) (ψ : ℕ → ℕ), StrictMono ψ ∧
        (letI := D.product g m
         Tendsto (fun j => (u_lim (v (ψ j)), intoUniversal P (v (ψ j))))
           atTop (𝓝 (u_lim v₀, intoUniversal P v₀))) := by
      letI : MetricSpace (X × DM.PointedClasses g m) := D.product g m
      have hcompP : IsCompact (graph u_lim (intoUniversal P)) := hcomp_lim P u_lim hu_lim
      obtain ⟨p₀, hp₀, ψ, hψ_mono, hψ_lim⟩ :=
        hcompP.tendsto_subseq (fun j => (⟨v j, rfl⟩ :
          (u_lim (v j), intoUniversal P (v j)) ∈ graph u_lim (intoUniversal P)))
      obtain ⟨v₀, rfl⟩ := hp₀
      exact ⟨v₀, ψ, hψ_mono, hψ_lim⟩
    obtain ⟨v₀, ψ, hψ_mono, hψ_lim⟩ := hsub_ex
    have hφψ_top : Tendsto (fun j => φ (ψ j)) atTop atTop :=
      hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    have hw_prod_lim : letI := D.product g m
        Tendsto (fun j => (u (φ (ψ j) + K₀) (w (ψ j)), intoUniversal (C (φ (ψ j) + K₀)) (w (ψ j))))
          atTop (𝓝 (u_lim v₀, intoUniversal P v₀)) := by
      letI : MetricSpace (X × DM.PointedClasses g m) := D.product g m
      rw [Metric.tendsto_nhds]
      intro r hr
      have h1 := (Metric.tendsto_nhds.mp hψ_lim) (r / 2) (half_pos hr)
      have h2 := (hinv0.comp hφψ_top).eventually (Iio_mem_nhds (half_pos hr))
      filter_upwards [h1, h2] with j hj1 hj2
      calc dist (u (φ (ψ j) + K₀) (w (ψ j)), intoUniversal (C (φ (ψ j) + K₀)) (w (ψ j)))
              (u_lim v₀, intoUniversal P v₀)
          ≤ dist (u (φ (ψ j) + K₀) (w (ψ j)), intoUniversal (C (φ (ψ j) + K₀)) (w (ψ j)))
              (u_lim (v (ψ j)), intoUniversal P (v (ψ j))) +
            dist (u_lim (v (ψ j)), intoUniversal P (v (ψ j)))
              (u_lim v₀, intoUniversal P v₀) := dist_triangle _ _ _
        _ < 1 / ((φ (ψ j) : ℝ) + 1) + r / 2 := add_lt_add (hv_dist (ψ j)) hj1
        _ < r / 2 + r / 2 := add_lt_add_right hj2 _
        _ = r := add_halves r
    have hw_u : Tendsto (fun j => u (φ (ψ j) + K₀) (w (ψ j))) atTop (𝓝 (u_lim v₀)) :=
      (@Continuous.tendsto _ _ (D.product g m).toUniformSpace.toTopologicalSpace _ _
        (hfst_cont m) _).comp hw_prod_lim
    have hw_q : letI := D.curves.points g m
        Tendsto (fun j => intoUniversal (C (φ (ψ j) + K₀)) (w (ψ j))) atTop
          (𝓝 (intoUniversal P v₀)) :=
      (@Continuous.tendsto _ _ (D.product g m).toUniformSpace.toTopologicalSpace
        (D.curves.points g m).toUniformSpace.toTopologicalSpace _
        (hsnd_cont m) _).comp hw_prod_lim
    have hz_sub : letI := D.curves.points g m
        Tendsto (fun j => intoUniversal (C (φ (ψ j) + K₀)) (z (φ (ψ j)))) atTop
          (𝓝 (intoUniversal P y₀)) :=
      hz_lim.comp hφψ_top
    have hw_q1 : letI := D.curves.points g (m + 1)
        Tendsto (fun j => intoUniversal (C1 (φ (ψ j))) (w (ψ j))) atTop
          (𝓝 (intoUniversal P1 v₀)) :=
      (hadd y₀ v₀ hy₀ hy₀m (fun j => C (φ (ψ j) + K₀))
        (fun j => z (φ (ψ j))) (fun j => w (ψ j)) hz_sub hw_q).2 (fun j => hz_ok (φ (ψ j)))
    have hw_prod1 : Tendsto (fun j => (u (φ (ψ j) + K₀) (w (ψ j)),
        intoUniversal (C1 (φ (ψ j))) (w (ψ j)))) atTop
        (𝓝 (u_lim v₀, intoUniversal P1 v₀)) :=
      hprod_tendsto hw_u hw_q1
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hw_prod1 ε hε).exists
    exact not_lt_of_ge (hw_fail (ψ j) v₀) hj
  · rw [Filter.not_frequently] at hfreqL
    have hfreqR : ∃ᶠ k in atTop,
        ∃ v : P.val.curve.C, ∀ w : (C (k + K₀)).val.curve.C,
          ε ≤ dist (u_lim v, intoUniversal P1 v) (u (k + K₀) w, intoUniversal (C1 k) w) := by
      refine (hfreq_fail.and_eventually hfreqL).mono fun k ⟨hf, hnl⟩ =>
        (hfail_or k hf).resolve_left hnl
    obtain ⟨φ, hφ_mono, hφ_fail⟩ := Filter.extraction_of_frequently_atTop hfreqR
    choose v hv_fail using hφ_fail
    have hcompP1 : IsCompact (graph u_lim (intoUniversal P1)) := hcomp_lim P1 u_lim hu_lim
    obtain ⟨p₀, hp₀, ψ, hψ_mono, hψ_lim⟩ :=
      hcompP1.tendsto_subseq (fun j => (⟨v j, rfl⟩ :
        (u_lim (v j), intoUniversal P1 (v j)) ∈ graph u_lim (intoUniversal P1)))
    obtain ⟨v₀, rfl⟩ := hp₀
    have hφψ_top : Tendsto (fun j => φ (ψ j)) atTop atTop :=
      hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    have hw_ex : ∀ j, ∃ w : (C (φ (ψ j) + K₀)).val.curve.C,
        letI := D.product g m
        dist (u_lim v₀, intoUniversal P v₀)
          (u (φ (ψ j) + K₀) w, intoUniversal (C (φ (ψ j) + K₀)) w) <
          1 / ((φ (ψ j) : ℝ) + 1) := by
      intro j
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (hclose' (φ (ψ j))).2 _ ⟨v₀, rfl⟩
      exact ⟨w, hw⟩
    choose w hw_dist using hw_ex
    have hw_prod_lim : letI := D.product g m
        Tendsto (fun j => (u (φ (ψ j) + K₀) (w j), intoUniversal (C (φ (ψ j) + K₀)) (w j)))
          atTop (𝓝 (u_lim v₀, intoUniversal P v₀)) := by
      letI : MetricSpace (X × DM.PointedClasses g m) := D.product g m
      rw [Metric.tendsto_nhds]
      intro r hr
      filter_upwards [(hinv0.comp hφψ_top).eventually (Iio_mem_nhds hr)] with j hj
      rw [dist_comm]
      exact (hw_dist j).trans hj
    have hw_u : Tendsto (fun j => u (φ (ψ j) + K₀) (w j)) atTop (𝓝 (u_lim v₀)) :=
      (@Continuous.tendsto _ _ (D.product g m).toUniformSpace.toTopologicalSpace _ _
        (hfst_cont m) _).comp hw_prod_lim
    have hw_q : letI := D.curves.points g m
        Tendsto (fun j => intoUniversal (C (φ (ψ j) + K₀)) (w j)) atTop
          (𝓝 (intoUniversal P v₀)) :=
      (@Continuous.tendsto _ _ (D.product g m).toUniformSpace.toTopologicalSpace
        (D.curves.points g m).toUniformSpace.toTopologicalSpace _
        (hsnd_cont m) _).comp hw_prod_lim
    have hz_sub : letI := D.curves.points g m
        Tendsto (fun j => intoUniversal (C (φ (ψ j) + K₀)) (z (φ (ψ j)))) atTop
          (𝓝 (intoUniversal P y₀)) :=
      hz_lim.comp hφψ_top
    have hw_q1 : letI := D.curves.points g (m + 1)
        Tendsto (fun j => intoUniversal (C1 (φ (ψ j))) (w j)) atTop
          (𝓝 (intoUniversal P1 v₀)) :=
      (hadd y₀ v₀ hy₀ hy₀m (fun j => C (φ (ψ j) + K₀))
        (fun j => z (φ (ψ j))) w hz_sub hw_q).2 (fun j => hz_ok (φ (ψ j)))
    have hw_prod1 : Tendsto (fun j => (u (φ (ψ j) + K₀) (w j),
        intoUniversal (C1 (φ (ψ j))) (w j))) atTop
        (𝓝 (u_lim v₀, intoUniversal P1 v₀)) :=
      hprod_tendsto hw_u hw_q1
    have h1 := Metric.tendsto_nhds.mp hψ_lim (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_nhds.mp hw_prod1 (ε / 2) (half_pos hε)
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    have hlt : dist (u_lim (v (ψ j)), intoUniversal P1 (v (ψ j)))
        (u (φ (ψ j) + K₀) (w j), intoUniversal (C1 (φ (ψ j))) (w j)) < ε := by
      calc dist (u_lim (v (ψ j)), intoUniversal P1 (v (ψ j)))
              (u (φ (ψ j) + K₀) (w j), intoUniversal (C1 (φ (ψ j))) (w j))
          ≤ dist (u_lim (v (ψ j)), intoUniversal P1 (v (ψ j)))
              (u_lim v₀, intoUniversal P1 v₀) +
            dist (u_lim v₀, intoUniversal P1 v₀)
              (u (φ (ψ j) + K₀) (w j), intoUniversal (C1 (φ (ψ j))) (w j)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm (u_lim v₀, _)]; exact add_lt_add hj1 hj2
        _ = ε := add_halves ε
    exact not_lt_of_ge (hv_fail (ψ j) (w j)) hlt

/-- Extract a strictly increasing subsequence achieving `graphClose` with radii `1 / (k + 1)`. -/
private lemma extract_rate {Y : Type*} [MetricSpace Y] {A : ℕ → Set Y} {B : Set Y}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, graphClose (A k) B ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, graphClose (A (φ k)) B (1 / ((k : ℝ) + 1)) := by
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, graphClose (A m) B (1 / ((k : ℝ) + 1)) := fun k =>
    Filter.eventually_atTop.mp (h (1 / ((k : ℝ) + 1)) (by positivity))
  choose N hN using hN
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1)))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    change φ k < max (φ k + 1) (N (k + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hge : ∀ k, N k ≤ φ k := fun k => by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  exact ⟨φ, hmono, fun k => hN k (φ k) (hge k)⟩

/-- Adding marks to a rigid curve preserves rigidity. -/
private lemma rigid_addMarks {m r : ℕ} (P : DM.StableMarked g m)
    (hRig : Subsingleton (DM.automorphismGroup (DM.markedRelation g m) P.val))
    (w : Fin r → P.val.curve.C)
    (hw : legalMarks P.val.curve.ν (Sum.elim P.val.mark w ∘ finSumFinEquiv.symm)) :
    Subsingleton (DM.automorphismGroup (DM.markedRelation g (m + r)) (DM.addMarks P.val r w hw)) := by
  let f : DM.automorphismGroup (DM.markedRelation g (m + r)) (DM.addMarks P.val r w hw) →
      DM.automorphismGroup (DM.markedRelation g m) P.val := fun σ =>
    ⟨σ.val, by
      obtain ⟨e, he⟩ := iso_mem_iff.mp σ.property.1
      let he' : MarkedCurve.Iso P.val P.val :=
        { lift := e.lift
          hom := e.hom
          hom_ν := e.hom_ν
          hom_mark := fun i => by
            have := e.hom_mark (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin r))
            simpa [DM.addMarks] using this }
      exact iso_mem_iff.mpr ⟨he', he⟩,
      fun i => by
        have := σ.property.2 (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin r))
        simpa [DM.addMarks, DM.markedRelation] using this⟩
  have hf : Function.Injective f := fun σ₁ σ₂ h =>
    Subtype.ext (congrArg (fun τ : DM.automorphismGroup (DM.markedRelation g m) P.val => τ.val) h)
  exact hf.subsingleton

/-- Adding marks to a stable curve preserves stability. -/
private lemma stable_addMarks {m r : ℕ} (P : DM.StableMarked g m)
    (w : Fin r → P.val.curve.C)
    (hw : legalMarks P.val.curve.ν (Sum.elim P.val.mark w ∘ finSumFinEquiv.symm)) :
    DM.IsStable (DM.markedRelation g (m + r)) (DM.addMarks P.val r w hw) := by
  refine isStable_of_restrict (DM.addMarks P.val r w hw) (Fin.castAddEmb r) ?_
  have heq : restrictMarks (DM.addMarks P.val r w hw) (Fin.castAddEmb r) = P.val := by
    cases P with | mk A hA =>
    cases A with | mk curve mark legal genus_eq =>
    simp only [restrictMarks, DM.addMarks]
    congr 1
    funext i
    change Sum.elim mark w (finSumFinEquiv.symm (Fin.castAdd r i)) = mark i
    rw [finSumFinEquiv_symm_apply_castAdd]
    simp
  rw [heq]
  exact P.property

/-- Iteratively add `r` legal marks `w` to a rigid limit curve `P` along a sequence whose graphs
converge to `graph u_lim (intoUniversal P)` at rate `1 / (k + 1)`. -/
private lemma add_many_graph_tendsto
    (D : GraphMetrics X) (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {m : ℕ} (P : DM.StableMarked g m)
    (hRig : Subsingleton (DM.automorphismGroup (DM.markedRelation g m) P.val))
    (u_lim : P.val.curve.C → X) (hu_lim : Continuous u_lim)
    (C : ℕ → DM.StableMarked g m) (u : ∀ k, (C k).val.curve.C → X)
    (hclose : ∀ k : ℕ, letI := D.product g m
      graphClose (graph (u k) (intoUniversal (C k))) (graph u_lim (intoUniversal P))
        (1 / ((k : ℝ) + 1))) :
    ∀ (r : ℕ) (w : Fin r → P.val.curve.C)
      (hw : legalMarks P.val.curve.ν (Sum.elim P.val.mark w ∘ finSumFinEquiv.symm)),
      ∃ (φ : ℕ → ℕ)
        (z : ∀ k, Fin r → (C (φ k)).val.curve.C)
        (hz : ∀ k, legalMarks (C (φ k)).val.curve.ν
          (Sum.elim (C (φ k)).val.mark (z k) ∘ finSumFinEquiv.symm)),
        StrictMono φ ∧
        (letI := D.product g (m + r)
         ∀ k : ℕ, graphClose
           (graph (u (φ k)) (intoUniversal
             ⟨DM.addMarks (C (φ k)).val r (z k) (hz k), stable_addMarks (C (φ k)) (z k) (hz k)⟩))
           (graph u_lim (intoUniversal
             ⟨DM.addMarks P.val r w hw, stable_addMarks P w hw⟩))
           (1 / ((k : ℝ) + 1))) := by
  intro r
  induction r with
  | zero =>
    intro w hw
    have hfin0 : ∀ a : Fin m, finSumFinEquiv (Sum.inl a : Fin m ⊕ Fin 0) = a := fun a => by
      apply Fin.ext
      rw [finSumFinEquiv_apply_left]
      rfl
    have hz : ∀ k, legalMarks (C k).val.curve.ν
        (Sum.elim (C k).val.mark (Fin.elim0 : Fin 0 → (C k).val.curve.C) ∘ finSumFinEquiv.symm) := by
      intro k
      have heq : Sum.elim (C k).val.mark (Fin.elim0 : Fin 0 → (C k).val.curve.C) ∘
          finSumFinEquiv.symm = (C k).val.mark := by
        funext i
        obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := m) (n := 0)).surjective i
        cases z with
        | inl a =>
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          rw [hfin0 a]
        | inr b => exact Fin.elim0 b
      rw [heq]
      exact (C k).val.legal
    refine ⟨id, fun _ => Fin.elim0, hz, strictMono_id, fun k => ?_⟩
    have hCk : ∀ x : (C k).val.curve.C,
        intoUniversal ⟨DM.addMarks (C k).val 0 Fin.elim0 (hz k),
          stable_addMarks (C k) Fin.elim0 (hz k)⟩ x = intoUniversal (C k) x := fun x =>
      intoUniversal_of_eq_mark (fun i => by
        obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := m) (n := 0)).surjective i
        cases z with
        | inl a =>
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          rw [hfin0 a]
        | inr b => exact Fin.elim0 b) x
    have hP : ∀ x : P.val.curve.C,
        intoUniversal ⟨DM.addMarks P.val 0 w hw, stable_addMarks P w hw⟩ x =
          intoUniversal P x := fun x =>
      intoUniversal_of_eq_mark (fun i => by
        obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := m) (n := 0)).surjective i
        cases z with
        | inl a =>
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          rw [hfin0 a]
        | inr b => exact Fin.elim0 b) x
    have hgC : graph (u k) (intoUniversal ⟨DM.addMarks (C k).val 0 Fin.elim0 (hz k),
        stable_addMarks (C k) Fin.elim0 (hz k)⟩) = graph (u k) (intoUniversal (C k)) := by
      ext p; simp [graph, hCk]
    have hgP : graph u_lim (intoUniversal ⟨DM.addMarks P.val 0 w hw,
        stable_addMarks P w hw⟩) = graph u_lim (intoUniversal P) := by
      ext p; simp [graph, hP]
    letI := D.product g (m + 0)
    dsimp only [id]
    rw [hgC, hgP]
    exact hclose k
  | succ r ih =>
    intro w hw
    let w_init : Fin r → P.val.curve.C := Fin.init w
    let y₀ : P.val.curve.C := w (Fin.last r)
    have hml := marks_legal hw
    have hw_init : legalMarks P.val.curve.ν (Sum.elim P.val.mark w_init ∘ finSumFinEquiv.symm) := by
      have hinj : Function.Injective w_init := hml.1.comp (Fin.castSucc_injective r)
      have hdisj : ∀ i j, P.val.mark i ≠ w_init j := fun i j => hml.2.1 i j.castSucc
      refine ⟨(P.val.legal.1.sum_elim hinj hdisj).comp finSumFinEquiv.symm.injective, fun idx => ?_⟩
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := m) (n := r)).surjective idx
      cases z with
      | inl a => simpa using P.val.legal.2 a
      | inr b => simpa [w_init, Fin.init] using hml.2.2 b.castSucc
    obtain ⟨φ₁, z₁, hz₁, hφ₁_mono, hclose₁⟩ := ih w_init hw_init
    let Pr : DM.StableMarked g (m + r) :=
      ⟨DM.addMarks P.val r w_init hw_init, stable_addMarks P w_init hw_init⟩
    have hRig_r : Subsingleton (DM.automorphismGroup (DM.markedRelation g (m + r)) Pr.val) :=
      rigid_addMarks P hRig w_init hw_init
    have hy₀ : y₀ ∉ Pr.val.curve.nodes := hml.2.2 (Fin.last r)
    have hy₀m : y₀ ∉ Set.range Pr.val.mark := by
      rintro ⟨idx, hidx⟩
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := m) (n := r)).surjective idx
      cases z with
      | inl a =>
        exact hml.2.1 a (Fin.last r) (by simpa [Pr, DM.addMarks, y₀] using hidx)
      | inr b =>
        have h : w b.castSucc = w (Fin.last r) := by
          simpa [Pr, DM.addMarks, w_init, Fin.init, y₀] using hidx
        exact (Fin.castSucc_lt_last b).ne (hml.1 h)
    let Cr : ℕ → DM.StableMarked g (m + r) := fun k =>
      ⟨DM.addMarks (C (φ₁ k)).val r (z₁ k) (hz₁ k), stable_addMarks (C (φ₁ k)) (z₁ k) (hz₁ k)⟩
    obtain ⟨K₀, z_last, hz_last, hclose_ev⟩ :=
      add_one_graph_tendsto D hDM hReord Pr hRig_r u_lim hu_lim y₀ hy₀ hy₀m Cr
        (fun k => u (φ₁ k)) hclose₁
    letI : MetricSpace (X × DM.PointedClasses g (m + r + 1)) := D.product g (m + r + 1)
    obtain ⟨χ, hχ_mono, hχ_rate⟩ := extract_rate hclose_ev
    let φ : ℕ → ℕ := fun k => φ₁ (χ k + K₀)
    have hφ_mono : StrictMono φ :=
      hφ₁_mono.comp ((strictMono_id.add_const K₀).comp hχ_mono)
    let z : ∀ k, Fin (r + 1) → (C (φ k)).val.curve.C := fun k =>
      Fin.snoc (α := fun _ => (C (φ k)).val.curve.C) (z₁ (χ k + K₀)) (z_last (χ k))
    have hz : ∀ k, legalMarks (C (φ k)).val.curve.ν
        (Sum.elim (C (φ k)).val.mark (z k) ∘ finSumFinEquiv.symm) := fun k =>
      legalMarks_snoc (Cr (χ k + K₀)).property (z_last (χ k))
        (hz_last (χ k)).1 (hz_last (χ k)).2
    refine ⟨φ, z, hz, hφ_mono, fun k => ?_⟩
    have hsnoc_w : Fin.snoc (α := fun _ => P.val.curve.C) w_init y₀ = w := Fin.snoc_init_self w
    have hP_val : DM.addMarks P.val (r + 1) w hw = addMark Pr y₀ hy₀ hy₀m := by
      have h1 := addMarks_snoc_eq_addMark Pr.property y₀ hy₀ hy₀m (by rwa [hsnoc_w])
      simpa only [hsnoc_w] using h1
    have hC_val : DM.addMarks (C (φ k)).val (r + 1) (z k) (hz k) =
        addMark (Cr (χ k + K₀)) (z_last (χ k)) (hz_last (χ k)).1 (hz_last (χ k)).2 :=
      addMarks_snoc_eq_addMark (Cr (χ k + K₀)).property (z_last (χ k))
        (hz_last (χ k)).1 (hz_last (χ k)).2 (hz k)
    have hP_m : (DM.addMarks P.val (r + 1) w hw).mark = (addMark Pr y₀ hy₀ hy₀m).mark := by
      injection hP_val
    have hC_m : (DM.addMarks (C (φ k)).val (r + 1) (z k) (hz k)).mark =
        (addMark (Cr (χ k + K₀)) (z_last (χ k)) (hz_last (χ k)).1 (hz_last (χ k)).2).mark := by
      injection hC_val
    have hP_eq : ∀ x : P.val.curve.C,
        intoUniversal ⟨DM.addMarks P.val (r + 1) w hw, stable_addMarks P w hw⟩ x =
        intoUniversal ⟨addMark Pr y₀ hy₀ hy₀m, stable_addMark Pr y₀ hy₀ hy₀m⟩ x := fun x =>
      intoUniversal_of_eq_mark (congrFun hP_m) x
    have hC_eq : ∀ x : (C (φ k)).val.curve.C,
        intoUniversal ⟨DM.addMarks (C (φ k)).val (r + 1) (z k) (hz k),
          stable_addMarks (C (φ k)) (z k) (hz k)⟩ x =
        intoUniversal ⟨addMark (Cr (χ k + K₀)) (z_last (χ k)) (hz_last (χ k)).1 (hz_last (χ k)).2,
          stable_addMark (Cr (χ k + K₀)) (z_last (χ k)) (hz_last (χ k)).1 (hz_last (χ k)).2⟩ x :=
      fun x => intoUniversal_of_eq_mark (congrFun hC_m) x
    have hgC : graph (u (φ k)) (intoUniversal ⟨DM.addMarks (C (φ k)).val (r + 1) (z k) (hz k),
        stable_addMarks (C (φ k)) (z k) (hz k)⟩) =
        graph (u (φ k)) (intoUniversal
          ⟨addMark (Cr (χ k + K₀)) (z_last (χ k)) (hz_last (χ k)).1 (hz_last (χ k)).2,
            stable_addMark (Cr (χ k + K₀)) (z_last (χ k)) (hz_last (χ k)).1 (hz_last (χ k)).2⟩) := by
      ext q; simp [graph, hC_eq]
    have hgP : graph u_lim (intoUniversal ⟨DM.addMarks P.val (r + 1) w hw,
        stable_addMarks P w hw⟩) =
        graph u_lim (intoUniversal ⟨addMark Pr y₀ hy₀ hy₀m, stable_addMark Pr y₀ hy₀ hy₀m⟩) := by
      ext q; simp [graph, hP_eq]
    rw [hgC, hgP]
    exact hχ_rate k

end IteratedAddMarks

/-! ### Part 3: Main theorem -/

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      ∀ S : Bubbling.Marked D a, S.Rigid → ∀ T : Bubbling.LimitMap S,
      ∀ (b : StableMap J β g n) (p : S.C.val.curve.C → b.domain.curve.C),
        DM.Contraction
          (ImplicitAtlas.Impl.Full.GW.GromovSeparated.restrictMarks S.C.val (Fin.castAddEmb S.ℓ))
          b.domain p →
        (∀ z, T.u z = b.u (p z)) →
        ∃ (ρ : DM.Rigidification b.domain)
          (w : Fin ρ.ℓ → S.C.val.curve.C)
          (hw : legalMarks S.C.val.curve.ν (Sum.elim S.C.val.mark w ∘ finSumFinEquiv.symm))
          (hCw : DM.IsStable (DM.markedRelation g ((n + S.ℓ) + ρ.ℓ))
            (DM.addMarks S.C.val ρ.ℓ w hw))
          (φ : ℕ → ℕ)
          (M_marks : ∀ k, ExtraMarks (a (S.idx (T.ψ (φ k)))) ρ.ℓ)
          (hz : ∀ k, legalMarks (a (S.idx (T.ψ (φ k)))).domain.curve.ν
            (Sum.elim (S.L (T.ψ (φ k))).curve.val.mark (M_marks k).y ∘ finSumFinEquiv.symm))
          (hLz : ∀ k, DM.IsStable (DM.markedRelation g ((n + S.ℓ) + ρ.ℓ))
            (DM.addMarks (S.L (T.ψ (φ k))).curve.val ρ.ℓ (M_marks k).y (hz k))),
          DM.stableRange g (n + ρ.ℓ) ∧
          StrictMono φ ∧
          DM.Contraction
            (ImplicitAtlas.Impl.Full.GW.GromovSeparated.restrictMarks
              (DM.addMarks S.C.val ρ.ℓ w hw)
              (finSumFinEquiv.symm.toEmbedding.trans
                ((Function.Embedding.sumMap (Fin.castAddEmb S.ℓ)
                  (Function.Embedding.refl (Fin ρ.ℓ))).trans
                  finSumFinEquiv.toEmbedding)))
            (rigidCentre b ρ).curve.val p ∧
          (letI := D.product g ((n + S.ℓ) + ρ.ℓ)
           ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
             graphClose
               (graph (a (S.idx (T.ψ (φ k)))).u
                 (intoUniversal
                   ⟨DM.addMarks (S.L (T.ψ (φ k))).curve.val ρ.ℓ (M_marks k).y (hz k), hLz k⟩))
               (graph T.u (intoUniversal ⟨DM.addMarks S.C.val ρ.ℓ w hw, hCw⟩)) ε) := by
  classical
  intro E X _ _ _ _ M D hDM hReord J β g n _ _ a S hRig T b p hp hu
  -- Step 1: Extract the uncollapsed section `j` of `p` and build a rigidification `ρ` of `b.domain`
  -- whose lift `w = ν ∘ j ∘ fb` avoids all branch points and marks of `S.C.val`.
  obtain ⟨_, _, S_col, f, j, hS_col, _, _, _, hfj, hjf⟩ := contr_of_contraction hp
  have hj_inj : Function.Injective j := fun y₁ y₂ h => by
    rw [← (hfj y₁).2, ← (hfj y₂).2, h]
  have hB_fin : (j ⁻¹' bad S.C.val).Finite :=
    (finite_bad S.C.val).preimage hj_inj.injOn
  obtain ⟨Fb, hFb_disj⟩ := exists_family b.domain hB_fin.toFinset
  let fb : Fin Fb.pts.card → b.domain.curve.N := fun i => (Fb.pts.equivFin.symm i).1
  have hfb_inj : Function.Injective fb :=
    Subtype.val_injective.comp Fb.pts.equivFin.symm.injective
  have hfb_away : ∀ i, fb i ∉ bad b.domain := fun i => Fb.away _ (Fb.pts.equivFin.symm i).2
  have hfb_notB : ∀ i, j (fb i) ∉ bad S.C.val := fun i hbad =>
    Finset.disjoint_left.mp hFb_disj (Fb.pts.equivFin.symm i).2 (hB_fin.mem_toFinset.mpr hbad)
  let ρ : DM.Rigidification b.domain :=
    ⟨Fb.pts.card, fun i => b.domain.curve.ν (fb i),
      legal_of_points b.domain fb hfb_inj hfb_away,
      rigid_of_points b.domain fb hfb_inj hfb_away Fb fun x hx =>
        ⟨Fb.pts.equivFin ⟨x, hx⟩, by simp [fb]⟩⟩
  have hsr : DM.stableRange g (n + ρ.ℓ) := by
    change 2 * g + (n + Fb.pts.card) > 2
    have := Fb.three
    omega
  let w : Fin ρ.ℓ → S.C.val.curve.C := fun i => S.C.val.curve.ν (j (fb i))
  have hw : legalMarks S.C.val.curve.ν (Sum.elim S.C.val.mark w ∘ finSumFinEquiv.symm) :=
    legal_of_points S.C.val (j ∘ fb) (hj_inj.comp hfb_inj) hfb_notB
  have hCw : DM.IsStable (DM.markedRelation g ((n + S.ℓ) + ρ.ℓ)) (DM.addMarks S.C.val ρ.ℓ w hw) :=
    stable_addMarks S.C w hw
  have hpw : ∀ i, p (w i) = ρ.y i := fun i => by
    have h := (hjf (j (fb i)) (hfj (fb i)).1).2
    rw [(hfj (fb i)).2] at h
    exact h.symm
  -- Step 2: Prove `p` is a contraction after adding `w` on `S.C` and `ρ.y` on `b.domain`.
  let ι_keep : Fin (n + ρ.ℓ) ↪ Fin ((n + S.ℓ) + ρ.ℓ) :=
    finSumFinEquiv.symm.toEmbedding.trans
      ((Function.Embedding.sumMap (Fin.castAddEmb S.ℓ)
        (Function.Embedding.refl (Fin ρ.ℓ))).trans
        finSumFinEquiv.toEmbedding)
  have hmark_keep : ∀ (A : MarkedCurve g (n + S.ℓ)) (y : Fin ρ.ℓ → A.curve.C)
      (hy : legalMarks A.curve.ν (Sum.elim A.mark y ∘ finSumFinEquiv.symm)) (i : Fin (n + ρ.ℓ)),
      (restrictMarks (DM.addMarks A ρ.ℓ y hy) ι_keep).mark i =
        (Sum.elim (restrictMarks A (Fin.castAddEmb S.ℓ)).mark y ∘ finSumFinEquiv.symm) i := by
    intro A y hy i
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
    cases z with
    | inl i₀ =>
      simp [restrictMarks, DM.addMarks, ι_keep, Fin.castAddEmb]
    | inr j₀ =>
      simp [restrictMarks, DM.addMarks, ι_keep]
  have hw_restrict : legalMarks S.C.val.curve.ν
      (Sum.elim (restrictMarks S.C.val (Fin.castAddEmb S.ℓ)).mark w ∘ finSumFinEquiv.symm) := by
    have heq : Sum.elim (restrictMarks S.C.val (Fin.castAddEmb S.ℓ)).mark w ∘ finSumFinEquiv.symm =
        (restrictMarks (DM.addMarks S.C.val ρ.ℓ w hw) ι_keep).mark :=
      funext fun i => (hmark_keep S.C.val w hw i).symm
    rw [heq]
    exact (restrictMarks (DM.addMarks S.C.val ρ.ℓ w hw) ι_keep).legal
  have hnc_w : ∀ i (x : S.C.val.curve.N), S.C.val.curve.ν x = w i →
      ¬ Collapsed S.C.val.curve b.domain.curve p x := by
    intro i x hx
    have hxeq : x = j (fb i) := by
      by_contra hne
      exact hfb_notB i (Or.inl ⟨x, Ne.symm hne, hx.symm⟩)
    subst hxeq
    exact not_collapsed_of_section hS_col hjf (hfj (fb i)).1
  have hp_add : DM.Contraction
      (restrictMarks (DM.addMarks S.C.val ρ.ℓ w hw) ι_keep)
      (rigidCentre b ρ).curve.val p := by
    have h1 := contraction_addMarks hp w ρ.y hw_restrict ρ.hy hpw hnc_w
    let he := identIso (X := restrictMarks (DM.addMarks S.C.val ρ.ℓ w hw) ι_keep)
      hw_restrict (hmark_keep S.C.val w hw)
    have h2 := contraction_trans (DM.Contraction.iso he) h1
    have hcomp : p ∘ he.hom = p := funext fun _ => rfl
    rwa [hcomp] at h2
  -- Step 3: Extract a subsequence with rate `1 / (k + 1)` and iteratively add `ρ.ℓ` marks.
  obtain ⟨φ₀, hφ₀_mono, hφ₀_rate⟩ := by
    letI := D.product g (n + S.ℓ)
    exact extract_rate T.graph_tendsto
  obtain ⟨φ₁, z₁, hz₁, hφ₁_mono, hclose₁⟩ :=
    add_many_graph_tendsto D hDM hReord S.C hRig T.u T.cont
      (fun k => (S.L (T.ψ (φ₀ k))).curve)
      (fun k => (a (S.idx (T.ψ (φ₀ k)))).u)
      hφ₀_rate ρ.ℓ w hw
  -- Step 4: Use the forgetful map `F : PointedClasses g ((n + S.ℓ) + ρ.ℓ) → PointedClasses g (n + ρ.ℓ)`
  -- and `exists_eta_forbidding_unstable` to show `DM.addMarks (a_k).domain ρ.ℓ (z₁ k) _` is
  -- eventually stable.
  obtain ⟨⟨A, hA⟩, hcf⟩ := hDM
  have hDM' : ((∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
      DM.atlasComparison D.curves (A g k h) ∧ DM.lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves) :=
    ⟨⟨A, fun g k h => ⟨(hA g k h).2.1, (hA g k h).2.2.1⟩⟩, hcf⟩
  obtain ⟨hForget, hReorder⟩ := ChoiceForget.proved D.curves hDM' hReord
  obtain ⟨F, hF_cont, hF_real⟩ := exists_forgetful hForget hReorder
    (fun g k hk => (hA g k hk).2.2.1) hsr ι_keep
  let A_lim : DM.StableMarked g ((n + S.ℓ) + ρ.ℓ) := ⟨DM.addMarks S.C.val ρ.ℓ w hw, hCw⟩
  have hF_lim : ∀ x : S.C.val.curve.C,
      F (intoUniversal A_lim x) = intoUniversal (rigidCentre b ρ).curve (p x) := by
    obtain ⟨Tf, tf, htf, hFtf⟩ := hF_real A_lim
    obtain ⟨e, he⟩ := iso_of_contractions htf hp_add (Y := PUnit)
      (fun _ => PUnit.unit) (fun _ => PUnit.unit)
      (noConst_of_stable Tf _) (noConst_of_stable (rigidCentre b ρ).curve _) (fun _ => rfl)
    intro x
    rw [hFtf x, intoUniversal_iso Tf (rigidCentre b ρ).curve e (tf x), he x]
  have hF_img : (Prod.map id F) '' graph T.u (intoUniversal A_lim) = (rigidCentre b ρ).image := by
    ext q
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨p x, Prod.ext (hu x).symm (hF_lim x).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hp_add.onto y
      exact ⟨(T.u x, intoUniversal A_lim x), ⟨x, rfl⟩, Prod.ext (hu x) (hF_lim x)⟩
  obtain ⟨η, hη_pos, _, hη_forbid⟩ :=
    exists_eta_forbidding_unstable M D hcf J b ρ one_pos
  have hsr_big : DM.stableRange g ((n + S.ℓ) + ρ.ℓ) := by
    unfold DM.stableRange at hsr ⊢; omega
  have hcomp_big : @CompactSpace (DM.PointedClasses g ((n + S.ℓ) + ρ.ℓ))
      (D.curves.points g ((n + S.ℓ) + ρ.ℓ)).toUniformSpace.toTopologicalSpace :=
    (hA g ((n + S.ℓ) + ρ.ℓ) hsr_big).2.1.2.2.1
  obtain ⟨δ, hδ_pos, huc⟩ := exists_delta_of_continuous_prod M D hcomp_big F hF_cont hη_pos
  have hinv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hinv0.eventually (Iio_mem_nhds hδ_pos))
  -- Helper: legalMarks on `a_k.domain` for `z₁ k`.
  have hz_dom_mark : ∀ k (i : Fin (n + ρ.ℓ)),
      (restrictMarks (DM.addMarks (S.L (T.ψ (φ₀ (φ₁ k)))).curve.val ρ.ℓ (z₁ k) (hz₁ k))
        ι_keep).mark i =
      (Sum.elim (a (S.idx (T.ψ (φ₀ (φ₁ k))))).domain.mark (z₁ k) ∘ finSumFinEquiv.symm) i := by
    intro k i
    rw [hmark_keep]
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
    cases z with
    | inl i₀ =>
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      change Sum.elim (a (S.idx (T.ψ (φ₀ (φ₁ k))))).domain.mark (S.L (T.ψ (φ₀ (φ₁ k)))).y
        (finSumFinEquiv.symm (Fin.castAdd S.ℓ i₀)) = _
      rw [finSumFinEquiv_symm_apply_castAdd]
      simp
    | inr j₀ =>
      simp
  have hz_dom_legal : ∀ k, legalMarks (a (S.idx (T.ψ (φ₀ (φ₁ k))))).domain.curve.ν
      (Sum.elim (a (S.idx (T.ψ (φ₀ (φ₁ k))))).domain.mark (z₁ k) ∘ finSumFinEquiv.symm) := by
    intro k
    have heq : Sum.elim (a (S.idx (T.ψ (φ₀ (φ₁ k))))).domain.mark (z₁ k) ∘ finSumFinEquiv.symm =
        (restrictMarks (DM.addMarks (S.L (T.ψ (φ₀ (φ₁ k)))).curve.val ρ.ℓ (z₁ k) (hz₁ k))
          ι_keep).mark := funext fun i => (hz_dom_mark k i).symm
    rw [heq]
    exact (restrictMarks (DM.addMarks (S.L (T.ψ (φ₀ (φ₁ k)))).curve.val ρ.ℓ (z₁ k) (hz₁ k))
      ι_keep).legal
  have hstab_ge : ∀ k ≥ K₁, DM.IsStable (DM.markedRelation g (n + ρ.ℓ))
      (DM.addMarks (a (S.idx (T.ψ (φ₀ (φ₁ k))))).domain ρ.ℓ (z₁ k) (hz_dom_legal k)) := by
    intro k hk
    let ak := a (S.idx (T.ψ (φ₀ (φ₁ k))))
    let Ak : DM.StableMarked g ((n + S.ℓ) + ρ.ℓ) :=
      ⟨DM.addMarks (S.L (T.ψ (φ₀ (φ₁ k)))).curve.val ρ.ℓ (z₁ k) (hz₁ k),
        stable_addMarks (S.L (T.ψ (φ₀ (φ₁ k)))).curve (z₁ k) (hz₁ k)⟩
    have hclose_δ : letI := D.product g ((n + S.ℓ) + ρ.ℓ)
        graphClose (graph ak.u (intoUniversal Ak)) (graph T.u (intoUniversal A_lim)) δ := by
      letI := D.product g ((n + S.ℓ) + ρ.ℓ)
      have hlt : (1 : ℝ) / ((k : ℝ) + 1) < δ := hK₁ k hk
      exact ⟨fun x hx => let ⟨y, hy, hxy⟩ := (hclose₁ k).1 x hx; ⟨y, hy, hxy.trans hlt⟩,
             fun y hy => let ⟨x, hx, hyx⟩ := (hclose₁ k).2 y hy; ⟨x, hx, hyx.trans hlt⟩⟩
    have hclose_η : letI := D.product g (n + ρ.ℓ)
        graphClose ((Prod.map id F) '' graph ak.u (intoUniversal Ak))
          (rigidCentre b ρ).image η := by
      letI : MetricSpace (X × DM.PointedClasses g ((n + S.ℓ) + ρ.ℓ)) := D.product g ((n + S.ℓ) + ρ.ℓ)
      letI : MetricSpace (X × DM.PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
      rw [← hF_img]
      exact graphClose_image_of_uniform huc hclose_δ
    by_contra hns
    obtain ⟨Tk, tk, htk, hFtk⟩ := hF_real Ak
    let he_k : MarkedCurve.Iso (DM.addMarks ak.domain ρ.ℓ (z₁ k) (hz_dom_legal k))
        (restrictMarks Ak.val ι_keep) :=
      identIso (X := DM.addMarks ak.domain ρ.ℓ (z₁ k) (hz_dom_legal k))
        (restrictMarks Ak.val ι_keep).legal (fun i => (hz_dom_mark k i).symm)
    have htk' : DM.Contraction (DM.addMarks ak.domain ρ.ℓ (z₁ k) (hz_dom_legal k)) Tk.val tk := by
      have h := contraction_comp_iso he_k htk
      have hcomp : tk ∘ he_k.hom = tk := funext fun _ => rfl
      rwa [hcomp] at h
    have hstep : ∃ B₁ p₁ q, tk = q ∘ p₁ ∧
        DM.ContractsOne (DM.addMarks ak.domain ρ.ℓ (z₁ k) (hz_dom_legal k)) B₁ p₁ := by
      generalize ht_eq : tk = t' at htk' ⊢
      cases htk' with
      | iso e =>
        exact absurd (DM.IsStable.congr _
          (DM.markedIso_symm (DM.markedIso_iff_nonemptyIso.mpr ⟨e⟩)) Tk.property) hns
      | step hp₁ hq => exact ⟨_, _, _, rfl, hp₁⟩
    obtain ⟨B₁, p₁, q, htk_eq, hp₁⟩ := hstep
    obtain ⟨_, _, K, hK, hfib₁, _⟩ := hp₁
    -- `K` is also unstable in `ak.domain` (fewer marks).
    have hK_dom : DM.unstableRational ak.domain K := by
      have hsub : DM.specialOn ak.domain K ⊆
          DM.specialOn (DM.addMarks ak.domain ρ.ℓ (z₁ k) (hz_dom_legal k)) K := by
        rintro x ⟨hxK, hbr | ⟨i, hi⟩⟩
        · exact ⟨hxK, Or.inl hbr⟩
        · exact ⟨hxK, Or.inr ⟨finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin ρ.ℓ),
            by simpa [DM.addMarks] using hi⟩⟩
      exact ⟨hK.1, hK.2.1.subset hsub, (Set.ncard_le_ncard hsub hK.2.1).trans hK.2.2⟩
    obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe K
    let q₀ : DM.PointedClasses g (n + ρ.ℓ) := F (intoUniversal Ak (ak.domain.curve.ν x₀))
    refine hη_forbid ak K hK_dom q₀ fun x hx => ?_
    have hp₁_eq : p₁ (ak.domain.curve.ν x) = p₁ (ak.domain.curve.ν x₀) :=
      (hfib₁ _ _).mpr (Or.inr ⟨⟨x, hx, rfl⟩, ⟨x₀, hx₀, rfl⟩⟩)
    have hFx_eq : F (intoUniversal Ak (ak.domain.curve.ν x)) = q₀ := by
      dsimp only [q₀]
      rw [hFtk, hFtk, htk_eq, Function.comp_apply, Function.comp_apply, hp₁_eq]
    have hmem : (ak.u (ak.domain.curve.ν x), q₀) ∈
        (Prod.map id F) '' graph ak.u (intoUniversal Ak) :=
      ⟨(ak.u (ak.domain.curve.ν x), intoUniversal Ak (ak.domain.curve.ν x)),
        ⟨ak.domain.curve.ν x, rfl⟩, Prod.ext rfl hFx_eq⟩
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hclose_η.1 _ hmem
    exact ⟨v, hv⟩
  -- Step 5: Shift by `K₁` and assemble the final witnesses.
  let φ : ℕ → ℕ := fun k => φ₀ (φ₁ (k + K₁))
  have hφ_mono : StrictMono φ :=
    hφ₀_mono.comp (hφ₁_mono.comp (strictMono_id.add_const K₁))
  let M_marks : ∀ k, ExtraMarks (a (S.idx (T.ψ (φ k)))) ρ.ℓ := fun k =>
    ⟨z₁ (k + K₁), hz_dom_legal (k + K₁), hstab_ge (k + K₁) (Nat.le_add_left K₁ k)⟩
  let hz : ∀ k, legalMarks (a (S.idx (T.ψ (φ k)))).domain.curve.ν
      (Sum.elim (S.L (T.ψ (φ k))).curve.val.mark (M_marks k).y ∘ finSumFinEquiv.symm) :=
    fun k => hz₁ (k + K₁)
  let hLz : ∀ k, DM.IsStable (DM.markedRelation g ((n + S.ℓ) + ρ.ℓ))
      (DM.addMarks (S.L (T.ψ (φ k))).curve.val ρ.ℓ (M_marks k).y (hz k)) :=
    fun k => stable_addMarks (S.L (T.ψ (φ k))).curve (M_marks k).y (hz k)
  refine ⟨ρ, w, hw, hCw, φ, M_marks, hz, hLz, hsr, hφ_mono, hp_add, ?_⟩
  letI := D.product g ((n + S.ℓ) + ρ.ℓ)
  intro ε hε
  filter_upwards [(hinv0.comp (tendsto_add_atTop_nat K₁)).eventually (Iio_mem_nhds hε)] with k hk
  exact ⟨fun x hx => let ⟨y, hy, hxy⟩ := (hclose₁ (k + K₁)).1 x hx; ⟨y, hy, hxy.trans hk⟩,
         fun y hy => let ⟨x, hx, hyx⟩ := (hclose₁ (k + K₁)).2 y hy; ⟨x, hx, hyx.trans hk⟩⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyLift.Basic
end

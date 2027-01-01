import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Limit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism

/-! Two stable trajectories whose neighbourhood balls always meet have presented curves related
by an isomorphism which preserves the observations.  A common point of the balls gives one
trajectory close to both marked graphs; a pigeonhole argument over disjoint rigidifying families
keeps the two sets of auxiliary marks apart along a subsequence. -/

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF.TrajectoriesSplit (Genus0DMData)
open ImplicitAtlas.Impl.Full.GW.GromovSeparated

/-! ### Rigid markings containing disjoint rigidifying families -/

/-- A rigid marking of a presented curve which contains `N` disjoint rigidifying families. -/
theorem exists_family_marks {k : ℕ} {T : FloerCylinderTree k} (P : FloerCurvePresentation T)
    (N : ℕ) (hN : 0 < N) :
    ∃ (r : ℕ) (L : FloerAuxMarks T r), L.Rigid ∧
      ∃ (l : Fin N → ℕ) (κ : ∀ s, Fin (l s) ↪ Fin r), (∀ s, 0 < l s) ∧
        (∀ s, Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + l s))
          (restrictMarks L.markedCurve.val (sumEmb 2 (κ s))))) ∧
        ∀ s t i j, κ s i = κ t j → s = t := by
  obtain ⟨fam, hfam⟩ := exists_families P.marked N
  let S : Finset P.marked.curve.N := Finset.univ.biUnion fun s => (fam s).pts
  let f : Fin S.card → P.marked.curve.N := fun k => (S.equivFin.symm k).1
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  have hmem : ∀ s, ∀ x ∈ (fam s).pts, x ∈ S := fun s x hx =>
    Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, hx⟩
  have haway : ∀ k, f k ∉ bad P.marked := fun k => by
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 (S.equivFin.symm k).2
    exact (fam s).away _ hs
  have hfS : ∀ x (hx : x ∈ S), f (S.equivFin ⟨x, hx⟩) = x := fun x hx => by
    simp only [f, Equiv.symm_apply_apply]
  have hpos : 0 < S.card := by
    have h0 := (fam ⟨0, hN⟩).three
    have := Finset.card_le_card (show (fam ⟨0, hN⟩).pts ⊆ S from hmem _)
    omega
  have hrig := rigid_of_points P.marked f hf haway (fam ⟨0, hN⟩)
    (fun x hx => ⟨_, hfS x (hmem _ x hx)⟩)
  let L : FloerAuxMarks T S.card :=
    { positive := hpos
      presentation := P
      y := fun k => P.marked.curve.ν (f k)
      legal := legal_of_points P.marked f hf haway
      stable := by
        unfold DM.IsStable
        haveI := hrig
        infer_instance }
  let κ : ∀ s, Fin (fam s).pts.card ↪ Fin S.card := fun s =>
    ⟨fun j => S.equivFin ⟨((fam s).pts.equivFin.symm j).1,
        hmem s _ ((fam s).pts.equivFin.symm j).2⟩,
      fun i j h => by
        have h1 := congrArg Subtype.val (S.equivFin.injective h)
        exact (fam s).pts.equivFin.symm.injective (Subtype.ext h1)⟩
  have hfκ : ∀ s j, f (κ s j) = ((fam s).pts.equivFin.symm j).1 := fun s j => hfS _ _
  refine ⟨S.card, L, hrig, fun s => (fam s).pts.card, κ,
    fun s => lt_of_lt_of_le (by norm_num) (fam s).three, fun s => ?_, fun s t i j h => ?_⟩
  · have hg : Function.Injective (fun j => f (κ s j)) := hf.comp (κ s).injective
    have hga : ∀ j, f (κ s j) ∉ bad P.marked := fun j => haway _
    have h1 := rigid_of_points P.marked (fun j => f (κ s j)) hg hga (fam s) (fun x hx =>
      ⟨(fam s).pts.equivFin ⟨x, hx⟩, by simp only [hfκ, Equiv.symm_apply_apply]⟩)
    have h2 := restrict_addMarks (Γ := P.marked) (fun k => P.marked.curve.ν (f k))
      (legal_of_points P.marked f hf haway) (κ s) (legal_of_points P.marked _ hg hga)
    change Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + (fam s).pts.card))
      (restrictMarks (DM.addMarks P.marked S.card (fun k => P.marked.curve.ν (f k))
        (legal_of_points P.marked f hf haway)) (sumEmb 2 (κ s))))
    rw [h2]
    exact h1
  · have h1 : ((fam s).pts.equivFin.symm i).1 = ((fam t).pts.equivFin.symm j).1 :=
      congrArg Subtype.val (S.equivFin.injective h)
    refine hfam s t _ ((fam s).pts.equivFin.symm i).2 ?_
    rw [h1]
    exact ((fam t).pts.equivFin.symm j).2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n : ℕ} {σ : FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-! ### Common points of two balls -/

/-- Equal classes of stable trajectories are represented by isomorphic trajectories. -/
theorem iso_of_class_eq {c c' : StableTrajectory σ γm γp}
    (h : (Quot.mk _ c : FloerModuli σ γm γp) = Quot.mk _ c') :
    TrajectoryIso σ γm γp c.1 c'.1 := by
  have he : Equivalence (TrajectoryIso σ γm γp) := trajectoryIsoEquivalence σ γm γp
  have h' := congrArg
    (Quot.lift (fun d : StableTrajectory σ γm γp => TrajectoryIso σ γm γp c.1 d.1)
      (fun _ _ hde => propext ⟨fun h1 => he.trans h1 hde, fun h1 => he.trans h1 (he.symm hde)⟩)) h
  exact Eq.mp h' (he.refl c.1)

/-- A point common to two balls gives one trajectory close to both marked graphs. -/
theorem exists_step (D : GraphMetric (GraphSpace M n)) {a b : StableTrajectory σ γm γp}
    {ra rb : ℕ} (La : FloerAuxMarks a.1.2.tree ra) (Lb : FloerAuxMarks b.1.2.tree rb) {ε : ℝ}
    (h : ∃ x, x ∈ floerBall D a La ε ∧ x ∈ floerBall D b Lb ε) :
    ∃ (kc : ℕ) (c : FloerTrajectory σ γm γp kc) (K : FloerAuxMarks c.tree ra)
      (yM : Fin rb → K.presentation.marked.curve.C)
      (hMl : GW.legalMarks K.presentation.marked.curve.ν
        (Sum.elim K.presentation.marked.mark yM ∘ finSumFinEquiv.symm))
      (hMs : DM.IsStable (DM.markedRelation 0 (2+rb))
        (DM.addMarks K.presentation.marked rb yM hMl)),
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves ra)
          (c.toData.wholeGraph D K) (a.1.2.toData.wholeGraph D La) ε ∧
        metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves rb)
          (c.toData.wholeGraph D ⟨Lb.positive, K.presentation, yM, hMl, hMs⟩)
          (b.1.2.toData.wholeGraph D Lb) ε := by
  obtain ⟨x, ⟨c₁, h₁, K, hK⟩, ⟨c₂, h₂, K', hK'⟩⟩ := h
  have hiso := iso_of_class_eq (h₁.trans h₂.symm)
  obtain ⟨⟨k₁, t₁⟩, s₁⟩ := c₁
  obtain ⟨⟨k₂, t₂⟩, s₂⟩ := c₂
  obtain ⟨he, hf⟩ := hiso
  change k₁ = k₂ at he
  subst he
  have hf' : Nonempty (FloerTrajectory.Iso t₁ t₂) := hf
  obtain ⟨f⟩ := hf'
  have hK'' : metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves rb)
      (t₁.toData.wholeGraph D (pullAux f K.presentation K'))
      (b.1.2.toData.wholeGraph D Lb) ε := by
    rw [wholeGraph_pullAux]
    exact hK'
  exact ⟨_, t₁, K, (pullAux f K.presentation K').y, (pullAux f K.presentation K').legal,
    (pullAux f K.presentation K').stable, hK, hK''⟩

/-! ### The limit -/

variable [T2Space M] [CompactSpace (GraphSpace M n)] [T2Space (GraphSpace M n)]

/-- Trajectories whose balls always meet have isomorphic presented curves with the same
observations. -/
theorem exists_domain_map (D : GraphMetric (GraphSpace M n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    (hrigid : ∀ a : StableTrajectory σ γm γp,
      ∃ (r : ℕ) (L : FloerAuxMarks a.1.2.tree r), L.Rigid)
    (a b : StableTrajectory σ γm γp) :
    ∃ (ra rb : ℕ) (La : FloerAuxMarks a.1.2.tree ra) (Lb : FloerAuxMarks b.1.2.tree rb),
      La.Rigid ∧ Lb.Rigid ∧
      ((∀ ε > 0, ∃ x, x ∈ floerBall D a La ε ∧ x ∈ floerBall D b Lb ε) →
        ∃ e : MarkedCurve.Iso La.presentation.marked Lb.presentation.marked,
          ∀ q, Dom a.1.2 q → Dom b.1.2 (domMap La.presentation Lb.presentation e q) →
            obs a.1.2 q = obs b.1.2 (domMap La.presentation Lb.presentation e q)) := by
  obtain ⟨r₀, L₀, -⟩ := hrigid a
  obtain ⟨rb, Lb, hLb⟩ := hrigid b
  obtain ⟨ra, La, hLa, l, κ, hl, hκ, hdisj⟩ :=
    exists_family_marks L₀.presentation (rb + 1) (Nat.succ_pos _)
  refine ⟨ra, rb, La, Lb, hLa, hLb, fun h => ?_⟩
  have step := fun i : ℕ => exists_step D La Lb (h (1 / ((i:ℝ) + 1)) (by positivity))
  choose kc c K yM hMl hMs hK hM using step
  have pigeon : ∀ i, ∃ s : Fin (rb + 1), ∀ j m, (K i).y (κ s j) ≠ yM i m := by
    intro i
    by_contra hcon
    push_neg at hcon
    choose j m hm using hcon
    have hinj : Function.Injective m := by
      intro s t hst
      have h1 : (K i).y (κ s (j s)) = (K i).y (κ t (j t)) := by rw [hm s, hm t, hst]
      exact hdisj s t _ _ ((marks_legal (K i).legal).1 h1)
    have := Fintype.card_le_of_injective m hinj
    simp only [Fintype.card_fin] at this
    omega
  choose s hs using pigeon
  have hfreq : ∃ s₀, ∃ᶠ i in atTop, s i = s₀ := by
    by_contra hcon
    simp only [not_exists, Filter.not_frequently] at hcon
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 hcon).exists
    exact hi (s i) rfl
  obtain ⟨s₀, hfreq⟩ := hfreq
  obtain ⟨φ, hφ, hsφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hε : Tendsto (fun i => 1 / ((φ i : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0)).comp hφ.tendsto_atTop
  obtain ⟨e, -, he⟩ := iso_of_approx D hData hcf a.1.2 b.1.2 a.2 b.2 La Lb hLb (hl s₀) (κ s₀)
    (hκ s₀) (fun i => c (φ i)) (fun i => K (φ i)) (fun i => yM (φ i)) (fun i => hMl (φ i))
    (fun i => hMs (φ i)) (fun i => 1 / ((φ i : ℝ) + 1)) hε (fun i => hK (φ i))
    (fun i => hM (φ i))
    (fun i j m => by
      have h := hs (φ i)
      rw [hsφ i] at h
      exact h j m)
  exact ⟨e, he⟩

/-! ### Separation -/

omit [T2Space M] [CompactSpace (GraphSpace M n)] [T2Space (GraphSpace M n)] in
/-- The moduli space is Hausdorff as soon as trajectories whose rigid balls always meet are
isomorphic. -/
theorem t2Space_of_balls (D : GraphMetric (GraphSpace M n))
    (h : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D)
    (H : ∀ a b : StableTrajectory σ γm γp, ∃ (ra rb : ℕ) (La : FloerAuxMarks a.1.2.tree ra)
      (Lb : FloerAuxMarks b.1.2.tree rb), La.Rigid ∧ Lb.Rigid ∧
      ((∀ ε > 0, ∃ x, x ∈ floerBall D a La ε ∧ x ∈ floerBall D b Lb ε) →
        (Quot.mk _ a : FloerModuli σ γm γp) = Quot.mk _ b)) :
    @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D) := by
  letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  obtain ⟨ra, rb, La, Lb, hLa, hLb, hab⟩ := H a b
  by_contra hne
  refine hxy (hab fun ε hε => ?_)
  have ha := (h.presents a ra La hLa (floerBall D a La ε)).2 ⟨ε, hε, Set.Subset.rfl⟩
  have hb := (h.presents b rb Lb hLb (floerBall D b Lb ε)).2 ⟨ε, hε, Set.Subset.rfl⟩
  by_contra hx
  exact hne ⟨interior (floerBall D a La ε), interior (floerBall D b Lb ε), isOpen_interior,
    isOpen_interior, ha, hb, Set.disjoint_left.2 fun z h1 h2 =>
      hx ⟨z, interior_subset h1, interior_subset h2⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Stability
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.UniformBubbleConst

/-!
# Forbidding collapsed unstable bubble spheres under `wholeGraph` closeness

Proves:
1. `markPoint_injective` & `auxPointCurve_injective_of_rigid`.
2. `explicitWholeGraph_fiber_unique`: for a rigid `L'`, the projection
   `GraphSpace X n × DM.PointedClasses 0 (2 + r') → AN.AngleCircle × DM.PointedClasses 0 (2 + r')`
   is injective on `b.toData.wholeGraph D L'`.
3. `exists_eta_forbidding_bubble`: there is `η > 0` such that no stable trajectory `a` whose
   pushed-forward `wholeGraph` is `η`-close to `b`'s `wholeGraph` can have a bubble branch `c`
   with `≤ 2` incident nodes on which `F ∘ L.point` is constant.
-/

noncomputable section

set_option maxHeartbeats 600000

open scoped Classical Manifold Topology ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit

section ForbidCollapsedBubbles

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- `markPoint` is injective on `Fin (k + 1)`. -/
theorem markPoint_injective {k : ℕ} (T : AN.FloerCylinderTree k) :
    Function.Injective T.markPoint := by
  have hlt_ne : ∀ j₁ j₂ : Fin (k + 1), j₁ < j₂ → T.markPoint j₁ ≠ T.markPoint j₂ := by
    intro j₁ j₂ hlt h
    have hj1_lt : j₁.val < k := by change j₁.val < j₂.val at hlt; omega
    have h1 : T.markPoint j₁ = T.curveMk (T.negPoint ⟨j₁.val, hj1_lt⟩) := by
      have hcast : (⟨j₁.val, hj1_lt⟩ : Fin k).castSucc = j₁ := Fin.ext rfl
      exact (congrArg T.markPoint hcast.symm).trans (curveMk_negPoint_eq_markPoint T ⟨j₁.val, hj1_lt⟩).symm
    by_cases hj2_lt : j₂.val < k
    · have h2 : T.markPoint j₂ = T.curveMk (T.negPoint ⟨j₂.val, hj2_lt⟩) := by
        have hcast : (⟨j₂.val, hj2_lt⟩ : Fin k).castSucc = j₂ := Fin.ext rfl
        exact (congrArg T.markPoint hcast.symm).trans (curveMk_negPoint_eq_markPoint T ⟨j₂.val, hj2_lt⟩).symm
      rw [h1, h2, curveMk_eq_iff] at h
      rcases h with heq | hrel | hrel
      · have hi := T.main_injective (congrArg Prod.fst heq)
        have hv := congrArg Fin.val hi; dsimp at hv; change j₁.val < j₂.val at hlt; omega
      · rcases hrel with ⟨nd, h0, _⟩ | ⟨i, hi, hp, hn⟩
        · exact (T.ends_ne_bubbleNode ⟨j₁.val, hj1_lt⟩ nd 0).1 h0
        · have hi1 := T.main_injective (congrArg Prod.fst hp)
          have hsnd := congrArg Prod.snd hp; rw [hi1] at hsnd
          exact T.negEnd_ne_posEnd _ hsnd
      · rcases hrel with ⟨nd, h0, _⟩ | ⟨i, hi, hp, hn⟩
        · exact (T.ends_ne_bubbleNode ⟨j₂.val, hj2_lt⟩ nd 0).1 h0
        · have hi2 := T.main_injective (congrArg Prod.fst hp)
          have hsnd := congrArg Prod.snd hp; rw [hi2] at hsnd
          exact T.negEnd_ne_posEnd _ hsnd
    · have hj2_last : j₂ = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
      have hlast : (⟨k - 1, by have := T.one_le; omega⟩ : Fin k).succ = Fin.last k := by
        apply Fin.ext; dsimp [Fin.last]; have := T.one_le; omega
      have h2 : T.markPoint j₂ = T.curveMk (T.posPoint ⟨k - 1, by have := T.one_le; omega⟩) :=
        (congrArg T.markPoint (hj2_last.trans hlast.symm)).trans
          (curveMk_posPoint_eq_markPoint T ⟨k - 1, by have := T.one_le; omega⟩).symm
      rw [h1, h2, curveMk_eq_iff] at h
      rcases h with heq | hrel | hrel
      · have hi := T.main_injective (congrArg Prod.fst heq)
        have hsnd := congrArg Prod.snd heq; rw [hi] at hsnd
        exact T.negEnd_ne_posEnd _ hsnd
      · rcases hrel with ⟨nd, h0, _⟩ | ⟨i, hi, hp, hn⟩
        · exact (T.ends_ne_bubbleNode ⟨j₁.val, hj1_lt⟩ nd 0).1 h0
        · have hi1 := T.main_injective (congrArg Prod.fst hp)
          have hsnd := congrArg Prod.snd hp; rw [hi1] at hsnd
          exact T.negEnd_ne_posEnd _ hsnd
      · rcases hrel with ⟨nd, h0, _⟩ | ⟨i, hi, hp, hn⟩
        · exact (T.ends_ne_bubbleNode ⟨k - 1, by have := T.one_le; omega⟩ nd 0).2 h0
        · have hi2 := T.main_injective (congrArg Prod.fst hp)
          have hv := congrArg Fin.val hi2; dsimp at hv; omega
  intro j₁ j₂ h
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
  · exact absurd h (hlt_ne j₁ j₂ hlt)
  · rfl
  · exact absurd h.symm (hlt_ne j₂ j₁ hlt)

/-- For a rigid `L'`, `intoUniversal L'.markedCurve` is injective, so `auxPointCurve L'` is
injective on `T.Curve`. -/
theorem auxPointCurve_injective_of_rigid {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (hRig : L.Rigid) :
    Function.Injective (auxPointCurve L) := by
  intro w₁ w₂ h
  obtain ⟨e, he_iso, he_mark, he_pt⟩ := Quotient.exact h
  let u : DM.automorphismGroup (DM.markedRelation 0 (2 + r)) L.markedCurve.val := ⟨e, he_iso, he_mark⟩
  have hu1 : u = 1 := hRig.elim u 1
  have hx : e (L.presentation.curve.symm w₁) = L.presentation.curve.symm w₁ :=
    congrArg (fun g : DM.automorphismGroup (DM.markedRelation 0 (2 + r)) L.markedCurve.val =>
      g.val (L.presentation.curve.symm w₁)) hu1
  exact L.presentation.curve.symm.injective (hx.symm.trans he_pt)

omit [FiniteDimensional ℝ E] in
/-- For a rigid `L'`, any two points in `explicitWholeGraph b.toData L'` with the same
`AN.AngleCircle` and `DM.PointedClasses` coordinates are identical! -/
theorem explicitWholeGraph_fiber_unique {k r' : ℕ}
    (b : FloerTrajectory σ γm γp k) (L' : FloerAuxMarks b.tree r') (hRig : L'.Rigid)
    {z₁ z₂ : GraphSpace X n × DM.PointedClasses 0 (2 + r')}
    (hz₁ : z₁ ∈ explicitWholeGraph b.toData L') (hz₂ : z₂ ∈ explicitWholeGraph b.toData L')
    (ht : z₁.1.2.1 = z₂.1.2.1) (hq : z₁.2 = z₂.2) :
    z₁ = z₂ := by
  have hinj := auxPointCurve_injective_of_rigid L' hRig
  have hno_punc_mark : ∀ (q : b.tree.Preimage) (j : Fin (k + 1)),
      trajPunctured b.toData q → b.tree.curveMk q ≠ b.tree.markPoint j := by
    intro q j hqp heq
    by_cases hj : j.val < k
    · have hcast : (⟨j.val, hj⟩ : Fin k).castSucc = j := Fin.ext rfl
      have hmk : b.tree.markPoint j = b.tree.curveMk (b.tree.negPoint ⟨j.val, hj⟩) :=
        (congrArg b.tree.markPoint hcast.symm).trans (curveMk_negPoint_eq_markPoint b.tree ⟨j.val, hj⟩).symm
      rw [hmk, curveMk_eq_iff] at heq
      rcases heq with rfl | hrel | hrel
      · unfold trajPunctured AN.cylinderDomain AN.FloerCylinderTree.negPoint at hqp
        dsimp only [FloerTrajectory.toData] at hqp
        rw [b.tree.main_piece, if_pos rfl] at hqp
        exact hqp (Or.inl rfl)
      · rcases hrel with ⟨nd, _, h1⟩ | ⟨i, hi, rfl, _⟩
        · exact (b.tree.ends_ne_bubbleNode ⟨j.val, hj⟩ nd 1).1 h1
        · unfold trajPunctured AN.cylinderDomain AN.FloerCylinderTree.posPoint at hqp
          dsimp only [FloerTrajectory.toData] at hqp
          rw [b.tree.main_piece, if_pos rfl] at hqp
          exact hqp (Or.inr rfl)
      · rcases hrel with ⟨nd, h0, _⟩ | ⟨i, hi, hp, _⟩
        · exact (b.tree.ends_ne_bubbleNode ⟨j.val, hj⟩ nd 0).1 h0
        · have hi1 := b.tree.main_injective (congrArg Prod.fst hp)
          have hsnd := congrArg Prod.snd hp; rw [hi1] at hsnd
          exact b.tree.negEnd_ne_posEnd _ hsnd
    · have hj_last : j = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
      have hlast : (⟨k - 1, by have := b.tree.one_le; omega⟩ : Fin k).succ = Fin.last k := by
        apply Fin.ext; dsimp [Fin.last]; have := b.tree.one_le; omega
      have hmk : b.tree.markPoint j = b.tree.curveMk (b.tree.posPoint ⟨k - 1, by have := b.tree.one_le; omega⟩) :=
        (congrArg b.tree.markPoint (hj_last.trans hlast.symm)).trans
          (curveMk_posPoint_eq_markPoint b.tree ⟨k - 1, by have := b.tree.one_le; omega⟩).symm
      rw [hmk, curveMk_eq_iff] at heq
      rcases heq with rfl | hrel | hrel
      · unfold trajPunctured AN.cylinderDomain AN.FloerCylinderTree.posPoint at hqp
        dsimp only [FloerTrajectory.toData] at hqp
        rw [b.tree.main_piece, if_pos rfl] at hqp
        exact hqp (Or.inr rfl)
      · rcases hrel with ⟨nd, _, h1⟩ | ⟨i, hi, _, hn⟩
        · exact (b.tree.ends_ne_bubbleNode ⟨k - 1, by have := b.tree.one_le; omega⟩ nd 1).2 h1
        · have hi1 := b.tree.main_injective (congrArg Prod.fst hn)
          have hsnd := congrArg Prod.snd hn; rw [hi1] at hsnd
          exact (b.tree.negEnd_ne_posEnd _).symm hsnd
      · rcases hrel with ⟨nd, h0, _⟩ | ⟨i, hi, hp, _⟩
        · exact (b.tree.ends_ne_bubbleNode ⟨k - 1, by have := b.tree.one_le; omega⟩ nd 0).2 h0
        · have hi1 := b.tree.main_injective (congrArg Prod.fst hp)
          have hv := congrArg Fin.val hi1; dsimp at hv; omega
  rcases hz₁ with ⟨q₁, hq₁p, rfl⟩ | hz₁'
  · rcases hz₂ with ⟨q₂, hq₂p, rfl⟩ | hz₂'
    · have hcmk : b.tree.curveMk q₁ = b.tree.curveMk q₂ := hinj hq
      rw [curveMk_eq_iff] at hcmk
      rcases hcmk with rfl | hrel | hrel
      · rfl
      · rcases hrel with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
        · refine Prod.ext ?_ hq
          unfold trajObs AN.FloerSmoothBuilding.value
          dsimp only [FloerTrajectory.toData]
          have hpc := b.tree.bubbleNode_piece nd
          have hmp := b.building.map_node nd
          have hcyl := b.tree.cylinder_node nd
          rw [hmp, hcyl, hpc]
        · exfalso
          unfold trajPunctured AN.cylinderDomain AN.FloerCylinderTree.posPoint at hq₁p
          dsimp only [FloerTrajectory.toData] at hq₁p
          rw [b.tree.main_piece, if_pos rfl] at hq₁p
          exact hq₁p (Or.inr rfl)
      · rcases hrel with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
        · refine Prod.ext ?_ hq
          unfold trajObs AN.FloerSmoothBuilding.value
          dsimp only [FloerTrajectory.toData]
          have hpc := b.tree.bubbleNode_piece nd
          have hmp := b.building.map_node nd
          have hcyl := b.tree.cylinder_node nd
          rw [← hpc, ← hmp, ← hcyl]
        · exfalso
          unfold trajPunctured AN.cylinderDomain AN.FloerCylinderTree.posPoint at hq₂p
          dsimp only [FloerTrajectory.toData] at hq₂p
          rw [b.tree.main_piece, if_pos rfl] at hq₂p
          exact hq₂p (Or.inr rfl)
    · rw [Set.mem_iUnion] at hz₂'
      rcases hz₂' with ⟨j₂, t₂, rfl⟩
      exact absurd (hinj hq) (hno_punc_mark q₁ j₂ hq₁p)
  · rw [Set.mem_iUnion] at hz₁'
    rcases hz₁' with ⟨j₁, t₁, rfl⟩
    rcases hz₂ with ⟨q₂, hq₂p, rfl⟩ | hz₂'
    · exact absurd (hinj hq).symm (hno_punc_mark q₂ j₁ hq₂p)
    · rw [Set.mem_iUnion] at hz₂'
      rcases hz₂' with ⟨j₂, t₂, rfl⟩
      have hj : j₁ = j₂ := markPoint_injective b.tree (hinj hq)
      subst hj
      have ht' : t₁ = t₂ := ht
      subst ht'
      rfl

/-- Private type synonym for `GraphSpace X n` carrying `D.metric` without conflicting with
the product `TopologicalSpace` instance. -/
private def GraphSpaceD (X : Type) [TopologicalSpace X] (n : ℕ) : Type := GraphSpace X n

/-- Homeomorphism between `GraphSpaceD X n` (with `D.metric`) and `GraphSpace X n` (product topology). -/
private def graphSpaceDHomeo {X : Type} [TopologicalSpace X] {n : ℕ}
    (D : GraphMetric (GraphSpace X n)) :
    @Homeomorph (GraphSpaceD X n) (GraphSpace X n)
      (D.metric : MetricSpace (GraphSpace X n)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance :=
  letI : MetricSpace (GraphSpaceD X n) := (D.metric : MetricSpace (GraphSpace X n))
  { toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      rw [continuous_def]
      intro s hs
      change @IsOpen (GraphSpace X n) D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s
      rw [D.compatible]
      exact hs
    continuous_invFun := by
      rw [continuous_def]
      intro s hs
      change @IsOpen (GraphSpace X n) inferInstance s
      rw [← D.compatible]
      exact hs }

/-- There exists `η > 0` such that no stable trajectory `a` whose pushed-forward `wholeGraph` is
`η`-close to `b`'s `wholeGraph` (for a rigid `L'`) can have a bubble branch `c` with `≤ 2`
incident nodes on which `F ∘ L.point` is constant. -/
theorem exists_eta_forbidding_bubble
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (b : StableTrajectory σ γm γp) {r r' : ℕ}
    (L' : FloerAuxMarks b.1.2.tree r') (hRig : L'.Rigid)
    (F : DM.PointedClasses 0 ((2 + r) + r') → DM.PointedClasses 0 (2 + r')) :
    ∃ η > 0, ∀ (a : StableTrajectory σ γm γp)
      (L : FloerAuxMarks a.1.2.tree (r + r')),
      let Lcast : FloerAuxMarks a.1.2.tree (r + r') := L
      letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r')) :=
        FloerAuxMarks.productMetric D.metric D.curves r'
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r')
        ((Prod.map id (fun q => F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) q))) ''
          (a.1.2.toData.wholeGraph D Lcast))
        (b.1.2.toData.wholeGraph D L') η →
      ∀ (c : a.1.2.tree.Branch),
        c ≠ a.1.2.tree.main (a.1.2.tree.pieceOf c) →
        (incidentNodes a.1.2.tree c).card ≤ 2 →
        (∀ z₁ z₂ : AN.RiemannSphere,
          F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) (Lcast.point (c, z₁))) =
            F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) (Lcast.point (c, z₂)))) →
        False := by
  classical
  letI : CompactSpace X := M.compact
  letI : T2Space X := M.hausdorff
  letI : MetricSpace (DM.PointedClasses 0 (2 + r')) := D.curves.points 0 (2 + r')
  letI : MetricSpace (GraphSpaceD X n) := (D.metric : MetricSpace (GraphSpace X n))
  let toProd : GraphSpaceD X n ≃ₜ GraphSpace X n := graphSpaceDHomeo D
  haveI : CompactSpace AN.AngleCircle := angleCircleHomeoCircle.symm.compactSpace
  haveI : CompactSpace (AN.FloerSimplex n) := by
    rw [← isCompact_iff_compactSpace]
    have h1 : AN.floerSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      fun x hx i _ => hx.2 i
    have hclosed : IsClosed (AN.floerSimplex n) := by
      have hmono : IsClosed {x : Fin n → ℝ | Monotone x} := by
        have heq : {x : Fin n → ℝ | Monotone x} =
            ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j} := by
          ext x; simp [Monotone]
        rw [heq]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply i) (continuous_apply j)
      have hbd : IsClosed {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := by
        have heq : {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} =
            ⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j} ∩ {x : Fin n → ℝ | x j ≤ 1} := by
          ext x; simp
        rw [heq]
        exact isClosed_iInter fun j =>
          (isClosed_le continuous_const (continuous_apply j)).inter
            (isClosed_le (continuous_apply j) continuous_const)
      exact hmono.inter hbd
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed h1
  haveI : CompactSpace (GraphSpaceD X n) := toProd.symm.compactSpace
  -- Step 1: Lebesgue number `ρ > 0` for the open cover `{toProd ⁻¹' (U_x x ×ˢ univ)}` of `GraphSpaceD X n`.
  choose U_x hU_open hx_U hU_const using exists_small_nhds_bubble_const σ
  have hopen_cov : ∀ x : X, IsOpen (toProd ⁻¹' (U_x x ×ˢ (Set.univ : Set (AN.AngleCircle × AN.FloerSimplex n)))) :=
    fun x => ((hU_open x).prod isOpen_univ).preimage toProd.continuous
  have hcov : (Set.univ : Set (GraphSpaceD X n)) ⊆
      ⋃ x : X, toProd ⁻¹' (U_x x ×ˢ (Set.univ : Set (AN.AngleCircle × AN.FloerSimplex n))) :=
    fun g _ => Set.mem_iUnion.mpr ⟨(toProd g).1, hx_U (toProd g).1, trivial⟩
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen_cov hcov
  -- Step 2: `K := b.1.2.toData.wholeGraph D L'` as a compact subset of `GraphSpaceD X n × DM.PointedClasses 0 (2 + r')`.
  let K : Set (GraphSpaceD X n × DM.PointedClasses 0 (2 + r')) := b.1.2.toData.wholeGraph D L'
  have hK_eq : K = explicitWholeGraph b.1.2.toData L' :=
    wholeGraph_eq_union D hCF b.1.2.toData L'
  have hK_closed : IsClosed K := isClosed_closure
  have hK_comp : IsCompact K := by
    have hcont_pt : Continuous (fun q : b.1.2.tree.Preimage => L'.point q) :=
      (hCF 0 (2 + r') L'.markedCurve).comp (L'.presentation.curve.symm.continuous.comp continuous_quot_mk)
    have hcomp_im : IsCompact (Set.range fun q : b.1.2.tree.Preimage => L'.point q) := by
      rw [← Set.image_univ]; exact isCompact_univ.image hcont_pt
    have hsub : K ⊆ Set.univ ×ˢ Set.range (fun q : b.1.2.tree.Preimage => L'.point q) := by
      rw [hK_eq]
      rintro z (⟨q, _, rfl⟩ | hz)
      · exact ⟨trivial, q, rfl⟩
      · rw [Set.mem_iUnion] at hz
        rcases hz with ⟨j, t, rfl⟩
        obtain ⟨q, hq⟩ := Quotient.exists_rep (b.1.2.tree.markPoint j)
        exact ⟨trivial, q, by
          change auxPointCurve L' (b.1.2.tree.curveMk q) = auxPointCurve L' (b.1.2.tree.markPoint j)
          exact congrArg (auxPointCurve L') hq⟩
    exact (isCompact_univ.prod hcomp_im).of_isClosed_subset hK_closed hsub
  -- Step 3: Put a metric on `AN.AngleCircle` via `angleCircleHomeoCircle : AN.AngleCircle ≃ₜ Circle`.
  let dC : AN.AngleCircle → AN.AngleCircle → ℝ := fun t₁ t₂ =>
    dist (angleCircleHomeoCircle t₁) (angleCircleHomeoCircle t₂)
  have hdC_cont : Continuous (fun p : AN.AngleCircle × AN.AngleCircle => dC p.1 p.2) :=
    (angleCircleHomeoCircle.continuous.comp continuous_fst).dist
      (angleCircleHomeoCircle.continuous.comp continuous_snd)
  have hdC_eq_zero : ∀ t₁ t₂, dC t₁ t₂ = 0 ↔ t₁ = t₂ := fun t₁ t₂ => by
    simp [dC, dist_eq_zero, angleCircleHomeoCircle.injective.eq_iff]
  have hdC_tri : ∀ t₁ t₂ t₃, dC t₁ t₃ ≤ dC t₁ t₂ + dC t₂ t₃ := fun t₁ t₂ t₃ =>
    dist_triangle _ _ _
  -- Step 4: On compact `Bad = {(z₁, z₂) ∈ K × K | dist z₁.1 z₂.1 ≥ ρ / 2}`,
  -- `dC (toProd z₁.1).2.1 (toProd z₂.1).2.1 + dist z₁.2 z₂.2 > 0`, so it has a positive lower bound `δ₀ > 0`!
  let Bad : Set ((GraphSpaceD X n × DM.PointedClasses 0 (2 + r')) ×
      (GraphSpaceD X n × DM.PointedClasses 0 (2 + r'))) :=
    (K ×ˢ K) ∩ {p | ρ / 2 ≤ dist p.1.1 p.2.1}
  have hBad_comp : IsCompact Bad :=
    (hK_comp.prod hK_comp).of_isClosed_subset
      ((hK_closed.prod hK_closed).inter
        (isClosed_le continuous_const ((continuous_fst.comp continuous_fst).dist
          (continuous_fst.comp continuous_snd))))
      inter_subset_left
  let sep : ((GraphSpaceD X n × DM.PointedClasses 0 (2 + r')) ×
      (GraphSpaceD X n × DM.PointedClasses 0 (2 + r'))) → ℝ :=
    fun p => dC (toProd p.1.1).2.1 (toProd p.2.1).2.1 + dist p.1.2 p.2.2
  have hsep_cont : Continuous sep := by
    have hproj_t : Continuous (fun g : GraphSpaceD X n => (toProd g).2.1) :=
      (continuous_fst.comp continuous_snd).comp toProd.continuous
    exact (hdC_cont.comp ((hproj_t.comp (continuous_fst.comp continuous_fst)).prod_mk
      (hproj_t.comp (continuous_fst.comp continuous_snd)))).add
      ((continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd))
  have hδ₀_ex : ∃ δ₀ > 0, ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      dC (toProd z₁.1).2.1 (toProd z₂.1).2.1 + dist z₁.2 z₂.2 < δ₀ → dist z₁.1 z₂.1 < ρ / 2 := by
    by_cases hBad_ne : Bad.Nonempty
    · obtain ⟨p_min, hp_min_mem, hp_min⟩ := hBad_comp.exists_isMinOn hBad_ne hsep_cont.continuousOn
      have hpos : 0 < sep p_min := by
        have hnn : 0 ≤ sep p_min := add_nonneg dist_nonneg dist_nonneg
        refine lt_of_le_of_ne hnn (fun h0 => ?_)
        have h1 : dC (toProd p_min.1.1).2.1 (toProd p_min.2.1).2.1 = 0 := by
          have h0' : dC (toProd p_min.1.1).2.1 (toProd p_min.2.1).2.1 + dist p_min.1.2 p_min.2.2 = 0 := h0.symm
          have ha : 0 ≤ dC (toProd p_min.1.1).2.1 (toProd p_min.2.1).2.1 := dist_nonneg
          have hb : 0 ≤ dist p_min.1.2 p_min.2.2 := dist_nonneg
          linarith only [h0', ha, hb]
        have h2 : dist p_min.1.2 p_min.2.2 = 0 := by
          have h0' : dC (toProd p_min.1.1).2.1 (toProd p_min.2.1).2.1 + dist p_min.1.2 p_min.2.2 = 0 := h0.symm
          linarith only [h0', h1]
        have heq := explicitWholeGraph_fiber_unique b.1.2 L' hRig
          (hK_eq ▸ hp_min_mem.1.1) (hK_eq ▸ hp_min_mem.1.2)
          ((hdC_eq_zero _ _).mp h1) (dist_eq_zero.mp h2)
        have hd0 : dist p_min.1.1 p_min.2.1 = 0 := by
          change dist p_min.1.1 p_min.2.1 = 0
          rw [show p_min.1.1 = p_min.2.1 from congrArg Prod.fst heq, dist_self]
        have hge : ρ / 2 ≤ dist p_min.1.1 p_min.2.1 := hp_min_mem.2
        linarith only [hd0, hge, hρ_pos]
      refine ⟨sep p_min, hpos, fun z₁ hz₁ z₂ hz₂ hlt => ?_⟩
      by_contra hge
      push_neg at hge
      have hmem : (z₁, z₂) ∈ Bad := ⟨⟨hz₁, hz₂⟩, hge⟩
      have hle : sep p_min ≤ sep (z₁, z₂) := isMinOn_iff.mp hp_min (z₁, z₂) hmem
      exact not_le_of_gt hlt hle
    · rw [Set.not_nonempty_iff_eq_empty] at hBad_ne
      refine ⟨1, zero_lt_one, fun z₁ hz₁ z₂ hz₂ _ => ?_⟩
      by_contra hge
      push_neg at hge
      have hmem : (z₁, z₂) ∈ Bad := ⟨⟨hz₁, hz₂⟩, hge⟩
      rw [hBad_ne] at hmem; exact hmem
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hδ₀_ex
  -- Step 5: Uniform continuity of `g ↦ angleCircleHomeoCircle (toProd g).2.1` on compact `GraphSpaceD X n`
  -- gives `η₁ > 0` such that `dist g₁ g₂ < η₁ → dC (toProd g₁).2.1 (toProd g₂).2.1 < δ₀ / 4`!
  have hproj_t_cont : Continuous (fun g : GraphSpaceD X n => angleCircleHomeoCircle (toProd g).2.1) :=
    angleCircleHomeoCircle.continuous.comp ((continuous_fst.comp continuous_snd).comp toProd.continuous)
  have huc : UniformContinuous (fun g : GraphSpaceD X n => angleCircleHomeoCircle (toProd g).2.1) :=
    CompactSpace.uniformContinuous_of_continuous hproj_t_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := huc (δ₀ / 4) (by positivity)
  let η : ℝ := min (min (ρ / 4) (δ₀ / 4)) η₁
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) hη₁_pos
  refine ⟨η, hη_pos, fun a L hclose c hcb hcard hF_const => ?_⟩
  let i := a.1.2.tree.pieceOf c
  let F' : DM.PointedClasses 0 (2 + (r + r')) → DM.PointedClasses 0 (2 + r') :=
    fun q => F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) q)
  -- For EVERY `z : AN.RiemannSphere`, `(trajObs a (c, z), F' (L.point (c, z)))` is in the pushed-forward `wholeGraph`,
  -- hence within `η` of some `k z ∈ K`!
  have hmem_wg : ∀ z : AN.RiemannSphere,
      (trajObs a.1.2.toData (c, z), F' (L.point (c, z))) ∈
        (Prod.map id F') '' (a.1.2.toData.wholeGraph D L) := by
    intro z
    refine ⟨(trajObs a.1.2.toData (c, z), L.point (c, z)), ?_, rfl⟩
    rw [wholeGraph_eq_union D hCF a.1.2.toData L]
    left
    refine ⟨(c, z), ?_, rfl⟩
    unfold trajPunctured AN.cylinderDomain
    dsimp only [FloerTrajectory.toData]
    rw [if_neg hcb]; trivial
  have hex_k : ∀ z : AN.RiemannSphere, ∃ k ∈ K,
      dist ((toProd.symm (trajObs a.1.2.toData (c, z)), F' (L.point (c, z)))) k < η := fun z =>
    hclose.1 _ (hmem_wg z)
  choose k hk_mem hk_dist using hex_k
  let z_ref : AN.RiemannSphere := OnePoint.infty
  obtain ⟨x₀, hx₀_ball⟩ := hρ_ball (k z_ref).1 (Set.mem_univ _)
  have hu_in_U : ∀ z : AN.RiemannSphere, a.1.2.building.map i c z ∈ U_x x₀ := by
    intro z
    have hd_z : dist (toProd.symm (trajObs a.1.2.toData (c, z))) (k z).1 < η :=
      lt_of_le_of_lt (le_max_left _ _) (hk_dist z)
    have hq_z : dist (F' (L.point (c, z))) (k z).2 < η :=
      lt_of_le_of_lt (le_max_right _ _) (hk_dist z)
    have hd_ref : dist (toProd.symm (trajObs a.1.2.toData (c, z_ref))) (k z_ref).1 < η :=
      lt_of_le_of_lt (le_max_left _ _) (hk_dist z_ref)
    have hq_ref : dist (F' (L.point (c, z_ref))) (k z_ref).2 < η :=
      lt_of_le_of_lt (le_max_right _ _) (hk_dist z_ref)
    have ht_eq : (trajObs a.1.2.toData (c, z)).2.1 = (trajObs a.1.2.toData (c, z_ref)).2.1 := by
      dsimp only [trajObs, FloerTrajectory.toData]
      exact congrArg Prod.fst (cylinder_const_on_bubble a.1.2.tree i c rfl hcb z z_ref)
    have hF_eq_z : F' (L.point (c, z)) = F' (L.point (c, z_ref)) := hF_const z z_ref
    have hη_le_η₁ : η ≤ η₁ := min_le_right _ _
    have hη_le_δ : η ≤ δ₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hη_le_ρ : η ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hdC_1 : dC (toProd (k z).1).2.1 (trajObs a.1.2.toData (c, z)).2.1 < δ₀ / 4 :=
      hη₁ (by rw [dist_comm]; exact lt_of_lt_of_le hd_z hη_le_η₁)
    have hdC_2 : dC (trajObs a.1.2.toData (c, z_ref)).2.1 (toProd (k z_ref).1).2.1 < δ₀ / 4 :=
      hη₁ (lt_of_lt_of_le hd_ref hη_le_η₁)
    have hdC_kk : dC (toProd (k z).1).2.1 (toProd (k z_ref).1).2.1 < δ₀ / 2 := by
      have htri := hdC_tri (toProd (k z).1).2.1 (trajObs a.1.2.toData (c, z)).2.1 (toProd (k z_ref).1).2.1
      rw [ht_eq] at htri hdC_1
      linarith only [htri, hdC_1, hdC_2]
    have hq_kk : dist (k z).2 (k z_ref).2 < δ₀ / 2 := by
      have htri := dist_triangle_left (k z).2 (k z_ref).2 (F' (L.point (c, z_ref)))
      rw [hF_eq_z] at hq_z
      linarith only [htri, hq_z, hq_ref, hη_le_δ]
    have hkk_D : dist (k z).1 (k z_ref).1 < ρ / 2 :=
      hδ₀ (k z) (hk_mem z) (k z_ref) (hk_mem z_ref) (by linarith only [hdC_kk, hq_kk])
    have hobs_ball : toProd.symm (trajObs a.1.2.toData (c, z)) ∈ Metric.ball (k z_ref).1 ρ := by
      rw [Metric.mem_ball]
      have htri := dist_triangle (toProd.symm (trajObs a.1.2.toData (c, z))) (k z).1 (k z_ref).1
      linarith only [htri, hd_z, hkk_D, hη_le_ρ, hρ_pos]
    exact (hx₀_ball hobs_ball).1
  obtain ⟨hsmooth, hcr⟩ := bubble_isHolomorphic a.1.2 i c rfl hcb
  have hconst := hU_const x₀ _ (tameJAt σ _) rfl (a.1.2.building.map i c) hsmooth hcr hu_in_U
  exact not_isStable_of_const_unstable_bubble a.1.2 c hcb hcard hconst a.2

end ForbidCollapsedBubbles

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end

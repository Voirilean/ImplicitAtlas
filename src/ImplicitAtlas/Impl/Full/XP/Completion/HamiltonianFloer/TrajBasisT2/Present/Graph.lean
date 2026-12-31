import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

/-!
# The whole graph as a continuous image, and sequential criteria for graph closeness

The graph of a trajectory in `GraphSpace × universal curve` is the image of the closure `Gam` of
the graph of the observation over the punctured normalization. Hence limits of graph points carry
a preimage in the normalization together with a limit value.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Graph

/-! ### Sequential criteria -/

theorem graphClose_of_seq {Z : Type*} [MetricSpace Z] [CompactSpace Z] (S : ℕ → Set Z)
    {K : Set Z} (hK : IsClosed K)
    (hup : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : ℕ → Z, (∀ j, p j ∈ S (φ j)) →
      ∀ x, Tendsto p atTop (𝓝 x) → x ∈ K)
    (T : Set Z) (hT : K ⊆ closure T)
    (hlow : ∀ x ∈ T, ∃ p : ℕ → Z, (∀ᶠ m in atTop, p m ∈ S m) ∧ Tendsto p atTop (𝓝 x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, metricGraphClose (inferInstance : MetricSpace Z) (closure (S m)) K ε := by
  have h1 : ∀ᶠ m in atTop, ∀ y ∈ closure (S m), ∃ z ∈ K, dist y z < ε := by
    by_contra h
    rw [not_eventually] at h
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop h
    push_neg at hbad
    choose y hy hfar using hbad
    have hp : ∀ j : ℕ, ∃ p ∈ S (φ j), dist (y j) p < 1/((j:ℝ)+1) := fun j =>
      Metric.mem_closure_iff.1 (hy j) _ (by positivity)
    choose p hpS hpd using hp
    obtain ⟨x, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq (fun j => Set.mem_univ (p j))
    have hxK : x ∈ K := hup (φ ∘ ψ) (hφ.comp hψ) (p ∘ ψ) (fun j => hpS _) x hlim
    have hyx : Tendsto (y ∘ ψ) atTop (𝓝 x) := by
      refine hlim.congr_dist ?_
      have h0 : Tendsto (fun j => 1/((ψ j : ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) h0
      simp only [Function.comp_apply]
      rw [dist_comm]
      exact (hpd _).le
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 hyx ε hε).exists
    exact absurd (hfar (ψ j) x hxK) (not_le.2 hj)
  have h2 : ∀ᶠ m in atTop, ∀ z ∈ K, ∃ y ∈ closure (S m), dist z y < ε := by
    by_contra h
    rw [not_eventually] at h
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop h
    push_neg at hbad
    choose z hz hfar using hbad
    obtain ⟨w, hw, ψ, hψ, hlim⟩ := hK.isCompact.tendsto_subseq hz
    obtain ⟨x, hxT, hxw⟩ := Metric.mem_closure_iff.1 (hT hw) (ε/3) (by positivity)
    obtain ⟨p, hpS, hplim⟩ := hlow x hxT
    have hcomp := (hφ.comp hψ).tendsto_atTop
    have h3 := Metric.tendsto_nhds.1 hlim (ε/3) (by positivity)
    have h4 := Metric.tendsto_nhds.1 (hplim.comp hcomp) (ε/3) (by positivity)
    have h5 := hcomp.eventually hpS
    obtain ⟨j, hj3, hj4, hj5⟩ := (h3.and (h4.and h5)).exists
    simp only [Function.comp_apply] at hj3 hj4 hj5
    have hfar' := hfar (ψ j) (p (φ (ψ j))) (subset_closure hj5)
    have t := dist_triangle4 (z (ψ j)) w x (p (φ (ψ j)))
    have hj4' : dist x (p (φ (ψ j))) < ε/3 := by
      rw [dist_comm]
      exact hj4
    linarith
  filter_upwards [h1, h2] with m a b
  exact ⟨a, b⟩

theorem seq_of_graphClose {Z : Type*} [MetricSpace Z] (S : ℕ → Set Z) (K : Set Z)
    (h : ∀ θ > 0, ∀ᶠ m in atTop,
      metricGraphClose (inferInstance : MetricSpace Z) (closure (S m)) K θ)
    {x : Z} (hx : x ∈ K) :
    ∃ p : ℕ → Z, (∀ᶠ m in atTop, p m ∈ S m) ∧ Tendsto p atTop (𝓝 x) := by
  have hev : ∀ θ > 0, ∀ᶠ m in atTop, ∃ s ∈ S m, dist x s < θ := by
    intro θ hθ
    filter_upwards [h (θ/2) (by positivity)] with m hm
    obtain ⟨y, hy, hxy⟩ := hm.2 x hx
    obtain ⟨s, hs, hys⟩ := Metric.mem_closure_iff.1 hy (θ/2) (by positivity)
    exact ⟨s, hs, by linarith [dist_triangle x y s]⟩
  have hp : ∀ m : ℕ, ∃ p : Z, (S m).Nonempty →
      p ∈ S m ∧ dist x p < Metric.infDist x (S m) + 1/((m:ℝ)+1) := by
    intro m
    by_cases hm : (S m).Nonempty
    · have h0 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
      obtain ⟨y, hy, hlt⟩ := (Metric.infDist_lt_iff hm).1
        (show Metric.infDist x (S m) < Metric.infDist x (S m) + 1/((m:ℝ)+1) by linarith)
      exact ⟨y, fun _ => ⟨hy, hlt⟩⟩
    · exact ⟨x, fun h => absurd h hm⟩
  choose p hp using hp
  refine ⟨p, ?_, ?_⟩
  · filter_upwards [hev 1 one_pos] with m hm
    obtain ⟨s, hs, -⟩ := hm
    exact (hp m ⟨s, hs⟩).1
  · rw [Metric.tendsto_nhds]
    intro θ hθ
    have h1 : ∀ᶠ m : ℕ in atTop, 1/((m:ℝ)+1) < θ/2 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1, hev (θ/2) (by positivity)] with m hm hs
    obtain ⟨s, hs, hxs⟩ := hs
    have a := (hp m ⟨s, hs⟩).2
    have b := Metric.infDist_le_dist_of_mem (x := x) hs
    rw [dist_comm]
    linarith

theorem mem_of_graphClose_seq {Z : Type*} [MetricSpace Z] (S : ℕ → Set Z) {K : Set Z}
    (hK : IsClosed K)
    (h : ∀ θ > 0, ∀ᶠ m in atTop,
      metricGraphClose (inferInstance : MetricSpace Z) (closure (S m)) K θ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (p : ℕ → Z) (hp : ∀ j, p j ∈ S (φ j)) (x : Z)
    (hx : Tendsto p atTop (𝓝 x)) : x ∈ K := by
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro θ hθ
  have h1 := hφ.tendsto_atTop.eventually (h (θ/2) (by positivity))
  have h2 := Metric.tendsto_nhds.1 hx (θ/2) (by positivity)
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  obtain ⟨z, hz, hpz⟩ := hj1.1 (p j) (subset_closure (hp j))
  refine ⟨z, hz, ?_⟩
  have t := dist_triangle x (p j) z
  rw [dist_comm x (p j)] at t
  linarith

/-! ### The observation over the punctured normalization -/

instance instFactTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

instance instCompactFloerSimplex (n : ℕ) : CompactSpace (AN.FloerSimplex n) := by
  refine isCompact_iff_compactSpace.mp ?_
  have h1 : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsClosed {x : Fin n → ℝ | Monotone x} := by
    simp only [Monotone, Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) (continuous_apply b)
  have h3 : AN.floerSimplex n =
      (Set.univ.pi fun _ : Fin n => Set.Icc (0:ℝ) 1) ∩ {x | Monotone x} := by
    ext x
    simp only [AN.floerSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]
    exact and_comm
  rw [h3]
  exact h1.inter_right h2

theorem isOpen_cylinderDomain {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch) :
    IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i c) := by
  unfold AN.cylinderDomain
  split_ifs
  · exact ((Set.finite_singleton (T.posEnd i)).insert (T.negEnd i)).isClosed.isOpen_compl
  · exact isOpen_univ

theorem continuousOn_cylinder {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch)
    (hc : T.pieceOf c = i) :
    ContinuousOn (T.cylinder i c) (AN.cylinderDomain T.main T.negEnd T.posEnd i c) := by
  have h := (T.cylinder_holomorphic i c hc).continuousOn
  rw [continuousOn_iff_continuous_restrict] at h ⊢
  have h2 : Continuous (fun x : AN.cylinderDomain T.main T.negEnd T.posEnd i c =>
      (⟨(T.cylinder i c x.1).coord, AN.Cylinder.coord_ne_zero _⟩ : {z : ℂ // z ≠ 0})) :=
    h.subtype_mk _
  refine (continuous_ofC_on_nonzero.comp h2).congr fun x => ?_
  exact AN.Cylinder.ofC_coord _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

theorem t2_simplex (n : ℕ) : T2Space (AN.FloerSimplex n) := by
  refine ⟨fun x y h => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ y.1 i := by
    by_contra hc
    push_neg at hc
    exact h (Subtype.ext (funext hc))
  have hf : Continuous (fun z : AN.FloerSimplex n => z.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  have key : ∀ a b : AN.FloerSimplex n, a.1 i < b.1 i → ∃ u v : Set (AN.FloerSimplex n),
      IsOpen u ∧ IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ Disjoint u v := by
    intro a b hab
    obtain ⟨m, h1, h2⟩ := exists_between hab
    refine ⟨(fun z => z.1 i) ⁻¹' Set.Iio m, (fun z => z.1 i) ⁻¹' Set.Ioi m,
      isOpen_Iio.preimage hf, isOpen_Ioi.preimage hf, h1, h2, ?_⟩
    rw [Set.disjoint_left]
    intro z hz hz'
    exact lt_asymm (α := ℝ) hz hz'
  rcases lt_or_gt_of_ne hi with h1 | h1
  · exact key x y h1
  · obtain ⟨u, v, hu, hv, hx, hy, hd⟩ := key y x h1
    exact ⟨v, u, hv, hu, hy, hx, hd.symm⟩

theorem t2_graph (M : GW.ClosedSymplectic E X) (n : ℕ) : T2Space (GraphSpace X n) :=
  @Prod.t2Space X (AN.AngleCircle × AN.FloerSimplex n) _ M.hausdorff _
    (@Prod.t2Space AN.AngleCircle (AN.FloerSimplex n) _ t2Space_angleCircle _ (t2_simplex n))

theorem compact_graph (M : GW.ClosedSymplectic E X) (n : ℕ) : CompactSpace (GraphSpace X n) :=
  @instCompactSpaceProd X (AN.AngleCircle × AN.FloerSimplex n) _ _ M.compact
    (@instCompactSpaceProd AN.AngleCircle (AN.FloerSimplex n) _ _ (AddCircle.compactSpace (2 * Real.pi))
      (instCompactFloerSimplex n))

/-- The punctured normalization on which the observation is defined. -/
def dom {k : ℕ} (b : FloerTrajectory σ γm γp k) : Set b.tree.Preimage :=
  {q | q.2 ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd (b.tree.pieceOf q.1) q.1}

/-- The observation `(u, t, ℓ(s))`. -/
def val {k : ℕ} (b : FloerTrajectory σ γm γp k) (q : b.tree.Preimage) : GraphSpace X n :=
  (b.building.value q, (b.tree.cylinder (b.tree.pieceOf q.1) q.1 q.2).1,
    b.line.line (b.tree.pieceOf q.1) (b.tree.cylinder (b.tree.pieceOf q.1) q.1 q.2).2)

theorem isOpen_dom {k : ℕ} (b : FloerTrajectory σ γm γp k) : IsOpen (dom b) := by
  have h : dom b = ⋃ c : b.tree.Branch, ({c} : Set b.tree.Branch) ×ˢ
      AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd (b.tree.pieceOf c) c := by
    ext ⟨c, x⟩
    simp [dom]
  rw [h]
  exact isOpen_iUnion fun c => (isOpen_discrete _).prod (isOpen_cylinderDomain _ _ _)

theorem continuous_line {k : ℕ} (b : FloerTrajectory σ γm γp k) (i : Fin k) :
    Continuous (b.line.line i) :=
  continuous_induced_rng.2 (b.line.smooth i).continuous

theorem continuousAt_val {k : ℕ} (b : FloerTrajectory σ γm γp k) {q : b.tree.Preimage}
    (hq : q ∈ dom b) : ContinuousAt (val b) q := by
  obtain ⟨c, x⟩ := q
  have hD : AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd (b.tree.pieceOf c) c ∈ 𝓝 x :=
    (isOpen_cylinderDomain _ _ _).mem_nhds hq
  let f : AN.RiemannSphere → GraphSpace X n := fun y =>
    (b.building.map (b.tree.pieceOf c) c y, (b.tree.cylinder (b.tree.pieceOf c) c y).1,
      b.line.line (b.tree.pieceOf c) (b.tree.cylinder (b.tree.pieceOf c) c y).2)
  have hf : ContinuousAt f x := by
    have h1 := (b.building.map_smooth _ c rfl).continuousOn.continuousAt hD
    have h2 := (continuousOn_cylinder b.tree _ c rfl).continuousAt hD
    exact h1.prod (h2.fst.prod ((continuous_line b _).continuousAt.comp h2.snd))
  have he : val b =ᶠ[𝓝 ((c, x) : b.tree.Preimage)] fun p => f p.2 := by
    have h1 : ∀ᶠ p in 𝓝 ((c, x) : b.tree.Preimage), p.1 = c :=
      (continuous_fst.continuousAt (x := ((c, x) : b.tree.Preimage))).eventually
        ((isOpen_discrete ({c} : Set b.tree.Branch)).mem_nhds rfl)
    filter_upwards [h1] with p hp
    obtain ⟨d, y⟩ := p
    have hd : d = c := hp
    subst hd
    rfl
  exact (ContinuousAt.comp (g := f) (f := Prod.snd) (x := ((c, x) : b.tree.Preimage)) hf
    continuous_snd.continuousAt).congr he.symm

/-- The closure of the graph of the observation. -/
def Gam {k : ℕ} (b : FloerTrajectory σ γm γp k) : Set (b.tree.Preimage × GraphSpace X n) :=
  closure ((fun q => (q, val b q)) '' dom b)

theorem Gam_val {k : ℕ} (b : FloerTrajectory σ γm γp k) {q : b.tree.Preimage} {g : GraphSpace X n}
    (h : (q, g) ∈ Gam b) (hq : q ∈ dom b) : g = val b q := by
  haveI := t2_graph M n
  have hne : (𝓝[(fun q => (q, val b q)) '' dom b] (q, g)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 h
  have h1 : Tendsto (fun z : b.tree.Preimage × GraphSpace X n => z.2)
      (𝓝[(fun q => (q, val b q)) '' dom b] (q, g)) (𝓝 g) :=
    continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : b.tree.Preimage × GraphSpace X n => val b z.1)
      (𝓝[(fun q => (q, val b q)) '' dom b] (q, g)) (𝓝 (val b q)) :=
    (continuousAt_val b hq).tendsto.comp
      (continuous_fst.continuousAt.mono_left nhdsWithin_le_nhds)
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  refine eventually_nhdsWithin_of_forall ?_
  rintro _ ⟨p, _, rfl⟩
  rfl

theorem continuous_point (D : GraphMetric (GraphSpace X n)) (hfib : GW.ContinuousFibres D.curves)
    {k r : ℕ} {T : AN.FloerCylinderTree k} (L : FloerAuxMarks T r) :
    letI := D.curves.points 0 (2+r)
    Continuous L.point := by
  letI := D.curves.points 0 (2+r)
  exact (continuous_pointCurve D.curves hfib L).comp (continuous_curveMk T)

private theorem closure_prod_congr {Y Z : Type*} (t t' : TopologicalSpace Y) [TopologicalSpace Z]
    (h : t = t') (S : Set (Y × Z)) :
    @closure _ (@instTopologicalSpaceProd Y Z t _) S =
      @closure _ (@instTopologicalSpaceProd Y Z t' _) S := by
  rw [h]

theorem wholeGraph_eq_closure (D : GraphMetric (GraphSpace X n)) {k r : ℕ}
    (b : FloerTrajectory σ γm γp k) (L : FloerAuxMarks b.tree r) :
    letI := D.curves.points 0 (2+r)
    b.toData.wholeGraph D L = closure ((fun q => (val b q, L.point q)) '' dom b) := by
  letI := D.curves.points 0 (2+r)
  unfold FloerTrajectoryData.wholeGraph FloerAuxMarks.graph
  refine (closure_prod_congr _ _ D.compatible _).trans ?_
  refine congrArg closure ?_
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩

theorem wholeGraph_eq_image (D : GraphMetric (GraphSpace X n))
    (hfib : GW.ContinuousFibres D.curves) {k r : ℕ}
    (b : FloerTrajectory σ γm γp k) (L : FloerAuxMarks b.tree r) :
    b.toData.wholeGraph D L = (fun z => (z.2, L.point z.1)) '' Gam b := by
  have h1 := t2_graph M n
  have h1c := compact_graph M n
  letI := D.curves.points 0 (2+r)
  have h2 : @T2Space (DM.PointedClasses 0 (2+r))
      (D.curves.points 0 (2+r)).toUniformSpace.toTopologicalSpace := inferInstance
  haveI h3 : T2Space (GraphSpace X n × DM.PointedClasses 0 (2+r)) :=
    @Prod.t2Space _ _ _ h1 _ h2
  haveI h4 : CompactSpace (b.tree.Preimage × GraphSpace X n) :=
    @instCompactSpaceProd b.tree.Preimage (GraphSpace X n) _ _ inferInstance h1c
  have hL : Continuous L.point := continuous_point D hfib L
  let F : b.tree.Preimage × GraphSpace X n → GraphSpace X n × DM.PointedClasses 0 (2+r) :=
    fun z => (z.2, L.point z.1)
  have hF : Continuous F := continuous_snd.prod_mk (hL.comp continuous_fst)
  rw [wholeGraph_eq_closure D b L]
  show _ = F '' closure ((fun q => (q, val b q)) '' dom b)
  rw [← hF.isClosedMap.closure_image_eq_of_continuous hF, Set.image_image]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Graph

end

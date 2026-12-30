import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Pointed

/-! Only the marked fibres remain after applying the three convergences on punctured domains. -/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}

variable {A : DM.CurveCharts}

def Valid {k : ℕ} (T : AN.FloerCylinderTree k) (q : T.Preimage) : Prop :=
  q.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1) q.1

def coords {k : ℕ} (T : AN.FloerCylinderTree k) (q : T.Preimage) : AN.Cylinder :=
  T.cylinder (T.pieceOf q.1) q.1 q.2

def obs (S : FloerMarkedSeq D x) (m : ℕ) (q : (S.rep m).1.2.tree.Preimage) :
    GraphSpace X n × DM.PointedClasses 0 (2 + S.r) :=
  let a := (S.rep m).1.2
  ((a.building.value q, (coords a.tree q).1,
      a.line.line (a.tree.pieceOf q.1) (coords a.tree q).2), (S.L m).point q)

def obsLim (I : FloerInteriorLimit S Dom ML) (q : Dom.tree.Preimage) :
    GraphSpace X n × DM.PointedClasses 0 (2 + S.r) :=
  ((I.map (Dom.tree.pieceOf q.1) q.1 q.2, (coords Dom.tree q).1,
      ML.line.line (Dom.tree.pieceOf q.1) (coords Dom.tree q).2), Dom.L_lim.point q)

def raw (S : FloerMarkedSeq D x) (m : ℕ) :=
  {z | ∃ q, Valid (S.rep m).1.2.tree q ∧ z = obs S m q}

def rawLim (I : FloerInteriorLimit S Dom ML) :=
  {z | ∃ q, Valid Dom.tree q ∧ z = obsLim I q}

theorem obs_tendsto (I : FloerInteriorLimit S Dom ML)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (q : ∀ m, (S.rep (I.seq (φ m))).1.2.tree.Preimage)
    (hq : ∀ m, Valid (S.rep (I.seq (φ m))).1.2.tree (q m))
    (q₀ : Dom.tree.Preimage) (hv : Valid Dom.tree q₀)
    (hp : letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun m => (S.L (I.seq (φ m))).point (q m)) atTop (𝓝 (Dom.L_lim.point q₀))) :
    letI := D.curves.points 0 (2 + S.r)
    Tendsto (fun m => obs S (I.seq (φ m)) (q m)) atTop (𝓝 (obsLim I q₀)) := by
  letI := D.curves.points 0 (2 + S.r)
  let i := Dom.tree.pieceOf q₀.1
  have hi : q₀ ∈ Dom.tree.puncturedNorm i :=
    (Dom.tree.mem_cylinderDomain_iff i _ rfl _).mp hv
  have hx := I.value_tendsto i q₀ hi φ hφ q hq hp
  have ht := (Dom.punctured_tendsto i q₀ hi (ML.ψ₂ ∘ I.ψ₃ ∘ φ)
    (ML.ψ₂_mono.tendsto_atTop.comp (I.ψ₃_mono.tendsto_atTop.comp hφ)) q hq hp).2.1
  have hl := ML.punctured_morse_tendsto i q₀ hi (I.ψ₃ ∘ φ)
    (I.ψ₃_mono.tendsto_atTop.comp hφ) q hq hp
  exact (hx.prod_mk_nhds (ht.prod_mk_nhds hl)).prod_mk_nhds hp

/-- All observations over a fixed marked point have a subsequential limit in the
closure of the actual punctured graph. -/
def MarkCluster (I : FloerInteriorLimit S Dom ML) : Prop :=
  letI := D.curves.points 0 (2 + S.r)
  ∀ (j : Fin (Dom.k+1)) (φ : ℕ → ℕ), StrictMono φ →
  ∀ q : ∀ m, (S.rep (I.seq (φ m))).1.2.tree.Preimage,
    (∀ m, Valid (S.rep (I.seq (φ m))).1.2.tree (q m)) →
    Tendsto (fun m => (S.L (I.seq (φ m))).point (q m)) atTop (𝓝 (atMark Dom j)) →
    ∃ (z : GraphSpace X n × DM.PointedClasses 0 (2 + S.r)) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun m => obs S (I.seq (φ (ψ m))) (q (ψ m))) atTop (𝓝 z) ∧ z ∈ closure (rawLim I)

theorem graph_cluster (dm : Genus0DMData D.curves A) (I : FloerInteriorLimit S Dom ML)
    (hc : MarkCluster I) :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (φ : ℕ → ℕ), StrictMono φ →
    ∀ y : ℕ → GraphSpace X n × DM.PointedClasses 0 (2 + S.r),
      (∀ i, y i ∈ raw S (I.seq (φ i))) →
      ∃ z, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (y ∘ ψ) atTop (𝓝 z) ∧ z ∈ closure (rawLim I) := by
  letI := D.curves.points 0 (2 + S.r)
  intro φ hφ y hy
  unfold raw at hy
  simp only [Set.mem_setOf_eq] at hy
  choose q hq he using hy
  have ey : y = (fun m => obs S (I.seq (φ m)) (q m)) := funext he
  rw [ey]
  obtain ⟨q₀, ψ, hψ, hz⟩ := point_cluster dm Dom (I.seq_strictMono.comp hφ).tendsto_atTop q
  rcases point_cases Dom q₀ with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hpiece : Dom.tree.pieceOf q₀.1 = i := hi.1
    subst i
    have hv : Valid Dom.tree q₀ := (Dom.tree.mem_cylinderDomain_iff _ _ rfl _).mpr hi
    refine ⟨obsLim I q₀, ψ, hψ, ?_, subset_closure ⟨q₀, hv, rfl⟩⟩
    exact obs_tendsto I (hφ.comp hψ).tendsto_atTop (fun m => q (ψ m)) (fun m => hq (ψ m)) q₀ hv hz
  · rw [hj] at hz
    obtain ⟨z, α, hα, ht, hm⟩ := hc j (φ ∘ ψ) (hφ.comp hψ)
      (fun m => q (ψ m)) (fun m => hq (ψ m)) hz
    exact ⟨z, ψ ∘ α, hψ.comp hα, ht, hm⟩

theorem graph_approx (I : FloerInteriorLimit S Dom ML) :
    letI := D.curves.points 0 (2 + S.r)
    ∀ z ∈ rawLim I, ∃ y : ℕ → GraphSpace X n × DM.PointedClasses 0 (2 + S.r),
      (∀ m, y m ∈ raw S (I.seq m)) ∧ Tendsto y atTop (𝓝 z) := by
  rintro z ⟨q₀, hv, rfl⟩
  obtain ⟨q, hq, hp⟩ := Dom.exists_approx_of_subseq
    (ML.ψ₂_mono.comp I.ψ₃_mono).tendsto_atTop _ q₀
    ((Dom.tree.mem_cylinderDomain_iff _ _ rfl _).mp hv)
  refine ⟨fun m => obs S (I.seq m) (q m), fun m => ⟨q m, hq m, rfl⟩, ?_⟩
  exact obs_tendsto I tendsto_id q hq q₀ hv hp

theorem use_metric {Y : Type*} [t : TopologicalSpace Y]
    (d : MetricSpace Y) (hd : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t)
    (hcomp : CompactSpace Y)
    (A : ℕ → Set Y) (B : Set Y)
    (upper : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (y : ℕ → Y), (∀ i, y i ∈ A (φ i)) →
      ∃ (z : Y) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (y ∘ ψ) atTop (𝓝 z) ∧ z ∈ closure B)
    (lower : ∀ z ∈ B, ∃ y : ℕ → Y, (∀ i, y i ∈ A i) ∧ Tendsto y atTop (𝓝 z))
    (ε : ℝ) (hε : 0 < ε) :
    letI := d
    ∀ᶠ m in atTop, metricGraphClose d (@closure _ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (A m))
      (@closure _ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace B) ε := by
  subst t
  letI := d
  letI : FirstCountableTopology Y := ⟨fun _ => Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated⟩
  exact graphClose_of_cluster A B isClosed_closure.isCompact upper lower ε hε

theorem graph_close (dm : Genus0DMData D.curves A) (I : FloerInteriorLimit S Dom ML)
    (hc : MarkCluster I) (ε : ℝ) (hε : 0 < ε) :
    letI := FloerAuxMarks.productMetric D.metric D.curves S.r
    ∀ᶠ m in atTop, metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves S.r)
      ((S.rep (I.seq m)).1.2.toData.wholeGraph D (S.L (I.seq m)))
      (@closure _ (FloerAuxMarks.productMetric D.metric D.curves S.r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (rawLim I)) ε := by
  letI := D.curves.points 0 (2 + S.r)
  letI : CompactSpace (DM.PointedClasses 0 (2+S.r)) :=
    (dm.atlas S.r (by unfold DM.stableRange; have := S.r_pos; omega)).2.2.1
  letI : CompactSpace (GraphSpace X n) := TrajAction.MetricIndependence.compactSpace_graphSpace M n
  have htop := FloerAuxMarks.productMetric_topology D.metric D.curves S.r
  rw [D.compatible] at htop
  exact @use_metric (GraphSpace X n × DM.PointedClasses 0 (2+S.r)) inferInstance
    (FloerAuxMarks.productMetric D.metric D.curves S.r) htop inferInstance (fun m => raw S (I.seq m)) (rawLim I)
    (graph_cluster dm I hc) (graph_approx I) ε hε

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end


import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Orbits

/-! Identify marked graph fibres before assembling the uncapped limit on the fixed tree. -/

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

theorem compact_graph_limit (M : GW.ClosedSymplectic E X) (D : GraphMetric (GraphSpace X n))
    (f : ℕ → GraphSpace X n) : ∃ (z : GraphSpace X n) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Tendsto (f ∘ ψ) atTop (𝓝 z) := by
  have aux : ∀ {Y : Type} [t : TopologicalSpace Y] (d : MetricSpace Y),
      d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t →
      CompactSpace Y → ∀ g : ℕ → Y, ∃ (z : Y) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Tendsto (g ∘ ψ) atTop (𝓝 z) := by
    intro Y t d he hc g
    subst t
    letI := d
    letI : FirstCountableTopology Y :=
      ⟨fun _ => Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated⟩
    obtain ⟨z, -, ψ, hψ, hz⟩ := isCompact_univ.tendsto_subseq (fun i => Set.mem_univ (g i))
    exact ⟨z, ψ, hψ, hz⟩
  exact aux D.metric D.compatible (TrajAction.MetricIndependence.compactSpace_graphSpace M n) f

theorem match_value (dm : Genus0DMData D.curves A) (en : FloerEnergyFacts σ γm γp)
    (nc : S.NoConcentration) (I : FloerInteriorLimit S Dom ML)
    (j : Fin (Dom.k+1)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (q : ∀ m, (S.rep (I.seq (φ m))).1.2.tree.Preimage)
    (hq : ∀ m, Valid (S.rep (I.seq (φ m))).1.2.tree (q m))
    (hz : letI := D.curves.points 0 (2+S.r)
      Tendsto (fun m => (S.L (I.seq (φ m))).point (q m)) atTop (𝓝 (atMark Dom j)))
    (z : GraphSpace X n)
    (ht : Tendsto (fun m => (obs S (I.seq (φ m)) (q m)).1) atTop (𝓝 z))
    (a : X) (hfit : Fits I j z.2.1 a) : z.1 = a := by
  letI := D.curves.points 0 (2+S.r)
  obtain ⟨Rb, -, hb⟩ := bubble_neck dm ML nc en j
  refine rho_eq D fun ε hε => ?_
  obtain ⟨R,hR⟩ := hfit φ hφ _ ht.snd_nhds.fst_nhds ε hε
  have ht' := I.ψ₃_mono.tendsto_atTop.comp hφ
  have hd := deep_at_mark Dom j (ML.ψ₂_mono.tendsto_atTop.comp ht') q hq hz
  refine dist_limit_left D ht.fst_nhds tendsto_const_nhds ?_
  filter_upwards [ht'.eventually hb,hR,hd Rb,hd R] with m hm hr h1 h2
  change rho D ((S.rep (I.seq (φ m))).1.2.building.value (q m)) a < ε
  exact (congrArg (fun v => rho D v a) (hm _ (hq m) h1)).trans_lt (hr _ _ h2)

theorem mark_cluster (dm : Genus0DMData D.curves A) (en : FloerEnergyFacts σ γm γp)
    (nc : S.NoConcentration) (loc : FloerLocalFacts σ) (I : FloerInteriorLimit S Dom ML) :
    MarkCluster I := by
  letI := D.curves.points 0 (2+S.r)
  intro j φ hφ q hq hz
  obtain ⟨z,ψ,hψ,ht⟩ := compact_graph_limit M D (fun m => (obs S (I.seq (φ m)) (q m)).1)
  obtain ⟨γ,hγ⟩ := each_end dm nc loc I j
  obtain ⟨hfit,hmem⟩ := hγ z.2.1
  have hρ := (hφ.comp hψ).tendsto_atTop
  have hbase := hz.comp hψ.tendsto_atTop
  have hval := match_value dm en nc I j hρ (fun m => q (ψ m)) (fun m => hq (ψ m))
    hbase z ht _ hfit
  have hmor := ML.markPoint_morse_tendsto j (I.ψ₃ ∘ φ ∘ ψ)
    (I.ψ₃_mono.tendsto_atTop.comp hρ) (fun m => q (ψ m)) (fun m => hq (ψ m)) hbase
  refine ⟨_, ψ, hψ, ?_, hmem⟩
  rw [← hval]
  exact (ht.fst_nhds.prod_mk_nhds (ht.snd_nhds.fst_nhds.prod_mk_nhds hmor)).prod_mk_nhds hbase

theorem to_limit (dm : Genus0DMData D.curves A) (en : FloerEnergyFacts σ γm γp)
    (nc : S.NoConcentration) (loc : FloerLocalFacts σ) (I : FloerInteriorLimit S Dom ML) :
    Nonempty (FloerLimitData S) := by
  letI := D.curves.points 0 (2+S.r)
  choose γ hγ using each_end dm nc loc I
  have hf : (γ 0).loop = γm.loop := by
    funext t
    have h : Outside (0 : Fin (Dom.k+1)) atBot γm.angleLoop γm γp := Or.inl ⟨rfl,rfl,rfl⟩
    have he := fits_outer I h (hγ 0 (AN.unitCircleToAngle t)).1
    simpa only [UncappedOrbit.angleLoop, AN.FloerCappedOrbit.angleLoop,
      AddEquiv.symm_apply_apply] using he
  have hl : (γ (Fin.last Dom.k)).loop = γp.loop := by
    funext t
    have h : Outside (Fin.last Dom.k) atTop γp.angleLoop γm γp := Or.inr ⟨rfl,rfl,rfl⟩
    have he := fits_outer I h (hγ _ (AN.unitCircleToAngle t)).1
    simpa only [UncappedOrbit.angleLoop, AN.FloerCappedOrbit.angleLoop,
      AddEquiv.symm_apply_apply] using he
  have hn : ∀ i : Fin Dom.k, AN.TendstoLoopUniformly (limitVal I i)
      (γ i.castSucc).angleLoop atBot := by
    intro i
    obtain ⟨γ', h'⟩ := (end_orbits I loc i).1
    have e : Along i i.castSucc atBot := Or.inl ⟨rfl,rfl⟩
    have he : (γ i.castSucc).angleLoop = γ'.angleLoop := funext fun t =>
      fits_unique I e (hγ _ t).1 (fits_along dm nc loc I e t _ (loop_at h' t))
    exact he.symm ▸ h'
  have hp : ∀ i : Fin Dom.k, AN.TendstoLoopUniformly (limitVal I i)
      (γ i.succ).angleLoop atTop := by
    intro i
    obtain ⟨γ', h'⟩ := (end_orbits I loc i).2
    have e : Along i i.succ atTop := Or.inr ⟨rfl,rfl⟩
    have he : (γ i.succ).angleLoop = γ'.angleLoop := funext fun t =>
      fits_unique I e (hγ _ t).1 (fits_along dm nc loc I e t _ (loop_at h' t))
    exact he.symm ▸ h'
  let U : UncappedFloerTrajectory σ γm γp Dom.k :=
    ⟨Dom.tree, ML.line, γ, hf, hl, I.map, I.map_smooth, I.map_node, hn, hp,
      I.finite_energy, I.equation⟩
  exact ⟨⟨I.seq, I.seq_strictMono, Dom.k, U, Dom.L_lim, Dom.L_lim_rigid, Dom.base_eq,
    I.hasStable, graph_close dm I (mark_cluster dm en nc loc I)⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end


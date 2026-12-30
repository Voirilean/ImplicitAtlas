import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Deep
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cylinder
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

def mainQ {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (t : AN.AngleCircle) (s : ℝ) :
    T.Preimage := (T.main i, ((T.mainEquiv i).symm (t,s)).val)

theorem mainQ_valid {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (t : AN.AngleCircle) (s : ℝ) :
    Valid T (mainQ T i t s) := by
  unfold Valid mainQ
  simp only [T.main_piece]
  exact (mem_mainOpen T i _).mpr ((T.mainEquiv i).symm _).property

theorem mainQ_coords {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (t : AN.AngleCircle) (s : ℝ) :
    coords T (mainQ T i t s) = (t,s) := by
  simp only [coords, mainQ, T.main_piece]
  exact (T.mainEquiv i).apply_symm_apply _

def mainVal {k : ℕ} (a : FloerTrajectory σ γm γp k) (i : Fin k) : AN.Cylinder → X :=
  a.tree.mainCylinderMap a.building.map i

theorem energy_substrip {k : ℕ} (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (U : Set a.tree.Preimage) (V : Set ℝ)
    (hu : ∀ t s, s ∈ V → mainQ a.tree i t s ∈ U) :
    (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ V, ENNReal.ofReal
      (AN.floerEnergyDensity σ (a.line.line i)
        (fun r => mainVal a i ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤
      floerActivityOn σ a.toData U := by
  apply le_trans _ (le_add_right le_rfl : floerEnergyOn σ a.toData U ≤ _ + morseVariationOn σ a.toData U)
  unfold floerEnergyOn
  refine le_trans ?_ (le_add_right le_rfl)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => mainPieceFloerEnergyOn σ a.toData j U)
    (fun _ _ => bot_le) (Finset.mem_univ i))
  exact lintegral_mono_set (fun q hq => ⟨hq.1, hu _ q.2 hq.2⟩)

theorem deep_middle {k l : ℕ} {P : Fin k → Fin l} {s : Fin k → ℝ}
    {j : Fin (k+1)} {p : Fin l} {u v t R T : ℝ}
    (hu : Deep P s j (R+T+1) p u) (hv : Deep P s j (R+T+1) p v)
    (ht : t ∈ Set.Ioo (min u v - T - 1) (max u v + T + 1)) : Deep P s j R p t := by
  constructor
  · intro i hi
    refine ⟨(hu.1 i hi).1, fun he => ?_⟩
    have h := ht.1
    rcases le_total u v with hl | hl
    · rw [min_eq_left hl] at h
      linarith [(hu.1 i hi).2 he]
    · rw [min_eq_right hl] at h
      linarith [(hv.1 i hi).2 he]
  · intro i hi
    refine ⟨(hu.2 i hi).1, fun he => ?_⟩
    have h := ht.2
    rcases le_total u v with hl | hl
    · rw [max_eq_right hl] at h
      linarith [(hv.2 i hi).2 he]
    · rw [max_eq_left hl] at h
      linarith [(hu.2 i hi).2 he]

/-- A continuous separating distance on the target, induced by a fixed slice of the
ambient graph metric. -/
def rho (D : GraphMetric (GraphSpace X n)) (x y : X) : ℝ :=
  @dist _ D.metric.toDist (x, 0, AN.FloerSimplex.vertex 0) (y, 0, AN.FloerSimplex.vertex 0)

theorem rho_self (D : GraphMetric (GraphSpace X n)) (x : X) : rho D x x = 0 :=
  @dist_self _ D.metric.toPseudoMetricSpace _

theorem rho_symm (D : GraphMetric (GraphSpace X n)) (x y : X) : rho D x y = rho D y x :=
  @dist_comm _ D.metric.toPseudoMetricSpace _ _

theorem rho_tri (D : GraphMetric (GraphSpace X n)) (x y z : X) :
    rho D x z ≤ rho D x y + rho D y z :=
  @dist_triangle _ D.metric.toPseudoMetricSpace _ _ _

theorem rho_cont (D : GraphMetric (GraphSpace X n)) :
    Continuous (fun p : X × X => rho D p.1 p.2) := by
  have hc : @Continuous X (GraphSpace X n) _
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun x => (x, 0, AN.FloerSimplex.vertex 0)) := by
    rw [D.compatible]
    exact continuous_id.prod_mk continuous_const
  have aux : ∀ {Y : Type} [MetricSpace Y] (f : X → Y), Continuous f →
      Continuous (fun p : X × X => dist (f p.1) (f p.2)) :=
    fun f hf => (hf.comp continuous_fst).dist (hf.comp continuous_snd)
  exact @aux _ D.metric _ hc

theorem rho_eq (D : GraphMetric (GraphSpace X n)) {a b : X}
    (h : ∀ ε : ℝ, 0 < ε → rho D a b ≤ ε) : a = b := by
  have he : rho D a b ≤ 0 := le_of_forall_pos_le_add fun ε he => by simpa using h ε he
  letI := D.metric
  exact congrArg Prod.fst (dist_le_zero.mp he)

theorem neck_osc (dm : Genus0DMData D.curves A) (ML : FloerMorseLimit S Dom)
    (nc : S.NoConcentration) (loc : FloerLocalFacts σ)
    (j : Fin (Dom.k+1)) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m in atTop,
      let a := (S.rep (ML.seq m)).1.2
      ∀ (p : Fin (S.rep (ML.seq m)).1.1) (u v : ℝ),
        Deep (Dom.pieceIdx (ML.ψ₂ m)) (Dom.sShift (ML.ψ₂ m)) j R p u →
        Deep (Dom.pieceIdx (ML.ψ₂ m)) (Dom.sShift (ML.ψ₂ m)) j R p v →
        ∀ t, rho D (mainVal a p (t,u)) (mainVal a p (t,v)) < ε := by
  letI := D.curves.points 0 (2 + S.r)
  obtain ⟨δ, W, hδ, hw, hv, h, -⟩ := loc.breakingNeck (ML.line.vertex j)
  obtain ⟨d, hd, ha⟩ := nc (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨R,hR,hr⟩ := neck_uniform dm ML j d hd W hw hv
  let N : Set (X × X) := {p | rho D p.1 p.2 < ε/2}
  have hn : IsOpen N := isOpen_lt (rho_cont D) continuous_const
  have hs : Set.diagonal X ⊆ N := by
    rintro ⟨x,y⟩ (heq : x = y)
    subst y
    change rho D x x < ε/2
    rw [rho_self]
    exact half_pos he
  obtain ⟨T,hT,ht⟩ := h N hn hs
  refine ⟨R+T+1, by positivity, ?_⟩
  filter_upwards [hr, ML.seq_strictMono.tendsto_atTop.eventually ha] with m hm hn'
  intro a p u v hu hv' t
  let l := min u v - T - 1
  let r := max u v + T + 1
  have hq : ∀ t s, s ∈ Set.Ioo l r →
      dist ((S.L (ML.seq m)).point (mainQ a.tree p t s)) (atMark Dom j) < d ∧
      a.line.line p s ∈ W := by
    intro t s hst
    have hdq : DeepQ Dom (ML.ψ₂ m) j R (mainQ a.tree p t s) := by
      change Deep _ _ j R (a.tree.pieceOf (a.tree.main p)) (coords a.tree (mainQ a.tree p t s)).2
      rw [a.tree.main_piece, mainQ_coords]
      exact deep_middle hu hv' hst
    obtain ⟨h1,h2⟩ := hm _ (mainQ_valid a.tree p t s) hdq
    refine ⟨h1, ?_⟩
    change a.line.line (a.tree.pieceOf (a.tree.main p)) (coords a.tree (mainQ a.tree p t s)).2 ∈ W at h2
    rwa [a.tree.main_piece, mainQ_coords] at h2
  have hu' : u ∈ Set.Ioo (l+T) (r-T) := by
    unfold l r
    exact ⟨by linarith [min_le_left u v], by linarith [le_max_left u v]⟩
  have hv'' : v ∈ Set.Ioo (l+T) (r-T) := by
    unfold l r
    exact ⟨by linarith [min_le_right u v], by linarith [le_max_right u v]⟩
  obtain ⟨γ,hγ⟩ := ht l r (a.line.line p) (mainVal a p)
    (fun s hst => (hq 0 s hst).2) (rescaledPath _ _)
    (main_equation _ _ a.building.map a.building.map_smooth a.equation _ _)
    ((energy_substrip a p _ (Set.Ioo l r) (fun t s hst => (hq t s hst).1)).trans
      (hn' (atMark Dom j))) (hu'.1.trans hu'.2)
  have h1 : rho D (mainVal a p (t,u)) (γ.angleLoop t) < ε/2 := hγ u hu' t
  have h2 : rho D (mainVal a p (t,v)) (γ.angleLoop t) < ε/2 := hγ v hv'' t
  rw [rho_symm] at h2
  linarith [rho_tri D (mainVal a p (t,u)) (γ.angleLoop t) (mainVal a p (t,v))]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end


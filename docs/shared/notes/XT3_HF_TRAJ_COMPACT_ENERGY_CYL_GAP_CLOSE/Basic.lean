import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergyCylGapSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalMeanValue.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalCompact.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.Orbits
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.CylinderLift
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.EnergyStrip
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.ZeroEnergyLimit

/-!
# Entry module for `XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP_CLOSE`

Proves `ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit.TrajCompactEnergyCylGapCloseStep`
(Pardon, arXiv:1309.2370v6, §§B.9, C.9, C.11): for every vertex `v` of a Floer Hamiltonian
simplex `σ` and every open neighborhood `N` of `Set.diagonal X`, there exists a uniform `δ > 0`
such that every smooth finite-energy autonomous Floer cylinder at `vertex v` with energy `< δ`
and `-∞` asymptotic orbit `γ₀` satisfies `(u (t, s), γ₀.angleLoop t) ∈ N` for all `(t, s)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLocalSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence (t2_normed)

attribute [local instance 2000] t2_normed

/-- Convergence in every open neighborhood of `Set.diagonal X` implies convergence in `𝓝 y`. -/
private theorem tendsto_of_diag_nhds {X : Type} [TopologicalSpace X] [T2Space X]
    {x : ℕ → X} {y : X}
    (h : ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N → ∀ᶠ m in atTop, (x m, y) ∈ N) :
    Tendsto x atTop (𝓝 y) := by
  haveI : T1Space X := T2Space.t1Space
  rw [tendsto_nhds]
  intro U hU hyU
  set C : Set X := ({y} : Set X)ᶜ
  have hC_open : IsOpen C := isClosed_singleton.isOpen_compl
  set N : Set (X × X) := (U ×ˢ U) ∪ (C ×ˢ C)
  have hN_open : IsOpen N := (hU.prod hU).union (hC_open.prod hC_open)
  have hN_diag : Set.diagonal X ⊆ N := by
    rintro ⟨a, b⟩ hab
    have heq : a = b := hab
    subst heq
    by_cases hay : a = y
    · subst hay; exact Or.inl ⟨hyU, hyU⟩
    · exact Or.inr ⟨hay, hay⟩
  filter_upwards [h N hN_open hN_diag] with m hm
  rcases hm with ⟨hxU, _⟩ | ⟨_, hyC⟩
  · exact hxU
  · exact (hyC rfl).elim

/-- For continuous `u : AN.Cylinder → X`, continuous `g : AN.AngleCircle → X`, and open `W`,
the set of slices `s` where `u(·, s)` is `W`-close to `g` is open in `ℝ`. -/
private theorem isOpen_sliceClose {X : Type} [TopologicalSpace X]
    {u : AN.Cylinder → X} {g : AN.AngleCircle → X}
    {W : Set (X × X)} (hu : Continuous u) (hg : Continuous g) (hW : IsOpen W) :
    IsOpen {s : ℝ | ∀ t : AN.AngleCircle, (u (t, s), g t) ∈ W} := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set f : AN.AngleCircle × ℝ → X × X := fun p => (u p, g p.1)
  have hf : Continuous f := hu.prod_mk (hg.comp continuous_fst)
  rw [isOpen_iff_mem_nhds]
  intro s₀ hs₀
  have hsub : (Set.univ : Set AN.AngleCircle) ×ˢ ({s₀} : Set ℝ) ⊆ f ⁻¹' W := by
    rintro ⟨t, s⟩ ⟨_, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact hs₀ t
  obtain ⟨U, V, _, hV_open, hU_univ, hs₀_V, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hW.preimage hf) hsub
  refine Filter.mem_of_superset (hV_open.mem_nhds (hs₀_V rfl)) fun s hs t => ?_
  exact hUV_sub ⟨hU_univ (mem_univ t), hs⟩

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Continuity of `u : AN.Cylinder → X` from smoothness of `z ↦ u (AN.Cylinder.ofC z)` on `{0}ᶜ`. -/
private theorem continuous_of_autonomous {u : AN.Cylinder → X}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ)) :
    Continuous u := by
  have hcoord_cont : Continuous AN.Cylinder.coord := by
    unfold AN.Cylinder.coord
    have h1 : Continuous (fun p : AN.Cylinder => (Real.exp p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)
    have h2 : Continuous (fun p : AN.Cylinder => (AddCircle.toCircle p.1 : ℂ)) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
    exact h1.mul h2
  have hfun : u = (fun z : ℂ => u (AN.Cylinder.ofC z)) ∘ AN.Cylinder.coord := by
    funext p
    simp [AN.Cylinder.ofC_coord]
  rw [hfun]
  exact hu.continuousOn.comp_continuous hcoord_cont fun p => AN.Cylinder.coord_ne_zero p

omit [FiniteDimensional ℝ E] in
/-- Continuity of `γ.angleLoop : AN.AngleCircle → X` for any `UncappedOrbit σ v`. -/
private theorem continuous_angleLoop {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (γ : UncappedOrbit σ v) :
    Continuous γ.angleLoop := by
  letI := M.symp.manifold
  rw [continuous_coinduced_dom]
  have hfun : (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) =
      (fun τ : ℝ => γ.loop (τ : AN.FloerTime)) ∘ (fun t : ℝ => t / (2 * Real.pi)) := by
    funext t
    unfold UncappedOrbit.angleLoop
    have hang : AN.unitCircleToAngle ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) =
        (t : AN.AngleCircle) := by
      rw [AN.unitCircleToAngle_mk]
      congr 1
      field_simp [Real.pi_ne_zero]
    have hsymm : AN.unitCircleToAngle.symm (t : AN.AngleCircle) =
        ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
      rw [← hang, AddEquiv.symm_apply_apply]
    rw [hsymm]
    rfl
  change Continuous (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle))
  rw [hfun]
  exact γ.smooth.continuous.comp (continuous_id.div_const (2 * Real.pi))

/-- Key slice-closeness lemma: for any open neighborhood `W` of `Set.diagonal X`, there exists
`δ > 0` such that every smooth autonomous vertex Floer cylinder with energy `< δ` has every
`s`-slice `W`-close to some `UncappedOrbit σ v`. -/
private theorem exists_delta_slice_close (σ : AN.FloerHamiltonianSimplex M.symp n)
    (v : Fin (n + 1)) {W : Set (X × X)} (hW_open : IsOpen W) (hW_diag : Set.diagonal X ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : AN.Cylinder → X),
        IsAutonomousVertexFloerCylinder σ v u →
        AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ENNReal.ofReal δ →
        ∀ s : ℝ, ∃ γ : UncappedOrbit σ v, ∀ t : AN.AngleCircle, (u (t, s), γ.angleLoop t) ∈ W := by
  haveI : T2Space X := M.hausdorff
  let G : RescaledGraphTarget σ :=
    (ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.Basic.proved
      E X M n σ).some
  have hMV : MeanValueProp σ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalMeanValue.Basic.proved
      E X M n σ G
  have hCmp : CompactnessProp σ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalCompact.Basic.proved
      E X M n σ G
  obtain ⟨δ_mv, C_mv, hδ_mv, hC_mv, hmv⟩ := hMV
  by_contra hno
  push_neg at hno
  have hseq : ∀ m : ℕ, ∃ (u : AN.Cylinder → X) (s : ℝ),
      IsAutonomousVertexFloerCylinder σ v u ∧
      AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧
      ∀ γ : UncappedOrbit σ v, ∃ t : AN.AngleCircle, (u (t, s), γ.angleLoop t) ∉ W := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨u, hu_cyl, hu_en, s, hs⟩ := hno (1 / ((m : ℝ) + 1)) hpos
    exact ⟨u, s, hu_cyl, hu_en, hs⟩
  choose u s hu_cyl hu_en hs_far using hseq
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ_mv)
  let V : ℕ → ℂ → X := fun m => cylLift (u (m + M₀)) (s (m + M₀))
  have hV_sol : ∀ m, IsRescaledFloerOn σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (V m) Set.univ :=
    fun m => isRescaledFloerOn_cylLift (M := M) (hu_cyl (m + M₀)) (s (m + M₀))
  have hen_le_mv : ∀ m : ℕ,
      AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u (m + M₀) ((q.1 : AN.AngleCircle), q.2)) ≤ ENNReal.ofReal δ_mv := by
    intro m
    refine (hu_en (m + M₀)).le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hden_pos : (0 : ℝ) < ((m + M₀ : ℕ) : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hden_pos]
    have h1 : 1 < (M₀ : ℝ) * δ_mv := (div_lt_iff₀ hδ_mv).mp hM₀
    have h2 : (M₀ : ℝ) ≤ ((m + M₀ : ℕ) : ℝ) + 1 := by push_cast; linarith
    nlinarith
  set B : ℝ := C_mv * (δ_mv + 1)
  have hV_dens : ∀ m, ∀ z ∈ (Set.univ : Set ℂ),
      rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (V m) z ≤ B := by
    intro m z _
    have hball_en : rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (V m)
        (Metric.ball z 1) ≤ ENNReal.ofReal δ_mv :=
      (rescaledFloerEnergy_ball_one_le (M := M) (hu_cyl (m + M₀)) (s (m + M₀)) z).trans
        (hen_le_mv m)
    have hpt := hmv (fun _ => AN.FloerSimplex.vertex v) 0 1 (isRescaledMorsePath_const_vertex v)
      (V m) z 1 zero_lt_one le_rfl
      ⟨(hV_sol m).1.mono (subset_univ _), fun w _ => (hV_sol m).2 w (mem_univ w)⟩ hball_en
    have htoReal : (rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (V m)
        (Metric.ball z 1)).toReal ≤ δ_mv := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hball_en
      rwa [ENNReal.toReal_ofReal hδ_mv.le] at this
    calc rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (V m) z
        ≤ C_mv * ((rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (V m)
            (Metric.ball z 1)).toReal / 1 ^ 2 + 1 ^ 2) := hpt
      _ ≤ C_mv * (δ_mv + 1) := by
          apply mul_le_mul_of_nonneg_left _ hC_mv.le
          simp only [one_pow, div_one]
          linarith
  obtain ⟨φ, v_lim, hφ, hv_sol, hv_unif, hv_energy⟩ :=
    hCmp Set.univ isOpen_univ
      (fun _ _ => AN.FloerSimplex.vertex v) (fun _ => AN.FloerSimplex.vertex v)
      (fun _ => 0) 0 (fun _ => 1) 1 V B
      (fun _ => isRescaledMorsePath_const_vertex v) (isRescaledMorsePath_const_vertex v)
      tendsto_const_nhds tendsto_const_nhds
      (fun _ _ ε hε => Eventually.of_forall fun _ _ _ _ => by simpa using hε)
      hV_sol hV_dens
  have hv_per : ∀ w : ℂ, v_lim (w + (2 * Real.pi : ℝ) * Complex.I) = v_lim w := by
    intro w
    have h1 : Tendsto (fun m => V (φ m) w) atTop (𝓝 (v_lim w)) := by
      refine tendsto_of_diag_nhds fun N hN hNd => ?_
      filter_upwards [hv_unif {w} isCompact_singleton (subset_univ _) N hN hNd] with m hm
      exact hm w rfl
    have h2 : Tendsto (fun m => V (φ m) (w + (2 * Real.pi : ℝ) * Complex.I)) atTop
        (𝓝 (v_lim (w + (2 * Real.pi : ℝ) * Complex.I))) := by
      refine tendsto_of_diag_nhds fun N hN hNd => ?_
      filter_upwards [hv_unif {w + (2 * Real.pi : ℝ) * Complex.I} isCompact_singleton
        (subset_univ _) N hN hNd] with m hm
      exact hm _ rfl
    have heq : (fun m => V (φ m) (w + (2 * Real.pi : ℝ) * Complex.I)) = fun m => V (φ m) w :=
      funext fun m => cylLift_periodic (u (φ m + M₀)) (s (φ m + M₀)) w
    rw [heq] at h2
    exact tendsto_nhds_unique h2 h1
  have hv_zero : ∀ K : Set ℂ, IsCompact K →
      rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 v_lim K = 0 := by
    intro K hK
    obtain ⟨NK, hNK⟩ := exists_nat_rescaledFloerEnergy_compact_le (M := M) (n := n) K hK
    have hle : ∀ m, rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (V (φ m)) K ≤
        (NK : ℝ≥0∞) * ENNReal.ofReal (1 / (((φ m + M₀ : ℕ) : ℝ) + 1)) := by
      intro m
      exact (hNK (hu_cyl (φ m + M₀)) (s (φ m + M₀))).trans
        (mul_le_mul_left' (hu_en (φ m + M₀)).le _)
    have hreal_zero : Tendsto (fun m : ℕ => 1 / (((φ m + M₀ : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun m : ℕ => (((φ m + M₀ : ℕ) : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat M₀).comp hφ.tendsto_atTop)).atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hcast).congr fun m => (one_div _).symm
    have hrhs_zero : Tendsto
        (fun m : ℕ => (NK : ℝ≥0∞) * ENNReal.ofReal (1 / (((φ m + M₀ : ℕ) : ℝ) + 1)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / (((φ m + M₀ : ℕ) : ℝ) + 1)))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.natCast_ne_top NK))
      rwa [mul_zero] at h2
    have hlhs_zero : Tendsto
        (fun m : ℕ => rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (V (φ m)) K)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_zero
        (fun _ => zero_le _) hle
    exact tendsto_nhds_unique (hv_energy K hK (subset_univ K)) hlhs_zero
  obtain ⟨γ, hγ⟩ := uncappedOrbit_of_zero_energy_limit (M := M) hv_sol hv_per hv_zero
  set K₀ : Set ℂ := (fun t : ℝ => (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK₀_cpt : IsCompact K₀ :=
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨m, hm⟩ := (hv_unif K₀ hK₀_cpt (subset_univ K₀) W hW_open hW_diag).exists
  obtain ⟨θ, hθ_notW⟩ := hs_far (φ m + M₀) γ
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set t : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 θ).val
  have ht_ico : t ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    (AddCircle.equivIco (2 * Real.pi) 0 θ).property
  have ht_icc : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht_ico.1, by linarith [ht_ico.2]⟩
  have ht_coe : (t : AN.AngleCircle) = θ := (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply θ
  have hw_mem : (t : ℂ) * Complex.I ∈ K₀ := ⟨t, ht_icc, rfl⟩
  have hmemW := hm ((t : ℂ) * Complex.I) hw_mem
  have hre0 : ((t : ℂ) * Complex.I).re = 0 := by simp
  have himt : ((t : ℂ) * Complex.I).im = t := by simp
  have hVval : V (φ m) ((t : ℂ) * Complex.I) = u (φ m + M₀) (θ, s (φ m + M₀)) := by
    simp only [V, cylLift, hre0, himt, zero_add, ht_coe]
  have hvval : v_lim ((t : ℂ) * Complex.I) = γ.angleLoop θ := by
    rw [hγ ((t : ℂ) * Complex.I), himt, ht_coe]
  rw [hVval, hvval] at hmemW
  exact hθ_notW hmemW

/-- Main target theorem for `XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP_CLOSE`. -/
theorem proved : TrajCompactEnergyCylGapCloseStep := by
  intro _ _ _ E _ _ _ X _ _ M n σ v N hN_open hN_diag
  obtain ⟨W, hW_open, hW_diag, hW_sub, hW_sep⟩ :=
    exists_orbit_separating_nbhd (M := M) σ v hN_open hN_diag
  obtain ⟨δ, hδ_pos, hslice⟩ := exists_delta_slice_close (M := M) σ v hW_open hW_diag
  refine ⟨δ, hδ_pos, fun γ₀ _γ₁ u hu_cyl hbot _htop hen => ?_⟩
  have hu_cont : Continuous u := continuous_of_autonomous hu_cyl.1
  let S : UncappedOrbit σ v → Set ℝ := fun γ =>
    {s : ℝ | ∀ t : AN.AngleCircle, (u (t, s), γ.angleLoop t) ∈ W}
  have hS_open : ∀ γ : UncappedOrbit σ v, IsOpen (S γ) := fun γ =>
    isOpen_sliceClose hu_cont (continuous_angleLoop (M := M) γ) hW_open
  set U₀ : Set ℝ := S γ₀
  set U₁ : Set ℝ := ⋃ (γ : UncappedOrbit σ v) (_ : γ.angleLoop ≠ γ₀.angleLoop), S γ
  have hU₀_open : IsOpen U₀ := hS_open γ₀
  have hU₁_open : IsOpen U₁ := isOpen_iUnion fun γ => isOpen_iUnion fun _ => hS_open γ
  have hcover : U₀ ∪ U₁ = Set.univ := by
    ext s
    simp only [mem_union, mem_univ, iff_true]
    obtain ⟨γ, hγ⟩ := hslice u hu_cyl hen s
    rcases eq_or_ne γ.angleLoop γ₀.angleLoop with heq | hne
    · left
      intro t
      simpa [heq] using hγ t
    · right
      exact mem_iUnion₂.mpr ⟨γ, hne, hγ⟩
  have hdisj : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    intro s hs₀ hs₁
    obtain ⟨γ, hne, hsγ⟩ := mem_iUnion₂.mp hs₁
    exact hW_sep γ γ₀ hne (u (0, s)) ⟨hsγ 0, hs₀ 0⟩
  have hU₀_compl : U₀ᶜ = U₁ := by
    ext s
    constructor
    · intro hs
      have hmem : s ∈ U₀ ∪ U₁ := by rw [hcover]; exact mem_univ s
      exact hmem.resolve_left hs
    · intro hs hs₀
      exact Set.disjoint_left.mp hdisj hs₀ hs
  have hU₀_closed : IsClosed U₀ := by
    rw [← isOpen_compl_iff, hU₀_compl]
    exact hU₁_open
  have hU₀_ne : U₀.Nonempty := by
    set Ω : Set (X × AN.AngleCircle) := {p | (p.1, γ₀.angleLoop p.2) ∈ W}
    have hΩ_open : IsOpen Ω :=
      hW_open.preimage (continuous_fst.prod_mk ((continuous_angleLoop (M := M) γ₀).comp continuous_snd))
    have hΩ_mem : ∀ t : AN.AngleCircle, (γ₀.angleLoop t, t) ∈ Ω := fun t => hW_diag rfl
    have hev : ∀ᶠ s in atBot, ∀ t : AN.AngleCircle, (u (t, s), γ₀.angleLoop t) ∈ W :=
      hbot Ω hΩ_open hΩ_mem
    obtain ⟨s₀, hs₀⟩ := hev.exists
    exact ⟨s₀, hs₀⟩
  have hU₀_univ : U₀ = Set.univ := IsClopen.eq_univ ⟨hU₀_closed, hU₀_open⟩ hU₀_ne
  intro t s
  have hs : s ∈ U₀ := by rw [hU₀_univ]; exact mem_univ s
  exact hW_sub (hs t)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.Basic
end

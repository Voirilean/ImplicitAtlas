import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.MainEnergy
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.BubbleEnergy
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Stability
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Pointed
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cylinder
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure

/-!
# Stable Component Visibility (`HasStableComponent`)

Proves the second half of `TrajCompactLimitInteriorEnergyStep`:
given a smooth interior limit `C0 : FloerInteriorC0Limit S Dom ML` solving
`UncappedFloerEquation σ Dom.tree ML.line C0.map` under `S.NoConcentration` and
`FloerEnergyFacts σ γm γp`, we have `HasStableComponent Dom.tree ML.line C0.map`.

The argument proceeds by contradiction:
1. If `¬ HasStableComponent`, then all Morse vertices coincide, forcing `n = 0`, all main cylinders
   are `s`-independent, and all bubble spheres are constant.
2. When `n = 0`, every stable trajectory `a : StableTrajectory σ γm γp` has a uniform positive
   total energy lower bound `ENNReal.ofReal ε₀ ≤ floerTotalEnergy σ a.1.2.toData` where
   `ε₀ = min δ_bub δ_cyl > 0` (using `bubbleGap`, `cylinderGap`, `not_isStable_of_const_unstable_bubble`,
   and `not_isStable_of_trivial_piece`).
3. Covering the compact image `Dom.L_lim.point '' Set.univ` by finitely many `δ_nc`-balls around
   the finitely many marked/nodal points (each with energy `< ε₀ / (2 (|N_bad| + 1))` by `hNC`)
   and finitely many non-nodal interior balls (whose energy tends to `0` by
   `main_ball_energy_tendsto_zero` and `bubble_ball_energy_tendsto_zero`), and applying
   `point_cluster` and finite subadditivity of `floerActivityMeasure` (which equals `floerEnergyOn`
   when `n = 0`), we obtain `floerTotalEnergy < ENNReal.ofReal ε₀` for large `m`, contradiction.
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

section Helpers

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-! ### 1. Combinatorial consequences of `¬ HasStableComponent` and tree degree bound -/

omit [TopologicalSpace X] in
theorem n_eq_zero_of_not_hasStableComponent {n k : ℕ}
    (T : AN.FloerCylinderTree k) (p : AN.FloerMorsePath n k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (h : ¬ HasStableComponent T p map) : n = 0 := by
  have hno : ∀ i : Fin k, p.vertex i.castSucc = p.vertex i.succ := by
    intro i
    have hle : p.vertex i.castSucc ≤ p.vertex i.succ := p.ordered (Fin.castSucc_le_succ i)
    have hnotlt : ¬ p.vertex i.castSucc < p.vertex i.succ := fun hlt => h (Or.inl ⟨i, hlt⟩)
    exact le_antisymm hle (not_lt.mp hnotlt)
  have hall : ∀ j : Fin (k + 1), p.vertex j = 0 := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact p.first
    | succ m ih =>
      have hm : m < k := by omega
      have hstep := hno ⟨m, hm⟩
      exact hstep.symm.trans (ih (by omega))
  have hlast : (0 : Fin (n + 1)) = Fin.last n := (hall (Fin.last k)).symm.trans p.last
  have hval := congrArg Fin.val hlast
  simpa using hval.symm

/-- Every piece containing at least one bubble branch contains a bubble branch with at most `2`
incident bubble nodes (since the piece's dual graph is a tree with `|E| = |B|`). -/
theorem exists_bubble_card_le_two {k : ℕ} (T : AN.FloerCylinderTree k)
    (c_any : T.Branch) (hc_any : c_any ≠ T.main (T.pieceOf c_any)) :
    ∃ c : T.Branch, c ≠ T.main (T.pieceOf c) ∧ (incidentNodes T c).card ≤ 2 := by
  classical
  set i := T.pieceOf c_any
  let B : Finset T.Branch := Finset.univ.filter fun c => T.pieceOf c = i ∧ c ≠ T.main i
  let E : Finset (Fin T.nBubble) :=
    Finset.univ.filter fun nd => T.pieceOf (T.bubbleNode nd 0).1 = i
  have hc_mem : c_any ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hc_any⟩
  have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨c_any, hc_mem⟩
  have hEB : E.card = B.card := by
    have hcard := T.piece_card i
    have hpart : Finset.univ.filter (fun c : T.Branch => T.pieceOf c = i) = insert (T.main i) B := by
      ext c
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hp
        by_cases hm : c = T.main i
        · exact Or.inl hm
        · exact Or.inr ⟨hp, hm⟩
      · rintro (rfl | ⟨hp, -⟩)
        · exact T.main_piece i
        · exact hp
    have hnotmem : T.main i ∉ B := by simp [B]
    rw [hpart, Finset.card_insert_of_not_mem hnotmem] at hcard
    change E.card + 1 = B.card + 1 at hcard
    omega
  have hinc_sub : ∀ c ∈ B, incidentNodes T c ⊆ E := by
    intro c hc nd hnd
    have hc_p : T.pieceOf c = i := (Finset.mem_filter.mp hc).2.1
    rw [incidentNodes, Finset.mem_filter] at hnd
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hnd.2 with h0 | h1
    · rw [h0, hc_p]
    · rw [T.bubbleNode_piece nd, h1, hc_p]
  have hsum_le : ∑ c ∈ B, (incidentNodes T c).card ≤ 2 * B.card := by
    calc ∑ c ∈ B, (incidentNodes T c).card
        = ∑ c ∈ B, ∑ nd ∈ E, if nd ∈ incidentNodes T c then 1 else 0 := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hinc_sub c hc)]
      _ = ∑ nd ∈ E, ∑ c ∈ B, if nd ∈ incidentNodes T c then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _nd ∈ E, 2 := by
          refine Finset.sum_le_sum fun nd _ => ?_
          rw [← Finset.card_filter]
          have hsub : B.filter (fun c => nd ∈ incidentNodes T c) ⊆
              {(T.bubbleNode nd 0).1, (T.bubbleNode nd 1).1} := by
            intro c hc
            have hnd := (Finset.mem_filter.mp hc).2
            rw [incidentNodes, Finset.mem_filter] at hnd
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hnd.2 with h0 | h1
            · exact Or.inl h0.symm
            · exact Or.inr h1.symm
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 2 * B.card := by rw [hEB]
  by_contra hnot
  push_neg at hnot
  have hge : 3 * B.card ≤ ∑ c ∈ B, (incidentNodes T c).card := by
    calc 3 * B.card = ∑ _c ∈ B, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ B, (incidentNodes T c).card := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc_p : T.pieceOf c = i := (Finset.mem_filter.mp hc).2.1
          have hc_ne : c ≠ T.main (T.pieceOf c) := by rw [hc_p]; exact (Finset.mem_filter.mp hc).2.2
          exact hnot c hc_ne
  have hle : 3 * B.card ≤ 2 * B.card := hge.trans hsum_le
  linarith

/-! ### 2. Converting `Limit.CR` to `GW.IsHolomorphicOnNormalization` and `n = 0` energy gap -/

private lemma cr_to_isHolomorphicOnNormalization {J : GW.TameJ M} {u : AN.RiemannSphere → X}
    (hcr : ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.CR J AN.riemannSphereSurface u) :
    GW.IsHolomorphicOnNormalization J AN.riemannSphereSurface id u := by
  refine ⟨hcr.1, fun z v => ?_⟩
  let v' : ℂ := v
  unfold GW.normalizedDbar GW.curveDbar AN.antilinearPart
  have h2 := hcr.2 z v'
  change (1 / 2 : ℝ) •
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z v' +
      J.ac.endo (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (Complex.I * v'))) = 0
  rw [h2, J.ac.sq (u z), add_neg_cancel, smul_zero]

private lemma floerSimplex_zero_eq (p : AN.FloerSimplex 0) : p = AN.FloerSimplex.vertex 0 :=
  Subtype.ext (funext fun j => Fin.elim0 j)

private lemma mainCylinderMap_ofC_smooth {k : ℕ} (T : AN.FloerCylinderTree k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X) (i : Fin k)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (map i (T.main i))
      (AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i))) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun z : ℂ => T.mainCylinderMap map i (AN.Cylinder.ofC z)) ({0}ᶜ) := by
  have hlift : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun w : ℂ => T.mainCylinderMap map i ((w.im : AN.AngleCircle), w.re)) := by
    have hcomp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (map i (T.main i) ∘ liftC T i) :=
      hsm.comp_contMDiff (fun w => liftC_smooth T i w) (fun w => liftC_mem T i w)
    have heq_fun : (fun w : ℂ => T.mainCylinderMap map i ((w.im : AN.AngleCircle), w.re)) =
        map i (T.main i) ∘ liftC T i := by
      funext w
      rfl
    rw [heq_fun]
    exact hcomp
  intro z₀ hz₀
  have hz₀_ne : z₀ ≠ 0 := hz₀
  let g : ℂ → ℂ := fun z => Complex.log (z / z₀) + Complex.log z₀
  have hg_sm : ContDiffAt ℝ ∞ g z₀ := by
    have hdiv : ContDiffAt ℝ ∞ (fun z : ℂ => z / z₀) z₀ :=
      contDiffAt_id.div_const z₀
    have hslit : z₀ / z₀ ∈ Complex.slitPlane := by
      rw [div_self hz₀_ne]; exact Or.inl zero_lt_one
    have hlog : ContDiffAt ℝ ∞ Complex.log (z₀ / z₀) :=
      (Complex.contDiffAt_log hslit).restrict_scalars ℝ
    exact (hlog.comp (f := fun z : ℂ => z / z₀) z₀ hdiv).add contDiffAt_const
  have hg_exp : ∀ᶠ z in 𝓝 z₀, Complex.exp (g z) = z := by
    have hopen : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
    filter_upwards [hopen.mem_nhds hz₀_ne] with z hz
    dsimp only [g]
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hz hz₀_ne), Complex.exp_log hz₀_ne,
      div_mul_cancel₀ z hz₀_ne]
  have hcomp_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun z : ℂ => T.mainCylinderMap map i (((g z).im : AN.AngleCircle), (g z).re)) z₀ :=
    (hlift.contMDiffAt).comp z₀ hg_sm.contMDiffAt
  refine (hcomp_at.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hg_exp] with z hz
  have hofC : AN.Cylinder.ofC z = (((g z).im : AN.AngleCircle), (g z).re) := by
    have hcoord : AN.Cylinder.coord (((g z).im : AN.AngleCircle), (g z).re) =
        Complex.exp (g z) := by
      rw [AN.Cylinder.coord_mk]
      congr 1
      apply Complex.ext <;> simp
    calc AN.Cylinder.ofC z
        = AN.Cylinder.ofC (Complex.exp (g z)) := by rw [hz]
      _ = AN.Cylinder.ofC (AN.Cylinder.coord (((g z).im : AN.AngleCircle), (g z).re)) := by
          rw [hcoord]
      _ = (((g z).im : AN.AngleCircle), (g z).re) := AN.Cylinder.ofC_coord _
  rw [hofC]

private lemma main_pde_of_isRescaledFloer {σ : AN.FloerHamiltonianSimplex M.symp 0}
    (u : AN.Cylinder → X)
    (hRF : IsRescaledFloerOn σ (fun _ => AN.FloerSimplex.vertex 0) 0 1
      (fun w : ℂ => u ((w.im : AN.AngleCircle), w.re)) Set.univ) :
    ∀ t s : ℝ,
      let x := u ((t : AN.AngleCircle), s)
      let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ)
      let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ)
      (σ.almostComplex (AN.FloerSimplex.vertex 0)).endo x vs +
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex 0) y
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x = vt := by
  intro t s
  set F : ℂ → X := fun w => u ((w.im : AN.AngleCircle), w.re)
  set w : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w.re = s := by simp [w]
  have hw_im : w.im = t := by simp [w]
  have hF_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w :=
    (hRF.1.contMDiffAt (Filter.univ_mem)).mdifferentiableAt (by simp)
  have hvs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (1 : ℂ) := by
    let φ : ℝ → ℂ := fun s' => (s' : ℂ) + (t : ℂ) * Complex.I
    have hφ_eq : (fun s' : ℝ => u ((t : AN.AngleCircle), s')) = F ∘ φ := by
      funext s'
      show u ((t : AN.AngleCircle), s') = u (((φ s').im : AN.AngleCircle), (φ s').re)
      have hre : (φ s').re = s' := by simp [φ]
      have him : (φ s').im = t := by simp [φ]
      rw [hre, him]
    have hφ_deriv : HasDerivAt φ (1 : ℂ) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
    have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) φ s :=
      hφ_deriv.differentiableAt.mdifferentiableAt
    rw [hφ_eq, mfderiv_comp s hF_diff hφ_mdiff]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) φ s (1 : ℝ)) = _
    congr 1
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ φ s (1 : ℝ) = (1 : ℂ)
    rw [hφ_deriv.hasFDerivAt.fderiv]
    simp
  have hvt : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w Complex.I := by
    let ψ : ℝ → ℂ := fun t' => (s : ℂ) + (t' : ℂ) * Complex.I
    have hψ_eq : (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) = F ∘ ψ := by
      funext t'
      show u ((t' : AN.AngleCircle), s) = u (((ψ t').im : AN.AngleCircle), (ψ t').re)
      have hre : (ψ t').re = s := by simp [ψ]
      have him : (ψ t').im = t' := by simp [ψ]
      rw [hre, him]
    have hψ_deriv : HasDerivAt ψ Complex.I t := by
      have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) (1 * Complex.I) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      simpa [one_mul] using h1.const_add (s : ℂ)
    have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ψ t :=
      hψ_deriv.differentiableAt.mdifferentiableAt
    rw [hψ_eq, mfderiv_comp t hF_diff hψ_mdiff]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ψ t (1 : ℝ)) = _
    congr 1
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ ψ t (1 : ℝ) = Complex.I
    rw [hψ_deriv.hasFDerivAt.fderiv]
    simp
  have heq := hRF.2 w (Set.mem_univ w)
  have hFw : F w = u ((t : AN.AngleCircle), s) := by
    show u ((w.im : AN.AngleCircle), w.re) = u ((t : AN.AngleCircle), s)
    rw [hw_re, hw_im]
  simp only [hw_re, hw_im, zero_add, one_mul] at heq hvs hvt ⊢
  rw [hFw] at heq
  rw [hvs, hvt]
  exact heq

/-- When `n = 0`, every stable trajectory has total Floer + bubble energy bounded below by
`min δ_bub δ_cyl > 0`. -/
theorem stable_energy_lower_bound {σ : AN.FloerHamiltonianSimplex M.symp 0}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last 0)}
    (hE : FloerEnergyFacts σ γm γp) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ a : StableTrajectory σ γm γp,
        ENNReal.ofReal ε₀ ≤ floerTotalEnergy σ a.1.2.toData := by
  obtain ⟨δ_bub, hδ_bub, hBubGap⟩ := hE.bubbleGap
  obtain ⟨δ_cyl, hδ_cyl, hCylGap⟩ := hE.cylinderGap
  refine ⟨min δ_bub δ_cyl, lt_min hδ_bub hδ_cyl, fun a => ?_⟩
  set traj := a.1.2
  have hstab : traj.IsStable := a.2
  rcases Classical.em (∃ c : traj.tree.Branch, c ≠ traj.tree.main (traj.tree.pieceOf c)) with
    hbub_ex | hbub_ex
  · rcases Classical.em (∃ c : traj.tree.Branch, c ≠ traj.tree.main (traj.tree.pieceOf c) ∧
        ∃ x y : AN.RiemannSphere,
          traj.building.map (traj.tree.pieceOf c) c x ≠
            traj.building.map (traj.tree.pieceOf c) c y) with hbub_nc | hbub_nc
    · obtain ⟨c₀, hc₀, hnc⟩ := hbub_nc
      set i := traj.tree.pieceOf c₀
      set p := traj.line.line i (traj.tree.cylinder i c₀ default).2
      have hcr := ActivityMeasure.bubble_cr_of_equation traj c₀ hc₀
      have hhol := cr_to_isHolomorphicOnNormalization hcr
      have hgap := hBubGap p (traj.building.map i c₀) hhol hnc
      have hle_tot : GW.surfaceEnergy (TrajCompactSplit.tameJAt σ p) AN.riemannSphereSurface
          (traj.building.map i c₀) Set.univ ≤ floerTotalEnergy σ traj.toData := by
        have hmem : c₀ ∈ Finset.univ.filter
            (fun c : traj.tree.Branch => c ≠ traj.tree.main (traj.tree.pieceOf c)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩
        have h1 : bubbleBranchEnergyOn σ traj.toData c₀ Set.univ ≤
            ∑ c ∈ Finset.univ.filter
              (fun c : traj.tree.Branch => c ≠ traj.tree.main (traj.tree.pieceOf c)),
              bubbleBranchEnergyOn σ traj.toData c Set.univ :=
          Finset.single_le_sum (f := fun c => bubbleBranchEnergyOn σ traj.toData c Set.univ)
            (fun _ _ => zero_le _) hmem
        exact le_trans (le_of_eq (by simp [bubbleBranchEnergyOn, FloerTrajectory.toData, i, p]; rfl))
          (h1.trans le_add_self)
      exact le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) (hgap.trans hle_tot)
    · push_neg at hbub_nc
      obtain ⟨c_any, hc_any⟩ := hbub_ex
      obtain ⟨c₀, hc₀, hcard⟩ := exists_bubble_card_le_two traj.tree c_any hc_any
      exact (not_isStable_of_const_unstable_bubble traj c₀ hc₀ hcard (hbub_nc c₀ hc₀) hstab).elim
  · push_neg at hbub_ex
    let i₀ : Fin a.1.1 := ⟨0, traj.tree.one_le⟩
    have hv : traj.line.vertex i₀.castSucc = traj.line.vertex i₀.succ :=
      (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    have hnobub : ∀ c : traj.tree.Branch, traj.tree.pieceOf c = i₀ → c = traj.tree.main i₀ := by
      intro c hc; rw [← hc]; exact hbub_ex c
    rcases Classical.em (∀ t s₁ s₂,
        traj.tree.mainCylinderMap traj.building.map i₀ (t, s₁) =
          traj.tree.mainCylinderMap traj.building.map i₀ (t, s₂)) with hs | hs
    · exact (not_isStable_of_trivial_piece traj i₀ hv hs hnobub hstab).elim
    · push_neg at hs
      have hline_eq : traj.line.line i₀ = fun _ => AN.FloerSimplex.vertex 0 :=
        funext fun s => floerSimplex_zero_eq _
      have hv_cast : traj.line.vertex i₀.castSucc = 0 := Fin.eq_zero _
      have hv_succ : traj.line.vertex i₀.succ = 0 := Fin.eq_zero _
      let γ₀ : UncappedOrbit σ 0 :=
        { loop := (traj.building.orbit i₀.castSucc).loop
          smooth := (traj.building.orbit i₀.castSucc).smooth
          ode := by rw [← hv_cast]; exact (traj.building.orbit i₀.castSucc).ode }
      let γ₁ : UncappedOrbit σ 0 :=
        { loop := (traj.building.orbit i₀.succ).loop
          smooth := (traj.building.orbit i₀.succ).smooth
          ode := by rw [← hv_succ]; exact (traj.building.orbit i₀.succ).ode }
      set u : AN.Cylinder → X := traj.tree.mainCylinderMap traj.building.map i₀
      have hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ) :=
        mainCylinderMap_ofC_smooth traj.tree traj.building.map i₀
          (traj.building.map_smooth i₀ (traj.tree.main i₀) (traj.tree.main_piece i₀))
      have hRF : IsRescaledFloerOn σ (fun _ => AN.FloerSimplex.vertex 0) 0 1
          (fun w : ℂ => u ((w.im : AN.AngleCircle), w.re)) Set.univ := by
        have h1 := TrajCompactLimitBreaking.main_equation traj.tree traj.line traj.building.map
          traj.building.map_smooth traj.equation i₀ Set.univ
        rwa [hline_eq] at h1
      have hpde := main_pde_of_isRescaledFloer u hRF
      have hfin : AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex 0)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ⊤ := by
        have h1 := traj.building.finite_energy i₀
        rwa [hline_eq] at h1
      have hgap := hCylGap 0 γ₀ γ₁ u hu_sm hpde
        (traj.building.asymptotic_neg i₀) (traj.building.asymptotic_pos i₀) hfin hs
      have hle_tot : AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex 0)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) ≤ floerTotalEnergy σ traj.toData := by
        have hmain_eq : mainPieceFloerEnergyOn σ traj.toData i₀ Set.univ =
            AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex 0)
              (fun q => u ((q.1 : AN.AngleCircle), q.2)) := by
          unfold mainPieceFloerEnergyOn AN.floerEnergy
          dsimp only [FloerTrajectory.toData]
          rw [hline_eq]
          congr 1
        rw [← hmain_eq]
        have h1 : mainPieceFloerEnergyOn σ traj.toData i₀ Set.univ ≤
            ∑ i : Fin a.1.1, mainPieceFloerEnergyOn σ traj.toData i Set.univ :=
          Finset.single_le_sum (f := fun i => mainPieceFloerEnergyOn σ traj.toData i Set.univ)
            (fun _ _ => zero_le _) (Finset.mem_univ i₀)
        exact h1.trans le_self_add
      exact le_trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)) (hgap.trans hle_tot)

/-! ### 3. Zero Morse variation when `n = 0` and Borel continuity of `L.point` -/

omit [FiniteDimensional ℝ E] in
private lemma morseVariationOn_zero_of_n_eq_zero {σ : AN.FloerHamiltonianSimplex M.symp 0}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last 0)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) :
    morseVariationOn σ a S = 0 := by
  unfold morseVariationOn morseVelocityNorm
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero,
    lintegral_zero, Finset.sum_const_zero]

private lemma floerEnergyOn_eq_measure_of_n_eq_zero {σ : AN.FloerHamiltonianSimplex M.symp 0}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last 0)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) {S : Set a.tree.Preimage}
    (hS : @MeasurableSet _ (borel a.tree.Preimage) S) :
    floerEnergyOn σ a.toData S = ActivityMeasure.floerActivityMeasure a S := by
  rw [ActivityMeasure.floerActivityMeasure_apply a hS]
  unfold floerActivityOn
  rw [morseVariationOn_zero_of_n_eq_zero, add_zero]

private lemma continuous_point_aux {k r : ℕ} {T : AN.FloerCylinderTree k}
    {C : DM.CurveMetrics} (L : FloerAuxMarks T r) (hcf : GW.ContinuousFibres C) :
    letI := C.points 0 (2 + r)
    Continuous L.point := by
  letI := C.points 0 (2 + r)
  have heq : L.point = (GW.intoUniversal L.markedCurve ∘ L.markedCurve.val.curve.ν) ∘
      L.presentation.normal.symm := by
    funext q
    unfold FloerAuxMarks.point
    have hcomm := L.presentation.commute (L.presentation.normal.symm q)
    rw [Homeomorph.apply_symm_apply] at hcomm
    rw [← hcomm, Homeomorph.symm_apply_apply]
    rfl
  rw [heq]
  exact ((hcf 0 (2 + r) L.markedCurve).comp L.markedCurve.val.curve.isQuotientMap.continuous).comp
    L.presentation.normal.symm.continuous

private lemma point_bubbleNode_eq {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (nd : Fin T.nBubble) :
    L.point (T.bubbleNode nd 0) = L.point (T.bubbleNode nd 1) := by
  unfold FloerAuxMarks.point
  congr 2
  exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨nd, rfl, rfl⟩))

/-! ### 4. Main visibility theorem `has_stable_component` -/

private theorem has_stable_component_zero {A : DM.CurveCharts}
    {σ : AN.FloerHamiltonianSimplex M.symp 0}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last 0)}
    {D : GraphMetric (GraphSpace X 0)} {x : ℕ → FloerModuli σ γm γp}
    (dm : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    (hE : FloerEnergyFacts σ γm γp) (hLoc : FloerLocalFacts σ)
    (S : FloerMarkedSeq D x) (hNC : S.NoConcentration)
    (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom)
    (GT : FloerGraphTarget σ) (C0 : FloerInteriorC0Limit S Dom ML)
    (hSmooth : ∀ i c, Dom.tree.pieceOf c = i →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (C0.map i c)
        (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c))
    (hEq : UncappedFloerEquation σ Dom.tree ML.line C0.map) :
    HasStableComponent Dom.tree ML.line C0.map := by
  letI := D.curves.points 0 (2 + S.r)
  by_contra hnot
  have hs_indep : ∀ (i : Fin Dom.k) (t : AN.AngleCircle) (s₁ s₂ : ℝ),
      Dom.tree.mainCylinderMap C0.map i (t, s₁) = Dom.tree.mainCylinderMap C0.map i (t, s₂) := by
    intro i t s₁ s₂
    by_contra hne
    exact hnot (Or.inr (Or.inl ⟨i, t, s₁, s₂, hne⟩))
  have hbub_const : ∀ (i : Fin Dom.k) (c : Dom.tree.Branch),
      Dom.tree.pieceOf c = i → c ≠ Dom.tree.main i →
      ∀ y₁ y₂ : AN.RiemannSphere, C0.map i c y₁ = C0.map i c y₂ := by
    intro i c hc hne y₁ y₂
    by_contra hne_val
    exact hnot (Or.inr (Or.inr ⟨i, c, hc, hne, y₁, y₂, hne_val⟩))
  obtain ⟨ε₀, hε₀_pos, hε₀_lb⟩ := stable_energy_lower_bound hE
  -- Finite set `N_bad` of all special points (marks/ends and bubble nodes) on `Dom.L_lim`.
  let N_bad : Finset (DM.PointedClasses 0 (2 + S.r)) :=
    (Finset.univ.image (fun j : Fin (Dom.k + 1) => atMark Dom j)) ∪
    (Finset.univ.image (fun nd : Fin Dom.tree.nBubble => Dom.L_lim.point (Dom.tree.bubbleNode nd 0)))
  let M_bad : ℕ := N_bad.card + 1
  have hM_bad_pos : (0 : ℝ) < (M_bad : ℝ) := by positivity
  let η : ℝ≥0∞ := ENNReal.ofReal (ε₀ / (2 * (M_bad : ℝ)))
  have hη_pos : 0 < η := ENNReal.ofReal_pos.mpr (div_pos hε₀_pos (by positivity))
  obtain ⟨δ_nc, hδ_nc_pos, hNC_ev⟩ := hNC η hη_pos
  -- Compact complement `K_lim` away from `δ_nc / 2`-balls around `N_bad`.
  let U_bad : Set (DM.PointedClasses 0 (2 + S.r)) :=
    ⋃ z ∈ (N_bad : Set (DM.PointedClasses 0 (2 + S.r))), Metric.ball z (δ_nc / 2)
  have hU_bad_open : IsOpen U_bad := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let K_lim : Set (DM.PointedClasses 0 (2 + S.r)) := (Dom.L_lim.point '' Set.univ) \ U_bad
  have hK_lim_compact : IsCompact K_lim := by
    haveI : CompactSpace AN.RiemannSphere := AN.riemannSphereSurface.compact
    have hcont : Continuous Dom.L_lim.point := continuous_point_aux Dom.L_lim hcf
    exact (isCompact_univ.image hcont).diff hU_bad_open
  -- For every `y ∈ K_lim`, obtain a small ball whose Floer energy tends to `0`.
  have hball_zero : ∀ y ∈ K_lim, ∃ r_y : ℝ, 0 < r_y ∧
      Tendsto (fun m => floerEnergyOn σ (S.rep (c0Seq C0 m)).1.2.toData
        {q | dist ((S.L (c0Seq C0 m)).point q) y < r_y}) atTop (𝓝 0) := by
    intro y hy
    obtain ⟨q₀, -, hq₀_eq⟩ := hy.1
    have hy_not_bad : ∀ z ∈ N_bad, z ≠ y := by
      intro z hz hzy
      apply hy.2
      refine Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩
      rw [hzy]
      exact Metric.mem_ball_self (half_pos hδ_nc_pos)
    have hq₀_nn : ∀ (nd : Fin Dom.tree.nBubble) (s : Fin 2), q₀ ≠ Dom.tree.bubbleNode nd s := by
      intro nd s heq
      apply hy_not_bad (Dom.L_lim.point (Dom.tree.bubbleNode nd 0))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ nd)))
      rw [← hq₀_eq, heq]
      fin_cases s
      · rfl
      · exact point_bubbleNode_eq Dom.L_lim nd
    set i := Dom.tree.pieceOf q₀.1
    by_cases hmain : q₀.1 = Dom.tree.main i
    · have hq₀_neg : q₀.2 ≠ Dom.tree.negEnd i := by
        intro heq
        apply hy_not_bad (atMark Dom i.castSucc)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        rw [← hq₀_eq, ← negPoint_eq Dom i]
        exact congrArg Dom.L_lim.point (Prod.ext hmain.symm heq.symm)
      have hq₀_pos : q₀.2 ≠ Dom.tree.posEnd i := by
        intro heq
        apply hy_not_bad (atMark Dom i.succ)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        rw [← hq₀_eq, ← posPoint_eq Dom i]
        exact congrArg Dom.L_lim.point (Prod.ext hmain.symm heq.symm)
      have hq₀_nn' : ∀ nd s, (Dom.tree.main i, q₀.2) ≠ Dom.tree.bubbleNode nd s := by
        intro nd s
        have heq : (Dom.tree.main i, q₀.2) = q₀ := Prod.ext hmain.symm rfl
        rw [heq]; exact hq₀_nn nd s
      obtain ⟨r₀, hr₀, htend⟩ := main_ball_energy_tendsto_zero dm hNC hLoc C0 hSmooth hEq i
        (hs_indep i) hq₀_neg hq₀_pos hq₀_nn'
      have hpt_eq : Dom.L_lim.point (Dom.tree.main i, q₀.2) = y := by
        have heq : (Dom.tree.main i, q₀.2) = q₀ := Prod.ext hmain.symm rfl
        rw [heq, hq₀_eq]
      rw [hpt_eq] at htend
      exact ⟨r₀, hr₀, htend⟩
    · have hq₀_nn' : ∀ nd s, (q₀.1, q₀.2) ≠ Dom.tree.bubbleNode nd s := hq₀_nn
      obtain ⟨r₀, hr₀, htend⟩ := bubble_ball_energy_tendsto_zero dm hcf S hNC Dom ML GT C0
        q₀.1 hmain q₀.2 hq₀_nn' (hbub_const i q₀.1 rfl hmain)
      rw [hq₀_eq] at htend
      exact ⟨r₀, hr₀, htend⟩
  -- Choose radii for `y ∈ K_lim` and extract a finite subcover `F ⊆ K_lim`.
  choose r_of hr_pos hr_tend using fun y : K_lim => hball_zero y.1 y.2
  have hcover : K_lim ⊆ ⋃ y : K_lim, Metric.ball y.1 (r_of y) := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  obtain ⟨F, hF_cover⟩ := hK_lim_compact.elim_finite_subcover
    (fun y : K_lim => Metric.ball y.1 (r_of y)) (fun _ => Metric.isOpen_ball) hcover
  -- Open cover of the entire limit curve `Dom.L_lim.point '' Set.univ`.
  let U_all : Set (DM.PointedClasses 0 (2 + S.r)) :=
    (⋃ z ∈ (N_bad : Set (DM.PointedClasses 0 (2 + S.r))), Metric.ball z δ_nc) ∪
    (⋃ y ∈ (F : Set K_lim), Metric.ball y.1 (r_of y))
  have hU_all_open : IsOpen U_all :=
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball).union
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hU_all_cover : Dom.L_lim.point '' Set.univ ⊆ U_all := by
    intro w hw
    by_cases hbad : w ∈ U_bad
    · refine Or.inl ?_
      obtain ⟨z, hz, hball⟩ := Set.mem_iUnion₂.mp hbad
      exact Set.mem_iUnion₂.mpr ⟨z, hz, Metric.ball_subset_ball (half_le_self hδ_nc_pos.le) hball⟩
    · exact Or.inr (hF_cover ⟨hw, hbad⟩)
  -- By `point_cluster`, eventually every point of `S.rep (c0Seq C0 m)` maps into `U_all`.
  have hcov_ev : ∀ᶠ m in atTop,
      ∀ q : (S.rep (c0Seq C0 m)).1.2.tree.Preimage, (S.L (c0Seq C0 m)).point q ∈ U_all := by
    by_contra hnot_cov
    obtain ⟨α, hα_mono, hbad_m⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot_cov)
    push_neg at hbad_m
    choose q_bad hq_bad using hbad_m
    have hφ_top : Tendsto (fun k => c0Seq C0 (α k)) atTop atTop :=
      (c0Seq_strictMono C0).tendsto_atTop.comp hα_mono.tendsto_atTop
    obtain ⟨q₀, β, hβ_mono, hpt_tend⟩ := point_cluster dm Dom hφ_top q_bad
    have hmem0 : Dom.L_lim.point q₀ ∈ U_all := hU_all_cover ⟨q₀, Set.mem_univ _, rfl⟩
    obtain ⟨k, hk⟩ := (hpt_tend.eventually (hU_all_open.mem_nhds hmem0)).exists
    exact hq_bad (β k) hk
  -- Eventually `c0Seq C0 m` satisfies `hNC_ev` and every `y ∈ F` has ball energy `< ε₀ / (2(|F|+1))`.
  have hnc_m_ev : ∀ᶠ m in atTop,
      ∀ z : DM.PointedClasses 0 (2 + S.r),
        floerActivityOn σ (S.rep (c0Seq C0 m)).1.2.toData
          {q | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc} ≤ η :=
    (c0Seq_strictMono C0).tendsto_atTop.eventually hNC_ev
  let M_F : ℕ := F.card + 1
  have hM_F_pos : (0 : ℝ) < (M_F : ℝ) := by positivity
  let η_F : ℝ≥0∞ := ENNReal.ofReal (ε₀ / (2 * (M_F : ℝ)))
  have hη_F_pos : 0 < η_F := ENNReal.ofReal_pos.mpr (div_pos hε₀_pos (by positivity))
  have hF_ev : ∀ᶠ m in atTop, ∀ y ∈ F,
      floerEnergyOn σ (S.rep (c0Seq C0 m)).1.2.toData
        {q | dist ((S.L (c0Seq C0 m)).point q) y.1 < r_of y} < η_F := by
    rw [Filter.eventually_all_finset]
    intro y _
    exact (hr_tend y).eventually (Iio_mem_nhds hη_F_pos)
  obtain ⟨m, hm_cov, hm_nc, hm_F⟩ := (hcov_ev.and (hnc_m_ev.and hF_ev)).exists
  -- Subadditivity via `ActivityMeasure.floerActivityMeasure` (which equals `floerEnergyOn` for `n=0`).
  set a := (S.rep (c0Seq C0 m)).1.2
  have hcont_L : Continuous (S.L (c0Seq C0 m)).point := continuous_point_aux (S.L (c0Seq C0 m)) hcf
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  haveI : BorelSpace a.tree.Preimage := ⟨rfl⟩
  let μ := ActivityMeasure.floerActivityMeasure a
  have htot_eq : floerTotalEnergy σ a.toData = μ Set.univ :=
    floerEnergyOn_eq_measure_of_n_eq_zero a MeasurableSet.univ
  have hsub_univ : (Set.univ : Set a.tree.Preimage) ⊆
      (⋃ z ∈ N_bad, {q : a.tree.Preimage | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc}) ∪
      (⋃ y ∈ F, {q : a.tree.Preimage | dist ((S.L (c0Seq C0 m)).point q) y.1 < r_of y}) := by
    intro q _
    rcases hm_cov q with h1 | h2
    · obtain ⟨z, hz, hball⟩ := Set.mem_iUnion₂.mp h1
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨z, hz, hball⟩)
    · obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp h2
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, hy, hball⟩)
  have hmeas_ball : ∀ (z : DM.PointedClasses 0 (2 + S.r)) (r : ℝ),
      MeasurableSet {q : a.tree.Preimage | dist ((S.L (c0Seq C0 m)).point q) z < r} := fun z r =>
    (isOpen_lt (hcont_L.dist continuous_const) continuous_const).measurableSet
  have hsum_bad : ∑ z ∈ N_bad,
      μ {q : a.tree.Preimage | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc} ≤
      (N_bad.card : ℝ≥0∞) * η := by
    calc ∑ z ∈ N_bad, μ {q | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc}
        ≤ ∑ _z ∈ N_bad, η := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← floerEnergyOn_eq_measure_of_n_eq_zero a (hmeas_ball z δ_nc)]
          have h1 : floerEnergyOn σ a.toData {q | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc} ≤
              floerActivityOn σ a.toData {q | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc} :=
            le_self_add
          exact h1.trans (hm_nc z)
      _ = (N_bad.card : ℝ≥0∞) * η := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_F : ∑ y ∈ F,
      μ {q : a.tree.Preimage | dist ((S.L (c0Seq C0 m)).point q) y.1 < r_of y} ≤
      (F.card : ℝ≥0∞) * η_F := by
    calc ∑ y ∈ F, μ {q | dist ((S.L (c0Seq C0 m)).point q) y.1 < r_of y}
        ≤ ∑ _y ∈ F, η_F := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [← floerEnergyOn_eq_measure_of_n_eq_zero a (hmeas_ball y.1 (r_of y))]
          exact (hm_F y hy).le
      _ = (F.card : ℝ≥0∞) * η_F := by rw [Finset.sum_const, nsmul_eq_mul]
  have htot_le : floerTotalEnergy σ a.toData ≤ (N_bad.card : ℝ≥0∞) * η + (F.card : ℝ≥0∞) * η_F := by
    rw [htot_eq]
    calc μ Set.univ
        ≤ μ ((⋃ z ∈ N_bad, {q | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc}) ∪
              (⋃ y ∈ F, {q | dist ((S.L (c0Seq C0 m)).point q) y.1 < r_of y})) :=
          measure_mono hsub_univ
      _ ≤ μ (⋃ z ∈ N_bad, {q | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc}) +
          μ (⋃ y ∈ F, {q | dist ((S.L (c0Seq C0 m)).point q) y.1 < r_of y}) :=
          measure_union_le _ _
      _ ≤ (∑ z ∈ N_bad, μ {q | dist ((S.L (c0Seq C0 m)).point q) z < δ_nc}) +
          (∑ y ∈ F, μ {q | dist ((S.L (c0Seq C0 m)).point q) y.1 < r_of y}) :=
          add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
      _ ≤ (N_bad.card : ℝ≥0∞) * η + (F.card : ℝ≥0∞) * η_F := add_le_add hsum_bad hsum_F
  have hlt_eps : (N_bad.card : ℝ≥0∞) * η + (F.card : ℝ≥0∞) * η_F < ENNReal.ofReal ε₀ := by
    have h1 : (N_bad.card : ℝ≥0∞) * η =
        ENNReal.ofReal ((N_bad.card : ℝ) * (ε₀ / (2 * (M_bad : ℝ)))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h2 : (F.card : ℝ≥0∞) * η_F =
        ENNReal.ofReal ((F.card : ℝ) * (ε₀ / (2 * (M_F : ℝ)))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_lt_ofReal_iff hε₀_pos |>.mpr ?_
    have hlt1 : (N_bad.card : ℝ) * (ε₀ / (2 * (M_bad : ℝ))) < ε₀ / 2 := by
      have hcard_lt : (N_bad.card : ℝ) < (M_bad : ℝ) := by
        dsimp only [M_bad]; push_cast; linarith
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hlt2 : (F.card : ℝ) * (ε₀ / (2 * (M_F : ℝ))) < ε₀ / 2 := by
      have hcard_lt : (F.card : ℝ) < (M_F : ℝ) := by
        dsimp only [M_F]; push_cast; linarith
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  have hlb := hε₀_lb (S.rep (c0Seq C0 m))
  exact not_lt_of_ge (hlb.trans htot_le) hlt_eps

/-- Full `HasStableComponent` visibility theorem for arbitrary simplex dimension `n : ℕ`. -/
theorem has_stable_component {A : DM.CurveCharts} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    (dm : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    (hE : FloerEnergyFacts σ γm γp) (hLoc : FloerLocalFacts σ)
    (S : FloerMarkedSeq D x) (hNC : S.NoConcentration)
    (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom)
    (GT : FloerGraphTarget σ) (C0 : FloerInteriorC0Limit S Dom ML)
    (hSmooth : ∀ i c, Dom.tree.pieceOf c = i →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (C0.map i c)
        (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c))
    (hEq : UncappedFloerEquation σ Dom.tree ML.line C0.map) :
    HasStableComponent Dom.tree ML.line C0.map := by
  by_contra hnot
  have hn : n = 0 := n_eq_zero_of_not_hasStableComponent Dom.tree ML.line C0.map hnot
  subst hn
  exact hnot (has_stable_component_zero dm hcf hE hLoc S hNC Dom ML GT C0 hSmooth hEq)

end Helpers

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy
end

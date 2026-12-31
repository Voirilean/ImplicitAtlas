import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.BubbleEnergy
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.MainEnergy

/-!
# Entrypoint: `TrajCompactLimitInteriorEquationStep`

Combines non-nodal holomorphy (`DiscHolo`), finite punctured-disc energy on bubble and main
branches (`BubbleEnergy`, `MainEnergy`), unified isolated singularity removal (`Removable`), and
`GT.floerEq_of_holomorphic` to prove `TrajCompactLimitInteriorEquationStep`.
-/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

section Assembly

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
  {C0 : FloerInteriorC0Limit S Dom ML}

/-- Every point `y ∈ W` (including bubble nodes on both main and bubble branches) satisfies
`CRAt GT.J_big LS.lift y`. -/
private theorem crAt_everywhere_on_W
    (hE : FloerEnergyFacts σ γm γp) (hNC : S.NoConcentration)
    (LP : LimPatch S Dom ML C0) (GT : FloerGraphTarget σ)
    {i : Fin Dom.k} {c : Dom.tree.Branch} (hc : Dom.tree.pieceOf c = i) {s₀ : ℝ}
    (LS : LiftSlice LP GT i c s₀)
    {W : Set AN.RiemannSphere} (hW : IsOpen W)
    (hW_sub : W ⊆ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)
    (hW_s : ∀ y ∈ W, |(Dom.tree.cylinder i c y).2 - s₀| < 1 / 2)
    {y : AN.RiemannSphere} (hyW : y ∈ W) :
    CRAt GT.J_big LS.lift y := by
  let emb : AN.RiemannSphere → (LP.P.obj LP.b0).val.curve.N :=
    fun z => LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm (c, z))
  have hemb_inj : Function.Injective emb :=
    LP.e0.lift.symm.injective.comp (Dom.L_lim.presentation.normal.symm.injective.comp
      (fun _ _ h => congrArg Prod.snd h))
  have hemb_cont : Continuous emb :=
    LP.e0.lift.symm.continuous.comp (Dom.L_lim.presentation.normal.symm.continuous.comp
      (continuous_const.prod_mk continuous_id))
  by_cases hnb : emb y ∉ (LP.P.obj LP.b0).val.curve.branchPoints
  · exact LS.crAt_of_nonNodal hNC hc hW hW_sub hW_s hyW hnb
  have hcont_lift : ContinuousAt LS.lift y := by
    have hmap : ContinuousAt (C0.map i c) y :=
      (C0.map_cont i c hc).continuousAt ((isOpen_cylinderDomain Dom.tree i c).mem_nhds (hW_sub hyW))
    have hcyl : ContinuousAt (Dom.tree.cylinder i c) y :=
      (continuousOn_cylinder Dom.tree i c hc).continuousAt
        ((isOpen_cylinderDomain Dom.tree i c).mem_nhds (hW_sub hyW))
    have hfst : ContinuousAt (fun z => (Dom.tree.cylinder i c z).1) y :=
      continuous_fst.continuousAt.comp hcyl
    have hsnd : ContinuousAt (fun z => (Dom.tree.cylinder i c z).2 - s₀) y :=
      (continuous_snd.continuousAt.comp hcyl).sub continuousAt_const
    have hconst : ContinuousAt (fun _ : AN.RiemannSphere => LS.θ₀) y := continuousAt_const
    have hprod : ContinuousAt
        (fun z => (C0.map i c z, (Dom.tree.cylinder i c z).1,
          (Dom.tree.cylinder i c z).2 - s₀, LS.θ₀)) y :=
      hmap.tendsto.prod_mk_nhds
        (hfst.tendsto.prod_mk_nhds (hsnd.tendsto.prod_mk_nhds hconst.tendsto))
    exact GT.mkPoint_cont.continuousAt.comp hprod
  set B : Set (LP.P.obj LP.b0).val.curve.N := (LP.P.obj LP.b0).val.curve.branchPoints
  have hBfin : B.Finite := (LP.P.obj LP.b0).val.curve.branchPoints_finite
  have hopen_nb : IsOpen (W ∩ emb ⁻¹' (B \ {emb y})ᶜ) :=
    hW.inter ((hBfin.subset diff_subset).isClosed.isOpen_compl.preimage hemb_cont)
  have hmem_nb : y ∈ W ∩ emb ⁻¹' (B \ {emb y})ᶜ := ⟨hyW, fun h => h.2 rfl⟩
  by_cases hcm : c = Dom.tree.main i
  · -- Main branch: remove singularity in `liftC Dom.tree i` coordinates
    have hy_main : y ∈ mainOpen Dom.tree i := by have h1 := hW_sub hyW; rwa [hcm] at h1
    obtain ⟨w₀, χ, hlift0, hχ0, hχ_sm, hinv, -⟩ := exists_liftC_local_inv Dom.tree i hy_main
    have hopen_w : IsOpen (liftC Dom.tree i ⁻¹' (W ∩ emb ⁻¹' (B \ {emb y})ᶜ)) :=
      hopen_nb.preimage (liftC_contMDiff Dom.tree i).continuous
    have hmem_w : w₀ ∈ liftC Dom.tree i ⁻¹' (W ∩ emb ⁻¹' (B \ {emb y})ᶜ) := by
      rw [mem_preimage, hlift0]; exact hmem_nb
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen_w.mem_nhds hmem_w)
    let δ : ℝ := min (min (1 / 16) (Real.pi / 8)) (r₁ / 2)
    have hδ0 : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (half_pos hr₁)
    have hδ8 : δ < 1 / 8 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have hδpi : δ < Real.pi / 4 :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith [Real.pi_pos])
    have hbox_sub : ∀ w : ℂ, |w.re - w₀.re| ≤ δ → |w.im - w₀.im| ≤ δ →
        w ∈ Metric.closedBall w₀ r₁ := fun w hre him => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hnorm := complex_norm_le_abs_re_add_abs_im (w - w₀)
      simp only [Complex.sub_re, Complex.sub_im] at hnorm
      have hδr : δ ≤ r₁ / 2 := min_le_right _ _
      linarith
    have hBoxW : ∀ w : ℂ, |w.re - w₀.re| ≤ δ → |w.im - w₀.im| ≤ δ → liftC Dom.tree i w ∈ W :=
      fun w hre him => (hr₁_sub (hbox_sub w hre him)).1
    have hBoxNB : ∀ w : ℂ, |w.re - w₀.re| ≤ δ → |w.im - w₀.im| ≤ δ → w ≠ w₀ →
        emb (liftC Dom.tree i w) ∉ B := by
      intro w hre him hne hmemB
      have hnot := (hr₁_sub (hbox_sub w hre him)).2
      refine hnot ⟨hmemB, fun heq => hne ?_⟩
      have hlift_eq : liftC Dom.tree i w = liftC Dom.tree i w₀ := (hemb_inj heq).trans hlift0.symm
      have hcyl := congrArg (Dom.tree.cylinder i (Dom.tree.main i)) hlift_eq
      rw [liftC_cyl, liftC_cyl] at hcyl
      have hre_eq : w.re = w₀.re := congrArg Prod.snd hcyl
      have him_eq : (w.im : AN.AngleCircle) = (w₀.im : AN.AngleCircle) := congrArg Prod.fst hcyl
      obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp him_eq
      dsimp only at hk; rw [zsmul_eq_mul] at hk
      have hsub_eq : w₀.im - w.im = (k : ℝ) * (2 * Real.pi) := by linarith
      have hk0 : k = 0 := by
        by_contra hkn
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
        have h2 : 2 * Real.pi ≤ |w₀.im - w.im| := by
          rw [hsub_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
        rw [abs_sub_comm] at h2; linarith
      subst hk0; simp at hsub_eq
      exact Complex.ext hre_eq (by linarith)
    have hen : GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (Metric.ball w₀ δ \ {w₀}) < ⊤ := by
      refine localEnergy_punctured_lt_top GT hδ0
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩))
        (fun K hK hKsub => LS.localEnergy_main_compact_le hE hNC hcm hW hW_sub hW_s hδ0 hδ8 hδpi
          hBoxW hBoxNB hK hKsub)
    refine crAt_of_punctured_finite_energy GT hδ0 (liftC_contMDiff Dom.tree i).contMDiffOn
      hlift0 hχ_sm hχ0 hinv ?_ hcont_lift hen
    intro w hw
    have hd : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
    have hre : |w.re - w₀.re| ≤ δ := le_trans (by simpa using Complex.abs_re_le_abs (w - w₀)) hd.le
    have him : |w.im - w₀.im| ≤ δ := le_trans (by simpa using Complex.abs_im_le_abs (w - w₀)) hd.le
    exact LS.crAt_of_nonNodal hNC hc hW hW_sub hW_s (hBoxW w hre him) (hBoxNB w hre him hw.2)
  · -- Bubble branch: remove singularity in `chartAt ℂ y`
    set ch := chartAt ℂ y
    set a₀ := ch y
    have hyc : y ∈ ch.source := mem_chart_source ℂ y
    have ha₀t : a₀ ∈ ch.target := ch.map_source hyc
    have hopen_a : IsOpen (ch.target ∩ ch.symm ⁻¹' (W ∩ emb ⁻¹' (B \ {emb y})ᶜ)) :=
      ch.continuousOn_symm.isOpen_inter_preimage ch.open_target hopen_nb
    have hmem_a : a₀ ∈ ch.target ∩ ch.symm ⁻¹' (W ∩ emb ⁻¹' (B \ {emb y})ᶜ) :=
      ⟨ha₀t, by rw [mem_preimage, ch.left_inv hyc]; exact hmem_nb⟩
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen_a.mem_nhds hmem_a)
    have hΔ : ∀ w ∈ Metric.ball a₀ r \ {a₀}, w ∈ ch.target ∧ ch.symm w ∈ W ∧ emb (ch.symm w) ∉ B := by
      intro w hw
      have h1 := hrs (Metric.ball_subset_closedBall hw.1)
      refine ⟨h1.1, h1.2.1, fun hmemB => h1.2.2 ⟨hmemB, fun heq => hw.2 ?_⟩⟩
      have hsymm : ch.symm w = y := hemb_inj heq
      have h2 := congrArg ch hsymm
      rw [ch.right_inv h1.1] at h2
      exact h2
    have hen : GW.localEnergy GT.J_big (LS.lift ∘ ch.symm) (Metric.ball a₀ r \ {a₀}) < ⊤ := by
      refine localEnergy_punctured_lt_top GT hr
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.one_lt_top⟩))
        (fun K hK hKsub => LS.localEnergy_bubble_compact_le hE hNC hc hcm hW hW_sub hW_s y hK
          (fun w hw => (hΔ w (hKsub hw)).1) (fun w hw => (hΔ w (hKsub hw)).2.1)
          (fun w hw => (hΔ w (hKsub hw)).2.2))
    refine crAt_of_punctured_finite_energy GT hr
      (contMDiffOn_chart_symm.mono fun w hw => (hrs (Metric.ball_subset_closedBall hw)).1)
      (ch.left_inv hyc) (contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds hyc)) rfl
      (Filter.mem_of_superset (ch.open_source.mem_nhds hyc) fun z hz => ch.left_inv hz)
      (fun w hw => LS.crAt_of_nonNodal hNC hc hW hW_sub hW_s (hΔ w hw).2.1 (hΔ w hw).2.2)
      hcont_lift hen

end Assembly

/-- Final theorem proving `TrajCompactLimitInteriorEquationStep`. -/
theorem proved : TrajCompactLimitInteriorEquationStep := by
  intro C A hData _ E _ _ _ X _ _ M n σ γm γp D hDC hE _ x S hNC Dom ML GT C0
  obtain ⟨LP⟩ := exists_limPatch (S := S) (Dom := Dom) (ML := ML) (C0 := C0) hData hDC
  have hlocal : ∀ (i : Fin Dom.k) (c : Dom.tree.Branch) (hc : Dom.tree.pieceOf c = i)
      (x₀ : AN.RiemannSphere),
      x₀ ∈ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c →
      ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (C0.map i c)
        (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c) x₀ ∧
      ∀ v : ℂ,
        floerJ σ (ML.line.line i (Dom.tree.cylinder i c x₀).2)
          (AN.unitCircleToAngle.symm (Dom.tree.cylinder i c x₀).1) (C0.map i c x₀)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (C0.map i c) x₀ v, cylinderDifferential Dom.tree i c x₀ v) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (C0.map i c) x₀ (Complex.I * v),
          cylinderDifferential Dom.tree i c x₀ (Complex.I * v)) := by
    intro i c hc x₀ hx₀
    set s₀ : ℝ := (Dom.tree.cylinder i c x₀).2
    obtain ⟨LS⟩ := exists_liftSlice LP GT i c s₀
    let W : Set AN.RiemannSphere :=
      AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c ∩
        (fun y => |(Dom.tree.cylinder i c y).2 - s₀|) ⁻¹' Set.Iio (1 / 2)
    have hW : IsOpen W := by
      have hcont : ContinuousOn (fun y => |(Dom.tree.cylinder i c y).2 - s₀|)
          (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c) :=
        ((continuous_snd.comp_continuousOn (continuousOn_cylinder Dom.tree i c hc)).sub
          continuousOn_const).abs
      exact hcont.isOpen_inter_preimage (isOpen_cylinderDomain Dom.tree i c) isOpen_Iio
    have hx₀W : x₀ ∈ W := ⟨hx₀, by simp [s₀]⟩
    have hW_sub : W ⊆ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c :=
      inter_subset_left
    have hW_s : ∀ y ∈ W, |(Dom.tree.cylinder i c y).2 - s₀| < 1 / 2 := fun _ hy => hy.2
    have hCR_W : ∀ y ∈ W, CRAt GT.J_big LS.lift y :=
      fun _ hy => crAt_everywhere_on_W hE hNC LP GT hc LS hW hW_sub hW_s hy
    obtain ⟨hsm_W, heq_W⟩ := GT.floerEq_of_holomorphic Dom.tree ML.line i c hc s₀ LS.θ₀ LS.param₀
      W hW hW_sub (fun y hy => lt_trans (hW_s y hy) (by norm_num)) (C0.map i c) (fun y hy => by
        set ch := chartAt ℂ y
        let U : Set ℂ := ch.target ∩ ch.symm ⁻¹' W
        have hUo : IsOpen U := ch.continuousOn_symm.isOpen_inter_preimage ch.open_target hW
        refine ⟨U, hUo, ⟨ch.map_source (mem_chart_source ℂ y), by
          rw [mem_preimage, ch.left_inv (mem_chart_source ℂ y)]; exact hy⟩,
          inter_subset_left, by rintro _ ⟨w, hw, rfl⟩; exact hw.2, ?_⟩
        exact holomorphicOn_comp_at GT.J_big hUo (contMDiffOn_chart_symm.mono inter_subset_left)
          fun w hw => hCR_W _ hw.2)
    exact ⟨(hsm_W.contMDiffAt (hW.mem_nhds hx₀W)).contMDiffWithinAt, heq_W x₀ hx₀W⟩
  exact ⟨fun i c hc x₀ hx₀ => (hlocal i c hc x₀ hx₀).1,
    fun i c hc x₀ hx₀ v => (hlocal i c hc x₀ hx₀).2 v⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.Basic
end

import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitDomainSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainCrossRatio.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainApprox.Basic

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomain.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitDomainSplit

/-! ### Auxiliary helpers on cylinder coordinates and `OnePoint ℂ` -/

private theorem cylinder_coord_add_angle (p : AN.Cylinder) (θ : AN.AngleCircle) :
    AN.Cylinder.coord (p.1 + θ, p.2) = (AddCircle.toCircle θ : ℂ) * p.coord := by
  simp only [AN.Cylinder.coord, AddCircle.toCircle_add, Circle.coe_mul]
  ring

private theorem cylinder_coord_div (p q : AN.Cylinder) :
    p.coord / q.coord =
      (Real.exp (p.2 - q.2) : ℂ) * (AddCircle.toCircle (p.1 - q.1) : ℂ) := by
  rw [div_eq_iff (AN.Cylinder.coord_ne_zero q)]
  have hexp : (Real.exp p.2 : ℂ) = (Real.exp (p.2 - q.2) : ℂ) * (Real.exp q.2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
  have hcircle : (AddCircle.toCircle p.1 : ℂ) =
      (AddCircle.toCircle (p.1 - q.1) : ℂ) * (AddCircle.toCircle q.1 : ℂ) := by
    have h1 : p.1 = (p.1 - q.1) + q.1 := (sub_add_cancel p.1 q.1).symm
    conv_lhs => rw [h1]
    rw [AddCircle.toCircle_add, Circle.coe_mul]
  simp only [AN.Cylinder.coord, hexp, hcircle]
  ring

private theorem norm_cylinder_coord_div (p q : AN.Cylinder) :
    ‖p.coord / q.coord‖ = Real.exp (p.2 - q.2) := by
  rw [norm_div, AN.Cylinder.norm_coord, AN.Cylinder.norm_coord, Real.exp_sub]

private theorem circle_of_cylinder_coord_div (p q : AN.Cylinder) :
    (p.coord / q.coord) / (‖p.coord / q.coord‖ : ℂ) = (AddCircle.toCircle (p.1 - q.1) : ℂ) := by
  rw [norm_cylinder_coord_div, cylinder_coord_div]
  have hpos : (Real.exp (p.2 - q.2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  exact mul_div_cancel_left₀ _ hpos

/-- Rotate the angular coordinate of each piece `i` of a `FloerCylinderTree` by a constant `Δ i`,
leaving the underlying nodal curve, branches, ends, and bubble nodes definitionally unchanged. -/
private def rotateTree {k : ℕ} (T : AN.FloerCylinderTree k) (Δ : Fin k → AN.AngleCircle) :
    AN.FloerCylinderTree k where
  one_le := T.one_le
  nBranch := T.nBranch
  nBubble := T.nBubble
  pieceOf := T.pieceOf
  main := T.main
  main_piece := T.main_piece
  negEnd := T.negEnd
  posEnd := T.posEnd
  negEnd_ne_posEnd := T.negEnd_ne_posEnd
  bubbleNode := T.bubbleNode
  bubbleNode_piece := T.bubbleNode_piece
  bubbleNode_injective := T.bubbleNode_injective
  ends_ne_bubbleNode := T.ends_ne_bubbleNode
  piece_connected := T.piece_connected
  piece_card := T.piece_card
  cylinder := fun i c x => ((T.cylinder i c x).1 + Δ i, (T.cylinder i c x).2)
  cylinder_holomorphic := by
    intro i c hc x hx
    have hmul : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun z : ℂ => (AddCircle.toCircle (Δ i) : ℂ) * z) :=
      ((differentiable_const _).mul differentiable_id).mdifferentiable
    have hcomp := (hmul ((T.cylinder i c x).coord)).comp_mdifferentiableWithinAt x
      (T.cylinder_holomorphic i c hc x hx)
    have hfun : (fun y => AN.Cylinder.coord ((T.cylinder i c y).1 + Δ i, (T.cylinder i c y).2)) =
        (fun z : ℂ => (AddCircle.toCircle (Δ i) : ℂ) * z) ∘ (fun y => (T.cylinder i c y).coord) := by
      funext y
      exact cylinder_coord_add_angle (T.cylinder i c y) (Δ i)
    rw [hfun]
    exact hcomp
  cylinder_node := by
    intro nd
    dsimp only
    rw [T.cylinder_node nd]
  cylinder_main_bijective := by
    intro i
    let e : AN.Cylinder ≃ AN.Cylinder :=
      Equiv.prodCongr (Equiv.addRight (Δ i)) (Equiv.refl ℝ)
    exact e.bijective.comp (T.cylinder_main_bijective i)
  cylinder_tendsto_neg := T.cylinder_tendsto_neg
  cylinder_tendsto_pos := T.cylinder_tendsto_pos

private def rotateCurveHomeo {k : ℕ} (T : AN.FloerCylinderTree k)
    (Δ : Fin k → AN.AngleCircle) : T.Curve ≃ₜ (rotateTree T Δ).Curve where
  toFun := Quotient.lift (rotateTree T Δ).curveMk
    (fun _ _ h => Quotient.sound (Relation.EqvGen.mono (fun _ _ hr => hr) h))
  invFun := Quotient.lift T.curveMk
    (fun _ _ h => Quotient.sound (Relation.EqvGen.mono (fun _ _ hr => hr) h))
  left_inv := fun x => Quotient.inductionOn x (fun _ => rfl)
  right_inv := fun x => Quotient.inductionOn x (fun _ => rfl)
  continuous_toFun := continuous_coinduced_dom.mpr continuous_coinduced_rng
  continuous_invFun := continuous_coinduced_dom.mpr continuous_coinduced_rng

private def rotatePresentation {k : ℕ} {T : AN.FloerCylinderTree k}
    (Δ : Fin k → AN.AngleCircle) (P : FloerCurvePresentation T) :
    FloerCurvePresentation (rotateTree T Δ) where
  marked := P.marked
  normal := P.normal
  curve := P.curve.trans (rotateCurveHomeo T Δ)
  commute := fun x => by
    change rotateCurveHomeo T Δ (P.curve (P.marked.curve.ν x)) =
      (rotateTree T Δ).curveMk (P.normal x)
    rw [P.commute x]
    rfl
  minus := by
    change rotateCurveHomeo T Δ (P.curve (P.marked.mark 0)) = (rotateTree T Δ).markPoint 0
    rw [P.minus]
    unfold AN.FloerCylinderTree.markPoint
    split_ifs <;> rfl
  plus := by
    change rotateCurveHomeo T Δ (P.curve (P.marked.mark 1)) =
      (rotateTree T Δ).markPoint (Fin.last k)
    rw [P.plus]
    unfold AN.FloerCylinderTree.markPoint
    split_ifs <;> rfl
  inverseHolomorphic := P.inverseHolomorphic
  forwardHolomorphic := P.forwardHolomorphic

private theorem tendsto_angle_of_toCircle {a : ℕ → AN.AngleCircle} {a₀ : AN.AngleCircle}
    (h : Tendsto (fun m => (AddCircle.toCircle (a m) : ℂ)) atTop
      (𝓝 (AddCircle.toCircle a₀ : ℂ))) :
    Tendsto a atTop (𝓝 a₀) := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hcont : Continuous (fun t : AN.AngleCircle => (AddCircle.toCircle t : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hinj : Function.Injective (fun t : AN.AngleCircle => (AddCircle.toCircle t : ℂ)) :=
    Subtype.val_injective.comp (AddCircle.injective_toCircle (by positivity))
  have h' : Tendsto ((fun t : AN.AngleCircle => (AddCircle.toCircle t : ℂ)) ∘ a) atTop
      (𝓝 (AddCircle.toCircle a₀ : ℂ)) := h
  exact (hcont.isClosedEmbedding hinj).isInducing.tendsto_nhds_iff.mpr h'

private theorem cylinder_coord_injective {p q : AN.Cylinder} (h : p.coord = q.coord) : p = q := by
  have h2 : p.2 = q.2 := by
    have hn : ‖p.coord‖ = ‖q.coord‖ := congrArg norm h
    rw [AN.Cylinder.norm_coord, AN.Cylinder.norm_coord] at hn
    exact Real.exp_injective hn
  have h1 : p.1 = q.1 := by
    have hpos : (Real.exp p.2 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos p.2).ne'
    have hc : (AddCircle.toCircle p.1 : ℂ) = (AddCircle.toCircle q.1 : ℂ) := by
      apply mul_left_cancel₀ hpos
      simpa [AN.Cylinder.coord, h2] using h
    exact AddCircle.injective_toCircle (by positivity) (Subtype.ext hc)
  exact Prod.ext h1 h2

private theorem exists_subseq_eq_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (ρ : ℕ → ℕ), StrictMono ρ ∧ ∀ m, f (ρ m) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
  have hfreq : ∃ᶠ m in atTop, f m = a := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨m, hm_mem, hm_not⟩ := hinf.exists_not_mem_finite (Set.finite_Iio N)
    exact ⟨m, not_lt.mp hm_not, hm_mem⟩
  obtain ⟨ρ, hρ_mono, hρ⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact ⟨a, ρ, hρ_mono, hρ⟩

private theorem eventually_norm_lt_of_tendsto_zero {f : ℕ → AN.RiemannSphere}
    (hf : Tendsto f atTop (𝓝 (OnePoint.some (0 : ℂ)))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, f m ≠ OnePoint.infty ∧ ∀ z : ℂ, f m = OnePoint.some z → ‖z‖ < ε := by
  have hopen : IsOpen ((OnePoint.some : ℂ → AN.RiemannSphere) '' Metric.ball (0 : ℂ) ε) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hmem : OnePoint.some (0 : ℂ) ∈
      (OnePoint.some : ℂ → AN.RiemannSphere) '' Metric.ball (0 : ℂ) ε :=
    ⟨0, Metric.mem_ball_self hε, rfl⟩
  filter_upwards [hf.eventually (hopen.mem_nhds hmem)] with m hm
  rcases hm with ⟨w, hw, hfw⟩
  refine ⟨?_, ?_⟩
  · rw [← hfw]; exact OnePoint.coe_ne_infty w
  · intro z hz
    have hzw : w = z := OnePoint.coe_injective (hfw.trans hz)
    simpa [hzw] using hw

private theorem t2Space_riemannSphere : T2Space AN.RiemannSphere := by
  refine ⟨fun x y hxy => ?_⟩
  have hsep : ∀ (z : ℂ), ∃ U V : Set AN.RiemannSphere, IsOpen U ∧ IsOpen V ∧
      OnePoint.some z ∈ U ∧ (OnePoint.infty : AN.RiemannSphere) ∈ V ∧ Disjoint U V := by
    intro z
    have hR : (0 : ℝ) < ‖z‖ + 1 := by positivity
    let U : Set AN.RiemannSphere := OnePoint.some '' Metric.ball z 1
    let V : Set AN.RiemannSphere :=
      AN.RiemannSphere.inv ⁻¹' (OnePoint.some '' Metric.ball (0 : ℂ) (‖z‖ + 1)⁻¹)
    refine ⟨U, V, OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).preimage
        AN.RiemannSphere.continuous_inv,
      ⟨z, Metric.mem_ball_self zero_lt_one, rfl⟩,
      ⟨0, Metric.mem_ball_self (inv_pos.mpr hR), by simp [AN.RiemannSphere.inv_infty]⟩,
      Set.disjoint_left.mpr fun p hpU hpV => ?_⟩
    rcases hpU with ⟨w, hw, rfl⟩
    rcases hpV with ⟨u, hu, hinv⟩
    have hw0 : w ≠ 0 := by
      intro h0
      subst h0
      rw [AN.RiemannSphere.inv_coe, if_pos rfl] at hinv
      exact OnePoint.coe_ne_infty u hinv
    rw [AN.RiemannSphere.inv_coe, if_neg hw0] at hinv
    have huw : u = w⁻¹ := OnePoint.coe_injective hinv
    rw [huw, Metric.mem_ball, dist_zero_right, norm_inv] at hu
    have hw_norm : ‖w‖ < ‖z‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - z) z
      linarith
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hlt : ‖z‖ + 1 < ‖w‖ := (inv_lt_inv₀ hpos hR).mp hu
    linarith
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hxy
    | coe z =>
      obtain ⟨U, V, hU, hV, hzU, hinfV, hdisj⟩ := hsep z
      exact ⟨V, U, hV, hU, hinfV, hzU, hdisj.symm⟩
  | coe z₁ =>
    induction y using OnePoint.rec with
    | infty => exact hsep z₁
    | coe z₂ =>
      have hne : z₁ ≠ z₂ := fun h => hxy (congrArg OnePoint.some h)
      have hd : 0 < dist z₁ z₂ := dist_pos.mpr hne
      refine ⟨OnePoint.some '' Metric.ball z₁ (dist z₁ z₂ / 2),
        OnePoint.some '' Metric.ball z₂ (dist z₁ z₂ / 2),
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
        ⟨z₁, Metric.mem_ball_self (by linarith), rfl⟩,
        ⟨z₂, Metric.mem_ball_self (by linarith), rfl⟩,
        Set.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
      rcases hp1 with ⟨w₁, hw1, rfl⟩
      rcases hp2 with ⟨w₂, hw2, heq⟩
      have hww : w₂ = w₁ := OnePoint.coe_injective heq
      rw [hww, Metric.mem_ball] at hw2
      rw [Metric.mem_ball] at hw1
      linarith [dist_triangle_left z₁ z₂ w₁]

private theorem firstCountable_fin_C (k : ℕ) : FirstCountableTopology (Fin k → ℂ) := by
  constructor
  intro f
  have hb : (𝓝 f).HasBasis (fun _ : ℕ => True) (fun n => Metric.ball f (1 / ((n : ℝ) + 1))) := by
    rw [Filter.hasBasis_iff]
    intro s
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hsub⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, trivial, (Metric.ball_subset_ball hn.le).trans hsub⟩
    · rintro ⟨n, -, hsub⟩
      exact ⟨1 / ((n : ℝ) + 1), by positivity, hsub⟩
  exact hb.isCountablyGenerated

private theorem eventually_norm_gt_of_tendsto_infty {f : ℕ → AN.RiemannSphere}
    (hf : Tendsto f atTop (𝓝 (OnePoint.infty : AN.RiemannSphere))) (M : ℝ) :
    ∀ᶠ m in atTop, f m ≠ OnePoint.some (0 : ℂ) ∧ ∀ z : ℂ, f m = OnePoint.some z → M < ‖z‖ := by
  haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
  let K : Set AN.RiemannSphere :=
    (OnePoint.some : ℂ → AN.RiemannSphere) '' Metric.closedBall (0 : ℂ) (max M 0)
  have hK : IsClosed K :=
    ((isCompact_closedBall (0 : ℂ) (max M 0)).image OnePoint.continuous_coe).isClosed
  have hnot : (OnePoint.infty : AN.RiemannSphere) ∉ K := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  filter_upwards [hf.eventually (hK.isOpen_compl.mem_nhds hnot)] with m hm
  refine ⟨?_, ?_⟩
  · intro h0
    apply hm
    exact ⟨0, by simp [Metric.mem_closedBall], h0.symm⟩
  · intro z hz
    by_contra hle
    push_neg at hle
    apply hm
    refine ⟨z, ?_, hz.symm⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_trans hle (le_max_left M 0)

/-! ### Main reduction from the 3 independent child obligations -/

theorem proved : TrajCompactLimitDomainStep := by
  intro htree C A hdm hfib E _ _ _ X _ _ M n σ γm γp D hD _ _ x S
  subst hD
  have hTreeAll := TrajCompactLimitDomainTree.Basic.proved htree
  -- Step 1: Uniformize `S.C_lim` into `(k, tree₀, L₀)` matching `S.C_lim`.
  obtain ⟨k, tree₀, L₀, hL₀_rigid, hL₀_base⟩ := hTreeAll.1 S.r S.r_pos S.C_lim S.rigid
  have hTreeComb := hTreeAll.2
  -- Pick one auxiliary mark `w i : Fin S.r` on each piece `i : Fin k` of `tree₀`.
  have hw_ex : ∀ i : Fin k, ∃ (j : Fin S.r) (q : tree₀.Preimage),
      q ∈ tree₀.puncturedNorm i ∧ L₀.presentation.curve.symm (tree₀.curveMk q) = L₀.y j :=
    (hTreeComb k S.r tree₀ L₀).2.1
  let w : Fin k → Fin S.r := fun i => Classical.choose (hw_ex i)
  let qw₀ : ∀ i : Fin k, tree₀.Preimage := fun i => Classical.choose (Classical.choose_spec (hw_ex i))
  have hqw₀_mem : ∀ i : Fin k, qw₀ i ∈ tree₀.puncturedNorm i :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hw_ex i))).1
  have hqw₀_eq : ∀ i : Fin k, L₀.presentation.curve.symm (tree₀.curveMk (qw₀ i)) = L₀.y (w i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hw_ex i))).2
  -- Preimages of every auxiliary mark `j : Fin S.r` in `tree₀` and in each `S.rep m`.
  have hq0_ex : ∀ j : Fin S.r, ∃ q : tree₀.Preimage,
      q ∈ tree₀.puncturedNorm (tree₀.pieceOf q.1) ∧
      L₀.presentation.curve.symm (tree₀.curveMk q) = L₀.y j :=
    (hTreeComb k S.r tree₀ L₀).1
  let q0Mark : Fin S.r → tree₀.Preimage := fun j => Classical.choose (hq0_ex j)
  have hq0Mark_mem : ∀ j : Fin S.r, q0Mark j ∈ tree₀.puncturedNorm (tree₀.pieceOf (q0Mark j).1) :=
    fun j => (Classical.choose_spec (hq0_ex j)).1
  have hq0Mark_eq : ∀ j : Fin S.r,
      L₀.presentation.curve.symm (tree₀.curveMk (q0Mark j)) = L₀.y j :=
    fun j => (Classical.choose_spec (hq0_ex j)).2
  have hqm_ex : ∀ (m : ℕ) (j : Fin S.r), ∃ q : (S.rep m).1.2.tree.Preimage,
      q ∈ (S.rep m).1.2.tree.puncturedNorm ((S.rep m).1.2.tree.pieceOf q.1) ∧
      (S.L m).presentation.curve.symm ((S.rep m).1.2.tree.curveMk q) = (S.L m).y j :=
    fun m => (hTreeComb (S.rep m).1.1 S.r (S.rep m).1.2.tree (S.L m)).1
  let qmMark : ∀ m : ℕ, Fin S.r → (S.rep m).1.2.tree.Preimage :=
    fun m j => Classical.choose (hqm_ex m j)
  have hqmMark_mem : ∀ m j,
      qmMark m j ∈ (S.rep m).1.2.tree.puncturedNorm ((S.rep m).1.2.tree.pieceOf (qmMark m j).1) :=
    fun m j => (Classical.choose_spec (hqm_ex m j)).1
  have hqmMark_eq : ∀ m j,
      (S.L m).presentation.curve.symm ((S.rep m).1.2.tree.curveMk (qmMark m j)) = (S.L m).y j :=
    fun m j => (Classical.choose_spec (hqm_ex m j)).2
  -- Step 2: Cross-ratio maps `Φ j` for every auxiliary mark `j : Fin S.r`.
  have hCR_ex : ∀ j : Fin S.r,
      ∃ Φ : DM.PointedClasses 0 (2 + S.r) → AN.RiemannSphere,
        (letI := D.curves.points 0 (2 + S.r)
         Continuous Φ) ∧
        ∀ (l : ℕ) (T : AN.FloerCylinderTree l) (L : FloerAuxMarks T S.r) (qj : T.Preimage),
          qj ∈ T.puncturedNorm (T.pieceOf qj.1) →
          L.presentation.curve.symm (T.curveMk qj) = L.y j →
          let pj := T.pieceOf qj.1
          ∀ (q : T.Preimage),
            (T.pieceOf q.1 < pj → Φ (L.point q) = OnePoint.some 0) ∧
            (pj < T.pieceOf q.1 → Φ (L.point q) = OnePoint.infty) ∧
            (q = T.negPoint pj → Φ (L.point q) = OnePoint.some 0) ∧
            (q = T.posPoint pj → Φ (L.point q) = OnePoint.infty) ∧
            (q ∈ T.puncturedNorm pj →
              Φ (L.point q) = OnePoint.some
                ((T.cylinder pj q.1 q.2).coord / (T.cylinder pj qj.1 qj.2).coord)) :=
    fun j => TrajCompactLimitDomainCrossRatio.Basic.proved D.curves A hdm hfib S.r S.r_pos j
  let Φ : Fin S.r → DM.PointedClasses 0 (2 + S.r) → AN.RiemannSphere :=
    fun j => Classical.choose (hCR_ex j)
  have hΦ_cont : ∀ j : Fin S.r,
      letI := D.curves.points 0 (2 + S.r)
      Continuous (Φ j) :=
    fun j => (Classical.choose_spec (hCR_ex j)).1
  have hΦ_spec : ∀ (j : Fin S.r) (l : ℕ) (T : AN.FloerCylinderTree l) (L : FloerAuxMarks T S.r)
      (qj : T.Preimage),
      qj ∈ T.puncturedNorm (T.pieceOf qj.1) →
      L.presentation.curve.symm (T.curveMk qj) = L.y j →
      let pj := T.pieceOf qj.1
      ∀ (q : T.Preimage),
        (T.pieceOf q.1 < pj → Φ j (L.point q) = OnePoint.some 0) ∧
        (pj < T.pieceOf q.1 → Φ j (L.point q) = OnePoint.infty) ∧
        (q = T.negPoint pj → Φ j (L.point q) = OnePoint.some 0) ∧
        (q = T.posPoint pj → Φ j (L.point q) = OnePoint.infty) ∧
        (q ∈ T.puncturedNorm pj →
          Φ j (L.point q) = OnePoint.some
            ((T.cylinder pj q.1 q.2).coord / (T.cylinder pj qj.1 qj.2).coord)) :=
    fun j => (Classical.choose_spec (hCR_ex j)).2
  -- Step 3: Universal-curve convergence for `S.L m → L₀`.
  have hconv0 :
      letI := D.curves.curves 0 (2 + S.r)
      Tendsto (fun m => DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) (S.L m).markedCurve)
        atTop (𝓝 (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) L₀.markedCurve)) := by
    rw [hL₀_base]
    exact S.conv
  have hApproxAll := TrajCompactLimitDomainApprox.Basic.proved D.curves A hdm hfib S.r S.r_pos
    (fun m => (S.L m).markedCurve) L₀.markedCurve hconv0
  have hMark_tendsto : ∀ j : Fin S.r,
      letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun m => (S.L m).point (qmMark m j)) atTop (𝓝 (L₀.point (q0Mark j))) := by
    intro j
    letI := D.curves.points 0 (2 + S.r)
    have h := hApproxAll.1 (finSumFinEquiv (Sum.inr j))
    have hL : ∀ m, (S.L m).point (qmMark m j) =
        GW.intoUniversal (S.L m).markedCurve ((S.L m).markedCurve.val.mark (finSumFinEquiv (Sum.inr j))) := by
      intro m
      simp only [FloerAuxMarks.point, hqmMark_eq m j, FloerAuxMarks.markedCurve, DM.addMarks_new]
    have hR : L₀.point (q0Mark j) =
        GW.intoUniversal L₀.markedCurve (L₀.markedCurve.val.mark (finSumFinEquiv (Sum.inr j))) := by
      simp only [FloerAuxMarks.point, hq0Mark_eq j, FloerAuxMarks.markedCurve, DM.addMarks_new]
    simpa [hL, hR] using h
  have hWMark_tendsto : ∀ i : Fin k,
      letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun m => (S.L m).point (qmMark m (w i))) atTop (𝓝 (L₀.point (qw₀ i))) := by
    intro i
    letI := D.curves.points 0 (2 + S.r)
    have h := hMark_tendsto (w i)
    have heq : L₀.point (q0Mark (w i)) = L₀.point (qw₀ i) := by
      simp only [FloerAuxMarks.point, hq0Mark_eq (w i), hqw₀_eq i]
    rwa [heq] at h
  -- Step 4: Extract subsequence `ψ₀` where angles at `w i` converge, and shift by `N₀` so
  -- `pieceIdx` is `Monotone` for all `m`.
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
  haveI : FirstCountableTopology (Fin k → ℂ) := firstCountable_fin_C k
  let tSeq : ℕ → (Fin k → AN.AngleCircle) := fun m i =>
    let T := (S.rep m).1.2.tree
    let q := qmMark m (w i)
    (T.cylinder (T.pieceOf q.1) q.1 q.2).1
  let S1 : Set ℂ := Set.range (fun t : AN.AngleCircle => (AddCircle.toCircle t : ℂ))
  have hS1_compact : IsCompact S1 :=
    isCompact_range (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  have hPi_compact : IsCompact (Set.univ.pi fun _ : Fin k => S1) :=
    isCompact_univ_pi (fun _ => hS1_compact)
  obtain ⟨z_lim, hz_lim, ψ₀, hψ₀_mono, hz_tend⟩ :=
    hPi_compact.tendsto_subseq (x := fun m i => (AddCircle.toCircle (tSeq m i) : ℂ))
      (fun m i _ => ⟨tSeq m i, rfl⟩)
  let t_lim : Fin k → AN.AngleCircle := fun i => Classical.choose (hz_lim i trivial)
  have ht_lim_eq : ∀ i : Fin k, (AddCircle.toCircle (t_lim i) : ℂ) = z_lim i :=
    fun i => Classical.choose_spec (hz_lim i trivial)
  have ht_lim : Tendsto (fun m => tSeq (ψ₀ m)) atTop (𝓝 t_lim) := by
    rw [tendsto_pi_nhds]
    intro i
    apply tendsto_angle_of_toCircle
    rw [ht_lim_eq i]
    exact (tendsto_pi_nhds.mp hz_tend) i
  -- Eventually `pieceIdx` along `ψ₀` is monotone.
  have hpiece_mono_pair : ∀ (i₁ i₂ : Fin k), i₁ < i₂ →
      ∀ᶠ m in atTop,
        (S.rep (ψ₀ m)).1.2.tree.pieceOf (qmMark (ψ₀ m) (w i₁)).1 ≤
          (S.rep (ψ₀ m)).1.2.tree.pieceOf (qmMark (ψ₀ m) (w i₂)).1 := by
    intro i₁ i₂ hlt
    letI := D.curves.points 0 (2 + S.r)
    have hlim : Tendsto (fun m => Φ (w i₁) ((S.L (ψ₀ m)).point (qmMark (ψ₀ m) (w i₂))))
        atTop (𝓝 (Φ (w i₁) (L₀.point (qw₀ i₂)))) :=
      ((hΦ_cont (w i₁)).tendsto _).comp ((hWMark_tendsto i₂).comp hψ₀_mono.tendsto_atTop)
    have hval : Φ (w i₁) (L₀.point (qw₀ i₂)) = OnePoint.infty := by
      have hp1 : tree₀.pieceOf (qw₀ i₁).1 = i₁ := (hqw₀_mem i₁).1
      have hp2 : tree₀.pieceOf (qw₀ i₂).1 = i₂ := (hqw₀_mem i₂).1
      have hspec := hΦ_spec (w i₁) k tree₀ L₀ (qw₀ i₁) (by rw [hp1]; exact hqw₀_mem i₁) (hqw₀_eq i₁) (qw₀ i₂)
      exact hspec.2.1 (by rw [hp1, hp2]; exact hlt)
    rw [hval] at hlim
    filter_upwards [eventually_norm_gt_of_tendsto_infty hlim 0] with m hm
    by_contra hgt
    push_neg at hgt
    have hspec := hΦ_spec (w i₁) (S.rep (ψ₀ m)).1.1 (S.rep (ψ₀ m)).1.2.tree (S.L (ψ₀ m))
      (qmMark (ψ₀ m) (w i₁)) (hqmMark_mem (ψ₀ m) (w i₁)) (hqmMark_eq (ψ₀ m) (w i₁))
      (qmMark (ψ₀ m) (w i₂))
    exact hm.1 (hspec.1 hgt)
  have hpiece_mono_ev : ∀ᶠ m in atTop,
      Monotone (fun i : Fin k => (S.rep (ψ₀ m)).1.2.tree.pieceOf (qmMark (ψ₀ m) (w i)).1) := by
    have hall : ∀ᶠ m in atTop, ∀ p : Fin k × Fin k, p.1 < p.2 →
        (S.rep (ψ₀ m)).1.2.tree.pieceOf (qmMark (ψ₀ m) (w p.1)).1 ≤
          (S.rep (ψ₀ m)).1.2.tree.pieceOf (qmMark (ψ₀ m) (w p.2)).1 := by
      rw [Filter.eventually_all]
      rintro ⟨i₁, i₂⟩
      by_cases hlt : i₁ < i₂
      · filter_upwards [hpiece_mono_pair i₁ i₂ hlt] with m hm _
        exact hm
      · exact Filter.Eventually.of_forall (fun m h => absurd h hlt)
    filter_upwards [hall] with m hm i₁ i₂ hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact hm (i₁, i₂) hlt
    · exact le_rfl
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hpiece_mono_ev
  -- Final subsequence `ψ₁`, rotated limit tree `tree`, and identical `L_lim`.
  let ψ₁ : ℕ → ℕ := fun m => ψ₀ (m + N₀)
  have hψ₁_mono : StrictMono ψ₁ := hψ₀_mono.comp (fun _ _ h => Nat.add_lt_add_right h N₀)
  let Δ : Fin k → AN.AngleCircle := fun i =>
    t_lim i - (tree₀.cylinder i (qw₀ i).1 (qw₀ i).2).1
  let tree : AN.FloerCylinderTree k := rotateTree tree₀ Δ
  let L_lim : FloerAuxMarks tree S.r :=
    { positive := L₀.positive
      presentation := rotatePresentation Δ L₀.presentation
      y := L₀.y
      legal := L₀.legal
      stable := L₀.stable }
  have hqw₀_eq_lim : ∀ i : Fin k,
      L_lim.presentation.curve.symm (tree.curveMk (qw₀ i)) = L_lim.y (w i) :=
    hqw₀_eq
  have hqw_angle : ∀ i : Fin k, (tree.cylinder i (qw₀ i).1 (qw₀ i).2).1 = t_lim i := by
    intro i
    change (tree₀.cylinder i (qw₀ i).1 (qw₀ i).2).1 +
      (t_lim i - (tree₀.cylinder i (qw₀ i).1 (qw₀ i).2).1) = t_lim i
    abel
  have ht_lim_ψ₁ : ∀ i : Fin k, Tendsto (fun m => tSeq (ψ₁ m) i) atTop (𝓝 (t_lim i)) := by
    intro i
    exact ((continuous_apply i).tendsto t_lim).comp
      (ht_lim.comp (tendsto_add_atTop_nat N₀))
  let pieceIdx : ∀ m : ℕ, Fin k → Fin (S.rep (ψ₁ m)).1.1 := fun m i =>
    (S.rep (ψ₁ m)).1.2.tree.pieceOf (qmMark (ψ₁ m) (w i)).1
  have hpieceIdx_mono : ∀ m : ℕ, Monotone (pieceIdx m) := fun m => hN₀ (m + N₀) (Nat.le_add_left _ _)
  let sShift : ℕ → Fin k → ℝ := fun m i =>
    let T := (S.rep (ψ₁ m)).1.2.tree
    let q := qmMark (ψ₁ m) (w i)
    (T.cylinder (T.pieceOf q.1) q.1 q.2).2 - (tree.cylinder i (qw₀ i).1 (qw₀ i).2).2
  -- Step 5: Prove `punctured_tendsto`.
  have hpunctured :
      letI := D.curves.points 0 (2 + S.r)
      ∀ (i : Fin k) (q₀ : tree.Preimage), q₀ ∈ tree.puncturedNorm i →
        ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
        ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
          (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ (φ m))).1.2.tree.main
            (S.rep (ψ₁ (φ m))).1.2.tree.negEnd (S.rep (ψ₁ (φ m))).1.2.tree.posEnd
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1) →
          Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop (𝓝 (L_lim.point q₀)) →
          (∀ᶠ m in atTop, (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i) ∧
          Tendsto (fun m => ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).1)
            atTop (𝓝 (tree.cylinder i q₀.1 q₀.2).1) ∧
          Tendsto (fun m => ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 - sShift (φ m) i)
            atTop (𝓝 (tree.cylinder i q₀.1 q₀.2).2) := by
    letI := D.curves.points 0 (2 + S.r)
    intro i q₀ hq₀ φ hφ q hdom htend
    have hΦ_tend : Tendsto (fun m => Φ (w i) ((S.L (ψ₁ (φ m))).point (q m))) atTop
        (𝓝 (Φ (w i) (L_lim.point q₀))) :=
      ((hΦ_cont (w i)).tendsto _).comp htend
    have hpi : tree.pieceOf (qw₀ i).1 = i := (hqw₀_mem i).1
    have hΦ_lim : Φ (w i) (L_lim.point q₀) =
        OnePoint.some ((tree.cylinder i q₀.1 q₀.2).coord /
          (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord) := by
      have hspec := hΦ_spec (w i) k tree L_lim (qw₀ i) (by rw [hpi]; exact hqw₀_mem i) (hqw₀_eq_lim i) q₀
      simpa [hpi] using hspec.2.2.2.2 (by rw [hpi]; exact hq₀)
    set z₀ : ℂ := (tree.cylinder i q₀.1 q₀.2).coord /
      (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord
    have hz₀_ne : z₀ ≠ 0 := div_ne_zero (AN.Cylinder.coord_ne_zero _) (AN.Cylinder.coord_ne_zero _)
    rw [hΦ_lim] at hΦ_tend
    -- Eventually `Φ (w i)` avoids `{0, ∞}`, forcing `pieceOf (q m).1 = pieceIdx (φ m) i`.
    have hU_open : IsOpen ((OnePoint.some : ℂ → AN.RiemannSphere) '' ({(0 : ℂ)}ᶜ)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_compl_singleton
    have hU_mem : OnePoint.some z₀ ∈
        (OnePoint.some : ℂ → AN.RiemannSphere) '' ({(0 : ℂ)}ᶜ) :=
      ⟨z₀, hz₀_ne, rfl⟩
    have hpiece_ev : ∀ᶠ m in atTop,
        (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i := by
      filter_upwards [hΦ_tend.eventually (hU_open.mem_nhds hU_mem)] with m hm
      rcases hm with ⟨z, hz0, hzm⟩
      have hne0 : Φ (w i) ((S.L (ψ₁ (φ m))).point (q m)) ≠ OnePoint.some (0 : ℂ) := by
        rw [← hzm]; exact fun h => hz0 (OnePoint.coe_injective h)
      have hneinf : Φ (w i) ((S.L (ψ₁ (φ m))).point (q m)) ≠ OnePoint.infty := by
        rw [← hzm]; exact OnePoint.coe_ne_infty z
      have hspec := hΦ_spec (w i) (S.rep (ψ₁ (φ m))).1.1 (S.rep (ψ₁ (φ m))).1.2.tree
        (S.L (ψ₁ (φ m))) (qmMark (ψ₁ (φ m)) (w i)) (hqmMark_mem _ _) (hqmMark_eq _ _) (q m)
      have hnotlt : ¬ (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 < pieceIdx (φ m) i :=
        fun hlt => hne0 (hspec.1 hlt)
      have hnotgt : ¬ pieceIdx (φ m) i < (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 :=
        fun hgt => hneinf (hspec.2.1 hgt)
      exact le_antisymm (le_of_not_gt hnotgt) (le_of_not_lt hnotlt)
    -- Extract convergence of the complex ratio `z_m → z₀`.
    let zSeq : ℕ → ℂ := fun m =>
      let T := (S.rep (ψ₁ (φ m))).1.2.tree
      let p := T.pieceOf (q m).1
      let qw := qmMark (ψ₁ (φ m)) (w i)
      (T.cylinder p (q m).1 (q m).2).coord / (T.cylinder (T.pieceOf qw.1) qw.1 qw.2).coord
    have hzSeq_tend : Tendsto zSeq atTop (𝓝 z₀) := by
      have hsome : Tendsto (fun m => OnePoint.some (zSeq m)) atTop (𝓝 (OnePoint.some z₀)) := by
        refine hΦ_tend.congr' ?_
        filter_upwards [hpiece_ev] with m hm
        have hspec := hΦ_spec (w i) (S.rep (ψ₁ (φ m))).1.1 (S.rep (ψ₁ (φ m))).1.2.tree
          (S.L (ψ₁ (φ m))) (qmMark (ψ₁ (φ m)) (w i)) (hqmMark_mem _ _) (hqmMark_eq _ _) (q m)
        have hmem_p : q m ∈ (S.rep (ψ₁ (φ m))).1.2.tree.puncturedNorm (pieceIdx (φ m) i) := by
          have h1 := ((S.rep (ψ₁ (φ m))).1.2.tree.mem_cylinderDomain_iff
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 rfl (q m).2).mp (hdom m)
          rwa [hm] at h1
        have heq := hspec.2.2.2.2 hmem_p
        simpa [zSeq, pieceIdx, hm] using heq
      have hsome' : Tendsto (OnePoint.some ∘ zSeq) atTop (𝓝 (OnePoint.some z₀)) := hsome
      exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hsome'
    -- `s`-coordinate convergence: `log ‖zSeq m‖ → log ‖z₀‖`.
    have hs_tend : Tendsto (fun m => ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
        ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 - sShift (φ m) i)
        atTop (𝓝 (tree.cylinder i q₀.1 q₀.2).2) := by
      have hnorm : Tendsto (fun m => ‖zSeq m‖) atTop (𝓝 ‖z₀‖) :=
        (continuous_norm.tendsto z₀).comp hzSeq_tend
      have hlog : Tendsto (fun m => Real.log ‖zSeq m‖) atTop (𝓝 (Real.log ‖z₀‖)) :=
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hz₀_ne)).tendsto.comp hnorm
      have hlog_eq : ∀ m, Real.log ‖zSeq m‖ + (tree.cylinder i (qw₀ i).1 (qw₀ i).2).2 =
          ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 - sShift (φ m) i := by
        intro m
        dsimp only [zSeq, sShift]
        rw [norm_div, AN.Cylinder.norm_coord, AN.Cylinder.norm_coord, ← Real.exp_sub, Real.log_exp]
        ring
      have hlog0 : Real.log ‖z₀‖ + (tree.cylinder i (qw₀ i).1 (qw₀ i).2).2 =
          (tree.cylinder i q₀.1 q₀.2).2 := by
        dsimp only [z₀]
        rw [norm_div, AN.Cylinder.norm_coord, AN.Cylinder.norm_coord, ← Real.exp_sub, Real.log_exp]
        ring
      rw [← hlog0]
      exact (hlog.add tendsto_const_nhds).congr hlog_eq
    -- `t`-coordinate convergence: `zSeq m / ‖zSeq m‖ → z₀ / ‖z₀‖`.
    have ht_tend : Tendsto (fun m => ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
        ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).1)
        atTop (𝓝 (tree.cylinder i q₀.1 q₀.2).1) := by
      have hdiv : Tendsto (fun m => zSeq m / (‖zSeq m‖ : ℂ)) atTop (𝓝 (z₀ / (‖z₀‖ : ℂ))) :=
        hzSeq_tend.div (Complex.continuous_ofReal.tendsto _ |>.comp
          ((continuous_norm.tendsto z₀).comp hzSeq_tend))
          (by exact_mod_cast norm_ne_zero_iff.mpr hz₀_ne)
      have hdiff_c : Tendsto (fun m =>
          (AddCircle.toCircle (((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).1 -
            tSeq (ψ₁ (φ m)) i) : ℂ)) atTop
          (𝓝 (AddCircle.toCircle ((tree.cylinder i q₀.1 q₀.2).1 - t_lim i) : ℂ)) := by
        have hl : ∀ m, zSeq m / (‖zSeq m‖ : ℂ) =
            (AddCircle.toCircle (((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
              ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).1 -
              tSeq (ψ₁ (φ m)) i) : ℂ) := fun m => circle_of_cylinder_coord_div _ _
        have hr : z₀ / (‖z₀‖ : ℂ) =
            (AddCircle.toCircle ((tree.cylinder i q₀.1 q₀.2).1 - t_lim i) : ℂ) := by
          rw [← hqw_angle i]
          exact circle_of_cylinder_coord_div _ _
        rw [← hr]
        exact hdiv.congr hl
      have hdiff : Tendsto (fun m =>
          ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).1 -
            tSeq (ψ₁ (φ m)) i) atTop
          (𝓝 ((tree.cylinder i q₀.1 q₀.2).1 - t_lim i)) :=
        tendsto_angle_of_toCircle hdiff_c
      have hadd := hdiff.add ((ht_lim_ψ₁ i).comp hφ)
      have hsub : (tree.cylinder i q₀.1 q₀.2).1 - t_lim i + t_lim i = (tree.cylinder i q₀.1 q₀.2).1 :=
        sub_add_cancel _ _
      rw [← hsub]
      exact hadd.congr (fun m => sub_add_cancel _ _)
    exact ⟨hpiece_ev, ht_tend, hs_tend⟩
  -- Step 6: Prove `pieceIdx_surj`.
  have hpieceIdx_surj : ∀ᶠ m in atTop, Function.Surjective (pieceIdx m) := by
    by_contra hnot
    have hfreq : ∃ᶠ m in atTop, ¬ Function.Surjective (pieceIdx m) :=
      Filter.not_eventually.mp hnot
    obtain ⟨φ, hφ_mono, hφ_ns⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hp_ex : ∀ m, ∃ p : Fin (S.rep (ψ₁ (φ m))).1.1, p ∉ Set.range (pieceIdx (φ m)) := by
      intro m
      by_contra hall
      push_neg at hall
      exact hφ_ns m hall
    let pSeq : ∀ m, Fin (S.rep (ψ₁ (φ m))).1.1 := fun m => Classical.choose (hp_ex m)
    have hpSeq_not : ∀ m, pSeq m ∉ Set.range (pieceIdx (φ m)) :=
      fun m => Classical.choose_spec (hp_ex m)
    -- Each piece `pSeq m` carries an auxiliary mark `jSeq m : Fin S.r`.
    have hj_ex : ∀ m, ∃ (j : Fin S.r) (q : (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
        q ∈ (S.rep (ψ₁ (φ m))).1.2.tree.puncturedNorm (pSeq m) ∧
        (S.L (ψ₁ (φ m))).presentation.curve.symm ((S.rep (ψ₁ (φ m))).1.2.tree.curveMk q) =
          (S.L (ψ₁ (φ m))).y j :=
      fun m => (hTreeComb _ S.r (S.rep (ψ₁ (φ m))).1.2.tree (S.L (ψ₁ (φ m)))).2.1 (pSeq m)
    let jSeq : ℕ → Fin S.r := fun m => Classical.choose (hj_ex m)
    let qSeq : ∀ m, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage :=
      fun m => Classical.choose (Classical.choose_spec (hj_ex m))
    have hqSeq_mem : ∀ m, qSeq m ∈ (S.rep (ψ₁ (φ m))).1.2.tree.puncturedNorm (pSeq m) :=
      fun m => (Classical.choose_spec (Classical.choose_spec (hj_ex m))).1
    have hqSeq_eq : ∀ m,
        (S.L (ψ₁ (φ m))).presentation.curve.symm ((S.rep (ψ₁ (φ m))).1.2.tree.curveMk (qSeq m)) =
          (S.L (ψ₁ (φ m))).y (jSeq m) :=
      fun m => (Classical.choose_spec (Classical.choose_spec (hj_ex m))).2
    -- By pigeonhole on finite `Fin S.r`, fix `j₀` appearing infinitely often.
    obtain ⟨j₀, ρ, hρ_mono, hj₀⟩ := exists_subseq_eq_of_finite jSeq
    let i₀ : Fin k := tree.pieceOf (q0Mark j₀).1
    have hq0_mem' : q0Mark j₀ ∈ tree.puncturedNorm i₀ := hq0Mark_mem j₀
    have htend_j₀ :
        letI := D.curves.points 0 (2 + S.r)
        Tendsto (fun m => (S.L (ψ₁ (φ (ρ m)))).point (qSeq (ρ m))) atTop
          (𝓝 (L_lim.point (q0Mark j₀))) := by
      letI := D.curves.points 0 (2 + S.r)
      have h := (hMark_tendsto j₀).comp (hψ₁_mono.tendsto_atTop.comp
        (hφ_mono.tendsto_atTop.comp hρ_mono.tendsto_atTop))
      refine h.congr (fun m => ?_)
      simp only [Function.comp_apply, FloerAuxMarks.point, hqmMark_eq, hqSeq_eq, hj₀ m]
    have hdom_j₀ : ∀ m, (qSeq (ρ m)).2 ∈ AN.cylinderDomain (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.main
        (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.negEnd (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.posEnd
        ((S.rep (ψ₁ (φ (ρ m)))).1.2.tree.pieceOf (qSeq (ρ m)).1) (qSeq (ρ m)).1 := by
      intro m
      have hmem := hqSeq_mem (ρ m)
      have hp : (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.pieceOf (qSeq (ρ m)).1 = pSeq (ρ m) := hmem.1
      rw [hp]
      exact ((S.rep (ψ₁ (φ (ρ m)))).1.2.tree.mem_cylinderDomain_iff (pSeq (ρ m))
        (qSeq (ρ m)).1 hp (qSeq (ρ m)).2).mpr hmem
    have hev := (hpunctured i₀ (q0Mark j₀) hq0_mem' (φ ∘ ρ)
      (hφ_mono.tendsto_atTop.comp hρ_mono.tendsto_atTop)
      (fun m => qSeq (ρ m)) hdom_j₀ htend_j₀).1
    obtain ⟨m, hm⟩ := hev.exists
    have hp_eq : pSeq (ρ m) = pieceIdx (φ (ρ m)) i₀ :=
      ((hqSeq_mem (ρ m)).1).symm.trans hm
    exact hpSeq_not (ρ m) ⟨i₀, hp_eq.symm⟩
  -- Step 7: Prove `main_branch_eventually`.
  have hmain_ev :
      letI := D.curves.points 0 (2 + S.r)
      ∀ (i : Fin k) (x₀ : AN.RiemannSphere),
        x₀ ≠ tree.negEnd i → x₀ ≠ tree.posEnd i →
        (∀ (nd : Fin tree.nBubble) (s : Fin 2), (tree.main i, x₀) ≠ tree.bubbleNode nd s) →
        ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
        ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
          Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop
            (𝓝 (L_lim.point (tree.main i, x₀))) →
          ∀ᶠ m in atTop,
            (q m).1 = (S.rep (ψ₁ (φ m))).1.2.tree.main (pieceIdx (φ m) i) := by
    letI := D.curves.points 0 (2 + S.r)
    intro i x₀ hneg hpos hnonnod φ hφ q htend
    have hq₀_mem : (tree.main i, x₀) ∈ tree.puncturedNorm i := by
      rw [← tree.mem_cylinderDomain_iff i (tree.main i) (tree.main_piece i) x₀]
      simp [AN.cylinderDomain, hneg, hpos]
    -- First show `q m` eventually lies in `puncturedNorm (pieceIdx (φ m) i)`.
    have hΦ_tend : Tendsto (fun m => Φ (w i) ((S.L (ψ₁ (φ m))).point (q m))) atTop
        (𝓝 (Φ (w i) (L_lim.point (tree.main i, x₀)))) :=
      ((hΦ_cont (w i)).tendsto _).comp htend
    have hpi : tree.pieceOf (qw₀ i).1 = i := (hqw₀_mem i).1
    have hΦ_lim : Φ (w i) (L_lim.point (tree.main i, x₀)) =
        OnePoint.some ((tree.cylinder i (tree.main i) x₀).coord /
          (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord) := by
      have hspec := hΦ_spec (w i) k tree L_lim (qw₀ i) (by rw [hpi]; exact hqw₀_mem i) (hqw₀_eq_lim i) (tree.main i, x₀)
      simpa [hpi] using hspec.2.2.2.2 (by rw [hpi]; exact hq₀_mem)
    set z₀ : ℂ := (tree.cylinder i (tree.main i) x₀).coord /
      (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord
    have hz₀_ne : z₀ ≠ 0 := div_ne_zero (AN.Cylinder.coord_ne_zero _) (AN.Cylinder.coord_ne_zero _)
    rw [hΦ_lim] at hΦ_tend
    have hU_open : IsOpen ((OnePoint.some : ℂ → AN.RiemannSphere) '' ({(0 : ℂ)}ᶜ)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_compl_singleton
    have hpiece_ev : ∀ᶠ m in atTop,
        (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i := by
      filter_upwards [hΦ_tend.eventually (hU_open.mem_nhds ⟨z₀, hz₀_ne, rfl⟩)] with m hm
      rcases hm with ⟨z, hz0, hzm⟩
      have hne0 : Φ (w i) ((S.L (ψ₁ (φ m))).point (q m)) ≠ OnePoint.some (0 : ℂ) := by
        rw [← hzm]; exact fun h => hz0 (OnePoint.coe_injective h)
      have hneinf : Φ (w i) ((S.L (ψ₁ (φ m))).point (q m)) ≠ OnePoint.infty := by
        rw [← hzm]; exact OnePoint.coe_ne_infty z
      have hspec := hΦ_spec (w i) (S.rep (ψ₁ (φ m))).1.1 (S.rep (ψ₁ (φ m))).1.2.tree
        (S.L (ψ₁ (φ m))) (qmMark (ψ₁ (φ m)) (w i)) (hqmMark_mem _ _) (hqmMark_eq _ _) (q m)
      exact le_antisymm (le_of_not_gt fun hgt => hneinf (hspec.2.1 hgt))
        (le_of_not_lt fun hlt => hne0 (hspec.1 hlt))
    -- Now prove by contradiction that `(q m).1` cannot be a bubble branch infinitely often.
    by_contra hnot
    have hfreq : ∃ᶠ m in atTop,
        (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i ∧
        (q m).1 ≠ (S.rep (ψ₁ (φ m))).1.2.tree.main (pieceIdx (φ m) i) :=
      (Filter.not_eventually.mp hnot).and_eventually hpiece_ev |>.mono
        (fun _ h => ⟨h.2, h.1⟩)
    obtain ⟨ρ, hρ_mono, hρ_bub⟩ := Filter.extraction_of_frequently_atTop hfreq
    -- For each `m`, the bubble branch `(q (ρ m)).1` shares its cylinder value with two distinct marks.
    have h2m_ex : ∀ m, ∃ (j₁ j₂ : Fin S.r) (q₁ q₂ : (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.Preimage),
        j₁ ≠ j₂ ∧
        q₁ ∈ (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.puncturedNorm (pieceIdx (φ (ρ m)) i) ∧
        q₂ ∈ (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.puncturedNorm (pieceIdx (φ (ρ m)) i) ∧
        (S.L (ψ₁ (φ (ρ m)))).presentation.curve.symm
          ((S.rep (ψ₁ (φ (ρ m)))).1.2.tree.curveMk q₁) = (S.L (ψ₁ (φ (ρ m)))).y j₁ ∧
        (S.L (ψ₁ (φ (ρ m)))).presentation.curve.symm
          ((S.rep (ψ₁ (φ (ρ m)))).1.2.tree.curveMk q₂) = (S.L (ψ₁ (φ (ρ m)))).y j₂ ∧
        (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.cylinder (pieceIdx (φ (ρ m)) i) q₁.1 q₁.2 =
          (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.cylinder (pieceIdx (φ (ρ m)) i)
            (q (ρ m)).1 (q (ρ m)).2 ∧
        (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.cylinder (pieceIdx (φ (ρ m)) i) q₂.1 q₂.2 =
          (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.cylinder (pieceIdx (φ (ρ m)) i)
            (q (ρ m)).1 (q (ρ m)).2 := by
      intro m
      have hp := (hρ_bub m).1
      have hne : (q (ρ m)).1 ≠
          (S.rep (ψ₁ (φ (ρ m)))).1.2.tree.main
            ((S.rep (ψ₁ (φ (ρ m)))).1.2.tree.pieceOf (q (ρ m)).1) := by
        rw [hp]; exact (hρ_bub m).2
      have h := (hTreeComb _ S.r (S.rep (ψ₁ (φ (ρ m)))).1.2.tree (S.L (ψ₁ (φ (ρ m))))).2.2.1
        (q (ρ m)) hne
      simpa [hp] using h
    let pairSeq : ℕ → Fin S.r × Fin S.r := fun m =>
      (Classical.choose (h2m_ex m), Classical.choose (Classical.choose_spec (h2m_ex m)))
    obtain ⟨⟨j₁, j₂⟩, τ, hτ_mono, hpair⟩ := exists_subseq_eq_of_finite pairSeq
    have hj12 : j₁ ≠ j₂ := by
      have h0 := hpair 0
      have hspec := Classical.choose_spec (Classical.choose_spec (h2m_ex (τ 0)))
      rcases hspec with ⟨q₁, q₂, hne, -⟩
      have h1 : Classical.choose (h2m_ex (τ 0)) = j₁ := congrArg Prod.fst h0
      have h2 : Classical.choose (Classical.choose_spec (h2m_ex (τ 0))) = j₂ := congrArg Prod.snd h0
      rwa [← h1, ← h2]
    -- Show `Φ (w i) (L_lim.point (q0Mark j₁)) = OnePoint.some z₀` and same for `j₂`.
    have hΦ_eq_mark : ∀ (j : Fin S.r),
        (∀ m, Φ (w i) ((S.L (ψ₁ (φ (ρ (τ m))))).point (qmMark (ψ₁ (φ (ρ (τ m)))) j)) =
          Φ (w i) ((S.L (ψ₁ (φ (ρ (τ m))))).point (q (ρ (τ m))))) →
        q0Mark j = (tree.main i, x₀) := by
      intro j heq_seq
      have ht_left : Tendsto (fun m =>
          Φ (w i) ((S.L (ψ₁ (φ (ρ (τ m))))).point (qmMark (ψ₁ (φ (ρ (τ m)))) j))) atTop
          (𝓝 (Φ (w i) (L_lim.point (q0Mark j)))) :=
        ((hΦ_cont (w i)).tendsto _).comp ((hMark_tendsto j).comp
          (hψ₁_mono.tendsto_atTop.comp (hφ.comp (hρ_mono.tendsto_atTop.comp hτ_mono.tendsto_atTop))))
      have ht_right : Tendsto (fun m =>
          Φ (w i) ((S.L (ψ₁ (φ (ρ (τ m))))).point (q (ρ (τ m))))) atTop (𝓝 (OnePoint.some z₀)) :=
        hΦ_tend.comp (hρ_mono.tendsto_atTop.comp hτ_mono.tendsto_atTop)
      have hΦ_eq : Φ (w i) (L_lim.point (q0Mark j)) = OnePoint.some z₀ :=
        tendsto_nhds_unique (ht_left.congr heq_seq) ht_right
      have hspec := hΦ_spec (w i) k tree L_lim (qw₀ i) (by rw [hpi]; exact hqw₀_mem i) (hqw₀_eq_lim i) (q0Mark j)
      have hne0 : Φ (w i) (L_lim.point (q0Mark j)) ≠ OnePoint.some (0 : ℂ) := by
        rw [hΦ_eq]; exact fun h => hz₀_ne (OnePoint.coe_injective h)
      have hneinf : Φ (w i) (L_lim.point (q0Mark j)) ≠ OnePoint.infty := by
        rw [hΦ_eq]; exact OnePoint.coe_ne_infty z₀
      have hpiece_j : tree.pieceOf (q0Mark j).1 = i := by
        rw [← hpi]
        exact le_antisymm (le_of_not_gt fun hgt => hneinf (hspec.2.1 hgt))
          (le_of_not_lt fun hlt => hne0 (hspec.1 hlt))
      have hmem_j : q0Mark j ∈ tree.puncturedNorm i := by
        have h1 : q0Mark j ∈ tree.puncturedNorm (tree.pieceOf (q0Mark j).1) := hq0Mark_mem j
        rwa [hpiece_j] at h1
      have hval_j : Φ (w i) (L_lim.point (q0Mark j)) =
          OnePoint.some ((tree.cylinder i (q0Mark j).1 (q0Mark j).2).coord /
            (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord) := by
        simpa [hpi] using hspec.2.2.2.2 (by rw [hpi]; exact hmem_j)
      have hcoord_div : (tree.cylinder i (q0Mark j).1 (q0Mark j).2).coord /
          (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord =
          (tree.cylinder i (tree.main i) x₀).coord /
            (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord :=
        OnePoint.coe_injective (hval_j.symm.trans hΦ_eq)
      have hcoord : (tree.cylinder i (q0Mark j).1 (q0Mark j).2).coord =
          (tree.cylinder i (tree.main i) x₀).coord := by
        have hne : (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord ≠ 0 := AN.Cylinder.coord_ne_zero _
        simpa [div_mul_cancel₀ _ hne] using
          congrArg (· * (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord) hcoord_div
      have hcyl : tree.cylinder i (q0Mark j).1 (q0Mark j).2 = tree.cylinder i (tree.main i) x₀ :=
        cylinder_coord_injective hcoord
      exact (hTreeComb k S.r tree L_lim).2.2.2 i x₀ hneg hpos hnonnod (q0Mark j) hmem_j hcyl
    have hΦ_match : ∀ m,
        Φ (w i) ((S.L (ψ₁ (φ (ρ (τ m))))).point (qmMark (ψ₁ (φ (ρ (τ m)))) j₁)) =
          Φ (w i) ((S.L (ψ₁ (φ (ρ (τ m))))).point (q (ρ (τ m)))) ∧
        Φ (w i) ((S.L (ψ₁ (φ (ρ (τ m))))).point (qmMark (ψ₁ (φ (ρ (τ m)))) j₂)) =
          Φ (w i) ((S.L (ψ₁ (φ (ρ (τ m))))).point (q (ρ (τ m)))) := by
      intro m
      have hpm := hpair m
      have h1 : Classical.choose (h2m_ex (τ m)) = j₁ := congrArg Prod.fst hpm
      have h2 : Classical.choose (Classical.choose_spec (h2m_ex (τ m))) = j₂ :=
        congrArg Prod.snd hpm
      rcases Classical.choose_spec (Classical.choose_spec (h2m_ex (τ m))) with
        ⟨q₁, q₂, -, hq1_mem, hq2_mem, hq1_eq, hq2_eq, hq1_cyl, hq2_cyl⟩
      rw [h1] at hq1_eq
      rw [h2] at hq2_eq
      have hq_mem : q (ρ (τ m)) ∈
          (S.rep (ψ₁ (φ (ρ (τ m))))).1.2.tree.puncturedNorm (pieceIdx (φ (ρ (τ m))) i) := by
        have hp := (hρ_bub (τ m)).1
        have hne := (hρ_bub (τ m)).2
        rw [← (S.rep (ψ₁ (φ (ρ (τ m))))).1.2.tree.mem_cylinderDomain_iff
          (pieceIdx (φ (ρ (τ m))) i) (q (ρ (τ m))).1 hp (q (ρ (τ m))).2]
        simp [AN.cylinderDomain, hne]
      have hsp_q := (hΦ_spec (w i) _ _ (S.L (ψ₁ (φ (ρ (τ m)))))
        (qmMark (ψ₁ (φ (ρ (τ m)))) (w i)) (hqmMark_mem _ _) (hqmMark_eq _ _)
        (q (ρ (τ m)))).2.2.2.2 hq_mem
      have hsp_1 := (hΦ_spec (w i) _ _ (S.L (ψ₁ (φ (ρ (τ m)))))
        (qmMark (ψ₁ (φ (ρ (τ m)))) (w i)) (hqmMark_mem _ _) (hqmMark_eq _ _)
        q₁).2.2.2.2 hq1_mem
      have hsp_2 := (hΦ_spec (w i) _ _ (S.L (ψ₁ (φ (ρ (τ m)))))
        (qmMark (ψ₁ (φ (ρ (τ m)))) (w i)) (hqmMark_mem _ _) (hqmMark_eq _ _)
        q₂).2.2.2.2 hq2_mem
      have hpt1 : (S.L (ψ₁ (φ (ρ (τ m))))).point (qmMark (ψ₁ (φ (ρ (τ m)))) j₁) =
          (S.L (ψ₁ (φ (ρ (τ m))))).point q₁ := by
        simp only [FloerAuxMarks.point, hqmMark_eq, hq1_eq]
      have hpt2 : (S.L (ψ₁ (φ (ρ (τ m))))).point (qmMark (ψ₁ (φ (ρ (τ m)))) j₂) =
          (S.L (ψ₁ (φ (ρ (τ m))))).point q₂ := by
        simp only [FloerAuxMarks.point, hqmMark_eq, hq2_eq]
      constructor
      · rw [hpt1, hsp_1, hsp_q, hq1_cyl]
      · rw [hpt2, hsp_2, hsp_q, hq2_cyl]
    have hq1_eq0 := hΦ_eq_mark j₁ (fun m => (hΦ_match m).1)
    have hq2_eq0 := hΦ_eq_mark j₂ (fun m => (hΦ_match m).2)
    have hy_eq : L₀.y j₁ = L₀.y j₂ := by
      rw [← hq0Mark_eq j₁, ← hq0Mark_eq j₂, hq1_eq0, hq2_eq0]
    have hinj : finSumFinEquiv (Sum.inr j₁) = finSumFinEquiv (Sum.inr j₂) :=
      L₀.legal.1 (by simpa [Function.comp_apply, Equiv.symm_apply_apply] using hy_eq)
    exact hj12 (Sum.inr.inj (finSumFinEquiv.injective hinj))
  -- Step 8: Shared helper lemmas for `0`-limit (`negEnd` / right side of breaking node)
  -- and `∞`-limit (`posEnd` / left side of breaking node).
  have hZeroSide :
      letI := D.curves.points 0 (2 + S.r)
      ∀ (i : Fin k) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ (φ m))).1.2.tree.main
          (S.rep (ψ₁ (φ m))).1.2.tree.negEnd (S.rep (ψ₁ (φ m))).1.2.tree.posEnd
          ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop
          (𝓝 (L_lim.point (tree.negPoint i))) →
        (∀ᶠ m in atTop, (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 ≤ pieceIdx (φ m) i) ∧
        ∀ R : ℝ, ∀ᶠ m in atTop,
          (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i →
            ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
              ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
              sShift (φ m) i < R := by
    letI := D.curves.points 0 (2 + S.r)
    intro i φ hφ q hdom htend
    have hΦ_tend : Tendsto (fun m => Φ (w i) ((S.L (ψ₁ (φ m))).point (q m))) atTop
        (𝓝 (Φ (w i) (L_lim.point (tree.negPoint i)))) :=
      ((hΦ_cont (w i)).tendsto _).comp htend
    have hpi : tree.pieceOf (qw₀ i).1 = i := (hqw₀_mem i).1
    have hΦ_lim : Φ (w i) (L_lim.point (tree.negPoint i)) = OnePoint.some (0 : ℂ) := by
      have hspec := hΦ_spec (w i) k tree L_lim (qw₀ i) (by rw [hpi]; exact hqw₀_mem i) (hqw₀_eq_lim i) (tree.negPoint i)
      exact hspec.2.2.1 (by rw [hpi])
    rw [hΦ_lim] at hΦ_tend
    constructor
    · filter_upwards [eventually_norm_lt_of_tendsto_zero hΦ_tend one_pos] with m hm
      by_contra hgt
      push_neg at hgt
      have hspec := hΦ_spec (w i) _ _ (S.L (ψ₁ (φ m))) (qmMark (ψ₁ (φ m)) (w i))
        (hqmMark_mem _ _) (hqmMark_eq _ _) (q m)
      exact hm.1 (hspec.2.1 hgt)
    · intro R
      have hε : 0 < Real.exp (R - (tree.cylinder i (qw₀ i).1 (qw₀ i).2).2) := Real.exp_pos _
      filter_upwards [eventually_norm_lt_of_tendsto_zero hΦ_tend hε] with m hm hp
      have hmem : q m ∈ (S.rep (ψ₁ (φ m))).1.2.tree.puncturedNorm (pieceIdx (φ m) i) := by
        have h1 := ((S.rep (ψ₁ (φ m))).1.2.tree.mem_cylinderDomain_iff
          ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 rfl (q m).2).mp (hdom m)
        rwa [hp] at h1
      have hspec := (hΦ_spec (w i) _ _ (S.L (ψ₁ (φ m))) (qmMark (ψ₁ (φ m)) (w i))
        (hqmMark_mem _ _) (hqmMark_eq _ _) (q m)).2.2.2.2 hmem
      have hlt := hm.2 _ hspec
      rw [norm_cylinder_coord_div] at hlt
      have hexp := Real.exp_lt_exp.mp hlt
      dsimp only [sShift]
      rw [hp]
      dsimp only [pieceIdx]
      linarith
  have hInftySide :
      letI := D.curves.points 0 (2 + S.r)
      ∀ (i : Fin k) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ (φ m))).1.2.tree.main
          (S.rep (ψ₁ (φ m))).1.2.tree.negEnd (S.rep (ψ₁ (φ m))).1.2.tree.posEnd
          ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop
          (𝓝 (L_lim.point (tree.posPoint i))) →
        (∀ᶠ m in atTop, pieceIdx (φ m) i ≤ (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) ∧
        ∀ R : ℝ, ∀ᶠ m in atTop,
          (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i →
            R < ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
              ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
              sShift (φ m) i := by
    letI := D.curves.points 0 (2 + S.r)
    intro i φ hφ q hdom htend
    have hΦ_tend : Tendsto (fun m => Φ (w i) ((S.L (ψ₁ (φ m))).point (q m))) atTop
        (𝓝 (Φ (w i) (L_lim.point (tree.posPoint i)))) :=
      ((hΦ_cont (w i)).tendsto _).comp htend
    have hpi : tree.pieceOf (qw₀ i).1 = i := (hqw₀_mem i).1
    have hΦ_lim : Φ (w i) (L_lim.point (tree.posPoint i)) = OnePoint.infty := by
      have hspec := hΦ_spec (w i) k tree L_lim (qw₀ i) (by rw [hpi]; exact hqw₀_mem i) (hqw₀_eq_lim i) (tree.posPoint i)
      exact hspec.2.2.2.1 (by rw [hpi])
    rw [hΦ_lim] at hΦ_tend
    constructor
    · filter_upwards [eventually_norm_gt_of_tendsto_infty hΦ_tend 0] with m hm
      by_contra hlt
      push_neg at hlt
      have hspec := hΦ_spec (w i) _ _ (S.L (ψ₁ (φ m))) (qmMark (ψ₁ (φ m)) (w i))
        (hqmMark_mem _ _) (hqmMark_eq _ _) (q m)
      exact hm.1 (hspec.1 hlt)
    · intro R
      let Mbound : ℝ := Real.exp (R - (tree.cylinder i (qw₀ i).1 (qw₀ i).2).2)
      filter_upwards [eventually_norm_gt_of_tendsto_infty hΦ_tend Mbound] with m hm hp
      have hmem : q m ∈ (S.rep (ψ₁ (φ m))).1.2.tree.puncturedNorm (pieceIdx (φ m) i) := by
        have h1 := ((S.rep (ψ₁ (φ m))).1.2.tree.mem_cylinderDomain_iff
          ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 rfl (q m).2).mp (hdom m)
        rwa [hp] at h1
      have hspec := (hΦ_spec (w i) _ _ (S.L (ψ₁ (φ m))) (qmMark (ψ₁ (φ m)) (w i))
        (hqmMark_mem _ _) (hqmMark_eq _ _) (q m)).2.2.2.2 hmem
      have hgt := hm.2 _ hspec
      rw [norm_cylinder_coord_div] at hgt
      have hexp := Real.exp_lt_exp.mp hgt
      dsimp only [sShift]
      rw [hp]
      dsimp only [pieceIdx]
      linarith
  -- Step 9: Prove `sShift_gap`.
  have hsShift_gap :
      ∀ (i : Fin k) (hi : i.val + 1 < k) (R : ℝ),
        let j : Fin k := ⟨i.val + 1, hi⟩
        ∀ᶠ m in atTop, pieceIdx m i = pieceIdx m j → R < sShift m j - sShift m i := by
    intro i hi R
    let j : Fin k := ⟨i.val + 1, hi⟩
    letI := D.curves.points 0 (2 + S.r)
    have hΦ_tend : Tendsto (fun m => Φ (w i) ((S.L (ψ₁ m)).point (qmMark (ψ₁ m) (w j))))
        atTop (𝓝 (Φ (w i) (L_lim.point (qw₀ j)))) :=
      ((hΦ_cont (w i)).tendsto _).comp ((hWMark_tendsto j).comp hψ₁_mono.tendsto_atTop)
    have hΦ_lim : Φ (w i) (L_lim.point (qw₀ j)) = OnePoint.infty := by
      have hp1 : tree.pieceOf (qw₀ i).1 = i := (hqw₀_mem i).1
      have hp2 : tree.pieceOf (qw₀ j).1 = j := (hqw₀_mem j).1
      have hspec := hΦ_spec (w i) k tree L_lim (qw₀ i) (by rw [hp1]; exact hqw₀_mem i) (hqw₀_eq_lim i) (qw₀ j)
      exact hspec.2.1 (by rw [hp1, hp2]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
    rw [hΦ_lim] at hΦ_tend
    let Mbound : ℝ := Real.exp (R + (tree.cylinder j (qw₀ j).1 (qw₀ j).2).2 -
      (tree.cylinder i (qw₀ i).1 (qw₀ i).2).2)
    filter_upwards [eventually_norm_gt_of_tendsto_infty hΦ_tend Mbound] with m hm heq
    have hmem : qmMark (ψ₁ m) (w j) ∈ (S.rep (ψ₁ m)).1.2.tree.puncturedNorm (pieceIdx m i) := by
      have h1 := hqmMark_mem (ψ₁ m) (w j)
      change qmMark (ψ₁ m) (w j) ∈ (S.rep (ψ₁ m)).1.2.tree.puncturedNorm (pieceIdx m j) at h1
      rwa [← heq] at h1
    have hspec := (hΦ_spec (w i) _ _ (S.L (ψ₁ m)) (qmMark (ψ₁ m) (w i))
      (hqmMark_mem _ _) (hqmMark_eq _ _) (qmMark (ψ₁ m) (w j))).2.2.2.2 hmem
    have hgt := hm.2 _ hspec
    rw [norm_cylinder_coord_div] at hgt
    have hexp := Real.exp_lt_exp.mp hgt
    dsimp only [sShift]
    have hcyl_eq :
        ((S.rep (ψ₁ m)).1.2.tree.cylinder (pieceIdx m i) (qmMark (ψ₁ m) (w j)).1
          (qmMark (ψ₁ m) (w j)).2).2 =
        ((S.rep (ψ₁ m)).1.2.tree.cylinder (pieceIdx m j) (qmMark (ψ₁ m) (w j)).1
          (qmMark (ψ₁ m) (w j)).2).2 := by
      rw [heq]
    dsimp only [pieceIdx] at hcyl_eq
    linarith
  -- Step 10: Prove `exists_approx`.
  have hexists_approx :
      letI := D.curves.points 0 (2 + S.r)
      ∀ (i : Fin k) (q₀ : tree.Preimage), q₀ ∈ tree.puncturedNorm i →
        ∃ q : ∀ m : ℕ, (S.rep (ψ₁ m)).1.2.tree.Preimage,
          (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ m)).1.2.tree.main
            (S.rep (ψ₁ m)).1.2.tree.negEnd (S.rep (ψ₁ m)).1.2.tree.posEnd
            ((S.rep (ψ₁ m)).1.2.tree.pieceOf (q m).1) (q m).1) ∧
          Tendsto (fun m => (S.L (ψ₁ m)).point (q m)) atTop (𝓝 (L_lim.point q₀)) := by
    letI := D.curves.points 0 (2 + S.r)
    intro i q₀ hq₀
    obtain ⟨p, hp_tend⟩ := hApproxAll.2 (L_lim.presentation.curve.symm (tree.curveMk q₀))
    let q' : ∀ m : ℕ, (S.rep (ψ₁ m)).1.2.tree.Preimage := fun m =>
      Classical.choose (Quotient.exists_rep ((S.L (ψ₁ m)).presentation.curve (p (ψ₁ m))))
    have hq'_eq : ∀ m, (S.L (ψ₁ m)).point (q' m) =
        GW.intoUniversal (S.L (ψ₁ m)).markedCurve (p (ψ₁ m)) := by
      intro m
      have hrep : (S.rep (ψ₁ m)).1.2.tree.curveMk (q' m) =
          (S.L (ψ₁ m)).presentation.curve (p (ψ₁ m)) :=
        Classical.choose_spec (Quotient.exists_rep ((S.L (ψ₁ m)).presentation.curve (p (ψ₁ m))))
      simp only [FloerAuxMarks.point, hrep, Homeomorph.symm_apply_apply]
    have hq'_tend : Tendsto (fun m => (S.L (ψ₁ m)).point (q' m)) atTop (𝓝 (L_lim.point q₀)) :=
      (hp_tend.comp hψ₁_mono.tendsto_atTop).congr (fun m => (hq'_eq m).symm)
    -- Eventually `q' m` avoids `negPoint` and `posPoint`, hence lies in `cylinderDomain`.
    have hΦ_tend : Tendsto (fun m => Φ (w i) ((S.L (ψ₁ m)).point (q' m))) atTop
        (𝓝 (Φ (w i) (L_lim.point q₀))) :=
      ((hΦ_cont (w i)).tendsto _).comp hq'_tend
    have hpi : tree.pieceOf (qw₀ i).1 = i := (hqw₀_mem i).1
    have hΦ_lim : Φ (w i) (L_lim.point q₀) =
        OnePoint.some ((tree.cylinder i q₀.1 q₀.2).coord /
          (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord) := by
      have hspec := hΦ_spec (w i) k tree L_lim (qw₀ i) (by rw [hpi]; exact hqw₀_mem i) (hqw₀_eq_lim i) q₀
      simpa [hpi] using hspec.2.2.2.2 (by rw [hpi]; exact hq₀)
    set z₀ : ℂ := (tree.cylinder i q₀.1 q₀.2).coord /
      (tree.cylinder i (qw₀ i).1 (qw₀ i).2).coord
    have hz₀_ne : z₀ ≠ 0 := div_ne_zero (AN.Cylinder.coord_ne_zero _) (AN.Cylinder.coord_ne_zero _)
    rw [hΦ_lim] at hΦ_tend
    have hU_open : IsOpen ((OnePoint.some : ℂ → AN.RiemannSphere) '' ({(0 : ℂ)}ᶜ)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_compl_singleton
    have hdom_ev : ∀ᶠ m in atTop,
        (q' m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ m)).1.2.tree.main
          (S.rep (ψ₁ m)).1.2.tree.negEnd (S.rep (ψ₁ m)).1.2.tree.posEnd
          ((S.rep (ψ₁ m)).1.2.tree.pieceOf (q' m).1) (q' m).1 := by
      filter_upwards [hΦ_tend.eventually (hU_open.mem_nhds ⟨z₀, hz₀_ne, rfl⟩)] with m hm
      rcases hm with ⟨z, hz0, hzm⟩
      have hne0 : Φ (w i) ((S.L (ψ₁ m)).point (q' m)) ≠ OnePoint.some (0 : ℂ) := by
        rw [← hzm]; exact fun h => hz0 (OnePoint.coe_injective h)
      have hneinf : Φ (w i) ((S.L (ψ₁ m)).point (q' m)) ≠ OnePoint.infty := by
        rw [← hzm]; exact OnePoint.coe_ne_infty z
      have hspec := hΦ_spec (w i) _ _ (S.L (ψ₁ m)) (qmMark (ψ₁ m) (w i))
        (hqmMark_mem _ _) (hqmMark_eq _ _) (q' m)
      have hp : (S.rep (ψ₁ m)).1.2.tree.pieceOf (q' m).1 = pieceIdx m i :=
        le_antisymm (le_of_not_gt fun hgt => hneinf (hspec.2.1 hgt))
          (le_of_not_lt fun hlt => hne0 (hspec.1 hlt))
      have hneneg : q' m ≠ (S.rep (ψ₁ m)).1.2.tree.negPoint (pieceIdx m i) :=
        fun h => hne0 (hspec.2.2.1 h)
      have hnepos : q' m ≠ (S.rep (ψ₁ m)).1.2.tree.posPoint (pieceIdx m i) :=
        fun h => hneinf (hspec.2.2.2.1 h)
      rw [((S.rep (ψ₁ m)).1.2.tree.mem_cylinderDomain_iff _ (q' m).1 rfl (q' m).2)]
      refine ⟨rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      rw [hp]
      exact ⟨hneneg, hnepos⟩
    -- Patch the finitely many indices outside `cylinderDomain` with `qmMark (ψ₁ m) (w i)`.
    let q : ∀ m : ℕ, (S.rep (ψ₁ m)).1.2.tree.Preimage := fun m =>
      if (q' m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ m)).1.2.tree.main
          (S.rep (ψ₁ m)).1.2.tree.negEnd (S.rep (ψ₁ m)).1.2.tree.posEnd
          ((S.rep (ψ₁ m)).1.2.tree.pieceOf (q' m).1) (q' m).1
      then q' m else qmMark (ψ₁ m) (w i)
    refine ⟨q, ?_, ?_⟩
    · intro m
      dsimp only [q]
      split_ifs with h
      · exact h
      · exact ((S.rep (ψ₁ m)).1.2.tree.mem_cylinderDomain_iff _ _ rfl _).mpr
          (hqmMark_mem (ψ₁ m) (w i))
    · refine hq'_tend.congr' ?_
      filter_upwards [hdom_ev] with m hm
      simp [q, hm]
  -- Assemble `FloerDomainLimit S`.
  refine ⟨{
    ψ₁ := ψ₁
    ψ₁_mono := hψ₁_mono
    k := k
    tree := tree
    L_lim := L_lim
    L_lim_rigid := hL₀_rigid
    base_eq := hL₀_base
    pieceIdx := pieceIdx
    pieceIdx_mono := hpieceIdx_mono
    pieceIdx_surj := hpieceIdx_surj
    sShift := sShift
    punctured_tendsto := hpunctured
    main_branch_eventually := hmain_ev
    negEnd_tendsto := hZeroSide ⟨0, by have := tree.one_le; omega⟩
    posEnd_tendsto := hInftySide ⟨k - 1, by have := tree.one_le; omega⟩
    breakingNode_tendsto := by
      intro i hi j φ hφ q hdom htend
      have hleft := hInftySide i φ hφ q hdom htend
      have htend_j :
          letI := D.curves.points 0 (2 + S.r)
          Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop
            (𝓝 (L_lim.point (tree.negPoint j))) := by
        have heq : L_lim.point (tree.posPoint i) = L_lim.point (tree.negPoint j) := by
          simp only [FloerAuxMarks.point, tree.curveMk_posPoint_eq_negPoint i hi]
          rfl
        rwa [heq] at htend
      have hright := hZeroSide j φ hφ q hdom htend_j
      exact ⟨hleft.1.and hright.1, hleft.2, hright.2⟩
    sShift_gap := hsShift_gap
    exists_approx := hexists_approx
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomain.Basic
end

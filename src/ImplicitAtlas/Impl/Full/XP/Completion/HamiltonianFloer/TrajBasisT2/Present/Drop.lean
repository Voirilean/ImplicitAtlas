import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Dom
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Sphere
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Unstable
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Reduction
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Injectivity
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.LiftAndHolo

/-!
# Forgetting one auxiliary mark

Trajectories close to `c` with respect to the marks `L` plus one more smooth point can be marked so
that they are close to `c` with respect to `L`. If forgetting the extra mark of the nearby curves
leaves them stable, this is the continuity of the forgetful map. Otherwise the last mark of the
nearby curves lies on a component which the limit turns into a constant bubble with at most two
special points, contradicting the stability of the nearby trajectory.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Drop

open Graph Marks Dom

/-- Marks whose last point can be forgotten without losing stability are obtained by adding a
point. -/
theorem exists_initMarks {l r : ℕ} {T : AN.FloerCylinderTree l} (N : FloerAuxMarks T (r+1))
    (hr : 0 < r)
    (hs : DM.IsStable (DM.markedRelation 0 (2+r))
      (DM.dropAux (g := 0) (n := 2+r) (r := 1) N.markedCurve.val)) :
    ∃ (K : FloerAuxMarks T r) (w : K.presentation.marked.curve.C)
      (hw : w ∉ K.presentation.marked.curve.nodes) (hwm : w ∉ Set.range K.markedCurve.val.mark),
      N = addOne K w hw hwm := by
  have hmark : (fun i : Fin (2+r) => (DM.dropAux (g := 0) (n := 2+r) (r := 1)
        N.markedCurve.val).mark i) =
      Sum.elim N.presentation.marked.mark
        (Fin.init (α := fun _ => N.presentation.marked.curve.C) N.y) ∘ finSumFinEquiv.symm := by
    funext i
    obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective i
    change N.markedCurve.val.mark (Fin.castAdd 1 (finSumFinEquiv w)) =
      Sum.elim N.presentation.marked.mark
        (Fin.init (α := fun _ => N.presentation.marked.curve.C) N.y)
        (finSumFinEquiv.symm (finSumFinEquiv w))
    rw [Equiv.symm_apply_apply]
    rcases w with a | j
    · have h1 : (Fin.castAdd 1 (finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin r)) : Fin (2+(r+1))) =
          finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin (r+1)) := Fin.ext (by simp)
      rw [h1]
      exact addMarks_old _ _ _ _ a
    · have h1 : (Fin.castAdd 1 (finSumFinEquiv (Sum.inr j : Fin 2 ⊕ Fin r)) : Fin (2+(r+1))) =
          finSumFinEquiv (Sum.inr j.castSucc : Fin 2 ⊕ Fin (r+1)) := Fin.ext (by simp)
      rw [h1]
      exact addMarks_new _ _ _ _ j.castSucc
  have hlegal : GW.legalMarks N.presentation.marked.curve.ν
      (Sum.elim N.presentation.marked.mark
        (Fin.init (α := fun _ => N.presentation.marked.curve.C) N.y) ∘ finSumFinEquiv.symm) := by
    rw [← hmark]
    exact (DM.dropAux (g := 0) (n := 2+r) (r := 1) N.markedCurve.val).legal
  have he : DM.addMarks N.presentation.marked r
      (Fin.init (α := fun _ => N.presentation.marked.curve.C) N.y) hlegal =
      DM.dropAux (g := 0) (n := 2+r) (r := 1) N.markedCurve.val :=
    Remark.markedCurve_ext rfl (heq_of_eq hmark.symm)
  let K : FloerAuxMarks T r :=
    { positive := hr
      presentation := N.presentation
      y := Fin.init (α := fun _ => N.presentation.marked.curve.C) N.y
      legal := hlegal
      stable := by
        rw [he]
        exact hs }
  have hw : (N.y (Fin.last r) : K.presentation.marked.curve.C) ∉
      K.presentation.marked.curve.nodes := marks_not_node N (Fin.last r)
  have hwm : (N.y (Fin.last r) : K.presentation.marked.curve.C) ∉
      Set.range K.markedCurve.val.mark := by
    refine snoc_not_range K _ (fun i => marks_ne_end N (Fin.last r) i) (fun j hj => ?_)
    have := injective_marks N (hj : N.y (Fin.last r) = N.y j.castSucc)
    exact absurd this (Fin.castSucc_lt_last j).ne'
  refine ⟨K, N.y (Fin.last r), hw, hwm, ?_⟩
  exact ext_marks rfl (heq_of_eq (Fin.snoc_init_self
    (α := fun _ => N.presentation.marked.curve.C) N.y).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- On a branch along which the cylinder map is constant and whose almost complex structure is
frozen, the Floer equation says that the map is holomorphic. -/
theorem holomorphic_of_bubble {k : ℕ} (b : FloerTrajectory σ γm γp k) (c : b.tree.Branch)
    (hc : ∀ i, c ≠ b.tree.main i) (x0 x : AN.RiemannSphere) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (b.building.map (b.tree.pieceOf c) c) x (Complex.I * v : ℂ) =
      (σ.almostComplex (b.line.line (b.tree.pieceOf c)
          (b.tree.cylinder (b.tree.pieceOf c) c x0).2)).endo
        (b.building.map (b.tree.pieceOf c) c x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (b.building.map (b.tree.pieceOf c) c) x v) := by
  have hdu : AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd (b.tree.pieceOf c) c =
      Set.univ := if_neg (hc _)
  have hconst : ∀ y, b.tree.cylinder (b.tree.pieceOf c) c y =
      b.tree.cylinder (b.tree.pieceOf c) c x0 := fun y =>
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.cylinder_bubble_const
      b.tree (b.tree.pieceOf c) c rfl (hc _) y x0
  have hZ : (fun y => (b.tree.cylinder (b.tree.pieceOf c) c y).coord) =
      fun _ => (b.tree.cylinder (b.tree.pieceOf c) c x0).coord :=
    funext fun y => congrArg _ (hconst y)
  have hd : ∀ w : ℂ, cylinderDifferential b.tree (b.tree.pieceOf c) c x w = (0, 0) := by
    intro w
    have h0 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun y => (b.tree.cylinder (b.tree.pieceOf c) c y).coord) x w : ℂ) = 0 := by
      rw [hZ, mfderiv_const]
      rfl
    unfold cylinderDifferential
    dsimp only
    rw [h0]
    simp
  have he := b.equation (b.tree.pieceOf c) c rfl x (by rw [hdu]; trivial) v
  have h1 := congrArg Prod.fst he
  simp only [floerJ, cylinderJ, hd] at h1
  simp only [cylinderA, zero_smul, sub_zero, smul_zero, add_zero] at h1
  rw [hconst x] at h1
  exact h1.symm

/-- Along nearby curves which all become unstable after forgetting the new mark, there is no
convergence: the limit trajectory would force a nearby trajectory to carry an unstable constant
bubble. -/
theorem false_of_unstable (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves) {l r : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (hL : L.Rigid)
    (z : L.presentation.marked.curve.C) (hz : z ∉ L.presentation.marked.curve.nodes)
    (hzm : z ∉ Set.range L.markedCurve.val.mark)
    (b : ℕ → StableTrajectory σ γm γp) (N : ∀ m, FloerAuxMarks (b m).1.2.tree (r+1))
    (hN : ∀ θ > 0, ∀ᶠ m in atTop, Close D (b m).1.2 (N m) c (addOne L z hz hzm) θ)
    (hns : ∀ m, ¬ DM.IsStable (DM.markedRelation 0 (2+r))
      (DM.dropAux (g := 0) (n := 2+r) (r := 1) (N m).markedCurve.val)) : False := by
  have hm : stableRange 0 (2+r) := by
    unfold stableRange
    have := L.positive
    omega
  have hm1 : stableRange 0 (2+(r+1)) := by
    unfold stableRange
    omega
  have hzm0 : ∀ i : Fin 2, z ≠ L.presentation.marked.mark i := by
    intro i hi
    have he : L.markedCurve.val.mark (finSumFinEquiv (Sum.inl i)) =
        L.presentation.marked.mark i := addMarks_old _ _ _ _ i
    exact hzm ⟨finSumFinEquiv (Sum.inl i), he.trans hi.symm⟩
  obtain ⟨qz, hqz, hqzd, hquniq⟩ := preimage_of_smooth L.presentation z hz hzm0
  have hzq : L.presentation.curve.symm (c.tree.curveMk qz) = z := by
    rw [hqz, Homeomorph.symm_apply_apply]
  have hqzd' : qz ∈ dom c := hqzd
  have hat := h.atlas r hm
  have hat1 := h.atlas (r+1) hm1
  have hswap := h.reorder r 2 (Equiv.swap (0 : Fin 2) 1) (by unfold stableRange; omega)
  obtain ⟨G, hGc, hG⟩ := Forget.forget_universal D.curves 0 (2+r) hm (A 0 (2+(r+1)) hm1)
    hat1 (h.lastSection r hm) (h.lastSection (r+1) hm1) hfib hswap
  letI := D.curves.points 0 (2+r)
  letI := D.curves.points 0 (2+(r+1))
  letI := D.curves.points 0 (2+r+1)
  letI := D.curves.curves 0 (2+(r+1))
  letI := D.curves.curves 0 (2+r+1)
  obtain ⟨e1, he1⟩ := h.lastSection r hm
  let B : ∀ m, DM.StableMarked 0 (2+r+1) := fun m => (N m).markedCurve
  have s : ∀ m, Stabilization (n := 2+r) (r := 1) (B m).val := fun m =>
    Classical.choice
      (ImplicitAtlas.Impl.Full.GW.GromovSeparated.exists_stabilization hm (h.lastSection r hm) (B m))
  let q0 : ℕ → DM.PointedClasses 0 (2+r) := fun m =>
    intoUniversal (s m).target ((s m).contract ((B m).val.mark (Fin.last (2+r))))
  have he1' : ∀ m, e1 (DMcoarsePoint _ (B m)) = q0 m := fun m => (he1 (B m) (s m)).1
  -- the normalization component carrying the last mark of the nearby curves
  let cm : ∀ m, (b m).1.2.tree.Branch := fun m =>
    ((N m).presentation.normal (lastLift (n := 2+r) (B m))).1
  have hcomp : ∀ m y, (N m).presentation.normal.symm (cm m, y) ∈
      connectedComponent (lastLift (n := 2+r) (B m)) := by
    intro m y
    have hcont : Continuous (fun y : AN.RiemannSphere =>
        (N m).presentation.normal.symm (cm m, y)) :=
      (N m).presentation.normal.symm.continuous.comp (continuous_const.prod_mk continuous_id)
    have hmem : lastLift (n := 2+r) (B m) ∈ Set.range (fun y : AN.RiemannSphere =>
        (N m).presentation.normal.symm (cm m, y)) :=
      ⟨((N m).presentation.normal (lastLift (n := 2+r) (B m))).2,
        (N m).presentation.normal.symm_apply_apply _⟩
    exact (isPreconnected_range hcont).subset_connectedComponent hmem ⟨y, rfl⟩
  have hpt : ∀ m y, (N m).presentation.curve.symm ((b m).1.2.tree.curveMk (cm m, y)) =
      (N m).presentation.marked.curve.ν ((N m).presentation.normal.symm (cm m, y)) := by
    intro m y
    apply (N m).presentation.curve.injective
    rw [(N m).presentation.curve.apply_symm_apply, (N m).presentation.commute,
      (N m).presentation.normal.apply_symm_apply]
  have hE' : ∀ m y, (s m).contract
        ((N m).presentation.marked.curve.ν ((N m).presentation.normal.symm (cm m, y))) =
      (s m).contract ((B m).val.mark (Fin.last (2+r))) := by
    intro m y
    have hE := (singleForgetReduction 0 (2+r) hm (B m) (s m)).2 (hns m)
    refine (hE.1 _ _).2 (Or.inr ⟨?_, ?_⟩)
    · exact ⟨_, hcomp m y, rfl⟩
    · exact ⟨lastLift (n := 2+r) (B m), mem_connectedComponent, lastLift_ν (B m)⟩
  have hGq : ∀ m y, G ((N m).point (cm m, y)) = q0 m := by
    intro m y
    have h1 : (N m).point (cm m, y) = intoUniversal (B m)
        ((N m).presentation.marked.curve.ν ((N m).presentation.normal.symm (cm m, y))) :=
      congrArg (intoUniversal (B m)) (hpt m y)
    rw [h1, hG (B m) (s m)]
    exact congrArg (intoUniversal (s m).target) (hE' m y)
  have hunst : ∀ m, unstableRational (DM.dropAux (g := 0) (n := 2+r) (r := 1) (B m).val)
      (ConnectedComponents.mk (lastLift (n := 2+r) (B m))) := fun m =>
    unstable_last (n := 2+r) (B m)
      (noUnstableRational_of_isStable 0 (2+r+1) (B m).val (B m).property)
      (s m).target.property (s m).contracts (hns m)
  -- the marked curves converge, so the forgotten points converge to `qz`
  have hKcl : @IsClosed _ (prodM D (r+1)).toUniformSpace.toTopologicalSpace
      (c.toData.wholeGraph D (addOne L z hz hzm)) := by
    rw [wholeGraph_eq_closure D c (addOne L z hz hzm)]
    exact isClosed_closure
  have hsh : ∀ θ > 0, ∀ᶠ m in atTop, metricGraphClose (prodM D (r+1))
      (@closure _ (prodM D (r+1)).toUniformSpace.toTopologicalSpace
        ((fun q => (val (b m).1.2 q, (N m).point q)) '' dom (b m).1.2))
      (c.toData.wholeGraph D (addOne L z hz hzm)) θ :=
    fun θ hθ => (hN θ hθ).mono fun m hm => (close_iff D _ _ _ _ _).1 hm
  have hgraph : (val c qz, (addOne L z hz hzm).point qz) ∈
      c.toData.wholeGraph D (addOne L z hz hzm) := by
    rw [wholeGraph_eq_image D hfib c (addOne L z hz hzm)]
    exact ⟨(qz, val c qz), subset_closure ⟨qz, hqzd', rfl⟩, rfl⟩
  obtain ⟨p1, hp1, hp1lim⟩ := @seq_of_graphClose _ (prodM D (r+1)) _ _ hsh _ hgraph
  have hp1lim' : Tendsto p1 atTop (𝓝 (val c qz, (addOne L z hz hzm).point qz)) := hp1lim
  have hproj : Continuous (UniversalCurve.coarseProjQuot (markedRelation 0 (2+(r+1)))) :=
    hat1.2.2.2.2.1
  have hcoarse : Tendsto (fun m => DMcoarsePoint (markedRelation 0 (2+(r+1))) (B m)) atTop
      (𝓝 (DMcoarsePoint (markedRelation 0 (2+(r+1))) (addOne L z hz hzm).markedCurve)) := by
    refine ((hproj.tendsto _).comp hp1lim'.snd_nhds).congr' ?_
    filter_upwards [hp1] with m hm
    obtain ⟨x, -, hx⟩ := hm
    simp only [Function.comp_apply, ← hx]
    rfl
  have hLq : L.point qz = intoUniversal L.markedCurve z :=
    congrArg (intoUniversal L.markedCurve) hzq
  have hq0 : Tendsto q0 atTop (𝓝 (L.point qz)) := by
    have h1 := (e1.continuous.tendsto _).comp hcoarse
    have h2 : e1 (DMcoarsePoint _ (addOne L z hz hzm).markedCurve) = L.point qz := by
      rw [addOne_markedCurve]
      rw [AddMark.lastSection_addMark hm e1 he1 L.markedCurve z hz hzm]
      exact hLq.symm
    have h3 : Tendsto q0 atTop (𝓝 (e1 (DMcoarsePoint _ (addOne L z hz hzm).markedCurve))) :=
      h1.congr fun m => he1' m
    rwa [h2] at h3
  -- the whole images of the last components converge to the image of `qz`
  have step1 : ∀ U : Set (GraphSpace X n), IsOpen U → val c qz ∈ U →
      ∀ᶠ m in atTop, ∀ y, (cm m, y) ∈ dom (b m).1.2 → val (b m).1.2 (cm m, y) ∈ U := by
    intro U hU hqU
    refine Classical.byContradiction fun hcon => ?_
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hcon)
    have hbad' : ∀ i, ∃ y, (cm (φ i), y) ∈ dom (b (φ i)).1.2 ∧
        val (b (φ i)).1.2 (cm (φ i), y) ∉ U := by
      intro i
      refine Classical.byContradiction fun hno => hbad i fun y hy => ?_
      exact Classical.byContradiction fun hv => hno ⟨y, hy, hv⟩
    choose y hyd hyU using hbad'
    have hcpt : @CompactSpace _ (prodM D (r+1)).toUniformSpace.toTopologicalSpace :=
      @instCompactSpaceProd _ _ _ _ (compact_graph M n) hat1.2.2.1
    have hfc : @FirstCountableTopology _ (prodM D (r+1)).toUniformSpace.toTopologicalSpace :=
      @UniformSpace.firstCountableTopology _ (prodM D (r+1)).toUniformSpace
        (@EMetric.instIsCountablyGeneratedUniformity _
          (prodM D (r+1)).toPseudoMetricSpace.toPseudoEMetricSpace)
    obtain ⟨⟨g, p⟩, -, ψ, hψ, hlim⟩ :=
      @IsCompact.tendsto_subseq _ (prodM D (r+1)).toUniformSpace.toTopologicalSpace hfc Set.univ
        (fun i => (val (b (φ i)).1.2 (cm (φ i), y i), (N (φ i)).point (cm (φ i), y i)))
        (@isCompact_univ _ (prodM D (r+1)).toUniformSpace.toTopologicalSpace hcpt)
        (fun _ => Set.mem_univ _)
    have hlim' : @Tendsto ℕ (GraphSpace X n × DM.PointedClasses 0 (2+(r+1)))
        (fun i => (val (b (φ (ψ i))).1.2 (cm (φ (ψ i)), y (ψ i)),
          (N (φ (ψ i))).point (cm (φ (ψ i)), y (ψ i)))) atTop (𝓝 (g, p)) := hlim
    have hmem : (g, p) ∈ c.toData.wholeGraph D (addOne L z hz hzm) :=
      @mem_of_graphClose_seq _ (prodM D (r+1))
        (fun m => (fun q => (val (b m).1.2 q, (N m).point q)) '' dom (b m).1.2) _ hKcl hsh
        (fun i => φ (ψ i)) (hφ.comp hψ)
        (fun i => (val (b (φ (ψ i))).1.2 (cm (φ (ψ i)), y (ψ i)),
          (N (φ (ψ i))).point (cm (φ (ψ i)), y (ψ i))))
        (fun i => ⟨(cm (φ (ψ i)), y (ψ i)), hyd (ψ i), rfl⟩) (g, p) hlim
    have hval : Tendsto (fun i => val (b (φ (ψ i))).1.2 (cm (φ (ψ i)), y (ψ i))) atTop (𝓝 g) :=
      hlim'.fst_nhds
    have hpnt : Tendsto (fun i => (N (φ (ψ i))).point (cm (φ (ψ i)), y (ψ i))) atTop (𝓝 p) :=
      hlim'.snd_nhds
    have hGp : G p = L.point qz := by
      refine tendsto_nhds_unique ((hGc.tendsto p).comp hpnt) ?_
      refine (hq0.comp (hφ.comp hψ).tendsto_atTop).congr fun i => ?_
      exact (hGq (φ (ψ i)) (y (ψ i))).symm
    rw [wholeGraph_eq_image D hfib c (addOne L z hz hzm)] at hmem
    obtain ⟨⟨v, g'⟩, hvg, he⟩ := hmem
    have hg' : g' = g := congrArg Prod.fst he
    have hp : (addOne L z hz hzm).point v = p := congrArg Prod.snd he
    have hLv : L.point v = L.point qz := by
      rw [← hGp, ← hp]
      exact (forget_addOne_point L z hz hzm G hG v).symm
    have hvq : v = qz := hquniq v ((L.point_eq_iff hL v qz).1 hLv)
    rw [hvq, hg'] at hvg
    have hgU : g ∈ U := by
      rw [Gam_val c hvg hqzd']
      exact hqU
    have hev : ∀ᶠ i in atTop, val (b (φ (ψ i))).1.2 (cm (φ (ψ i)), y (ψ i)) ∈ U :=
      hval.eventually (hU.mem_nhds hgU)
    obtain ⟨i, hi⟩ := hev.exists
    exact hyU (ψ i) hi
  -- a neighbourhood of `val c qz` which contains only trivial images
  obtain ⟨Ux, hUx, hx0, W, hW, hsph⟩ :=
    Sphere.sphere_const M σ.almostComplex σ.complex_smooth (val c qz).1 (val c qz).2.2
  have hpi : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).1 h0
    rw [zsmul_eq_mul] at hk
    have h2 : ((k : ℝ) * 2) * Real.pi = 1 * Real.pi := by
      rw [one_mul]
      linear_combination hk
    have h3 := mul_right_cancel₀ Real.pi_ne_zero h2
    have h4 : (k * 2 : ℤ) = 1 := by exact_mod_cast h3
    have h5 := Int.mul_emod_left k 2
    rw [h4] at h5
    exact absurd h5 (by decide)
  let t1 : AN.AngleCircle := (val c qz).2.1 + ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
  let V : Set (GraphSpace X n) :=
    {g | g.2.1 ≠ t1} ∩ {g | g.1 ∈ Ux ∧ g.2.2 ∈ interior W}
  have hV : IsOpen V := by
    haveI := t2Space_angleCircle
    refine IsOpen.inter ?_ ?_
    · exact isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const
    · exact (hUx.preimage continuous_fst).inter
        (isOpen_interior.preimage (continuous_snd.comp continuous_snd))
  have hqV : val c qz ∈ V := by
    refine ⟨fun h0 => ?_, hx0, mem_interior_iff_mem_nhds.2 hW⟩
    have h1 : (val c qz).2.1 + ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (val c qz).2.1 + 0 := by
      rw [add_zero]
      exact h0.symm
    exact hpi (add_left_cancel h1)
  obtain ⟨m, hmV⟩ := (step1 V hV hqV).exists
  have hcompm := hcomp m
  have hunstm := hunst m
  obtain ⟨k, hk⟩ : ∃ k, k = cm m := ⟨_, rfl⟩
  rw [← hk] at hmV hcompm
  rcases Classical.em (∃ i, k = (b m).1.2.tree.main i) with ⟨i, hi⟩ | hbub
  · obtain ⟨⟨x, hxn, hxp⟩, hxe⟩ :=
      ((b m).1.2.tree.cylinder_main_bijective i).2 (t1, 0)
    have hxd : (k, x) ∈ dom (b m).1.2 := by
      show x ∈ AN.cylinderDomain _ _ _ ((b m).1.2.tree.pieceOf k) k
      rw [hi, (b m).1.2.tree.main_piece]
      unfold AN.cylinderDomain
      rw [if_pos rfl]
      simp [hxn, hxp]
    refine (hmV x hxd).1 ?_
    show ((b m).1.2.tree.cylinder ((b m).1.2.tree.pieceOf k) k x).1 = t1
    rw [hi, (b m).1.2.tree.main_piece]
    exact congrArg Prod.fst hxe
  · have hc : ∀ i, k ≠ (b m).1.2.tree.main i := fun i hi => hbub ⟨i, hi⟩
    have hdu : AN.cylinderDomain (b m).1.2.tree.main (b m).1.2.tree.negEnd
        (b m).1.2.tree.posEnd ((b m).1.2.tree.pieceOf k) k = Set.univ := if_neg (hc _)
    have hdom : ∀ y, (k, y) ∈ dom (b m).1.2 := by
      intro y
      show y ∈ AN.cylinderDomain _ _ _ ((b m).1.2.tree.pieceOf k) k
      rw [hdu]
      trivial
    have hV' : ∀ y, val (b m).1.2 (k, y) ∈ V := fun y => hmV y (hdom y)
    have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
        ((b m).1.2.building.map ((b m).1.2.tree.pieceOf k) k) := by
      have h1 := (b m).1.2.building.map_smooth ((b m).1.2.tree.pieceOf k) k rfl
      rw [hdu] at h1
      exact contMDiffOn_univ.1 h1
    have hW' : (b m).1.2.line.line ((b m).1.2.tree.pieceOf k)
        ((b m).1.2.tree.cylinder ((b m).1.2.tree.pieceOf k) k (OnePoint.some (0 : ℂ))).2 ∈ W :=
      interior_subset (hV' (OnePoint.some (0 : ℂ))).2.2
    have hconst : ∀ x y, (b m).1.2.building.map ((b m).1.2.tree.pieceOf k) k x =
        (b m).1.2.building.map ((b m).1.2.tree.pieceOf k) k y :=
      hsph _ hW' _ hsm (fun x v => holomorphic_of_bubble (b m).1.2 k hc (OnePoint.some (0 : ℂ)) x v)
        (fun y => (hV' y).2.1)
    let S : Set AN.RiemannSphere := (fun y => (N m).presentation.normal.symm (k, y)) ⁻¹'
      specialOn (DM.dropAux (g := 0) (n := 2+r) (r := 1) (B m).val)
        (ConnectedComponents.mk (lastLift (n := 2+r) (B m)))
    have hinj : Function.Injective (fun y : AN.RiemannSphere =>
        (N m).presentation.normal.symm (k, y)) := fun y1 y2 h12 =>
      (Prod.mk.inj ((N m).presentation.normal.symm.injective h12)).2
    have hSf : S.Finite := hunstm.2.1.preimage hinj.injOn
    have hSc : S.ncard ≤ 2 :=
      le_trans (Set.ncard_le_ncard_of_injOn
        (fun y => (N m).presentation.normal.symm (k, y)) (fun y hy => hy) hinj.injOn hunstm.2.1)
        hunstm.2.2
    have hglue : ∀ (x : AN.RiemannSphere) (p : (b m).1.2.tree.Preimage),
        (b m).1.2.tree.GlueRel (k, x) p ∨ (b m).1.2.tree.GlueRel p (k, x) → x ∈ S := by
      intro x p hxp
      have hp : p ≠ (k, x) ∧ (b m).1.2.tree.curveMk p = (b m).1.2.tree.curveMk (k, x) := by
        rcases hxp with h0 | h0
        · refine ⟨?_, (Quotient.sound (Relation.EqvGen.rel _ _ h0)).symm⟩
          rcases h0 with ⟨nn, h1, h2⟩ | ⟨i, hi, h1, h2⟩
          · intro he
            have h3 := (b m).1.2.tree.bubbleNode_injective
              (a₁ := (nn, (1 : Fin 2))) (a₂ := (nn, (0 : Fin 2))) (h2.symm.trans (he.trans h1))
            exact absurd (congrArg Prod.snd h3) (show (1 : Fin 2) ≠ 0 by decide)
          · exact absurd (congrArg Prod.fst h1) (hc i)
        · refine ⟨?_, Quotient.sound (Relation.EqvGen.rel _ _ h0)⟩
          rcases h0 with ⟨nn, h1, h2⟩ | ⟨i, hi, h1, h2⟩
          · intro he
            have h3 := (b m).1.2.tree.bubbleNode_injective
              (a₁ := (nn, (0 : Fin 2))) (a₂ := (nn, (1 : Fin 2))) (h1.symm.trans (he.trans h2))
            exact absurd (congrArg Prod.snd h3) (show (0 : Fin 2) ≠ 1 by decide)
          · exact absurd (congrArg Prod.fst h2) (hc ⟨i.val+1, hi⟩)
      have hν : (N m).presentation.marked.curve.ν ((N m).presentation.normal.symm (k, x)) =
          (N m).presentation.marked.curve.ν ((N m).presentation.normal.symm p) := by
        apply (N m).presentation.curve.injective
        rw [(N m).presentation.commute, (N m).presentation.commute,
          (N m).presentation.normal.apply_symm_apply,
          (N m).presentation.normal.apply_symm_apply]
        exact hp.2.symm
      have h1 : ConnectedComponents.mk ((N m).presentation.normal.symm (k, x) :
            (B m).val.curve.N) =
          ConnectedComponents.mk (lastLift (n := 2+r) (B m)) :=
        ConnectedComponents.coe_eq_coe'.2 (hcompm x)
      have h2 : ((N m).presentation.normal.symm (k, x) : (N m).presentation.marked.curve.N) ∈
          (N m).presentation.marked.curve.branchPoints :=
        ⟨(N m).presentation.normal.symm p,
          fun he => hp.1 ((N m).presentation.normal.symm.injective he).symm, hν⟩
      change _ ∧ _
      exact ⟨h1, Or.inl h2⟩
    exact Unstable.not_stable_of_constant_bubble (b m).1.2 k hc hconst S hSf hSc hglue
      (b m).property

/-- Adding one mark at the limit dominates the original marks. -/
theorem seqDom_forget (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves) {l r : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (hL : L.Rigid)
    (z : L.presentation.marked.curve.C) (hz : z ∉ L.presentation.marked.curve.nodes)
    (hzm : z ∉ Set.range L.markedCurve.val.mark)
    (b : ℕ → StableTrajectory σ γm γp) (N : ∀ m, FloerAuxMarks (b m).1.2.tree (r+1))
    (hN : ∀ θ > 0, ∀ᶠ m in atTop, Close D (b m).1.2 (N m) c (addOne L z hz hzm) θ)
    {η : ℝ} (hη : 0 < η) :
    ∃ m, ∃ N' : FloerAuxMarks (b m).1.2.tree r, Close D (b m).1.2 N' c L η := by
  have hm : stableRange 0 (2+r) := by
    unfold stableRange
    have := L.positive
    omega
  have hm1 : stableRange 0 (2+(r+1)) := by
    unfold stableRange
    omega
  rcases Classical.em (∃ᶠ m in atTop, DM.IsStable (DM.markedRelation 0 (2+r))
      (DM.dropAux (g := 0) (n := 2+r) (r := 1) (N m).markedCurve.val)) with hfreq | hfreq
  · have hat1 := h.atlas (r+1) hm1
    have hswap := h.reorder r 2 (Equiv.swap (0 : Fin 2) 1) (by unfold stableRange; omega)
    obtain ⟨G, hGc, hG⟩ := Forget.forget_universal D.curves 0 (2+r) hm (A 0 (2+(r+1)) hm1)
      hat1 (h.lastSection r hm) (h.lastSection (r+1) hm1) hfib hswap
    obtain ⟨θ, hθ, hcl⟩ := close_of_map (σ := σ) (γm := γm) (γp := γp) D hfib (r := r+1) (s := r)
      hat1.2.2.1 G hGc hη
    obtain ⟨m, hs, hclose⟩ := (hfreq.and_eventually (hN θ hθ)).exists
    obtain ⟨K, w, hw, hwm, hK⟩ := exists_initMarks (N m) L.positive hs
    refine ⟨m, K, hcl (b m).1.2 (N m) K c (addOne L z hz hzm) L (fun q => ?_)
      (fun q => (forget_addOne_point L z hz hzm G hG q).symm) hclose⟩
    rw [hK]
    exact (forget_addOne_point K w hw hwm G hG q).symm
  · obtain ⟨M0, hM0⟩ := eventually_atTop.1 (Filter.not_frequently.1 hfreq)
    exact (false_of_unstable D A h hfib c L hL z hz hzm (fun m => b (m+M0))
      (fun m => N (m+M0)) (fun θ hθ => (tendsto_add_atTop_nat M0).eventually (hN θ hθ))
      (fun m => hM0 (m+M0) (Nat.le_add_left _ _))).elim

/-- The marks with one more smooth point are dominated by the original marks. -/
theorem dom_forget (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves) {l r : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (hL : L.Rigid)
    (z : L.presentation.marked.curve.C) (hz : z ∉ L.presentation.marked.curve.nodes)
    (hzm : z ∉ Set.range L.markedCurve.val.mark) :
    Dom D c (addOne L z hz hzm) L :=
  dom_of_seq D c _ _ fun b N hN η hη =>
    seqDom_forget D A h hfib c L hL z hz hzm b N hN hη

/-- The original marks are dominated by the marks with one more smooth point. -/
theorem dom_add (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves) {l r : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (hL : L.Rigid)
    (z : L.presentation.marked.curve.C) (hz : z ∉ L.presentation.marked.curve.nodes)
    (hzm : z ∉ Set.range L.markedCurve.val.mark) :
    Dom D c L (addOne L z hz hzm) :=
  dom_of_seq D c _ _ fun b N hN η hη =>
    seqDom_add D A h hfib c L hL z hz hzm b N hN hη

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Drop

end

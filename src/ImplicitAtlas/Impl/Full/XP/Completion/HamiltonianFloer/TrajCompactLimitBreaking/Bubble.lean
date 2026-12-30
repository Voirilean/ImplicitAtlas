import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Collar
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

section
variable {k : ℕ} (T : AN.FloerCylinderTree k)

theorem bubble_coord (i : Fin k) (c : T.Branch) (hc : T.pieceOf c = i)
    (h : c ≠ T.main i) (x y : AN.RiemannSphere) :
    T.cylinder i c x = T.cylinder i c y := by
  have hd := T.cylinder_holomorphic i c hc
  rw [AN.cylinderDomain, if_neg h, mdifferentiableOn_univ] at hd
  let F := fun z => (T.cylinder i c z).coord
  have hchart : chartAt ℂ (OnePoint.some (0:ℂ) : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
    show (if (OnePoint.some (0:ℂ) : AN.RiemannSphere) = OnePoint.infty then
      AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
    rw [if_neg (OnePoint.coe_ne_infty 0)]
  have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := 1)
    (x := (OnePoint.some (0:ℂ) : AN.RiemannSphere))).mdifferentiableOn le_rfl
  rw [hchart] at h1
  have hh : Differentiable ℂ (F ∘ OnePoint.some) := by
    intro z
    have he : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (OnePoint.some : ℂ → AN.RiemannSphere) z :=
      h1.mdifferentiableAt (show Set.univ ∈ 𝓝 z from univ_mem)
    exact ((hd _).comp z he).differentiableAt
  have hb : Bornology.IsBounded (Set.range (F ∘ OnePoint.some)) :=
    (isCompact_range hd.continuous).isBounded.subset (Set.range_comp_subset_range _ _)
  have heq : F = fun _ => F (OnePoint.some 0) := by
    apply OnePoint.denseRange_coe.equalizer hd.continuous continuous_const
    exact funext fun z => hh.apply_eq_apply_of_bounded hb z 0
  exact AN.Cylinder.coord_injective (show F x = F y by rw [heq])

theorem bubble_hol (a : FloerTrajectory σ γm γp k)
    (c : a.tree.Branch) (hc : c ≠ a.tree.main (a.tree.pieceOf c)) :
    let i := a.tree.pieceOf c
    let p := a.line.line i (a.tree.cylinder i c default).2
    GW.IsHolomorphicOnNormalization (tameJAt σ p) AN.riemannSphereSurface id
      (a.building.map i c) := by
  let i := a.tree.pieceOf c
  let p := a.line.line i (a.tree.cylinder i c default).2
  let u := a.building.map i c
  have hall : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c = Set.univ :=
    if_neg hc
  constructor
  · have hs := a.building.map_smooth i c rfl
    rw [hall, contMDiffOn_univ] at hs
    exact hs
  · intro z v
    let J := (σ.almostComplex p).endo (u z)
    let du : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (u z) :=
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z
    let w : ℂ := v
    have hd : cylinderDifferential a.tree i c z w = 0 := by
      have he : (fun y => (a.tree.cylinder i c y).coord) =
          (fun _ : AN.RiemannSphere => (a.tree.cylinder i c default).coord) :=
        funext fun y => congrArg AN.Cylinder.coord (bubble_coord a.tree i c rfl hc y default)
      unfold cylinderDifferential
      rw [he]
      simp [mfderiv_const]
    have he := congrArg Prod.fst (a.equation i c rfl z (by rw [hall]; trivial) w)
    rw [hd, bubble_coord a.tree i c rfl hc z default] at he
    simp only [floerJ, cylinderJ, cylinderA, Prod.fst_zero, Prod.snd_zero,
      zero_smul, sub_zero, smul_zero, add_zero] at he
    change (1 / 2 : ℝ) • (du w + J (du (Complex.I * w))) = 0
    have hv : J (du w) = du (Complex.I * w) := he
    have hs : J (J (du w)) = -(du w) := (σ.almostComplex p).sq _ _
    rw [← hv, hs, add_neg_cancel, smul_zero]

theorem bubble_constant (en : FloerEnergyFacts σ γm γp) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ} (a : FloerTrajectory σ γm γp k) (U : Set a.tree.Preimage),
      floerActivityOn σ a.toData U ≤ ENNReal.ofReal δ →
      ∀ c : a.tree.Branch, c ≠ a.tree.main (a.tree.pieceOf c) →
      (∀ z, (c,z) ∈ U) → ∀ x y, a.building.map (a.tree.pieceOf c) c x =
        a.building.map (a.tree.pieceOf c) c y := by
  obtain ⟨δ,hδ,h⟩ := en.bubbleGap
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro k a U hU c hc hsub x y
  by_contra hne
  have hg := h _ _ (bubble_hol a c hc) ⟨x, y, hne⟩
  have hh : ENNReal.ofReal δ ≤ bubbleBranchEnergyOn σ a.toData c U := by
    unfold bubbleBranchEnergyOn
    rw [show {z : AN.RiemannSphere | (c,z) ∈ U} = Set.univ from Set.eq_univ_of_forall hsub]
    exact hg
  have he : ENNReal.ofReal δ ≤ floerActivityOn σ a.toData U := by
    unfold floerActivityOn floerEnergyOn
    refine le_trans ?_ (le_add_right le_rfl)
    refine le_trans ?_ (le_add_left le_rfl)
    exact hh.trans (Finset.single_le_sum (f := fun c => bubbleBranchEnergyOn σ a.toData c U)
      (fun _ _ => bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
  exact (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))) (he.trans hU)
end

section
variable {k : ℕ} (a : FloerTrajectory σ γm γp k)

theorem node_in_domain (i : Fin k) (j : Fin a.tree.nBubble) (l : Fin 2)
    (h : a.tree.pieceOf (a.tree.bubbleNode j l).1 = i) :
    (a.tree.bubbleNode j l).2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i
      (a.tree.bubbleNode j l).1 := by
  apply (a.tree.mem_cylinderDomain_iff _ _ h _).mpr
  refine ⟨h, ?_⟩
  have hn := a.tree.ends_ne_bubbleNode i j l
  exact fun he => he.elim (fun he' => hn.1 he'.symm) (fun he' => hn.2 he'.symm)

theorem step_node (i : Fin k) {c d : a.tree.Branch}
    (hc : a.tree.pieceOf c = i) (hd : a.tree.pieceOf d = i)
    (h : (AN.nodeAdjacency a.tree.bubbleNode).Adj c d) :
    ∃ x y, y ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i d ∧
      a.tree.cylinder i c x = a.tree.cylinder i d y ∧ a.building.map i c x = a.building.map i d y := by
  rcases h.2 with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · subst i
    exact ⟨_, _, node_in_domain a _ j 1 hd, a.tree.cylinder_node j, a.building.map_node j⟩
  · rw [← hd]
    exact ⟨_, _, node_in_domain a _ j 0 rfl, (a.tree.cylinder_node j).symm,
      (a.building.map_node j).symm⟩

theorem propagate_branch (i : Fin k) (P : a.tree.Branch → Prop)
    (hm : P (a.tree.main i))
    (step : ∀ c d, a.tree.pieceOf c = i → a.tree.pieceOf d = i →
      (AN.nodeAdjacency a.tree.bubbleNode).Adj c d → P d → P c)
    (c : a.tree.Branch) (hc : a.tree.pieceOf c = i) : P c := by
  let G := (AN.nodeAdjacency a.tree.bubbleNode).induce {b | a.tree.pieceOf b = i}
  have aux : ∀ {x y : {b // a.tree.pieceOf b = i}}, G.Walk x y → P y.1 → P x.1 := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons x y z h _ ih => exact fun hp => step _ _ x.2 y.2 h (ih hp)
  obtain ⟨w⟩ := (a.tree.piece_connected i).preconnected
    ⟨c,hc⟩ ⟨a.tree.main i, a.tree.main_piece i⟩
  exact aux w hm
end

theorem bubble_propagate {k : ℕ} (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (B : AN.Cylinder → Prop)
    (hc : ∀ c : a.tree.Branch, a.tree.pieceOf c = i → c ≠ a.tree.main i →
      ∀ z, B (a.tree.cylinder i c z) → ∀ w, a.building.map i c z = a.building.map i c w)
    (c : a.tree.Branch) (h : a.tree.pieceOf c = i) :
    ∀ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
       B (a.tree.cylinder i c x) → a.building.map i c x = mainVal a i (a.tree.cylinder i c x) := by
  let P := fun c : a.tree.Branch =>
    ∀ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
       B (a.tree.cylinder i c x) → a.building.map i c x = mainVal a i (a.tree.cylinder i c x)
  have hm : P (a.tree.main i) := by
    intro x hx _
    let z := (⟨x, (mem_mainOpen _ _ _).mp hx⟩ :
      {x : AN.RiemannSphere // x ≠ a.tree.negEnd i ∧ x ≠ a.tree.posEnd i})
    exact congrArg (a.building.map i (a.tree.main i))
      (congrArg Subtype.val ((a.tree.mainEquiv i).symm_apply_apply z)).symm
  refine propagate_branch a i P hm ?_ c h
  intro b d hb hd hbd hp
  by_cases he : b = a.tree.main i
  · exact he.symm ▸ hm
  intro x _ hx
  obtain ⟨z,w,hw,hzw,hu⟩ := step_node a i hb hd hbd
  have heq := (bubble_coord a.tree i b hb he x z).trans hzw
  exact (hc b hb he x hx z).trans (hu.trans
    ((hp w hw (heq ▸ hx)).trans (congrArg (mainVal a i) heq.symm)))

theorem bubble_neck {A : DM.CurveCharts} (dm : Genus0DMData D.curves A)
    (ML : FloerMorseLimit S Dom) (nc : S.NoConcentration) (en : FloerEnergyFacts σ γm γp)
    (j : Fin (Dom.k+1)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m in atTop,
      let a := (S.rep (ML.seq m)).1.2
      ∀ q : a.tree.Preimage, Valid a.tree q → DeepQ Dom (ML.ψ₂ m) j R q →
        a.building.value q = mainVal a (a.tree.pieceOf q.1) (coords a.tree q) := by
  letI := D.curves.points 0 (2 + S.r)
  obtain ⟨δ,hδ,hconst⟩ := bubble_constant en
  obtain ⟨d,hd,ha⟩ := nc (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨R,hR,hr⟩ := neck_uniform dm ML j d hd Set.univ isOpen_univ (Set.mem_univ _)
  refine ⟨R,hR,?_⟩
  filter_upwards [hr, ML.seq_strictMono.tendsto_atTop.eventually ha] with m hm hn
  intro a q hq hdq
  let i := a.tree.pieceOf q.1
  let B := fun w : AN.Cylinder =>
    Deep (Dom.pieceIdx (ML.ψ₂ m)) (Dom.sShift (ML.ψ₂ m)) j R i w.2
  refine bubble_propagate a i B ?_ q.1 rfl q.2 hq hdq
  intro c hc hmain z hz w
  have hne : c ≠ a.tree.main (a.tree.pieceOf c) := by rwa [hc]
  have hall : ∀ y, dist ((S.L (ML.seq m)).point (c,y)) (atMark Dom j) < d := by
    intro y
    refine (hm (c,y) ?_ ?_).1
    · change y ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf c) c
      rw [AN.cylinderDomain, if_neg hne]
      trivial
    · change Deep _ _ j R (a.tree.pieceOf c) (a.tree.cylinder (a.tree.pieceOf c) c y).2
      rw [hc, bubble_coord a.tree i c hc hmain y z]
      exact hz
  have heq := hconst a _ (hn (atMark Dom j)) c hne hall z w
  rwa [hc] at heq

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end


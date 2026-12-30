import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.DiagonalRetract
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.CapOps

/-!
# Covering space structure of `CappedLoop.base`

Proves `IsCoveringMap (CappedLoop.base (D := D) (M := M) (x := x))` (Pardon Def. 10.1.1):
1. The smooth-plot topology `nullLoopTopology` is finer than the compact-open topology on
   `C(LoopCircle, X)`.
2. Using `DiagonalRetractData X`, every `l₀ : NullLoop M x` admits a `C⁰`-open neighborhood
   `loopNbhd R l₀` equipped with a continuous collar homotopy `loopCollar R l₀ hl`.
3. Extending and retracting caps along `loopCollar` yields a `Trivialization` of `CappedLoop.base`
   over `loopNbhd R l₀` with discrete fiber `CapClass D l₀.loop`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover

section LoopTopology

private instance instCompactSpaceLoopCircle : CompactSpace LoopCircle :=
  circleModel.compactSpace

private instance instCompactSpaceCappingDisk : CompactSpace CappingDisk := by
  have hset : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  have hcomp : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
    rw [hset]
    exact isCompact_closedBall (0 : ℂ) 1
  exact isCompact_iff_compactSpace.mp hcomp

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {x : X}

/-- Quotient map `ℝ → LoopCircle` sending `s ↦ turn (s : AN.FloerTime)`. -/
def circleQuot : ℝ → LoopCircle :=
  fun s => turn (s : AN.FloerTime)

private lemma isOpenQuotientMap_circleQuot : IsOpenQuotientMap circleQuot := by
  have hq : IsOpenQuotientMap (fun s : ℝ => (s : AN.FloerTime)) :=
    ⟨QuotientAddGroup.mk_surjective, QuotientAddGroup.continuous_mk, QuotientAddGroup.isOpenMap_coe⟩
  have ht : IsOpenQuotientMap turn := ⟨turn.surjective, turn.continuous, turn.isOpenMap⟩
  exact ht.comp hq

lemma continuous_nullLoop (l : NullLoop M x) : Continuous l.loop := by
  rw [isOpenQuotientMap_circleQuot.isQuotientMap.continuous_iff]
  exact l.smooth.continuous

/-- Evaluation map from `NullLoop M x` (with `nullLoopTopology`) to `C(LoopCircle, X)`
(with compact-open topology). -/
def evalLoop (l : NullLoop M x) : C(LoopCircle, X) :=
  ⟨l.loop, continuous_nullLoop l⟩

theorem continuous_evalLoop : Continuous (evalLoop (M := M) (x := x)) := by
  rw [nullLoopTopology, continuous_iSup_dom]
  intro p
  rw [continuous_coinduced_dom]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hprod : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) circleQuot) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_circleQuot
  rw [hprod.isQuotientMap.continuous_iff]
  exact p.property.continuous

/-- Composition of `evalLoop` with a continuous ambient embedding `R.embed`. -/
def embedLoop (R : DiagonalRetractData X) (l : NullLoop M x) :
    C(LoopCircle, EuclideanSpace ℝ (Fin R.dim)) :=
  (⟨R.embed, R.continuous_embed⟩ : C(X, EuclideanSpace ℝ (Fin R.dim))).comp (evalLoop l)

theorem continuous_embedLoop (R : DiagonalRetractData X) :
    Continuous (embedLoop (M := M) (x := x) R) :=
  (ContinuousMap.continuous_postcomp
    (⟨R.embed, R.continuous_embed⟩ : C(X, EuclideanSpace ℝ (Fin R.dim)))).comp continuous_evalLoop

/-- `C⁰`-open neighborhood of `l₀` on which ambient straight-line interpolation stays inside the
tubular neighborhood of `R.embed`. -/
def loopNbhd (R : DiagonalRetractData X) (l₀ : NullLoop M x) : Set (NullLoop M x) :=
  {l | dist (embedLoop R l₀) (embedLoop R l) < R.eps}

theorem isOpen_loopNbhd (R : DiagonalRetractData X) (l₀ : NullLoop M x) :
    IsOpen (loopNbhd R l₀) := by
  have heq : loopNbhd R l₀ = (embedLoop R) ⁻¹' Metric.ball (embedLoop R l₀) R.eps := by
    ext l
    simp only [loopNbhd, Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_comm]
  rw [heq]
  exact Metric.isOpen_ball.preimage (continuous_embedLoop R)

theorem mem_loopNbhd_self (R : DiagonalRetractData X) (l₀ : NullLoop M x) :
    l₀ ∈ loopNbhd R l₀ := by
  simp only [loopNbhd, Set.mem_setOf_eq, dist_self, R.eps_pos]

theorem dist_embed_lt_of_mem_loopNbhd (R : DiagonalRetractData X) (l₀ : NullLoop M x)
    {l : NullLoop M x} (hl : l ∈ loopNbhd R l₀) (z : LoopCircle) :
    dist (R.embed (l₀.loop z)) (R.embed (l.loop z)) < R.eps :=
  lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := embedLoop R l₀) (g := embedLoop R l) z) hl

/-- Canonical collar homotopy from `l₀.loop` to `l.loop` for `l ∈ loopNbhd R l₀`. -/
def loopCollar (R : DiagonalRetractData X) (l₀ : NullLoop M x)
    {l : NullLoop M x} (hl : l ∈ loopNbhd R l₀) : LoopCollar l₀.loop l.loop where
  map :=
    ⟨fun p => R.interp (l₀.loop p.2) (l.loop p.2) p.1,
      R.continuous_interp (continuous_nullLoop l₀) (continuous_nullLoop l)
        (dist_embed_lt_of_mem_loopNbhd R l₀ hl)⟩
  at_zero _ := R.interp_zero _ _
  at_one _ := R.interp_one _ _

end LoopTopology

section CoveringTrivialization

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {x : X}

/-- Wrapper giving `CapClass D γ` the discrete topology for `Trivialization` fibers. -/
structure DiscreteCap (D : DiskChain) (γ : LoopCircle → X) where
  val : CapClass D γ

instance (D : DiskChain) (γ : LoopCircle → X) : TopologicalSpace (DiscreteCap D γ) := ⊥

instance (D : DiskChain) (γ : LoopCircle → X) : DiscreteTopology (DiscreteCap D γ) := ⟨rfl⟩

theorem continuous_base (D : DiskChain) :
    Continuous (CappedLoop.base (D := D) (M := M) (x := x)) := by
  rw [cappedTopology, continuous_coinduced_dom]
  exact continuous_fst.comp continuous_subtype_val

/-- Transport of `CapClass` along `loopCollar` from `l₀` to `l ∈ loopNbhd R l₀`. -/
def capClassExtend (hSI : SphereImageStatement X) (D : DiskChain) (R : DiagonalRetractData X)
    (l₀ : NullLoop M x) {l : NullLoop M x} (hl : l ∈ loopNbhd R l₀) :
    CapClass D l₀.loop → CapClass D l.loop :=
  Quotient.lift (fun u => capClass D (extendCap (loopCollar R l₀ hl) u))
    (fun _ _ h => capClass_extendCap_congr hSI D (loopCollar R l₀ hl) (Quotient.sound h))

/-- Retraction of `CapClass` along `loopCollar` from `l ∈ loopNbhd R l₀` back to `l₀`. -/
def capClassRetract (hSI : SphereImageStatement X) (D : DiskChain) (R : DiagonalRetractData X)
    (l₀ : NullLoop M x) {l : NullLoop M x} (hl : l ∈ loopNbhd R l₀) :
    CapClass D l.loop → CapClass D l₀.loop :=
  Quotient.lift (fun v => capClass D (retractCap (loopCollar R l₀ hl) v))
    (fun _ _ h => capClass_extendCap_congr hSI D (loopCollar R l₀ hl).rev (Quotient.sound h))

theorem capClassRetract_extend (hSI : SphereImageStatement X) (D : DiskChain)
    (R : DiagonalRetractData X) (l₀ : NullLoop M x) {l : NullLoop M x} (hl : l ∈ loopNbhd R l₀)
    (c : CapClass D l₀.loop) :
    capClassRetract hSI D R l₀ hl (capClassExtend hSI D R l₀ hl c) = c := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep c
  exact capClass_retractCap_extendCap D (loopCollar R l₀ hl) u

theorem capClassExtend_retract (hSI : SphereImageStatement X) (D : DiskChain)
    (R : DiagonalRetractData X) (l₀ : NullLoop M x) {l : NullLoop M x} (hl : l ∈ loopNbhd R l₀)
    (c : CapClass D l.loop) :
    capClassExtend hSI D R l₀ hl (capClassRetract hSI D R l₀ hl c) = c := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep c
  exact capClass_extendCap_retractCap D (loopCollar R l₀ hl) v

/-- Continuous map from `{q : Filled M x // q.1.1 ∈ loopNbhd R l₀}` to `C(D², ℝ^N)` computing
the ambient embedding of the retracted cap. -/
private def retractEmbed (R : DiagonalRetractData X) (l₀ : NullLoop M x)
    (q : {q : Filled M x // q.val.1 ∈ loopNbhd R l₀}) :
    C(CappingDisk, EuclideanSpace ℝ (Fin R.dim)) :=
  (⟨R.embed, R.continuous_embed⟩ : C(X, EuclideanSpace ℝ (Fin R.dim))).comp
    (retractCap (loopCollar R l₀ q.property) ⟨q.val.val.2, q.val.property⟩).val

private lemma continuous_retractEmbed (R : DiagonalRetractData X) (l₀ : NullLoop M x) :
    Continuous (retractEmbed (M := M) (x := x) R l₀) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine R.continuous_embed.comp ?_
  let P := {q : Filled M x // q.val.1 ∈ loopNbhd R l₀}
  let F : P × CappingDisk → X := fun p =>
    extendCapFun (loopCollar R l₀ p.1.property).rev ⟨p.1.val.val.2, p.1.val.property⟩ p.2
  show Continuous F
  let A : Set (P × CappingDisk) := {p | ‖p.2.val‖ ≤ 1 / 2}
  let B : Set (P × CappingDisk) := {p | 1 / 2 ≤ ‖p.2.val‖}
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hB_closed : IsClosed B :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  have hAB : A ∪ B = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_setOf_eq]
    exact le_total ‖p.2.val‖ (1 / 2)
  have hA_cont : ContinuousOn F A := by
    have hev : Continuous (fun p : P × CappingDisk => p.1.val.val.2 (doubleClamp p.2)) :=
      ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).prod_mk
          (doubleClamp.continuous.comp continuous_snd))
    refine hev.continuousOn.congr fun p hp => ?_
    change ‖p.2.val‖ ≤ 1 / 2 at hp
    simp only [F, extendCapFun, hp, ↓reduceIte]
  have hB_cont : ContinuousOn F B := by
    have hdir : ContinuousOn (fun p : P × CappingDisk => radialDir p.2) B :=
      (continuousOn_radialDir (by norm_num : (0 : ℝ) < 1 / 2)).comp
        continuous_snd.continuousOn (fun _ hp => hp)
    have ht : Continuous (fun p : P × CappingDisk => unitInterval.symm (outerParam ‖p.2.val‖)) :=
      unitInterval.continuous_symm.comp
        (continuous_outerParam.comp (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
    have hg1 : ContinuousOn (fun p : P × CappingDisk => l₀.loop (radialDir p.2)) B :=
      (continuous_nullLoop l₀).comp_continuousOn hdir
    have hg2 : ContinuousOn (fun p : P × CappingDisk => p.1.val.val.1.loop (radialDir p.2)) B := by
      have hl_cont : ContinuousOn (fun p : P × CappingDisk => evalLoop p.1.val.val.1) B :=
        (continuous_evalLoop.comp
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))).continuousOn
      exact ContinuousEval.continuous_eval.comp_continuousOn (hl_cont.prod hdir)
    have hseg : ContinuousOn (fun p : P × CappingDisk =>
        R.seg (l₀.loop (radialDir p.2)) (p.1.val.val.1.loop (radialDir p.2))
          (unitInterval.symm (outerParam ‖p.2.val‖))) B := by
      refine ContinuousOn.add ?_ ?_
      · exact (continuous_const.sub (continuous_subtype_val.comp ht)).continuousOn.smul
          (R.continuous_embed.comp_continuousOn hg1)
      · exact (continuous_subtype_val.comp ht).continuousOn.smul
          (R.continuous_embed.comp_continuousOn hg2)
    have houter : ContinuousOn (fun p : P × CappingDisk =>
        R.interp (l₀.loop (radialDir p.2)) (p.1.val.val.1.loop (radialDir p.2))
          (unitInterval.symm (outerParam ‖p.2.val‖))) B :=
      R.continuousOn_proj.comp hseg fun p _ =>
        R.seg_mem_thickening (dist_embed_lt_of_mem_loopNbhd R l₀ p.1.property (radialDir p.2)) _
    refine houter.congr fun p hp => ?_
    exact extendCapFun_eq_outer (loopCollar R l₀ p.1.property).rev
      ⟨p.1.val.val.2, p.1.val.property⟩ hp
  exact continuous_of_isClosed_union hA_closed hB_closed hAB hA_cont hB_cont

/-- Continuous section `l ↦ (extendCap (loopCollar R l₀ hl) u₀).val` over `loopNbhd R l₀`. -/
private lemma continuous_extendSection (R : DiagonalRetractData X) (l₀ : NullLoop M x)
    (u₀ : Cap l₀.loop) :
    Continuous (fun l : {l : NullLoop M x // l ∈ loopNbhd R l₀} =>
      (extendCap (loopCollar R l₀ l.property) u₀).val) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  let U := {l : NullLoop M x // l ∈ loopNbhd R l₀}
  let F : U × CappingDisk → X := fun p => extendCapFun (loopCollar R l₀ p.1.property) u₀ p.2
  show Continuous F
  let A : Set (U × CappingDisk) := {p | ‖p.2.val‖ ≤ 1 / 2}
  let B : Set (U × CappingDisk) := {p | 1 / 2 ≤ ‖p.2.val‖}
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hB_closed : IsClosed B :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  have hAB : A ∪ B = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_setOf_eq]
    exact le_total ‖p.2.val‖ (1 / 2)
  have hA_cont : ContinuousOn F A := by
    refine (u₀.val.continuous.comp (doubleClamp.continuous.comp continuous_snd)).continuousOn.congr
      fun p hp => ?_
    change ‖p.2.val‖ ≤ 1 / 2 at hp
    simp only [F, extendCapFun, hp, ↓reduceIte, Function.comp_apply]
  have hB_cont : ContinuousOn F B := by
    have hdir : ContinuousOn (fun p : U × CappingDisk => radialDir p.2) B :=
      (continuousOn_radialDir (by norm_num : (0 : ℝ) < 1 / 2)).comp
        continuous_snd.continuousOn (fun _ hp => hp)
    have ht : Continuous (fun p : U × CappingDisk => outerParam ‖p.2.val‖) :=
      continuous_outerParam.comp (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
    have hg1 : ContinuousOn (fun p : U × CappingDisk => l₀.loop (radialDir p.2)) B :=
      (continuous_nullLoop l₀).comp_continuousOn hdir
    have hg2 : ContinuousOn (fun p : U × CappingDisk => p.1.val.loop (radialDir p.2)) B := by
      have hl_cont : ContinuousOn (fun p : U × CappingDisk => evalLoop p.1.val) B :=
        (continuous_evalLoop.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
      exact ContinuousEval.continuous_eval.comp_continuousOn (hl_cont.prod hdir)
    have hseg : ContinuousOn (fun p : U × CappingDisk =>
        R.seg (l₀.loop (radialDir p.2)) (p.1.val.loop (radialDir p.2)) (outerParam ‖p.2.val‖)) B := by
      refine ContinuousOn.add ?_ ?_
      · exact (continuous_const.sub (continuous_subtype_val.comp ht)).continuousOn.smul
          (R.continuous_embed.comp_continuousOn hg1)
      · exact (continuous_subtype_val.comp ht).continuousOn.smul
          (R.continuous_embed.comp_continuousOn hg2)
    have houter : ContinuousOn (fun p : U × CappingDisk =>
        R.interp (l₀.loop (radialDir p.2)) (p.1.val.loop (radialDir p.2)) (outerParam ‖p.2.val‖)) B :=
      R.continuousOn_proj.comp hseg fun p _ =>
        R.seg_mem_thickening (dist_embed_lt_of_mem_loopNbhd R l₀ p.1.property (radialDir p.2)) _
    refine houter.congr fun p hp => ?_
    exact extendCapFun_eq_outer (loopCollar R l₀ p.1.property) u₀ hp
  exact continuous_of_isClosed_union hA_closed hB_closed hAB hA_cont hB_cont

/-- Local trivialization of `CappedLoop.base` over `loopNbhd R l₀` with discrete fiber
`DiscreteCap D l₀.loop`. -/
def coverTriv (hSI : SphereImageStatement X) (D : DiskChain) (R : DiagonalRetractData X)
    (l₀ : NullLoop M x) :
    Trivialization (DiscreteCap D l₀.loop) (CappedLoop.base (D := D) (M := M) (x := x)) where
  toFun p :=
    (p.base,
      if h : p.base ∈ loopNbhd R l₀ then ⟨capClassRetract hSI D R l₀ h p.cap⟩
      else ⟨capClass D (Classical.choice l₀.bounds)⟩)
  invFun q :=
    if h : q.1 ∈ loopNbhd R l₀ then ⟨q.1, capClassExtend hSI D R l₀ h q.2.val⟩
    else ⟨l₀, q.2.val⟩
  source := CappedLoop.base ⁻¹' loopNbhd R l₀
  target := loopNbhd R l₀ ×ˢ Set.univ
  map_source' p hp := ⟨hp, Set.mem_univ _⟩
  map_target' q hq := by
    show (if h : q.1 ∈ loopNbhd R l₀ then (⟨q.1, capClassExtend hSI D R l₀ h q.2.val⟩ :
        CappedLoop D M x) else ⟨l₀, q.2.val⟩).base ∈ loopNbhd R l₀
    simp only [hq.1, ↓reduceDIte]
  left_inv' p hp := by
    have hmem : p.base ∈ loopNbhd R l₀ := hp
    cases p with
    | mk l c =>
      change (if h : l ∈ loopNbhd R l₀ then
        (⟨l, capClassExtend hSI D R l₀ h
          (if h' : l ∈ loopNbhd R l₀ then (⟨capClassRetract hSI D R l₀ h' c⟩ : DiscreteCap D l₀.loop)
          else _).val⟩ : CappedLoop D M x) else _) = ⟨l, c⟩
      simp only [hmem, ↓reduceDIte, capClassExtend_retract]
  right_inv' q hq := by
    rcases q with ⟨l, ⟨c⟩⟩
    have hmem : l ∈ loopNbhd R l₀ := hq.1
    let f : CappedLoop D M x → NullLoop M x × DiscreteCap D l₀.loop := fun p =>
      (p.base, if h : p.base ∈ loopNbhd R l₀ then ⟨capClassRetract hSI D R l₀ h p.cap⟩
        else ⟨capClass D (Classical.choice l₀.bounds)⟩)
    change f (if h₁ : l ∈ loopNbhd R l₀ then ⟨l, capClassExtend hSI D R l₀ h₁ c⟩ else ⟨l₀, c⟩) =
      (l, DiscreteCap.mk c)
    rw [dif_pos hmem]
    simp only [f, hmem, ↓reduceDIte, capClassRetract_extend]
  open_source := (isOpen_loopNbhd R l₀).preimage (continuous_base D)
  open_target := (isOpen_loopNbhd R l₀).prod isOpen_univ
  continuousOn_toFun := by
    refine ContinuousOn.prod (continuous_base D).continuousOn ?_
    -- Target is discrete: show every fiber preimage in source is open in CappedLoop.
    rw [continuousOn_iff_continuous_restrict]
    rw [continuous_discrete_rng]
    intro c₀
    have hopen_total : IsOpen {p : CappedLoop D M x | p.base ∈ loopNbhd R l₀ ∧
        (if h : p.base ∈ loopNbhd R l₀ then (⟨capClassRetract hSI D R l₀ h p.cap⟩ :
          DiscreteCap D l₀.loop) else ⟨capClass D (Classical.choice l₀.bounds)⟩) = c₀} := by
      change @IsOpen (CappedLoop D M x) (cappedTopology D (M := M) (x := x)) _
      rw [cappedTopology, isOpen_coinduced]
      rw [isOpen_iff_forall_mem_open]
      intro q₀ hq₀
      rcases hq₀ with ⟨hl₀_mem, hcap_eq⟩
      let S_open : Set (Filled M x) := {q | q.val.1 ∈ loopNbhd R l₀}
      have hS_open : IsOpen S_open :=
        (isOpen_loopNbhd R l₀).preimage (continuous_fst.comp continuous_subtype_val)
      let V : Set (Filled M x) :=
        Subtype.val '' ((retractEmbed R l₀) ⁻¹' Metric.ball (retractEmbed R l₀ ⟨q₀, hl₀_mem⟩) R.eps)
      have hV_open : IsOpen V :=
        hS_open.isOpenMap_subtype_val _
          (Metric.isOpen_ball.preimage (continuous_retractEmbed R l₀))
      have hq₀V : q₀ ∈ V := by
        refine ⟨⟨q₀, hl₀_mem⟩, ?_, rfl⟩
        simp only [Set.mem_preimage, Metric.mem_ball, dist_self, R.eps_pos]
      refine ⟨V, ?_, hV_open, hq₀V⟩
      rintro q ⟨⟨q', hq'⟩, hball, rfl⟩
      refine ⟨hq', ?_⟩
      change (if h : q'.val.1 ∈ loopNbhd R l₀ then
          DiscreteCap.mk (capClassRetract hSI D R l₀ h (capClass D ⟨q'.val.2, q'.property⟩))
        else ⟨capClass D (Classical.choice l₀.bounds)⟩) = c₀
      change (if h : q₀.val.1 ∈ loopNbhd R l₀ then
          DiscreteCap.mk (capClassRetract hSI D R l₀ h (capClass D ⟨q₀.val.2, q₀.property⟩))
        else ⟨capClass D (Classical.choice l₀.bounds)⟩) = c₀ at hcap_eq
      have hl₀_mem' : q₀.val.1 ∈ loopNbhd R l₀ := hl₀_mem
      rw [dif_pos hl₀_mem'] at hcap_eq
      rw [dif_pos hq', ← hcap_eq]
      congr 1
      let w₀ : Cap l₀.loop := retractCap (loopCollar R l₀ hl₀_mem) ⟨q₀.val.2, q₀.property⟩
      let w' : Cap l₀.loop := retractCap (loopCollar R l₀ hq') ⟨q'.val.2, q'.property⟩
      change capClass D w' = capClass D w₀
      have hdist : ∀ z : CappingDisk, dist (R.embed (w'.val z)) (R.embed (w₀.val z)) < R.eps :=
        fun z => lt_of_le_of_lt
          (ContinuousMap.dist_apply_le_dist
            (f := retractEmbed R l₀ ⟨q', hq'⟩) (g := retractEmbed R l₀ ⟨q₀, hl₀_mem⟩) z) hball
      refine capClass_eq_of_homotopyRel D w' w₀ ?_
      exact
        { toFun := fun p => R.interp (w'.val p.2) (w₀.val p.2) p.1
          continuous_toFun := R.continuous_interp w'.val.continuous w₀.val.continuous hdist
          map_zero_left := fun z => R.interp_zero _ _
          map_one_left := fun z => R.interp_one _ _
          prop' := fun t _ ⟨z, hz⟩ => by
            subst hz
            change R.interp (w'.val (boundaryPoint z)) (w₀.val (boundaryPoint z)) t =
              w'.val (boundaryPoint z)
            rw [w'.property z, w₀.property z, R.interp_self] }
    have hpre : (Set.restrict (CappedLoop.base ⁻¹' loopNbhd R l₀) (fun p : CappedLoop D M x =>
        if h : p.base ∈ loopNbhd R l₀ then (⟨capClassRetract hSI D R l₀ h p.cap⟩ :
          DiscreteCap D l₀.loop) else ⟨capClass D (Classical.choice l₀.bounds)⟩)) ⁻¹' {c₀} =
        Subtype.val ⁻¹' {p : CappedLoop D M x | p.base ∈ loopNbhd R l₀ ∧
          (if h : p.base ∈ loopNbhd R l₀ then (⟨capClassRetract hSI D R l₀ h p.cap⟩ :
            DiscreteCap D l₀.loop) else ⟨capClass D (Classical.choice l₀.bounds)⟩) = c₀} := by
      ext ⟨p, hp⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.restrict_apply, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
    rw [hpre]
    exact hopen_total.preimage continuous_subtype_val
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    -- Show continuity at each point `(l, c₀)` by using the open neighborhood `U × {c₀}`
    rw [continuous_iff_continuousAt]
    intro ⟨⟨l, c₀⟩, hl, _⟩
    obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep c₀.val
    have hsec_cont : Continuous (fun y : {l : NullLoop M x // l ∈ loopNbhd R l₀} =>
        forgetRepresentative D (M := M) (x := x)
          ⟨(y.val, (extendCap (loopCollar R l₀ y.property) u₀).val),
            (extendCap (loopCollar R l₀ y.property) u₀).property⟩) := by
      have hforget : Continuous (forgetRepresentative D (M := M) (x := x)) :=
        continuous_coinduced_rng
      refine hforget.comp (Continuous.subtype_mk ?_ _)
      exact continuous_subtype_val.prod_mk (continuous_extendSection R l₀ u₀)
    have hcomp_cont : Continuous (fun p : ↥(loopNbhd R l₀ ×ˢ (Set.univ : Set (DiscreteCap D l₀.loop))) =>
        forgetRepresentative D (M := M) (x := x)
          ⟨(p.val.1, (extendCap (loopCollar R l₀ p.property.1) u₀).val),
            (extendCap (loopCollar R l₀ p.property.1) u₀).property⟩) :=
      hsec_cont.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) (fun p => p.property.1))
    refine hcomp_cont.continuousAt.congr ?_
    have hnhds : {p : ↥(loopNbhd R l₀ ×ˢ (Set.univ : Set (DiscreteCap D l₀.loop))) | p.val.2 = c₀} ∈
        𝓝 ⟨(l, c₀), hl, Set.mem_univ _⟩ := by
      have hopen : IsOpen {p : ↥(loopNbhd R l₀ ×ˢ (Set.univ : Set (DiscreteCap D l₀.loop))) | p.val.2 = c₀} :=
        (isOpen_discrete {c₀}).preimage (continuous_snd.comp continuous_subtype_val)
      exact hopen.mem_nhds rfl
    filter_upwards [hnhds] with p hp
    have hpmem : p.val.1 ∈ loopNbhd R l₀ := p.property.1
    change forgetRepresentative D _ =
      if h : p.val.1 ∈ loopNbhd R l₀ then ⟨p.val.1, capClassExtend hSI D R l₀ h p.val.2.val⟩
      else ⟨l₀, p.val.2.val⟩
    simp only [hpmem, ↓reduceDIte, hp, ← hu₀]
    rfl
  baseSet := loopNbhd R l₀
  open_baseSet := isOpen_loopNbhd R l₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem isCoveringMap_base (hSI : SphereImageStatement X) (D : DiskChain)
    (R : DiagonalRetractData X) :
    IsCoveringMap (CappedLoop.base (D := D) (M := M) (x := x)) :=
  IsCoveringMap.mk _ (fun l₀ => DiscreteCap D l₀.loop)
    (fun l₀ => coverTriv hSI D R l₀) (fun l₀ => mem_loopNbhd_self R l₀)

end CoveringTrivialization

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
end

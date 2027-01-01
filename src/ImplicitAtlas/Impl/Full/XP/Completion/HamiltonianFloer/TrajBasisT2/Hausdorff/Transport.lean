import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic

/-! An isomorphism of Floer trajectories identifies the presented marked curves, so auxiliary
marks and the whole graph of one trajectory can be read on the other one. -/

noncomputable section

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovSeparated

/-- A holomorphic map between complex curves is analytic. -/
theorem contMDiff_omega_of_mdifferentiable {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω Y] {f : X → Y} (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := by
  rw [contMDiff_iff]
  refine ⟨hf.continuous, fun x y => ?_⟩
  have hd := (mdifferentiable_iff.1 hf).2 x y
  have hopen : IsOpen ((extChartAt 𝓘(ℂ, ℂ) x).target ∩
      (extChartAt 𝓘(ℂ, ℂ) x).symm ⁻¹' (f ⁻¹' (extChartAt 𝓘(ℂ, ℂ) y).source)) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      ((isOpen_extChartAt_source y).preimage hf.continuous)
  exact (hd.analyticOnNhd hopen).contDiffOn hopen.uniqueDiffOn

/-- A branchwise analytic map between presented trees is analytic on the normalizations. -/
theorem contMDiff_presented {k k' : ℕ} {T : FloerCylinderTree k} {T' : FloerCylinderTree k'}
    (P : FloerCurvePresentation T) (Q : FloerCurvePresentation T')
    (br : T.Branch → T'.Branch) (mob : T.Branch → RiemannSphere → RiemannSphere)
    (h : ∀ c, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (mob c)) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : P.marked.curve.N =>
      Q.normal.symm (br (P.normal x).1, mob (P.normal x).1 (P.normal x).2)) := by
  intro x
  set c := (P.normal x).1 with hc
  have hopen : IsOpen {z : P.marked.curve.N | (P.normal z).1 = c} :=
    (isOpen_discrete ({c} : Set T.Branch)).preimage (continuous_fst.comp P.normal.continuous)
  have hxU : x ∈ {z : P.marked.curve.N | (P.normal z).1 = c} := hc.symm
  have h1 := (Q.inverseHolomorphic (br c)).comp_contMDiffOn
    ((h c).comp_contMDiffOn (P.forwardHolomorphic c))
  refine (h1.contMDiffAt (hopen.mem_nhds hxU)).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hxU] with z hz
  change (P.normal z).1 = c at hz
  simp only [Function.comp_apply, hz]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n k : ℕ} {σ : FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {a b : FloerTrajectory σ γm γp k} (f : FloerTrajectory.Iso a b)

/-- The homeomorphism of normalizations induced by an isomorphism. -/
def isoPre : a.tree.Preimage ≃ₜ b.tree.Preimage where
  toFun q := (f.branch q.1, f.mob q.1 q.2)
  invFun q := (f.branch.symm q.1, (f.mob (f.branch.symm q.1)).symm q.2)
  left_inv q := by
    refine Prod.ext (f.branch.symm_apply_apply _) ?_
    change (f.mob (f.branch.symm (f.branch q.1))).symm (f.mob q.1 q.2) = q.2
    rw [f.branch.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv q := by
    refine Prod.ext (f.branch.apply_symm_apply _) ?_
    exact (f.mob (f.branch.symm q.1)).apply_symm_apply q.2
  continuous_toFun := by
    change Continuous (fun q : a.tree.Branch × RiemannSphere =>
      ((f.branch q.1, f.mob q.1 q.2) : b.tree.Branch × RiemannSphere))
    refine continuous_prod_of_discrete_left.2 fun c => ?_
    change Continuous (fun x : RiemannSphere =>
      ((f.branch c, f.mob c x) : b.tree.Branch × RiemannSphere))
    exact continuous_const.prod_mk (f.mob_holomorphic c).continuous
  continuous_invFun := by
    change Continuous (fun q : b.tree.Branch × RiemannSphere =>
      ((f.branch.symm q.1, (f.mob (f.branch.symm q.1)).symm q.2) :
        a.tree.Branch × RiemannSphere))
    refine continuous_prod_of_discrete_left.2 fun c => ?_
    change Continuous (fun x : RiemannSphere =>
      ((f.branch.symm c, (f.mob (f.branch.symm c)).symm x) : a.tree.Branch × RiemannSphere))
    exact continuous_const.prod_mk (f.mob_symm_holomorphic (f.branch.symm c)).continuous

theorem isoPre_apply (q : a.tree.Preimage) : isoPre f q = preimageMap f.branch f.mob q := rfl

theorem isoPre_glue {x y : a.tree.Preimage} (h : a.tree.GlueRel x y) :
    Relation.EqvGen b.tree.GlueRel (isoPre f x) (isoPre f y) := by
  rcases f.glue x y (Or.inl h) with h' | h'
  · exact Relation.EqvGen.rel _ _ h'
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h')

theorem isoPre_glue_symm {x y : a.tree.Preimage}
    (h : b.tree.GlueRel (isoPre f x) (isoPre f y)) : Relation.EqvGen a.tree.GlueRel x y := by
  rcases f.glue_symm x y (Or.inl h) with h' | h'
  · exact Relation.EqvGen.rel _ _ h'
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h')

theorem isoPre_eqvGen (x y : a.tree.Preimage) :
    Relation.EqvGen a.tree.GlueRel x y ↔
      Relation.EqvGen b.tree.GlueRel (isoPre f x) (isoPre f y) := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact isoPre_glue f h
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  · intro h
    have key : ∀ u v, Relation.EqvGen b.tree.GlueRel u v →
        Relation.EqvGen a.tree.GlueRel ((isoPre f).symm u) ((isoPre f).symm v) := by
      intro u v huv
      induction huv with
      | rel u v h =>
        refine isoPre_glue_symm f ?_
        rw [(isoPre f).apply_symm_apply, (isoPre f).apply_symm_apply]
        exact h
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    have := key _ _ h
    rwa [(isoPre f).symm_apply_apply, (isoPre f).symm_apply_apply] at this

/-- The bijection of glued curves induced by an isomorphism. -/
def isoCurve : a.tree.Curve ≃ b.tree.Curve :=
  Quotient.congr (ra := a.tree.glueSetoid) (rb := b.tree.glueSetoid) (isoPre f).toEquiv
    (fun x y => isoPre_eqvGen f x y)

theorem isoCurve_mk (q : a.tree.Preimage) :
    isoCurve f (a.tree.curveMk q) = b.tree.curveMk (isoPre f q) := rfl

theorem isoCurve_markPoint (j : Fin 2) :
    isoCurve f (a.tree.markPoint (if j = 0 then 0 else Fin.last k)) =
      b.tree.markPoint (if j = 0 then 0 else Fin.last k) := by
  have hk : 0 < k := by have := a.tree.one_le; omega
  have hneg : ∀ i, isoPre f (a.tree.negPoint i) = b.tree.negPoint i := fun i =>
    Prod.ext (f.main_eq i) (f.negEnd_eq i)
  have hpos : ∀ i, isoPre f (a.tree.posPoint i) = b.tree.posPoint i := fun i =>
    Prod.ext (f.main_eq i) (f.posEnd_eq i)
  have key : ∀ m : Fin (k + 1), isoCurve f (a.tree.markPoint m) = b.tree.markPoint m := by
    intro m
    unfold FloerCylinderTree.markPoint
    split
    · rw [isoCurve_mk, hneg]
    · rw [isoCurve_mk, hpos]
  exact key _

/-- The isomorphism of the marked curves presenting two isomorphic trajectories. -/
def isoMarked (P : FloerCurvePresentation a.tree) (Q : FloerCurvePresentation b.tree) :
    MarkedCurve.Iso P.marked Q.marked where
  lift :=
    { toFun := fun x => Q.normal.symm (isoPre f (P.normal x))
      invFun := fun y => P.normal.symm ((isoPre f).symm (Q.normal y))
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      contMDiff_toFun := contMDiff_presented P Q f.branch (fun c => f.mob c)
        (fun c => contMDiff_omega_of_mdifferentiable (f.mob_holomorphic c))
      contMDiff_invFun := contMDiff_presented Q P f.branch.symm
        (fun c => (f.mob (f.branch.symm c)).symm)
        (fun c => contMDiff_omega_of_mdifferentiable (f.mob_symm_holomorphic _)) }
  hom := P.curve.toEquiv.trans ((isoCurve f).trans Q.curve.toEquiv.symm)
  hom_ν x := by
    apply Q.curve.injective
    change Q.curve (Q.curve.symm (isoCurve f (P.curve (P.marked.curve.ν x)))) =
      Q.curve (Q.marked.curve.ν (Q.normal.symm (isoPre f (P.normal x))))
    rw [Q.curve.apply_symm_apply, Q.commute, P.commute, Q.normal.apply_symm_apply, isoCurve_mk]
  hom_mark i := by
    apply Q.curve.injective
    change Q.curve (Q.curve.symm (isoCurve f (P.curve (P.marked.mark i)))) =
      Q.curve (Q.marked.mark i)
    rw [Q.curve.apply_symm_apply]
    have h := isoCurve_markPoint f i
    fin_cases i
    · change isoCurve f (P.curve (P.marked.mark 0)) = Q.curve (Q.marked.mark 0)
      rw [P.minus, Q.minus]
      exact h
    · change isoCurve f (P.curve (P.marked.mark 1)) = Q.curve (Q.marked.mark 1)
      rw [P.plus, Q.plus]
      exact h

theorem isoMarked_point (P : FloerCurvePresentation a.tree) (Q : FloerCurvePresentation b.tree)
    (q : a.tree.Preimage) :
    (isoMarked f P Q).hom (P.curve.symm (a.tree.curveMk q)) =
      Q.curve.symm (b.tree.curveMk (isoPre f q)) := by
  change Q.curve.symm (isoCurve f (P.curve (P.curve.symm (a.tree.curveMk q)))) = _
  rw [P.curve.apply_symm_apply, isoCurve_mk]

section Marks

variable {g m r : ℕ} {X Y : MarkedCurve g m} (e : MarkedCurve.Iso X Y)

theorem pull_marks (y : Fin r → Y.curve.C) (i : Fin (m + r)) :
    (Sum.elim X.mark (fun j => e.hom.symm (y j)) ∘ finSumFinEquiv.symm) i =
      e.hom.symm ((Sum.elim Y.mark y ∘ finSumFinEquiv.symm) i) := by
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases z with i | j
  · exact (e.hom.symm_apply_eq.2 (e.hom_mark i).symm).symm ▸ rfl
  · rfl

theorem legal_pull (y : Fin r → Y.curve.C)
    (hy : legalMarks Y.curve.ν (Sum.elim Y.mark y ∘ finSumFinEquiv.symm)) :
    legalMarks X.curve.ν (Sum.elim X.mark (fun j => e.hom.symm (y j)) ∘ finSumFinEquiv.symm) := by
  constructor
  · intro i j h
    rw [pull_marks, pull_marks] at h
    exact hy.1 (e.hom.symm.injective h)
  · rintro i ⟨p, q, hne, hp, hq⟩
    rw [pull_marks] at hp hq
    refine hy.2 i ⟨e.lift p, e.lift q, fun h => hne (e.lift.injective h), ?_, ?_⟩
    · rw [← e.hom_ν, hp, Equiv.apply_symm_apply]
    · rw [← e.hom_ν, hq, Equiv.apply_symm_apply]

/-- The isomorphism of the curves with pulled back additional marks. -/
def isoAddMarks (y : Fin r → Y.curve.C)
    (hy : legalMarks Y.curve.ν (Sum.elim Y.mark y ∘ finSumFinEquiv.symm)) :
    MarkedCurve.Iso (DM.addMarks X r (fun j => e.hom.symm (y j)) (legal_pull e y hy))
      (DM.addMarks Y r y hy) where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := by
    change e.hom ((Sum.elim X.mark (fun j => e.hom.symm (y j)) ∘ finSumFinEquiv.symm) i) =
      (Sum.elim Y.mark y ∘ finSumFinEquiv.symm) i
    rw [pull_marks, Equiv.apply_symm_apply]

end Marks

variable {r : ℕ}

/-- Auxiliary marks of `b` read on the presentation `P` of the isomorphic trajectory `a`. -/
def pullAux (P : FloerCurvePresentation a.tree) (L : FloerAuxMarks b.tree r) :
    FloerAuxMarks a.tree r where
  positive := L.positive
  presentation := P
  y j := (isoMarked f P L.presentation).hom.symm (L.y j)
  legal := legal_pull (isoMarked f P L.presentation) L.y L.legal
  stable := DM.IsStable.congr (DM.markedRelation 0 (2 + r))
    (DM.markedIso_symm (DM.markedIso_iff_nonemptyIso.mpr
      ⟨isoAddMarks (isoMarked f P L.presentation) L.y L.legal⟩)) L.stable

theorem pullAux_point (P : FloerCurvePresentation a.tree) (L : FloerAuxMarks b.tree r)
    (q : a.tree.Preimage) : (pullAux f P L).point q = L.point (isoPre f q) := by
  have h := intoUniversal_iso (pullAux f P L).markedCurve L.markedCurve
    (isoAddMarks (isoMarked f P L.presentation) L.y L.legal)
    (P.curve.symm (a.tree.curveMk q))
  refine h.trans ?_
  change GW.intoUniversal L.markedCurve
    ((isoMarked f P L.presentation).hom (P.curve.symm (a.tree.curveMk q))) = _
  rw [isoMarked_point]
  rfl

theorem isoPre_domain (q : a.tree.Preimage) :
    (isoPre f q).2 ∈ cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd
        (b.tree.pieceOf (isoPre f q).1) (isoPre f q).1 ↔
      q.2 ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf q.1) q.1 := by
  obtain ⟨c, x⟩ := q
  change f.mob c x ∈ cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd
      (b.tree.pieceOf (f.branch c)) (f.branch c) ↔
    x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf c) c
  rw [f.piece_eq]
  set i := a.tree.pieceOf c with hi
  have hmain : f.branch c = b.tree.main i ↔ c = a.tree.main i := by
    rw [← f.main_eq i]
    exact f.branch.injective.eq_iff
  unfold cylinderDomain
  by_cases hc : c = a.tree.main i
  · rw [if_pos hc, if_pos (hmain.2 hc)]
    have hneg : f.mob c x = b.tree.negEnd i ↔ x = a.tree.negEnd i := by
      rw [← f.negEnd_eq i, ← hc]
      exact (f.mob c).injective.eq_iff
    have hpos : f.mob c x = b.tree.posEnd i ↔ x = a.tree.posEnd i := by
      rw [← f.posEnd_eq i, ← hc]
      exact (f.mob c).injective.eq_iff
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hneg, hpos]
  · rw [if_neg hc, if_neg (mt hmain.1 hc)]
    simp

/-- The observation whose graph is compared in the basic neighbourhoods. -/
def obs (a : FloerTrajectory σ γm γp k) (q : a.tree.Preimage) : GraphSpace M n :=
  (a.building.value q, (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
    a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2)

/-- The punctured domain on which `obs` is read. -/
def Dom (a : FloerTrajectory σ γm γp k) (q : a.tree.Preimage) : Prop :=
  q.2 ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf q.1) q.1

theorem isoPre_obs (q : a.tree.Preimage) (hq : Dom a q) : obs b (isoPre f q) = obs a q := by
  obtain ⟨c, x⟩ := q
  change x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf c) c at hq
  have hp : b.tree.pieceOf (f.branch c) = a.tree.pieceOf c := f.piece_eq c
  have hcyl := f.cylinder_eq (a.tree.pieceOf c) c rfl x hq
  have hmap := f.map_eq (a.tree.pieceOf c) c rfl x hq
  change (b.building.map (b.tree.pieceOf (f.branch c)) (f.branch c) (f.mob c x),
      (b.tree.cylinder (b.tree.pieceOf (f.branch c)) (f.branch c) (f.mob c x)).1,
      b.line.line (b.tree.pieceOf (f.branch c))
        (b.tree.cylinder (b.tree.pieceOf (f.branch c)) (f.branch c) (f.mob c x)).2) =
    (a.building.map (a.tree.pieceOf c) c x, (a.tree.cylinder (a.tree.pieceOf c) c x).1,
      a.line.line (a.tree.pieceOf c) (a.tree.cylinder (a.tree.pieceOf c) c x).2)
  rw [hp, hcyl, hmap]
  exact Prod.ext rfl (Prod.ext rfl (f.line_rel _ _).symm)

theorem wholeGraph_eq_obs (D : GraphMetric (GraphSpace M n)) (a : FloerTrajectory σ γm γp k)
    (L : FloerAuxMarks a.tree r) :
    a.toData.wholeGraph D L = L.graph D.metric D.curves (obs a) (Dom a) := rfl

theorem wholeGraph_pullAux (D : GraphMetric (GraphSpace M n)) (P : FloerCurvePresentation a.tree)
    (L : FloerAuxMarks b.tree r) :
    a.toData.wholeGraph D (pullAux f P L) = b.toData.wholeGraph D L := by
  rw [wholeGraph_eq_obs, wholeGraph_eq_obs]
  unfold FloerAuxMarks.graph
  have : {z : GraphSpace M n × DM.PointedClasses 0 (2 + r) |
        ∃ q : a.tree.Preimage, Dom a q ∧ z = (obs a q, (pullAux f P L).point q)} =
      {z | ∃ q : b.tree.Preimage, Dom b q ∧ z = (obs b q, L.point q)} := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨isoPre f q, (isoPre_domain f q).2 hq,
        by rw [isoPre_obs f q hq, pullAux_point]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨q', rfl⟩ := (isoPre f).surjective q
      have hq' := (isoPre_domain f q').1 hq
      exact ⟨q', hq', by rw [isoPre_obs f q' hq', pullAux_point]⟩
  simp only [this]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

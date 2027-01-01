import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Transport
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Unstable
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

/-! The observation map with all asymptotic loops collapsed to one point extends to the whole
presented curve, and stability of the trajectory makes it nonconstant on every unstable
component. -/

noncomputable section

set_option synthInstance.maxHeartbeats 100000

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology
  (continuous_ofC_on_nonzero isQuotientMap_curveMk)

section Abstract

variable {Z : Type*} [TopologicalSpace Z] (Λ : Set Z)

/-- Continuous functions vanishing on `Λ`: coordinates on the quotient of `Z` collapsing `Λ`. -/
abbrev Test : Type _ := {h : C(Z, ℝ) // ∀ z ∈ Λ, h z = 0}

/-- The map collapsing `Λ` to the point `0`. -/
def collapse (y : Z) : Test Λ → ℝ := fun h => h.1 y

theorem continuous_collapse : Continuous (collapse Λ) :=
  continuous_pi fun h => h.1.continuous

theorem tendsto_collapse {α : Type*} {l : Filter α} {f : α → Z}
    (h : ∀ U : Set Z, IsOpen U → Λ ⊆ U → ∀ᶠ x in l, f x ∈ U) :
    Tendsto (fun x => collapse Λ (f x)) l (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun g => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hopen : IsOpen {z | dist (g.1 z) 0 < ε} :=
    isOpen_lt (g.1.continuous.dist continuous_const) continuous_const
  have hsub : Λ ⊆ {z | dist (g.1 z) 0 < ε} := fun z hz => by
    simpa [g.2 z hz] using hε
  exact h _ hopen hsub

variable {Λ} [CompactSpace Z] [T2Space Z]

theorem eq_of_collapse_eq (hΛ : IsClosed Λ) {y y' : Z} (hy : y ∉ Λ)
    (h : collapse Λ y' = collapse Λ y) : y' = y := by
  by_contra hne
  have hd : Disjoint (Λ ∪ {y'}) {y} := by
    rw [disjoint_singleton_right]
    rintro (h' | h')
    · exact hy h'
    · exact hne (mem_singleton_iff.1 h').symm
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    (hΛ.union isClosed_singleton) isClosed_singleton hd
  have h2 := congrFun h ⟨f, fun z hz => h0 (Or.inl hz)⟩
  change f y' = f y at h2
  have h3 : f y' = 0 := h0 (Or.inr rfl)
  have h4 : f y = 1 := h1 rfl
  rw [h3, h4] at h2
  exact zero_ne_one h2

theorem mem_of_collapse_eq_zero (hΛ : IsClosed Λ) {y : Z} (h : collapse Λ y = 0) : y ∈ Λ := by
  by_contra hy
  have hd : Disjoint Λ {y} := disjoint_singleton_right.2 hy
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hΛ isClosed_singleton hd
  have h2 := congrFun h ⟨f, fun z hz => h0 hz⟩
  change f y = 0 at h2
  have h4 : f y = 1 := h1 rfl
  rw [h4] at h2
  exact one_ne_zero h2

theorem subset_or_const (hΛ : IsClosed Λ) {α : Type*} {f : α → Z} {S : Set α} {w : Test Λ → ℝ}
    (h : ∀ x ∈ S, collapse Λ (f x) = w) :
    (∀ x ∈ S, f x ∈ Λ) ∨ ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  by_cases H : ∀ x ∈ S, f x ∈ Λ
  · exact Or.inl H
  push_neg at H
  obtain ⟨x0, hx0, hnot⟩ := H
  refine Or.inr fun x hx y hy => ?_
  rw [eq_of_collapse_eq hΛ hnot ((h x hx).trans (h x0 hx0).symm),
    eq_of_collapse_eq hΛ hnot ((h y hy).trans (h x0 hx0).symm)]

end Abstract

theorem const_of_finite {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T1Space β]
    {S : Set α} (hS : IsPreconnected S) {f : α → β} (hf : ContinuousOn f S) {F : Set β}
    (hF : F.Finite) (h : MapsTo f S F) {x y : α} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  haveI := hF.to_subtype
  exact hS.constant_of_mapsTo hf h hx hy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n k : ℕ} {σ : FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

theorem continuous_angle : Continuous unitCircleToAngle := by
  refine continuous_coinduced_dom.2 ?_
  have h : (unitCircleToAngle ∘ fun τ : ℝ => (τ : AddCircle (1:ℝ))) =
      fun τ : ℝ => ((2 * Real.pi * τ : ℝ) : AngleCircle) := funext unitCircleToAngle_mk
  change Continuous (unitCircleToAngle ∘ fun τ : ℝ => (τ : AddCircle (1:ℝ)))
  rw [h]
  exact (AddCircle.continuous_mk' _).comp (continuous_const.mul continuous_id)

theorem continuous_loop (t : FloerTrajectory σ γm γp k) (j : Fin (k+1)) :
    Continuous (t.building.orbit j).loop := by
  refine continuous_coinduced_dom.2 ?_
  exact (t.building.orbit j).smooth.continuous

theorem continuous_line (t : FloerTrajectory σ γm γp k) (i : Fin k) :
    Continuous (t.line.line i) :=
  continuous_induced_rng.2 (t.line.smooth i).continuous

/-- The asymptotic loops of a trajectory, as points of the graph target. -/
def loopSet (t : FloerTrajectory σ γm γp k) : Set (GraphSpace M n) :=
  ⋃ j : Fin (k+1), range fun τ : FloerTime =>
    (((t.building.orbit j).loop τ, unitCircleToAngle τ,
      FloerSimplex.vertex (t.line.vertex j)) : GraphSpace M n)

/-- The finiteness properties of a set of asymptotic loops. -/
structure LoopLike (Λ : Set (GraphSpace M n)) : Prop where
  closed : IsClosed Λ
  vertex : ((fun y : GraphSpace M n => y.2.2) '' Λ).Finite
  value : ∀ θ : AngleCircle, {x : M | ∃ s, ((x, θ, s) : GraphSpace M n) ∈ Λ}.Finite

theorem LoopLike.union {Λ Λ' : Set (GraphSpace M n)} (h : LoopLike Λ) (h' : LoopLike Λ') :
    LoopLike (Λ ∪ Λ') where
  closed := h.closed.union h'.closed
  vertex := by
    rw [image_union]
    exact h.vertex.union h'.vertex
  value θ := by
    refine ((h.value θ).union (h'.value θ)).subset ?_
    rintro x ⟨s, hs | hs⟩
    · exact Or.inl ⟨s, hs⟩
    · exact Or.inr ⟨s, hs⟩

theorem loopLike_loopSet [T2Space (GraphSpace M n)] (t : FloerTrajectory σ γm γp k) :
    LoopLike (loopSet t) where
  closed := by
    haveI : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
    exact (isCompact_iUnion fun j => isCompact_range
      ((continuous_loop t j).prod_mk (continuous_angle.prod_mk continuous_const))).isClosed
  vertex := by
    refine (finite_range fun j : Fin (k+1) => FloerSimplex.vertex (t.line.vertex j)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, τ, rfl⟩ := mem_iUnion.1 hy
    exact ⟨j, rfl⟩
  value θ := by
    refine (finite_range fun j : Fin (k+1) =>
      (t.building.orbit j).loop (unitCircleToAngle.symm θ)).subset ?_
    rintro x ⟨s, hs⟩
    obtain ⟨j, τ, h⟩ := mem_iUnion.1 hs
    have h1 : unitCircleToAngle τ = θ := congrArg (fun y : GraphSpace M n => y.2.1) h
    refine ⟨j, ?_⟩
    change (t.building.orbit j).loop (unitCircleToAngle.symm θ) = x
    rw [← h1, AddEquiv.symm_apply_apply]
    exact congrArg (fun y : GraphSpace M n => y.1) h

/-- `obs` with the piece index as an argument. -/
def obsAt (t : FloerTrajectory σ γm γp k) (i : Fin k) (c : t.tree.Branch) (x : RiemannSphere) :
    GraphSpace M n :=
  (t.building.map i c x, (t.tree.cylinder i c x).1, t.line.line i (t.tree.cylinder i c x).2)

theorem obs_eq_obsAt (t : FloerTrajectory σ γm γp k) (q : t.tree.Preimage) :
    obs t q = obsAt t (t.tree.pieceOf q.1) q.1 q.2 := rfl

/-- The collapsed observation, `0` at the punctures. -/
def flat (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k) (q : t.tree.Preimage) :
    Test Λ → ℝ :=
  if Dom t q then collapse Λ (obs t q) else 0

theorem dom_bubbleNode (t : FloerTrajectory σ γm γp k) (m : Fin t.tree.nBubble) (s : Fin 2) :
    Dom t (t.tree.bubbleNode m s) := by
  unfold Dom cylinderDomain
  split_ifs with h
  · rintro (hx | hx)
    · exact (t.tree.ends_ne_bubbleNode _ m s).1 (Prod.ext h.symm hx.symm)
    · exact (t.tree.ends_ne_bubbleNode _ m s).2 (Prod.ext h.symm hx.symm)
  · trivial

theorem not_dom_negPoint (t : FloerTrajectory σ γm γp k) (i : Fin k) :
    ¬ Dom t (t.tree.negPoint i) := by
  intro h
  change t.tree.negEnd i ∈ cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd
    (t.tree.pieceOf (t.tree.main i)) (t.tree.main i) at h
  rw [t.tree.main_piece i, cylinderDomain, if_pos rfl] at h
  exact h (Or.inl rfl)

theorem not_dom_posPoint (t : FloerTrajectory σ γm γp k) (i : Fin k) :
    ¬ Dom t (t.tree.posPoint i) := by
  intro h
  change t.tree.posEnd i ∈ cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd
    (t.tree.pieceOf (t.tree.main i)) (t.tree.main i) at h
  rw [t.tree.main_piece i, cylinderDomain, if_pos rfl] at h
  exact h (Or.inr rfl)

theorem flat_glue (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k)
    {p q : t.tree.Preimage} (h : t.tree.GlueRel p q) : flat Λ t p = flat Λ t q := by
  rcases h with ⟨m, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · have hobs : obs t (t.tree.bubbleNode m 0) = obs t (t.tree.bubbleNode m 1) := by
      rw [obs_eq_obsAt, obs_eq_obsAt, ← t.tree.bubbleNode_piece m]
      unfold obsAt
      rw [t.building.map_node m, t.tree.cylinder_node m]
    unfold flat
    rw [if_pos (dom_bubbleNode t m 0), if_pos (dom_bubbleNode t m 1), hobs]
  · unfold flat
    rw [if_neg (not_dom_posPoint t i), if_neg (not_dom_negPoint t _)]

/-- The collapsed observation on the glued curve. -/
def flatCurve (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k) :
    t.tree.Curve → Test Λ → ℝ :=
  Quotient.lift (flat Λ t) fun p q (h : Relation.EqvGen t.tree.GlueRel p q) => by
    induction h with
    | rel _ _ h => exact flat_glue Λ t h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem flatCurve_mk (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k)
    (q : t.tree.Preimage) : flatCurve Λ t (t.tree.curveMk q) = flat Λ t q := rfl

theorem continuousOn_obsAt (t : FloerTrajectory σ γm γp k) (c : t.tree.Branch) :
    ContinuousOn (obsAt t (t.tree.pieceOf c) c)
      (cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c) := by
  have hmap := (t.building.map_smooth (t.tree.pieceOf c) c rfl).continuousOn
  have hcyl : ContinuousOn (t.tree.cylinder (t.tree.pieceOf c) c)
      (cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c) := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    have h := (t.tree.cylinder_holomorphic (t.tree.pieceOf c) c rfl).continuousOn
    have h1 : Continuous fun x : cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd
        (t.tree.pieceOf c) c => (t.tree.cylinder (t.tree.pieceOf c) c x.1).coord :=
      continuousOn_iff_continuous_restrict.1 h
    have h' : Continuous fun x : cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd
        (t.tree.pieceOf c) c => (⟨(t.tree.cylinder (t.tree.pieceOf c) c x.1).coord,
          Cylinder.coord_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := h1.subtype_mk _
    refine (continuous_ofC_on_nonzero.comp h').congr fun x => ?_
    exact Cylinder.ofC_coord _
  exact hmap.prod (hcyl.fst.prod ((continuous_line t _).comp_continuousOn hcyl.snd))

theorem continuous_flat_bubble (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k)
    (c : t.tree.Branch) (hc : c ≠ t.tree.main (t.tree.pieceOf c)) :
    Continuous fun x => flat Λ t (c, x) := by
  have hd : ∀ x, Dom t (c, x) := fun x => by
    change x ∈ cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c
    rw [cylinderDomain, if_neg hc]
    trivial
  have heq : (fun x => flat Λ t (c, x)) =
      fun x => collapse Λ (obsAt t (t.tree.pieceOf c) c x) :=
    funext fun x => if_pos (hd x)
  rw [heq]
  have h := continuousOn_obsAt t c
  rw [cylinderDomain, if_neg hc, ← continuous_iff_continuousOn_univ] at h
  exact (continuous_collapse Λ).comp h

theorem eventually_mem_of_end (t : FloerTrajectory σ γm γp k) (i : Fin k) (j : Fin (k+1))
    (x0 : RiemannSphere) (l : Filter ℝ)
    (hcyl : Tendsto (fun x => (t.tree.cylinder i (t.tree.main i) x).2) (𝓝[≠] x0) l)
    (hmap : TendstoLoopUniformly (t.tree.mainCylinderMap t.building.map i)
      (t.building.orbit j).angleLoop l)
    (hline : Tendsto (t.line.line i) l (𝓝 (FloerSimplex.vertex (t.line.vertex j))))
    (hdom : ∀ᶠ x in 𝓝[≠] x0, x ≠ t.tree.negEnd i ∧ x ≠ t.tree.posEnd i)
    (U : Set (GraphSpace M n)) (hU : IsOpen U)
    (hsub : ∀ τ : FloerTime, (((t.building.orbit j).loop τ, unitCircleToAngle τ,
      FloerSimplex.vertex (t.line.vertex j)) : GraphSpace M n) ∈ U) :
    ∀ᶠ x in 𝓝[≠] x0, obsAt t i (t.tree.main i) x ∈ U := by
  haveI : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  have hK : IsCompact (range fun τ : FloerTime =>
      ((t.building.orbit j).loop τ, unitCircleToAngle τ)) :=
    isCompact_range ((continuous_loop t j).prod_mk continuous_angle)
  have hopen : IsOpen ((fun p : (M × AngleCircle) × FloerSimplex n =>
      ((p.1.1, p.1.2, p.2) : GraphSpace M n)) ⁻¹' U) :=
    hU.preimage ((continuous_fst.comp continuous_fst).prod_mk
      ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))
  obtain ⟨W, V, hW, hV, hKW, hvV, hWV⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := FloerSimplex.vertex (t.line.vertex j))) hopen (by
      rintro ⟨p, s⟩ ⟨⟨τ, rfl⟩, hs⟩
      rw [mem_singleton_iff] at hs
      subst hs
      exact hsub τ)
  have h1 := hmap W hW fun θ => hKW ⟨unitCircleToAngle.symm θ,
    Prod.ext rfl (unitCircleToAngle.apply_symm_apply θ)⟩
  have h2 : ∀ᶠ s in l, t.line.line i s ∈ V := hline (hV.mem_nhds (hvV rfl))
  filter_upwards [hcyl.eventually h1, hcyl.eventually h2, hdom] with x h1x h2x hx
  have hm : t.tree.mainCylinderMap t.building.map i (t.tree.cylinder i (t.tree.main i) x) =
      t.building.map i (t.tree.main i) x :=
    congrArg (fun z : {z : RiemannSphere // z ≠ t.tree.negEnd i ∧ z ≠ t.tree.posEnd i} =>
      t.building.map i (t.tree.main i) z.1) ((t.tree.mainEquiv i).symm_apply_apply ⟨x, hx⟩)
  have h3 := h1x (t.tree.cylinder i (t.tree.main i) x).1
  rw [Prod.mk.eta, hm] at h3
  exact hWV (mk_mem_prod h3 h2x)

theorem continuous_flat_main (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k)
    (hloop : loopSet t ⊆ Λ) (i : Fin k) :
    Continuous fun x => flat Λ t (t.tree.main i, x) := by
  have hne : t.tree.negEnd i ≠ t.tree.posEnd i := t.tree.negEnd_ne_posEnd i
  have hdom : ∀ x, Dom t (t.tree.main i, x) ↔ x ≠ t.tree.negEnd i ∧ x ≠ t.tree.posEnd i :=
    fun x => by
      change x ∈ cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd
        (t.tree.pieceOf (t.tree.main i)) (t.tree.main i) ↔ _
      rw [t.tree.main_piece i, cylinderDomain, if_pos rfl]
      simp
  have heq : ∀ x, x ≠ t.tree.negEnd i → x ≠ t.tree.posEnd i →
      flat Λ t (t.tree.main i, x) = collapse Λ (obsAt t i (t.tree.main i) x) := fun x h1 h2 => by
    unfold flat
    rw [if_pos ((hdom x).2 ⟨h1, h2⟩), obs_eq_obsAt]
    change collapse Λ (obsAt t (t.tree.pieceOf (t.tree.main i)) (t.tree.main i) x) = _
    rw [t.tree.main_piece i]
  have hopen : IsOpen ({t.tree.negEnd i, t.tree.posEnd i}ᶜ : Set RiemannSphere) :=
    (by
      rw [Set.insert_eq]
      exact (isClosed_singleton.union isClosed_singleton).isOpen_compl)
  have hcont : ContinuousOn (obsAt t i (t.tree.main i))
      ({t.tree.negEnd i, t.tree.posEnd i}ᶜ) := by
    have h := continuousOn_obsAt t (t.tree.main i)
    rw [t.tree.main_piece i, cylinderDomain, if_pos rfl] at h
    exact h
  have hend : ∀ (j : Fin (k+1)) (x0 : RiemannSphere) (l : Filter ℝ),
      flat Λ t (t.tree.main i, x0) = 0 →
      (∀ᶠ x in 𝓝[≠] x0, x ≠ t.tree.negEnd i ∧ x ≠ t.tree.posEnd i) →
      Tendsto (fun x => (t.tree.cylinder i (t.tree.main i) x).2) (𝓝[≠] x0) l →
      TendstoLoopUniformly (t.tree.mainCylinderMap t.building.map i)
        (t.building.orbit j).angleLoop l →
      Tendsto (t.line.line i) l (𝓝 (FloerSimplex.vertex (t.line.vertex j))) →
      ContinuousAt (fun x => flat Λ t (t.tree.main i, x)) x0 := by
    intro j x0 l h0 hd hcyl hmap hline
    refine continuousWithinAt_compl_self.1 ?_
    change Tendsto (fun x => flat Λ t (t.tree.main i, x)) (𝓝[≠] x0)
      (𝓝 (flat Λ t (t.tree.main i, x0)))
    rw [h0]
    have h := tendsto_collapse Λ (l := 𝓝[≠] x0) (f := obsAt t i (t.tree.main i))
      fun U hU hsub => eventually_mem_of_end t i j x0 l hcyl hmap hline hd U hU fun τ =>
        hsub (hloop (mem_iUnion.2 ⟨j, τ, rfl⟩))
    refine h.congr' ?_
    filter_upwards [hd] with x hx
    exact (heq x hx.1 hx.2).symm
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  by_cases hn : x0 = t.tree.negEnd i
  · rw [hn]
    refine hend i.castSucc _ atBot (if_neg fun h => ((hdom _).1 h).1 rfl) ?_
      (t.tree.cylinder_tendsto_neg i) (t.building.asymptotic_neg i) (t.line.leftLimit i)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)]
      with x h1 h2
    exact ⟨h1, h2⟩
  by_cases hp : x0 = t.tree.posEnd i
  · rw [hp]
    refine hend i.succ _ atTop (if_neg fun h => ((hdom _).1 h).2 rfl) ?_
      (t.tree.cylinder_tendsto_pos i) (t.building.asymptotic_pos i) (t.line.rightLimit i)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne.symm)]
      with x h1 h2
    exact ⟨h2, h1⟩
  have hx : x0 ∈ ({t.tree.negEnd i, t.tree.posEnd i}ᶜ : Set RiemannSphere) := by
    simp [hn, hp]
  refine ((continuous_collapse Λ).continuousAt.comp
    (hcont.continuousAt (hopen.mem_nhds hx))).congr ?_
  filter_upwards [hopen.mem_nhds hx] with y hy
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
  exact (heq y hy.1 hy.2).symm

theorem continuous_flat (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k)
    (hloop : loopSet t ⊆ Λ) : Continuous (flat Λ t) := by
  change Continuous fun q : t.tree.Branch × RiemannSphere => flat Λ t q
  refine continuous_prod_of_discrete_left.2 fun c => ?_
  by_cases hc : c = t.tree.main (t.tree.pieceOf c)
  · have h := continuous_flat_main Λ t hloop (t.tree.pieceOf c)
    rwa [← hc] at h
  · exact continuous_flat_bubble Λ t c hc

theorem continuous_flatCurve (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k)
    (hloop : loopSet t ⊆ Λ) : Continuous (flatCurve Λ t) :=
  (isQuotientMap_curveMk t.tree).continuous_iff.2 (continuous_flat Λ t hloop)

variable [T2Space M] [CompactSpace (GraphSpace M n)] [T2Space (GraphSpace M n)]

theorem flat_not_const {Λ : Set (GraphSpace M n)} (hΛ : LoopLike Λ)
    (t : FloerTrajectory σ γm γp k) (hstab : Finite (FloerTrajectory.Aut t)) (c : t.tree.Branch)
    (h2 : (specialOn t.tree c).ncard ≤ 2) (w : Test Λ → ℝ) (hw : ∀ x, flat Λ t (c, x) = w) :
    False := by
  haveI : T1Space M := T2Space.t1Space
  by_cases hc : c = t.tree.main (t.tree.pieceOf c)
  · obtain ⟨i, rfl⟩ : ∃ i, c = t.tree.main i := ⟨_, hc⟩
    have hdom : ∀ x, x ≠ t.tree.negEnd i → x ≠ t.tree.posEnd i → Dom t (t.tree.main i, x) :=
      fun x h3 h4 => by
        change x ∈ cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd
          (t.tree.pieceOf (t.tree.main i)) (t.tree.main i)
        rw [t.tree.main_piece i, cylinderDomain, if_pos rfl]
        simp [h3, h4]
    have hw0 : w = 0 := by
      rw [← hw (t.tree.negEnd i)]
      exact if_neg (not_dom_negPoint t i)
    have hmem : ∀ x, x ≠ t.tree.negEnd i → x ≠ t.tree.posEnd i →
        obsAt t i (t.tree.main i) x ∈ Λ := fun x h3 h4 => by
      refine mem_of_collapse_eq_zero hΛ.closed ?_
      have h := (hw x).trans hw0
      unfold flat at h
      rw [if_pos (hdom x h3 h4), obs_eq_obsAt] at h
      change collapse Λ (obsAt t (t.tree.pieceOf (t.tree.main i)) (t.tree.main i) x) = 0 at h
      rwa [t.tree.main_piece i] at h
    have hcylray : ∀ θ s,
        t.tree.cylinder i (t.tree.main i) ((t.tree.mainEquiv i).symm (θ, s)).1 = (θ, s) :=
      fun θ s => (t.tree.mainEquiv i).apply_symm_apply (θ, s)
    have hobs : ∀ θ s, obsAt t i (t.tree.main i) ((t.tree.mainEquiv i).symm (θ, s)).1 =
        (t.building.map i (t.tree.main i) ((t.tree.mainEquiv i).symm (θ, s)).1, θ,
          t.line.line i s) := fun θ s => by
      unfold obsAt
      rw [hcylray θ s]
    have hmemray : ∀ θ s, obsAt t i (t.tree.main i) ((t.tree.mainEquiv i).symm (θ, s)).1 ∈ Λ :=
      fun θ s => hmem _ ((t.tree.mainEquiv i).symm (θ, s)).2.1
        ((t.tree.mainEquiv i).symm (θ, s)).2.2
    have hline : ∀ s s', t.line.line i s = t.line.line i s' := fun s s' => by
      refine const_of_finite isPreconnected_univ (continuous_line t i).continuousOn hΛ.vertex
        (fun u _ => ?_) (mem_univ s) (mem_univ s')
      exact ⟨_, hmemray 0 u, congrArg (fun y : GraphSpace M n => y.2.2) (hobs 0 u)⟩
    obtain ⟨ψ, -, -, hψ⟩ := exists_main_normal t.tree i
    have hray : ∀ θ s, ((t.tree.mainEquiv i).symm (θ, s)).1 =
        ψ.symm (OnePoint.some (Cylinder.coord (θ, s))) := fun θ s => by
      have hz := ((t.tree.mainEquiv i).symm (θ, s)).2
      have h := hψ _ hz.1 hz.2
      rw [hcylray θ s] at h
      rw [← h]
      exact (ψ.symm_apply_apply _).symm
    have hmapc : ContinuousOn (t.building.map i (t.tree.main i))
        ({t.tree.negEnd i, t.tree.posEnd i}ᶜ) := by
      have h := continuousOn_obsAt t (t.tree.main i)
      rw [t.tree.main_piece i, cylinderDomain, if_pos rfl] at h
      exact h.fst
    have hrayc : ∀ θ : AngleCircle, Continuous fun s => ((t.tree.mainEquiv i).symm (θ, s)).1 :=
      fun θ => by
        have hcoord : Continuous fun s : ℝ => Cylinder.coord (θ, s) := by
          change Continuous fun s : ℝ => (Real.exp s : ℂ) * (AddCircle.toCircle θ : ℂ)
          exact (Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const
        have h : Continuous fun s : ℝ => ψ.symm (OnePoint.some (Cylinder.coord (θ, s))) :=
          ψ.symm.continuous.comp (OnePoint.continuous_coe.comp hcoord)
        exact h.congr fun s => (hray θ s).symm
    refine main_nontrivial t hstab i h2 hline fun x hx y hy hxy => ?_
    have hx' : x ≠ t.tree.negEnd i ∧ x ≠ t.tree.posEnd i := by
      rw [cylinderDomain, if_pos rfl] at hx
      simpa using hx
    have hy' : y ≠ t.tree.negEnd i ∧ y ≠ t.tree.posEnd i := by
      rw [cylinderDomain, if_pos rfl] at hy
      simpa using hy
    have hback : ∀ z (_ : z ≠ t.tree.negEnd i ∧ z ≠ t.tree.posEnd i),
        ((t.tree.mainEquiv i).symm (t.tree.cylinder i (t.tree.main i) z)).1 = z :=
      fun z hz => congrArg Subtype.val ((t.tree.mainEquiv i).symm_apply_apply ⟨z, hz⟩)
    have hf := hmapc.comp_continuous (hrayc (t.tree.cylinder i (t.tree.main i) x).1)
      (fun s => by
        have hz := ((t.tree.mainEquiv i).symm ((t.tree.cylinder i (t.tree.main i) x).1, s)).2
        simp [hz.1, hz.2])
    have e1 : t.building.map i (t.tree.main i) x = t.building.map i (t.tree.main i)
        ((t.tree.mainEquiv i).symm ((t.tree.cylinder i (t.tree.main i) x).1,
          (t.tree.cylinder i (t.tree.main i) x).2)).1 := by
      rw [Prod.mk.eta, hback x hx']
    have e2 : t.building.map i (t.tree.main i) y = t.building.map i (t.tree.main i)
        ((t.tree.mainEquiv i).symm ((t.tree.cylinder i (t.tree.main i) x).1,
          (t.tree.cylinder i (t.tree.main i) y).2)).1 := by
      rw [hxy, Prod.mk.eta, hback y hy']
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine const_of_finite isPreconnected_univ hf.continuousOn
      (hΛ.value (t.tree.cylinder i (t.tree.main i) x).1) (fun u _ => ?_) (mem_univ _) (mem_univ _)
    refine ⟨t.line.line i u, ?_⟩
    change (t.building.map i (t.tree.main i)
      ((t.tree.mainEquiv i).symm ((t.tree.cylinder i (t.tree.main i) x).1, u)).1,
        (t.tree.cylinder i (t.tree.main i) x).1, t.line.line i u) ∈ Λ
    rw [← hobs (t.tree.cylinder i (t.tree.main i) x).1 u]
    exact hmemray _ _
  · have hd : ∀ x, Dom t (c, x) := fun x => by
      change x ∈ cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c
      rw [cylinderDomain, if_neg hc]
      trivial
    obtain ⟨p, hp⟩ := cylinder_bubble_const t.tree (t.tree.pieceOf c) c rfl hc
    have hmapc : Continuous (t.building.map (t.tree.pieceOf c) c) := by
      have h := (t.building.map_smooth (t.tree.pieceOf c) c rfl).continuousOn
      rw [cylinderDomain, if_neg hc, ← continuous_iff_continuousOn_univ] at h
      exact h
    have hcol : ∀ x ∈ (univ : Set RiemannSphere),
        collapse Λ (obsAt t (t.tree.pieceOf c) c x) = w := fun x _ => by
      rw [← hw x]
      exact (if_pos (hd x)).symm
    have hmc : ∀ x y, t.building.map (t.tree.pieceOf c) c x =
        t.building.map (t.tree.pieceOf c) c y := fun x y => by
      rcases subset_or_const hΛ.closed hcol with h | h
      · refine const_of_finite isPreconnected_univ hmapc.continuousOn (hΛ.value p.1)
          (fun u _ => ?_) (mem_univ x) (mem_univ y)
        refine ⟨t.line.line (t.tree.pieceOf c) p.2, ?_⟩
        have h3 := h u (mem_univ u)
        unfold obsAt at h3
        rwa [hp u] at h3
      · exact congrArg (fun z : GraphSpace M n => z.1) (h x (mem_univ x) y (mem_univ y))
    exact bubble_nonconstant t hstab c hc h2 _ (fun x => hmc x OnePoint.infty)

omit [T2Space M] [CompactSpace (GraphSpace M n)] [T2Space (GraphSpace M n)] in
theorem special_of_nodePre (T : FloerCylinderTree k) (P : FloerCurvePresentation T)
    (x : T.Preimage) (h : NodePre T x) :
    P.normal.symm x ∈ P.marked.curve.branchPoints ∨
      P.marked.curve.ν (P.normal.symm x) ∈ range P.marked.mark := by
  have hν : ∀ y, P.curve (P.marked.curve.ν (P.normal.symm y)) = T.curveMk y := fun y => by
    rw [P.commute, P.normal.apply_symm_apply]
  have hbr : ∀ y, y ≠ x → T.curveMk y = T.curveMk x →
      P.normal.symm x ∈ P.marked.curve.branchPoints := by
    intro y hne heq
    refine ⟨P.normal.symm y, fun e => hne (P.normal.symm.injective e).symm, P.curve.injective ?_⟩
    rw [hν, hν, heq]
  have hk := T.one_le
  rcases h with ⟨m, s, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · left
    obtain ⟨s', hs'⟩ := exists_ne s
    refine hbr (T.bubbleNode m s') (fun e => ?_) ?_
    · have h' : (m, s') = (m, s) := T.bubbleNode_injective e
      exact hs' (congrArg Prod.snd h')
    · rw [T.curveMk_bubbleNode m s', T.curveMk_bubbleNode m s]
  · by_cases h0 : i.val = 0
    · right
      refine ⟨0, P.curve.injective ?_⟩
      rw [hν, P.minus]
      unfold FloerCylinderTree.markPoint
      rw [dif_pos (show (0 : Fin (k+1)).val < k by simp; omega)]
      congr 2
      exact Fin.ext (by simp [h0])
    · left
      have hi := i.isLt
      have hk' : i.val - 1 < k := by omega
      have hlt : i.val - 1 + 1 < k := by omega
      refine hbr (T.posPoint ⟨i.val - 1, hk'⟩) (fun e => ?_) ?_
      · have h' := congrArg Fin.val (T.main_injective (congrArg Prod.fst e))
        change i.val - 1 = i.val at h'
        omega
      · rw [T.curveMk_posPoint_eq_negPoint ⟨i.val - 1, hk'⟩ hlt]
        congr 2
        exact Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  · by_cases hlast : i.val + 1 < k
    · left
      refine hbr (T.negPoint ⟨i.val + 1, hlast⟩) (fun e => ?_)
        (T.curveMk_posPoint_eq_negPoint i hlast).symm
      have h' := congrArg Fin.val (T.main_injective (congrArg Prod.fst e))
      change i.val + 1 = i.val at h'
      omega
    · right
      refine ⟨1, P.curve.injective ?_⟩
      rw [hν, P.plus]
      unfold FloerCylinderTree.markPoint
      rw [dif_neg (show ¬ (Fin.last k).val < k by simp)]
      congr 2
      exact Fin.ext (by have hi := i.isLt; change k - 1 = i.val; omega)

/-- Stability of the trajectory: the collapsed observation is nonconstant on every unstable
component of the presented curve. -/
theorem noConst_flat {Λ : Set (GraphSpace M n)} (hΛ : LoopLike Λ)
    (t : FloerTrajectory σ γm γp k) (hstab : Finite (FloerTrajectory.Aut t))
    (P : FloerCurvePresentation t.tree) :
    NoConst P.marked (fun x => flatCurve Λ t (P.curve x)) := by
  intro K hK hconst
  obtain ⟨z0, rfl⟩ := ConnectedComponents.surjective_coe K
  have hcomp : ∀ x : RiemannSphere,
      (ConnectedComponents.mk (P.normal.symm ((P.normal z0).1, x)) :
        ConnectedComponents P.marked.curve.N) = ConnectedComponents.mk z0 := fun x => by
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have hc : Continuous fun y : RiemannSphere => P.normal.symm ((P.normal z0).1, y) :=
      P.normal.symm.continuous.comp (Continuous.prod_mk continuous_const continuous_id)
    refine (isPreconnected_range hc).subset_connectedComponent
      (x := z0) ⟨(P.normal z0).2, ?_⟩ ⟨x, rfl⟩
    exact P.normal.symm_apply_apply z0
  have h2 : (specialOn t.tree (P.normal z0).1).ncard ≤ 2 := by
    refine le_trans (Set.ncard_le_ncard_of_injOn
      (fun x => P.normal.symm ((P.normal z0).1, x)) (fun x hx => ?_) (fun x _ y _ h => ?_)
      hK.2.1) hK.2.2
    · exact ⟨hcomp x, special_of_nodePre t.tree P _ hx⟩
    · exact congrArg Prod.snd (P.normal.symm.injective h)
  have hval : ∀ x, flatCurve Λ t
      (P.curve (P.marked.curve.ν (P.normal.symm ((P.normal z0).1, x)))) =
        flat Λ t ((P.normal z0).1, x) := fun x => by
    rw [P.commute, P.normal.apply_symm_apply]
    rfl
  refine flat_not_const hΛ t hstab (P.normal z0).1 h2
    (flat Λ t ((P.normal z0).1, (P.normal z0).2)) fun x => ?_
  exact (hval x).symm.trans ((hconst _ _ (hcomp x) (hcomp _)).trans (hval _))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

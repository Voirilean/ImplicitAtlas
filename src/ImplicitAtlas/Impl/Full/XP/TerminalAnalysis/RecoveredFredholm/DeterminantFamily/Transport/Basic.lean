import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import Mathlib.Topology.Covering
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homotopy.Path

/-!
# Path lifting and transport laws of integral determinant lines

Pardon C.13, (C.13.19)–(C.13.22).  The charts of `ChartAnalysis` exhibit the projection
`IntegralTotal → Locus` as a covering map with fibre `ℤ`.  Transport is the endpoint of the
unique lift of a path; its linearity, functoriality, homotopy invariance, agreement with a
single chart and with the straight-line comparison all follow from uniqueness of lifts.
-/

noncomputable section

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open scoped unitInterval Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]

theorem continuous_proj :
    @Continuous (IntegralTotal W Y) (Locus W Y) (integralTopology W Y) _ Sigma.fst := by
  letI := integralTopology W Y
  refine continuous_def.mpr fun V hV => ?_
  show IsOpen[integralTopology W Y] _
  unfold integralTopology
  rw [isOpen_iSup_iff]
  intro a
  rw [isOpen_iSup_iff]
  intro c
  rw [isOpen_coinduced]
  exact hV.preimage (continuous_subtype_val.comp continuous_fst)

section Covering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    {F : Type*} [TopologicalSpace F] [DiscreteTopology F]

theorem isPreconnected_Icc_unit (a b : I) : IsPreconnected (Set.Icc a b) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_subtype_val_Icc]
  exact isPreconnected_Icc

theorem continuousOn_prod_union {α β δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace δ] {f : α × β → δ} {N : Set α} {s t : Set β} (hs : IsClosed s)
    (ht : IsClosed t) (hfs : ContinuousOn f (N ×ˢ s)) (hft : ContinuousOn f (N ×ˢ t)) :
    ContinuousOn f (N ×ˢ (s ∪ t)) := by
  have aux : ∀ u : Set β, IsClosed u → ContinuousOn f (N ×ˢ u) → ∀ x : α × β, x.1 ∈ N →
      ContinuousWithinAt f (N ×ˢ u) x := by
    intro u hu hfu x hx
    by_cases h : x.2 ∈ u
    · exact hfu x ⟨hx, h⟩
    · refine continuousWithinAt_of_not_mem_closure fun hc => h ?_
      rw [closure_prod_eq, hu.closure_eq] at hc
      exact hc.2
  intro x hx
  have h1 : x.1 ∈ N := hx.1
  rw [Set.prod_union]
  exact (aux s hs hfs x h1).union (aux t ht hft x h1)

/-- On a preconnected set a lift with values over one trivializing set has constant fibre
coordinate. -/
theorem lift_in_chart (T : Trivialization F p) {S : Set I} (hS : IsPreconnected S)
    {Γ : I → E} (hΓ : ContinuousOn Γ S) {γ : I → X} (hp : ∀ s ∈ S, p (Γ s) = γ s)
    (hb : ∀ s ∈ S, γ s ∈ T.baseSet) {s₀ : I} (hs₀ : s₀ ∈ S) {s : I} (hs : s ∈ S) :
    Γ s = T.toPartialHomeomorph.symm (γ s, (T (Γ s₀)).2) := by
  have hmem : ∀ s ∈ S, Γ s ∈ T.source := fun s hs => by
    rw [T.mem_source, hp s hs]
    exact hb s hs
  have hk : ContinuousOn (fun s => (T (Γ s)).2) S :=
    continuous_snd.comp_continuousOn (T.toPartialHomeomorph.continuousOn.comp hΓ hmem)
  have e : (T (Γ s)).2 = (T (Γ s₀)).2 := hS.constant hk hs hs₀
  rw [← e, ← hp s hs]
  exact (T.symm_apply_mk_proj (hmem s hs)).symm

theorem exists_lift_path (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet)
    (γ : C(I, X)) (e : E) (he : p e = γ 0) :
    ∃ Γ : I → E, Continuous Γ ∧ (∀ s, p (Γ s) = γ s) ∧ Γ 0 = e := by
  classical
  obtain ⟨t, t0, hmono, ⟨M, hM⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x => γ ⁻¹' (T x).baseSet) (fun x => (T x).open_baseSet.preimage γ.continuous)
    (fun s _ => Set.mem_iUnion.mpr ⟨γ s, hT _⟩)
  have key : ∀ m, ∃ Γ : I → E, ContinuousOn Γ (Set.Icc 0 (t m)) ∧
      (∀ s ∈ Set.Icc 0 (t m), p (Γ s) = γ s) ∧ Γ 0 = e := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => e, continuousOn_const, fun s hs => ?_, rfl⟩
      have h : s = 0 := le_antisymm (t0 ▸ hs.2) hs.1
      rw [h]
      exact he
    | succ m ih =>
      obtain ⟨Γ, hΓ, hp, h0⟩ := ih
      obtain ⟨x, hx⟩ := hsub m
      have hle : t m ≤ t (m+1) := hmono (Nat.le_succ m)
      have h0m : (0 : I) ≤ t m := (t m).2.1
      have htm : t m ∈ Set.Icc (0 : I) (t m) := ⟨h0m, le_rfl⟩
      have hsrc : Γ (t m) ∈ (T x).source := by
        rw [(T x).mem_source, hp _ htm]
        exact hx ⟨le_rfl, hle⟩
      let k : F := (T x (Γ (t m))).2
      let Γ' : I → E := fun s =>
        if s ≤ t m then Γ s else (T x).toPartialHomeomorph.symm (γ s, k)
      have h1 : Set.EqOn Γ' Γ (Set.Icc 0 (t m)) := fun s hs => if_pos hs.2
      have h2 : Set.EqOn Γ' (fun s => (T x).toPartialHomeomorph.symm (γ s, k))
          (Set.Icc (t m) (t (m+1))) := by
        intro s hs
        by_cases h : s ≤ t m
        · have : s = t m := le_antisymm h hs.1
          subst this
          show (if _ then _ else _) = _
          rw [if_pos le_rfl]
          show _ = (T x).toPartialHomeomorph.symm (γ (t m), k)
          rw [← hp _ htm]
          exact ((T x).symm_apply_mk_proj hsrc).symm
        · exact if_neg h
      have h3 : ContinuousOn (fun s => (T x).toPartialHomeomorph.symm (γ s, k))
          (Set.Icc (t m) (t (m+1))) := by
        refine (T x).toPartialHomeomorph.continuousOn_symm.comp
          (γ.continuous.prod_mk continuous_const).continuousOn fun s hs => ?_
        rw [(T x).target_eq]
        exact ⟨hx hs, trivial⟩
      refine ⟨Γ', ?_, ?_, ?_⟩
      · have hu : Set.Icc (0 : I) (t (m+1)) = Set.Icc 0 (t m) ∪ Set.Icc (t m) (t (m+1)) :=
          (Set.Icc_union_Icc_eq_Icc h0m hle).symm
        have hA : ContinuousOn (fun z : Unit × I => Γ' z.2)
            (Set.univ ×ˢ (Set.Icc 0 (t m) ∪ Set.Icc (t m) (t (m+1)))) :=
          continuousOn_prod_union isClosed_Icc isClosed_Icc
            ((hΓ.congr h1).comp continuous_snd.continuousOn fun z hz => hz.2)
            ((h3.congr h2).comp continuous_snd.continuousOn fun z hz => hz.2)
        rw [hu]
        exact hA.comp (continuous_const.prod_mk continuous_id :
          Continuous fun s : I => ((), s)).continuousOn fun s hs => ⟨trivial, hs⟩
      · intro s hs
        by_cases h : s ≤ t m
        · rw [h1 ⟨hs.1, h⟩]
          exact hp s ⟨hs.1, h⟩
        · have hs' : s ∈ Set.Icc (t m) (t (m+1)) := ⟨(not_le.mp h).le, hs.2⟩
          rw [h2 hs']
          exact (T x).proj_symm_apply' (hx hs')
      · show (if _ then _ else _) = _
        rw [if_pos h0m]
        exact h0
  obtain ⟨Γ, hΓ, hp, h0⟩ := key M
  have huniv : Set.Icc (0 : I) (t M) = Set.univ := by
    rw [hM M le_rfl]
    exact Set.eq_univ_of_forall fun s => ⟨s.2.1, s.2.2⟩
  rw [huniv] at hΓ
  exact ⟨Γ, continuous_iff_continuousOn_univ.mpr hΓ,
    fun s => hp s (huniv ▸ Set.mem_univ s), h0⟩

/-- A family of lifts which is continuous at time zero is jointly continuous. -/
theorem continuous_lift_param {A : Type*} [TopologicalSpace A]
    (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet) (γ : C(A × I, X))
    (Γ : A × I → E) (hc : ∀ a, Continuous fun s => Γ (a, s)) (hp : ∀ z, p (Γ z) = γ z)
    (h0 : Continuous fun a => Γ (a, 0)) : Continuous Γ := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  obtain ⟨a₀, s₀⟩ := z₀
  obtain ⟨t, t0, hmono, ⟨M, hM⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x => (fun s => γ (a₀, s)) ⁻¹' (T x).baseSet)
    (fun x => (T x).open_baseSet.preimage (γ.continuous.comp (continuous_const.prod_mk
      continuous_id)))
    (fun s _ => Set.mem_iUnion.mpr ⟨γ (a₀, s), hT _⟩)
  choose x hx using hsub
  have htube : ∀ m, ∃ N : Set A, IsOpen N ∧ a₀ ∈ N ∧ ∀ a ∈ N, ∀ s ∈ Set.Icc (t m) (t (m+1)),
      γ (a, s) ∈ (T (x m)).baseSet := by
    intro m
    have hsubset : ({a₀} : Set A) ×ˢ Set.Icc (t m) (t (m+1)) ⊆ γ ⁻¹' (T (x m)).baseSet := by
      rintro ⟨a, s⟩ ⟨ha, hs⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact hx m hs
    obtain ⟨u, v, hu, _, hau, hsv, huv⟩ := generalized_tube_lemma isCompact_singleton
      isClosed_Icc.isCompact ((T (x m)).open_baseSet.preimage γ.continuous) hsubset
    exact ⟨u, hu, hau rfl, fun a ha s hs => huv ⟨ha, hsv hs⟩⟩
  choose N hN haN hbase using htube
  let U : Set A := ⋂ m ∈ Finset.range M, N m
  have hU : IsOpen U := isOpen_biInter_finset fun m _ => hN m
  have haU : a₀ ∈ U := Set.mem_iInter₂.mpr fun m _ => haN m
  have key : ∀ m ≤ M, ContinuousOn Γ (U ×ˢ Set.Icc 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine (h0.comp continuous_fst).continuousOn.congr fun z hz => ?_
      have h : z.2 = 0 := le_antisymm (t0 ▸ hz.2.2) hz.2.1
      show Γ z = Γ (z.1, 0)
      rw [← h]
    | succ m ih =>
      intro hm
      have hΓ := ih (Nat.le_of_succ_le hm)
      have hmN : ∀ a ∈ U, a ∈ N m := fun a ha =>
        Set.mem_iInter₂.mp ha m (Finset.mem_range.mpr hm)
      have hle : t m ≤ t (m+1) := hmono (Nat.le_succ m)
      have h0m : (0 : I) ≤ t m := (t m).2.1
      have hsrc : ∀ a ∈ U, Γ (a, t m) ∈ (T (x m)).source := by
        intro a ha
        rw [(T (x m)).mem_source, hp]
        exact hbase m a (hmN a ha) _ ⟨le_rfl, hle⟩
      have hstart : ContinuousOn (fun z : A × I => Γ (z.1, t m))
          (U ×ˢ Set.Icc (t m) (t (m+1))) :=
        hΓ.comp (continuous_fst.prod_mk continuous_const).continuousOn
          fun z hz => ⟨hz.1, h0m, le_rfl⟩
      have hk : ContinuousOn (fun z : A × I => ((T (x m)) (Γ (z.1, t m))).2)
          (U ×ˢ Set.Icc (t m) (t (m+1))) :=
        continuous_snd.comp_continuousOn
          ((T (x m)).toPartialHomeomorph.continuousOn.comp hstart fun z hz => hsrc _ hz.1)
      have h3 : ContinuousOn (fun z : A × I => (T (x m)).toPartialHomeomorph.symm
          (γ z, ((T (x m)) (Γ (z.1, t m))).2)) (U ×ˢ Set.Icc (t m) (t (m+1))) := by
        refine (T (x m)).toPartialHomeomorph.continuousOn_symm.comp
          (γ.continuous.continuousOn.prod hk) fun z hz => ?_
        rw [(T (x m)).target_eq]
        exact ⟨hbase m _ (hmN _ hz.1) _ hz.2, trivial⟩
      have h4 : ContinuousOn Γ (U ×ˢ Set.Icc (t m) (t (m+1))) := by
        refine h3.congr fun z hz => ?_
        obtain ⟨a, s⟩ := z
        exact lift_in_chart (T (x m)) (isPreconnected_Icc_unit _ _) (hc a).continuousOn
          (γ := fun s => γ (a, s)) (fun s _ => hp (a, s))
          (fun s hs => hbase m a (hmN a hz.1) s hs) ⟨le_rfl, hle⟩ hz.2
      rw [← Set.Icc_union_Icc_eq_Icc h0m hle]
      exact continuousOn_prod_union isClosed_Icc isClosed_Icc hΓ h4
  have h := key M le_rfl
  have huniv : Set.Icc (0 : I) (t M) = Set.univ := by
    rw [hM M le_rfl]
    exact Set.eq_univ_of_forall fun s => ⟨s.2.1, s.2.2⟩
  rw [huniv] at h
  exact h.continuousAt (prod_mem_nhds (hU.mem_nhds haU) Filter.univ_mem)

end Covering

/-! ### Charts of a bundle of rank-one lattices, abstractly

The charts of the determinant bundle are used only through the data below; keeping them as
variables stops definitional unfolding of the concrete determinant coordinates. -/

section Abstract

variable {B : Type*} [TopologicalSpace B] {V : B → Type*} [∀ x, AddCommGroup (V x)]
  [TopologicalSpace (Sigma V)]

/-- The second component of a point of the total space lying over `x`. -/
def fib (z : Sigma V) (x : B) (h : z.1 = x) : V x := h ▸ z.2

omit [TopologicalSpace B] [∀ x, AddCommGroup (V x)] [TopologicalSpace (Sigma V)] in
theorem mk_fib (z : Sigma V) (x : B) (h : z.1 = x) : (⟨x, fib z x h⟩ : Sigma V) = z := by
  subst h
  rfl

omit [TopologicalSpace B] [∀ x, AddCommGroup (V x)] [TopologicalSpace (Sigma V)] in
theorem mk_inj {x : B} {v w : V x} (h : (⟨x, v⟩ : Sigma V) = ⟨x, w⟩) : v = w :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- One chart: an open set of the base with fibre coordinates, giving an open embedding. -/
structure Chart (B : Type*) [TopologicalSpace B] (V : B → Type*) [∀ x, AddCommGroup (V x)]
    [TopologicalSpace (Sigma V)] where
  S : Set B
  isOpen : IsOpen S
  κ : ∀ x : S, V x.1 ≃ₗ[ℤ] ℤ
  emb : Topology.IsOpenEmbedding
    (fun z : S × ℤ => (⟨z.1.1, (κ z.1).symm z.2⟩ : Sigma V))

namespace Chart

variable (c : Chart B V)

def point (z : c.S × ℤ) : Sigma V := ⟨z.1.1, (c.κ z.1).symm z.2⟩

theorem point_fst (z : c.S × ℤ) : (c.point z).1 = z.1.1 := rfl

theorem point_eq (z : Sigma V) (h : z.1 ∈ c.S) : c.point (⟨z.1, h⟩, c.κ ⟨z.1, h⟩ z.2) = z := by
  show (⟨z.1, (c.κ ⟨z.1, h⟩).symm (c.κ ⟨z.1, h⟩ z.2)⟩ : Sigma V) = z
  rw [LinearEquiv.symm_apply_apply]

open Classical in
def toFun (z : Sigma V) : B × ℤ :=
  if h : z.1 ∈ c.S then (z.1, c.κ ⟨z.1, h⟩ z.2) else (z.1, 0)

open Classical in
def invFun (q : B × ℤ) : Sigma V :=
  if h : q.1 ∈ c.S then c.point (⟨q.1, h⟩, q.2) else ⟨q.1, 0⟩

theorem toFun_of {z : Sigma V} (h : z.1 ∈ c.S) : c.toFun z = (z.1, c.κ ⟨z.1, h⟩ z.2) :=
  dif_pos h

theorem invFun_of {q : B × ℤ} (h : q.1 ∈ c.S) : c.invFun q = c.point (⟨q.1, h⟩, q.2) :=
  dif_pos h

theorem toFun_point (w : c.S × ℤ) : c.toFun (c.point w) = (w.1.1, w.2) := by
  have h : (c.point w).1 ∈ c.S := w.1.2
  rw [c.toFun_of h]
  refine Prod.ext rfl ?_
  show c.κ w.1 ((c.κ w.1).symm w.2) = w.2
  exact LinearEquiv.apply_symm_apply _ _

variable (hproj : Continuous (Sigma.fst : Sigma V → B))

/-- The trivialization of the projection given by a chart. -/
def triv : Trivialization ℤ (Sigma.fst : Sigma V → B) where
  toFun := c.toFun
  invFun := c.invFun
  source := Sigma.fst ⁻¹' c.S
  target := c.S ×ˢ Set.univ
  map_source' z hz := by
    rw [c.toFun_of hz]
    exact ⟨hz, trivial⟩
  map_target' q hq := by
    rw [c.invFun_of hq.1]
    exact hq.1
  left_inv' z hz := by
    rw [c.toFun_of hz, c.invFun_of (q := (z.1, c.κ ⟨z.1, hz⟩ z.2)) hz]
    exact c.point_eq z hz
  right_inv' q hq := by
    rw [c.invFun_of hq.1, c.toFun_point]
  open_source := c.isOpen.preimage hproj
  open_target := c.isOpen.prod isOpen_univ
  continuousOn_toFun := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have key : ∀ w : c.S × ℤ, ContinuousAt c.toFun (c.point w) := by
      intro w
      have he : Topology.IsOpenEmbedding c.point := c.emb
      rw [← he.continuousAt_iff]
      have hf : c.toFun ∘ c.point = fun w : c.S × ℤ => (w.1.1, w.2) := funext c.toFun_point
      rw [hf]
      exact ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).continuousAt
    have h := key (⟨z.1, hz⟩, c.κ ⟨z.1, hz⟩ z.2)
    rwa [c.point_eq z hz] at h
  continuousOn_invFun := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    have he : Topology.IsOpenEmbedding (Prod.map (Subtype.val : c.S → B) (id : ℤ → ℤ)) :=
      c.isOpen.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
    have key : ∀ w : c.S × ℤ, ContinuousAt c.invFun (Prod.map Subtype.val id w) := by
      intro w
      rw [← he.continuousAt_iff]
      have hf : c.invFun ∘ Prod.map Subtype.val id = c.point := by
        funext w
        have h : (Prod.map (Subtype.val : c.S → B) (id : ℤ → ℤ) w).1 ∈ c.S := w.1.2
        rw [Function.comp_apply, c.invFun_of h]
        rfl
      rw [hf]
      have he' : Topology.IsOpenEmbedding c.point := c.emb
      exact he'.continuous.continuousAt
    exact key (⟨q.1, hq.1⟩, q.2)
  baseSet := c.S
  open_baseSet := c.isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun z hz := by
    show (c.toFun z).1 = z.1
    rw [c.toFun_of hz]

theorem triv_apply (z : Sigma V) : c.triv hproj z = c.toFun z := rfl

theorem triv_symm_apply (q : B × ℤ) : (c.triv hproj).toPartialHomeomorph.symm q = c.invFun q :=
  rfl

end Chart

/-- A lift of the path `p` from the point `v` of the fibre to the point `w`. -/
def ALifted {a b : B} (p : Path a b) (v : V a) (w : V b) : Prop :=
  ∃ u : I → Sigma V, Continuous u ∧ (∀ t, (u t).1 = p t) ∧ u 0 = ⟨a, v⟩ ∧ u 1 = ⟨b, w⟩

omit [∀ x, AddCommGroup (V x)] in
theorem lifted_symm {a b : B} {p : Path a b} {v : V a} {w : V b} (h : ALifted p v w) :
    ALifted p.symm w v := by
  obtain ⟨u, hu, hp, h0, h1⟩ := h
  refine ⟨fun t => u (σ t), hu.comp unitInterval.continuous_symm, fun t => hp (σ t), ?_, ?_⟩
  · simpa using h1
  · simpa using h0

omit [∀ x, AddCommGroup (V x)] in
theorem lifted_trans {a b e : B} {p : Path a b} {q : Path b e} {v : V a} {w : V b} {z : V e}
    (h : ALifted p v w) (h' : ALifted q w z) : ALifted (p.trans q) v z := by
  obtain ⟨u, hu, hp, h0, h1⟩ := h
  obtain ⟨u', hu', hp', h0', h1'⟩ := h'
  let P : Path (⟨a, v⟩ : Sigma V) ⟨b, w⟩ :=
    { toFun := u, continuous_toFun := hu, source' := h0, target' := h1 }
  let Q : Path (⟨b, w⟩ : Sigma V) ⟨e, z⟩ :=
    { toFun := u', continuous_toFun := hu', source' := h0', target' := h1' }
  refine ⟨P.trans Q, (P.trans Q).continuous, fun t => ?_, (P.trans Q).source,
    (P.trans Q).target⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hp' _

theorem lifted_chart (c : Chart B V) {a b : B} (p : Path a b) (hp : ∀ t, p t ∈ c.S)
    (ha : a ∈ c.S) (hb : b ∈ c.S) (v : V a) :
    ALifted p v ((c.κ ⟨b, hb⟩).symm (c.κ ⟨a, ha⟩ v)) := by
  let k : ℤ := c.κ ⟨a, ha⟩ v
  have he : Topology.IsOpenEmbedding c.point := c.emb
  refine ⟨fun t => c.point (⟨p t, hp t⟩, k),
    he.continuous.comp ((p.continuous.subtype_mk _).prod_mk continuous_const),
    fun _ => rfl, ?_, ?_⟩
  · have e : ∀ (x : B) (hx : x ∈ c.S), x = a → c.point (⟨x, hx⟩, k) = ⟨a, v⟩ := by
      intro x hx h
      subst h
      exact c.point_eq ⟨x, v⟩ hx
    exact e (p 0) (hp 0) p.source
  · have e : ∀ (x : B) (hx : x ∈ c.S), x = b →
        c.point (⟨x, hx⟩, k) = ⟨b, (c.κ ⟨b, hb⟩).symm k⟩ := by
      intro x hx h
      subst h
      rfl
    exact e (p 1) (hp 1) p.target

variable (A : B → Chart B V) (hA : ∀ x, x ∈ (A x).S)
  (hproj : Continuous (Sigma.fst : Sigma V → B))

include hA hproj

theorem isCovering : IsCoveringMap (Sigma.fst : Sigma V → B) :=
  IsCoveringMap.mk _ (fun _ => ℤ) (fun x => (A x).triv hproj) hA

theorem lifted_unique {a b : B} {p : Path a b} {v : V a} {w w' : V b} (h : ALifted p v w)
    (h' : ALifted p v w') : w = w' := by
  obtain ⟨u, hu, hp, h0, h1⟩ := h
  obtain ⟨u', hu', hp', h0', h1'⟩ := h'
  have e : u = u' := (isCovering A hA hproj).eq_of_comp_eq hu hu'
    (funext fun t => (hp t).trans (hp' t).symm) 0 (h0.trans h0'.symm)
  rw [e, h1'] at h1
  exact (mk_inj h1).symm

theorem exists_lifted {a b : B} (p : Path a b) (v : V a) : ∃ w, ALifted p v w := by
  obtain ⟨Γ, hΓ, hp, h0⟩ := exists_lift_path (fun x => (A x).triv hproj) hA p.toContinuousMap
    (⟨a, v⟩ : Sigma V) p.source.symm
  have h1 : (Γ 1).1 = b := (hp 1).trans p.target
  exact ⟨fib (Γ 1) b h1, Γ, hΓ, hp, h0, (mk_fib _ _ _).symm⟩

theorem lifted_add {a b : B} {p : Path a b} {v v' : V a} {w w' : V b} (h : ALifted p v w)
    (h' : ALifted p v' w') : ALifted p (v + v') (w + w') := by
  obtain ⟨u, hu, hp, h0, h1⟩ := h
  obtain ⟨u', hu', hp', h0', h1'⟩ := h'
  let s : ∀ t, V (p t) := fun t => fib (u t) (p t) (hp t) + fib (u' t) (p t) (hp' t)
  refine ⟨fun t => ⟨p t, s t⟩, ?_, fun _ => rfl, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    let c := A (p t₀)
    have hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ c.S :=
      p.continuous.continuousAt.preimage_mem_nhds (c.isOpen.mem_nhds (hA (p t₀)))
    have hsrc : ∀ (w : I → Sigma V), Continuous w → (∀ t, (w t).1 = p t) →
        ContinuousAt (fun t => (c.toFun (w t)).2) t₀ := by
      intro w hw hwp
      have h₀ : w t₀ ∈ (c.triv hproj).source := by
        show (w t₀).1 ∈ c.S
        rw [hwp]
        exact hA (p t₀)
      have hT : ContinuousAt c.toFun (w t₀) :=
        (c.triv hproj).toPartialHomeomorph.continuousAt h₀
      exact continuous_snd.continuousAt.comp (hT.comp hw.continuousAt)
    let k : I → ℤ := fun t => (c.toFun (u t)).2 + (c.toFun (u' t)).2
    have hk : ContinuousAt k t₀ := (hsrc u hu hp).add (hsrc u' hu' hp')
    have hinv : ContinuousAt (fun t => c.invFun (p t, k t)) t₀ := by
      have htgt : (p t₀, k t₀) ∈ (c.triv hproj).target := ⟨hA (p t₀), trivial⟩
      have h2 : ContinuousAt c.invFun (p t₀, k t₀) :=
        (c.triv hproj).toPartialHomeomorph.continuousAt_symm htgt
      exact ContinuousAt.comp (g := c.invFun) (f := fun t => (p t, k t)) h2
        (p.continuous.continuousAt.prod hk)
    refine hinv.congr (hmem.mono fun t ht => ?_)
    have hT : ∀ (w : I → Sigma V) (hwp : ∀ t, (w t).1 = p t),
        (c.toFun (w t)).2 = c.κ ⟨p t, ht⟩ (fib (w t) (p t) (hwp t)) := by
      intro w hwp
      have key : ∀ y : V (p t), (c.toFun ⟨p t, y⟩).2 = c.κ ⟨p t, ht⟩ y := by
        intro y
        rw [c.toFun_of (z := ⟨p t, y⟩) ht]
      rw [← key, mk_fib]
    show c.invFun (p t, k t) = ⟨p t, s t⟩
    rw [c.invFun_of (q := (p t, k t)) ht]
    show (⟨p t, (c.κ ⟨p t, ht⟩).symm (k t)⟩ : Sigma V) = ⟨p t, s t⟩
    refine congrArg (Sigma.mk (p t)) ?_
    rw [LinearEquiv.symm_apply_eq]
    show (c.toFun (u t)).2 + (c.toFun (u' t)).2 = c.κ ⟨p t, ht⟩ (s t)
    rw [hT u hp, hT u' hp', ← map_add]
  · have e : ∀ (x : B) (_ : x = a) (y y' : V x),
        (⟨x, y⟩ : Sigma V) = ⟨a, v⟩ → (⟨x, y'⟩ : Sigma V) = ⟨a, v'⟩ →
        (⟨x, y + y'⟩ : Sigma V) = ⟨a, v + v'⟩ := by
      intro x hx y y' h h'
      subst hx
      rw [mk_inj h, mk_inj h']
    exact e (p 0) p.source _ _ ((mk_fib _ _ _).trans h0) ((mk_fib _ _ _).trans h0')
  · have e : ∀ (x : B) (_ : x = b) (y y' : V x) (z z' : V b),
        (⟨x, y⟩ : Sigma V) = ⟨b, z⟩ → (⟨x, y'⟩ : Sigma V) = ⟨b, z'⟩ →
        (⟨x, y + y'⟩ : Sigma V) = ⟨b, z + z'⟩ := by
      intro x hx y y' z z' h h'
      subst hx
      rw [mk_inj h, mk_inj h']
    exact e (p 1) p.target _ _ _ _ ((mk_fib _ _ _).trans h1) ((mk_fib _ _ _).trans h1')

/-- Endpoint of the lift starting at `v`. -/
def endpoint {a b : B} (p : Path a b) (v : V a) : V b :=
  Classical.choose (exists_lifted A hA hproj p v)

theorem lifted_endpoint {a b : B} (p : Path a b) (v : V a) :
    ALifted p v (endpoint A hA hproj p v) :=
  Classical.choose_spec (exists_lifted A hA hproj p v)

theorem endpoint_add {a b : B} (p : Path a b) (v v' : V a) :
    endpoint A hA hproj p (v + v') = endpoint A hA hproj p v + endpoint A hA hproj p v' :=
  lifted_unique A hA hproj (lifted_endpoint A hA hproj p (v + v'))
    (lifted_add A hA hproj (lifted_endpoint A hA hproj p v) (lifted_endpoint A hA hproj p v'))

theorem endpoint_bijective {a b : B} (p : Path a b) :
    Function.Bijective (endpoint A hA hproj p) := by
  constructor
  · intro v v' h
    have h1 := lifted_symm (lifted_endpoint A hA hproj p v)
    have h2 := lifted_symm (lifted_endpoint A hA hproj p v')
    rw [← h] at h2
    exact lifted_unique A hA hproj h1 h2
  · intro w
    obtain ⟨v, hv⟩ := exists_lifted A hA hproj p.symm w
    have h := lifted_symm hv
    rw [Path.symm_symm] at h
    exact ⟨v, lifted_unique A hA hproj (lifted_endpoint A hA hproj p v) h⟩

/-- Integral transport along a path. -/
def transport {a b : B} (p : Path a b) : V a ≃ₗ[ℤ] V b :=
  (AddEquiv.ofBijective
    (AddMonoidHom.mk' (endpoint A hA hproj p) (endpoint_add A hA hproj p))
    (endpoint_bijective A hA hproj p)).toIntLinearEquiv

theorem lifted_transport {a b : B} (p : Path a b) (v : V a) :
    ALifted p v (transport A hA hproj p v) :=
  lifted_endpoint A hA hproj p v

theorem lifted_homotopic {a b : B} {p q : Path a b} (hpq : p.Homotopic q) {v : V a} {w : V b}
    (h : ALifted p v w) : ALifted q v w := by
  have cov := isCovering A hA hproj
  obtain ⟨H⟩ := hpq
  have hsrc : ∀ s : I, H (s, 0) = a := fun s => (H.eq_fst s (Or.inl rfl)).trans p.source
  have htgt : ∀ s : I, H (s, 1) = b := fun s => (H.eq_fst s (Or.inr rfl)).trans p.target
  have hlift : ∀ s : I, ∃ Γ : I → Sigma V,
      Continuous Γ ∧ (∀ t, (Γ t).1 = H (s, t)) ∧ Γ 0 = ⟨a, v⟩ := by
    intro s
    exact exists_lift_path (fun x => (A x).triv hproj) hA
      ⟨fun t => H (s, t), H.continuous.comp (continuous_const.prod_mk continuous_id)⟩
      (⟨a, v⟩ : Sigma V) (hsrc s).symm
  choose Γ hΓ hp h0 using hlift
  have hjoint : Continuous (fun z : I × I => Γ z.1 z.2) :=
    continuous_lift_param (fun x => (A x).triv hproj) hA ⟨fun z => H z, H.continuous⟩ _
      hΓ (fun z => hp z.1 z.2) (by simp only [h0]; exact continuous_const)
  have hend : (fun s => Γ s 1) = fun _ => Γ 0 1 :=
    cov.eq_of_comp_eq (hjoint.comp (continuous_id.prod_mk continuous_const)) continuous_const
      (funext fun s => ((hp s 1).trans (htgt s)).trans ((hp 0 1).trans (htgt 0)).symm) 0 rfl
  obtain ⟨u, hu, hup, hu0, hu1⟩ := h
  have hU : u = Γ 0 := cov.eq_of_comp_eq hu (hΓ 0)
    (funext fun t => (hup t).trans ((H.apply_zero t).symm.trans (hp 0 t).symm)) 0
    (hu0.trans (h0 0).symm)
  refine ⟨Γ 1, hΓ 1, fun t => (hp 1 t).trans (H.apply_one t), h0 1, ?_⟩
  rw [congrFun hend 1, ← hU]
  exact hu1

end Abstract

section Charts

variable (hc : ChartAnalysis)

include hc

theorem centre_nonempty (a : Locus W Y) : Nonempty (Centre a.val) := (hc W Y).1 a

theorem isOpen_patch {a : Locus W Y} (c : Centre a.val) : IsOpen c.patch := by
  letI := realTopology W Y
  letI := integralTopology W Y
  exact ((hc W Y).2.1 a c).2.1

theorem isOpenEmbedding_point {a : Locus W Y} (c : Centre a.val) :
    letI := integralTopology W Y
    Topology.IsOpenEmbedding c.integralPoint := by
  letI := realTopology W Y
  letI := integralTopology W Y
  exact ((hc W Y).2.1 a c).2.2.2.1

theorem parity_patch {a : Locus W Y} (c : Centre a.val) (z : c.patch) :
    determinantParity z.val.val = determinantParity a.val := by
  letI := realTopology W Y
  letI := integralTopology W Y
  exact ((hc W Y).2.1 a c).2.2.2.2.1 z

/-- The abstract chart of a centre. -/
def chartOf {a : Locus W Y} (c : Centre a.val) :
    letI := integralTopology W Y
    Chart (Locus W Y) (fun D => fredholmOrientation D.val) :=
  letI := integralTopology W Y
  { S := c.patch
    isOpen := isOpen_patch hc c
    κ := fun x => c.integer x.property x.val.property
    emb := isOpenEmbedding_point hc c }

def atlas (x : Locus W Y) :
    letI := integralTopology W Y
    Chart (Locus W Y) (fun D => fredholmOrientation D.val) :=
  chartOf hc (Classical.choice (centre_nonempty hc x))

theorem mem_atlas (x : Locus W Y) :
    letI := integralTopology W Y
    x ∈ (atlas hc x).S :=
  (Classical.choice (centre_nonempty hc x)).mem

theorem parity_eq_of_path {a b : Locus W Y} (p : Path a b) :
    determinantParity a.val = determinantParity b.val := by
  have h : IsLocallyConstant (fun x : Locus W Y => determinantParity x.val) := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
    obtain ⟨c⟩ := centre_nonempty hc x
    exact ⟨c.patch, isOpen_patch hc c, c.mem, fun y hy => parity_patch hc c ⟨y, hy⟩⟩
  have := (h.comp_continuous p.continuous).apply_eq_of_preconnectedSpace 0 1
  simpa only [Function.comp_apply, p.source, p.target] using this

end Charts

/-- The straight-line comparison of a compactly varying path is a homotopy inside the
Fredholm locus. -/
theorem homotopic_straight (g : CompactAnalysis) {a b : Locus W Y} (p : Path a b)
    (k : IsCompactOperator (b.val - a.val))
    (hp : ∀ t, IsCompactOperator ((p t).val - a.val)) :
    p.Homotopic (straightPath g a b k) := by
  have hcpt : ∀ t : I, IsCompactOperator (straight a.val b.val t - (p t).val) := by
    intro t
    have e : straight a.val b.val t - (p t).val =
        -((p t).val - a.val) + t.val • (b.val - a.val) := by
      simp only [straight]
      abel
    rw [e]
    exact (hp t).neg.add (k.smul t.val)
  have hcont : Continuous (fun z : I × I =>
      straight (p z.2).val (straight a.val b.val z.2) z.1) := by
    have h1 : Continuous (fun z : I × I => (p z.2).val) :=
      continuous_subtype_val.comp (p.continuous.comp continuous_snd)
    have h2 : Continuous (fun z : I × I => straight a.val b.val z.2) :=
      (straight_continuous _ _).comp continuous_snd
    exact h1.add ((continuous_subtype_val.comp continuous_fst).smul (h2.sub h1))
  refine ⟨{
    toFun := fun z => ⟨straight (p z.2).val (straight a.val b.val z.2) z.1,
      g (p z.2).val (straight a.val b.val z.2) (p z.2).property (hcpt z.2) z.1⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (straight_zero _ _)
    map_one_left := fun t => Subtype.ext (straight_one _ _)
    prop' := ?_ }⟩
  intro s t ht
  apply Subtype.ext
  show straight (p t).val (straight a.val b.val t) s = (p t).val
  have e : straight a.val b.val t = (p t).val := by
    rcases ht with rfl | ht
    · rw [p.source, straight_zero]
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      rw [p.target, straight_one]
  rw [e]
  simp only [straight, sub_self, smul_zero, add_zero]

/-- Path lifting and the transport laws of integral determinant lines. -/
theorem transportAnalysis :
    ChartAnalysis → ∀ g : CompactAnalysis, ∃ h : PathLifting, TransportLaws h g := by
  intro hc g
  have main : ∀ {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
      {a b : Locus W Y} (p : Path a b),
      ∃ T : fredholmOrientation a.val ≃ₗ[ℤ] fredholmOrientation b.val,
        Carries p T ∧ ∀ v, Lifted p v (T v) := by
    intro W Y _ _ _ _ _ _ a b p
    letI := integralTopology W Y
    let T := transport (atlas hc) (mem_atlas hc) (continuous_proj (W := W) (Y := Y)) p
    have hT : ∀ v, Lifted p v (T v) := fun v =>
      lifted_transport (atlas hc) (mem_atlas hc) continuous_proj p v
    refine ⟨T, fun v w => ?_, hT⟩
    constructor
    · intro hw
      exact lifted_unique (atlas hc) (mem_atlas hc) continuous_proj (hT v) hw
    · rintro rfl
      exact hT v
  have h : PathLifting := by
    intro W Y _ _ _ _ _ _ a b p
    letI := integralTopology W Y
    obtain ⟨T, hT, hL⟩ := main p
    refine ⟨⟨T, hT⟩, parity_eq_of_path hc p, fun v => ?_⟩
    obtain ⟨u, hu, hp, h0, _⟩ := hL v
    refine ⟨u, ⟨hu, hp, h0⟩, ?_⟩
    rintro u' ⟨hu', hp', h0'⟩
    exact (isCovering (atlas hc) (mem_atlas hc) continuous_proj).eq_of_comp_eq hu' hu
      (funext fun t => (hp' t).trans (hp t).symm) 0 (h0'.trans h0.symm)
  refine ⟨h, ?_⟩
  intro W Y _ _ _ _ _ _ a b p
  letI := integralTopology W Y
  have hspec : ∀ {x y : Locus W Y} (r : Path x y) (v : fredholmOrientation x.val),
      Lifted r v (pathTransport h r v) :=
    fun r v => (pathTransport_spec h r v _).mpr rfl
  have huniq : ∀ {x y : Locus W Y} (r : Path x y)
      (T : fredholmOrientation x.val ≃ₗ[ℤ] fredholmOrientation y.val),
      (∀ v, Lifted r v (T v)) → pathTransport h r = T := by
    intro x y r T hT
    apply LinearEquiv.ext
    intro v
    exact (pathTransport_spec h r v _).mp (hT v)
  have hhom : ∀ q : Path a b, p.Homotopic q → pathTransport h p = pathTransport h q := by
    intro q hpq
    exact huniq p _ fun v =>
      lifted_homotopic (atlas hc) (mem_atlas hc) continuous_proj hpq.symm (hspec q v)
  refine ⟨?_, hhom, ?_, ?_⟩
  · intro e q
    refine huniq (p.trans q) _ fun v => ?_
    exact lifted_trans (hspec p v) (hspec q _)
  · intro z c hp ha hb
    refine huniq p _ fun v => ?_
    exact lifted_chart (chartOf hc c) p hp ha hb v
  · intro k hp
    exact hhom _ (homotopic_straight g p k hp)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport

end

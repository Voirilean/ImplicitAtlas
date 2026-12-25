import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

/-!
# Gluing complex manifolds along partial biholomorphisms

A complex manifold `W` and complex manifolds `V j`, all modelled on `F`, are glued along partial
biholomorphisms `φ j : W ⇢ V j` with pairwise disjoint sources and closed graphs.  The quotient
of `W ⊕ Σ j, V j` by `w ∼ φ j w` is a Hausdorff complex manifold in which `W` and every `V j`
are open submanifolds (Deligne–Mumford 1969 §1; plumbing in Gupta, arXiv:1311.4933 §2;
Arbarello–Cornalba–Griffiths, Ch. XI).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

/-! ## Open embeddings as partial homeomorphisms -/

/-- An open embedding with nonempty source, as a partial homeomorphism with source `univ`. -/
def plumbGlueEmb {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    (f : X → Y) (hc : Continuous f) (hi : Function.Injective f) (ho : IsOpenMap f) :
    PartialHomeomorph X Y where
  toFun := f
  invFun := Function.invFun f
  source := univ
  target := range f
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' x _ := Function.leftInverse_invFun hi x
  right_inv' _ hy := Function.invFun_eq hy
  open_source := isOpen_univ
  open_target := ho.isOpen_range
  continuousOn_toFun := hc.continuousOn
  continuousOn_invFun := by
    refine (continuousOn_open_iff ho.isOpen_range).2 fun U hU => ?_
    have h : range f ∩ Function.invFun f ⁻¹' U = f '' U := by
      ext y
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        rw [mem_preimage, Function.leftInverse_invFun hi x] at hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_range_self x, by rwa [mem_preimage, Function.leftInverse_invFun hi x]⟩
    rw [h]
    exact ho U hU

/-! ## Transition maps and smoothness of the two kinds of pieces -/

/-- The transition between the charts `p.symm ≫ chart` and `p'.symm ≫ chart` is analytic as soon
as `p'⁻¹ ∘ p` agrees with an analytic map `ψ` wherever it is defined. -/
theorem plumbGlue_transition {F P P' T : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℂ, F) ω P]
    [TopologicalSpace P'] [ChartedSpace F P'] [IsManifold 𝓘(ℂ, F) ω P'] [TopologicalSpace T]
    (p : PartialHomeomorph P T) (p' : PartialHomeomorph P' T) (ψ : P → P') (s : Set P)
    (hψ : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω ψ s)
    (h : ∀ x ∈ p.source, p x ∈ p'.target → x ∈ s ∧ p'.symm (p x) = ψ x) (x : P) (x' : P') :
    ContDiffOn ℂ ω ((p.symm.trans (chartAt F x)).symm.trans (p'.symm.trans (chartAt F x')))
      ((p.symm.trans (chartAt F x)).symm.trans (p'.symm.trans (chartAt F x'))).source := by
  have key : ∀ z ∈ ((p.symm.trans (chartAt F x)).symm.trans
        (p'.symm.trans (chartAt F x'))).source,
      z ∈ (chartAt F x).target ∧ (chartAt F x).symm z ∈ s ∧
        p'.symm (p ((chartAt F x).symm z)) = ψ ((chartAt F x).symm z) ∧
        ψ ((chartAt F x).symm z) ∈ (chartAt F x').source := by
    intro z hz
    rw [PartialHomeomorph.trans_source] at hz
    obtain ⟨h1, h2⟩ := hz
    rw [mem_preimage, PartialHomeomorph.trans_source] at h2
    obtain ⟨h2, h3⟩ := h2
    rw [PartialHomeomorph.symm_source, PartialHomeomorph.trans_target] at h1
    obtain ⟨hzc, hzp⟩ := h1
    rw [mem_preimage, PartialHomeomorph.symm_target] at hzp
    change p ((chartAt F x).symm z) ∈ p'.target at h2
    change p'.symm (p ((chartAt F x).symm z)) ∈ (chartAt F x').source at h3
    obtain ⟨hs, he⟩ := h _ hzp h2
    rw [he] at h3
    exact ⟨hzc, hs, he, h3⟩
  have hc : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (chartAt F x).symm
      ((p.symm.trans (chartAt F x)).symm.trans (p'.symm.trans (chartAt F x'))).source :=
    (contMDiffOn_chart_symm (x := x)).mono fun z hz => (key z hz).1
  have hf : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω
      (chartAt F x' ∘ ψ ∘ (chartAt F x).symm)
      ((p.symm.trans (chartAt F x)).symm.trans (p'.symm.trans (chartAt F x'))).source :=
    (contMDiffOn_chart (x := x')).comp (hψ.comp hc fun z hz => (key z hz).2.1)
      fun z hz => (key z hz).2.2.2
  refine (contMDiffOn_iff_contDiffOn.1 hf).congr fun z hz => ?_
  change chartAt F x' (p'.symm (p ((chartAt F x).symm z))) =
    chartAt F x' (ψ ((chartAt F x).symm z))
  rw [(key z hz).2.2.1]

/-- A globally defined open embedding through which charts of the target are built is analytic
together with its inverse. -/
theorem plumbGlue_embedding {F P T : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℂ, F) ω P]
    [TopologicalSpace T] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ω T]
    (p : PartialHomeomorph P T) (hp : p.source = univ)
    (hat : ∀ x : P, p.symm.trans (chartAt F x) ∈ atlas F T) :
    ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω p p.source ∧
      ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω p.symm p.target := by
  have hmem : ∀ x : P, p.symm.trans (chartAt F x) ∈
      (contDiffGroupoid ω 𝓘(ℂ, F)).maximalAtlas T := fun x =>
    (contDiffGroupoid ω 𝓘(ℂ, F)).subset_maximalAtlas (hat x)
  constructor
  · intro x _
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hxs : x ∈ p.source := hp ▸ mem_univ x
    have hxe : p x ∈ (p.symm.trans (chartAt F x)).source := by
      rw [PartialHomeomorph.trans_source]
      refine ⟨p.map_source hxs, ?_⟩
      rw [mem_preimage, p.left_inv hxs]
      exact mem_chart_source F x
    have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ω (p.symm.trans (chartAt F x)).symm
        (chartAt F x x) := by
      refine (contMDiffOn_symm_of_mem_maximalAtlas (hmem x)).contMDiffAt
        ((p.symm.trans (chartAt F x)).open_target.mem_nhds ?_)
      have h : (p.symm.trans (chartAt F x)) (p x) = chartAt F x x := by
        change chartAt F x (p.symm (p x)) = chartAt F x x
        rw [p.left_inv hxs]
      exact h ▸ (p.symm.trans (chartAt F x)).map_source hxe
    have h2 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ω (chartAt F x) x :=
      (contMDiffOn_chart (x := x)).contMDiffAt
        ((chartAt F x).open_source.mem_nhds (mem_chart_source F x))
    refine (h1.comp x h2).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt F x).open_source.mem_nhds (mem_chart_source F x)] with y hy
    change p y = p ((chartAt F x).symm (chartAt F x y))
    rw [(chartAt F x).left_inv hy]
  · intro t ht
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hte : t ∈ (p.symm.trans (chartAt F (p.symm t))).source := by
      rw [PartialHomeomorph.trans_source]
      exact ⟨ht, mem_chart_source F (p.symm t)⟩
    have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ω (p.symm.trans (chartAt F (p.symm t))) t :=
      (contMDiffOn_of_mem_maximalAtlas (hmem (p.symm t))).contMDiffAt
        ((p.symm.trans (chartAt F (p.symm t))).open_source.mem_nhds hte)
    have h2 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ω (chartAt F (p.symm t)).symm
        ((p.symm.trans (chartAt F (p.symm t))) t) :=
      (contMDiffOn_chart_symm (x := p.symm t)).contMDiffAt
        ((chartAt F (p.symm t)).open_target.mem_nhds
          ((chartAt F (p.symm t)).map_source (mem_chart_source F (p.symm t))))
    refine (h2.comp t h1).congr_of_eventuallyEq ?_
    filter_upwards [(p.symm.trans (chartAt F (p.symm t))).open_source.mem_nhds hte] with y hy
    rw [PartialHomeomorph.trans_source] at hy
    change p.symm y = (chartAt F (p.symm t)).symm (chartAt F (p.symm t) (p.symm y))
    rw [(chartAt F (p.symm t)).left_inv hy.2]

/-! ## The plumbing quotient -/

/-- The plumbing relation `w ∼ φ j w` on `W ⊕ Σ j, V j`. -/
def plumbGlueRel {W J : Type} {V : J → Type} [TopologicalSpace W] [∀ j, TopologicalSpace (V j)]
    (φ : ∀ j, PartialHomeomorph W (V j)) : W ⊕ (Σ j, V j) → W ⊕ (Σ j, V j) → Prop
  | .inl w, .inl w' => w = w'
  | .inr q, .inr q' => q = q'
  | .inl w, .inr q => w ∈ (φ q.1).source ∧ φ q.1 w = q.2
  | .inr q, .inl w => w ∈ (φ q.1).source ∧ φ q.1 w = q.2

/-- With disjoint sources the plumbing relation is an equivalence relation. -/
def plumbGlueSetoid {W J : Type} {V : J → Type} [TopologicalSpace W]
    [∀ j, TopologicalSpace (V j)] (φ : ∀ j, PartialHomeomorph W (V j))
    (hd : Pairwise (fun j k => Disjoint (φ j).source (φ k).source)) :
    Setoid (W ⊕ (Σ j, V j)) where
  r := plumbGlueRel φ
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (w | q) <;> exact rfl
    · intro x y h
      rcases x with w | q <;> rcases y with w' | q'
      · exact Eq.symm h
      · exact h
      · exact h
      · exact Eq.symm h
    · intro x y z h h'
      rcases x with w | q <;> rcases y with w' | q' <;> rcases z with w'' | q''
      · exact Eq.trans h h'
      · have e : w = w' := h
        subst e
        exact h'
      · exact (φ q'.1).injOn h.1 h'.1 (h.2.trans h'.2.symm)
      · have e : q' = q'' := h'
        subst e
        exact h
      · have e : w' = w'' := h'
        subst e
        exact h
      · obtain ⟨j, v⟩ := q
        obtain ⟨k, v'⟩ := q''
        have hj : j = k := by
          by_contra hne
          exact Set.disjoint_left.1 (hd hne) h.1 h'.1
        subst hj
        exact congrArg (Sigma.mk j) (h.2.symm.trans h'.2)
      · have e : q = q' := h
        subst e
        exact h'
      · exact Eq.trans h h'

set_option maxHeartbeats 1600000 in
/-- Gluing a complex manifold `W` to complex manifolds `V j` along partial biholomorphisms with
disjoint sources and closed graphs gives a Hausdorff complex manifold containing them as open
submanifolds. -/
theorem plumbingGlue (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ω W]
    [Nonempty W]
    (J : Type) [Finite J] (V : J → Type) [∀ j, TopologicalSpace (V j)] [∀ j, T2Space (V j)]
    [∀ j, ChartedSpace F (V j)] [∀ j, IsManifold 𝓘(ℂ, F) ω (V j)] [∀ j, Nonempty (V j)]
    (φ : ∀ j, PartialHomeomorph W (V j))
    (hφ : ∀ j, ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (φ j) (φ j).source)
    (hφ' : ∀ j, ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (φ j).symm (φ j).target)
    (hd : Pairwise (fun j k => Disjoint (φ j).source (φ k).source))
    (hcl : ∀ j, IsClosed {q : W × V j | q.1 ∈ (φ j).source ∧ φ j q.1 = q.2}) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : ChartedSpace F T)
      (_ : IsManifold 𝓘(ℂ, F) ω T) (a : PartialHomeomorph W T)
      (b : ∀ j, PartialHomeomorph (V j) T),
      a.source = univ ∧ (∀ j, (b j).source = univ) ∧
      ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω a a.source ∧
      ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω a.symm a.target ∧
      (∀ j, ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (b j) (b j).source ∧
        ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (b j).symm (b j).target) ∧
      (∀ w j v, a w = b j v ↔ w ∈ (φ j).source ∧ φ j w = v) ∧
      Pairwise (fun j k => Disjoint (b j).target (b k).target) ∧
      a.target ∪ (⋃ j, (b j).target) = univ := by
  let s := plumbGlueSetoid φ hd
  let a0 : W → Quotient s := fun w => Quotient.mk s (Sum.inl w)
  let b0 : ∀ j, V j → Quotient s := fun j v => Quotient.mk s (Sum.inr ⟨j, v⟩)
  have hopen : ∀ S : Set (Quotient s),
      IsOpen (a0 ⁻¹' S) → (∀ j, IsOpen (b0 j ⁻¹' S)) → IsOpen S := by
    intro S h1 h2
    change IsOpen (Quotient.mk s ⁻¹' S)
    rw [isOpen_sum_iff]
    exact ⟨h1, isOpen_sigma_iff.2 h2⟩
  have hab : ∀ w j v, a0 w = b0 j v ↔ w ∈ (φ j).source ∧ φ j w = v := fun w j v =>
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := s) h⟩
  have ha_inj : Function.Injective a0 := fun w w' h => Quotient.exact h
  have hb_inj : ∀ j, Function.Injective (b0 j) := fun j v v' h => by
    have e : (⟨j, v⟩ : Σ j, V j) = ⟨j, v'⟩ := Quotient.exact h
    exact eq_of_heq (Sigma.mk.inj_iff.1 e).2
  have hbb : ∀ j k v v', b0 j v = b0 k v' → j = k := fun j k v v' h => by
    have e : (⟨j, v⟩ : Σ j, V j) = ⟨k, v'⟩ := Quotient.exact h
    exact congrArg Sigma.fst e
  have ha_cont : Continuous a0 := continuous_quotient_mk'.comp continuous_inl
  have hb_cont : ∀ j, Continuous (b0 j) := fun j =>
    continuous_quotient_mk'.comp (continuous_inr.comp continuous_sigmaMk)
  have ha_open : IsOpenMap a0 := by
    intro U hU
    refine hopen _ ?_ fun j => ?_
    · rw [ha_inj.preimage_image]
      exact hU
    · have h : b0 j ⁻¹' (a0 '' U) = φ j '' ((φ j).source ∩ U) := by
        ext v
        constructor
        · rintro ⟨u, hu, e⟩
          have h := (hab u j v).1 e
          exact ⟨u, ⟨h.1, hu⟩, h.2⟩
        · rintro ⟨u, ⟨hus, hu⟩, rfl⟩
          exact ⟨u, hu, (hab u j _).2 ⟨hus, rfl⟩⟩
      rw [h]
      exact (φ j).isOpen_image_source_inter hU
  have hb_open : ∀ j, IsOpenMap (b0 j) := by
    intro j U hU
    refine hopen _ ?_ fun k => ?_
    · have h : a0 ⁻¹' (b0 j '' U) = (φ j).source ∩ φ j ⁻¹' U := by
        ext w
        constructor
        · rintro ⟨v, hv, e⟩
          have h := (hab w j v).1 e.symm
          refine ⟨h.1, ?_⟩
          rw [mem_preimage, h.2]
          exact hv
        · rintro ⟨hw, hv⟩
          exact ⟨φ j w, hv, ((hab w j _).2 ⟨hw, rfl⟩).symm⟩
      rw [h]
      exact (φ j).isOpen_inter_preimage hU
    · by_cases hk : k = j
      · subst hk
        rw [(hb_inj k).preimage_image]
        exact hU
      · have h : b0 k ⁻¹' (b0 j '' U) = ∅ := by
          refine eq_empty_of_forall_not_mem fun v hv => ?_
          obtain ⟨u, _, e⟩ := hv
          exact hk (hbb _ _ _ _ e).symm
        rw [h]
        exact isOpen_empty
  let a : PartialHomeomorph W (Quotient s) := plumbGlueEmb a0 ha_cont ha_inj ha_open
  let b : ∀ j, PartialHomeomorph (V j) (Quotient s) := fun j =>
    plumbGlueEmb (b0 j) (hb_cont j) (hb_inj j) (hb_open j)
  have ha_left : ∀ w, a.symm (a0 w) = w := fun w => a.left_inv (mem_univ w)
  have hb_left : ∀ j v, (b j).symm (b0 j v) = v := fun j v => (b j).left_inv (mem_univ v)
  have hT2 : T2Space (Quotient s) := by
    have himg : ∀ (w : W) (j : J) (v : V j), a0 w ≠ b0 j v →
        ∃ U U' : Set (Quotient s), IsOpen U ∧ IsOpen U' ∧ a0 w ∈ U ∧ b0 j v ∈ U' ∧
          Disjoint U U' := by
      intro w j v hne
      have hwv : (w, v) ∈ {q : W × V j | q.1 ∈ (φ j).source ∧ φ j q.1 = q.2}ᶜ := fun h =>
        hne ((hab w j v).2 h)
      obtain ⟨U, U', hU, hU', hwU, hvU', hsub⟩ :=
        isOpen_prod_iff.1 (hcl j).isOpen_compl w v hwv
      refine ⟨a0 '' U, b0 j '' U', ha_open U hU, hb_open j U' hU', mem_image_of_mem _ hwU,
        mem_image_of_mem _ hvU', Set.disjoint_left.2 ?_⟩
      rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', e⟩
      exact hsub (mk_mem_prod hu hu') ((hab u j u').1 e.symm)
    refine ⟨fun t t' hne => ?_⟩
    induction t using Quotient.inductionOn with
    | h z =>
      induction t' using Quotient.inductionOn with
      | h z' =>
        rcases z with w | ⟨j, v⟩ <;> rcases z' with w' | ⟨k, v'⟩
        · change a0 w ≠ a0 w' at hne
          obtain ⟨U, U', hU, hU', h1, h2, hdis⟩ := t2_separation (fun e => hne (congrArg a0 e))
          exact ⟨a0 '' U, a0 '' U', ha_open U hU, ha_open U' hU', mem_image_of_mem _ h1,
            mem_image_of_mem _ h2, (disjoint_image_iff ha_inj).2 hdis⟩
        · exact himg w k v' hne
        · obtain ⟨U, U', hU, hU', h1, h2, hdis⟩ := himg w' j v (Ne.symm hne)
          exact ⟨U', U, hU', hU, h2, h1, hdis.symm⟩
        · by_cases hjk : j = k
          · subst hjk
            change b0 j v ≠ b0 j v' at hne
            obtain ⟨U, U', hU, hU', h1, h2, hdis⟩ :=
              t2_separation (fun e => hne (congrArg (b0 j) e))
            exact ⟨b0 j '' U, b0 j '' U', hb_open j U hU, hb_open j U' hU',
              mem_image_of_mem _ h1, mem_image_of_mem _ h2,
              (disjoint_image_iff (hb_inj j)).2 hdis⟩
          · refine ⟨range (b0 j), range (b0 k), (hb_open j).isOpen_range,
              (hb_open k).isOpen_range, mem_range_self v, mem_range_self v',
              Set.disjoint_left.2 ?_⟩
            rintro _ ⟨u, rfl⟩ ⟨u', e⟩
            exact hjk (hbb _ _ _ _ e).symm
  let chart : W ⊕ (Σ j, V j) → PartialHomeomorph (Quotient s) F :=
    Sum.elim (fun w => a.symm.trans (chartAt F w)) fun q => (b q.1).symm.trans (chartAt F q.2)
  have hsrc : ∀ z, Quotient.mk s z ∈ (chart z).source := by
    rintro (w | ⟨j, v⟩)
    · change a0 w ∈ (a.symm.trans (chartAt F w)).source
      rw [PartialHomeomorph.trans_source]
      refine ⟨mem_range_self w, ?_⟩
      rw [mem_preimage, ha_left]
      exact mem_chart_source F w
    · change b0 j v ∈ ((b j).symm.trans (chartAt F v)).source
      rw [PartialHomeomorph.trans_source]
      refine ⟨mem_range_self v, ?_⟩
      rw [mem_preimage, hb_left]
      exact mem_chart_source F v
  letI hCS : ChartedSpace F (Quotient s) :=
    { atlas := range chart
      chartAt := fun t => chart (Quotient.out t)
      mem_chart_source := fun t => by
        have h := hsrc (Quotient.out t)
        rwa [Quotient.out_eq] at h
      chart_mem_atlas := fun t => mem_range_self _ }
  have hM : IsManifold 𝓘(ℂ, F) ω (Quotient s) := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
      Set.range_id, Set.inter_univ, Function.id_comp, Function.comp_id]
    rcases z with w | ⟨j, v⟩ <;> rcases z' with w' | ⟨k, v'⟩
    · exact plumbGlue_transition a a id univ contMDiffOn_id
        (fun x _ _ => ⟨mem_univ x, ha_left x⟩) w w'
    · refine plumbGlue_transition a (b k) (φ k) (φ k).source (hφ k) (fun x _ hx => ?_) w v'
      obtain ⟨u, hu⟩ := hx
      change b0 k u = a0 x at hu
      have h := (hab x k u).1 hu.symm
      refine ⟨h.1, ?_⟩
      change (b k).symm (a0 x) = φ k x
      rw [← hu, hb_left, h.2]
    · refine plumbGlue_transition (b j) a (φ j).symm (φ j).target (hφ' j)
        (fun y _ hy => ?_) v w'
      obtain ⟨x, hx⟩ := hy
      change a0 x = b0 j y at hx
      have h := (hab x j y).1 hx
      refine ⟨h.2 ▸ (φ j).map_source h.1, ?_⟩
      change a.symm (b0 j y) = (φ j).symm y
      rw [← hx, ha_left, ← h.2, (φ j).left_inv h.1]
    · by_cases hjk : j = k
      · subst hjk
        exact plumbGlue_transition (b j) (b j) id univ contMDiffOn_id
          (fun x _ _ => ⟨mem_univ x, hb_left j x⟩) v v'
      · refine plumbGlue_transition (b j) (b k) (fun _ => v') ∅ contMDiffOn_const
          (fun y _ hy => ?_) v v'
        obtain ⟨u, hu⟩ := hy
        change b0 k u = b0 j y at hu
        exact absurd (hbb _ _ _ _ hu).symm hjk
  have hA := plumbGlue_embedding (F := F) a rfl fun w =>
    (mem_range_self (Sum.inl w) : chart (Sum.inl w) ∈ range chart)
  have hB := fun j => plumbGlue_embedding (F := F) (b j) rfl fun v =>
    (mem_range_self (Sum.inr ⟨j, v⟩ : W ⊕ (Σ j, V j)) :
      chart (Sum.inr ⟨j, v⟩) ∈ range chart)
  refine ⟨Quotient s, inferInstance, hT2, hCS, hM, a, b, rfl, fun j => rfl, hA.1, hA.2, hB,
    hab, fun j k hjk => ?_, ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨v', e⟩
    exact hjk (hbb _ _ _ _ e).symm
  · refine eq_univ_of_forall fun t => ?_
    induction t using Quotient.inductionOn with
    | h z =>
      rcases z with w | ⟨j, v⟩
      · exact Or.inl ⟨w, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨j, v, rfl⟩)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

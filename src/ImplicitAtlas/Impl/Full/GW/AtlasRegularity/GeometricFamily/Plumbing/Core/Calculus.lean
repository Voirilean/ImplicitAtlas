import Mathlib

/-! Compactness lemmas for assembling relative trivialisations. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Uniform injectivity near a compact subset follows by separating pairs
away from the diagonal, and using local injectivity on the diagonal. -/
theorem compact_inj [T2Space Y] {f : X → Y} {K : Set X} (hk : IsCompact K)
    (hi : InjOn f K) (hc : ∀ x ∈ K, ContinuousAt f x)
    (hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let G : Set (X × X) := {p | f p.1 = f p.2 → p.1 = p.2}
  have hs : K ×ˢ K ⊆ interior G := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ K at hx
    change y ∈ K at hy
    apply mem_interior_iff_mem_nhds.mpr
    by_cases h : f x = f y
    · obtain rfl := hi hx hy h
      obtain ⟨U,hu,hinj⟩ := hl x hx
      exact mem_of_superset (prod_mem_nhds hu hu) fun _ ht => hinj ht.1 ht.2
    · have h₁ : ContinuousAt (fun p : X × X => f p.1) (x,y) :=
        (hc x hx).comp continuousAt_fst
      have h₂ : ContinuousAt (fun p : X × X => f p.2) (x,y) :=
        (hc y hy).comp continuousAt_snd
      obtain ⟨A,B,ho,ho',ha,hb,hd⟩ := t2_separation h
      filter_upwards [h₁.preimage_mem_nhds (ho.mem_nhds ha),
        h₂.preimage_mem_nhds (ho'.mem_nhds hb)] with p hp hq
      intro he
      exact False.elim (Set.disjoint_left.mp hd (show f p.1 ∈ A from hp) (by rw [he]; exact hq))
  obtain ⟨U,V,hu,hv,hku,hkv,h⟩ := generalized_tube_lemma hk hk isOpen_interior hs
  exact ⟨U ∩ V,hu.inter hv,subset_inter hku hkv,
    fun x hx y hy => show f x = f y → x = y from
      (show (x,y) ∈ G from interior_subset (h ⟨hx.1,hy.2⟩))⟩

/-- A parameter-dependent property holds uniformly over a compact set if
it holds in a product neighbourhood of each point. -/
theorem compact_uniform {K : Set X} (hk : IsCompact K) {a : Y}
    {Q : Y → X → Prop} (h : ∀ x ∈ K, ∀ᶠ p : Y × X in 𝓝 (a,x), Q p.1 p.2) :
    ∀ᶠ y in 𝓝 a, ∀ x ∈ K, Q y x := by
  have hs : {a} ×ˢ K ⊆ interior {p : Y × X | Q p.1 p.2} := by
    rintro ⟨y,x⟩ ⟨hy,hx⟩
    change y = a at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,V,hu,_,ha,hk',ht⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hs
  filter_upwards [hu.mem_nhds (ha (mem_singleton a))] with y hy
  intro x hx
  have hm : (y,x) ∈ interior {p : Y × X | Q p.1 p.2} := ht ⟨hy,hk' hx⟩
  exact (show (y,x) ∈ {p : Y × X | Q p.1 p.2} from interior_subset hm)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- We use smoothness on a neighbourhood, since infinite differentiability
at an individual point need not imply this stronger assertion. -/
def Fixes (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (Z K : Set X) (r : X → X) : Prop :=
  (∀ x ∈ Z, r x = x) ∧
  ∀ x ∈ K, ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ r t

variable {Z K : Set X} {f g : X → X}

theorem Fixes.cont (hf : Fixes E Z K f) (hs : K ⊆ Z) {x : X} (hx : x ∈ K) :
    Tendsto f (𝓝 x) (𝓝 x) := by
  have h := (hf.2 x hx).self_of_nhds.continuousAt
  rw [ContinuousAt,hf.1 x (hs hx)] at h
  exact h

theorem Fixes.comp (hf : Fixes E Z K f) (hg : Fixes E Z K g) (hs : K ⊆ Z) :
    Fixes E Z K (f ∘ g) := by
  refine ⟨fun x hx => by rw [Function.comp_apply,hg.1 x hx,hf.1 x hx],?_⟩
  intro x hx
  filter_upwards [hg.2 x hx, (hg.cont hs hx).eventually (hf.2 x hx)] with t ht hu
  exact hu.comp t ht

/-- Successive local compressions. The specified first map has priority:
wherever it already reaches the central fibre, later operations fix its
value. The hypotheses on the other maps overlap freely. -/
theorem compact_compress (hs : K ⊆ Z) (hk : IsCompact K)
    (hg : Fixes E Z K g)
    (h : ∀ x ∈ K, ∃ f : X → X, Fixes E Z K f ∧ ∀ᶠ y in 𝓝 x, f y ∈ Z) :
    ∃ r : X → X, Fixes E Z K r ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, r y ∈ Z) ∧ ∀ y, g y ∈ Z → r y = g y := by
  classical
  choose u hu hreach using fun x : K => h x x.property
  let O (x : K) := interior (u x ⁻¹' Z)
  obtain ⟨s,hcov⟩ := hk.elim_finite_subcover O (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (hreach ⟨x,hx⟩)⟩)
  have hstep (t : Finset K) : ∃ r : X → X, Fixes E Z K r ∧
      (∀ x ∈ K, x ∈ ⋃ i ∈ t, O i → ∀ᶠ y in 𝓝 x, r y ∈ Z) ∧
      ∀ y, g y ∈ Z → r y = g y := by
    induction t using Finset.induction_on with
    | empty => exact ⟨g,hg,by simp,fun _ _ => rfl⟩
    | @insert i t _ ih =>
      obtain ⟨r,hr,hz,he⟩ := ih
      refine ⟨u i ∘ r,(hu i).comp hr hs,?_,fun y hy => by
        rw [Function.comp_apply,he y hy,(hu i).1 _ hy]⟩
      intro x hx ho
      rw [Finset.set_biUnion_insert] at ho
      rcases ho with hi | ht
      · filter_upwards [(hr.cont hs hx).eventually (mem_interior_iff_mem_nhds.mp hi)]
          with y hy
        exact hy
      · filter_upwards [hz x hx ht] with y hy
        rwa [Function.comp_apply,(hu i).1 _ hy]
  obtain ⟨r,hr,hz,he⟩ := hstep s
  exact ⟨r,hr,fun x hx => hz x hx (hcov hx),he⟩

end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! Smooth extension of a prescribed collapse on a compact part of the
central fibre. Interpolation is in ordinary total-space coordinates. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X]
    {Z K L : Set X} {g s : X → X}

/-- Near the centre the interpolated point is again in the chart,
irrespective of the size of the displacement away from that fibre. -/
theorem extend_step (hk : K ⊆ Z) {x : X} (hx : x ∈ Z)
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ s y ∧ (y ∈ Z → s y = y)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ g : X → X, Fixes E Z K g → ∃ r : X → X, Fixes E Z K r ∧
        EqOn r s U ∧ ∀ y, g y = s y → r y = s y := by
  classical
  let c := chartAt E x
  have hx' : x ∈ c.source := mem_chart_source E x
  have hx'' : s x ∈ c.source := by rwa [hs.self_of_nhds.2 hx]
  have hn := inter_mem (c.open_source.mem_nhds hx')
    (inter_mem (hs.self_of_nhds.1.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hx'')) (eventually_iff.mp hs.eventually_nhds))
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,E)) x).mem_iff.mp hn
  refine ⟨interior {y | b y = 1},isOpen_interior,
    mem_interior_iff_mem_nhds.mpr b.eventuallyEq_one,?_⟩
  intro g hg
  let w : X → E := fun y => c (g y) + b y • (c (s y) - c (g y))
  let r : X → X := fun y => if b y = 0 then g y else c.symm (w y)
  have hon {y : X} (hy : b y ≠ 0) := hb (subset_closure (show y ∈ Function.support b from hy))
  have he {y : X} (hy : g y = s y) : r y = s y := by
    dsimp only [r,w]
    split_ifs with h
    · exact hy
    · rw [hy,sub_self,smul_zero,add_zero,c.left_inv (hon h).2.1]
  refine ⟨r,⟨?_,?_⟩,?_,fun _ hy => he hy⟩
  · intro y hy
    by_cases h : b y = 0
    · exact (if_pos h : r y = g y).trans (hg.1 y hy)
    · have hs' := (hon h).2.2.self_of_nhds.2 hy
      exact (he ((hg.1 y hy).trans hs'.symm)).trans hs'
  · intro y hy
    by_cases h : y ∈ tsupport b
    · have hc := (hb h).1
      have hsc := (hb h).2.1
      have hgc : g y ∈ c.source := by rwa [hg.1 y (hk hy)]
      have hw : w y = c y := by
        dsimp only [w]
        rw [hg.1 y (hk hy),(hb h).2.2.self_of_nhds.2 (hk hy),sub_self,smul_zero,add_zero]
      have hloc : ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ w t ∧ g t ∈ c.source := by
        have hnear : ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ s t :=
          (hb h).2.2.mono fun _ ht => ht.1
        filter_upwards [hg.2 y hy, hnear,
          (hg.2 y hy).self_of_nhds.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hgc),
          hnear.self_of_nhds.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hsc)]
          with t ht ht' hgt hst
        have h₁ := (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds
          (show g t ∈ c.source from hgt))).comp t ht
        have h₂ := (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds
          (show s t ∈ c.source from hst))).comp t ht'
        exact ⟨h₁.add ((b.contMDiff t).smul (h₂.sub h₁)), hgt⟩
      have hw' : w y ∈ c.target := hw.symm ▸ c.map_source hc
      filter_upwards [hloc,hloc.self_of_nhds.1.continuousAt.preimage_mem_nhds
        (c.open_target.mem_nhds hw'),hloc.eventually_nhds] with t ht ht' hu
      refine ((contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds
        (show w t ∈ c.target from ht'))).comp t ht.1).congr_of_eventuallyEq ?_
      filter_upwards [hu] with z hz
      dsimp only [r,Function.comp_apply]
      split_ifs with h0
      · simp only [w,h0,zero_smul,add_zero]
        exact (c.left_inv hz.2).symm
      · rfl
    · have ha : ∀ᶠ t in 𝓝 y, r t = g t := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h] with t ht
        exact if_pos (image_eq_zero_of_nmem_tsupport ht)
      filter_upwards [hg.2 y hy,ha.eventually_nhds] with t ht ht'
      exact ht.congr_of_eventuallyEq ht'
  · intro y hy
    have h : b y = 1 := show y ∈ {z | b z = 1} from interior_subset hy
    have hn' : b y ≠ 0 := h ▸ one_ne_zero
    dsimp only [r,w]
    rw [if_neg hn',h,one_smul,add_comm,sub_add_cancel,c.left_inv (hon hn').2.1]


theorem compact_extend (hk : K ⊆ Z) (hL : IsCompact L) (hl : L ⊆ Z)
    (hs : ∀ x ∈ L, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ s y ∧ (y ∈ Z → s y = y)) :
    ∃ r : X → X, Fixes E Z K r ∧ ∀ x ∈ L, r =ᶠ[𝓝 x] s := by
  classical
  choose O ho hx hstep using fun x : L => extend_step hk (hl x.property) (hs x x.property)
  obtain ⟨u,hu⟩ := hL.elim_finite_subcover O ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  have h (t : Finset L) : ∃ r : X → X, Fixes E Z K r ∧ EqOn r s (⋃ i ∈ t, O i) := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨id,⟨fun _ _ => rfl, fun _ _ => Eventually.of_forall fun _ => contMDiffAt_id⟩,?_⟩
      simp
    | @insert i t _ ih =>
      obtain ⟨g,hg,hgs⟩ := ih
      obtain ⟨r,hr,he,hf⟩ := hstep i g hg
      refine ⟨r,hr,?_⟩
      intro y hy
      obtain ⟨j,hj,hjy⟩ := mem_iUnion₂.mp hy
      rcases Finset.mem_insert.mp hj with e|e
      · subst j
        exact he hjy
      · exact hf y (hgs (mem_iUnion₂.mpr ⟨j,e,hjy⟩))
  obtain ⟨r,hr,he⟩ := h u
  refine ⟨r,hr,fun x hxl => ?_⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hu hxl)
  filter_upwards [(ho i).mem_nhds hxi] with y hy
  exact he (mem_iUnion₂.mpr ⟨i,hi,hy⟩)

/-- Local collapses to the zero fibre suffice, with one distinguished germ
prescribed at a compact set of collar and section points. -/
theorem relative_collapse (hk : K ⊆ Z) (hc : IsCompact K) (hL : IsCompact L) (hl : L ⊆ Z)
    (hs : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ s y ∧
      (y ∈ Z → s y = y) ∧ s y ∈ Z)
    (h : ∀ x ∈ K, ∃ f : X → X, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f y ∧
      (y ∈ Z → f y = y) ∧ f y ∈ Z) :
    ∃ r : X → X, Fixes E Z K r ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, r y ∈ Z) ∧
      ∀ x ∈ L, r =ᶠ[𝓝 x] s := by
  obtain ⟨g,hg,hgs⟩ := compact_extend hk hL hl
    (fun x hx => (hs x hx).mono fun _ hy => ⟨hy.1,hy.2.1⟩)
  have hlocal (x : X) (hx : x ∈ K) :
      ∃ f : X → X, Fixes E Z K f ∧ ∀ᶠ y in 𝓝 x, f y ∈ Z := by
    obtain ⟨f,hf⟩ := h x hx
    obtain ⟨g',hg',he⟩ := compact_extend hk (isCompact_singleton (x := x))
      (singleton_subset_iff.mpr (hk hx))
      (s := f) (by
        rintro _ rfl
        exact hf.mono fun _ hy => ⟨hy.1,hy.2.1⟩)
    refine ⟨g',hg',?_⟩
    filter_upwards [he x rfl,hf] with y hy ht
    exact hy.symm ▸ ht.2.2
  obtain ⟨r,hr,hr',he⟩ := compact_compress hk hc hg hlocal
  refine ⟨r,hr,hr',fun x hx => ?_⟩
  filter_upwards [hgs x hx,hs x hx] with y hy hy'
  exact (he y (hy.symm ▸ hy'.2.2)).trans hy

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! A neighbourhood form of the smooth inverse function theorem. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
set_option maxHeartbeats 900000

def Twins (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace F Y]
    (f : X → Y) (g : Y → X) (x : X) : Prop :=
  (∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f t ∧ g (f t) = t) ∧
    (∀ᶠ u in 𝓝 (f x), ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g u ∧ f (g u) = u)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace E X] [ChartedSpace F Y] [ChartedSpace G Z]
    {f : X → Y} {g : Y → X} {u : Y → Z} {v : Z → Y} {x : X}

theorem Twins.symm (h : Twins E F f g x) : Twins F E g f (f x) :=
  ⟨h.2,by rw [h.1.self_of_nhds.2]; exact h.1⟩

theorem Twins.comp (hu : Twins F G u v (f x)) (hf : Twins E F f g x) :
    Twins E G (u ∘ f) (g ∘ v) x := by
  constructor
  · filter_upwards [hf.1,hf.1.self_of_nhds.1.continuousAt.eventually hu.1] with t ht ht'
    exact ⟨ht'.1.comp t ht.1,by dsimp only [Function.comp_apply]; rw [ht'.2,ht.2]⟩
  · have hv := hu.2.self_of_nhds.1.continuousAt
    rw [ContinuousAt,hu.1.self_of_nhds.2] at hv
    filter_upwards [hu.2,hv.eventually hf.2] with t ht ht'
    exact ⟨ht'.1.comp t ht.1,by dsimp only [Function.comp_apply]; rw [ht'.2,ht.2]⟩

theorem Twins.congr (h : Twins E F f g x) {f' : X → Y} {g' : Y → X}
    (he : f' =ᶠ[𝓝 x] f) (he' : g' =ᶠ[𝓝 (f x)] g) : Twins E F f' g' x := by
  constructor
  · filter_upwards [h.1,he.eventuallyEq_nhds,h.1.self_of_nhds.1.continuousAt.eventually he']
      with t ht h₁ h₂
    exact ⟨ht.1.congr_of_eventuallyEq h₁,by rw [h₁.eq_of_nhds,h₂,ht.2]⟩
  · rw [he.eq_of_nhds]
    have hg := h.2.self_of_nhds.1.continuousAt
    rw [ContinuousAt,h.1.self_of_nhds.2] at hg
    filter_upwards [h.2,he'.eventuallyEq_nhds,hg.eventually he] with t ht h₁ h₂
    exact ⟨ht.1.congr_of_eventuallyEq h₁,by rw [h₁.eq_of_nhds,h₂,ht.2]⟩

theorem Twins.inj (h : Twins E F f g x) : ∃ U ∈ 𝓝 x, InjOn f U :=
  ⟨{t | g (f t) = t},h.1.mono fun _ ht => ht.2,
    fun a ha _ hb e => (show g (f a) = a from ha).symm.trans ((congrArg g e).trans hb)⟩

theorem Twins.image (h : Twins E F f g x) {U : Set X} (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  have hg := h.2.self_of_nhds.1.continuousAt
  rw [ContinuousAt,h.1.self_of_nhds.2] at hg
  filter_upwards [h.2,hg hU] with t ht ht'
  exact ⟨g t,ht',ht.2⟩

theorem Twins.deriv_inj (h : Twins E F f g x) :
    Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) := by
  have he : g ∘ f =ᶠ[𝓝 x] id := h.1.mono fun _ ht => ht.2
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp x (h.2.self_of_nhds.1.mdifferentiableAt (by norm_num))
    (h.1.self_of_nhds.1.mdifferentiableAt (by norm_num)),mfderiv_id] at hd
  intro a b e
  have ha := DFunLike.congr_fun hd a
  have hb := DFunLike.congr_fun hd b
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at ha hb
  exact ha.symm.trans ((congrArg _ e).trans hb)

theorem chart_twins [IsManifold 𝓘(ℝ,E) ∞ X] (x : X) :
    Twins E E (chartAt E x) (chartAt E x).symm x := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  constructor
  · filter_upwards [c.open_source.mem_nhds hx] with t ht
    exact ⟨contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds ht),c.left_inv ht⟩
  · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with t ht
    exact ⟨contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds ht),c.right_inv ht⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Neighbourhood smoothness of the inverse requires openness of the set
of invertible derivatives as well as the pointwise inverse theorem. -/
theorem vector_inverse {f : E → F} {x : E}
    (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)
    (hb : Function.Bijective (fderiv ℝ f x)) : ∃ g, Twins E F f g x := by
  let L := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hb).toContinuousLinearEquiv
  have hf := h.self_of_nhds
  have hd : HasStrictFDerivAt f (L : E →L[ℝ] F) x := hf.hasStrictFDerivAt (by norm_num)
  let e := hd.toPartialHomeomorph f
  have he : ⇑e = f := hd.toPartialHomeomorph_coe
  have hx : x ∈ e.source := hd.mem_toPartialHomeomorph_source
  have hi : ∀ᶠ t in 𝓝 x, Function.Injective (fderiv ℝ f t) :=
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt.preimage_mem_nhds
      ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)).mem_nhds hb.1)
  have hg : Tendsto e.symm (𝓝 (f x)) (𝓝 x) := by
    have ht := (e.continuousAt_symm (e.map_source hx)).tendsto
    rw [e.left_inv hx] at ht
    rw [← he]
    exact ht
  refine ⟨e.symm,?_,?_⟩
  · filter_upwards [h,e.open_source.mem_nhds hx] with t ht ht'
    exact ⟨contMDiffAt_iff_contDiffAt.mpr ht,by rw [← he,e.left_inv ht']⟩
  · have hy : f x ∈ e.target := by rw [← he]; exact e.map_source hx
    filter_upwards [e.open_target.mem_nhds hy,hg.eventually h,hg.eventually hi] with y h₁ h₂ h₃
    have hs : Function.Surjective (fderiv ℝ f (e.symm y)).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank L.toLinearEquiv.finrank_eq).mp h₃
    let M := (LinearEquiv.ofBijective (fderiv ℝ f (e.symm y)).toLinearMap
      ⟨h₃,hs⟩).toContinuousLinearEquiv
    have hM : HasFDerivAt f (M : E →L[ℝ] F) (e.symm y) :=
      (h₂.differentiableAt (by norm_num)).hasFDerivAt
    exact ⟨contMDiffAt_iff_contDiffAt.mpr (e.contDiffAt_symm h₁ (he ▸ hM) (he ▸ h₂)),
      by rw [← he,e.right_inv h₁]⟩

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]

theorem smooth_inverse (h : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f t)
    (hb : Function.Bijective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) : ∃ g, Twins E F f g x := by
  let a := chartAt E x
  let b := chartAt F (f x)
  have ha := chart_twins (E := E) x
  have hb' := chart_twins (E := F) (f x)
  have hax : a.symm (a x) = x := ha.1.self_of_nhds.2
  have hat : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    have hh : ContinuousAt a.symm (a x) := ha.2.self_of_nhds.1.continuousAt
    rwa [ContinuousAt,hax] at hh
  let F' : E → F := b ∘ f ∘ a.symm
  have hf : ∀ᶠ t in 𝓝 (a x), ContDiffAt ℝ ∞ F' t := by
    filter_upwards [ha.2,hat.eventually h,
      hat.eventually (h.self_of_nhds.continuousAt.eventually hb'.1)] with t ht ht' ht''
    exact contMDiffAt_iff_contDiffAt.mp (ht''.1.comp t (ht'.comp t ht.1))
  have hm : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x = fderiv ℝ F' (a x) := by
    have hd := h.self_of_nhds.mdifferentiableAt (by norm_num)
    simp only [mfderiv,hd,if_true,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  have hbij : Function.Bijective (fderiv ℝ F' (a x)) := by
    change Function.Bijective (show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) at hb
    rwa [hm] at hb
  obtain ⟨g,hg⟩ := vector_inverse hf hbij
  have hbx : F' (a x) = b (f x) := by simp only [F',Function.comp_apply,hax]
  have ht : Twins F F b.symm b (F' (a x)) := by rw [hbx]; exact hb'.symm
  have hu := ht.comp (f := F' ∘ a) (x := x) (hg.comp (f := a) (x := x) ha)
  refine ⟨_,hu.congr ?_ EventuallyEq.rfl⟩
  filter_upwards [ha.1,h.self_of_nhds.continuousAt.eventually hb'.1] with t ht ht'
  exact (show f t = b.symm (b (f (a.symm (a t)))) by rw [ht.2,ht'.2])

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! A finite family of independent prescriptions determines one germ. -/
noncomputable section
open scoped Topology
open Set Filter
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core

theorem finite_germs {X : Type} [TopologicalSpace X] [T2Space X] {ι : Type} [Fintype ι]
    (K : ι → Set X) (hk : ∀ i, IsCompact (K i))
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (s : ι → X → X) :
    ∃ f : X → X, ∀ i, ∀ x ∈ K i, f =ᶠ[𝓝 x] s i := by
  classical
  have h (u : Finset ι) : ∃ f : X → X, ∀ i ∈ u, ∀ x ∈ K i, f =ᶠ[𝓝 x] s i := by
    induction u using Finset.induction_on with
    | empty => exact ⟨id,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨g,hg⟩ := ih
      have hsub : K i ×ˢ (⋃ j ∈ t, K j) ⊆ {p : X × X | p.1 ≠ p.2} := by
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        obtain ⟨j,hj,hjy⟩ := mem_iUnion₂.mp hy
        change x ≠ y
        rintro rfl
        exact Set.disjoint_left.mp (hd i j (fun e => hi (e ▸ hj))) hx hjy
      obtain ⟨U,V,hu,hv,hU,hV,he⟩ :=
        generalized_tube_lemma (hk i) (t.finite_toSet.isCompact_biUnion fun j _ => hk j)
          (isClosed_eq continuous_fst continuous_snd).isOpen_compl hsub
      refine ⟨fun x => if x ∈ U then s i x else g x,?_⟩
      intro j hj x hx
      rcases Finset.mem_insert.mp hj with e|e
      · subst j
        filter_upwards [hu.mem_nhds (hU hx)] with y hy
        exact if_pos hy
      · have hxv : x ∈ V := hV (mem_iUnion₂.mpr ⟨j,e,hx⟩)
        filter_upwards [hv.mem_nhds hxv,hg j e x hx] with y hy hy'
        have hn : y ∉ U := fun h' => @he (y,y) ⟨h',hy⟩ rfl
        exact (if_neg hn).trans hy'
  obtain ⟨f,hf⟩ := h Finset.univ
  exact ⟨f,fun i => hf i (Finset.mem_univ _)⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

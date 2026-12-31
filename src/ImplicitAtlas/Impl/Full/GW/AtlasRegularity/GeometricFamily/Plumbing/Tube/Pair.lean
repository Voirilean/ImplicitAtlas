import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Frame

/-! Local inversion of ordinary and symmetric endpoints. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Bundle
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
local notation "𝕀" => 𝓘(ℝ, V)
local notation "TX" => TangentBundle 𝕀 X
local notation "𝕋" => ModelWithCorners.tangent 𝕀
local notation "𝔻" => ModelWithCorners.prod 𝕀 𝕀

def Addition (e : X → V → X) : Prop :=
  (∀ x, e x 0 = x) ∧
  (∀ x, Near 𝕋 𝕀 (fun t : TX => e t.1 t.2) ⟨x,0⟩) ∧
  ∀ x v, mfderiv 𝕀 𝕀 (e x) 0 v = (v : V)

/-- For c = 0 this gives the logarithm. For c = -1 it gives the midpoint. -/
def ends (e : X → V → X) (c : ℝ) (z : TX) := (e z.1 (c • z.2),e z.1 z.2)
def unpack (x : X) (q : V × V) : TX :=
  let y := (chartAt V x).symm q.1
  ⟨y,back (V := V) x y q.2⟩
def pack (x : X) (z : TX) : V × V := (chartAt V x z.1,front x z.1 z.2)
def readPair (x : X) (q : X × X) : V × V := (chartAt V x q.1,chartAt V x q.2)
def outputPair (x : X) (q : V × V) : X × X :=
  ((chartAt V x).symm q.1,(chartAt V x).symm q.2)

local notation "ℙ" => 𝓘(ℝ,V × V)
variable [FiniteDimensional ℝ V]

omit [IsManifold 𝓘(ℝ, V) ∞ X] [FiniteDimensional ℝ V] in
lemma pack_zero (x : X) : pack (V := V) x ⟨x,0⟩ = (chartAt V x x,0) := by
  simp only [pack,map_zero]

omit [FiniteDimensional ℝ V] in
lemma unpack_centre (x : X) (v : V) : unpack x (chartAt V x x,v) = ⟨x,v⟩ := by
  simp only [unpack,(chartAt V x).left_inv (mem_chart_source V x),back_self]
  exact congrArg (fun y : X => (⟨y,v⟩ : TX)) ((chartAt V x).left_inv (mem_chart_source V x))

lemma pack_inv (x : X) : InvAt 𝕋 ℙ (pack (V := V) x) ⟨x,0⟩ := by
  let c := chartAt V x
  have hx : x ∈ c.source := mem_chart_source V x
  have hs : ContMDiffOn 𝕀 𝕀 ∞ c c.source := contMDiffOn_chart
  have ht : ContMDiffOn 𝕀 𝕀 ∞ c.symm c.target := contMDiffOn_chart_symm
  have hu : ∀ᶠ z : TX in 𝓝 ⟨x,0⟩, z.1 ∈ c.source :=
    (FiberBundle.continuous_proj V (TangentSpace 𝕀)).continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hx)
  have hv : ∀ᶠ q : V × V in 𝓝 (pack x (⟨x,0⟩ : TX)), q.1 ∈ c.target :=
    continuousAt_fst.preimage_mem_nhds (c.open_target.mem_nhds (c.map_source hx))
  refine ⟨?_,unpack x,?_,?_,?_⟩
  · filter_upwards [hu] with z hz
    exact ((hs.contMDiffAt (c.open_source.mem_nhds hz)).comp z
      (Bundle.contMDiffAt_proj (TangentSpace 𝕀))).prod_mk_space (frontAt hz)
  · filter_upwards [hv] with q hq
    have h₁ : ContMDiffAt ℙ 𝕀 ∞ (fun r : V × V => c.symm r.1) q :=
      (ht.contMDiffAt (c.open_target.mem_nhds hq)).comp q contDiffAt_fst.contMDiffAt
    have h₂ : ContMDiffAt ℙ 𝕀 ∞ (fun r : V × V => r.2) q := contDiffAt_snd.contMDiffAt
    exact (backAt (z := (c.symm q.1,q.2)) (c.map_target hq)).comp q (h₁.prod_mk h₂)
  · filter_upwards [hu] with z hz
    simp only [unpack,pack,show (chartAt V x).symm (chartAt V x z.1) = z.1 from c.left_inv hz,
      back_front hz]
    exact congrArg (fun y : X => (⟨y,z.2⟩ : TX)) (c.left_inv hz)
  · filter_upwards [hv] with q hq
    simp only [pack,unpack,show chartAt V x ((chartAt V x).symm q.1) = q.1 from c.right_inv hq,
      front_back (c.map_target hq)]
    exact Prod.ext rfl (front_back (c.map_target hq) q.2)

omit [FiniteDimensional ℝ V] in
lemma output_inv (x : X) : InvAt ℙ 𝔻 (outputPair (V := V) x) (chartAt V x x,chartAt V x x) := by
  let c := chartAt V x
  have hx : x ∈ c.source := mem_chart_source V x
  have hs : ContMDiffOn 𝕀 𝕀 ∞ c c.source := contMDiffOn_chart
  have ht : ContMDiffOn 𝕀 𝕀 ∞ c.symm c.target := contMDiffOn_chart_symm
  have hu := (c.open_target.prod c.open_target).mem_nhds
    (show (c x,c x) ∈ c.target ×ˢ c.target from ⟨c.map_source hx,c.map_source hx⟩)
  have hv := (c.open_source.prod c.open_source).mem_nhds
    (show outputPair x (c x,c x) ∈ c.source ×ˢ c.source from
      ⟨c.map_target (c.map_source hx),c.map_target (c.map_source hx)⟩)
  refine ⟨?_,readPair x,?_,?_,?_⟩
  · filter_upwards [hu] with p hp
    exact ((ht.contMDiffAt (c.open_target.mem_nhds hp.1)).comp p contDiffAt_fst.contMDiffAt).prod_mk
      ((ht.contMDiffAt (c.open_target.mem_nhds hp.2)).comp p contDiffAt_snd.contMDiffAt)
  · filter_upwards [hv] with p hp
    exact ((hs.contMDiffAt (c.open_source.mem_nhds hp.1)).comp p contMDiffAt_fst).prod_mk_space
      ((hs.contMDiffAt (c.open_source.mem_nhds hp.2)).comp p contMDiffAt_snd)
  · filter_upwards [hu] with p hp using Prod.ext (c.right_inv hp.1) (c.right_inv hp.2)
  · filter_upwards [hv] with p hp using Prod.ext (c.left_inv hp.1) (c.left_inv hp.2)

omit [FiniteDimensional ℝ V] in
lemma vertical_coord {e : X → V → X} (h : Addition e) (x : X) :
    HasFDerivAt (chartAt V x ∘ e x) (ContinuousLinearMap.id ℝ V) 0 := by
  have he : MDifferentiableAt 𝕀 𝕀 (e x) 0 :=
    (((h.2.1 x).atPoint).comp (0:V) (fibre x 0)).mdifferentiableAt (by simp)
  have hm : HasMFDerivAt 𝕀 𝕀 (e x) 0 (ContinuousLinearMap.id ℝ V) := by
    have heq : mfderiv 𝕀 𝕀 (e x) 0 = ContinuousLinearMap.id ℝ V :=
      ContinuousLinearMap.ext (h.2.2 x)
    rw [← heq]
    exact he.hasMFDerivAt
  have hh := hm.2
  simp only [writtenInExtChartAt,h.1,mfld_simps,hasFDerivWithinAt_univ] at hh
  exact hh

def coord (e : X → V → X) (x : X) (c : ℝ) : V × V → V × V :=
  readPair x ∘ ends e c ∘ unpack x

omit [FiniteDimensional ℝ V] in
lemma smoothEnds {e : X → V → X} (h : Addition e) (x : X) (c : ℝ) :
    Near 𝕋 𝔻 (ends e c) ⟨x,0⟩ := by
  have hs : Near 𝕋 𝕋 (fun t : TX => (⟨t.1,c • t.2⟩ : TX)) ⟨x,0⟩ :=
    Eventually.of_forall scale
  have he := h.2.1 x
  have h₁ : Near 𝕋 𝕀 (fun z : TX => e z.1 (c • z.2)) ⟨x,0⟩ := by
    apply Near.comp (g := fun t : TX => e t.1 t.2) _ hs
    simp only [smul_zero]
    exact he
  filter_upwards [h₁,he] with z hz hze using hz.prod_mk hze

lemma smoothCoord {e : X → V → X} (h : Addition e) (x : X) (c : ℝ) :
    Near ℙ ℙ (coord e x c) (chartAt V x x,0) := by
  have hp : Near ℙ 𝕋 (unpack (V := V) x) (chartAt V x x,0) := by
    let b := chartAt V x
    have hx := b.map_source (mem_chart_source V x)
    have ht : ContMDiffOn 𝕀 𝕀 ∞ b.symm b.target := contMDiffOn_chart_symm
    have hu : ∀ᶠ q : V × V in 𝓝 (b x,0), q.1 ∈ b.target :=
      continuousAt_fst.preimage_mem_nhds (b.open_target.mem_nhds hx)
    filter_upwards [hu] with q hq
    have h₁ : ContMDiffAt ℙ 𝕀 ∞ (fun r : V × V => b.symm r.1) q :=
      (ht.contMDiffAt (b.open_target.mem_nhds hq)).comp q contDiffAt_fst.contMDiffAt
    have h₂ : ContMDiffAt ℙ 𝕀 ∞ (fun r : V × V => r.2) q := contDiffAt_snd.contMDiffAt
    exact (backAt (z := (b.symm q.1,q.2)) (b.map_target hq)).comp q (h₁.prod_mk h₂)
  have hs : Near 𝕋 𝔻 (ends e c) (unpack x (chartAt V x x,0)) := by
    rw [unpack_centre]
    exact smoothEnds h x c
  apply Near.comp _ (hs.comp hp)
  simp only [Function.comp_apply,unpack,back_self,(chartAt V x).left_inv (mem_chart_source V x),ends,smul_zero,h.1]
  let b := chartAt V x
  have hx : x ∈ b.source := mem_chart_source V x
  have hb : ContMDiffOn 𝕀 𝕀 ∞ b b.source := contMDiffOn_chart
  filter_upwards [(b.open_source.prod b.open_source).mem_nhds
    (show (x,x) ∈ b.source ×ˢ b.source from ⟨hx,hx⟩)] with p hp'
  exact ((hb.contMDiffAt (b.open_source.mem_nhds hp'.1)).comp p contMDiffAt_fst).prod_mk_space
    ((hb.contMDiffAt (b.open_source.mem_nhds hp'.2)).comp p contMDiffAt_snd)

/-- The derivative is (u,v) ↦ (u + c • v, u + v), computed on the two axes. -/
lemma coord_bijective {e : X → V → X} (h : Addition e) (x : X) (c : ℝ) (hc : c ≠ 1) :
    Function.Bijective (fderiv ℝ (coord e x c) (chartAt V x x,0)) := by
  let a := chartAt V x x
  let F := coord e x c
  let D := fderiv ℝ F (a,0)
  have hd : HasFDerivAt F D (a,0) :=
    ((smoothCoord h x c).atPoint.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hu : ∀ w : V, D (w,0) = (w,w) := by
    have h₁ : HasFDerivAt (fun w : V => (w, (0:V))) (ContinuousLinearMap.inl ℝ V V) a := by
      simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id a).prod (hasFDerivAt_const (0:V) a)
    have h₂ := hd.comp a h₁
    have h₃ : HasFDerivAt (F ∘ fun w : V => (w,0))
        ((ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V)) a := by
      refine ((hasFDerivAt_id a).prod (hasFDerivAt_id a)).congr_of_eventuallyEq ?_
      filter_upwards [(chartAt V x).open_target.mem_nhds
        ((chartAt V x).map_source (mem_chart_source V x))] with w hw
      simp only [F,coord,Function.comp_apply,unpack,ends,readPair,map_zero,smul_zero,h.1,
        (chartAt V x).right_inv hw,id_eq]
    exact fun w => DFunLike.congr_fun (h₂.unique h₃) w
  have hv : ∀ w : V, D (0,w) = (c • w,w) := by
    have h₁ : HasFDerivAt (fun w : V => (a,w)) (ContinuousLinearMap.inr ℝ V V) 0 := by
      simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const a (0:V)).prod (hasFDerivAt_id (0:V))
    have h₂ := hd.comp 0 h₁
    have hh := vertical_coord h x
    have hh' : HasFDerivAt (chartAt V x ∘ e x) (ContinuousLinearMap.id ℝ V) (c • (0:V)) := by
      rw [smul_zero]; exact hh
    have h₃ := (hh'.comp 0 ((hasFDerivAt_id (0:V)).const_smul c)).prod hh
    have h₄ : (F ∘ fun w : V => (a,w)) =
        (fun w : V => (chartAt V x (e x (c • w)),chartAt V x (e x w))) := by
      funext w
      simp only [a,F,coord,Function.comp_apply,unpack,back_self,(chartAt V x).left_inv (mem_chart_source V x),ends,readPair]
    rw [h₄] at h₂
    exact fun w => DFunLike.congr_fun (h₂.unique h₃) w
  have hz (w : V × V) (hw : D w = 0) : w = 0 := by
    obtain ⟨u,v⟩ := w
    have he : (u,u) + (c • v,v) = (0 : V × V) := by
      rw [← hu,← hv,← map_add]
      simpa using hw
    have h₁ : u + c • v = 0 := congrArg Prod.fst he
    have h₂ : u + v = 0 := congrArg Prod.snd he
    have h₃ : (c - 1) • v = 0 := by
      rw [sub_smul,one_smul,sub_eq_zero]
      exact add_left_cancel (h₁.trans h₂.symm)
    have hv' := (smul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hc)
    rw [hv',add_zero] at h₂
    rw [hv',h₂]; rfl
  have hi : Function.Injective D := fun a b hab => sub_eq_zero.mp
    (hz _ (by rw [map_sub,hab,sub_self]))
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi⟩

lemma invEnds {e : X → V → X} (h : Addition e) (x : X) (c : ℝ) (hc : c ≠ 1) :
    InvAt 𝕋 𝔻 (ends e c) ⟨x,0⟩ := by
  have h₁ : InvAt ℙ ℙ (coord e x c) (pack x (⟨x,0⟩ : TX)) := by
    rw [pack_zero]
    exact invert (smoothCoord h x c) (coord_bijective h x c hc)
  have h₂ : InvAt ℙ 𝔻 (outputPair x) ((coord e x c ∘ pack x) (⟨x,0⟩ : TX)) := by
    simp only [Function.comp_apply,pack_zero,coord,unpack,back_self,(chartAt V x).left_inv (mem_chart_source V x),ends,readPair,smul_zero,h.1]
    exact output_inv (V := V) x
  refine (h₂.comp (h₁.comp (pack_inv x))).congr ?_
  have hc' : ContinuousAt (ends e c) (⟨x,0⟩ : TX) := (smoothEnds h x c).atPoint.continuousAt
  have hs := mem_chart_source V x
  have hq : ends e c ⟨x,0⟩ ∈ (chartAt V x).source ×ˢ (chartAt V x).source := by
    simp only [ends,smul_zero,h.1]
    exact ⟨hs,hs⟩
  have hb : ∀ᶠ z : TX in 𝓝 ⟨x,0⟩, z.1 ∈ (chartAt V x).source :=
    (FiberBundle.continuous_proj V (TangentSpace 𝕀)).continuousAt.preimage_mem_nhds
      ((chartAt V x).open_source.mem_nhds hs)
  filter_upwards [hb,hc'.preimage_mem_nhds
    (((chartAt V x).open_source.prod (chartAt V x).open_source).mem_nhds hq)] with z hz he
  have hpack : unpack x (pack x z) = z := by
    simp only [unpack,pack,(chartAt V x).left_inv hz,back_front hz]
    exact congrArg (fun y : X => (⟨y,z.2⟩ : TX)) ((chartAt V x).left_inv hz)
  simp only [Function.comp_apply,coord,hpack]
  exact Prod.ext ((chartAt V x).left_inv he.1).symm ((chartAt V x).left_inv he.2).symm

lemma endpoints [T2Space X] [CompactSpace X] {e : X → V → X} (h : Addition e)
    {c : ℝ} (hc : c ≠ 1) :
    ∃ g : X × X → TX, ∀ x : X, Near 𝔻 𝕋 g (x,x) ∧
      (∀ᶠ z : TX in 𝓝 ⟨x,0⟩, g (ends e c z) = z) ∧
        ∀ᶠ z in 𝓝 (x,x), ends e c (g z) = z := by
  let o : X → TX := fun x => ⟨x,0⟩
  have ho : Continuous o := (Bundle.contMDiff_zeroSection (IB := 𝕀) (n := ∞)
    ℝ (TangentSpace 𝕀)).continuous
  have hod (x : X) : ends e c (o x) = (x,x) := by simp only [o,ends,smul_zero,h.1]
  have hi : InjOn (ends e c) (range o) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hh
    rw [hod,hod] at hh
    exact congrArg o (congrArg Prod.fst hh)
  obtain ⟨g,hg⟩ := globalInverse (K := 𝕋) (L := 𝔻) (ends e c) (fun p => o p.1)
    (isCompact_range ho) hi (by rintro _ ⟨x,rfl⟩; exact invEnds h x c hc)
  refine ⟨g,fun x => ?_⟩
  have H := hg _ (mem_range_self x)
  rwa [hod] at H

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube

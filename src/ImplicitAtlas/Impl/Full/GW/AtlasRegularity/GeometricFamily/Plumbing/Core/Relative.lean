import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Geometry

/-! The prescribed germs on the two branches and marked sections. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def axis (b : Bool) (z : ℂ) : ℂ × ℂ := if b then (z,0) else (0,z)
def arm (b : Bool) (z : ℂ × ℂ) : ℂ := if b then z.1 else z.2
def band : Set ℂ := {z | innerRadius ≤ ‖z‖ ∧ ‖z‖ ≤ outerRadius}

theorem arm_axis (b : Bool) (z : ℂ) : arm b (axis b z) = z := by cases b <;> rfl

theorem axis_arm (b : Bool) (z : ℂ × ℂ) (h : z.1 * z.2 = 0)
    (hn : arm b z ≠ 0) : axis b (arm b z) = z := by
  cases b
  · exact Prod.ext (mul_eq_zero.mp h |>.resolve_right hn).symm rfl
  · exact Prod.ext rfl (mul_eq_zero.mp h |>.resolve_left hn).symm

theorem axis_ann {z : ℂ} (b : Bool) (hz : ‖z‖ < 2) : axis b z ∈ ann 0 2 := by
  cases b <;> simp [axis,ann] <;> exact hz

theorem arm_cont (b : Bool) : ContDiff ℝ ∞ (arm b) := by
  cases b
  · exact contDiff_snd
  · exact contDiff_fst

theorem axis_cont (b : Bool) : ContDiff ℝ ∞ (axis b) := by
  cases b
  · exact contDiff_const.prod contDiff_id
  · exact contDiff_id.prod contDiff_const

theorem band_compact : IsCompact band := by
  have hc : IsClosed band := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0 : ℂ) outerRadius).of_isClosed_subset hc fun z hz =>
    mem_closedBall_zero_iff.mpr hz.2

variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}

def onAxis (c : Disks P) (j : Fin P.N) (b : Bool) (w : ℂ) :=
  (c.pair 0 j (axis b w)).val

def segment (c : Disks P) (j : Fin P.N) (b : Bool) := onAxis c j b '' band
def resetAxis (c : Disks P) (j : Fin P.N) (b : Bool) (y : A.S.P.T) :=
  onAxis c j b (arm b (c.xy j y))

theorem onAxis_smooth (hp : ChartOK P) (hn : c.NodeAtlas) (j : Fin P.N) (b : Bool) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,Emod A) ∞ (onAxis c j b) (Metric.ball 0 2) := by
  have h : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Par P × ℂ × ℂ) ∞
      (fun z => ((0 : Par P),axis b z)) :=
    fun _ => contMDiffAt_iff_contDiffAt.mpr
      (contDiff_const.prod (axis_cont b)).contDiffAt
  exact (hn.1 j).2.comp h.contMDiffOn
    (fun _ hz => ⟨hp.2.2.1,axis_ann b (mem_ball_zero_iff.mp hz)⟩)

theorem segment_compact (hp : ChartOK P) (hn : c.NodeAtlas) (j : Fin P.N) (b : Bool) :
    IsCompact (segment c j b) :=
  band_compact.image_of_continuousOn ((onAxis_smooth hp hn j b).continuousOn.mono
    fun _ hz => mem_ball_zero_iff.mpr (hz.2.trans_lt radii.2.2.2.2))

theorem segment_reset (hp : ChartOK P) (hn : c.NodeAtlas) (j : Fin P.N) (b : Bool)
    (x : A.S.P.T) (hx : x ∈ segment c j b) :
    ∀ᶠ t in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,Emod A) ∞ (resetAxis c j b) t ∧
      (t ∈ ZeroSet P → resetAxis c j b t = t) ∧ resetAxis c j b t ∈ ZeroSet P := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hz2 := hz.2.trans_lt radii.2.2.2.2
  have ha : axis b z ∈ ann ((0 : Par P).1 j) 2 := axis_ann b hz2
  have ho := tall_open hp hn j (le_refl 2)
  have hm : onAxis c j b z ∈ tall c j 2 := ⟨0,hp.2.2.1,axis b z,ha,rfl⟩
  have he : arm b (c.xy j (onAxis c j b z)) = z := by
    rw [onAxis,((hn.2 0 hp.2.2.1).2.2 j).2.2.1 _ ha,arm_axis]
  have hs : ContMDiffOn 𝓘(ℝ,Emod A) 𝓘(ℝ,ℂ) ∞ (arm b ∘ c.xy j) (tall c j 2) :=
    (show ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ) ∞ (arm b) from fun _ =>
      contMDiffAt_iff_contDiffAt.mpr (arm_cont b).contDiffAt).comp_contMDiffOn (hn.1 j).1
  have ht := (hs.contMDiffAt (ho.mem_nhds hm)).continuousAt
  rw [ContinuousAt,Function.comp_apply,he] at ht
  have hz0 : z ≠ 0 := norm_pos_iff.mp (radii.1.trans_le hz.1)
  filter_upwards [ho.mem_nhds hm,ht (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr hz2)),ht (isOpen_ne.mem_nhds hz0)] with t ht' h₂ h₀
  refine ⟨((onAxis_smooth hp hn j b).contMDiffAt (Metric.isOpen_ball.mem_nhds h₂)).comp t
    (hs.contMDiffAt (ho.mem_nhds ht')),?_,(c.pair 0 j _).property⟩
  intro hZ
  obtain ⟨p,hu,q,hq,rfl⟩ := ht'
  have h0 := (param_pair hp hu c j q).symm.trans (param_zero hp hZ)
  subst p
  have hxy := ((hn.2 0 hu).2.2 j).2.2.1 _ hq
  change arm b (c.xy j (c.pair 0 j q).val) ≠ 0 at h₀
  rw [hxy] at h₀
  rw [resetAxis,onAxis,hxy,axis_arm b q hq.1 h₀]

abbrev Mark (A : Pointed I) := Fin (I.n + A.S.stab.ℓ)
abbrev Which (P : Parameters A) := (Fin P.N × Bool) ⊕ Mark A
abbrev marked (P : Parameters A) (p : Par P) (i : Mark A) := A.S.P.F.mark i (P.base p)

def protectedPart (c : Disks P) (i : Which P) : Set A.S.P.T :=
  Sum.elim (fun t => segment c t.1 t.2) (fun l => {marked P 0 l}) i

theorem protected_zero (i : Which P) : protectedPart c i ⊆ ZeroSet P := by
  cases i with
  | inl v =>
    rintro _ ⟨w,_,rfl⟩
    exact (c.pair 0 v.1 (axis v.2 w)).property
  | inr l => exact singleton_subset_iff.mpr (A.S.P.F.mark_section _ _)

theorem protected_disjoint (hp : ChartOK P) (hn : c.NodeAtlas)
    {K : Set A.S.P.T} {W : Central A → Set I.X} (hc : Clearance c K W)
    (i j : Which P) (h : i ≠ j) : Disjoint (protectedPart c i) (protectedPart c j) := by
  have hm (u : Fin P.N × Bool) (l : Mark A) :
      Disjoint (segment c u.1 u.2) {marked P 0 l} := by
    apply Set.disjoint_left.mpr
    rintro y ⟨z,hz,rfl⟩ he
    exact (hc.1 0 hp.2.2.1).2 l ⟨_,⟨u.1,axis u.2 z,axis_ann _ (hz.2.trans_lt radii.2.2.2.2),
      rfl⟩,he⟩
  cases i with
  | inr l =>
    cases j with
    | inl u => exact (hm u l).symm
    | inr m =>
      exact Set.disjoint_singleton.mpr (fun e =>
        h (congrArg Sum.inr (A.S.P.F.distinct (P.base 0) e)))
  | inl u =>
    cases j with
    | inr l => exact hm u l
    | inl v =>
      apply Set.disjoint_left.mpr
      rintro y ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
      have ha := axis_ann u.2 (hz.2.trans_lt radii.2.2.2.2)
      have hb := axis_ann v.2 (hw.2.trans_lt radii.2.2.2.2)
      have e' : c.pair 0 v.1 (axis v.2 w) = c.pair 0 u.1 (axis u.2 z) := Subtype.ext e
      have h₁ : u.1 = v.1 := by
        by_contra hne
        exact Set.disjoint_left.mp ((hn.2 0 hp.2.2.1).2.1 _ _ hne)
          ⟨_,ha,rfl⟩ ⟨_,hb,e'⟩
      rw [← h₁] at e'
      have hxy := ((hn.2 0 hp.2.2.1).2.2 u.1).2.2.1
      have he : axis v.2 w = axis u.2 z :=
        (hxy _ hb).symm.trans ((congrArg (fun a => c.xy u.1 a.val) e').trans (hxy _ ha))
      have hz0 : z ≠ 0 := norm_pos_iff.mp (radii.1.trans_le hz.1)
      have h₂ : u.2 = v.2 := by
        cases hu : u.2 <;> cases hv : v.2
        · rfl
        · rw [hu,hv] at he
          exact False.elim (hz0 (congrArg Prod.snd he).symm)
        · rw [hu,hv] at he
          exact False.elim (hz0 (congrArg Prod.fst he).symm)
        · rfl
      exact h (congrArg Sum.inl (Prod.ext h₁ h₂))

theorem relative_reset (hp : ChartOK P) (hn : c.NodeAtlas)
    {K : Set A.S.P.T} {W : Central A → Set I.X} (hc : Clearance c K W) :
    ∃ r : A.S.P.T → A.S.P.T, Fixes (Emod A) (ZeroSet P) (outside c innerRadius) r ∧
      (∀ x ∈ outside c innerRadius, ∀ᶠ y in 𝓝 x, r y ∈ ZeroSet P) ∧
      (∀ j b x, x ∈ segment c j b → r =ᶠ[𝓝 x] resetAxis c j b) ∧
      (∀ l, ∀ᶠ p in 𝓝 (0 : Par P), r (marked P p l) = marked P 0 l) := by
  classical
  letI := A.S.P.geom.total
  letI := A.S.P.geom.total_hausdorff
  choose m hm using mark_collapse P
  let s : Which P → A.S.P.T → A.S.P.T := Sum.elim (fun u => resetAxis c u.1 u.2) m
  have hi (i : Which P) : IsCompact (protectedPart c i) := by
    cases i with
    | inl u => exact segment_compact hp hn u.1 u.2
    | inr _ => exact isCompact_singleton
  obtain ⟨g,hg⟩ := finite_germs _ hi (protected_disjoint hp hn hc) s
  have hloc (i : Which P) (x) (hx : x ∈ protectedPart c i) :
      ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,Emod A) ∞ (s i) y ∧
        (y ∈ ZeroSet P → s i y = y) ∧ s i y ∈ ZeroSet P := by
    cases i with
    | inl u => exact segment_reset hp hn _ _ x hx
    | inr l =>
      change x = marked P 0 l at hx
      subst x
      exact (hm l).mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  have hs (x) (hx : x ∈ ⋃ i, protectedPart c i) :
      ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,Emod A) ∞ g y ∧
        (y ∈ ZeroSet P → g y = y) ∧ g y ∈ ZeroSet P := by
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
    filter_upwards [hloc i x hi',(hg i x hi').eventuallyEq_nhds] with t ht he
    exact ⟨ht.1.congr_of_eventuallyEq he,by rw [he.eq_of_nhds]; exact ht.2⟩
  have hr : innerRadius ≤ 2 := (radii.2.1.trans (radii.2.2.1.trans
    (radii.2.2.2.1.trans radii.2.2.2.2))).le
  obtain ⟨r,hfix,hZ,he⟩ := relative_collapse (K := outside c innerRadius)
    (fun _ h => h.1) (compact_outside hp hn hr) (isCompact_iUnion hi)
    (iUnion_subset (protected_zero (c := c))) hs
    (fun x hx => local_collapse P hx.1 (reg_outside hp hn radii.1 hx))
  have hh (i : Which P) (x) (hx : x ∈ protectedPart c i) : r =ᶠ[𝓝 x] s i :=
    (he x (mem_iUnion.mpr ⟨i,hx⟩)).trans (hg i x hx)
  refine ⟨r,hfix,hZ,fun j b => hh (.inl (j,b)),?_⟩
  intro l
  have ht : ContinuousAt (fun p => marked P p l) 0 :=
    (A.S.P.F.mark_continuous l).continuousAt.comp
      (base_twins hp hp.2.2.1).1.self_of_nhds.1.continuousAt
  filter_upwards [ht.eventually (hh (.inr l) (marked P 0 l) rfl),
    ht.eventually (hm l)] with p he' hp'
  exact he'.trans (hp'.2.2.2 (by rw [show A.S.P.F.proj (marked P p l) = P.base p from A.S.P.F.mark_section _ _]))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! Uniform control of absolute positions, collars, and marks. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}
  {r : A.S.P.T → A.S.P.T} {U : Set A.S.P.T}

theorem outside_mono {a b : ℝ} (h : a ≤ b) : outside c b ⊆ outside c a := by
  rintro x ⟨hx,hn⟩
  refine ⟨hx,fun hm => hn ?_⟩
  obtain ⟨j,p,hu,z,⟨he,h₁,h₂⟩,rfl⟩ := mem_iUnion.mp hm
  exact mem_iUnion.mpr ⟨j,p,hu,z,⟨he,h₁.trans_le h,h₂.trans_le h⟩,rfl⟩

theorem segment_outside (hp : ChartOK P) (hn : c.NodeAtlas) (j : Fin P.N) (b : Bool) :
    segment c j b ⊆ outside c innerRadius := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(c.pair 0 j (axis b z)).property,fun h => ?_⟩
  obtain ⟨l,q,hq,e⟩ := (middle_iff hp hp.2.2.1 (q := c.pair 0 j (axis b z))).mpr h
  have h2 := (radii.2.1.trans (radii.2.2.1.trans (radii.2.2.2.1.trans radii.2.2.2.2)))
  have ha := axis_ann b (hz.2.trans_lt radii.2.2.2.2)
  have hb : q ∈ ann ((0 : Par P).1 l) 2 := ⟨hq.1,hq.2.1.trans h2,hq.2.2.trans h2⟩
  have hj : l = j := by
    by_contra hne
    exact Set.disjoint_left.mp ((hn.2 0 hp.2.2.1).2.1 _ _ hne) ⟨_,hb,e⟩ ⟨_,ha,rfl⟩
  subst l
  have hxy := ((hn.2 0 hp.2.2.1).2.2 j).2.2.1
  have he : q = axis b z :=
    (hxy _ hb).symm.trans ((congrArg (fun a => c.xy j a.val) e).trans (hxy _ ha))
  subst q
  cases b
  · exact (not_lt.mpr hz.1) hq.2.2
  · exact (not_lt.mpr hz.1) hq.2.1

theorem chart_retract (hp : ChartOK P) (hn : c.NodeAtlas)
    (hr : Fixes (Emod A) (ZeroSet P) (outside c innerRadius) r)
    (hZ : ∀ x ∈ outside c innerRadius, ∀ᶠ y in 𝓝 x, r y ∈ ZeroSet P)
    {x : A.S.P.T} (hx : x ∈ outside c innerRadius) :
    ∃ (v : A.S.P.T → ℂ) (w : ℂ → A.S.P.T) (g : Par P × ℂ → A.S.P.T),
      Twins (Emod A) (Par P × ℂ) (fun y => (param P y,v (r y))) g x ∧
        ∀ᶠ y in 𝓝 x, w (v (r y)) = r y := by
  have hs : x ∈ regular A.S := reg_outside hp hn radii.1 hx
  obtain ⟨v,w,hv,hw,_⟩ := plane_coordinate P hx.1 hs
  have ht := hr.cont (fun _ h => h.1) hx
  have hv' : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,ℂ) ∞ (v ∘ r) y ∧
      (y ∈ ZeroSet P → w ((v ∘ r) y) = y) := by
    filter_upwards [ht.eventually hv,hr.2 x hx,hv] with y hy hy' hy''
    exact ⟨hy.1.comp y hy',fun hz => by rw [Function.comp_apply,hr.1 _ hz]; exact hy''.2 hz⟩
  obtain ⟨g,hg⟩ := coordinate_twins hp hx.1 hs (v ∘ r) w hv'
    (by rw [Function.comp_apply,hr.1 _ hx.1]; exact hw.self_of_nhds)
  refine ⟨v,w,g,hg,?_⟩
  filter_upwards [ht.eventually hv,hZ x hx] with y hy hz
  exact hy.2 hz

theorem uniform_inj (hp : ChartOK P) (hn : c.NodeAtlas)
    (hr : Fixes (Emod A) (ZeroSet P) (outside c innerRadius) r)
    (hZ : ∀ x ∈ outside c innerRadius, ∀ᶠ y in 𝓝 x, r y ∈ ZeroSet P) :
    ∃ U, IsOpen U ∧ outside c innerRadius ⊆ U ∧
      InjOn (fun y => (param P y,r y)) U := by
  letI := A.S.P.geom.total_hausdorff
  have h2 := radii.2.1.trans (radii.2.2.1.trans (radii.2.2.2.1.trans radii.2.2.2.2))
  refine compact_inj (compact_outside hp hn h2.le) ?_ ?_ ?_
  · intro x hx y hy e
    exact (hr.1 x hx.1).symm.trans ((congrArg Prod.snd e).trans (hr.1 y hy.1))
  · intro x hx
    exact (param_near hp hx.1).self_of_nhds.1.continuousAt.prod_mk_nhds
      (hr.2 x hx).self_of_nhds.continuousAt
  · intro x hx
    obtain ⟨v,w,g,hg,_⟩ := chart_retract hp hn hr hZ hx
    obtain ⟨V,hV,hi⟩ := hg.inj
    exact ⟨V,hV,fun y hy z hz he => hi hy hz
      (congrArg (fun p : Par P × A.S.P.T => (p.1,v p.2)) he)⟩

def insertArm (b : Bool) (a z : ℂ) : ℂ × ℂ := if b then (z,a/z) else (a/z,z)

theorem insertArm_zero (b : Bool) (z : ℂ) : insertArm b 0 z = axis b z := by
  cases b <;> simp [insertArm,axis]

theorem arm_insertArm (b : Bool) (a z : ℂ) : arm b (insertArm b a z) = z := by
  cases b <;> rfl

theorem insertArm_cont (b : Bool) (j : Fin P.N) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun t : Par P × ℂ => insertArm b (t.1.1 j) t.2) (0,z) := by
  cases b <;> simp only [insertArm,Bool.false_eq_true,↓reduceIte] <;> fun_prop (disch := exact hz)

theorem arm_uniform (hp : ChartOK P) (hn : c.NodeAtlas)
    (hU : IsOpen U) (hu : outside c innerRadius ⊆ U)
    (he : ∀ j b x, x ∈ segment c j b → r =ᶠ[𝓝 x] resetAxis c j b) (j : Fin P.N) (b : Bool) :
    ∀ᶠ p in 𝓝 (0 : Par P), ∀ z ∈ band,
      let q := (c.pair p j (insertArm b (p.1 j) z)).val
      q ∈ U ∧ r q = onAxis c j b z := by
  refine compact_uniform band_compact (fun z hz => ?_)
  let a := fun t : Par P × ℂ => insertArm b (t.1.1 j) t.2
  let f := fun t : Par P × ℂ => (c.pair t.1 j (a t)).val
  have ha : a (0,z) = axis b z := insertArm_zero _ _
  have hf0 : f (0,z) = onAxis c j b z := by dsimp only [f]; rw [ha]; rfl
  have hz0 : z ≠ 0 := norm_pos_iff.mp (radii.1.trans_le hz.1)
  have hca : ContinuousAt a (0,z) := insertArm_cont b j hz0
  have h₂ := axis_ann b (hz.2.trans_lt radii.2.2.2.2)
  have hloc : ∀ᶠ t : Par P × ℂ in 𝓝 (0,z), t.1 ∈ P.Ω ∧ a t ∈ ann (t.1.1 j) 2 := by
    have hc : a (0,z) ∈ (Metric.ball (0 : ℂ) 2 ×ˢ Metric.ball (0 : ℂ) 2) := by
      rw [ha]
      exact ⟨mem_ball_zero_iff.mpr h₂.2.1,mem_ball_zero_iff.mpr h₂.2.2⟩
    filter_upwards [hca.preimage_mem_nhds ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hc),
      continuousAt_fst.preimage_mem_nhds (hp.2.1.mem_nhds hp.2.2.1),
      continuousAt_snd.preimage_mem_nhds (isOpen_ne.mem_nhds hz0)] with t ht hp' ht'
    refine ⟨hp',?_,mem_ball_zero_iff.mp ht.1,mem_ball_zero_iff.mp ht.2⟩
    have hn' : t.2 ≠ 0 := ht'
    cases b <;> simp [a,insertArm,hn',mul_div_cancel₀,div_mul_cancel₀]
  have hf : ContinuousAt f (0,z) := by
    have h := (hn.1 j).2.continuousOn (0,a (0,z)) hloc.self_of_nhds
    have ht : ContinuousAt (fun t : Par P × ℂ => (t.1,a t)) (0,z) :=
      continuousAt_fst.prod_mk_nhds hca
    exact h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hloc⟩)
  have hx : f (0,z) ∈ segment c j b := hf0.symm ▸ mem_image_of_mem _ hz
  filter_upwards [hf.preimage_mem_nhds (hU.mem_nhds (hu (segment_outside hp hn j b hx))),
    hf.eventually (he j b _ hx),hloc] with t ht he' ht'
  have hxy : c.xy j (f t) = a t := ((hn.2 _ ht'.1).2.2 j).2.2.1 _ ht'.2
  refine ⟨ht,?_⟩
  change r (f t) = _
  rw [he',resetAxis,hxy,show arm b (a t) = t.2 from arm_insertArm _ _ _]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! A compact buffer separating every small disk from the deep neck. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}

theorem buffer (hp : ChartOK P) (hn : c.NodeAtlas) :
    ∃ V : Set A.S.P.T, IsOpen V ∧ outside c coverRadius ⊆ V ∧
      ∀ᶠ p in 𝓝 (0 : Par P), ∀ q ∈ c.middle p innerRadius, q.val ∉ V := by
  letI := A.S.P.geom.total_hausdorff
  obtain ⟨ε,hε,hε'⟩ := Metric.isOpen_iff.mp hp.2.1 0 hp.2.2.1
  let B := Metric.closedBall (0 : Par P) (ε/2)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hb : B ∈ 𝓝 (0 : Par P) := Metric.closedBall_mem_nhds _ (half_pos hε)
  have hs : B ⊆ P.Ω := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hε'
  let H := Metric.closedBall (0 : ℂ) innerRadius
  let D (j : Fin P.N) := (B ×ˢ (H ×ˢ H)) ∩
    {q : Par P × ℂ × ℂ | q.2.1 * q.2.2 = q.1.1 j}
  let G (j : Fin P.N) : Set A.S.P.T := (fun q : Par P × ℂ × ℂ => (c.pair q.1 j q.2).val) '' D j
  have hc (j : Fin P.N) : IsCompact (G j) := by
    have hH : IsCompact H := isCompact_closedBall _ _
    have hD : IsCompact (D j) :=
      (hB.prod (hH.prod hH)).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
    have h₂ := radii.2.1.trans (radii.2.2.1.trans (radii.2.2.2.1.trans radii.2.2.2.2))
    exact hD.image_of_continuousOn ((hn.1 j).2.continuousOn.mono fun q hq =>
      ⟨hs hq.1.1,hq.2,(mem_closedBall_zero_iff.mp hq.1.2.1).trans_lt h₂,
       (mem_closedBall_zero_iff.mp hq.1.2.2).trans_lt h₂⟩)
  refine ⟨(⋃ j, G j)ᶜ,(isCompact_iUnion hc).isClosed.isOpen_compl,?_,?_⟩
  · intro x hx h
    obtain ⟨j,⟨p,z⟩,hz,e⟩ := mem_iUnion.mp h
    exact hx.2 (mem_iUnion.mpr ⟨j,p,hs hz.1.1,z,⟨hz.2,
      (mem_closedBall_zero_iff.mp hz.1.2.1).trans_lt radii.2.1,
      (mem_closedBall_zero_iff.mp hz.1.2.2).trans_lt radii.2.1⟩,e⟩)
  · filter_upwards [hb] with p hbp
    rintro _ ⟨j,z,⟨he,h₁,h₂⟩,rfl⟩ h
    exact h (mem_iUnion.mpr ⟨j,(p,z),⟨⟨hbp,mem_closedBall_zero_iff.mpr h₁.le,
      mem_closedBall_zero_iff.mpr h₂.le⟩,he⟩,rfl⟩)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Calculus
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Restrict
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance

/-! Smooth projections at regular points of a nodal family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]

theorem inverse_of_inj {f : X → Y} {x : X} (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f t)
    (hi : Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) : ∃ g, Twins E F f g x := by
  refine smooth_inverse h ⟨hi,?_⟩
  change Function.Surjective (show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi

/-- A smooth immersion has a smooth local left inverse into its source.
Only the germ on the image is prescribed. -/
theorem immersion_inverse {n : Y → X} {y : Y} (hn : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ n)
    (hi : Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) n y)) :
    ∃ v : X → Y, (∀ᶠ t in 𝓝 (n y), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ v t) ∧
      ∀ᶠ t in 𝓝 y, v (n t) = t := by
  let a := chartAt E (n y)
  have ha := chart_twins (E := E) (n y)
  let D : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) (a ∘ n) y
  have hi' : Function.Injective D.toLinearMap := by
    dsimp only [D]
    rw [mfderiv_comp y (ha.1.self_of_nhds.1.mdifferentiableAt (by norm_num))
      ((hn y).mdifferentiableAt (by norm_num))]
    exact ha.deriv_inj.comp hi
  obtain ⟨L,hL⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi')
  let u := L.toContinuousLinearMap ∘ a
  have hu : ∀ᶠ t in 𝓝 (n y), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u t := by
    filter_upwards [ha.1] with t ht
    exact L.toContinuousLinearMap.contMDiff.contMDiffAt.comp t ht.1
  have hs : ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (u ∘ n) t := by
    filter_upwards [(hn y).continuousAt.eventually hu] with t ht
    exact ht.comp t (hn t)
  have hiu : Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (u ∘ n) y) := by
    change Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F)
      (L.toContinuousLinearMap ∘ (a ∘ n)) y)
    rw [mfderiv_comp y ((L.toContinuousLinearMap.contMDiff (n := ∞)).contMDiffAt.mdifferentiableAt
      (by norm_num)) ((ha.1.self_of_nhds.1.comp y (hn y)).mdifferentiableAt (by norm_num)),
      mfderiv_eq_fderiv,L.toContinuousLinearMap.hasFDerivAt.fderiv]
    change Function.Injective (L.comp D.toLinearMap)
    rw [hL]
    exact Function.injective_id
  obtain ⟨w,hw⟩ := inverse_of_inj rfl hs hiu
  refine ⟨w ∘ u,?_, hw.1.mono fun _ ht => ht.2⟩
  filter_upwards [hu,hu.self_of_nhds.continuousAt.eventually hw.2] with t ht ht'
  exact ht'.1.comp t ht

end

section
variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] {n : Y → X} {y : Y}

/-- Near a point with a unique lift all possible lifts lie in any
prescribed neighbourhood of that lift. -/
theorem lifts_near (hn : Continuous n) (hu : ∀ z, n z = n y → z = y)
    {Q : Y → Prop} (h : ∀ᶠ t in 𝓝 y, Q t) :
    ∀ᶠ x in 𝓝 (n y), ∀ t, n t = x → Q t := by
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp (eventually_iff.mp h)
  have hc := (ho.isClosed_compl.isCompact.image hn).isClosed
  have hne : n y ∉ n '' Uᶜ := by
    rintro ⟨t,ht,he⟩
    exact ht ((hu t he).symm ▸ hy)
  filter_upwards [hc.isOpen_compl.mem_nhds hne] with x hx
  intro t ht
  apply hU
  by_contra h'
  exact hx ⟨t,h',ht⟩

end

section
variable {I : Context} {A : Pointed I} {P : Parameters A}
abbrev Bmod (A : Pointed I) := BaseModel I.g (I.n+A.S.stab.ℓ)
abbrev Emod (A : Pointed I) := TotalModel I.g (I.n+A.S.stab.ℓ)
abbrev Par (P : Parameters A) := GWChartParameters P.N P.b
abbrev ZeroSet (P : Parameters A) := A.S.P.F.fibre (P.base 0)
abbrev forgetN (P : Parameters A) (p : Par P) (z : (presentation P).Riem p) :=
  (((presentation P).norm p).ν z).val

theorem vertical_inverse (P : Parameters A) (p : Par P) {x : A.S.P.T}
    (hx : A.S.P.F.proj x = P.base p) (hr : x ∈ regular A.S) :
    ∃ v : A.S.P.T → (presentation P).Riem p, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,ℂ) ∞ v y ∧
        (A.S.P.F.proj y = P.base p → forgetN P p (v y) = y) := by
  letI := A.S.P.geom.total
  letI := A.S.P.geom.total_hausdorff
  let N := (presentation P).norm p
  obtain ⟨z,hz⟩ := N.onto ⟨x,hx⟩
  have he : forgetN P p z = x := congrArg Subtype.val hz
  obtain ⟨v,hv,hl⟩ := immersion_inverse (X := A.S.P.T) (E := Emod A) (Y := (presentation P).Riem p) (F := ℂ) (n := forgetN P p) N.smooth (N.immersion z)
  have hu : ∀ w, forgetN P p w = forgetN P p z → w = z := by
    intro w hw
    exact (N.unique_lift z w (by change forgetN P p z ∈ _; rwa [he])
      (Subtype.ext hw.symm)).symm
  refine ⟨v,?_⟩
  rw [← he]
  filter_upwards [hv,lifts_near (X := A.S.P.T) (n := forgetN P p) N.smooth.continuous hu hl] with y hy hy'
  refine ⟨hy,fun h => ?_⟩
  obtain ⟨w,hw⟩ := N.onto ⟨y,h⟩
  have he' : forgetN P p w = y := congrArg Subtype.val hw
  have hg : v y = w := by simpa only [he'] using hy' w he'
  rwa [hg]

theorem local_collapse (P : Parameters A) {x : A.S.P.T}
    (hx : x ∈ ZeroSet P) (hr : x ∈ regular A.S) :
    ∃ f : A.S.P.T → A.S.P.T, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,Emod A) ∞ f y ∧
      (y ∈ ZeroSet P → f y = y) ∧ f y ∈ ZeroSet P := by
  obtain ⟨v,hv⟩ := vertical_inverse P 0 hx hr
  refine ⟨forgetN P 0 ∘ v,?_⟩
  filter_upwards [hv] with t ht
  exact ⟨(((presentation P).norm 0).smooth _).comp t ht.1,ht.2,
    (((presentation P).norm 0).ν (v t)).property⟩

theorem lift_smooth (P : Parameters A) (p : Par P)
    (f : PlaneCoord → (presentation P).Riem p) {z : PlaneCoord}
    (h : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,Emod A) ∞ (forgetN P p ∘ f) z)
    (hr : forgetN P p (f z) ∈ regular A.S) :
    ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ f z := by
  let N := (presentation P).norm p
  obtain ⟨v,hv⟩ := vertical_inverse P p (N.ν (f z)).property hr
  refine (hv.self_of_nhds.1.comp z h).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually hv,h.continuousAt.preimage_mem_nhds
    (A.S.P.geom.open_smooth.mem_nhds hr)] with y hy hy'
  exact N.unique_lift _ _ hy' (Subtype.ext (hy.2 (N.ν (f y)).property).symm)

end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! Coordinates from a central retraction, relative to the given marks. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {I : Context} {A : Pointed I} {P : Parameters A}

abbrev param (P : Parameters A) (x : A.S.P.T) := P.inv (A.S.P.F.proj x)

theorem dimensions (h : ChartOK P) :
    Module.finrank ℝ (Emod A) = Module.finrank ℝ (Par P × ℂ) := by
  simp only [Emod,TotalModel,Par,GWChartParameters,Module.finrank_prod,
    Module.finrank_pi_fintype,Complex.finrank_real_complex,Module.finrank_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have := h.1
  omega

theorem base_twins (h : ChartOK P) {p : Par P} (hp : p ∈ P.Ω) :
    Twins (Par P) (Bmod A) P.base P.inv p := by
  obtain ⟨_,ho,_,_,hi,hl,hf,hg⟩ := h
  constructor
  · filter_upwards [ho.mem_nhds hp] with q hq
    exact ⟨hf.contMDiffAt (ho.mem_nhds hq),hl hq⟩
  · filter_upwards [hi.mem_nhds (mem_image_of_mem P.base hp)] with q hq
    refine ⟨hg.contMDiffAt (hi.mem_nhds hq),?_⟩
    obtain ⟨t,ht,rfl⟩ := hq
    rw [hl ht]

theorem param_near (h : ChartOK P) {x : A.S.P.T} (hx : x ∈ ZeroSet P) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,Par P) ∞ (param P) y ∧
      P.base (param P y) = A.S.P.F.proj y := by
  have hf := A.S.P.geom.projection
  have ht := (hf x).continuousAt
  rw [ContinuousAt,show A.S.P.F.proj x = P.base 0 from hx] at ht
  filter_upwards [ht.eventually (base_twins h h.2.2.1).2] with y hy
  exact ⟨hy.1.comp y (hf y),hy.2⟩

theorem param_zero (h : ChartOK P) {x : A.S.P.T} (hx : x ∈ ZeroSet P) : param P x = 0 := by
  rw [param,show A.S.P.F.proj x = P.base 0 from hx]
  exact (base_twins h h.2.2.1).1.self_of_nhds.2

/-- A plane coordinate on the central fibre extended to a germ on the
total space. A prescribed smooth retraction may be inserted before it. -/
theorem plane_coordinate (P : Parameters A) {x : A.S.P.T}
    (hx : x ∈ ZeroSet P) (hr : x ∈ regular A.S) :
    ∃ (v : A.S.P.T → ℂ) (w : ℂ → A.S.P.T),
      (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,ℂ) ∞ v y ∧
        (y ∈ ZeroSet P → w (v y) = y)) ∧
      (∀ᶠ z in 𝓝 (v x), ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Emod A) ∞ w z) ∧
      (∀ z, w z ∈ ZeroSet P) := by
  obtain ⟨u,hu⟩ := vertical_inverse P 0 hx hr
  let a := chartAt ℂ (u x)
  let N := (presentation P).norm 0
  have ha := chart_twins (E := ℂ) (u x)
  refine ⟨a ∘ u,forgetN P 0 ∘ a.symm,?_,?_,fun z => (N.ν (a.symm z)).property⟩
  · filter_upwards [hu,hu.self_of_nhds.1.continuousAt.eventually ha.1] with t ht ht'
    refine ⟨ht'.1.comp t ht.1,fun hz => ?_⟩
    dsimp only [Function.comp_apply]
    rw [show a.symm (a (u t)) = u t from ht'.2]
    exact ht.2 hz
  · filter_upwards [ha.2] with z hz
    exact (N.smooth _).comp z hz.1

/-- A vertical coordinate with a left inverse on the central fibre pairs
with the original base coordinates to give a chart. -/
theorem coordinate_twins (hp : ChartOK P) {x : A.S.P.T}
    (hx : x ∈ ZeroSet P) (hr : x ∈ regular A.S)
    (v : A.S.P.T → ℂ) (w : ℂ → A.S.P.T)
    (hv : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,ℂ) ∞ v y ∧
      (y ∈ ZeroSet P → w (v y) = y))
    (hw : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Emod A) ∞ w (v x)) :
    ∃ g, Twins (Emod A) (Par P × ℂ) (fun y => (param P y,v y)) g x := by
  letI := A.S.P.geom.total
  let F : A.S.P.T → Par P × ℂ := fun t => (param P t,v t)
  have hF : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,Par P × ℂ) ∞ F t := by
    filter_upwards [param_near hp hx,hv] with t ht ht'
    exact ht.1.prod_mk_space ht'.1
  apply inverse_of_inj (dimensions hp) hF
  let G := A.S.P.F.proj
  have hG : (P.base ∘ Prod.fst) ∘ F =ᶠ[𝓝 x] G := (param_near hp hx).mono fun _ ht => ht.2
  have hb : ContMDiffAt 𝓘(ℝ,Par P × ℂ) 𝓘(ℝ,Bmod A) ∞ (P.base ∘ Prod.fst) (F x) :=
    (base_twins hp hp.2.2.1).1.self_of_nhds.1.comp_of_eq
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst) (param_zero hp hx)
  have hGF := hG.mfderiv_eq (I := 𝓘(ℝ,Emod A)) (I' := 𝓘(ℝ,Bmod A))
  rw [mfderiv_comp x (hb.mdifferentiableAt (by norm_num))
    (hF.self_of_nhds.mdifferentiableAt (by norm_num))] at hGF
  let N := (presentation P).norm 0
  obtain ⟨z,hz⟩ := N.onto ⟨x,hx⟩
  have hn : forgetN P 0 z = x := congrArg Subtype.val hz
  have he : (w ∘ Prod.snd) ∘ F ∘ forgetN P 0 =ᶠ[𝓝 z] forgetN P 0 := by
    have hc : ContinuousAt (forgetN P 0) z := (N.smooth z).continuousAt
    rw [ContinuousAt,hn] at hc
    filter_upwards [hc.eventually hv] with t ht
    exact ht.2 (N.ν t).property
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,Emod A))
  have hf : ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,Par P × ℂ) ∞ F (forgetN P 0 z) :=
    hn.symm ▸ hF.self_of_nhds
  have hw' : ContMDiffAt 𝓘(ℝ,Par P × ℂ) 𝓘(ℝ,Emod A) ∞ (w ∘ Prod.snd)
      ((F ∘ forgetN P 0) z) :=
    hw.comp_of_eq (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd) (by simp only [F, Function.comp_apply,hn])
  rw [mfderiv_comp z (hw'.mdifferentiableAt (by norm_num))
    ((hf.comp z (N.smooth z)).mdifferentiableAt (by norm_num)),
    mfderiv_comp z (hf.mdifferentiableAt (by norm_num))
      ((N.smooth z).mdifferentiableAt (by norm_num))] at hd
  intro a b hab
  have hg : mfderiv 𝓘(ℝ,Emod A) 𝓘(ℝ,Bmod A) G x (a - b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr ((DFunLike.congr_fun hGF a).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ,Par P × ℂ) 𝓘(ℝ,Bmod A) (P.base ∘ Prod.fst) (F x)) hab).trans
        (DFunLike.congr_fun hGF b)))
  have hspan := N.spans z (by change forgetN P 0 z ∈ _; rwa [hn])
  have hv' : (a - b : TangentSpace 𝓘(ℝ,Emod A) x) ∈
      A.S.P.F.vertical 𝓘(ℝ,Bmod A) 𝓘(ℝ,Emod A) (forgetN P 0 z) := by
    change mfderiv 𝓘(ℝ,Emod A) 𝓘(ℝ,Bmod A) G (forgetN P 0 z) (a - b) = 0
    rw [hn]; exact hg
  obtain ⟨t,ht⟩ := hspan _ hv'
  have hdt := DFunLike.congr_fun hd t
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply] at hdt
  change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Emod A) (forgetN P 0) z t = a-b at ht
  rw [ht,hn,map_sub,hab,sub_self,map_zero] at hdt
  exact sub_eq_zero.mp (ht.symm.trans hdt.symm)

theorem mark_collapse (P : Parameters A) (l : Fin (I.n + A.S.stab.ℓ)) :
    let x := A.S.P.F.mark l (P.base 0)
    ∃ s : A.S.P.T → A.S.P.T, ∀ᶠ t in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,Emod A) ∞ s t ∧ (t ∈ ZeroSet P → s t = t) ∧
      s t ∈ ZeroSet P ∧ (t = A.S.P.F.mark l (A.S.P.F.proj t) → s t = x) := by
  let x := A.S.P.F.mark l (P.base 0)
  have hx : x ∈ ZeroSet P := A.S.P.F.mark_section _ _
  obtain ⟨v,w,hv,hw,hz⟩ := plane_coordinate P hx (A.S.P.geom.marked_smooth _ _)
  let m := A.S.P.F.mark l ∘ A.S.P.F.proj
  have hm : ContMDiff 𝓘(ℝ,Emod A) 𝓘(ℝ,Emod A) ∞ m :=
    (A.S.P.geom.sections _).comp A.S.P.geom.projection
  have hmx (y) (hy : y ∈ ZeroSet P) : m y = x :=
    congrArg (A.S.P.F.mark l) (show A.S.P.F.proj y = P.base 0 from hy)
  have hmc := (hm x).continuousAt
  rw [ContinuousAt,hmx x hx] at hmc
  let f := fun y => v y - v (m y) + v x
  have hf : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,Emod A) 𝓘(ℝ,ℂ) ∞ f t := by
    filter_upwards [hv,hmc.eventually hv] with y hy hmy
    exact (hy.1.sub (hmy.1.comp y (hm y))).add contMDiffAt_const
  have hfc := hf.self_of_nhds.continuousAt
  have hfx : f x = v x := by simp [f,hmx x hx]
  rw [ContinuousAt,hfx] at hfc
  refine ⟨w ∘ f,?_⟩
  filter_upwards [hv,hf,hfc.eventually hw] with y hy ht hs
  refine ⟨hs.comp y ht,?_,hz _,?_⟩
  · intro hy'
    dsimp only [Function.comp_apply,f]
    rw [hmx y hy',sub_add_cancel,hy.2 hy']
  · intro hy'
    dsimp only [Function.comp_apply,f]
    rw [← show y = m y from hy',sub_self,zero_add,hv.self_of_nhds.2 hx]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! Joint openness of a supplied nodal chart, including its double point. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem open_image_chart {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    (chart : X → PartialHomeomorph X F) (hchart : ∀ x, x ∈ (chart x).source)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    {U : Set E} (ho : IsOpen U) {f : E → X} (hc : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  let n := Module.finrank ℝ E
  let a : (Fin n → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let b : F ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n,hd])
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  let c := chart (f x)
  have hx' : f x ∈ c.source := hchart _
  let W := U ∩ f ⁻¹' c.source
  have hw : IsOpen W := hc.isOpen_inter_preimage ho c.open_source
  let g := b ∘ c ∘ f ∘ a
  have hg : ContinuousOn g (a ⁻¹' W) :=
    b.continuous.comp_continuousOn (c.continuousOn.comp
      (hc.comp a.continuous.continuousOn (fun _ h => h.1)) (fun _ h => h.2))
  have hgi : InjOn g (a ⁻¹' W) := by
    intro y hy z hz e
    exact a.injective (hi hy.1 hz.1 (c.injOn hy.2 hz.2 (b.injective e)))
  have hgo := ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.isOpen_image_of_injOn
    (hw.preimage a.continuous) g hg hgi
  have hmem : b (c (f x)) ∈ g '' (a ⁻¹' W) := by
    refine ⟨a.symm x,?_,?_⟩
    · change a (a.symm x) ∈ W
      rw [a.apply_symm_apply]
      exact ⟨hx,hx'⟩
    · simp [g]
  have hbc : ContinuousAt (b ∘ c) (f x) := b.continuous.continuousAt.comp (c.continuousAt hx')
  filter_upwards [c.open_source.mem_nhds hx',hbc.preimage_mem_nhds (hgo.mem_nhds hmem)] with y hy hy'
  obtain ⟨z,hz,he⟩ := hy'
  exact ⟨a z,hz.1,c.injOn hz.2 hy (b.injective he)⟩

variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}

def changed (P : Parameters A) (j : Fin P.N) (q : Par P × ℂ × ℂ) : Par P :=
  (Function.update q.1.1 j (q.2.1 * q.2.2),q.1.2)

theorem changed_cont (j : Fin P.N) : Continuous (changed P j) := by
  apply Continuous.prod_mk _ (continuous_snd.comp continuous_fst)
  apply continuous_pi
  intro i
  by_cases h : i = j
  · subst i
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne h]
    fun_prop

theorem changed_fixed (j : Fin P.N) (p : Par P) (z : ℂ × ℂ) (h : z.1 * z.2 = p.1 j) :
    changed P j (p,z) = p := by simp [changed,h]

def tall (c : Disks P) (j : Fin P.N) (r : ℝ) : Set A.S.P.T :=
  {q | ∃ p ∈ P.Ω, ∃ z ∈ ann (p.1 j) r, (c.pair p j z).val = q}

/-- Add one auxiliary complex coordinate equal to the error in the node
equation. This gives a map of equal-dimensional manifolds on an open set.
The auxiliary coordinate is put back to zero after applying invariance of
domain, without discarding any of the original passive coordinates. -/
theorem tall_open (hp : ChartOK P) (hn : c.NodeAtlas) (j : Fin P.N) {r : ℝ} (hr : r ≤ 2) :
    IsOpen (tall c j r) := by
  let U : Set (Par P × ℂ × ℂ) :=
    {q | changed P j q ∈ P.Ω ∧ ‖q.2.1‖ < r ∧ ‖q.2.2‖ < r}
  have hU : IsOpen U :=
    (hp.2.1.preimage (changed_cont j)).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  let f : Par P × ℂ × ℂ → A.S.P.T × ℂ := fun q =>
    ((c.pair (changed P j q) j q.2).val,q.1.1 j - q.2.1 * q.2.2)
  have hsub (q) (hq : q ∈ U) : q.2 ∈ ann ((changed P j q).1 j) 2 :=
    ⟨by simp [changed],hq.2.1.trans_le hr,hq.2.2.trans_le hr⟩
  have hcont : ContinuousOn f U := by
    intro t ht
    refine Tendsto.prod_mk_nhds ((hn.1 j).2.continuousOn.comp
      ((changed_cont j).prod_mk continuous_snd).continuousOn (fun q hq => ⟨hq.1,hsub q hq⟩) t ht).tendsto ?_
    exact (show Continuous (fun q : Par P × ℂ × ℂ => q.1.1 j - q.2.1 * q.2.2) by fun_prop).continuousWithinAt
  have hleft (q) (hq : q ∈ U) :
      changed P j q = param P (f q).1 ∧ c.xy j (f q).1 = q.2 := by
    refine ⟨?_,(hn.2 _ hq.1).2.2 j |>.2.2.1 _ (hsub q hq)⟩
    have he : A.S.P.F.proj (f q).1 = P.base (changed P j q) := (c.pair _ j q.2).property
    rw [param,he]
    exact (hp.2.2.2.2.2.1 hq.1).symm
  have hinj : InjOn f U := by
    intro q hq t ht h
    have hz := (hleft q hq).2.symm.trans ((congrArg (fun u => c.xy j u.1) h).trans (hleft t ht).2)
    have he := (hleft q hq).1.trans ((congrArg (fun u => param P u.1) h).trans (hleft t ht).1.symm)
    have hs : q.1.1 j - q.2.1 * q.2.2 = t.1.1 j - t.2.1 * t.2.2 := congrArg Prod.snd h
    rw [hz] at hs
    refine Prod.ext (Prod.ext ?_ (show (changed P j q).2 = (changed P j t).2 from congrArg Prod.snd he)) hz
    funext i
    by_cases hi : i = j
    · subst i; exact sub_left_inj.mp hs
    · simpa only [changed,Function.update_of_ne hi] using congrArg (fun u => u.1 i) he
  have hd : Module.finrank ℝ (Par P × ℂ × ℂ) = Module.finrank ℝ (Emod A × ℂ) := by
    simp only [Module.finrank_prod,dimensions hp,add_assoc]
  have ho : IsOpen (f '' U) := open_image_chart (F := Emod A × ℂ)
    (fun x : A.S.P.T × ℂ => (chartAt (Emod A) x.1).prod (PartialHomeomorph.refl ℂ))
    (fun x => ⟨mem_chart_source (Emod A) x.1,mem_univ _⟩) hd hU hcont hinj
  have he : tall c j r = (fun x : A.S.P.T => (x,(0 : ℂ))) ⁻¹' (f '' U) := by
    ext x
    constructor
    · rintro ⟨p,hp',z,hz,rfl⟩
      have hm := changed_fixed j p z hz.1
      exact ⟨(p,z),⟨hm.symm ▸ hp',hz.2⟩,by dsimp only [f]; rw [hm,hz.1,sub_self]⟩
    · rintro ⟨q,hq,he⟩
      exact ⟨changed P j q,hq.1,q.2,⟨(hsub q hq).1,hq.2⟩,congrArg Prod.fst he⟩
  rw [he]
  exact ho.preimage (continuous_id.prod_mk continuous_const)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! Closed buffers for moving collar and disk charts. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev innerRadius : ℝ := Real.exp (-1)
abbrev coverRadius : ℝ := Real.exp (-1 / 4)
abbrev outerRadius : ℝ := Real.exp (1 / 4)
theorem radii : 0 < innerRadius ∧ innerRadius < coverRadius ∧ coverRadius < 1 ∧
    1 < outerRadius ∧ outerRadius < 2 := by
  refine ⟨Real.exp_pos _,Real.exp_lt_exp.mpr (by norm_num),
    Real.exp_lt_one_iff.mpr (by norm_num),Real.one_lt_exp_iff.mpr (by norm_num),?_⟩
  have h := Real.add_one_le_exp (-(1/4 : ℝ))
  rw [Real.exp_neg] at h
  have h' := (lt_inv_comm₀ (show (0:ℝ) < 1/2 by norm_num) (Real.exp_pos (1/4))).mp
    (show (1:ℝ)/2 < (Real.exp (1/4))⁻¹ by linarith)
  norm_num at h'
  exact h'

theorem disc_norm (y : PlaneCoord) : ‖disc y‖ = Real.exp (-(y 1)) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  let a := Real.exp (-(y 1))
  let t := 2 * Real.pi * y 0
  change a * Real.cos t * (a * Real.cos t) + -(a * Real.sin t) * -(a * Real.sin t) = a^2
  nlinarith [congrArg (fun x => a ^ 2 * x) (Real.sin_sq_add_cos_sq t)]

variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}

theorem param_pair (hp : ChartOK P) {p : Par P} (hu : p ∈ P.Ω)
    (c : Disks P) (j : Fin P.N) (z : ℂ × ℂ) : param P (c.pair p j z).val = p := by
  rw [param,show A.S.P.F.proj (c.pair p j z).val = P.base p from (c.pair p j z).property]
  exact hp.2.2.2.2.2.1 hu

theorem middle_iff (hp : ChartOK P) {p : Par P} (hu : p ∈ P.Ω) {r : ℝ}
    {q : (presentation P).C p} :
    q ∈ c.middle p r ↔ q.val ∈ ⋃ j, tall c j r := by
  constructor
  · rintro ⟨j,z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨j,p,hu,z,hz,rfl⟩
  · intro h
    obtain ⟨j,u,hu',z,hz,he⟩ := mem_iUnion.mp h
    have hq : param P q.val = p := by
      rw [param,show A.S.P.F.proj q.val = P.base p from q.property]
      exact hp.2.2.2.2.2.1 hu
    have he' : u = p := (param_pair hp hu' c j z).symm.trans ((congrArg (param P) he).trans hq)
    subst u
    exact ⟨j,z,hz,Subtype.ext he⟩

def outside (c : Disks P) (r : ℝ) : Set A.S.P.T :=
  ZeroSet P \ (⋃ j, tall c j r)

theorem compact_outside (hp : ChartOK P) (hn : c.NodeAtlas) {r : ℝ} (hr : r ≤ 2) :
    IsCompact (outside c r) :=
  (A.S.P.proper {P.base 0} isCompact_singleton).diff (isOpen_iUnion fun j =>
    tall_open hp hn j hr)

theorem compact_core (hp : ChartOK P) (hn : c.NodeAtlas) {p : Par P} (hu : p ∈ P.Ω) :
    IsCompact (c.core p) := by
  haveI : CompactSpace ((presentation P).C p) :=
    isCompact_iff_compactSpace.mp (A.S.P.proper {P.base p} isCompact_singleton)
  have he : c.middle p 1 = Subtype.val ⁻¹' (⋃ j, tall c j 1) :=
    Set.ext fun _ => middle_iff hp hu
  unfold Cover.core
  rw [he]
  exact ((isOpen_iUnion (fun j => tall_open hp hn j (by norm_num : (1:ℝ) ≤ 2))).preimage
    continuous_subtype_val).isClosed_compl.isCompact

theorem reg_outside (hp : ChartOK P) (hn : c.NodeAtlas) {r : ℝ} (hr : 0 < r) :
    outside c r ⊆ regular A.S := by
  intro x hx
  by_contra h
  obtain ⟨j,hj,he⟩ := ((hn.2 0 hp.2.2.1).1 ⟨x,hx.1⟩).mp h
  exact hx.2 (mem_iUnion.mpr ⟨j,0,hp.2.2.1,0,by simp [ann,hj,hr],congrArg Subtype.val he.symm⟩)

theorem move_middle (hp : ChartOK P) (hn : c.NodeAtlas) {r : ℝ} (hr : r ≤ 2)
    {Q : A.S.P.T → Prop} (h : ∀ x ∈ outside c r, ∀ᶠ y in 𝓝 x, Q y) :
    ∀ᶠ p in 𝓝 (0 : Par P), ∀ q : (presentation P).C p, q ∉ c.middle p r → Q q.val := by
  letI := A.S.P.geom.base_hausdorff
  letI : LocallyCompactSpace A.S.P.B := ChartedSpace.locallyCompactSpace (Bmod A) _
  let G := (⋃ j, tall c j r) ∪ interior {x | Q x}
  have ho : IsOpen G := (isOpen_iUnion fun j => tall_open hp hn j hr).union isOpen_interior
  have hZ : ZeroSet P ⊆ G := by
    intro x hx
    by_cases ht : x ∈ ⋃ j, tall c j r
    · exact Or.inl ht
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (h x ⟨hx,ht⟩))
  obtain ⟨B,hb,hB⟩ := exists_compact_mem_nhds (P.base 0)
  have hc := (((A.S.P.proper B hb).diff ho).image A.S.P.F.proj_continuous).isClosed
  have h0 : P.base 0 ∉ A.S.P.F.proj '' ((A.S.P.F.proj ⁻¹' B) \ G) := by
    rintro ⟨x,hx,he⟩
    exact hx.2 (hZ he)
  have hm := (base_twins hp hp.2.2.1).1.self_of_nhds.1.continuousAt
  filter_upwards [hp.2.1.mem_nhds hp.2.2.1,hm.preimage_mem_nhds hB,
    hm.preimage_mem_nhds (hc.isOpen_compl.mem_nhds h0)] with p hu hB' hc'
  intro q hq
  have he : A.S.P.F.proj q.val = P.base p := q.property
  have hg : q.val ∈ G := by
    by_contra hg
    exact hc' ⟨q.val,⟨show A.S.P.F.proj q.val ∈ B by rw [he]; exact hB',hg⟩,he⟩
  exact show q.val ∈ {x | Q x} from interior_subset (hg.resolve_left (mt (middle_iff hp hu).mpr hq))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

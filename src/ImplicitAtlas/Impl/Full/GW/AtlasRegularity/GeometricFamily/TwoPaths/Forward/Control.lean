import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {I : Context} {g : G I}

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

/-- Smooth central map in the ordinary complex disc, including the node itself. -/
def branch (g : G I) (j : Fin g.D.N) (b : Bool) (z : ℂ) : I.X :=
  g.u 0 (g.c.pair 0 j (inc b z))

theorem branch_smooth (hg0 : g.Good) (j : Fin g.D.N) (b : Bool) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (branch g j b) (Metric.ball 0 2) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
  let d := g.c
  let u0 := g.u 0
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h01 : ∀ j : Fin g.D.N, (0 : g.D.P).1 j = 0 := fun _ => rfl
  have hU0 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun z => u0 ((g.D.norm 0).ν z)) :=
    (hg0.2.2.2.2.1.2.2 0 h0Ω).1
  obtain ⟨hNglob,hNloc⟩ := hg0.2.2.1
  have hpairc : ∀ p ∈ g.D.Ω, ∀ j : Fin g.D.N,
      ContinuousOn (fun q : ℂ × ℂ => d.pair p j q) (ann (p.1 j) 2) := by
    intro p hp' j
    have h2 : ContinuousOn (fun q : ℂ × ℂ => (d.pair p j q).val) (ann (p.1 j) 2) :=
      (hNglob j).2.continuousOn.comp (continuous_const.prod_mk continuous_id).continuousOn
        (fun q hq => ⟨hp', hq⟩)
    exact continuousOn_iff_continuous_restrict.mpr
      (continuous_induced_rng.mpr (continuousOn_iff_continuous_restrict.mp h2))
  intro t ht
  have ht2 : ‖t‖ < 2 := mem_ball_zero_iff.mp ht
  let N0 := g.D.norm 0
  have hQ : IsOpen (d.pair 0 j '' ann 0 2) := ((hNloc 0 h0Ω).2.2 j).2.1
  have hgP : ∀ w ∈ ann 0 2, d.xy j (d.pair 0 j w).val = w := ((hNloc 0 h0Ω).2.2 j).2.2.1
  have hg : ContinuousOn (fun q : g.D.C 0 => d.xy j q.val)
      (d.pair 0 j '' ann 0 2) :=
    (hNglob j).1.continuousOn.comp continuous_subtype_val.continuousOn
      (by rintro q ⟨w, hw', rfl⟩; exact ⟨0, h0Ω, w, hw', rfl⟩)
  have hP0 : ContinuousOn (fun w => d.pair 0 j w) (ann 0 2) := hpairc 0 h0Ω j
  have hfib : (N0.ν ⁻¹' {d.pair 0 j 0}).Finite := by
    have hns : (d.pair 0 j 0).val ∉ g.D.reg :=
      ((hNloc 0 h0Ω).1 (d.pair 0 j 0)).mpr ⟨j, h01 j, rfl⟩
    obtain ⟨z1, z2, _, hz12⟩ := N0.two_lifts _ hns
    exact (Set.toFinite {z1, z2}).subset (fun q hq => (hz12 q).mp hq)
  obtain ⟨ζ, hζ, haxis⟩ := one_axis N0.ν N0.continuous N0.onto (fun w => d.pair 0 j w)
    (fun q => d.xy j q.val) hQ hg hgP hP0 hfib b t ht2
  set O : Set N0.surface.carrier := N0.ν ⁻¹' (d.pair 0 j '' ann 0 2) with hOdef
  have hO : IsOpen O := hQ.preimage N0.continuous
  have hm : inc b t ∈ ann 0 2 := inc_mem ht2
  have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
  have hgzs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) ∞ (fun z => d.xy j (N0.ν z).val) O :=
    (hNglob j).1.comp N0.smooth.contMDiffOn (by
      rintro z ⟨w, hw', e⟩; exact ⟨0, h0Ω, w, hw', congrArg Subtype.val e⟩)
  set f : N0.surface.carrier → ℂ := fun z => cmp b (d.xy j (N0.ν z).val) with hfdef
  have hfs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f O :=
    (contDiff_cmp b).contMDiff.comp_contMDiffOn hgzs
  have hfζ : f ζ = t := by
    change cmp b (d.xy j (N0.ν ζ).val) = t
    rw [hζ, hgP _ hm, cmp_inc]
  have hPb : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞
      (fun s => (d.pair 0 j (inc b s)).val) (Metric.ball 0 2) := by
    have h1 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,GWChartParameters g.D.N g.D.b × (ℂ × ℂ)) ∞
        (fun s : ℂ => ((0 : GWChartParameters g.D.N g.D.b), inc b s)) :=
      (contDiff_const.prod (contDiff_inc b)).contMDiff
    exact (hNglob j).2.comp h1.contMDiffOn
      (fun s hs => ⟨h0Ω, inc_mem (mem_ball_zero_iff.mp hs)⟩)
  have heq : (fun z => (N0.ν z).val) =ᶠ[𝓝 ζ] (fun s => (d.pair 0 j (inc b s)).val) ∘ f := by
    filter_upwards [hO.mem_nhds hζO, haxis] with z hzO hz0
    obtain ⟨w, hw', e⟩ := hzO
    have hgw : d.xy j (N0.ν z).val = w := by rw [← e]; exact hgP w hw'
    have hzero : cmp (!b) w = 0 := by
      rw [← hgw]; exact hz0
    change (N0.ν z).val = (d.pair 0 j (inc b (cmp b (d.xy j (N0.ν z).val)))).val
    rw [hgw, inc_cmp hzero, e]
  have hfd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ :=
    (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
  have hPd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
      (fun s => (d.pair 0 j (inc b s)).val) (f ζ) := by
    have hmem : f ζ ∈ Metric.ball (0:ℂ) 2 := by rw [hfζ]; exact ht
    exact (hPb.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) := by
    intro v w e
    apply N0.immersion ζ
    have e1 := heq.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)))
    have e2 := mfderiv_comp ζ hPd hfd
    rw [e2] at e1
    have ev := DFunLike.congr_fun e1 v
    have ew := DFunLike.congr_fun e1 w
    exact ev.trans ((congrArg _ e).trans ew.symm)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) := by
    refine ⟨hinj, ?_⟩
    have key : ∀ F' : ℂ →L[ℝ] ℂ, Function.Injective F' → Function.Surjective F' :=
      fun F' h => LinearMap.surjective_of_injective (f := F'.toLinearMap) h
    exact key (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) hinj
  obtain ⟨k, hk, hkx, hfk, _⟩ := local_inverse (E := ℂ) (F := ℂ) hO hζO hfs hbij
  rw [hfζ] at hk hkx hfk

  have hsmooth : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun s => u0 (N0.ν (k s))) t :=
    (hU0.contMDiffAt (x := k t)).comp t hk
  have hev : branch g j b =ᶠ[𝓝 t] fun s => u0 (N0.ν (k s)) := by
    have hkO : ∀ᶠ s in 𝓝 t, k s ∈ O ∧ cmp (!b) (d.xy j (N0.ν (k s)).val) = 0 := by
      have h1 : Tendsto k (𝓝 t) (𝓝 ζ) := by
        have := hk.continuousAt.tendsto
        rwa [hkx] at this
      exact h1.eventually
        (Filter.Eventually.and (show ∀ᶠ z in 𝓝 ζ, z ∈ O from hO.mem_nhds hζO) haxis)
    filter_upwards [hkO, hfk] with s hs hfs'
    obtain ⟨⟨w, hw', e⟩, hz0⟩ := hs
    have hgw : d.xy j (N0.ν (k s)).val = w := by rw [← e]; exact hgP w hw'
    have hzero : cmp (!b) w = 0 := by
      rw [← hgw]; exact hz0
    have hcs : cmp b w = s := by
      rw [← hgw]; exact hfs'
    have hν : N0.ν (k s) = d.pair 0 j (inc b s) := by
      have hinc : inc b s = w := by rw [← hcs]; exact inc_cmp hzero
      rw [hinc]
      exact e.symm

    change u0 (d.pair 0 j (inc b s)) = u0 (N0.ν (k s))
    rw [hν]
  exact (hsmooth.congr_of_eventuallyEq hev).contMDiffWithinAt

def loop (g : G I) (j : Fin g.D.N) (b : Bool)
    (r l : Fin (Module.finrank ℝ I.V)) (p : ℂ × ℝ) : ℝ :=
  let n := g.node j
  let u := branch g j b p.1
  let t := g.tube.exp n (g.blend.χ p.2 • g.tube.log n u)
  let v := (g.nodeFrame j).symm (Pi.single l 1)
  g.nodeFrame j (g.tube.pt t n (g.tube.pt u t (g.tube.pt n u v))) r -
    (Pi.single l (1:ℝ) : I.R) r

theorem tube_diagonal (hg : g.Good) (x : I.X) :
    (x,x) ∈ g.tube.target ∧ g.tube.log x x = 0 := by
  have h := hg.2.2.2.1.2.2.2.2.2.2.1 _ (hg.2.2.2.1.2.2.2.2.2.1 x).1
  change (x,g.tube.exp x 0) ∈ g.tube.target ∧ g.tube.log x (g.tube.exp x 0) = 0 at h
  rwa [(hg.2.2.2.1.2.2.2.2.2.1 x).2.1] at h

theorem branch_zero (g : G I) (j : Fin g.D.N) (b : Bool) :
    branch g j b 0 = g.node j := by unfold branch; rw [inc_zero]

theorem loop_zero (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    (r l : Fin (Module.finrank ℝ I.V)) (t : ℝ) :
    loop g j b r l (0,t) = 0 := by
  have h := hg.2.2.2.1.2.2.2.2.2.1 (g.node j)
  simp only [loop,branch_zero,(tube_diagonal hg _).2,smul_zero,h.2.1,h.2.2.2,
    LinearEquiv.apply_symm_apply,sub_self]

theorem loop_smooth (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    (r l : Fin (Module.finrank ℝ I.V)) (s : ℝ) :
    ContDiffAt ℝ ∞ (loop g j b r l) (0,s) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  let p : ℂ × ℝ := (0,s)
  let n := g.node j
  let u := fun z : ℂ × ℝ => branch g j b z.1
  let a := fun z : ℂ × ℝ => g.blend.χ z.2 • g.tube.log n (u z)
  let t := fun z : ℂ × ℝ => g.tube.exp n (a z)
  let v := (g.nodeFrame j).symm (Pi.single l 1)
  have hu0 : u p = n := branch_zero g j b
  have hdiag := tube_diagonal hg n
  have ha0 : a p = 0 := by simp only [a,hu0,hdiag.2,smul_zero]
  have ht0 : t p = n := by unfold t; rw [ha0, (hg.2.2.2.1.2.2.2.2.2.1 n).2.1]
  have hu : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,I.V) ∞ u p :=
    ((branch_smooth hg j b).contMDiffAt (Metric.isOpen_ball.mem_nhds
      (show p.1 ∈ Metric.ball (0:ℂ) 2 by simp [p]))).comp p (contDiff_fst.contMDiff.contMDiffAt)
  obtain ⟨hTs,hTt,hTexp,hTlog,hTpt,hT0,_⟩ := hg.2.2.2.1
  have hlog : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,I.V) ∞
      (fun z => g.tube.log n (u z)) p := by
    apply (fibre_iff n _ p).mp
    have hmem : (n,u p) ∈ g.tube.target := by rw [hu0]; exact hdiag.1
    have hp : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V)) ∞
        (fun z => (n,u z)) p := contMDiffAt_const.prod_mk hu
    have hres := (hTlog.contMDiffAt (hTt.mem_nhds hmem)).comp p hp
    exact hres
  have hasm : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,I.V) ∞ a p :=
    contMDiffAt_iff_contDiffAt.mpr (((g.blend.smooth.comp contDiff_snd).contDiffAt).smul
      (contMDiffAt_iff_contDiffAt.mp hlog))
  have ht : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,I.V) ∞ t p := by
    have hmem : (⟨n,a p⟩ : I.TX) ∈ g.tube.source := by rw [ha0]; exact (hT0 n).1
    have hres := (hTexp.contMDiffAt (hTs.mem_nhds hmem)).comp p ((fibre_iff n a p).mpr hasm)
    exact hres
  have hopen : IsOpen {z : I.TX × I.X | (z.1.1,z.2) ∈ g.tube.target} :=
    by
      apply hTt.preimage (f := fun z : I.TX × I.X => (z.1.1,z.2))
      have hπ : Continuous (fun z : I.TX => z.1) := FiberBundle.continuous_proj ..
      exact (hπ.comp continuous_fst).prod_mk continuous_snd
  let γ₁ := fun z : ℂ × ℝ => (⟨u z, g.tube.pt n (u z) v⟩ : I.TX)
  have hγ₁ : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,I.V).tangent ∞ γ₁ p := by
    have hm : (n,u p) ∈ g.tube.target := by rw [hu0]; exact hdiag.1
    exact (hTpt.contMDiffAt (hopen.mem_nhds (x := ((⟨n,v⟩ : I.TX),u p)) hm)).comp p
      ((contMDiffAt_const (c := (⟨n,v⟩ : I.TX))).prod_mk hu)
  let γ₂ := fun z : ℂ × ℝ => (⟨t z, g.tube.pt (u z) (t z) (γ₁ z).2⟩ : I.TX)
  have hγ₂ : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,I.V).tangent ∞ γ₂ p := by
    have hm : (u p,t p) ∈ g.tube.target := by rw [hu0,ht0]; exact hdiag.1
    exact (hTpt.contMDiffAt (hopen.mem_nhds (x := (γ₁ p,t p)) hm)).comp p (hγ₁.prod_mk ht)
  have hγ₃ : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,I.V) ∞
      (fun z => g.tube.pt (t z) n (γ₂ z).2) p := by
    apply (fibre_iff n _ p).mp
    have hm : (t p,n) ∈ g.tube.target := by rw [ht0]; exact hdiag.1
    have hp : ContMDiffAt 𝓘(ℝ,ℂ × ℝ) (𝓘(ℝ,I.V).tangent.prod 𝓘(ℝ,I.V)) ∞
        (fun z => (γ₂ z,n)) p := hγ₂.prod_mk contMDiffAt_const
    have hres := (hTpt.contMDiffAt (hopen.mem_nhds (x := (γ₂ p,n)) hm)).comp p hp
    exact hres
  have hframe : ContDiff ℝ ∞ (g.nodeFrame j) :=
    (LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap).contDiff
  have hproj : ContDiff ℝ ∞ (fun v : I.R => v r) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ) r).contDiff
  exact (((hproj.comp hframe).contDiffAt).comp p
    (contMDiffAt_iff_contDiffAt.mp hγ₃)).sub contDiffAt_const



theorem smooth_word_parameter {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → PlaneCoord → ℝ} {p : P} {y : PlaneCoord}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (p,y)) (w : List (Fin 2)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun x => dirDerivWord w (f x))) (p,y) := by
  induction w with
  | nil => exact h
  | cons d w ih =>
    let F := fun q : P × PlaneCoord => dirDerivWord w (f q.1)
    have ha : ContDiffAt ℝ ∞ (Function.uncurry F) ((p,y),y) := by
      have hc : ContDiffAt ℝ ∞ (fun q : (P × PlaneCoord) × PlaneCoord => (q.1.1,q.2))
          ((p,y),y) := by fun_prop
      exact ih.comp ((p,y),y) hc
    have hd : ContDiffAt ℝ ∞ (fun q : P × PlaneCoord => fderiv ℝ (F q) q.2) (p,y) :=
      ContDiffAt.fderiv (f := F) (g := Prod.snd) ha contDiffAt_snd (by simp)
    exact hd.clm_apply (contDiffAt_const (c := planeDir d))

theorem local_word_congr {f g : PlaneCoord → ℝ} {y : PlaneCoord}
    (h : f =ᶠ[𝓝 y] g) (w : List (Fin 2)) :
    dirDerivWord w f =ᶠ[𝓝 y] dirDerivWord w g := by
  induction w with
  | nil => exact h
  | cons d w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with z hz
    simp only [dirDerivWord,hz]

theorem parameter_bound {F : ℂ × ℝ → ℝ}
    (hs : ∀ t : ℝ, ContDiffAt ℝ ∞ F (0,t)) (hz : ∀ t : ℝ, F (0,t) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖ < r → |F (z,t)| ≤ C * ‖z‖ := by
  classical
  have he : ∀ t : ℝ, ∃ K : NNReal, ∃ r : ℝ, 0 < r ∧
      LipschitzOnWith K F (Metric.ball ((0:ℂ),t) r) := by
    intro t
    obtain ⟨K,U,hU,hK⟩ := ((hs t).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨K,r,hr,hK.mono hsub⟩
  choose K r hr hK using he
  obtain ⟨s,_,hs'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_nhds_subcover
    (fun t => Metric.ball t (r t)) (fun t _ => Metric.ball_mem_nhds t (hr t))
  have hsn : s.Nonempty := by
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (hs' (Set.left_mem_Icc.mpr zero_le_one))
    obtain ⟨ht',_⟩ := Set.mem_iUnion.mp ht
    exact ⟨t,ht'⟩
  obtain ⟨t₀,ht₀,hmin⟩ := Finset.exists_min_image s r hsn
  refine ⟨∑ t ∈ s, (K t : ℝ), by positivity, r t₀, hr t₀, ?_⟩
  intro t ht z hz'
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (hs' ht)
  obtain ⟨hu',htu⟩ := Set.mem_iUnion.mp hu
  have hd : dist t u < r u := htu
  have hzu : (z,t) ∈ Metric.ball ((0:ℂ),u) (r u) := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right]
    exact max_lt (hz'.trans_le (hmin _ hu')) hd
  have h0u : ((0:ℂ),t) ∈ Metric.ball ((0:ℂ),u) (r u) := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_self]
    exact max_lt (hr _) hd
  have hbound := (hK u).dist_le_mul (z,t) hzu (0,t) h0u
  rw [hz t, dist_zero_right, Real.norm_eq_abs, Prod.dist_eq,dist_zero_right,dist_self,
    max_eq_left (norm_nonneg _)] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun t _ => NNReal.coe_nonneg (K t)) hu') (norm_nonneg _))


theorem word_zero (w : List (Fin 2)) (x : PlaneCoord) :
    dirDerivWord w (fun _ => (0:ℝ)) x = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [dirDerivWord,show dirDerivWord w (fun _ => (0:ℝ)) = fun _ => 0 from funext ih]
    simp

theorem word_add {f g : PlaneCoord → ℝ} {U : Set PlaneCoord} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (w : List (Fin 2))
    {x : PlaneCoord} (hx : x ∈ U) :
    dirDerivWord w (fun y => f y + g y) x = dirDerivWord w f x + dirDerivWord w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    have he : dirDerivWord w (fun y => f y + g y) =ᶠ[𝓝 x]
        fun y => dirDerivWord w f y + dirDerivWord w g y := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact ih hy
    have hdf := ((contDiffOn_dirDerivWord ho hf w).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)
    have hdg := ((contDiffOn_dirDerivWord ho hg w).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)
    simp only [dirDerivWord,he.fderiv_eq, (hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv,
      ContinuousLinearMap.add_apply]

theorem word_shift {f : PlaneCoord → ℝ} {U : Set PlaneCoord} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (w : List (Fin 2)) (y : PlaneCoord)
    {x : PlaneCoord} (hx : y + x ∈ U) :
    dirDerivWord w (fun z => f (y+z)) x = dirDerivWord w f (y+x) := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    have he : dirDerivWord w (fun z => f (y+z)) =ᶠ[𝓝 x]
        fun z => dirDerivWord w f (y+z) := by
      filter_upwards [(continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (ho.mem_nhds hx)] with z hz
      exact ih hz
    have hd := (((contDiffOn_dirDerivWord ho hf w).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
    have hc : HasFDerivAt (fun z => y+z) (ContinuousLinearMap.id ℝ PlaneCoord) x :=
      (hasFDerivAt_id x).const_add y
    have hh := (hd.comp x hc).fderiv
    simp only [dirDerivWord,he.fderiv_eq (𝕜 := ℝ)]
    change fderiv ℝ ((dirDerivWord w f) ∘ (fun z => y+z)) x _ = _
    rw [hh]
    rfl

def signPlane (b : Bool) (x : PlaneCoord) : PlaneCoord := if b then x else -x

theorem signPlane_zero (b : Bool) : signPlane b 0 = 0 := by cases b <;> simp [signPlane]

theorem disc_mul (x y : PlaneCoord) : disc (x + y) = disc x * disc y := by
  rw [ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic.disc_eq,
      ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic.disc_eq,
      ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic.disc_eq,
      ← Complex.exp_add]
  simp only [PiLp.add_apply,neg_add,Complex.ofReal_add,Complex.ofReal_neg]
  congr 1
  push_cast
  ring

theorem smooth_disc : ContDiff ℝ ∞ disc := by
  rw [show disc = _ from funext
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic.disc_eq]
  have h₀ : ContDiff ℝ ∞ (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h₁ : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have ho : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact Complex.contDiff_exp.comp ((ho.comp h₁.neg).add
    ((ho.comp (contDiff_const.mul h₀).neg).mul contDiff_const))

/-- Translate a cylindrical window to the origin, allowing both orientations. -/
def window (F : ℂ × ℝ → ℝ) (b : Bool) (p : ℂ × ℝ) (x : PlaneCoord) :=
  F (p.1 * disc (signPlane b x), p.2 - signPlane b x 1)

theorem window_bound {F : ℂ × ℝ → ℝ}
    (hs : ∀ t : ℝ, ContDiffAt ℝ ∞ F (0,t)) (hz : ∀ t : ℝ, F (0,t) = 0)
    (b : Bool) (w : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖ < r →
        |dirDerivWord w (window F b (z,t)) 0| ≤ C * ‖z‖ := by
  let L := fun p => dirDerivWord w (window F b p) 0
  have hL : ∀ t : ℝ, ContDiffAt ℝ ∞ L (0,t) := by
    intro t
    let G := fun q : (ℂ × ℝ) × PlaneCoord =>
      (q.1.1 * disc (signPlane b q.2), q.1.2 - signPlane b q.2 1)
    have hσ : ContDiff ℝ ∞ (signPlane b) := by
      cases b
      · exact contDiff_id.neg
      · exact contDiff_id
    have hp : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hG : ContDiff ℝ ∞ G :=
      ((contDiff_fst.comp contDiff_fst).mul (smooth_disc.comp (hσ.comp contDiff_snd))).prod
        ((contDiff_snd.comp contDiff_fst).sub (hp.comp (hσ.comp contDiff_snd)))
    have hF : ContDiffAt ℝ ∞ F (G ((0,t),0)) := by
      simp only [G,zero_mul,signPlane_zero,PiLp.zero_apply,sub_zero]; exact hs t
    have hW : ContDiffAt ℝ ∞ (Function.uncurry (window F b)) ((0,t),0) :=
      hF.comp _ hG.contDiffAt
    have haux : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ => (x,(0 : PlaneCoord))) (0,t) :=
      (contDiff_id.prod contDiff_const).contDiffAt
    exact (smooth_word_parameter hW w).comp (f := fun x : ℂ × ℝ => (x,(0:PlaneCoord))) (0,t) haux
  have h0 : ∀ t : ℝ, L (0,t) = 0 := by
    intro t
    have heq : window F b (0,t) = fun _ => 0 := by
      ext x; simp only [window,zero_mul,hz]
    unfold L; rw [heq,word_zero]
  exact parameter_bound hL h0


def side (a : ℂ) (b : Bool) (x : PlaneCoord) := if b then x else seam a x

theorem side_add (a : ℂ) (b : Bool) (x z : PlaneCoord) :
    side a b (x+z) = side a b x + signPlane b z := by
  cases b
  · simp only [side,signPlane,Bool.false_eq_true,↓reduceIte,seam_eq_sub]
    abel
  · rfl

theorem side_smooth (a : ℂ) (b : Bool) : ContDiff ℝ ∞ (side a b) := by
  cases b
  · change ContDiff ℝ ∞ (seam a)
    rw [show seam a = _ from funext (seam_eq_sub a)]
    exact contDiff_const.sub contDiff_id
  · exact contDiff_id

theorem side_strip (a : ℂ) (b : Bool) {x : PlaneCoord}
    (hx : x ∈ (PieceKind.bubbleNeck (length a)).region.strip) :
    0 < side a b x 1 ∧ side a b x 1 < 6 * length a ∧
    (PieceKind.bubbleNeck (length a)).region.distance x ≤ side a b x 1 := by
  have h1 : 0 < x 1 := hx.1
  have h2 : x 1 < 6 * length a := hx.2
  cases b
  · simp only [side,Bool.false_eq_true,↓reduceIte,seam_apply_one,PieceKind.region,
      CylinderRegion.distance,sub_zero]
    exact ⟨by linarith,by linarith,min_le_right _ _⟩
  · exact ⟨h1,h2,by simp only [PieceKind.region,CylinderRegion.distance,sub_zero]; exact min_le_left _ _⟩

def cutModel (g : G I) (v : ℝ) (b : Bool) (t : ℝ) (x : PlaneCoord) :=
  g.blend.χ (t - signPlane b x 1) * v

theorem cut_bound (g : G I) (v : ℝ) (b : Bool) (w : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |dirDerivWord w (cutModel g v b t) 0| ≤ C := by
  let F := fun t => dirDerivWord w (cutModel g v b t) 0
  have hσ : ContDiff ℝ ∞ (signPlane b) := by
    cases b
    · exact contDiff_id.neg
    · exact contDiff_id
  have hp : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have h : ContDiff ℝ ∞ (Function.uncurry (cutModel g v b)) :=
    (g.blend.smooth.comp (contDiff_fst.sub (hp.comp (hσ.comp contDiff_snd)))).mul contDiff_const
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have ha : ContDiffAt ℝ ∞ (fun s : ℝ => (s,(0 : PlaneCoord))) t :=
      (contDiff_id.prod contDiff_const).contDiffAt
    exact ((smooth_word_parameter (f := cutModel g v b) (p := t) (y := 0) h.contDiffAt w).comp
      t ha).continuousAt
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C |dirDerivWord w (fun _ => v) 0|, le_max_of_le_right (abs_nonneg _), ?_⟩
  intro t
  have hcoord : Continuous (fun x => t - signPlane b x 1) :=
    continuous_const.sub (hp.continuous.comp hσ.continuous)
  by_cases hl : t < 0
  · have he : cutModel g v b t =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hcoord.continuousAt.eventually (gt_mem_nhds
        (show t - signPlane b 0 1 < 0 by simpa [signPlane_zero] using hl))] with x hx
      unfold cutModel
      rw [g.blend.zero_of_nonpos _ (le_of_lt hx),zero_mul]
    rw [(local_word_congr he w).self_of_nhds,word_zero,abs_zero]
    exact le_max_of_le_right (abs_nonneg _)
  by_cases hr : 1 < t
  · have he : cutModel g v b t =ᶠ[𝓝 0] fun _ => v := by
      filter_upwards [hcoord.continuousAt.eventually (lt_mem_nhds
        (show 1 < t - signPlane b 0 1 by simpa [signPlane_zero] using hr))] with x hx
      unfold cutModel
      rw [g.blend.one_of_one_le _ (le_of_lt hx),one_mul]
    rw [(local_word_congr he w).self_of_nhds]
    exact le_max_right _ _
  exact le_max_of_le_left (by simpa only [Real.norm_eq_abs] using hC t ⟨le_of_not_gt hl,le_of_not_gt hr⟩)


/-- Error of the side multiplier compared with scalar cutoff in the node frame. -/
def errorSide (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool)
    (i l : Fin (Module.finrank ℝ I.V)) (y : PlaneCoord) : ℝ :=
  coeffSide g p false j b (side (p.1 j) b y) i l -
    g.blend.χ (4 * length (p.1 j) - side (p.1 j) b y 1) * (Pi.single l (1:ℝ) : I.R) i

theorem old_target (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : 0 < y 1) :
    (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy.le, Or.inl rfl⟩
  have ht := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j,g.flat 0 j b (y 1,y 0)⟩ hu0.2.1).1
  rw [hu0.1]; exact ht

theorem side_zero (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    (i l : Fin (Module.finrank ℝ I.V)) {x : PlaneCoord}
    (hx : x ∈ (PieceKind.bubbleNeck (length (p.1 j))).region.strip)
    (ht : length (p.1 j) - side (p.1 j) b x 1 ∉ Set.Icc (0:ℝ) 1) :
    errorSide g p j b i l x = 0 := by
  set a := p.1 j
  set S := length a
  set y := side a b x
  obtain ⟨hy,hy',_⟩ := side_strip a b hx
  have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  change S - y 1 ∉ Set.Icc (0:ℝ) 1 at ht
  change 0 < y 1 at hy
  change y 1 < 6*S at hy'
  change coeffSide g p false j b y i l - g.blend.χ (4*S-y 1) * _ = 0
  simp only [coeffSide,leftCutoff,Bool.false_eq_true,↓reduceIte]
  by_cases h4 : 4*S ≤ y 1
  · rw [g.blend.zero_of_nonpos _ (by linarith)]
    ring
  have hu := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y ⟨hy.le, Or.inr hy'.le⟩
  have h₀ := old_target hg j b hy
  have hpt : ∀ z v, g.tube.pt z z v = v :=
    fun z v => (hg.2.2.2.1.2.2.2.2.2.1 z).2.2.2 v
  have hinv : ∀ v, g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j)
      (g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y)) v) = v :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h₀).2.2.2 v).1
  have hcases : g.u p (g.c.endPt p j b y) = g.node j ∨
      g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [hu.1]
    by_cases hc : S ≤ y 1
    · left
      rw [flat_eq_zero_center (q := (y 1,y 0)) ha hc (by change y 1 ≤ 5*S; linarith),
        (hg.2.2.2.1.2.2.2.2.2.1 _).2.1]
    · right
      have hleft : y 1 ≤ S - 1 := by
        by_contra hl; exact ht ⟨by linarith, by linarith⟩
      rw [flat_eq_old_left (Or.inr hleft)]
      unfold G.old
      rw [ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.plane_eta]
      exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h₀).2.2.1
  unfold transportSide
  rw [if_neg (not_le.mpr hy)]
  rcases hcases with h | h <;> simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    h,hpt,hinv,LinearEquiv.apply_symm_apply,S,a,sub_self]

theorem flat_window {p : g.D.P} (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    {y : PlaneCoord} (hy : y 1 < 5 * length (p.1 j)) :
    g.flat p j b (y 1,y 0) =
      g.blend.χ (length (p.1 j) - y 1) • g.old j b (y 1,y 0) := by
  unfold G.flat
  simp only [ha,↓reduceIte,pregluedBubbleMap]
  by_cases h₁ : y 1 ≤ length (p.1 j) - 1
  · rw [if_pos h₁, g.blend.one_of_one_le _ (by linarith), one_smul]
  rw [if_neg h₁]
  by_cases h₂ : y 1 ≤ length (p.1 j)
  · rw [if_pos h₂]; rfl
  rw [if_neg h₂,if_pos hy.le, g.blend.zero_of_nonpos _ (by linarith), zero_smul]

theorem error_window (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    (i l : Fin (Module.finrank ℝ I.V)) {x : PlaneCoord}
    (h1 : 0 < side (p.1 j) b x 1) (h2 : side (p.1 j) b x 1 < 2 * length (p.1 j)) :
    errorSide g p j b i l x =
      loop g j b i l (disc (side (p.1 j) b x),length (p.1 j) - side (p.1 j) b x 1) := by
  set a := p.1 j
  set y := side a b x
  set S := length a
  have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he : g.u 0 (g.c.endPt 0 j b y) = branch g j b (disc y) := by
    have ht := (((hg.2.2.1.2 0 hp0).2.2 j).2.2.2 b).2 y
      (valid_mem_wide ⟨h1.le, Or.inl rfl⟩) |>.1
    have hz : (0 : g.D.P).1 j = 0 := rfl
    unfold branch
    rw [ht,hz,box_zero]
  have hu := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y ⟨h1.le,Or.inr (by linarith)⟩ |>.1
  rw [flat_window j ha b (by linarith)] at hu
  unfold G.old at hu
  rw [ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.plane_eta,he] at hu
  change coeffSide g p false j b y i l - g.blend.χ (4*S-y 1) * _ = _
  simp only [coeffSide,leftCutoff,Bool.false_eq_true,↓reduceIte,transportSide,not_le.mpr h1,
    g.blend.one_of_one_le (4*S - y 1) (by linarith),
    g.blend.one_of_one_le (4*length (p.1 j) - y 1) (by change 1 ≤ 4*S - y 1; linarith),one_mul,
    LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hu,he]
  rfl

theorem error_shift (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    (i l : Fin (Module.finrank ℝ I.V)) {x : PlaneCoord}
    (ht : length (p.1 j) - side (p.1 j) b x 1 ∈ Set.Icc (0:ℝ) 1) :
    (fun z => errorSide g p j b i l (x + z)) =ᶠ[𝓝 0]
       window (loop g j b i l) b (disc (side (p.1 j) b x), length (p.1 j) - side (p.1 j) b x 1) := by
  set a := p.1 j
  have hS : 4 < length a := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hc : Continuous (fun z => side a b (x + z) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      ((side_smooth a b).continuous.comp (continuous_const.add continuous_id))
  have hv : side a b (x + 0) 1 ∈ Set.Ioo (0:ℝ) (2 * length a) := by
    rw [add_zero]; constructor <;> linarith [ht.1,ht.2]
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hv)] with z hz
  change side a b (x+z) 1 ∈ Set.Ioo (0:ℝ) (2 * length a) at hz
  rw [error_window hg hp j ha b i l hz.1 hz.2]
  simp only [side_add,disc_mul,PiLp.add_apply,window]
  rw [sub_add_eq_sub_sub]


def matrixSide (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool)
    (i l : Fin (Module.finrank ℝ I.V)) (y : PlaneCoord) : ℝ :=
  coeffSide g p false j b (side (p.1 j) b y) i l

def scalarSide (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool)
    (i l : Fin (Module.finrank ℝ I.V)) (y : PlaneCoord) : ℝ :=
  g.blend.χ (4 * length (p.1 j) - side (p.1 j) b y 1) * (Pi.single l (1:ℝ) : I.R) i

theorem scalar_smooth (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool)
    (i l : Fin (Module.finrank ℝ I.V)) : ContDiff ℝ ∞ (scalarSide g p j b i l) := by
  have hp : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (g.blend.smooth.comp (contDiff_const.sub (hp.comp (side_smooth (p.1 j) b)))).mul
    contDiff_const

theorem error_smooth (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) (i l : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (errorSide g p j b i l) (PieceKind.bubbleNeck (length (p.1 j))).region.strip := by
  have hu : (PieceKind.bubbleNeck (length (p.1 j))).region.strip ⊆ wide (p.1 j) :=
    fun y hy => valid_mem_wide ⟨hy.1.le, Or.inr hy.2.le⟩
  have h : ContDiffOn ℝ ∞ (matrixSide g p j b i l) (wide (p.1 j)) := by
    cases b
    · exact contDiffOn_coeffSide_seam hg hp false j ha false i l
    · exact contDiffOn_coeffSide hg hp false j ha true i l
  exact (h.mono hu).sub (scalar_smooth g p j b i l).contDiffOn

theorem small_radius (g : G I) (j : Fin g.D.N) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (0:g.D.P), p.1 j ≠ 0 → Real.exp (1 - length (p.1 j)) < r := by
  have hc : Continuous (fun p : g.D.P => ‖p.1 j‖) := by fun_prop
  have h : ‖(0:g.D.P).1 j‖ < Real.exp (6 * (Real.log r - 1)) := by
    change ‖(0:ℂ)‖ < _
    rw [norm_zero]; exact Real.exp_pos _
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with p hp ha
  have hh := Real.log_lt_log (norm_pos_iff.mpr ha) hp
  rw [Real.log_exp] at hh
  calc
    _ < Real.exp (Real.log r) := Real.exp_lt_exp.mpr (by unfold length; linarith)
    _ = r := Real.exp_log hr

theorem error_off_window (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) (i l : Fin (Module.finrank ℝ I.V))
    {x : PlaneCoord} (hx : x ∈ (PieceKind.bubbleNeck (length (p.1 j))).region.strip)
    (ht : length (p.1 j) - side (p.1 j) b x 1 ∉ Set.Icc (0:ℝ) 1) :
    (fun z => errorSide g p j b i l (x+z)) =ᶠ[𝓝 0] fun _ => 0 := by
  let a := p.1 j
  have hc : Continuous (fun z => length a - side a b (x + z) 1) :=
    continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      ((side_smooth a b).continuous.comp (continuous_const.add continuous_id)))
  have h1 : length a - side a b (x+0) 1 ∈ (Set.Icc (0:ℝ) 1)ᶜ := by rw [add_zero]; exact ht
  have ho := (PieceKind.bubbleNeck (length a)).region.isOpen_strip
  have h2 : x + 0 ∈ (PieceKind.bubbleNeck (length a)).region.strip := by rw [add_zero]; exact hx
  have hadd : Continuous (fun z : PlaneCoord => x + z) := continuous_const.add continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds h1),
    hadd.continuousAt.preimage_mem_nhds (ho.mem_nhds h2)] with z hz hz'
  exact side_zero hg hp j ha b i l hz' hz

/-- Each derivative has one uniform bound on the whole neck. Its discrepancy
from the scalar cutoff is exponentially small, with exponent one. -/
theorem derivative_control (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    (i l : Fin (Module.finrank ℝ I.V)) (w : List (Fin 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ p in 𝓝 (0:g.D.P), p.1 j ≠ 0 →
      ∀ x ∈ (PieceKind.bubbleNeck (length (p.1 j))).region.strip,
        |dirDerivWord w (matrixSide g p j b i l) x| ≤ M ∧
        |dirDerivWord w (errorSide g p j b i l) x| ≤
          M * Real.exp (-(PieceKind.bubbleNeck (length (p.1 j))).region.distance x) := by
  obtain ⟨C,hC,r,hr,hbound⟩ := window_bound (loop_smooth hg j b i l) (loop_zero hg j b i l) b w
  obtain ⟨K,hK,hcut⟩ := cut_bound g ((Pi.single l (1:ℝ) : I.R) i) b w
  refine ⟨C+K,add_nonneg hC hK,?_⟩
  have hΩ : g.D.Ω ∈ 𝓝 (0:g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ,small_radius g j hr] with p hp hsmall ha x hx
  let a := p.1 j
  let R := (PieceKind.bubbleNeck (length a)).region
  have ho : IsOpen R.strip := R.isOpen_strip
  have h0 : x + 0 ∈ R.strip := by rw [add_zero]; exact hx
  have he := error_smooth hg hp j ha b i l
  have hs : ContDiffOn ℝ ∞ (scalarSide g p j b i l) R.strip :=
    (scalar_smooth g p j b i l).contDiffOn
  have hD : |dirDerivWord w (errorSide g p j b i l) x| ≤ C * Real.exp (-R.distance x) := by
    have hsft := word_shift ho he w x h0
    rw [add_zero] at hsft
    rw [← hsft]
    by_cases ht : length a - side a b x 1 ∈ Set.Icc (0:ℝ) 1
    · rw [(local_word_congr (error_shift hg hp j ha b i l ht) w).self_of_nhds]
      have hn : ‖disc (side a b x)‖ = Real.exp (-(side a b x 1)) :=
        ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic.norm_disc _
      have hz : ‖disc (side a b x)‖ < r := by
        rw [hn]
        exact lt_of_le_of_lt (Real.exp_le_exp.mpr (show -(side a b x 1) ≤ 1 - length a by
          linarith [ht.2])) (hsmall ha)
      refine (hbound _ ht _ hz).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [hn]
      exact Real.exp_le_exp.mpr (neg_le_neg (side_strip a b hx).2.2)
    · rw [(local_word_congr (error_off_window hg hp j ha b i l hx ht) w).self_of_nhds,
        word_zero,abs_zero]
      exact mul_nonneg hC (Real.exp_pos _).le
  have hsc : |dirDerivWord w (scalarSide g p j b i l) x| ≤ K := by
    have hsft := word_shift ho hs w x h0
    rw [add_zero] at hsft
    have hfun : (fun z => scalarSide g p j b i l (x+z)) =
        cutModel g ((Pi.single l (1:ℝ) : I.R) i) b (4 * length a - side a b x 1) := by
      ext z; simp only [scalarSide,cutModel,side_add,PiLp.add_apply,sub_add_eq_sub_sub]; rfl
    rw [← hsft,hfun]; apply hcut
  refine ⟨?_, hD.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (Real.exp_pos _).le)⟩
  have hdist : 0 ≤ R.distance x := by
    change 0 ≤ min (x 1 - 0) (6 * length a - x 1)
    exact le_min (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le)
  have hadd : matrixSide g p j b i l =
      fun z => errorSide g p j b i l z + scalarSide g p j b i l z := by
    ext z; simp only [matrixSide,errorSide,scalarSide,sub_add_cancel]
  rw [hadd,word_add ho he hs w hx]
  exact (abs_add_le _ _).trans (add_le_add
    (hD.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hdist)))) hsc)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward

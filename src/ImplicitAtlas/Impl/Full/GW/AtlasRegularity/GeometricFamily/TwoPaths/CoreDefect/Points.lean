import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Lambda

/-!
# The moving marked points (Pardon B.7.7)

The marked points of the forward path, written in core-disk coordinates, solve an
equation which does not involve the gluing parameter.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

attribute [local instance] vfin xmfd

variable {I : Context} {g : G I}

/-- Implicit function for one moving intersection point. -/
theorem exists_moving_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : PlaneCoord × F → ℝ × ℝ} {z : PlaneCoord}
    (hK : ContDiffAt ℝ ∞ K (z, 0)) (hz : K (z, 0) = 0)
    (hB : Function.Surjective
      ((fderiv ℝ K (z, 0)).comp (ContinuousLinearMap.inl ℝ PlaneCoord F))) :
    ∃ M : F →L[ℝ] PlaneCoord, ∀ V : PlaneCoord → F, ContDiffAt ℝ 1 V z →
      ∃ y : ℝ → PlaneCoord, y 0 = z ∧ HasDerivAt y (M (V z)) 0 ∧
        ∀ᶠ s in 𝓝 (0:ℝ), K (y s, s • V (y s)) = 0 := by
  let K' := fderiv ℝ K (z, 0)
  let B1 := K'.comp (ContinuousLinearMap.inl ℝ PlaneCoord F)
  let B2 := K'.comp (ContinuousLinearMap.inr ℝ PlaneCoord F)
  have hdim : Module.finrank ℝ PlaneCoord = Module.finrank ℝ (ℝ × ℝ) := by simp
  have hinj : Function.Injective B1 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B1.toLinearMap) hdim).2 hB
  let E1 : PlaneCoord ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective B1.toLinearMap ⟨hinj, hB⟩).toContinuousLinearEquiv
  refine ⟨-((E1.symm : ℝ × ℝ →L[ℝ] PlaneCoord).comp B2), fun V hV => ?_⟩
  let G : ℝ × PlaneCoord → ℝ × ℝ := fun a => K (a.2, a.1 • V a.2)
  let Φ : ℝ × PlaneCoord → ℝ × (ℝ × ℝ) := fun a => (a.1, G a)
  let f0 : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (B2 (V z))
  let Φ' : (ℝ × PlaneCoord) ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).skewProd E1 f0
  have hΦ : HasStrictFDerivAt Φ (Φ' : ℝ × PlaneCoord →L[ℝ] ℝ × (ℝ × ℝ)) (0, z) := by
    have hVs : HasStrictFDerivAt V (fderiv ℝ V z) z := hV.hasStrictFDerivAt le_rfl
    have hV2 : HasStrictFDerivAt (fun a : ℝ × PlaneCoord => V a.2)
        ((fderiv ℝ V z).comp (ContinuousLinearMap.snd ℝ ℝ PlaneCoord)) (0, z) :=
      HasStrictFDerivAt.comp (g := V) (x := ((0:ℝ), z)) hVs hasStrictFDerivAt_snd
    have hsm := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ), z))).smul hV2
    have hm := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ), z))).prod hsm
    have hKs : HasStrictFDerivAt K K' (z, (0:ℝ) • V z) := by
      rw [zero_smul]
      exact hK.hasStrictFDerivAt (by simp)
    have hG := HasStrictFDerivAt.comp (g := K) (x := ((0:ℝ), z)) hKs hm
    have hP := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ), z))).prod hG
    refine hP.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨ds, dy⟩ => ?_
    refine Prod.ext rfl ?_
    change K' (dy, (0:ℝ) • fderiv ℝ V z dy + ds • V z) = E1 dy + ds • B2 (V z)
    have e : ((dy, (0:ℝ) • fderiv ℝ V z dy + ds • V z) : PlaneCoord × F) =
        (dy, 0) + ds • (0, V z) := by
      simp
    rw [e, map_add, map_smul]
    rfl
  have h0 : Φ (0, z) = (0, 0) := by
    simp only [Φ, G, zero_smul, hz]
  let Ψ := hΦ.localInverse Φ Φ' (0, z)
  have hΨ0 : Ψ (0, 0) = (0, z) := by
    rw [← h0]
    exact hΦ.localInverse_apply_image
  refine ⟨fun s => (Ψ (s, 0)).2, congrArg Prod.snd hΨ0, ?_, ?_⟩
  · have hd : HasStrictFDerivAt Ψ (Φ'.symm : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × PlaneCoord) (0, 0) := by
      rw [← h0]
      exact hΦ.to_localInverse
    have hc : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × (ℝ × ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0:ℝ)).prod (hasDerivAt_const (0:ℝ) (0 : ℝ × ℝ))
    have h1 := HasFDerivAt.comp_hasDerivAt (l := Ψ) (0:ℝ) hd.hasFDerivAt hc
    have h2 := HasFDerivAt.comp_hasDerivAt
      (l := fun a : ℝ × PlaneCoord => a.2) (0:ℝ)
      (ContinuousLinearMap.snd ℝ ℝ PlaneCoord).hasFDerivAt h1
    refine h2.congr_deriv ?_
    change E1.symm ((0 : ℝ × ℝ) - f0 1) = -(E1.symm (B2 (V z)))
    have e : f0 1 = B2 (V z) := one_smul ℝ _
    rw [e, zero_sub, map_neg]
  · have hr : ∀ᶠ a in 𝓝 (Φ (0, z)), Φ (Ψ a) = a := hΦ.eventually_right_inverse
    rw [h0] at hr
    have hc : Tendsto (fun s : ℝ => ((s, 0) : ℝ × (ℝ × ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prod_mk continuous_const).tendsto 0
    filter_upwards [hc.eventually hr] with s hs
    have h1 : (Ψ (s, 0)).1 = s := congrArg Prod.fst hs
    have h2 : K ((Ψ (s, 0)).2, (Ψ (s, 0)).1 • V (Ψ (s, 0)).2) = 0 := congrArg Prod.snd hs
    rw [h1] at h2
    exact h2

/-- A local defining function of a codimension two submanifold at an interior point. -/
theorem exists_defining (D : CodimTwoSubmanifold 𝓘(ℝ,I.V) I.X) {x : I.X} (hx : x ∈ D.interior) :
    ∃ (W : Set I.X) (h : I.X → ℝ × ℝ), IsOpen W ∧ x ∈ W ∧
      ContMDiffOn 𝓘(ℝ,I.V) 𝓘(ℝ,ℝ × ℝ) ∞ h W ∧ h x = 0 ∧ (∀ y ∈ W, h y = 0 → y ∈ D.interior) ∧
      (∀ t : ℝ × ℝ, ∃ v : TangentSpace 𝓘(ℝ,I.V) x,
        mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,ℝ × ℝ) h x v = t) ∧
      ∀ v ∈ D.tangent x, mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,ℝ × ℝ) h x v = (0 : ℝ × ℝ) := by
  obtain ⟨c, hc, hxc, p, -, hchart⟩ := D.localModel x hx.1
  obtain ⟨hsurj, htan, hcase⟩ := hchart
  rcases hcase with ⟨-, hm⟩ | ⟨hb, -⟩
  swap
  · exact absurd hb hx.2
  have hcs : ContMDiffOn 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) ∞ (c : I.X → I.V) c.source :=
    contMDiffOn_of_mem_maximalAtlas hc
  have hcd : MDifferentiableAt 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (c : I.X → I.V) x :=
    (hcs.contMDiffAt (c.open_source.mem_nhds hxc)).mdifferentiableAt (by simp)
  have hN : ∀ v : TangentSpace 𝓘(ℝ,I.V) x,
      mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,ℝ × ℝ) (fun y => p (c y)) x v =
        p (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (c : I.X → I.V) x v) := by
    intro v
    have h := mfderiv_comp x (g := (p : I.V → ℝ × ℝ)) (I'' := 𝓘(ℝ,ℝ × ℝ))
      p.differentiableAt.mdifferentiableAt hcd
    rw [ContinuousLinearMap.mfderiv_eq] at h
    exact DFunLike.congr_fun h v
  refine ⟨c.source, fun y => p (c y), c.open_source, hxc,
    p.contDiff.contMDiff.comp_contMDiffOn hcs, (hm x hxc).1.1 hx.1,
    fun y hy h0 => ⟨(hm y hy).1.2 h0, (hm y hy).2⟩, fun t => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := hsurj t
    exact ⟨v, (hN v).trans hv⟩
  · rw [htan] at hv
    exact (hN v).trans (LinearMap.mem_ker.1 hv)

/-- The tuple of the forward path at a core-disk point. -/
theorem tuple_map_pos (hg : g.Good) (w : W g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f 0).X} {ζ : (w.f p).X} (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2)
    (hcore : g.coreField p (w.fld p ζ) i z = g.coreField 0 (w.fld 0 ξ) i z) (s : ℝ) :
    (w.tuple p (s • ζ)).map (g.c.pos p i z) =
      coreN g i (z, s • g.coreField 0 (w.fld 0 ξ) i z) := by
  have hu : g.u p (g.c.pos p i z) = coreU g i z := (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
  have hf : w.fld p (s • ζ) (g.c.pos p i z) =
      (g.frame i z).symm (s • g.coreField 0 (w.fld 0 ξ) i z) := by
    rw [map_smul, Pi.smul_apply, map_smul, ← hcore]
    unfold G.coreField
    rw [LinearEquiv.symm_apply_apply]
  show g.tube.exp (g.u p (g.c.pos p i z)) (w.fld p (s • ζ) (g.c.pos p i z)) = _
  rw [hu, hf]
  rfl

/-- The disk coordinates of the moving points solve the incidence equations. -/
def Solves (w : W g) (l : Fin I.r → Fin g.c.m) (zs : Fin I.r → PlaneCoord) (ξ : (w.f 0).X)
    (y : Fin I.r → ℝ → PlaneCoord) : Prop :=
  (∀ j, y j 0 = zs j) ∧ (∀ j, ContinuousAt (y j) 0) ∧
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ j,
      coreN g (l j) (y j s, s • g.coreField 0 (w.fld 0 ξ) (l j) (y j s)) ∈
        (g.D.S.input.Dpt j).interior

set_option maxHeartbeats 1000000 in
theorem exists_moving_points (hg : g.Good) (w : W g) (hw : w.Good) :
    ∃ (l : Fin I.r → Fin g.c.m) (zs : Fin I.r → PlaneCoord) (M : Fin I.r → I.R →L[ℝ] PlaneCoord),
      (∀ j, zs j ∈ disk 1) ∧ (∀ j, g.c.pos 0 (l j) (zs j) = w.pts 0 0 j) ∧
      (∀ ξ : (w.f 0).X,
        (∀ j, ContDiffAt ℝ 1 (g.coreField 0 (w.fld 0 ξ) (l j)) (zs j)) →
        ∃ y : Fin I.r → ℝ → PlaneCoord, Solves w l zs ξ y ∧
          ∀ j, HasDerivAt (y j) (M j (g.coreField 0 (w.fld 0 ξ) (l j) (zs j))) 0) ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (ξ : (w.f 0).X) (y : Fin I.r → ℝ → PlaneCoord),
        Solves w l zs ξ y → ∀ ζ : (w.f p).X,
          (∀ i z, z ∈ disk 2 → g.coreField p (w.fld p ζ) i z = g.coreField 0 (w.fld 0 ξ) i z) →
          ∀ᶠ s in 𝓝 (0:ℝ), ∀ j,
            (w.pts p (s • ζ) j).val = g.c.fromDisk (l j) (p, y j s) := by
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := zero_mem_omega hg
  obtain ⟨C, r, -, hr, hE⟩ := hw.2.2.2.2.1
  have hA := hw.2.2.2.2.2
  have h0dom : (0 : (w.f 0).X) ∈ w.dom 0 :=
    (hE.self_of_nhds 0).1 (by simpa using hr.le)
  obtain ⟨hx, hpts, -⟩ := (hA.self_of_nhds).2.1.1 0 h0dom
  have hmap0 : ∀ q, (w.tuple 0 0).map q = g.u 0 q := by
    intro q
    show g.tube.exp (g.u 0 q) (w.fld 0 0 q) = _
    rw [map_zero]
    exact (hg.2.2.2.1.2.2.2.2.2.1 (g.u 0 q)).2.1
  have hloc : ∀ j : Fin I.r, ∃ i, ∃ z ∈ disk 1, g.c.pos 0 i z = w.pts 0 0 j := by
    intro j
    have hb : (w.pts 0 0 j).val ∈ g.branch j := (hpts j).1
    have hcore := ((hg.2.2.2.2.2.2 0 h0Ω).1 j (w.pts 0 0 j) (subset_closure hb)).1
    have hle : Real.exp (-1/4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have hsub : g.c.middle 0 (Real.exp (-1/4)) ⊆ g.c.middle 0 1 := by
      rintro q ⟨k, z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨k, z, ⟨h1, h2.trans_le hle, h3.trans_le hle⟩, rfl⟩
    exact (hg.2.1.2 0 h0Ω).2.1 (fun h => hcore (hsub h))
  choose l zs hzs hpos using hloc
  have hz2 : ∀ j, zs j ∈ disk 2 := fun j => Metric.ball_subset_ball (by norm_num) (hzs j)
  have hj : ∀ j : Fin I.r, ∃ M : I.R →L[ℝ] PlaneCoord, ∀ V : PlaneCoord → I.R,
      ContDiffAt ℝ 1 V (zs j) → ∃ y : ℝ → PlaneCoord, y 0 = zs j ∧ HasDerivAt y (M (V (zs j))) 0 ∧
        ∀ᶠ s in 𝓝 (0:ℝ),
          coreN g (l j) (y s, s • V (y s)) ∈ (g.D.S.input.Dpt j).interior := by
    intro j
    let f : g.D.Riem 0 → I.X := fun q => (w.tuple 0 0).map ((g.D.norm 0).ν q)
    have hfp : f ∘ g.c.patch 0 (l j) = coreU g (l j) := funext fun z => hmap0 _
    have hfpd : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) (f ∘ g.c.patch 0 (l j)) (zs j) := by
      rw [hfp]
      exact ((contMDiffOn_coreU hg (l j)).contMDiffAt
        ((isOpen_disk 2).mem_nhds (hz2 j))).mdifferentiableAt (by simp)
    obtain ⟨-, hint, z', hνz', htr⟩ := hpts j
    have hz' : z' = g.c.patch 0 (l j) (zs j) :=
      (g.D.norm 0).unique_lift _ _ (by rw [hνz']; exact hx j) (hνz'.trans (hpos j).symm)
    subst z'
    have hxint : f (g.c.patch 0 (l j) (zs j)) ∈ (g.D.S.input.Dpt j).interior := by
      show (w.tuple 0 0).map (g.c.pos 0 (l j) (zs j)) ∈ _
      rw [hpos j]
      exact hint
    obtain ⟨W, h, hW, hxW, hsm, hh0, hhint, hhsurj, hhtan⟩ :=
      exists_defining (g.D.S.input.Dpt j) hxint
    have hxU : f (g.c.patch 0 (l j) (zs j)) = coreU g (l j) (zs j) := congrFun hfp (zs j)
    have hN0 : coreN g (l j) (zs j, 0) = f (g.c.patch 0 (l j) (zs j)) :=
      (coreN_zero hg (l j) (zs j)).trans hxU.symm
    have hNat : ContMDiffAt 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V) ∞ (coreN g (l j)) (zs j, 0) :=
      (contMDiffOn_coreN hg (l j)).contMDiffAt
        ((isOpen_coreO hg (l j)).mem_nhds (mem_coreO_zero hg (l j) (hz2 j)))
    have hhat : ContMDiffAt 𝓘(ℝ,I.V) 𝓘(ℝ,ℝ × ℝ) ∞ h (coreN g (l j) (zs j, 0)) := by
      rw [hN0]
      exact hsm.contMDiffAt (hW.mem_nhds hxW)
    let K : PlaneCoord × I.R → ℝ × ℝ := fun t => h (coreN g (l j) t)
    have hK : ContDiffAt ℝ ∞ K (zs j, 0) :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := h) (zs j, (0 : I.R)) hhat hNat)
    have hKz : K (zs j, 0) = 0 := by
      show h (coreN g (l j) (zs j, 0)) = 0
      rw [hN0]
      exact hh0
    have hB : Function.Surjective
        ((fderiv ℝ K (zs j, 0)).comp (ContinuousLinearMap.inl ℝ PlaneCoord I.R)) := by
      intro t
      obtain ⟨v, hv⟩ := hhsurj t
      have hv' : v ∈ LinearMap.range
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) f (g.c.patch 0 (l j) (zs j))).toLinearMap ⊔
          (g.D.S.input.Dpt j).tangent (f (g.c.patch 0 (l j) (zs j))) := by
        have htr' := htr
        unfold IsTransverseAt at htr'
        rw [htr']
        exact Submodule.mem_top
      obtain ⟨a, ⟨b, rfl⟩, τ, hτ, hsum⟩ := Submodule.mem_sup.1 hv'
      obtain ⟨u, hu⟩ := (dpatch_bijective hg h0Ω (l j) (hz2 j)).2 b
      have hmf := (mdifferentiableAt_of_patch hg h0Ω (l j) (hz2 j) hfpd).2 u
      rw [hu] at hmf
      have hhd : MDifferentiableAt 𝓘(ℝ,I.V) 𝓘(ℝ,ℝ × ℝ) h
          ((f ∘ g.c.patch 0 (l j)) (zs j)) :=
        (hsm.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (zs j) hhd hfpd
      have hKfd : HasFDerivAt (fun z => K (z, 0))
          ((fderiv ℝ K (zs j, 0)).comp (ContinuousLinearMap.inl ℝ PlaneCoord I.R)) (zs j) :=
        HasFDerivAt.comp (g := K) (zs j)
          (hK.differentiableAt (by simp)).hasFDerivAt
          (hasFDerivAt_prod_mk_left (𝕜 := ℝ) (zs j) (0 : I.R))
      have hKeq : (fun z => K (z, 0)) = h ∘ (f ∘ g.c.patch 0 (l j)) := by
        rw [hfp]
        funext z
        show h (coreN g (l j) (z, 0)) = h (coreU g (l j) z)
        rw [coreN_zero hg]
      refine ⟨u, ?_⟩
      rw [← hKfd.fderiv, hKeq, ← mfderiv_eq_fderiv, hcomp]
      show mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,ℝ × ℝ) h (f (g.c.patch 0 (l j) (zs j)))
          (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) (f ∘ g.c.patch 0 (l j)) (zs j) u) = t
      rw [← hmf, ← hv, ← hsum, map_add, hhtan τ hτ]
      exact (add_zero _).symm
    obtain ⟨M, hM⟩ := exists_moving_zero hK hKz hB
    refine ⟨M, fun V hV => ?_⟩
    obtain ⟨y, hy0, hyd, hyz⟩ := hM V hV
    refine ⟨y, hy0, hyd, ?_⟩
    have hyc : ContinuousAt y 0 := hyd.continuousAt
    have hVy : ContinuousAt (fun s => V (y s)) 0 := by
      have hVc : ContinuousAt V (y 0) := by rw [hy0]; exact hV.continuousAt
      exact ContinuousAt.comp (g := V) hVc hyc
    have hpair : ContinuousAt (fun s : ℝ => (y s, s • V (y s))) 0 :=
      hyc.prod (continuousAt_id.smul hVy)
    have hpt : ((y 0, (0:ℝ) • V (y 0)) : PlaneCoord × I.R) = (zs j, 0) := by
      rw [hy0, zero_smul]
    have hcont : ContinuousAt (fun s : ℝ => coreN g (l j) (y s, s • V (y s))) 0 := by
      have hc : ContinuousAt (coreN g (l j)) (y 0, (0:ℝ) • V (y 0)) := by
        rw [hpt]; exact hNat.continuousAt
      exact ContinuousAt.comp (g := coreN g (l j)) (x := (0:ℝ)) hc hpair
    have hmemW : ∀ᶠ s in 𝓝 (0:ℝ), coreN g (l j) (y s, s • V (y s)) ∈ W := by
      refine hcont.preimage_mem_nhds (hW.mem_nhds ?_)
      show coreN g (l j) (y 0, (0:ℝ) • V (y 0)) ∈ W
      rw [hpt, hN0]
      exact hxW
    filter_upwards [hyz, hmemW] with s hs hsW
    exact hhint _ hsW hs
  choose M hM using hj
  refine ⟨l, zs, M, hzs, hpos, fun ξ hξ => ?_, ?_⟩
  · have h := fun j => hM j _ (hξ j)
    choose y hy0 hyd hyi using h
    exact ⟨y, ⟨hy0, fun j => (hyd j).continuousAt, eventually_all.2 hyi⟩, hyd⟩
  have hbr : ∀ j, ∃ U ∈ 𝓝 (0 : g.D.P), ∃ V ∈ 𝓝 (zs j), ∀ p ∈ U, ∀ y ∈ V,
      y ∈ disk 2 ∧ g.c.fromDisk (l j) (p, y) ∈ g.branch j := by
    intro j
    have hdom : coreDomain g ∈ 𝓝 ((0 : g.D.P), zs j) :=
      (isOpen_coreDomain hg).mem_nhds ⟨h0Ω, hz2 j⟩
    have hc : ContinuousAt (g.c.fromDisk (l j)) (0, zs j) :=
      (fromDisk_contMDiffOn hg (l j)).continuousOn.continuousAt hdom
    have hmem : g.c.fromDisk (l j) (0, zs j) ∈ g.branch j := by
      show (g.c.pos 0 (l j) (zs j)).val ∈ _
      rw [hpos j]
      exact (hpts j).1
    have hn := Filter.inter_mem hdom
      (hc.preimage_mem_nhds ((hg.2.2.2.2.2.1 j).1.mem_nhds hmem))
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hn
    exact ⟨U, hU, V, hV, fun p hp y hy =>
      ⟨(hUV (mk_mem_prod hp hy)).1.2, (hUV (mk_mem_prod hp hy)).2⟩⟩
  choose U hU V hV hUV using hbr
  filter_upwards [hE, hA, (isOpen_omega hg).mem_nhds h0Ω, eventually_all.2 fun j => hU j]
    with p hEp hAp hp hUp
  intro ξ y hy ζ hcore
  have hsmall : ∀ᶠ s in 𝓝 (0:ℝ), ‖s • ζ‖ ≤ r := by
    have h : Tendsto (fun s : ℝ => ‖s • ζ‖) (𝓝 0) (𝓝 0) := by
      have h := ((continuous_id.smul continuous_const :
        Continuous fun s : ℝ => s • ζ).norm).tendsto 0
      simpa using h
    exact h.eventually (Iic_mem_nhds hr)
  have hyV : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, y j s ∈ V j :=
    eventually_all.2 fun j => (hy.2.1 j).preimage_mem_nhds (by rw [hy.1 j]; exact hV j)
  filter_upwards [hsmall, hyV, hy.2.2] with s hs hsV hsint
  intro j
  have hdom := (hEp (s • ζ)).1 hs
  obtain ⟨-, hpts', -⟩ := hAp.2.1.1 _ hdom
  obtain ⟨q, -, huniq⟩ := hdom.2.2.2 j
  have hU' := hUV j p (hUp j) _ (hsV j)
  have h1 := huniq (w.pts p (s • ζ) j) ⟨(hpts' j).1, (hpts' j).2.1⟩
  have h2 := huniq (g.c.pos p (l j) (y j s)) ⟨hU'.2, by
    rw [tuple_map_pos hg w hp (l j) hU'.1 (hcore _ _ hU'.1)]
    exact hsint j⟩
  exact congrArg Subtype.val (h1.trans h2.symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
end

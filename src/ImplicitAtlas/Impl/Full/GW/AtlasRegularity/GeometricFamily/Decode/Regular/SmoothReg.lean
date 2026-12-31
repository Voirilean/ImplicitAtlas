import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.C1
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.GraphTrick
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

/-!
# Smoothness and pointwise GW equation on the smooth locus

For a small zero `ξ ∈ w.dom p` with `(w.f p).F ξ = 0`:
1. `gwResidual_eq_zero_of_regular`: at every `z` over `g.D.reg`, the pointwise GW residual vanishes.
2. `contMDiffAt_top_of_regular`: combining `C1.contMDiffAt_one_of_regular`, `TamePath.ChartRep`,
   the smoothness of `g.D.S.lam`, `GraphTrick.mfderiv_extChartAt_symm_I`, and
   `GraphTrick.contDiffOn_of_inhomog_CR`, the map `z ↦ (w.tuple p ξ).map ((g.D.norm p).ν z)` is
   `C^∞` at every `z₀` over `g.D.reg`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

section SmoothLocus

/-- At every point `z` over the smooth locus `g.D.reg`, a zero of `(w.f p).F` in `w.dom p`
satisfies the pointwise Gromov–Witten equation `gwResidual = 0`. -/
theorem gwResidual_eq_zero_of_regular {I : Context} {g : G I} {w : W g}
    {p : g.D.P} {ξ : (w.f p).X}
    (hres : w.ResidueAt p ξ ((w.f p).F ξ)) (hF : (w.f p).F ξ = 0) :
    ∃ hx : (∀ i, (w.pts p ξ i).val ∈ g.D.reg),
      (∀ i, (w.pts p ξ i).val ∈ g.branch i ∧
        (w.tuple p ξ).map (w.pts p ξ i) ∈ (g.D.S.input.Dpt i).interior ∧
        ∃ z, (g.D.norm p).ν z = w.pts p ξ i ∧
          IsTransverseAt 𝓘(ℝ, ℂ) (fun q => (w.tuple p ξ).map ((g.D.norm p).ν q)) z
            (g.D.S.input.Dpt i)) ∧
      ∀ z, let q := (g.D.norm p).ν z
        q.val ∈ g.D.reg → ∀ v : ℂ,
          gwResidual ((g.D.norm p).surface.j z)
            (⇑(I.J.ac.endo ((w.tuple p ξ).map q)))
            (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
              (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) z))
            (fun a => g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p)
              (fun i => (w.pts p ξ i).val)
              (fun i => ⟨hx i, (w.pts p ξ i).property⟩) z ((w.tuple p ξ).map q) a) v = 0 := by
  obtain ⟨hx, hpts, hform⟩ := hres
  refine ⟨hx, hpts, fun z hreg v => ?_⟩
  have h0 := hform z hreg v
  rw [hF, map_zero] at h0
  exact (g.tube.pt ((w.tuple p ξ).map ((g.D.norm p).ν z)) (g.u p ((g.D.norm p).ν z))).injective
    (by simpa using h0.symm)

/-- In a target chart `extChartAt 𝓘(ℝ, E) x₀`, the chart representation of an almost complex
structure `J` squares to `-id`. -/
lemma chartRep_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (P : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hsq : ∀ x v, P x (P x v) = -v) (x₀ : X) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    chartRep P x₀ y (chartRep P x₀ y v) = -v := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = extChartAt 𝓘(ℝ, E) x₀ := ⟨_, rfl⟩
  have hVo : IsOpen ψ.target := hψ ▸ isOpen_extChartAt_target x₀
  have hSo : IsOpen ψ.source := hψ ▸ isOpen_extChartAt_source x₀
  have hy' : y ∈ ψ.target := hψ ▸ hy
  have hx_src : ψ.symm y ∈ ψ.source := ψ.map_target hy'
  have hcψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ ψ.source := by
    rw [hψ, extChartAt_source]; exact contMDiffOn_extChartAt
  have hcψs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm ψ.target := by
    rw [hψ]; exact contMDiffOn_extChartAt_symm x₀
  have hdψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (ψ.symm y) :=
    (hcψ.contMDiffAt (hSo.mem_nhds hx_src)).mdifferentiableAt (by simp)
  have hdψs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm y :=
    (hcψs.contMDiffAt (hVo.mem_nhds hy')).mdifferentiableAt (by simp)
  obtain ⟨D, hD⟩ : ∃ D : X → (E →L[ℝ] E), ∀ x, D x = chartD x₀ x := ⟨_, fun _ => rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : E → (E →L[ℝ] E),
      ∀ z, D' z = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm z := ⟨_, fun _ => rfl⟩
  have hDval : ∀ x, D x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x := fun x => by rw [hD, hψ]; rfl
  have hDD' : ∀ u : E, D (ψ.symm y) (D' y u) = u := by
    intro u
    have hev : (ψ ∘ ψ.symm) =ᶠ[𝓝 y] id := by
      filter_upwards [hVo.mem_nhds hy'] with z hz; exact ψ.right_inv hz
    have h1 := mfderiv_comp y hdψ hdψs
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    rw [hDval, hD']; exact (DFunLike.congr_fun h1 u).symm
  have hD'D : ∀ u : E, D' y (D (ψ.symm y) u) = u := by
    intro u
    have hev : (ψ.symm ∘ ψ) =ᶠ[𝓝 (ψ.symm y)] id := by
      filter_upwards [hSo.mem_nhds hx_src] with z hz; exact ψ.left_inv hz
    have hinv : ψ (ψ.symm y) = y := ψ.right_inv hy'
    have h1 := mfderiv_comp (ψ.symm y) (hinv ▸ hdψs) hdψ
    rw [hinv, hev.mfderiv_eq, mfderiv_id] at h1
    rw [hDval, hD']; exact (DFunLike.congr_fun h1 u).symm
  have hAap : ∀ u : E, chartRep P x₀ y u = D (ψ.symm y) (P (ψ.symm y) (D' y u)) := by
    intro u; rw [hD, hD', hψ]; rfl
  rw [hAap (chartRep P x₀ y v), hAap v, hD'D]
  have hsq' : (P (ψ.symm y) (P (ψ.symm y) (D' y v)) : E) = -(D' y v) :=
    hsq (ψ.symm y) (D' y v)
  rw [hsq', map_neg, hDD']

/-- On the smooth locus `g.D.reg`, a small zero of `(w.f p).F` gives a `C^∞` map on the
normalization. -/
theorem contMDiffAt_top_of_regular {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hspaces : w.SpacesAt p)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (hres : w.ResidueAt p ξ ((w.f p).F ξ))
    (hF : (w.f p).F ξ = 0) (z₀ : g.D.Riem p) (hreg₀ : ((g.D.norm p).ν z₀).val ∈ g.D.reg) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)) z₀ := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  letI := g.D.S.P.geom.total
  let IC := 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
  let IM := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))
  let f : g.D.Riem p → I.X := fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)
  obtain ⟨hx, _, hgw⟩ := gwResidual_eq_zero_of_regular hres hF
  let U_reg : Set (g.D.Riem p) := {z | ((g.D.norm p).ν z).val ∈ g.D.reg}
  have hU_reg_open : IsOpen U_reg :=
    g.D.S.P.geom.open_smooth.preimage (g.D.norm p).smooth.continuous
  have hf_c1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) 1 f U_reg := fun z hz =>
    (contMDiffAt_one_of_regular hg hp hspaces hdom hz).contMDiffWithinAt
  set φ := extChartAt 𝓘(ℝ, ℂ) z₀
  set ψ := extChartAt 𝓘(ℝ, I.V) (f z₀)
  have hψ_src_open : IsOpen ψ.source := isOpen_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)
  have hψ_sm : ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ ψ ψ.source := by
    change ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ (extChartAt 𝓘(ℝ, I.V) (f z₀))
      (extChartAt 𝓘(ℝ, I.V) (f z₀)).source
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  obtain ⟨D, hD⟩ : ∃ D : I.X → (I.V →L[ℝ] I.V), ∀ x, D x = chartD (f z₀) x := ⟨_, fun _ => rfl⟩
  let U : Set ℂ := φ.target ∩ φ.symm ⁻¹' (U_reg ∩ f ⁻¹' ψ.source)
  have hU_open : IsOpen U := by
    have h1 : IsOpen (U_reg ∩ f ⁻¹' ψ.source) :=
      hf_c1.continuousOn.isOpen_inter_preimage hU_reg_open hψ_src_open
    exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target z₀) h1
  have hw₀U : φ z₀ ∈ U := by
    refine ⟨mem_extChartAt_target z₀, ?_, ?_⟩
    · show ((g.D.norm p).ν (φ.symm (φ z₀))).val ∈ g.D.reg
      rwa [φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)]
    · show f (φ.symm (φ z₀)) ∈ ψ.source
      rw [φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)]
      exact mem_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)
  let V : Set I.V := ψ.target
  have hV_open : IsOpen V := isOpen_extChartAt_target (f z₀)
  let u : ℂ → I.V := fun wc => ψ (f (φ.symm wc))
  have hu_maps : MapsTo u U V := fun wc hwc => ψ.map_source hwc.2.2
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hinf1 : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top
  have hu_c1 : ContDiffOn ℝ 1 u U := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hφs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ.symm U :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).mono inter_subset_left).of_le h1le
    have hfu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) 1 (f ∘ φ.symm) U :=
      hf_c1.comp hφs (fun wc hwc => hwc.2.1)
    exact (hψ_sm.of_le h1le).comp hfu (fun wc hwc => hwc.2.2)
  let A : I.V → I.V →L[ℝ] I.V := chartRep I.J.ac.endo (f z₀)
  have hA_sm : ContDiffOn ℝ ∞ A V := contDiffOn_chartRep I.J.ac.endo I.J.smooth (f z₀)
  have hA_sq : ∀ y ∈ V, ∀ v : I.V, A y (A y v) = -v := fun y hy v =>
    chartRep_sq I.J.ac.endo I.J.ac.sq (f z₀) hy v
  obtain ⟨G_lam, hG_sm, hG_val⟩ := g.D.S.lam.smooth (w.tuple p ξ).param
  let νC : ℂ → g.D.S.P.T := fun wc => ((g.D.norm p).ν (φ.symm wc)).val
  have hνC_sm : ContMDiffOn 𝓘(ℝ, ℂ) IC ∞ νC U :=
    (g.D.norm p).smooth.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).mono inter_subset_left)
  let tangν : ℂ → TangentBundle IC g.D.S.P.T := fun wc =>
    tangentMapWithin 𝓘(ℝ, ℂ) IC νC U ⟨wc, (1 : ℂ)⟩
  have htangν_sm : ContMDiffOn 𝓘(ℝ, ℂ) IC.tangent ∞ tangν U := by
    have ht := hνC_sm.contMDiffOn_tangentMapWithin hinf1 hU_open.uniqueMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun wc : ℂ => (⟨wc, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) U := fun wc _ => by
      rw [Bundle.contMDiffWithinAt_totalSpace]
      exact ⟨contMDiffWithinAt_id, by simpa using (contMDiffWithinAt_const (c := (1 : ℂ)))⟩
    exact ht.comp hsec (fun wc hwc => hwc)
  have htangν_eq : ∀ wc ∈ U,
      tangν wc = ⟨νC wc, ((g.D.norm p).dν (φ.symm wc)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc (1 : ℂ))).val⟩ := by
    intro wc hwc
    have h1 : mfderivWithin 𝓘(ℝ, ℂ) IC νC U wc (1 : ℂ) = mfderiv 𝓘(ℝ, ℂ) IC νC wc (1 : ℂ) := by
      rw [mfderivWithin_of_isOpen hU_open hwc]
    have hmd_φs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).contMDiffAt
        ((isOpen_extChartAt_target z₀).mem_nhds hwc.1)).mdifferentiableAt (by simp)
    have hmd_ν : MDifferentiableAt 𝓘(ℝ, ℂ) IC (fun z => ((g.D.norm p).ν z).val) (φ.symm wc) :=
      ((g.D.norm p).smooth (φ.symm wc)).mdifferentiableAt (by simp)
    have h2 : mfderiv 𝓘(ℝ, ℂ) IC νC wc (1 : ℂ) =
        mfderiv 𝓘(ℝ, ℂ) IC (fun z => ((g.D.norm p).ν z).val) (φ.symm wc)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc (1 : ℂ)) := by
      change mfderiv 𝓘(ℝ, ℂ) IC ((fun z => ((g.D.norm p).ν z).val) ∘ φ.symm) wc (1 : ℂ) = _
      rw [mfderiv_comp wc hmd_ν hmd_φs]; rfl
    exact congrArg (fun v : TangentSpace IC (νC wc) =>
      (⟨νC wc, v⟩ : TangentBundle IC g.D.S.P.T)) (h1.trans h2)
  let t_pts : Fin I.r → g.D.S.P.T := fun i => (w.pts p ξ i).val
  let q_arg : ℂ × I.V → (Fin I.r → g.D.S.P.T) × TangentBundle IC g.D.S.P.T × I.X :=
    fun r => (t_pts, tangν r.1, ψ.symm r.2)
  have hfst_sm : ContMDiffOn 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, ℂ) ∞ Prod.fst (U ×ˢ V) :=
    contMDiffOn_iff_contDiffOn.2 contDiffOn_fst
  have hsnd_sm : ContMDiffOn 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V) ∞ Prod.snd (U ×ˢ V) :=
    contMDiffOn_iff_contDiffOn.2 contDiffOn_snd
  have hq_sm : ContMDiffOn 𝓘(ℝ, ℂ × I.V)
      ((ModelWithCorners.pi (fun _ : Fin I.r => IC)).prod (IC.tangent.prod 𝓘(ℝ, I.V))) ∞
      q_arg (U ×ˢ V) := by
    refine contMDiffOn_const.prod_mk ?_
    refine (htangν_sm.comp hfst_sm (fun r hr => hr.1)).prod_mk ?_
    exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V)) (n := ∞) (f z₀)).comp
      hsnd_sm (fun r hr => hr.2)
  have hq_maps : MapsTo q_arg (U ×ˢ V)
      {q | g.D.S.P.F.InFibreProduct IM IC q.1 q.2.1.proj ∧
        q.2.1.snd ∈ g.D.S.P.F.vertical IM IC q.2.1.proj} := by
    intro r hr; dsimp [q_arg]; rw [htangν_eq r.1 hr.1]
    refine ⟨⟨hr.1.2.1, fun i => ⟨hx i, ((w.pts p ξ i).property).trans
      ((g.D.norm p).ν (φ.symm r.1)).property.symm⟩⟩, (g.D.norm p).vertical _ _⟩
  let G_comp : ℂ × I.V → TangentBundle 𝓘(ℝ, I.V) I.X := fun r => G_lam (q_arg r)
  have hGc_sm : ContMDiffOn 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V).tangent ∞ G_comp (U ×ˢ V) :=
    hG_sm.comp hq_sm hq_maps
  have hGc_val : ∀ r ∈ U ×ˢ V,
      G_comp r = ⟨ψ.symm r.2,
        g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p) t_pts
          (fun i => ⟨hx i, (w.pts p ξ i).property⟩) (φ.symm r.1) (ψ.symm r.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm r.1 (1 : ℂ))⟩ := by
    intro r hr; dsimp [G_comp, q_arg]; rw [htangν_eq r.1 hr.1]
    have hreg_r : ((g.D.norm p).ν (φ.symm r.1)).val ∈ g.D.reg := hr.1.2.1
    have hfp : g.D.S.P.F.InFibreProduct IM IC t_pts (νC r.1) :=
      ⟨hreg_r, fun i => ⟨hx i, ((w.pts p ξ i).property).trans
        ((g.D.norm p).ν (φ.symm r.1)).property.symm⟩⟩
    rw [hG_val t_pts (νC r.1) hfp (ψ.symm r.2)
      ((g.D.norm p).dν (φ.symm r.1) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm r.1 (1 : ℂ)))]
    dsimp only [NodalPerturbation.pullback]; rw [dif_pos hreg_r]; rfl
  let L_chart : ℂ × I.V → I.V := fun r =>
    (tangentMapWithin 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψ ψ.source (G_comp r)).2
  have hL_sm : ContDiffOn ℝ ∞ L_chart (U ×ˢ V) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hψ_tang : ContMDiffOn 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V).tangent ∞
        (tangentMapWithin 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψ ψ.source)
        (Bundle.TotalSpace.proj ⁻¹' ψ.source) :=
      hψ_sm.contMDiffOn_tangentMapWithin hinf1 hψ_src_open.uniqueMDiffOn
    have hmap_src : MapsTo G_comp (U ×ˢ V) (Bundle.TotalSpace.proj ⁻¹' ψ.source) := by
      intro r hr; change (G_comp r).1 ∈ ψ.source; rw [hGc_val r hr]; exact ψ.map_target hr.2
    have hcomp_t : ContMDiffOn 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V).tangent ∞
        (fun r => tangentMapWithin 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψ ψ.source (G_comp r)) (U ×ˢ V) :=
      hψ_tang.comp hGc_sm hmap_src
    intro r hr
    have h2 := (Bundle.contMDiffWithinAt_totalSpace (f := fun r =>
      tangentMapWithin 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψ ψ.source (G_comp r))).mp (hcomp_t r hr)
    simpa [L_chart] using h2.2
  have hL_val : ∀ r ∈ U ×ˢ V,
      L_chart r = D (ψ.symm r.2)
        (g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p) t_pts
          (fun i => ⟨hx i, (w.pts p ξ i).property⟩) (φ.symm r.1) (ψ.symm r.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm r.1 (1 : ℂ))) := by
    intro r hr; dsimp [L_chart]; rw [hGc_val r hr, hD]
    change mfderivWithin 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψ ψ.source (ψ.symm r.2) _ = _
    rw [mfderivWithin_of_isOpen hψ_src_open (ψ.map_target hr.2)]; rfl
  let b : ℂ → I.V → I.V := fun wc y => (2 : ℝ) • A y (L_chart (wc, y))
  have hb_sm : ContDiffOn ℝ ∞ (fun r : ℂ × I.V => b r.1 r.2) (U ×ˢ V) :=
    contDiffOn_const.smul ((hA_sm.comp contDiffOn_snd (fun _ hr => hr.2)).clm_apply hL_sm)
  have hu_eq : ∀ wc ∈ U, fderiv ℝ u wc Complex.I = A (u wc) (fderiv ℝ u wc 1) + b wc (u wc) := by
    intro wc hwc
    set z := φ.symm wc
    have hz_reg : ((g.D.norm p).ν z).val ∈ g.D.reg := hwc.2.1
    have hfz_src : f z ∈ ψ.source := hwc.2.2
    have hmd_φs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).contMDiffAt
        ((isOpen_extChartAt_target z₀).mem_nhds hwc.1)).mdifferentiableAt (by simp)
    have hmd_f : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f z :=
      (hf_c1.contMDiffAt (hU_reg_open.mem_nhds hz_reg)).mdifferentiableAt (by simp)
    have hmd_ψ : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψ (f z) :=
      (hψ_sm.contMDiffAt (hψ_src_open.mem_nhds hfz_src)).mdifferentiableAt (by simp)
    have hfd_u : ∀ v : ℂ, fderiv ℝ u wc v =
        D (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f z
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc v)) := by
      intro v
      have h1 : fderiv ℝ u wc = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (ψ ∘ (f ∘ φ.symm)) wc :=
        (mfderiv_eq_fderiv (f := ψ ∘ (f ∘ φ.symm)) (x := wc)).symm
      have h2 := mfderiv_comp wc hmd_ψ (hmd_f.comp wc hmd_φs)
      have h3 := mfderiv_comp wc hmd_f hmd_φs
      rw [h3] at h2; rw [hD]; exact DFunLike.congr_fun (h1.trans h2) v
    have hI_symm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc Complex.I =
        (g.D.norm p).surface.j z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc (1 : ℂ)) := by
      simpa [mul_one] using mfderiv_extChartAt_symm_I (g.D.norm p).surface z₀ hwc.1 1
    let Jz : I.V →L[ℝ] I.V := I.J.ac.endo (f z)
    set v₁ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc (1 : ℂ)
    set df₁ : I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f z v₁
    set dfI : I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f z ((g.D.norm p).surface.j z v₁)
    set L₁ : I.V := g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p) t_pts
      (fun i => ⟨hx i, (w.pts p ξ i).property⟩) z (f z) v₁
    have hres0 : (1 / 2 : ℝ) • (df₁ + Jz dfI) + L₁ = 0 := hgw z hz_reg v₁
    have hsum : df₁ + Jz dfI = -(2 : ℝ) • L₁ := by
      have h2 := congrArg (fun x : I.V => (2 : ℝ) • x) hres0
      simp only [smul_add, smul_smul, smul_zero] at h2; norm_num at h2
      rw [add_eq_zero_iff_eq_neg] at h2; simpa [neg_smul] using h2
    have hdfI : dfI = Jz df₁ + (2 : ℝ) • Jz L₁ := by
      have hJ := congrArg Jz hsum
      have hsq_dfI : Jz (Jz dfI) = -dfI := I.J.ac.sq (f z) dfI
      simp only [map_add, map_neg, map_smul, hsq_dfI] at hJ
      have : Jz df₁ - dfI = -((2 : ℝ) • Jz L₁) := by simpa [sub_eq_add_neg] using hJ
      exact eq_add_of_sub_eq' (by
        have := congrArg Neg.neg this; simpa [neg_sub, sub_eq_add_neg, add_comm] using this)
    rw [hfd_u Complex.I, hI_symm]
    change D (f z) dfI = A (u wc) (fderiv ℝ u wc 1) + b wc (u wc)
    have hD_app : ∀ (x : I.X) (v : I.V), D x v = chartD (f z₀) x v := fun x v =>
      congrFun (congrArg (fun g : I.V →L[ℝ] I.V => (g : I.V → I.V)) (hD x)) v
    have hcrD : ∀ v : I.V, D (f z) (Jz v) = A (u wc) (D (f z) v) := fun v => by
      rw [hD_app (f z) (Jz v), hD_app (f z) v]
      exact chartRep_apply I.J.ac.endo (f z₀) hfz_src v
    rw [hdfI, map_add, map_smul, hcrD df₁, hcrD L₁]
    have hfd1 : D (f z) df₁ = fderiv ℝ u wc 1 := by
      have := hfd_u 1
      simpa [df₁, v₁, z, u] using this.symm
    have hL_eq : L_chart (wc, u wc) = D (f z) L₁ := by
      have h1 := hL_val (wc, u wc) ⟨hwc, hu_maps hwc⟩
      have hψu : ψ.symm (u wc) = f z := ψ.left_inv hfz_src
      dsimp only at h1
      rw [hψu] at h1
      exact h1
    rw [hfd1, ← hL_eq]
  have hu_sm : ContDiffOn ℝ ∞ u U :=
    contDiffOn_of_inhomog_CR hU_open hV_open hA_sm hA_sq hb_sm hu_maps hu_c1 hu_eq
  have hu_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ u (φ z₀) :=
    contMDiffAt_iff_contDiffAt.2 (hu_sm.contDiffAt (hU_open.mem_nhds hw₀U))
  have hψs_at : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ ψ.symm (u (φ z₀)) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V)) (n := ∞) (f z₀)).contMDiffAt
      (hV_open.mem_nhds (hu_maps hw₀U))
  have hφ_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z₀ := contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun z => ψ.symm (u (φ z))) z₀ :=
    (hψs_at.comp (φ z₀) hu_at).comp z₀ hφ_at
  have hev : (fun z => ψ.symm (u (φ z))) =ᶠ[𝓝 z₀] f := by
    have hnhds : U_reg ∩ f ⁻¹' ψ.source ∈ 𝓝 z₀ :=
      (hf_c1.continuousOn.isOpen_inter_preimage hU_reg_open hψ_src_open).mem_nhds
        ⟨hreg₀, mem_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)⟩
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀), hnhds] with z hz_src hz_f
    simp only [u, φ.left_inv hz_src, ψ.left_inv hz_f.2]
  exact hcomp.congr_of_eventuallyEq hev.symm

end SmoothLocus

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

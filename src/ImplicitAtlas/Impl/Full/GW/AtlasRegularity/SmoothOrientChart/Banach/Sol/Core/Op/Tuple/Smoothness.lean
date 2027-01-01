import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Continuity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.SmoothReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Moduli

/-!
# Elliptic Regularity and Moduli Point Characterization

Proves that any solution of the GW equation `toTupleOf geom pde mp w` on a smooth fibre is `C^∞`
on the normalization (via `contDiffOn_of_inhomog_CR`), and characterizes `IsModuliPoint` on an
open neighborhood `B_mod ∋ 0` as `(pde.F_pde w, geom.F_inc w) = 0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Moduli

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

section Smoothness

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

/-- For `w ∈ pde.B_pde` over a smooth fibre, the map `z ↦ (toTupleOf w).map (ν z)` is `C¹`. -/
private lemma contMDiff_one_toTuple (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    {w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E} (hw : w ∈ pde.B_pde) :
    letI := J.ac.manifold
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1
      (fun z => (toTupleOf geom pde mp w).map ((setup.S.P.geom.norm (geom.b w)).ν z)) := by
  letI := J.ac.manifold
  letI := setup.S.P.geom.total
  let E_tot := BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E
  intro z
  let ν := (setup.S.P.geom.norm (geom.b w)).ν
  obtain ⟨N_ext, G, hmemN, hG_open, hG_c1, hG_eq⟩ :=
    geom.extends_on w (pde.B_pde_sub hw) (ν z).val (ν z).property
  have hν_sm : ContMDiff 𝓘(ℝ, ℂ)
      (𝓘(ℝ, E_tot).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) ∞
      (fun q => (w, (ν q).val)) :=
    contMDiff_const.prod_mk (setup.S.P.geom.norm (geom.b w)).smooth
  have hG_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1 (fun q => G (w, (ν q).val)) z :=
    (hG_c1.contMDiffAt (hG_open.mem_nhds hmemN)).comp z (hν_sm.contMDiffAt.of_le (by simp))
  have hev : (fun q => (toTupleOf geom pde mp w).map (ν q)) =ᶠ[𝓝 z]
      (fun q => G (w, (ν q).val)) := by
    filter_upwards [(hG_open.preimage hν_sm.continuous).mem_nhds hmemN] with q hq
    exact (hG_eq (w, (ν q).val) hq (pde.B_pde_sub hw) (ν q).property).symm
  exact hG_at.congr_of_eventuallyEq hev

/-- On a smooth fibre over `w ∈ pde.B_pde`, any solution of the GW equation is `C^∞` on the
normalization. -/
lemma isSmooth_of_equation (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    {w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E} (hw : w ∈ pde.B_pde)
    (hsm : ∀ q : setup.S.P.F.fibre (geom.b w),
      q.val ∈ setup.S.P.F.smoothLocus
        𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
    {hx : ∀ i, ((toTupleOf geom pde mp w).pts i).1 ∈ setup.S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))}
    (heq : (toTupleOf geom pde mp w).Equation setup.S.input hx) :
    letI := J.ac.manifold
    (setup.S.P.geom.norm (geom.b w)).IsSmooth 𝓘(ℝ, V) (toTupleOf geom pde mp w).map := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  letI := setup.S.P.geom.total
  let IC := 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))
  let IM := 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
  let N := setup.S.P.geom.norm (geom.b w)
  let t := toTupleOf geom pde mp w
  let f : N.surface.carrier → X := fun z => t.map (N.ν z)
  have hf_c1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1 f := contMDiff_one_toTuple geom pde mp hw
  intro z₀
  set φ := extChartAt 𝓘(ℝ, ℂ) z₀
  set ψ := extChartAt 𝓘(ℝ, V) (f z₀)
  have hψ_src_open : IsOpen ψ.source := isOpen_extChartAt_source (I := 𝓘(ℝ, V)) (f z₀)
  have hψ_sm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ψ ψ.source := by
    change ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (extChartAt 𝓘(ℝ, V) (f z₀))
      (extChartAt 𝓘(ℝ, V) (f z₀)).source
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  obtain ⟨D, hD⟩ : ∃ D : X → (V →L[ℝ] V), ∀ y, D y = chartD (f z₀) y := ⟨_, fun _ => rfl⟩
  let U : Set ℂ := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source)
  have hU_open : IsOpen U :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target z₀) (hψ_src_open.preimage hf_c1.continuous)
  have hw₀U : φ z₀ ∈ U := by
    refine ⟨mem_extChartAt_target z₀, ?_⟩
    show f (φ.symm (φ z₀)) ∈ ψ.source
    rw [φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)]
    exact mem_extChartAt_source (I := 𝓘(ℝ, V)) (f z₀)
  let V_tgt : Set V := ψ.target
  have hV_open : IsOpen V_tgt := isOpen_extChartAt_target (f z₀)
  let u : ℂ → V := fun wc => ψ (f (φ.symm wc))
  have hu_maps : MapsTo u U V_tgt := fun wc hwc => ψ.map_source hwc.2
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hinf1 : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top
  have hu_c1 : ContDiffOn ℝ 1 u U := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hφs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ.symm U :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).mono inter_subset_left).of_le h1le
    exact (hψ_sm.of_le h1le).comp (hf_c1.comp_contMDiffOn hφs) (fun wc hwc => hwc.2)
  let A : V → V →L[ℝ] V := chartRep J.ac.endo (f z₀)
  have hA_sm : ContDiffOn ℝ ∞ A V_tgt := contDiffOn_chartRep J.ac.endo J.smooth (f z₀)
  have hA_sq : ∀ y ∈ V_tgt, ∀ v : V, A y (A y v) = -v := fun y hy v =>
    chartRep_sq J.ac.endo J.ac.sq (f z₀) hy v
  obtain ⟨G_lam, hG_sm, hG_val⟩ := setup.S.lam.smooth t.param
  let νC : ℂ → setup.S.P.T := fun wc => (N.ν (φ.symm wc)).val
  have hνC_sm : ContMDiffOn 𝓘(ℝ, ℂ) IC ∞ νC U :=
    N.smooth.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).mono inter_subset_left)
  let tangν : ℂ → TangentBundle IC setup.S.P.T := fun wc =>
    tangentMapWithin 𝓘(ℝ, ℂ) IC νC U ⟨wc, (1 : ℂ)⟩
  have htangν_sm : ContMDiffOn 𝓘(ℝ, ℂ) IC.tangent ∞ tangν U := by
    have ht := hνC_sm.contMDiffOn_tangentMapWithin hinf1 hU_open.uniqueMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun wc : ℂ => (⟨wc, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) U := fun wc _ => by
      rw [Bundle.contMDiffWithinAt_totalSpace]
      exact ⟨contMDiffWithinAt_id, by simpa using (contMDiffWithinAt_const (c := (1 : ℂ)))⟩
    exact ht.comp hsec (fun wc hwc => hwc)
  have htangν_eq : ∀ wc ∈ U,
      tangν wc = ⟨νC wc, (N.dν (φ.symm wc)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc (1 : ℂ))).val⟩ := by
    intro wc hwc
    have h1 : mfderivWithin 𝓘(ℝ, ℂ) IC νC U wc (1 : ℂ) = mfderiv 𝓘(ℝ, ℂ) IC νC wc (1 : ℂ) := by
      rw [mfderivWithin_of_isOpen hU_open hwc]
    have hmd_φs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).contMDiffAt
        ((isOpen_extChartAt_target z₀).mem_nhds hwc.1)).mdifferentiableAt (by simp)
    have hmd_ν : MDifferentiableAt 𝓘(ℝ, ℂ) IC (fun z => (N.ν z).val) (φ.symm wc) :=
      (N.smooth (φ.symm wc)).mdifferentiableAt (by simp)
    have h2 : mfderiv 𝓘(ℝ, ℂ) IC νC wc (1 : ℂ) =
        mfderiv 𝓘(ℝ, ℂ) IC (fun z => (N.ν z).val) (φ.symm wc)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc (1 : ℂ)) := by
      change mfderiv 𝓘(ℝ, ℂ) IC ((fun z => (N.ν z).val) ∘ φ.symm) wc (1 : ℂ) = _
      rw [mfderiv_comp wc hmd_ν hmd_φs]; rfl
    exact congrArg (fun v : TangentSpace IC (νC wc) => (⟨νC wc, v⟩ : TangentBundle IC setup.S.P.T)) (h1.trans h2)
  let t_pts : Fin (∑ j, (α j).r) → setup.S.P.T := fun i => (t.pts i).val
  let q_arg : ℂ × V → (Fin (∑ j, (α j).r) → setup.S.P.T) × TangentBundle IC setup.S.P.T × X :=
    fun r => (t_pts, tangν r.1, ψ.symm r.2)
  have hq_sm : ContMDiffOn 𝓘(ℝ, ℂ × V)
      ((ModelWithCorners.pi (fun _ : Fin (∑ j, (α j).r) => IC)).prod (IC.tangent.prod 𝓘(ℝ, V))) ∞
      q_arg (U ×ˢ V_tgt) :=
    contMDiffOn_const.prod_mk
      ((htangν_sm.comp (contMDiffOn_iff_contDiffOn.2 contDiffOn_fst) (fun r hr => hr.1)).prod_mk
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, V)) (n := ∞) (f z₀)).comp
          (contMDiffOn_iff_contDiffOn.2 contDiffOn_snd) (fun r hr => hr.2)))
  have hq_maps : MapsTo q_arg (U ×ˢ V_tgt)
      {q | setup.S.P.F.InFibreProduct IM IC q.1 q.2.1.proj ∧
        q.2.1.snd ∈ setup.S.P.F.vertical IM IC q.2.1.proj} := by
    intro r hr; dsimp [q_arg]; rw [htangν_eq r.1 hr.1]
    refine ⟨⟨hsm (N.ν (φ.symm r.1)), fun i => ⟨hx i, ((t.pts i).property).trans
      (N.ν (φ.symm r.1)).property.symm⟩⟩, N.vertical _ _⟩
  let G_comp : ℂ × V → TangentBundle 𝓘(ℝ, V) X := fun r => G_lam (q_arg r)
  have hGc_sm : ContMDiffOn 𝓘(ℝ, ℂ × V) 𝓘(ℝ, V).tangent ∞ G_comp (U ×ˢ V_tgt) :=
    hG_sm.comp hq_sm hq_maps
  have hGc_val : ∀ r ∈ U ×ˢ V_tgt,
      G_comp r = ⟨ψ.symm r.2,
        setup.S.lam.pullback t.param (geom.b w) t_pts
          (fun i => ⟨hx i, (t.pts i).property⟩) (φ.symm r.1) (ψ.symm r.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm r.1 (1 : ℂ))⟩ := by
    intro r hr; dsimp [G_comp, q_arg]; rw [htangν_eq r.1 hr.1]
    have hreg_r := hsm (N.ν (φ.symm r.1))
    have hfp : setup.S.P.F.InFibreProduct IM IC t_pts (νC r.1) :=
      ⟨hreg_r, fun i => ⟨hx i, ((t.pts i).property).trans (N.ν (φ.symm r.1)).property.symm⟩⟩
    rw [hG_val t_pts (νC r.1) hfp (ψ.symm r.2)
      (N.dν (φ.symm r.1) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm r.1 (1 : ℂ)))]
    dsimp only [AN.NodalPerturbation.pullback]; rw [dif_pos hreg_r]
  let L_chart : ℂ × V → V := fun r =>
    (tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, V) ψ ψ.source (G_comp r)).2
  have hL_sm : ContDiffOn ℝ ∞ L_chart (U ×ˢ V_tgt) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hψ_tang : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞
        (tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, V) ψ ψ.source)
        (Bundle.TotalSpace.proj ⁻¹' ψ.source) :=
      hψ_sm.contMDiffOn_tangentMapWithin hinf1 hψ_src_open.uniqueMDiffOn
    have hmap_src : MapsTo G_comp (U ×ˢ V_tgt) (Bundle.TotalSpace.proj ⁻¹' ψ.source) := by
      intro r hr; change (G_comp r).1 ∈ ψ.source; rw [hGc_val r hr]; exact ψ.map_target hr.2
    intro r hr
    have h2 := (Bundle.contMDiffWithinAt_totalSpace (f := fun r =>
      tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, V) ψ ψ.source (G_comp r))).mp
      ((hψ_tang.comp hGc_sm hmap_src) r hr)
    simpa [L_chart] using h2.2
  have hL_val : ∀ r ∈ U ×ˢ V_tgt,
      L_chart r = D (ψ.symm r.2)
        (setup.S.lam.pullback t.param (geom.b w) t_pts
          (fun i => ⟨hx i, (t.pts i).property⟩) (φ.symm r.1) (ψ.symm r.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm r.1 (1 : ℂ))) := by
    intro r hr; dsimp [L_chart]; rw [hGc_val r hr, hD]
    change mfderivWithin 𝓘(ℝ, V) 𝓘(ℝ, V) ψ ψ.source (ψ.symm r.2) _ = _
    rw [mfderivWithin_of_isOpen hψ_src_open (ψ.map_target hr.2)]; rfl
  let b_cr : ℂ → V → V := fun wc y => (2 : ℝ) • A y (L_chart (wc, y))
  have hb_sm : ContDiffOn ℝ ∞ (fun r : ℂ × V => b_cr r.1 r.2) (U ×ˢ V_tgt) :=
    contDiffOn_const.smul ((hA_sm.comp contDiffOn_snd (fun _ hr => hr.2)).clm_apply hL_sm)
  have hu_eq : ∀ wc ∈ U, fderiv ℝ u wc Complex.I = A (u wc) (fderiv ℝ u wc 1) + b_cr wc (u wc) := by
    intro wc hwc
    set z := φ.symm wc
    have hfz_src : f z ∈ ψ.source := hwc.2
    have hmd_φs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).contMDiffAt
        ((isOpen_extChartAt_target z₀).mem_nhds hwc.1)).mdifferentiableAt (by simp)
    have hmd_f : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f z := (hf_c1 z).mdifferentiableAt (by simp)
    have hmd_ψ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ψ (f z) :=
      (hψ_sm.contMDiffAt (hψ_src_open.mem_nhds hfz_src)).mdifferentiableAt (by simp)
    have hfd_u : ∀ v : ℂ, fderiv ℝ u wc v =
        D (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f z
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc v)) := by
      intro v
      have h1 : fderiv ℝ u wc = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (ψ ∘ (f ∘ φ.symm)) wc :=
        (mfderiv_eq_fderiv (f := ψ ∘ (f ∘ φ.symm)) (x := wc)).symm
      have h2 := mfderiv_comp wc hmd_ψ (hmd_f.comp wc hmd_φs)
      rw [mfderiv_comp wc hmd_f hmd_φs] at h2; rw [hD]; exact DFunLike.congr_fun (h1.trans h2) v
    have hI_symm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc Complex.I =
        N.surface.j z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc (1 : ℂ)) := by
      simpa [mul_one] using mfderiv_extChartAt_symm_I N.surface z₀ hwc.1 1
    let Jz : V →L[ℝ] V := J.ac.endo (f z)
    set v₁ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm wc (1 : ℂ)
    set df₁ : V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f z v₁
    set dfI : V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f z (N.surface.j z v₁)
    set L₁ : V := setup.S.lam.pullback t.param (geom.b w) t_pts
      (fun i => ⟨hx i, (t.pts i).property⟩) z (f z) v₁
    have hres0 : (1 / 2 : ℝ) • (df₁ + Jz dfI) + L₁ = 0 := heq z v₁
    have hsum : df₁ + Jz dfI = -(2 : ℝ) • L₁ := by
      have h2 := congrArg (fun y : V => (2 : ℝ) • y) hres0
      simp only [smul_add, smul_smul, smul_zero] at h2; norm_num at h2
      rw [add_eq_zero_iff_eq_neg] at h2; simpa [neg_smul] using h2
    have hdfI : dfI = Jz df₁ + (2 : ℝ) • Jz L₁ := by
      have hJ := congrArg Jz hsum
      have hsq_dfI : Jz (Jz dfI) = -dfI := J.ac.sq (f z) dfI
      simp only [map_add, map_neg, map_smul, hsq_dfI] at hJ
      have : Jz df₁ - dfI = -((2 : ℝ) • Jz L₁) := by simpa [sub_eq_add_neg] using hJ
      exact eq_add_of_sub_eq' (by
        have := congrArg Neg.neg this; simpa [neg_sub, sub_eq_add_neg, add_comm] using this)
    rw [hfd_u Complex.I, hI_symm]
    change D (f z) dfI = A (u wc) (fderiv ℝ u wc 1) + b_cr wc (u wc)
    have hD_app : ∀ (y : X) (v : V), D y v = chartD (f z₀) y v := fun y v =>
      congrFun (congrArg (fun g : V →L[ℝ] V => (g : V → V)) (hD y)) v
    have hcrD : ∀ v : V, D (f z) (Jz v) = A (u wc) (D (f z) v) := fun v => by
      rw [hD_app (f z) (Jz v), hD_app (f z) v]
      exact chartRep_apply J.ac.endo (f z₀) hfz_src v
    rw [hdfI, map_add, map_smul, hcrD df₁, hcrD L₁]
    have hfd1 : D (f z) df₁ = fderiv ℝ u wc 1 := by
      have := hfd_u 1; simpa [df₁, v₁, z, u] using this.symm
    have hL_eq : L_chart (wc, u wc) = D (f z) L₁ := by
      have h1 := hL_val (wc, u wc) ⟨hwc, hu_maps hwc⟩
      have hψu : ψ.symm (u wc) = f z := ψ.left_inv hfz_src
      dsimp only at h1; rw [hψu] at h1; exact h1
    rw [hfd1, ← hL_eq]
  have hu_sm : ContDiffOn ℝ ∞ u U :=
    contDiffOn_of_inhomog_CR hU_open hV_open hA_sm hA_sq hb_sm hu_maps hu_c1 hu_eq
  have hu_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ u (φ z₀) :=
    contMDiffAt_iff_contDiffAt.2 (hu_sm.contDiffAt (hU_open.mem_nhds hw₀U))
  have hψs_at : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ψ.symm (u (φ z₀)) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, V)) (n := ∞) (f z₀)).contMDiffAt
      (hV_open.mem_nhds (hu_maps hw₀U))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (fun z => ψ.symm (u (φ z))) z₀ :=
    (hψs_at.comp (φ z₀) hu_at).comp z₀ (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)))
  have hev : (fun z => ψ.symm (u (φ z))) =ᶠ[𝓝 z₀] f := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀),
      (hψ_src_open.preimage hf_c1.continuous).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, V)) (f z₀))] with z hz_src hz_f
    simp only [u, φ.left_inv hz_src, ψ.left_inv hz_f]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Open neighborhood `B_mod ⊆ B_cont` of `0` on which `toTupleOf` is a moduli point iff
`(pde.F_pde w, geom.F_inc w) = 0`. -/
theorem exists_open_moduli_iff (hol : atlas.Holomorphic)
    (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    (hcenter : setup.S.center.IsModuliPoint setup.S.input)
    {B_cont : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)}
    (hB_cont_open : IsOpen B_cont)
    (h0_Bcont : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_cont)
    (hB_cont_sub : B_cont ⊆ mp.B_pts)
    (hcont : ContinuousOn (toTupleOf geom pde mp) B_cont) :
    ∃ B_mod : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E),
      IsOpen B_mod ∧ (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_mod ∧
      B_mod ⊆ B_cont ∧
      ∀ w ∈ B_mod, (toTupleOf geom pde mp w).IsModuliPoint setup.S.input ↔
        (pde.F_pde w, geom.F_inc w) = 0 := by
  obtain ⟨B_sm, hB_sm_open, hs_Bsm, hB_sm⟩ := exists_open_smooth_base setup
  obtain ⟨N_cls, hN_cls, B₀, hB₀_open, hs_B₀, hcls⟩ := class_near setup.S hol hcenter
  obtain ⟨N_open, hN_sub, hN_isOpen, hcenter_N⟩ := _root_.mem_nhds_iff.mp hN_cls
  let N_open' := N_open ∩ (fun t : AN.GWTuple setup.S.input => fun i => (t.pts i).1) ⁻¹' pde.N_pts
  have hN'_open : IsOpen N_open' := hN_isOpen.inter (pde.isOpen_N_pts.preimage (AN.GWTuple.continuous_pts setup.S.input))
  let B₁ := B_cont ∩ (toTupleOf geom pde mp) ⁻¹' N_open'
  have hB₁_open : IsOpen B₁ := hcont.isOpen_inter_preimage hB_cont_open hN'_open
  have h0_B₁ : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B₁ :=
    ⟨h0_Bcont, by show toTupleOf geom pde mp 0 ∈ N_open'; rw [toTupleOf_zero]; exact ⟨hcenter_N, pde.center_mem_N_pts⟩⟩
  let B_mod := B₁ ∩ geom.b ⁻¹' (B_sm ∩ B₀)
  have hb_cont : ContinuousOn geom.b B₁ :=
    geom.contMDiffOn_b.continuousOn.mono (inter_subset_left.trans (hB_cont_sub.trans (mp.B_pts_sub.trans pde.B_pde_sub)))
  have hB_mod_open : IsOpen B_mod := hb_cont.isOpen_inter_preimage hB₁_open (hB_sm_open.inter hB₀_open)
  have h0_Bmod : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_mod :=
    ⟨h0_B₁, by show geom.b 0 ∈ B_sm; rw [b_zero geom]; exact hs_Bsm, by show geom.b 0 ∈ B₀; rw [b_zero geom]; exact hs_B₀⟩
  refine ⟨B_mod, hB_mod_open, h0_Bmod, fun _ hw => hw.1.1, fun w hw => ?_⟩
  have hw_pts : w ∈ mp.B_pts := hB_cont_sub hw.1.1
  have hw_pde : w ∈ pde.B_pde := mp.B_pts_sub hw_pts
  have hw_geom : w ∈ geom.B_geom := pde.B_pde_sub hw_pde
  constructor
  · rintro ⟨hx, -, -, hmark, hint, htr, heq⟩
    exact Prod.ext
      ((pde.F_pde_eq_zero_iff w hw_pde (toTupleOf geom pde mp w) rfl
        (toTupleOf_param geom pde mp w) (toTupleOf_map geom pde mp w) hw.1.2.2 hx hint htr).mpr heq)
      ((geom.F_inc_eq_zero_iff w hw_geom).mpr hmark)
  · intro hzero
    have hpde0 : pde.F_pde w = 0 := congrArg Prod.fst hzero
    have hinc0 : geom.F_inc w = 0 := congrArg Prod.snd hzero
    have hx : ∀ i, ((toTupleOf geom pde mp w).pts i).1 ∈ setup.S.P.F.smoothLocus
        𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) :=
      fun i => by rw [toTupleOf_pts geom pde mp hw_pts i]; exact mp.pts_smooth w hw_pts i
    have hint : ∀ i, (toTupleOf geom pde mp w).map ((toTupleOf geom pde mp w).pts i) ∈
        (setup.S.input.Dpt i).interior := fun i => by
      show geom.U (w, ((toTupleOf geom pde mp w).pts i).val) ∈ _
      rw [toTupleOf_pts geom pde mp hw_pts i]; exact mp.pts_interior w hw_pts i
    have htr : ∀ i, ∃ z, (setup.S.P.geom.norm (geom.b w)).ν z = (toTupleOf geom pde mp w).pts i ∧
        AN.IsTransverseAt 𝓘(ℝ, ℂ)
          (fun q => (toTupleOf geom pde mp w).map ((setup.S.P.geom.norm (geom.b w)).ν q)) z
          (setup.S.input.Dpt i) := fun i => by
      obtain ⟨z, hz_eq, hz_tr⟩ := mp.pts_transverse w hw_pts i
      exact ⟨z, Subtype.ext (by rw [toTupleOf_pts geom pde mp hw_pts i]; exact hz_eq), hz_tr⟩
    have heq : (toTupleOf geom pde mp w).Equation setup.S.input hx :=
      (pde.F_pde_eq_zero_iff w hw_pde (toTupleOf geom pde mp w) rfl
        (toTupleOf_param geom pde mp w) (toTupleOf_map geom pde mp w) hw.1.2.2 hx hint htr).mp hpde0
    have hsm_map : (setup.S.P.geom.norm (geom.b w)).IsSmooth 𝓘(ℝ, V)
        (toTupleOf geom pde mp w).map :=
      isSmooth_of_equation geom pde mp hw_pde (hB_sm (geom.b w) hw.2.1) heq
    exact ⟨hx, hsm_map, hcls (toTupleOf geom pde mp w) (hN_sub hw.1.2.1) hw.2.2 hsm_map,
      (geom.F_inc_eq_zero_iff w hw_geom).mp hinc0, hint, htr, heq⟩

end Smoothness

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

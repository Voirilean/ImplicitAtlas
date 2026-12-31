import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.NodeEstimate
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.NodeBootstrap
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.SmoothReg

/-!
# Smoothness and pointwise GW equation at a node preimage

Combines `NodeEstimate.node_map_continuousOn_and_deriv_bound`, `SmoothReg`, and
`NodeBootstrap.node_puncture_bootstrap` to show that for a small zero `ξ ∈ w.dom p` with
`(w.f p).F ξ = 0`, the map `z ↦ (w.tuple p ξ).map ((g.D.norm p).ν z)` is `C^∞` at every node
preimage `z₀` and satisfies the pointwise GW equation at `z₀`.
-/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
  ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
  Set Metric Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

set_option maxHeartbeats 1200000

private lemma node_chart_fderiv {I : Context} {g : G I} {p : g.D.P} {z₀ : g.D.Riem p}
    (f : g.D.Riem p → I.X) {w' : ℂ}
    (htgt : w' + extChartAt 𝓘(ℝ, ℂ) z₀ z₀ ∈ (extChartAt 𝓘(ℝ, ℂ) z₀).target)
    (hf_src : letI := I.J.ac.manifold
      f ((extChartAt 𝓘(ℝ, ℂ) z₀).symm (w' + extChartAt 𝓘(ℝ, ℂ) z₀ z₀)) ∈
        (extChartAt 𝓘(ℝ, I.V) (f z₀)).source)
    (hmd_f : letI := I.J.ac.manifold
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f
        ((extChartAt 𝓘(ℝ, ℂ) z₀).symm (w' + extChartAt 𝓘(ℝ, ℂ) z₀ z₀))) (v : ℂ) :
    letI := I.J.ac.manifold
    let φ := extChartAt 𝓘(ℝ, ℂ) z₀
    let Φ : ℂ → g.D.Riem p := fun w'' => φ.symm (w'' + φ z₀)
    let ψX := extChartAt 𝓘(ℝ, I.V) (f z₀)
    let D : I.X → I.V →L[ℝ] I.V := fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψX x
    fderiv ℝ (fun w'' => ψX (f (Φ w''))) w' v =
      D (f (Φ w')) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (Φ w')
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (w' + φ z₀) v)) := by
  letI := I.J.ac.manifold
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  let Φ : ℂ → g.D.Riem p := fun w'' => φ.symm (w'' + φ z₀)
  let ψX := extChartAt 𝓘(ℝ, I.V) (f z₀)
  have hmd_add : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w'' : ℂ => w'' + φ z₀) w' :=
    (contMDiffAt_id.add contMDiffAt_const :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w'' : ℂ => w'' + φ z₀) w').mdifferentiableAt (by simp)
  have hmd_φs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (w' + φ z₀) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).contMDiffAt
      ((isOpen_extChartAt_target z₀).mem_nhds htgt)).mdifferentiableAt (by simp)
  have hmd_Φ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w' := hmd_φs.comp w' hmd_add
  have hψ_sm : ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ ψX ψX.source := by
    simpa [ψX, extChartAt_source] using contMDiffOn_extChartAt (I := 𝓘(ℝ, I.V)) (x := f z₀)
  have hmd_ψ : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψX (f (Φ w')) :=
    (hψ_sm.contMDiffAt ((isOpen_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)).mem_nhds hf_src)).mdifferentiableAt (by simp)
  have hmf_add : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w'' : ℂ => w'' + φ z₀) w' =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id w').add_const (φ z₀)).fderiv
  have hmf_Φ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w' = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (w' + φ z₀) := by
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ.symm ∘ fun w'' : ℂ => w'' + φ z₀) w' = _
    rw [mfderiv_comp w' hmd_φs hmd_add, hmf_add]; ext x; rfl
  have h1 : fderiv ℝ (fun w'' => ψX (f (Φ w''))) w' = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (ψX ∘ (f ∘ Φ)) w' :=
    (mfderiv_eq_fderiv (f := ψX ∘ (f ∘ Φ)) (x := w')).symm
  have h2 := mfderiv_comp w' hmd_ψ (hmd_f.comp w' hmd_Φ)
  rw [mfderiv_comp w' hmd_f hmd_Φ, hmf_Φ] at h2
  exact DFunLike.congr_fun (h1.trans h2) v

private lemma node_gw_eq_at_center {I : Context} {g : G I} {w : W g} {p : g.D.P}
    {ξ : (w.f p).X} (hx : ∀ i, (w.pts p ξ i).val ∈ g.D.reg)
    {z₀ : g.D.Riem p} (hnotreg : ((g.D.norm p).ν z₀).val ∉ g.D.reg)
    (hf_sm0 : letI := I.J.ac.manifold
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)) z₀)
    (hu_eq0 : letI := I.J.ac.manifold
      let φ := extChartAt 𝓘(ℝ, ℂ) z₀
      let f : g.D.Riem p → I.X := fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)
      let u : ℂ → I.V := fun w' => extChartAt 𝓘(ℝ, I.V) (f z₀) (f (φ.symm (w' + φ z₀)))
      fderiv ℝ u 0 Complex.I = chartRep I.J.ac.endo (f z₀) (u 0) (fderiv ℝ u 0 1)) (v : ℂ) :
    letI := I.J.ac.manifold
    let f : g.D.Riem p → I.X := fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)
    gwResidual ((g.D.norm p).surface.j z₀) (⇑(I.J.ac.endo (f z₀)))
      (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f z₀))
      (fun a => g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p)
        (fun i => (w.pts p ξ i).val) (fun i => ⟨hx i, (w.pts p ξ i).property⟩) z₀ (f z₀) a) v = 0 := by
  letI := I.J.ac.manifold
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  let f : g.D.Riem p → I.X := fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)
  let ψX := extChartAt 𝓘(ℝ, I.V) (f z₀)
  let u : ℂ → I.V := fun w' => ψX (f (φ.symm (w' + φ z₀)))
  let D : I.X → I.V →L[ℝ] I.V := fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψX x
  have hD_app : ∀ (x : I.X) (y : I.V), D x y = chartD (f z₀) x y := fun _ _ => rfl
  have hΦ0 : φ.symm (0 + φ z₀) = z₀ := by
    rw [zero_add]; exact φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)
  have hmd_f0 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f z₀ := hf_sm0.mdifferentiableAt (by simp)
  set v₁' : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z₀) (1 : ℂ)
  have hI_symm0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z₀) Complex.I =
      (g.D.norm p).surface.j z₀ v₁' := by
    have h := mfderiv_extChartAt_symm_I (g.D.norm p).surface z₀ (mem_extChartAt_target z₀) 1
    rwa [φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀), mul_one] at h
  let L : ℂ →L[ℝ] I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f z₀
  have hfd_u0 : ∀ w' : ℂ, fderiv ℝ u 0 w' =
      D (f z₀) (L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z₀) w')) := by
    intro w'
    have h := node_chart_fderiv f (w' := 0)
      (by rw [zero_add]; exact mem_extChartAt_target z₀)
      (by rw [hΦ0]; exact mem_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀))
      (by rwa [hΦ0]) w'
    have heq1 : ∀ a b : ℂ, a = b → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm a w' =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm b w' := by rintro a _ rfl; rfl
    have heq2 : ∀ (x y : g.D.Riem p) (a : ℂ), x = y →
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f x a = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f y a := by
      rintro x _ a rfl; rfl
    change fderiv ℝ u 0 w' = D (f (φ.symm (0 + φ z₀)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (φ.symm (0 + φ z₀))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (0 + φ z₀) w')) at h
    rw [heq1 _ _ (zero_add _), heq2 _ _ _ hΦ0, hΦ0] at h; exact h
  let Jz₀ : I.V →L[ℝ] I.V := I.J.ac.endo (f z₀)
  have hJz₀_sq : ∀ x : I.V, Jz₀ (Jz₀ x) = -x := fun x => I.J.ac.sq (f z₀) x
  have hu0_eq : u 0 = ψX (f z₀) := by simp only [u, hΦ0]
  have hcr0 : D (f z₀) (Jz₀ (L v₁')) = chartRep I.J.ac.endo (f z₀) (u 0) (D (f z₀) (L v₁')) := by
    rw [hu0_eq, hD_app, hD_app]
    exact chartRep_apply I.J.ac.endo (f z₀) (mem_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)) (L v₁')
  have hu_eq0' : D (f z₀) (L ((g.D.norm p).surface.j z₀ v₁')) = D (f z₀) (Jz₀ (L v₁')) := by
    have h : fderiv ℝ u 0 Complex.I = chartRep I.J.ac.endo (f z₀) (u 0) (fderiv ℝ u 0 1) := hu_eq0
    rw [hfd_u0 Complex.I, hI_symm0, hfd_u0 1, ← hcr0] at h; exact h
  have hD_inj : Function.Injective (D (f z₀)) := by
    have hdψ := (contMDiffAt_extChartAt (I := 𝓘(ℝ, I.V)) (n := ∞) (x := f z₀)).mdifferentiableAt (by simp)
    have hdψs := ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V)) (n := ∞) (f z₀)).contMDiffAt
      ((isOpen_extChartAt_target (f z₀)).mem_nhds (mem_extChartAt_target (f z₀)))).mdifferentiableAt (by simp)
    have hev : (ψX.symm ∘ ψX) =ᶠ[𝓝 (f z₀)] id := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀))] with x hx; exact ψX.left_inv hx
    have hcomp := mfderiv_comp (f z₀) hdψs hdψ; rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    exact Function.LeftInverse.injective fun x => (DFunLike.congr_fun hcomp x).symm
  set jv₁' : ℂ := (g.D.norm p).surface.j z₀ v₁'
  set jjv₁' : ℂ := (g.D.norm p).surface.j z₀ jv₁'
  have hcr_v₁ : L jv₁' = Jz₀ (L v₁') := hD_inj hu_eq0'
  have hcr_jv₁ : L jjv₁' = Jz₀ (L jv₁') := by
    rw [show jjv₁' = -v₁' from (g.D.norm p).surface.j_sq z₀ v₁', L.map_neg, hcr_v₁, hJz₀_sq]
  let w_vec : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀ v
  have hv_decomp : v = w_vec.re • v₁' + w_vec.im • jv₁' := by
    have hdφ := (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).mdifferentiableAt (by simp)
    have hdφs := ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).contMDiffAt
      ((isOpen_extChartAt_target z₀).mem_nhds (mem_extChartAt_target z₀))).mdifferentiableAt (by simp)
    have hev : (φ.symm ∘ φ) =ᶠ[𝓝 z₀] id := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)] with z hz; exact φ.left_inv hz
    have hcomp := mfderiv_comp z₀ hdφs hdφ; rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    have hv_eq : v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z₀) w_vec := DFunLike.congr_fun hcomp v
    have hw_eq : w_vec = w_vec.re • (1 : ℂ) + w_vec.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv_eq, hw_eq]
    rw [map_add, map_smul, map_smul, hI_symm0]
  have hj_lin : (g.D.norm p).surface.j z₀ (w_vec.re • v₁' + w_vec.im • jv₁') =
      w_vec.re • jv₁' + w_vec.im • jjv₁' := by
    change Complex.I * (w_vec.re • v₁' + w_vec.im • jv₁') =
      w_vec.re • (Complex.I * v₁') + w_vec.im • (Complex.I * jv₁')
    rw [mul_add, mul_smul_comm, mul_smul_comm]
  have hcr_v : L ((g.D.norm p).surface.j z₀ v) = Jz₀ (L v) := by
    rw [hv_decomp, hj_lin, L.map_add, L.map_smul, L.map_smul, hcr_v₁, hcr_jv₁,
      L.map_add, L.map_smul, L.map_smul, Jz₀.map_add, Jz₀.map_smul, Jz₀.map_smul]
  have hlam0 : g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p)
      (fun i => (w.pts p ξ i).val) (fun i => ⟨hx i, (w.pts p ξ i).property⟩) z₀ (f z₀) v = 0 := by
    unfold NodalPerturbation.pullback; dsimp only; rw [dif_neg hnotreg]
  unfold gwResidual antilinearPart
  change (1 / 2 : ℝ) • (L v + Jz₀ (L ((g.D.norm p).surface.j z₀ v))) + _ = 0
  rw [hcr_v, hJz₀_sq, add_neg_cancel, smul_zero, zero_add]
  exact hlam0

/-- At a node preimage `z₀` (`((g.D.norm p).ν z₀).val ∉ g.D.reg`), a small zero of `(w.f p).F`
gives a `C^∞` map on the normalization and satisfies the pointwise GW equation at `z₀`. -/
theorem contMDiffAt_top_and_eq_of_node {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (hsp : w.SpacesAt p)
    (hres : w.ResidueAt p ξ ((w.f p).F ξ)) (hF : (w.f p).F ξ = 0)
    {C : ℝ} (hC : 0 < C)
    (hemb_node : ∀ j, let a := p.1 j
      let f := g.neckField p (w.fld p ξ) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖)
    (hx : ∀ i, (w.pts p ξ i).val ∈ g.D.reg)
    {z₀ : g.D.Riem p} (hnotreg : ((g.D.norm p).ν z₀).val ∉ g.D.reg) :
    letI := I.J.ac.manifold
    let f : g.D.Riem p → I.X := fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ f z₀ ∧
      ∀ v : ℂ, gwResidual ((g.D.norm p).surface.j z₀) (⇑(I.J.ac.endo (f z₀)))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f z₀))
        (fun a => g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p)
          (fun i => (w.pts p ξ i).val) (fun i => ⟨hx i, (w.pts p ξ i).property⟩) z₀ (f z₀) a) v = 0 := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cd⟩ := exists_nodeCoordData hg hp hnotreg
  obtain ⟨ρ', K, hρ'_pos, hρ'_le, hu_cont, hf_maps_src, hu_maps, hu_deriv⟩ :=
    node_map_continuousOn_and_deriv_bound hg hp hdom hsp hC hemb_node cd
  obtain ⟨hx', _, hgw⟩ := gwResidual_eq_zero_of_regular hres hF
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  let Φ : ℂ → g.D.Riem p := fun w' => φ.symm (w' + φ z₀)
  let f : g.D.Riem p → I.X := fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)
  let ψX := extChartAt 𝓘(ℝ, I.V) (f z₀)
  let u : ℂ → I.V := fun w' => ψX (f (Φ w'))
  let A : I.V → I.V →L[ℝ] I.V := chartRep I.J.ac.endo (f z₀)
  let D : I.X → I.V →L[ℝ] I.V := fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ψX x
  have hD_app : ∀ (x : I.X) (y : I.V), D x y = chartD (f z₀) x y := fun _ _ => rfl
  have hV_open : IsOpen ψX.target := isOpen_extChartAt_target (f z₀)
  have hψ_src_open : IsOpen ψX.source := isOpen_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)
  have hψ_sm : ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ ψX ψX.source := by
    simpa [ψX, extChartAt_source] using contMDiffOn_extChartAt (I := 𝓘(ℝ, I.V)) (x := f z₀)
  have hΦ_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ (ball 0 ρ') :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) z₀).comp
      (contMDiffOn_id.add contMDiffOn_const) (fun w' hw' => cd.hφ_tgt w' (ball_subset_ball hρ'_le hw'))
  have hu_sm_punct : ContDiffOn ℝ ∞ u (ball 0 ρ' \ {0}) := by
    rw [← contMDiffOn_iff_contDiffOn]; intro w' hw'
    have hreg_w' := cd.hreg w' ⟨ball_subset_ball hρ'_le hw'.1, hw'.2⟩
    have hf_sm := contMDiffAt_top_of_regular hg hp hsp hdom hres hF (Φ w') hreg_w'
    have hΦ_at := hΦ_sm.contMDiffAt (isOpen_ball.mem_nhds hw'.1)
    have hψ_at := hψ_sm.contMDiffAt (hψ_src_open.mem_nhds (hf_maps_src hw'.1))
    exact ((hψ_at.comp (Φ w') hf_sm).comp w' hΦ_at).contMDiffWithinAt
  have hu_eq_punct : ∀ w' ∈ ball (0 : ℂ) ρ' \ {0},
      fderiv ℝ u w' Complex.I = A (u w') (fderiv ℝ u w' 1) := by
    intro w' hw'
    have hreg_w' := cd.hreg w' ⟨ball_subset_ball hρ'_le hw'.1, hw'.2⟩
    have hmid_w' := cd.hmid w' ⟨ball_subset_ball hρ'_le hw'.1, hw'.2⟩
    have hmd_f : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (Φ w') :=
      (contMDiffAt_top_of_regular hg hp hsp hdom hres hF (Φ w') hreg_w').mdifferentiableAt (by simp)
    have hlam0 : ∀ a, g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p)
        (fun i => (w.pts p ξ i).val) (fun i => ⟨hx' i, (w.pts p ξ i).property⟩)
        (Φ w') (f (Φ w')) a = 0 := by
      intro a; unfold NodalPerturbation.pullback; dsimp only; rw [dif_pos hreg_w']
      generalize_proofs _ hpf
      rcases (hg.2.2.2.2.2.2 p hp).2.1 (w.tuple p ξ).param
        ⟨(fun i => (w.pts p ξ i).val, ((g.D.norm p).ν (Φ w')).val), hpf⟩ (f (Φ w')) with h0 | hnotmid
      · change (g.D.S.lam.value (w.tuple p ξ).param
          ⟨(fun i => (w.pts p ξ i).val, ((g.D.norm p).ν (Φ w')).val), hpf⟩ (f (Φ w'))) _ = 0
        rw [h0]; simp
      · exact absurd ⟨(g.D.norm p).ν (Φ w'), hmid_w', rfl⟩ hnotmid
    let Jz : I.V →L[ℝ] I.V := I.J.ac.endo (f (Φ w'))
    set v₁ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (w' + φ z₀) (1 : ℂ)
    set df₁ : I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (Φ w') v₁
    set dfI : I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (Φ w') ((g.D.norm p).surface.j (Φ w') v₁)
    have hres0 : (1 / 2 : ℝ) • (df₁ + Jz dfI) = 0 := by
      have h := hgw (Φ w') hreg_w' v₁
      let lam_v : I.V := g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p)
        (fun i => (w.pts p ξ i).val) (fun i => ⟨hx' i, (w.pts p ξ i).property⟩) (Φ w') (f (Φ w')) v₁
      have h0 : lam_v = 0 := hlam0 v₁
      change (1 / 2 : ℝ) • (df₁ + Jz dfI) + lam_v = 0 at h
      rwa [h0, add_zero] at h
    have hsum : df₁ + Jz dfI = 0 := by
      have h2 := congrArg (fun x : I.V => (2 : ℝ) • x) hres0
      simp only [smul_smul, smul_zero] at h2; norm_num at h2; exact h2
    have hdfI : dfI = Jz df₁ := by
      have hJ := congrArg Jz hsum
      have hJz_sq : Jz (Jz dfI) = -dfI := I.J.ac.sq (f (Φ w')) dfI
      rw [map_add, hJz_sq, map_zero, add_neg_eq_zero] at hJ; exact hJ.symm
    have hI_symm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (w' + φ z₀) Complex.I =
        (g.D.norm p).surface.j (Φ w') v₁ := by
      have h := mfderiv_extChartAt_symm_I (g.D.norm p).surface z₀
        (cd.hφ_tgt w' (ball_subset_ball hρ'_le hw'.1)) 1
      rw [mul_one] at h; exact h
    have hfd : ∀ a : ℂ, fderiv ℝ u w' a = D (f (Φ w')) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (Φ w')
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (w' + φ z₀) a)) := fun a =>
      node_chart_fderiv f (cd.hφ_tgt w' (ball_subset_ball hρ'_le hw'.1)) (hf_maps_src hw'.1) hmd_f a
    rw [hfd Complex.I, hI_symm, hfd 1]
    change D (f (Φ w')) dfI = A (u w') (D (f (Φ w')) df₁)
    rw [hdfI, hD_app, hD_app]; exact chartRep_apply I.J.ac.endo (f z₀) (hf_maps_src hw'.1) df₁
  obtain ⟨hu_cd0, hu_eq0⟩ := node_puncture_bootstrap I.V A ψX.target hV_open
    (contDiffOn_chartRep I.J.ac.endo I.J.smooth (f z₀))
    (fun y hy v => chartRep_sq I.J.ac.endo I.J.ac.sq (f z₀) hy v)
    hρ'_pos hδ_pos hu_cont hu_maps hu_sm_punct hu_eq_punct hu_deriv
  have hf_sm0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ f z₀ := by
    have hψs_at : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ ψX.symm (u 0) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V)) (n := ∞) (f z₀)).contMDiffAt
        (hV_open.mem_nhds (hu_maps (mem_ball_self hρ'_pos)))
    have hφ_sub : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => φ z - φ z₀) z₀ :=
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ))).sub contMDiffAt_const
    have hψu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (ψX.symm ∘ u) (φ z₀ - φ z₀) := by
      rw [sub_self]; exact hψs_at.comp 0 (contMDiffAt_iff_contDiffAt.2 hu_cd0)
    have hev : ((ψX.symm ∘ u) ∘ fun z => φ z - φ z₀) =ᶠ[𝓝 z₀] f := by
      have hnhds1 : (fun z => φ z - φ z₀) ⁻¹' ball 0 ρ' ∈ 𝓝 z₀ :=
        hφ_sub.continuousAt.preimage_mem_nhds
          (by simpa [sub_self] using isOpen_ball.mem_nhds (mem_ball_self hρ'_pos))
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀), hnhds1] with z hz_src hz_ball
      have hΦz : Φ (φ z - φ z₀) = z := by
        simp only [Φ, sub_add_cancel]; exact φ.left_inv hz_src
      have hfz : f z ∈ ψX.source := by
        have h := hf_maps_src hz_ball; change f (Φ (φ z - φ z₀)) ∈ ψX.source at h; rwa [hΦz] at h
      simp only [Function.comp_apply, u, hΦz, ψX.left_inv hfz]
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ ((ψX.symm ∘ u) ∘ fun z => φ z - φ z₀) z₀ :=
      hψu.comp z₀ hφ_sub
    exact hcomp.congr_of_eventuallyEq hev.symm
  exact ⟨hf_sm0, node_gw_eq_at_center hx hnotreg hf_sm0 hu_eq0⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

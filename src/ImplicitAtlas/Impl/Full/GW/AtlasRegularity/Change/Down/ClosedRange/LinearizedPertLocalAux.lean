import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.FactoredLift
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

/-!
Local finite-dimensional smooth model `Φ(y, ξ, w)` for `pertComp` near a regular point
`y₀ ∈ closure (M.H.core ic)`.
-/

noncomputable section

set_option maxHeartbeats 1200000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.ChartEquivariance
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Partition
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.VertProj
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedPertLocalAux

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Local smooth finite-dimensional model `Φ` agreeing with `pertComp` near `s = 0`. -/
lemma exists_local_pertComp_model
    (M : Model a k p) (c : Coordinates M)
    {R_φ : Set M.U} {φ : M.U → Lifts a} (hext : ExtendsOn c R_φ φ)
    (i : ι) (e : (α i).E) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim)
    {R_i : Set M.U} {U_i : Set (ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r)}
    {w_i : M.U → ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r}
    {Ψ_i : a.domain.curve.C → ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r → (α i).C}
    (hRi_open : IsOpen R_i) (h0Ri : (0 : M.U) ∈ R_i) (hRi_sub : R_i ⊆ R_φ)
    (hUi_open : IsOpen U_i) (h0Ui : (0 : ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r) ∈ U_i)
    (hw0 : w_i 0 = 0) (hw_sm : ContDiffOn ℝ (1 : ℕ) w_i R_i)
    (hΨ0 : ∀ z, Ψ_i z 0 = a.φ i z) (hφ_eq : ∀ t ∈ R_i, φ t i = fun z => Ψ_i z (w_i t))
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r))
      𝓘(ℝ, DM.TotalModel g (n + (α i).r)) ∞
      (fun q : a.domain.curve.N × ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r =>
        Ψ_i (a.domain.curve.ν q.1) q.2)
      (Set.univ ×ˢ U_i))
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ closure (M.H.core ic))
    (hreg : a.φ i (a.domain.curve.ν ((M.H.coord ic).symm y₀)) ∈ (α i).family.regular) :
    let WCoord := ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r
    ∃ (ic' : Fin M.H.count) (r : ℝ) (W_ξ : Set (Fin M.H.dim → ℝ)) (W_w : Set WCoord)
      (Φ : PlaneCoord × (Fin M.H.dim → ℝ) × WCoord → ℝ),
      0 < r ∧ IsOpen W_ξ ∧ (0 : Fin M.H.dim → ℝ) ∈ W_ξ ∧ IsOpen W_w ∧ (0 : WCoord) ∈ W_w ∧
      ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Φ (ball y₀ r ×ˢ (W_ξ ×ˢ W_w)) ∧
      ball y₀ r ⊆ ((M.H.coord ic).symm.trans (M.H.coord ic')).source ∧
      MapsTo ((M.H.coord ic).symm.trans (M.H.coord ic')) (ball y₀ r) (M.H.core ic') ∧
      ContDiffOn ℝ ∞ ((M.H.coord ic).symm.trans (M.H.coord ic'))
        ((M.H.coord ic).symm.trans (M.H.coord ic')).source ∧
      ContDiffOn ℝ ∞ ((M.H.coord ic).symm.trans (M.H.coord ic')).symm
        ((M.H.coord ic).symm.trans (M.H.coord ic')).target ∧
      (∀ u : M.U, ∀ y ∈ ball y₀ r ∩ M.H.core ic,
        (fun s : ℝ => Φ (y, s • (fun j' => M.H.source (M.ξ u) ic' j'
            (((M.H.coord ic).symm.trans (M.H.coord ic')) y)), w_i (s • u))) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => pertComp c φ i e l_dir ic j_dim (s • u) y)) := by
  classical
  let P := (α i).family
  let ET := DM.TotalModel g (n + (α i).r)
  let WCoord := ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad.Coord (α i).r
  letI : IsManifold 𝓘(ℝ, ET) ∞ (α i).C := P.geom.total
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let z₀ : a.domain.curve.N := (M.H.coord ic).symm y₀
  let c₀ : (α i).C := a.φ i (a.domain.curve.ν z₀)
  let x₀ : X := a.u (a.domain.curve.ν z₀)
  have hy₀_tgt : y₀ ∈ (M.H.coord ic).target := (M.H.compact ic).2 hy₀
  have hz₀_src : z₀ ∈ (M.H.coord ic).source := (M.H.coord ic).map_target hy₀_tgt
  obtain ⟨ic', hz₀_src', hy₀'_core⟩ := M.H.covers z₀
  let e_ch : PartialHomeomorph PlaneCoord PlaneCoord := (M.H.coord ic).symm.trans (M.H.coord ic')
  have hy₀_ech : y₀ ∈ e_ch.source := ⟨hy₀_tgt, hz₀_src'⟩
  have hech_sm : ContDiffOn ℝ ∞ e_ch e_ch.source := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (M.H.smooth ic').comp ((M.H.inv ic).mono fun _ hy => hy.1) (fun _ hy => hy.2)
  have hech_symm_sm : ContDiffOn ℝ ∞ e_ch.symm e_ch.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (M.H.smooth ic).comp ((M.H.inv ic').mono fun _ hy => hy.1) (fun _ hy => hy.2)
  obtain ⟨U_c, hU_reg, hU_open, hc₀_Uc, g_ext, hg_cd, hg_eq⟩ := exists_smooth_lam_ext (α i) e hreg
  let eC := chartAt ET c₀
  let trivC := trivializationAt ET (TangentSpace 𝓘(ℝ, ET) : (α i).C → Type) c₀
  let trivX0 := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
  let trivIc := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center ic)
  let ψ_map : PlaneCoord × WCoord → (α i).C :=
    fun q => Ψ_i (a.domain.curve.ν ((M.H.coord ic).symm q.1)) q.2
  let ψ_chart : PlaneCoord × WCoord → ET := fun q => eC (ψ_map q)
  let tbC_fn : PlaneCoord × WCoord → TangentBundle 𝓘(ℝ, ET) (α i).C := fun q =>
    trivC.toPartialHomeomorph.symm (ψ_map q, fderiv ℝ ψ_chart q (planeDir l_dir, 0))
  let Arg := PlaneCoord × (Fin M.H.dim → ℝ) × WCoord
  let lp_fn : Arg → TangentBundle 𝓘(ℝ, V) X := fun q => Coords.liftPoint M ic' (e_ch q.1, q.2.1)
  let exp_fn : Arg → X := fun q => c.exp (lp_fn q).1 (lp_fn q).2
  let lam_fn : Arg → TangentBundle 𝓘(ℝ, V) X := fun q => g_ext (tbC_fn (q.1, q.2.2), exp_fn q)
  let w_fn : Arg → V := fun q => (trivX0 (lam_fn q)).2
  let trans_fn : Arg → TangentBundle 𝓘(ℝ, V) X := fun q =>
    ⟨(lp_fn q).1, c.transport (lp_fn q).1 (lp_fn q).2
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm ((chartAt V x₀) (exp_fn q)) (w_fn q))⟩
  let Φ : Arg → ℝ := fun q => M.H.frame (trivIc (trans_fn q)).2 j_dim
  let q₀ : Arg := (y₀, 0, 0)
  have hψ0_eq : ψ_map (y₀, 0) = c₀ := hΨ0 _
  have hψ_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × WCoord) 𝓘(ℝ, ET) ∞ ψ_map (y₀, 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord × WCoord) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, WCoord)) ∞
        (fun q : PlaneCoord × WCoord => ((M.H.coord ic).symm q.1, q.2)) (y₀, 0) :=
      (((M.H.inv ic).contMDiffAt ((M.H.coord ic).open_target.mem_nhds hy₀_tgt)).comp
        (y₀, 0) contDiffAt_fst.contMDiffAt).prod_mk contDiffAt_snd.contMDiffAt
    exact (hΨ_sm.contMDiffAt ((isOpen_univ.prod hUi_open).mem_nhds ⟨mem_univ _, h0Ui⟩)).comp
      (y₀, 0) h1
  have hψ_ch_at : ContDiffAt ℝ ∞ ψ_chart (y₀, 0) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have heC : ContMDiffAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ eC (ψ_map (y₀, 0)) := by
      rw [hψ0_eq]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, ET)) (n := ∞)).contMDiffAt
        (eC.open_source.mem_nhds (mem_chart_source ET c₀))
    exact heC.comp (y₀, 0) hψ_at
  have htbC_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × WCoord) 𝓘(ℝ, ET).tangent ∞
      tbC_fn (y₀, 0) := by
    have hfd : ContMDiffAt 𝓘(ℝ, PlaneCoord × WCoord) 𝓘(ℝ, ET) ∞
        (fun q => fderiv ℝ ψ_chart q (planeDir l_dir, 0)) (y₀, 0) :=
      ((hψ_ch_at.fderiv_right (by simp)).clm_apply contDiffAt_const).contMDiffAt
    have hmem : (ψ_map (y₀, 0), fderiv ℝ ψ_chart (y₀, 0) (planeDir l_dir, 0)) ∈ trivC.target := by
      rw [trivC.mem_target, hψ0_eq]; exact mem_chart_source ET c₀
    exact ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, ET)) (n := ∞) trivC).contMDiffAt
      (trivC.open_target.mem_nhds hmem)).comp (y₀, 0) (hψ_at.prod_mk hfd)
  have hlp0 : lp_fn q₀ = ⟨x₀, 0⟩ := by
    change Coords.liftPoint M ic' (M.H.coord ic' z₀, 0) = ⟨x₀, 0⟩
    rw [Coords.liftPoint_zero M ic' hy₀'_core]
    change (⟨a.u (a.domain.curve.ν ((M.H.coord ic').symm (M.H.coord ic' z₀))), 0⟩ :
      TangentBundle 𝓘(ℝ, V) X) = ⟨x₀, 0⟩
    rw [(M.H.coord ic').left_inv hz₀_src']
  have hexp0 : exp_fn q₀ = x₀ := by change c.exp (lp_fn q₀).1 (lp_fn q₀).2 = x₀; rw [hlp0]; exact c.based x₀
  have htbC0_proj : (tbC_fn (y₀, 0)).proj = c₀ := by
    have hmem : c₀ ∈ trivC.baseSet := mem_chart_source ET c₀
    change (trivC.toPartialHomeomorph.symm (ψ_map (y₀, 0), _)).proj = c₀
    rw [hψ0_eq, ← trivC.mk_symm hmem]
  have hΦ_at : ContDiffAt ℝ ∞ Φ q₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    have hlp_at : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, V).tangent ∞ lp_fn q₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) ∞
          (fun q : Arg => (e_ch q.1, q.2.1)) q₀ :=
        contMDiffAt_iff_contDiffAt.2
          (((hech_sm.contDiffAt (e_ch.open_source.mem_nhds hy₀_ech)).comp q₀ contDiffAt_fst).prod
            (contDiffAt_fst.comp q₀ contDiffAt_snd))
      exact ((Coords.contMDiffOn_liftPoint M ic').contMDiffAt
        (((M.H.isOpen ic').prod isOpen_univ).mem_nhds ⟨hy₀'_core, trivial⟩)).comp q₀ h1
    have hexp_at : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, V) ∞ exp_fn q₀ :=
      (by simpa [hlp0] using c.smooth x₀ :
        ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞ (fun t => c.exp t.1 t.2) (lp_fn q₀)).comp q₀ hlp_at
    have htb_q : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, ET).tangent ∞ (fun q : Arg => tbC_fn (q.1, q.2.2)) q₀ := by
      have hproj : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, PlaneCoord × WCoord) ∞ (fun q : Arg => (q.1, q.2.2)) q₀ :=
        contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.prod (contDiffAt_snd.comp q₀ contDiffAt_snd))
      exact ContMDiffAt.comp (g := tbC_fn) (f := fun q : Arg => (q.1, q.2.2)) q₀ htbC_at hproj
    have hlam_at : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, V).tangent ∞ lam_fn q₀ :=
      (hg_cd.contMDiffAt (((hU_open.preimage (FiberBundle.continuous_proj ET _)).prod
        isOpen_univ).mem_nhds ⟨by change (tbC_fn (y₀, 0)).proj ∈ U_c; rw [htbC0_proj]; exact hc₀_Uc,
          trivial⟩)).comp q₀ (htb_q.prod_mk hexp_at)
    have hlam0_proj : (lam_fn q₀).proj = x₀ := by
      have htb0 := tbC_fn_eq M i l_dir ic c₀ hUi_open hΨ_sm hy₀_tgt h0Ui
        (by rw [show Ψ_i (a.domain.curve.ν z₀) 0 = c₀ from hΨ0 _]; exact mem_chart_source ET c₀)
      have hv0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => Ψ_i (a.domain.curve.ν z') 0) z₀
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y₀ (planeDir l_dir)) ∈ P.vertical c₀ := by
        have hmov0 : movingIdentification (α i) a.domain (vary c 0) (fun z => Ψ_i z 0) := by
          have h := (hext.2 i).2 0 (hRi_sub h0Ri)
          rw [hφ_eq 0 h0Ri, hw0] at h; exact h
        have hv0' := movingIdentification_deriv_mem_vertical hmov0 z₀
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y₀ (planeDir l_dir))
        change _ ∈ P.vertical (Ψ_i (a.domain.curve.ν z₀) 0) at hv0'
        rwa [hΨ0 (a.domain.curve.ν z₀)] at hv0'
      change tbC_fn (y₀, 0) = ⟨ψ_map (y₀, 0), _⟩ at htb0
      change (g_ext (tbC_fn (y₀, 0), exp_fn q₀)).proj = x₀
      rw [htb0, hexp0, hψ0_eq, hg_eq c₀ hc₀_Uc _ hv0 x₀]
    have hw_at : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, V) ∞ w_fn q₀ :=
      contMDiff_snd.contMDiffAt.comp _
        (((Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) trivX0).contMDiffAt
          (trivX0.open_source.mem_nhds (trivX0.mem_source.2 (by rw [hlam0_proj]; exact mem_chart_source V x₀)))).comp
          q₀ hlam_at)
    have htr_at : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, V).tangent ∞ trans_fn q₀ := by
      have hst := c.smoothTransport x₀ (w_fn q₀)
      rw [← hlp0] at hst
      exact hst.comp q₀ (hlp_at.prod_mk hw_at)
    have htr0_src : trans_fn q₀ ∈ trivIc.source :=
      trivIc.mem_source.2 (by
        change (lp_fn q₀).1 ∈ (chartAt V (M.H.center ic)).source
        rw [hlp0]; exact M.H.fits ic y₀ hy₀)
    have htrIc_at : ContMDiffAt 𝓘(ℝ, Arg) 𝓘(ℝ, V) ∞ (fun q => (trivIc (trans_fn q)).2) q₀ :=
      contMDiff_snd.contMDiffAt.comp _
        (((Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) trivIc).contMDiffAt
          (trivIc.open_source.mem_nhds htr0_src)).comp q₀ htr_at)
    exact (((ContinuousLinearMap.proj (R := ℝ) j_dim).comp
      M.H.frame.toContinuousLinearMap).contDiff.contMDiff.contMDiffAt).comp q₀ htrIc_at
  obtain ⟨Ω₀, hΩ₀_nhds, hΦ_Ω₀⟩ := hΦ_at.contDiffOn (m := ((k + 1 : ℕ) : WithTop ℕ∞))
    (WithTop.coe_le_coe.2 le_top) (by simp)
  have hcond_nhds : ∀ᶠ q : Arg in 𝓝 q₀,
      q ∈ Ω₀ ∧ q.1 ∈ e_ch.source ∧ e_ch q.1 ∈ M.H.core ic' ∧
      q.2.2 ∈ U_i ∧ ψ_map (q.1, q.2.2) ∈ U_c ∩ eC.source ∧
      exp_fn q ∈ (chartAt V x₀).source := by
    have h_ech : ∀ᶠ q : Arg in 𝓝 q₀, q.1 ∈ e_ch.source :=
      continuous_fst.continuousAt.preimage_mem_nhds (e_ch.open_source.mem_nhds hy₀_ech)
    have h_ech_core : ∀ᶠ q : Arg in 𝓝 q₀, e_ch q.1 ∈ M.H.core ic' :=
      ((hech_sm.continuousOn.continuousAt (e_ch.open_source.mem_nhds hy₀_ech)).comp
        continuous_fst.continuousAt).preimage_mem_nhds ((M.H.isOpen ic').mem_nhds hy₀'_core)
    have h_Ui : ∀ᶠ q : Arg in 𝓝 q₀, q.2.2 ∈ U_i :=
      (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (hUi_open.mem_nhds h0Ui)
    have h_ψUc : ∀ᶠ q : Arg in 𝓝 q₀, ψ_map (q.1, q.2.2) ∈ U_c ∩ eC.source :=
      (ContinuousAt.comp (f := fun q : Arg => (q.1, q.2.2)) (g := ψ_map) hψ_at.continuousAt
        (continuous_fst.prod_mk (continuous_snd.comp continuous_snd)).continuousAt).preimage_mem_nhds
        ((hU_open.inter eC.open_source).mem_nhds
          ⟨by change ψ_map (y₀, 0) ∈ U_c; rw [hψ0_eq]; exact hc₀_Uc,
           by change ψ_map (y₀, 0) ∈ eC.source; rw [hψ0_eq]; exact mem_chart_source ET c₀⟩)
    have h_exp : ∀ᶠ q : Arg in 𝓝 q₀, exp_fn q ∈ (chartAt V x₀).source := by
      have hlp_c : ContinuousAt lp_fn q₀ :=
        ((Coords.contMDiffOn_liftPoint M ic').continuousOn.continuousAt
          (((M.H.isOpen ic').prod isOpen_univ).mem_nhds ⟨hy₀'_core, trivial⟩)).comp
          (((hech_sm.continuousOn.continuousAt (e_ch.open_source.mem_nhds hy₀_ech)).comp
            continuous_fst.continuousAt).prod (continuous_fst.comp continuous_snd).continuousAt)
      have hexp_c : ContinuousAt exp_fn q₀ :=
        (by simpa [hlp0] using (c.smooth x₀).continuousAt : ContinuousAt (fun t => c.exp t.1 t.2) (lp_fn q₀)).comp hlp_c
      exact hexp_c.preimage_mem_nhds ((chartAt V x₀).open_source.mem_nhds (by rw [hexp0]; exact mem_chart_source V x₀))
    exact Filter.Eventually.and hΩ₀_nhds (h_ech.and (h_ech_core.and (h_Ui.and (h_ψUc.and h_exp))))
  rw [nhds_prod_eq, nhds_prod_eq] at hcond_nhds
  obtain ⟨W_y0, hWy0_nhds, S₂, hS₂_nhds, hprod1⟩ := Filter.mem_prod_iff.1 hcond_nhds
  obtain ⟨W_ξ0, hWξ0_nhds, W_w0, hWw0_nhds, hprod2⟩ := Filter.mem_prod_iff.1 hS₂_nhds
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 hWy0_nhds
  obtain ⟨W_ξ, hWξ_sub, hWξ_open, h0Wξ⟩ := _root_.mem_nhds_iff.1 hWξ0_nhds
  obtain ⟨W_w, hWw_sub, hWw_open, h0Ww⟩ := _root_.mem_nhds_iff.1 hWw0_nhds
  refine ⟨ic', r, W_ξ, W_w, Φ, hr, hWξ_open, h0Wξ, hWw_open, h0Ww,
    hΦ_Ω₀.mono fun q hq => (hprod1 (mk_mem_prod (hr_sub hq.1) (hprod2 (mk_mem_prod (hWξ_sub hq.2.1) (hWw_sub hq.2.2))))).1,
    fun y hy => (hprod1 (mk_mem_prod (hr_sub hy) (hprod2 (mk_mem_prod (hWξ_sub h0Wξ) (hWw_sub h0Ww))))).2.1,
    fun y hy => (hprod1 (mk_mem_prod (hr_sub hy) (hprod2 (mk_mem_prod (hWξ_sub h0Wξ) (hWw_sub h0Ww))))).2.2.1,
    hech_sm, hech_symm_sm, fun u y hy => ?_⟩
  let ξ_u : Fin M.H.dim → ℝ := fun j' => M.H.source (M.ξ u) ic' j' (e_ch y)
  have hsmul_mem : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {S : Set E}, IsOpen S → (0 : E) ∈ S → ∀ v : E, ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s • v ∈ S := fun hS h0S v =>
    ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hS.mem_nhds h0S))
  have h_sw : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), w_i (s • u) ∈ W_w := by
    have hpre : IsOpen (R_i ∩ w_i ⁻¹' W_w) := hw_sm.continuousOn.isOpen_inter_preimage hRi_open hWw_open
    filter_upwards [hsmul_mem (E := M.U) hpre ⟨h0Ri, by simp [hw0, h0Ww]⟩ u] with s hs; exact hs.2
  filter_upwards [hsmul_mem (E := M.U) hRi_open h0Ri u,
    hsmul_mem (E := Fin M.H.dim → ℝ) hWξ_open h0Wξ ξ_u, h_sw] with s hsRi hsξ hsw
  have hq_all := hprod1 (mk_mem_prod (hr_sub hy.1) (hprod2 (mk_mem_prod (hWξ_sub hsξ) (hWw_sub hsw))))
  let z := (M.H.coord ic).symm y
  have hξ_s : s • ξ_u = fun j' => M.H.source (M.ξ (s • u)) ic' j' (e_ch y) := by
    funext j'; simp only [Pi.smul_apply, smul_eq_mul, ξ_u, Cover.source, _root_.map_smul]
    exact (Impl.components_smul M.H s (fun z' => M.ξ u (a.domain.curve.ν z')) ic' j' (e_ch y)).symm
  have hlp_s : lp_fn (y, s • ξ_u, w_i (s • u)) = ⟨a.u (a.domain.curve.ν z), M.ξ (s • u) (a.domain.curve.ν z)⟩ := by
    change Coords.liftPoint M ic' (e_ch y, s • ξ_u) = _; rw [hξ_s]
    exact Coords.liftPoint_eq M ic' (fun z' => M.ξ (s • u) (a.domain.curve.ν z')) hq_all.2.1.2 hq_all.2.2.1
  have hexp_s : exp_fn (y, s • ξ_u, w_i (s • u)) = vary c (s • u) (a.domain.curve.ν z) := by
    change c.exp (lp_fn _).1 (lp_fn _).2 = _; rw [hlp_s]; rfl
  have hφs : ∀ z', Ψ_i z' (w_i (s • u)) = φ (s • u) i z' := fun z' => (congrFun (hφ_eq (s • u) hsRi) z').symm
  have htb_s : tbC_fn (y, w_i (s • u)) = ⟨φ (s • u) i (a.domain.curve.ν z),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + (α i).r))
        (fun z' => φ (s • u) i (a.domain.curve.ν z')) z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))⟩ := by
    have h1 := tbC_fn_eq M i l_dir ic c₀ hUi_open hΨ_sm hq_all.2.1.1 hq_all.2.2.2.1 hq_all.2.2.2.2.1.2
    have hfun : (fun z' => Ψ_i (a.domain.curve.ν z') (w_i (s • u))) =
        (fun z' => φ (s • u) i (a.domain.curve.ν z')) := funext fun z' => hφs _
    change tbC_fn (y, w_i (s • u)) = ⟨Ψ_i (a.domain.curve.ν z) (w_i (s • u)), _⟩ at h1
    rw [hφs, hfun] at h1; exact h1
  have hmov_s := (hext.2 i).2 (s • u) (hRi_sub hsRi)
  have hv_vert := movingIdentification_deriv_mem_vertical hmov_s z
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))
  have hc_Uc : φ (s • u) i (a.domain.curve.ν z) ∈ U_c := by simpa [ψ_map, hφs] using hq_all.2.2.2.2.1.1
  have hlam_s : lam_fn (y, s • ξ_u, w_i (s • u)) = ⟨vary c (s • u) (a.domain.curve.ν z),
      (α i).pulledForm a.domain (vary c (s • u)) (φ (s • u) i) e z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))⟩ := by
    change g_ext (tbC_fn (y, w_i (s • u)), exp_fn _) = _; rw [htb_s, hexp_s]
    exact (hg_eq _ hc_Uc _ hv_vert _).trans (by rw [pulledForm_of_regular_of_moving hmov_s e z _ (hU_reg hc_Uc)])
  have hsrc0 : vary c (s • u) (a.domain.curve.ν z) ∈ (chartAt V x₀).source := by
    rw [← hexp_s]; exact hq_all.2.2.2.2.2
  have hw_rec : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm
        ((chartAt V x₀) (exp_fn (y, s • ξ_u, w_i (s • u)))) (w_fn (y, s • ξ_u, w_i (s • u))) =
      (α i).pulledForm a.domain (vary c (s • u)) (φ (s • u) i) e z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)) := by
    have hmd0 := ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      ((chartAt V x₀).open_source.mem_nhds hsrc0)
    have hmd0_s := ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      ((chartAt V x₀).open_target.mem_nhds ((chartAt V x₀).map_source hsrc0))
    have hinv0 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm
          ((chartAt V x₀) (vary c (s • u) (a.domain.curve.ν z)))).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary c (s • u) (a.domain.curve.ν z))) =
        ContinuousLinearMap.id ℝ _ := by
      have hc := mfderiv_comp (vary c (s • u) (a.domain.curve.ν z)) hmd0_s hmd0
      have hloc : ((chartAt V x₀).symm ∘ chartAt V x₀) =ᶠ[𝓝 _] id :=
        Filter.eventually_of_mem ((chartAt V x₀).open_source.mem_nhds hsrc0) fun x' hx' =>
          (chartAt V x₀).left_inv hx'
      rw [← hc, hloc.mfderiv_eq, mfderiv_id]
    have hw_tr : w_fn (y, s • ξ_u, w_i (s • u)) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀)
        (vary c (s • u) (a.domain.curve.ν z))
        ((α i).pulledForm a.domain (vary c (s • u)) (φ (s • u) i) e z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))) := by
      change (trivX0 (lam_fn _)).2 = _; rw [hlam_s]
      have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary c (s • u) (a.domain.curve.ν z)) =
          trivX0.continuousLinearMapAt ℝ (vary c (s • u) (a.domain.curve.ν z)) := by
        rw [mfderiv_chartAt_eq_tangentCoordChange hsrc0]
        exact (TangentBundle.trivializationAt_continuousLinearMapAt hsrc0).symm
      rw [hmf]
      exact (show trivX0.linearMapAt ℝ (vary c (s • u) (a.domain.curve.ν z)) _ = _ from
        congrFun (trivX0.coe_linearMapAt_of_mem (R := ℝ) hsrc0) _).symm
    rw [hexp_s, hw_tr]
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, V) _ →L[ℝ] TangentSpace 𝓘(ℝ, V) _ => L _) hinv0
  have hau_src : a.u (a.domain.curve.ν z) ∈ (chartAt V (M.H.center ic)).source :=
    M.H.fits ic y (subset_closure hy.2)
  have hmfIc : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) (a.u (a.domain.curve.ν z)) =
      trivIc.continuousLinearMapAt ℝ (a.u (a.domain.curve.ν z)) := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hau_src]
    exact (TangentBundle.trivializationAt_continuousLinearMapAt hau_src).symm
  change M.H.frame (trivIc (trans_fn _)).2 j_dim = _
  have htr_s : trans_fn (y, s • ξ_u, w_i (s • u)) = ⟨a.u (a.domain.curve.ν z),
      c.transport (a.u (a.domain.curve.ν z)) (M.ξ (s • u) (a.domain.curve.ν z))
        ((α i).pulledForm a.domain (vary c (s • u)) (φ (s • u) i) e z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)))⟩ := by
    change (⟨(lp_fn _).1, c.transport (lp_fn _).1 (lp_fn _).2 _⟩ : TangentBundle 𝓘(ℝ, V) X) = _
    rw [hw_rec, hlp_s]
  rw [htr_s]; unfold pertComp Cover.target Cover.components; dsimp only; rw [hmfIc]
  exact congrArg (fun v : V => M.H.frame v j_dim)
    (show trivIc.linearMapAt ℝ (a.u (a.domain.curve.ν z)) _ = _ from
      congrFun (trivIc.coe_linearMapAt_of_mem (R := ℝ) hau_src) _).symm

end LinearizedPertLocalAux

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

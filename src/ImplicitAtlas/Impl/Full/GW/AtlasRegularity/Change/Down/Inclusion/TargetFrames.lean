import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetPartition

/-!
Local smoothness of `J.ac.endo` and `a.domain.curve.surface.j` in chart coordinates.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

set_option maxHeartbeats 800000

open Set Filter Topology
open scoped Manifold ContDiff ENNReal Classical
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Local smoothness of `J.ac.endo` in a target chart `chartAt V c`. -/
theorem endo_local_contDiffAt {c x : X} (hx : x ∈ (chartAt V c).source) (w : V) :
    ContDiffAt ℝ ∞ (fun q : V =>
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c) ((chartAt V c).symm q)
        (J.ac.endo ((chartAt V c).symm q)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c).symm q w)))
      (chartAt V c x) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let F : TangentBundle 𝓘(ℝ, V) X → TangentBundle 𝓘(ℝ, V) X := fun v => ⟨v.1, J.ac.endo v.1 v.2⟩
  have hF : ContMDiff 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞ F := J.smooth
  let q₀ : V := chartAt V c x
  have hq₀ : q₀ ∈ (chartAt V c).target := (chartAt V c).map_source hx
  have hxx : x ∈ (chartAt V x).source := mem_chart_source V x
  let w' : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c).symm q₀ w
  let p : TangentBundle 𝓘(ℝ, V) X := ⟨x, w'⟩
  have hreflV : (↑(PartialHomeomorph.refl V) : V → V) = id := rfl
  let G : V × V → V := fun r =>
    ((extChartAt 𝓘(ℝ, V).tangent (F p)) (F ((extChartAt 𝓘(ℝ, V).tangent p).symm r))).2
  have hcd_x : ContDiffAt ℝ ∞ G (chartAt V x x, w') := by
    have h := (contMDiffAt_iff.mp (hF p)).2
    have heq_src : extChartAt 𝓘(ℝ, V).tangent p p = (chartAt V x x, w') := by
      refine Prod.ext rfl ?_
      change tangentCoordChange 𝓘(ℝ, V) x x x w' = w'
      have hev_id : ((chartAt V x) ∘ (chartAt V x).symm) =ᶠ[𝓝 (chartAt V x x)] id := by
        filter_upwards [(chartAt V x).open_target.mem_nhds ((chartAt V x).map_source hxx)] with q hq
        exact (chartAt V x).right_inv hq
      have hcc : tangentCoordChange 𝓘(ℝ, V) x x x w' =
          fderiv ℝ ((chartAt V x) ∘ (chartAt V x).symm) (chartAt V x x) w' := by
        simp only [tangentCoordChange, tangentBundleCore_coordChange, achart_def,
          PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
      rw [hcc, hev_id.fderiv_eq, fderiv_id]; rfl
    have hrange : range (𝓘(ℝ, V).tangent) = Set.univ := by
      ext ⟨a, b⟩
      exact ⟨fun _ => trivial, fun _ => ⟨(a, b), rfl⟩⟩
    rw [hrange, heq_src] at h
    exact contDiffAt_snd.comp (chartAt V x x, w') (h.contDiffAt Filter.univ_mem)
  let T_xc : V → V := (chartAt V x) ∘ (chartAt V c).symm
  let T_cx : V → V := (chartAt V c) ∘ (chartAt V x).symm
  have hT_xc : ContDiffAt ℝ ∞ T_xc q₀ := chartTrans_contDiffAt hx hxx
  have hT_cx : ContDiffAt ℝ ∞ T_cx (chartAt V x x) := chartTrans_contDiffAt hxx hx
  have hvec : ContDiffAt ℝ ∞ (fun q : V => fderiv ℝ T_xc q w) q₀ :=
    (hT_xc.fderiv_right le_rfl).clm_apply contDiffAt_const
  have hpair : ContDiffAt ℝ ∞ (fun q : V => (T_xc q, fderiv ℝ T_xc q w)) q₀ := hT_xc.prod hvec
  have hTxc0 : T_xc q₀ = chartAt V x x := by simp [T_xc, q₀, (chartAt V c).left_inv hx]
  have hpair_val : (T_xc q₀, fderiv ℝ T_xc q₀ w) = (chartAt V x x, w') := by
    refine Prod.ext hTxc0 ?_
    have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c).symm q₀ :=
      (contMDiffOn_chart_symm (n := ∞) (H := V) (x := c)).mdifferentiableOn
        (by exact_mod_cast le_top) q₀ hq₀ |>.mdifferentiableAt
        ((chartAt V c).open_target.mem_nhds hq₀)
    simp only [w', T_xc, mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt_coe,
      extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      chartAt_self_eq, PartialHomeomorph.refl_symm, hreflV,
      Function.comp_id, Function.id_comp, range_id, fderivWithin_univ, id_eq]
    simp only [q₀, (chartAt V c).left_inv hx]
    rfl
  have hmid : ContDiffAt ℝ ∞ (fun q : V => G (T_xc q, fderiv ℝ T_xc q w)) q₀ :=
    ContDiffAt.comp (g := G) q₀ (hpair_val ▸ hcd_x) hpair
  have houter : ContDiffAt ℝ ∞ (fun q : V => fderiv ℝ T_cx (T_xc q)) q₀ :=
    (hTxc0.symm ▸ hT_cx.fderiv_right le_rfl).comp q₀ hT_xc
  have hcd : ContDiffAt ℝ ∞ (fun q : V =>
      fderiv ℝ T_cx (T_xc q) (G (T_xc q, fderiv ℝ T_xc q w))) q₀ :=
    houter.clm_apply hmid
  refine hcd.congr_of_eventuallyEq ?_
  have hmem_x : {q : V | (chartAt V c).symm q ∈ (chartAt V x).source} ∈ 𝓝 q₀ :=
    ((chartAt V c).continuousOn_symm.continuousAt
      ((chartAt V c).open_target.mem_nhds hq₀)).preimage_mem_nhds
      ((chartAt V x).open_source.mem_nhds (by rwa [(chartAt V c).left_inv hx]))
  filter_upwards [(chartAt V c).open_target.mem_nhds hq₀, hmem_x] with q hq hqx
  set y := (chartAt V c).symm q
  have hyc : y ∈ (chartAt V c).source := (chartAt V c).map_target hq
  have hqx_tgt : T_xc q ∈ (chartAt V x).target := (chartAt V x).map_source hqx
  have hsymm_eq : (extChartAt 𝓘(ℝ, V).tangent p).symm (T_xc q, fderiv ℝ T_xc q w) =
      ⟨y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c).symm q w⟩ := by
    have hproj : ((extChartAt 𝓘(ℝ, V).tangent p).symm (T_xc q, fderiv ℝ T_xc q w)).1 = y := by
      change (chartAt V x).symm (chartAt V x y) = y
      exact (chartAt V x).left_inv hqx
    refine Bundle.TotalSpace.ext hproj ?_
    rw [heq_iff_eq]
    have htr : ((extChartAt 𝓘(ℝ, V).tangent p).symm (T_xc q, fderiv ℝ T_xc q w)).2 =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (T_xc q) (fderiv ℝ T_xc q w) := by
      change tangentCoordChange 𝓘(ℝ, V) x ((chartAt V x).symm (T_xc q))
          ((chartAt V x).symm (T_xc q)) (fderiv ℝ T_xc q w) = _
      have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (T_xc q) :=
        (contMDiffOn_chart_symm (n := ∞) (H := V) (x := x)).mdifferentiableOn
          (by exact_mod_cast le_top) _ hqx_tgt |>.mdifferentiableAt
          ((chartAt V x).open_target.mem_nhds hqx_tgt)
      simp only [tangentCoordChange, tangentBundleCore_coordChange, achart_def,
        PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm, mfderiv, hmd, ↓reduceIte,
        writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, chartAt_self_eq, PartialHomeomorph.refl_symm, hreflV,
        (chartAt V x).right_inv hqx_tgt, Function.comp_id, Function.id_comp, range_id,
        fderivWithin_univ, id_eq]
      rfl
    rw [htr]
    have hmd_xs : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (T_xc q) :=
      (contMDiffOn_chart_symm (n := ∞) (H := V) (x := x)).mdifferentiableOn
        (by exact_mod_cast le_top) _ hqx_tgt |>.mdifferentiableAt
        ((chartAt V x).open_target.mem_nhds hqx_tgt)
    have hmd_T : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) T_xc q := by
      simpa only [y, (chartAt V c).right_inv hq] using
        (contMDiffAt_iff_contDiffAt.mpr (chartTrans_contDiffAt hyc hqx)).mdifferentiableAt
          (by exact_mod_cast le_top)
    have hcomp := mfderiv_comp q hmd_xs hmd_T
    have hev : ((chartAt V x).symm ∘ T_xc) =ᶠ[𝓝 q] (chartAt V c).symm := by
      filter_upwards [(chartAt V c).open_target.mem_nhds hq,
        ((chartAt V c).continuousOn_symm.continuousAt
          ((chartAt V c).open_target.mem_nhds hq)).preimage_mem_nhds
          ((chartAt V x).open_source.mem_nhds hqx)] with q' _ hq'x
      exact (chartAt V x).left_inv hq'x
    have hm := hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))
    rw [mfderiv_eq_fderiv] at hcomp
    exact congrArg (fun L => L w) (hcomp.symm.trans hm)
  have happ : ∀ u : TangentSpace 𝓘(ℝ, V) y,
      ((extChartAt 𝓘(ℝ, V).tangent (F p)) ⟨y, u⟩).2 =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) y u := by
    intro u
    change tangentCoordChange 𝓘(ℝ, V) y x y u = _
    have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) y :=
      (contMDiffOn_chart (n := ∞) (H := V) (x := x)).mdifferentiableOn
        (by exact_mod_cast le_top) y hqx |>.mdifferentiableAt
        ((chartAt V x).open_source.mem_nhds hqx)
    simp only [tangentCoordChange, tangentBundleCore_coordChange, achart_def,
      PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm, mfderiv, hmd, ↓reduceIte,
      writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, chartAt_self_eq, PartialHomeomorph.refl_symm, hreflV,
      Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
    rfl
  dsimp only [G]
  rw [hsymm_eq, show F ⟨y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c).symm q w⟩ =
      ⟨y, J.ac.endo y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c).symm q w)⟩ from rfl, happ]
  exact mfderiv_chartAt_eq_fderiv_trans hqx hyc _

/-- Local smoothness of `a.domain.curve.surface.j` in a surface chart `H.coord i`. -/
theorem j_local_contDiffAt {a : ThickenedMap J β α} (H : Cover a) (i : Fin H.count)
    {y : PlaneCoord} (hy : y ∈ (H.coord i).target) (l l' : Fin 2) :
    ContDiffAt ℝ ∞ (fun y' : PlaneCoord =>
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) ((H.coord i).symm y')
        (a.domain.curve.surface.j ((H.coord i).symm y')
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y' (planeDir l))) : PlaneCoord) l') y := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℂ, ℂ) ω a.domain.curve.N := a.domain.curve.surface.analytic
  set z₀ := (H.coord i).symm y
  have hz₀ : z₀ ∈ (chartAt ℂ z₀).source := mem_chart_source ℂ z₀
  have hreflC : (↑(PartialHomeomorph.refl ℂ) : ℂ → ℂ) = id := rfl
  let ψ₁ : PlaneCoord → ℂ := fun y' => chartAt ℂ z₀ ((H.coord i).symm y')
  let ψ₂ : ℂ → PlaneCoord := fun w => H.coord i ((chartAt ℂ z₀).symm w)
  have hψ₁_cd : ContDiffAt ℝ ∞ ψ₁ y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
      (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ z₀) z₀ :=
      (contMDiffOn_chart (n := ∞) (H := ℂ) (x := z₀)).contMDiffAt
        ((chartAt ℂ z₀).open_source.mem_nhds hz₀)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
  have hψ₂_cd : ContDiffAt ℝ ∞ ψ₂ (ψ₁ y) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ z₀).symm (chartAt ℂ z₀ z₀) :=
      (contMDiffOn_chart_symm (n := ∞) (H := ℂ) (x := z₀)).contMDiffAt
        ((chartAt ℂ z₀).open_target.mem_nhds ((chartAt ℂ z₀).map_source hz₀))
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord i)
        ((chartAt ℂ z₀).symm (chartAt ℂ z₀ z₀)) := by
      rw [(chartAt ℂ z₀).left_inv hz₀]
      exact (H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds ((H.coord i).map_target hy))
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (ψ₁ y) h1)
  have hcd : ContDiffAt ℝ ∞
      (fun y' => (fderiv ℝ ψ₂ (ψ₁ y') (Complex.I * fderiv ℝ ψ₁ y' (planeDir l))) l') y := by
    have hA : ContDiffAt ℝ ∞ (fun y' => fderiv ℝ ψ₂ (ψ₁ y')) y :=
      (hψ₂_cd.fderiv_right le_rfl).comp y hψ₁_cd
    have hB : ContDiffAt ℝ ∞ (fun y' => Complex.I * fderiv ℝ ψ₁ y' (planeDir l)) y :=
      contDiffAt_const.mul ((hψ₁_cd.fderiv_right le_rfl).clm_apply contDiffAt_const)
    exact (EuclideanSpace.proj l').contDiff.contDiffAt.comp y (hA.clm_apply hB)
  refine hcd.congr_of_eventuallyEq ?_
  have hmem : {y' | (H.coord i).symm y' ∈ (chartAt ℂ z₀).source} ∈ 𝓝 y :=
    ((H.coord i).continuousOn_symm.continuousAt
      ((H.coord i).open_target.mem_nhds hy)).preimage_mem_nhds
      ((chartAt ℂ z₀).open_source.mem_nhds hz₀)
  filter_upwards [(H.coord i).open_target.mem_nhds hy, hmem] with y' hy' hz'
  set z := (H.coord i).symm y'
  have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y' :=
    (H.inv i).mdifferentiableOn (by exact_mod_cast le_top) y' hy' |>.mdifferentiableAt
      ((H.coord i).open_target.mem_nhds hy')
  have hmd_coord : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
    (H.smooth i).mdifferentiableOn (by exact_mod_cast le_top) z
      ((H.coord i).map_target hy') |>.mdifferentiableAt
      ((H.coord i).open_source.mem_nhds ((H.coord i).map_target hy'))
  have hmd_c : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z :=
    (contMDiffOn_chart (n := ∞) (H := ℂ) (x := z₀)).mdifferentiableOn
      (by exact_mod_cast le_top) z hz' |>.mdifferentiableAt
      ((chartAt ℂ z₀).open_source.mem_nhds hz')
  have hmd_cs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm (chartAt ℂ z₀ z) :=
    (contMDiffOn_chart_symm (n := ∞) (H := ℂ) (x := z₀)).mdifferentiableOn
      (by exact_mod_cast le_top) _ ((chartAt ℂ z₀).map_source hz') |>.mdifferentiableAt
      ((chartAt ℂ z₀).open_target.mem_nhds ((chartAt ℂ z₀).map_source hz'))
  let Lc : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z
  let Lcs : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm (chartAt ℂ z₀ z)
  have h1 : fderiv ℝ ψ₁ y' (planeDir l) =
      Lc (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y' (planeDir l)) := by
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun L => L (planeDir l)) (mfderiv_comp y' hmd_c hmd_inv)
  have h2 : ∀ v : ℂ, fderiv ℝ ψ₂ (ψ₁ y') v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z (Lcs v) := by
    intro v
    have hleft : (chartAt ℂ z₀).symm (ψ₁ y') = z := (chartAt ℂ z₀).left_inv hz'
    have hval : fderiv ℝ ψ₂ (ψ₁ y') v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) ((chartAt ℂ z₀).symm (ψ₁ y')) (Lcs v) := by
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun L => L v) (mfderiv_comp (ψ₁ y') (hleft.symm ▸ hmd_coord) hmd_cs)
    rw [hval]
    have hcast : ∀ (w₁ w₂ : a.domain.curve.N) (_ : w₁ = w₂) (u : ℂ),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) w₁ u =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) w₂ u := by
      rintro _ _ rfl _; rfl
    exact hcast _ _ hleft _
  have hhol : DifferentiableAt ℂ ((chartAt ℂ z₀) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
    have ha1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ z).symm (chartAt ℂ z z) :=
      (contMDiffOn_chart_symm (n := ω) (I := 𝓘(ℂ, ℂ)) (x := z)).contMDiffAt
        ((chartAt ℂ z).open_target.mem_nhds
          ((chartAt ℂ z).map_source (mem_chart_source ℂ z)))
    have ha2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ z₀)
        ((chartAt ℂ z).symm (chartAt ℂ z z)) := by
      rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
      exact (contMDiffOn_chart (n := ω) (I := 𝓘(ℂ, ℂ)) (x := z₀)).contMDiffAt
        ((chartAt ℂ z₀).open_source.mem_nhds hz')
    exact (contMDiffAt_iff_contDiffAt.mp (ha2.comp _ ha1)).differentiableAt
      (by exact_mod_cast le_top)
  have hcomm : ∀ v : ℂ, Lc (Complex.I * v) = Complex.I * Lc v := by
    intro v
    have heq : Lc = fderiv ℝ ((chartAt ℂ z₀) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
      simp only [Lc, mfderiv, hmd_c, ↓reduceIte, writtenInExtChartAt, extChartAt_coe,
        extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        chartAt_self_eq, hreflC, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
    rw [heq, (hhol.hasFDerivAt.restrictScalars ℝ).fderiv]
    change (fderiv ℂ ((chartAt ℂ z₀) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)) (Complex.I • v) =
      Complex.I • (fderiv ℂ ((chartAt ℂ z₀) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)) v
    exact map_smul _ Complex.I v
  have hcancel : ∀ v : ℂ, Lcs (Lc v) = v := by
    intro v
    have hcomp := mfderiv_comp z hmd_cs hmd_c
    have hid : ((chartAt ℂ z₀).symm ∘ (chartAt ℂ z₀)) =ᶠ[𝓝 z] id := by
      filter_upwards [(chartAt ℂ z₀).open_source.mem_nhds hz'] with u hu
      exact (chartAt ℂ z₀).left_inv hu
    have hm := hid.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_id] at hm
    exact congrArg (fun L => L v) (hcomp.symm.trans hm)
  let u : ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y' (planeDir l)
  show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z (Complex.I * u) : PlaneCoord) l' =
    (fderiv ℝ ψ₂ (ψ₁ y') (Complex.I * fderiv ℝ ψ₁ y' (planeDir l))) l'
  rw [h1, ← hcomm u, h2, hcancel]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end

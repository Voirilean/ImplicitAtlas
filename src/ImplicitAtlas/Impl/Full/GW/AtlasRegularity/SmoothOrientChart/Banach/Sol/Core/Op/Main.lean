import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreOpStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Main

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachSolStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Main

private lemma banachExtends_mono {g k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : CurvePatch g k} {B₁ B₂ : Set E} (hsub : B₁ ⊆ B₂)
    {b : E → P.B} {U G : E × P.T → X} {N : Set (E × P.T)}
    (h : BanachExtends (V := V) P B₂ b U G N) :
    BanachExtends (V := V) P B₁ b U G N :=
  ⟨h.1, h.2.1, fun q hqN hqB hproj => h.2.2 q hqN (hsub hqB) hproj⟩

private def assembleOperator {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom)
    (tuple : SmoothBanachOpTuple setup triv geom pde) :
    SmoothBanachOperator setup triv := by
  let hB_sub : tuple.B ⊆ geom.B_geom := tuple.B_sub.trans pde.B_pde_sub
  let F : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) →
      setup.M.Y × (Fin setup.S.stab.ℓ → Fin 2 → ℝ) :=
    fun w => (pde.F_pde w, geom.F_inc w)
  have hDiff1 : DifferentiableAt ℝ pde.F_pde 0 :=
    (pde.contDiffOn_F_pde.differentiableOn (by simp)).differentiableAt
      (pde.isOpen_B_pde.mem_nhds pde.zero_mem_B_pde)
  have hDiff2 : DifferentiableAt ℝ geom.F_inc 0 :=
    (geom.contDiffOn_F_inc.differentiableOn (by simp)).differentiableAt
      (geom.isOpen_B_geom.mem_nhds geom.zero_mem_B_geom)
  have hF_deriv : fderiv ℝ F 0 = (fderiv ℝ pde.F_pde 0).prod (fderiv ℝ geom.F_inc 0) :=
    (hDiff1.hasFDerivAt.prod hDiff2.hasFDerivAt).fderiv
  exact
    { B := tuple.B
      isOpen_B := tuple.isOpen_B
      zero_mem_B := tuple.zero_mem_B
      F := F
      F_zero := Prod.ext pde.F_pde_zero geom.F_inc_zero
      contDiffOn_F :=
        (pde.contDiffOn_F_pde.mono tuple.B_sub).prod (geom.contDiffOn_F_inc.mono hB_sub)
      F_vert_pde := fun u e => by
        rw [hF_deriv]
        exact pde.F_pde_vert u e
      F_vert_inc_indep := fun u e => by
        rw [hF_deriv]
        exact geom.F_inc_vert_indep u e
      F_vert_inc_ker := fun u => by
        rw [hF_deriv]
        exact geom.F_inc_vert_ker u
      F_vert_inc_surj := by
        simpa [hF_deriv] using geom.F_inc_vert_surj
      b := geom.b
      κ := geom.κ
      U := geom.U
      contMDiffOn_b := geom.contMDiffOn_b.mono hB_sub
      contDiffOn_κ := fun φ => (geom.contDiffOn_κ φ).mono hB_sub
      smooth_zero := geom.smooth_zero
      mark_zero := geom.mark_zero
      extends_on := fun w hw q hq => by
        rcases geom.extends_on w (hB_sub hw) q hq with ⟨N, G, hmem, hExt⟩
        exact ⟨N, G, hmem, banachExtends_mono hB_sub hExt⟩
      deriv_inj_zero := fun δ _ hb hκ hG =>
        geom.deriv_inj_zero_geom δ hb hκ (fun q hq N G hmem hExt =>
          hG q hq N G hmem (banachExtends_mono hB_sub hExt))
      toTuple := tuple.toTuple
      toTuple_zero := tuple.toTuple_zero
      toTuple_base := tuple.toTuple_base
      toTuple_param := tuple.toTuple_param
      toTuple_map := tuple.toTuple_map
      toTuple_moduli_iff := tuple.toTuple_moduli_iff
      toTuple_continuousOn := tuple.toTuple_continuousOn
      toTuple_injOn := tuple.toTuple_injOn }

theorem proved : SmoothBanachCoreOp := by
  intro V X i1 i2 i3 i4 W atlas J β D g n hD hatlas Idx i5 data hco hinc hgl c hc τ htop hT2 A
  dsimp only [ImplicitAtlas.Full.GW.SmoothOrient.AtRegular]
  intro h1 h2 h3 x hx setup triv
  rcases @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom.Main.proved
      V X i1 i2 i3 i4 W atlas J β D g n hD hatlas Idx i5 data hco hinc hgl c hc τ htop hT2
      A h1 h2 h3 x hx setup triv with ⟨geom⟩
  rcases @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.Main.proved
      V X i1 i2 i3 i4 W atlas J β D g n hD hatlas Idx i5 data hco hinc hgl c hc τ htop hT2
      A h1 h2 h3 x hx setup triv geom with ⟨pde⟩
  rcases @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Main.proved
      V X i1 i2 i3 i4 W atlas J β D g n hD hatlas Idx i5 data hco hinc hgl c hc τ htop hT2
      A h1 h2 h3 x hx setup triv geom pde with ⟨tuple⟩
  exact ⟨assembleOperator geom pde tuple⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Main
end

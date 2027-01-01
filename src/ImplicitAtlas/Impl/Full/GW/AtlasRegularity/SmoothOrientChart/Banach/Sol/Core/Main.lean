import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.Main

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_CORE 归约证明

将三张平铺子卡（`TRIV` / `OP` / `NHDS`）组装为 `SmoothBanachCoreExists`。
-/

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
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Main

theorem proved : SmoothBanachCoreExists := by
  intro E X _ _ _ _ W atlas J β D g n hD hHol Idx _ data
  intro hChart hInc hGluing c hc τ hTop hT2 A
  dsimp only [ImplicitAtlas.Full.GW.SmoothOrient.AtRegular]
  intro hOpen hLoc hEucl x hx
  letI := τ A
  obtain ⟨a, ha_class, S, hS_asm, hS_reg, hS_comp⟩ := (hLoc x.val x.property).1
  obtain ⟨a', ha'_class, ha'_smooth⟩ := id hx
  have ha_smooth : a.val.domain.curve.nodes = ∅ := by
    have hab : a.classOf = a'.classOf := ha_class.trans ha'_class.symm
    obtain ⟨e⟩ := Quotient.exact (s := thickenedSetoid J β (FinFam data A)) hab
    ext pt
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hpt
    have hpt' : e.hom.hom pt ∈ a'.val.domain.curve.nodes := (e.hom.mem_nodes_iff pt).mpr hpt
    rw [ha'_smooth] at hpt'
    exact hpt'
  have hhol_P : CurvePatchHolomorphic S.P := by
    obtain ⟨xP, hxP⟩ := S.fromAtlas
    rw [hxP]
    exact hHol g (n + S.stab.ℓ) S.stab.range_ok xP
  obtain ⟨k, p, M, ch, hMoving, hSurj⟩ := id hS_reg
  have hvert_surj : Function.Surjective (fun v : {w : M.U × M.E // ∀ i,
      M.ξ w.1 (S.stab.y i) ∈ S.stab.D.tangent (a.val.u (S.stab.y i))} =>
        fderiv ℝ ch.F ch.center v.val) := by
    intro y
    obtain ⟨v, hv⟩ := hSurj (y, 0)
    exact ⟨v, congrArg Prod.fst hv⟩
  let setup : SmoothSliceSetup x :=
    { τ := τ A
      τ_sub := rfl
      locus_nhds := hOpen.mem_nhds x.property
      a := a
      a_class := ha_class
      a_smooth := ha_smooth
      S := S
      S_assembled := hS_asm
      S_regular := hS_reg
      S_comp := hS_comp
      hol_P := hhol_P
      k := k
      p := p
      M := M
      ch := ch
      moving := hMoving
      vert_surj := hvert_surj }
  obtain ⟨triv⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx setup
  obtain ⟨op⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx setup triv
  have hNhds :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx setup triv op
  exact ⟨{
    τ := setup.τ
    τ_sub := setup.τ_sub
    locus_nhds := setup.locus_nhds
    a := setup.a
    a_class := setup.a_class
    a_smooth := setup.a_smooth
    S := setup.S
    S_assembled := setup.S_assembled
    S_regular := setup.S_regular
    S_comp := setup.S_comp
    hol_P := setup.hol_P
    k := setup.k
    p := setup.p
    M := setup.M
    ch := setup.ch
    moving := setup.moving
    vert_surj := setup.vert_surj
    B := op.B
    isOpen_B := op.isOpen_B
    zero_mem_B := op.zero_mem_B
    F := op.F
    F_zero := op.F_zero
    contDiffOn_F := op.contDiffOn_F
    F_vert_pde := op.F_vert_pde
    F_vert_inc_indep := op.F_vert_inc_indep
    F_vert_inc_ker := op.F_vert_inc_ker
    F_vert_inc_surj := op.F_vert_inc_surj
    b := op.b
    κ := op.κ
    U := op.U
    contMDiffOn_b := op.contMDiffOn_b
    contDiffOn_κ := op.contDiffOn_κ
    smooth_zero := op.smooth_zero
    mark_zero := op.mark_zero
    extends_on := op.extends_on
    deriv_inj_zero := op.deriv_inj_zero
    toTuple := op.toTuple
    toTuple_zero := op.toTuple_zero
    toTuple_base := op.toTuple_base
    toTuple_param := op.toTuple_param
    toTuple_map := op.toTuple_map
    toTuple_moduli_iff := op.toTuple_moduli_iff
    toTuple_continuousOn := op.toTuple_continuousOn
    toTuple_injOn := op.toTuple_injOn
    toTuple_nhds := hNhds }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Main
end

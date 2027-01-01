import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.OpPdeCore

/-!
# Entry Point for `XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_CORE_OP_PDE`

Proves `SmoothBanachCoreOpPde` by constructing `SmoothBanachOpPde setup triv geom`
from `buildOpPdeData setup triv geom triv.smooth_π_N`.
-/

noncomputable section
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.Main

theorem proved : SmoothBanachCoreOpPde := by
  unfold SmoothBanachCoreOpPde Statement SmoothBanachCoreOpPdeAt AtRegular
  dsimp only
  intros
  rename_i setup triv geom
  obtain ⟨d⟩ := buildOpPdeData setup triv geom triv.smooth_π_N
  exact ⟨{
    B_pde := d.B_pde
    isOpen_B_pde := d.isOpen_B_pde
    zero_mem_B_pde := d.zero_mem_B_pde
    B_pde_sub := d.B_pde_sub
    N_pts := d.N_pts
    isOpen_N_pts := d.isOpen_N_pts
    center_mem_N_pts := d.center_mem_N_pts
    F_pde := d.F_pde
    F_pde_zero := d.F_pde_zero
    contDiffOn_F_pde := d.contDiffOn_F_pde
    F_pde_vert := d.F_pde_vert
    F_pde_eq_zero_iff := d.F_pde_eq_zero_iff
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.Main
end

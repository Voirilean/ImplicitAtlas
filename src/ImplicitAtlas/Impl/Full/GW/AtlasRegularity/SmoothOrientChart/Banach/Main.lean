import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Dim.Main

noncomputable section

open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Main

theorem proved : BanachSliceExists := by
  unfold BanachSliceExists Statement BanachSliceExistsAt AtRegular
  intro E X _ _ _ _ M atlas J β D g n hDM hHol Idx _ data
    hObl hInc hGlue c hChern τ hτ hT2 A
  dsimp only
  intro hOpenR hLocal hLocEuc x hxSmooth
  have hPre := Sol.Main.proved M atlas J β D g n hDM hHol Idx data
    hObl hInc hGlue c hChern τ hτ hT2 A hOpenR hLocal hLocEuc x hxSmooth
  rcases hPre with ⟨s⟩
  have hDim := Dim.Main.proved M atlas J β D g n hDM hHol Idx data
    hObl hInc hGlue c hChern τ hτ hT2 A hOpenR hLocal hLocEuc x hxSmooth s
  exact ⟨{
    E := s.E
    H := s.H
    B := s.B
    isOpen_B := s.isOpen_B
    zero_mem_B := s.zero_mem_B
    F := s.F
    F_zero := s.F_zero
    contDiffOn_F := s.contDiffOn_F
    surj_fderiv := s.surj_fderiv
    finDim_ker := s.finDim_ker
    finrank_ker := hDim
    ℓ := s.ℓ
    P := s.P
    Div := s.Div
    hol_P := s.hol_P
    b := s.b
    κ := s.κ
    U := s.U
    contMDiffOn_b := s.contMDiffOn_b
    contDiffOn_κ := s.contDiffOn_κ
    readout := s.readout
    readout_zero := s.readout_zero
    continuousOn_readout := s.continuousOn_readout
    injOn_readout := s.injOn_readout
    rep_of_zero := s.rep_of_zero
    smooth_zero := s.smooth_zero
    mark_zero := s.mark_zero
    extends_on := s.extends_on
    deriv_inj_zero := s.deriv_inj_zero
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Main

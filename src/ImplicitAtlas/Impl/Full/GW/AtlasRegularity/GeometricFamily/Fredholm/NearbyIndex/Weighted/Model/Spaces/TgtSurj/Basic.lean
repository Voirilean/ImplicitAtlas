import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.EndReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Shared.Basic

/-!
# Target Surjectivity modulo Zero Norm for the Concrete Weighted Model

Assembles the core continuous representatives (`Rep`), periodic end representatives (`EndRep`),
collar compatibility (`Collar`), reconstructed admissible `(0,1)`-form section (`Form`),
core/finite-neck regularity (`CoreReg`), and bubble-end weighted regularity (`EndReg`) into
`fromInterior` (`Fibres.Spaces.Target.Assemble.Basic`) to prove `tgtSurj` for the concrete
weighted cylindrical model.
-/

noncomputable section
open scoped Classical Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.Basic

set_option maxHeartbeats 2000000

theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := modelWeightedAtlasData hg hp
        ∀ t ∈ tgtSections A.dummyData g.D.k g.D.δ (1 / 2),
          ∃ η : (w.f p).H, tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (t - A.tgtMap w η) = 0 := by
  intro I _ g w hg hw
  obtain ⟨ha, hcov⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Shared.Basic.proved
  filter_upwards [hw.2.2.2.2.2, hcov I g hg] with p hwp hcovp hp A t ht
  obtain ⟨coreRep, hcore_cont, hcore_ae⟩ := exists_coreRep hg hp ht
  have hcore_compat : ∀ c d y, y ∈ A.dummyData.puncturedCore c →
      (A.S.chart c).symm y ∈ (A.S.chart d).source →
      A.S.chart d ((A.S.chart c).symm y) ∈ A.dummyData.puncturedCore d →
      coreRep d (A.S.chart d ((A.S.chart c).symm y)) =
        (A.tgt.trans c d ((A.S.chart c).symm y)).mulVec (coreRep c y) :=
    fun c d y h1 h2 h3 => coreRep_overlap_eq hg hp ht hcore_cont hcore_ae c d h1 h2 h3
  obtain ⟨endRep, hend_cont, hend_per, hend_ae⟩ := exists_endRep hg hp ht
  have hcollar : ∀ e y, y ∈ (A.dummyData.endData e).collar →
      coreRep (A.dummyData.endData e).chartIdx ((A.dummyData.endData e).change y) =
        ((A.dummyData.endData e).tgtFrame y).mulVec (endRep e y) :=
    fun e y hy => collar_compat_pointwise hg hp ht hcore_cont hcore_ae hend_cont hend_ae e hy
  let sec := reconstructedSec hg hp coreRep endRep
  have henergy : ∀ a : Patch g, ∃ r : ℝ, energy g p a sec r := by
    rintro (i | ⟨j, b⟩)
    · exact energy_coreDisk hg hp ht hcore_cont hcore_ae hcore_compat
        hend_cont hend_per hend_ae hcollar i
    · by_cases h0 : p.1 j = 0
      · exact energy_bubbleEnd hg hp ht hcore_cont hcore_ae hcore_compat
          hend_cont hend_per hend_ae hcollar j h0 b
      · exact energy_finiteNeck hg hp ht hcore_cont hcore_ae hcore_compat
          hend_cont hend_per hend_ae hcollar j h0 b
  choose r hr using henergy
  have htsq : g.TargetSq p (asForm g p sec) (∑ a, r a) :=
    fromInterior g p hg hp ha hcovp.2.2 sec (∑ a, r a)
      ⟨reconstructedSec_admiss hg hp coreRep endRep, r, hr, rfl⟩
  obtain ⟨η, hη⟩ := (hwp.1.2.1 (asForm g p sec)).mpr ⟨∑ a, r a, htsq⟩
  refine ⟨η, tgtNorm_sub_eq_zero_of_ae_eq A.dummyData g.D.k g.D.δ (1 / 2)
    (isOpen_puncturedCore hg hp) ?_ ?_⟩
  · intro a
    filter_upwards [hcore_ae a, ae_restrict_mem (isOpen_puncturedCore hg hp a).measurableSet] with y hy hy_mem
    rw [hy]
    change coreRep a y = A.tgtTriv a ((A.S.chart a).symm y)
      (w.form p η ((A.S.chart a).symm y) (A.tgtVec a ((A.S.chart a).symm y)))
    rw [hη]
    exact (reconstructedSec_core_readout hg hp hcore_compat a hy_mem).symm
  · intro e
    filter_upwards [hend_ae e,
      ae_restrict_mem (A.dummyData.endData e).region.isOpen_strip.measurableSet] with y hy hy_mem
    rw [hy]
    change endRep e y = g.anchored p e.1.1 e.1.2 y
      (w.form p η (g.c.cyl p e.1.1 e.1.2 y) (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)))
    rw [hη]
    exact (reconstructedSec_end_readout hg hp hcore_compat hend_per hcollar e hy_mem).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.Basic

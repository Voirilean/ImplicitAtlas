import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Constraint
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Energy
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic

/-!
# Assembly of `WeightedCodimData` for `modelWeightedAtlasData`

Packages `exists_codimConstraint` and `exists_frozen_of_ker` into
`WeightedCodimData w (modelWeightedAtlasData hg hp)` for every parameter `p ∈ g.D.Ω` near `0`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
  (LocalChanges)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Basic

set_option synthInstance.maxHeartbeats 100000

def modelWeightedCodimData {I : Context} {g : G I} {w : W g} {p : g.D.P}
    (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p)
    (h0 : (0 : (w.f p).X) ∈ w.dom p) (hc : LocalChanges g p) :
    WeightedCodimData w (modelWeightedAtlasData hg hp) := by
  classical
  haveI : FiniteDimensional ℝ I.V := I.M.symp.finite
  haveI : Module.Finite ℝ ({j : Fin g.D.N // p.1 j = 0} → I.R) := Module.Finite.pi
  haveI : Module.Finite ℝ (Fin g.D.S.stab.ℓ → I.V) := Module.Finite.pi
  haveI : Module.Finite ℝ (Fin I.r → I.V) := Module.Finite.pi
  haveI : Module.Finite ℝ ((Fin g.D.S.stab.ℓ → I.V) × (Fin I.r → I.V)) := Module.Finite.prod
  haveI : Module.Finite ℝ (CodimSpace g p) := Module.Finite.prod
  have hL := exists_codimConstraint (w := w) hg hp hsp heq h0
  let L := hL.choose
  have hspec := hL.choose_spec
  exact
    { codimSpace := CodimSpace g p
      codimNorm := inferInstance
      codimModule := inferInstance
      codimFinite := inferInstance
      codimConstraint := L
      codim_bound := hspec.1
      codim_ker := fun s hs =>
        ⟨fun hLs => by
          obtain ⟨hnode, htip, hpt⟩ := hspec.2.1 s hs hLs
          exact exists_frozen_of_ker hg hp hsp hc hs hnode htip hpt,
         fun ⟨ξ, hzero⟩ => hspec.2.2 s hs ξ hzero⟩ }

theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        Nonempty (WeightedCodimData w (modelWeightedAtlasData hg hp)) := by
  intro I _ g w hg hw
  have hcov :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic.proved I g hg
  obtain ⟨_, r, _, hr, hemb⟩ := hw.2.2.2.2.1
  filter_upwards [hcov, hemb, hw.2.2.2.2.2] with p hcp hemp hwp hp
  have h0 : (0 : (w.f p).X) ∈ w.dom p := (hemp 0).1 (by simp [hr.le])
  exact ⟨modelWeightedCodimData hg hp hwp.1 hwp.2.1 h0 hcp.2.2⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Basic

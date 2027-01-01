import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Basic
import ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.SitesBuild

/-!
# Conditional Assembly of `AtlasFamily.Fredholm`

Assembles `ImplicitAtlas.Full.GW.AtlasFamily.Fredholm` from the three remaining
child conclusions (`NearbyIndex`, `CentralSurjective`, `Stabilization`) together
with the already-merged `UniqueContinuation` and `CentralKernel` implementations.
-/

noncomputable section

open scoped Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open Filter

namespace ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.Main

theorem proved :
    NearbyIndex →
    CentralSurjective →
    Stabilization →
    AtlasFamily.Fredholm := by
  intro hIdx hSurj hStab I g w hg hw
  have hCK := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.Basic.proved
    I g w hg hw
  have hIdxP := hIdx I g w hg hw
  have hIdx0 := hIdxP.self_of_nhds
  have hSurj0 := hSurj I g w hg hw
  have hStab0 := hStab I g w hg hw
  have hSurjD0 : Function.Surjective (w.f 0).D := fun η => by
    obtain ⟨ξ, hξ⟩ := hSurj0 (η, 0)
    exact ⟨ξ, congrArg Prod.fst hξ⟩
  obtain ⟨σ, hσGood, C_L, hC_L, hLnhds⟩ :=
    SitesBuild.exists_good_sites hg hw hCK.2 hIdx0.1 hSurj0
  refine ⟨σ, hσGood, ⟨hCK.1, hSurj0, hIdxP, hStab0⟩, ?_⟩
  haveI hfinK : FiniteDimensional ℝ w.K :=
    ((fredholmCondition_iff_isFredholmOperator (w.f 0).D).mpr hIdx0.1).2.1
  have hidx_K0 : operatorIndex (w.f 0).D = (Module.finrank ℝ w.K : ℤ) :=
    EvalFamily.operatorIndex_eq_finrank_ker_of_surjective (w.f 0).D hSurjD0
  refine ⟨hfinK, hSurjD0, ?_, ?_, ?_, rfl, ?_⟩
  · -- `∀ κ : w.K, σ.L 0 κ.val = κ`
    intro κ
    have h0 := hσGood.2.2.self_of_nhds
    change σ.L 0 κ.val = κ
    rw [h0.2 κ.val]
    exact hσGood.1 (Set.mem_univ κ)
  · -- Uniform bound, pregluing compatibility, and nearby kernel dimension stability
    refine ⟨C_L, hC_L, ?_⟩
    filter_upwards [hLnhds, hIdxP] with p hp hfp
    refine ⟨hp.1, hp.2, ?_⟩
    intro hsurjp
    haveI hfinKp : FiniteDimensional ℝ (BasedDirections (w.f p).F) :=
      ((fredholmCondition_iff_isFredholmOperator (w.f p).D).mpr hfp.1).2.1
    refine ⟨hfinKp, ?_⟩
    have hidx_Kp : operatorIndex (w.f p).D =
        (Module.finrank ℝ (BasedDirections (w.f p).F) : ℤ) :=
      EvalFamily.operatorIndex_eq_finrank_ker_of_surjective (w.f p).D hsurjp
    have heq : (Module.finrank ℝ (BasedDirections (w.f p).F) : ℤ) =
        (Module.finrank ℝ w.K : ℤ) := by
      rw [← hidx_Kp, ← hidx_K0, hfp.2, hIdx0.2]
    exact Int.ofNat.inj heq
  · -- Surjective linear projection `w.K →ₗ[ℝ] I.Z`
    let l : w.K →ₗ[ℝ] I.Z :=
      (EvalFamily.qLin g).comp ((w.coeff 0).toLinearMap.comp (BasedDirections (w.f 0).F).subtype)
    refine ⟨l, rfl, fun z => ?_⟩
    obtain ⟨ξ, hξ⟩ := hSurj0 (0, z)
    have hDξ : ξ ∈ BasedDirections (w.f 0).F := congrArg Prod.fst hξ
    exact ⟨⟨ξ, hDξ⟩, congrArg Prod.snd hξ⟩
  · -- Real index dimension formula
    exact EvalFamily.dim_formula hg hIdx0.2 hSurjD0

end ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.Main

import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages
import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreNhdsIndex
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.KerBound
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.LinearDim
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.Domain
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.StableRange

/-!
# Reduction of `SmoothBanachCoreNhds` to `SmoothVerticalKerLowerBound`

Combines:
1. `KerBound`: surjectivity of `fderiv ℝ op.F 0`, finite-dimensionality of its kernel, and the
   upper bound `finrank (ker (fderiv ℝ op.F 0)) ≤ m.toNat`;
2. `NhdsIndex.Main.proved` (`SmoothVerticalKerLowerBound`): Riemann–Roch kernel lower bound for a
   high-order `(k₀, 2)` vertical chart on the smooth domain;
3. `LinearDim`: injective kernel transfer from `(k₀, 2)` down to `(setup.k, setup.p)` and the
   exact-sequence dimension inequality with `BaseModel g (n + ℓ)` and incidence constraints, giving
   `m.toNat ≤ finrank (ker (fderiv ℝ op.F 0))`;
4. `Domain.toTuple_nhds_of_dim_eq`: Banach IFT + Brouwer invariance of domain to obtain
   `toTuple_nhds`.
-/

noncomputable section

open scoped Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.Main

theorem proved : SmoothBanachCoreNhds := by
  intro V X _ _ _ _ W atlas J β D g n hD hhol Idx _ data
  intro hCharts _ _ c hc τ _ _ A
  dsimp only
  intro hOpen hLocal hLoc x _ setup triv op h₀ W_nhds hW_nhds
  letI := τ A
  let d : ℕ := Module.finrank ℝ (Coeff (FinFam data A))
  let m : ℤ := virtualDimension g n (Module.finrank ℝ V) c + (d : ℤ)
  have hm_nonneg : 0 ≤ m := (hLocal x.val x.prop).2
  have hsurj : Function.Surjective (fderiv ℝ op.F 0) :=
    KerBound.surj_fderiv_op op
  have hfin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ op.F 0)) :=
    KerBound.finDim_ker_op hLoc op hsurj
  have hupper : Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) ≤ m.toNat :=
    KerBound.finrank_ker_le_op hLoc op hsurj hfin
  obtain ⟨hfin_ch, hvert⟩ := LinearDim.finrank_ker_vert_le op hfin
  have hCons : Construction data β :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic.proved
      W atlas J β D g n hD hhol Idx data
  have ha_loc : setup.a.classOf ∈ locus J β (FinFam data A) := by
    rw [setup.a_class]
    exact x.prop
  obtain ⟨k₀, hk₀, M₀, f₀, hlow⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.Main.proved
      W atlas J β D g n hD hhol Idx data hCharts c hc A setup.a ha_loc setup.a_smooth setup.k
  have hdown : Module.finrank ℝ (LinearMap.ker (fderiv ℝ f₀.F f₀.center)) ≤
      Module.finrank ℝ (LinearMap.ker (fderiv ℝ setup.ch.F setup.ch.center)) :=
    LinearDim.ker_down_finrank_le hD hhol data hCons A setup.a hk₀ setup.M M₀ setup.ch f₀ hfin_ch
  have hstab : stableRange g (n + setup.S.stab.ℓ) :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.stableRange_of_isStable
      (setup.S.P.obj setup.S.s).val (setup.S.P.obj setup.S.s).prop
  have hbm : (Module.finrank ℝ (BaseModel g (n + setup.S.stab.ℓ)) : ℤ) =
      6 * (g : ℤ) - 6 + 2 * ((n + setup.S.stab.ℓ : ℕ) : ℤ) :=
    LinearDim.finrank_baseModel_int hstab
  have hm_le : m ≤ (Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) : ℤ) := by
    have hvertZ :
        (Module.finrank ℝ (BaseModel g (n + setup.S.stab.ℓ)) : ℤ) +
          (Module.finrank ℝ (LinearMap.ker (fderiv ℝ setup.ch.F setup.ch.center)) : ℤ) ≤
          (Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) : ℤ) +
            2 * (setup.S.stab.ℓ : ℤ) := by
      exact_mod_cast hvert
    have hdownZ :
        (Module.finrank ℝ (LinearMap.ker (fderiv ℝ f₀.F f₀.center)) : ℤ) ≤
          (Module.finrank ℝ (LinearMap.ker (fderiv ℝ setup.ch.F setup.ch.center)) : ℤ) := by
      exact_mod_cast hdown
    have hvd : m = (1 - (g : ℤ)) * (Module.finrank ℝ V : ℤ) + 2 * c +
        6 * (g : ℤ) - 6 + 2 * (n : ℤ) + (d : ℤ) := by
      simp only [m, virtualDimension]
      ring
    push_cast at hbm
    linarith
  have hlower : m.toNat ≤ Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) := by
    omega
  have hrank : Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) = m.toNat :=
    le_antisymm hupper hlower
  exact Domain.toTuple_nhds_of_dim_eq hLoc op hsurj hfin hrank h₀ W_nhds hW_nhds

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.Main
end

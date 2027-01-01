import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.EquivariantGlue
import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.EquivariantSign
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition.Main

/-!
# Full Assembly of `AtlasOrientGeomStatement` Parameterized by `RebaseFormula`

Combines:
1. `SmoothOrientTransition.Main.proved` (merged `ChartTransition`),
2. `EquivariantSign.exists_equivariant_chart_sign` (Steps 1 & 3, using `AlignStage`, `Naturality`,
   `Constancy`, `smoothAt_act`, and `RebaseFormula`),
3. `EquivariantGlue.equivariant_glue_base` & `CoeffOrient.exists_coeff_equivariant_orient`
   (Step 4, explicit signed local relative homology gluing and linear degree formula),
to prove `RebaseFormula → AtlasOrientGeomStatement`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SmoothOrient

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

/-- Full proof of `AtlasOrientGeomStatement` given `RebaseFormula`
(instantiated in `Main.lean` by merged `XT3_GW_REG_SMOOTH_ORIENT_SIGN_REBASE`). -/
theorem proved_of_rebase (hRebase : RebaseFormula) : AtlasOrientGeomStatement := by
  intro hChart hEqLoc V _ _ X _ _ W atlas J β D g n hD hHol Idx _ data hCO hInc hGlue
  intro c hc1 τ hτ hT2 I
  letI := τ I
  letI := paramTopology (FinFam data I)
  intro d m R hOpen hLoc hEuc
  have hA := hChart W atlas J β D g n hD hHol Idx data hCO hInc hGlue c hc1 τ hτ hT2 I
    hOpen hLoc hEuc
  have hB := AtlasRegularity.SmoothOrientTransition.Main.proved W atlas J β D g n hD hHol
    Idx data hCO hInc hGlue c hc1 τ hτ hT2 I hOpen hLoc hEuc
  have hL := hEqLoc W atlas J β D g n hD hHol Idx data hCO hInc hGlue c hc1 τ hτ hT2 I
    hOpen hLoc hEuc hB
  obtain ⟨σ, hσ, hσc, hσ_act⟩ := exists_equivariant_chart_sign hRebase (hCO I) hB hL
  haveI : @T2Space _ (τ I) := hT2 I
  haveI : Small.{0} (ThickenedMapSpace J β (FinFam data I)) :=
    AtlasRegularity.SmoothOrientAssemble.Main.small_thickened
  haveI : Small.{0} ↥(Vertical.locus J β (FinFam data I)) := inferInstance
  obtain ⟨Y, tY, h, f_ℤ, hcont_ℤ, hequiv_ℤ⟩ :=
    equivariant_glue_base (Vertical.smoothPart J β (FinFam data I))
      (fun e z => SmoothOrient.SmoothAt e z) hA (fun _ _ hz => hz.1) hB σ hσ hσc
  obtain ⟨g₀, hg₀⟩ := exists_coeff_equivariant_orient (FinFam data I)
  refine ⟨Y, tY, h, fun x => g₀.symm.trans (f_ℤ x), ?_, ?_⟩
  · intro x v
    obtain ⟨U, hU, hxU, hUS, z, hz, hrep⟩ := hcont_ℤ x (g₀.symm v)
    exact ⟨U, hU, hxU, hUS, z, hz, hrep⟩
  · intro γ T hT ρ hρ x hx' hmapsY hmapsE v
    letI := tY
    let T_R := actHomeo hτ I γ
    have hTR : ∀ y : Y, h.symm (T y) = T_R (h.symm y) := fun y => Subtype.ext (hT y)
    have h1 := hequiv_ℤ T_R
      (detSign (LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap))
      (fun _ _ hz => smoothAt_act γ T_R (actHomeo_val hτ I γ) hz)
      (fun e z hz => hσ_act γ T_R (actHomeo_val hτ I γ) e z hz)
      T hTR x hx' hmapsY (g₀.symm v)
    have h2 := hg₀ γ ρ hρ hmapsE (g₀.symm v)
    rw [g₀.apply_symm_apply] at h2
    change AN.SingHom.relMap T hmapsY m.toNat (f_ℤ x (g₀.symm v)) =
      f_ℤ ⟨T x.val, hx'⟩ (g₀.symm (AN.SingHom.relMap ρ hmapsE d v))
    rw [h1, h2, g₀.symm_apply_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end

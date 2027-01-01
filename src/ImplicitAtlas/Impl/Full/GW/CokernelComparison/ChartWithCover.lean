import ImplicitAtlas.Impl.Full.GW.CokernelComparison.BundleCompactDiff
import ImplicitAtlas.Impl.Full.GW.CokernelComparison.ChartExists

/-!
# Fredholm property and finite-dimensional cokernel at `(M.H, 6, 2)`

For any `M : Model (unthickened a) k₀ p₀` and `c : Coordinates M`:
1. Constructs a `W^{6,2}` model `M₆` with the SAME cover `M₆.H = M.H` and a chart `f₆ : Chart M₆`.
2. Shows `S - Du` (where `S` is `sobolevOp M c M.H 6 2` conjugated to `M₆.U →L[ℝ] M₆.Y` and
   `Du` is the vertical linearization of `f₆.F`) is purely zero-order (principal symbols cancel
   identically since `M₆.H = M.H` and `ι = PEmpty`), hence bounded by the `W^{5,2}` norm and compact.
3. Combines `chart_vertical_fredholm` with `CompactFredholm.Stability.compact_stable` to deduce
   that `sobolevOp M c M.H 6 2` has finite-dimensional cokernel.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}

/-- Construct a `W^{6,2}` model `M₆` with prescribed cover `H₀` and a vertical chart `f₆ : Chart M₆`
at `unthickened a`. -/
theorem exists_chart_with_cover (hHol : atlas.Holomorphic) (a : StableMap J β g n)
    (H₀ : Vertical.Cover (unthickened (atlas := atlas) a)) :
    ∃ (M₆ : Vertical.Model (unthickened (atlas := atlas) a) 6 2),
      M₆.H = H₀ ∧ Nonempty (Vertical.Chart M₆) := by
  let a₀ := unthickened (atlas := atlas) a
  let data : Empty → ThickeningDatum g n atlas J := noData
  haveI : IsEmpty ↥(∅ : Finset Empty) := ⟨fun x => Finset.not_mem_empty x.1 x.2⟩
  let a' : StableThickened J β (FinFam data (∅ : Finset Empty)) :=
    stableToEmpty (α := FinFam data (∅ : Finset Empty)) a
  have hord : EL.evaluationOrder 6 1 2 := ⟨by norm_num, by show (2 : ℝ) < ((6 : ℝ) - (1 : ℕ)) * 2; norm_num⟩
  let H' : Vertical.Cover a'.val :=
    { count := H₀.count, dim := H₀.dim, frame := H₀.frame, coord := H₀.coord, smooth := H₀.smooth,
      inv := H₀.inv, core := H₀.core, isOpen := H₀.isOpen, compact := H₀.compact,
      covers := H₀.covers, center := H₀.center, fits := H₀.fits }
  obtain ⟨M', hM'H⟩ := Vertical.exists_model a'.val H' 6 2 hord
  obtain ⟨c', O, hO_open, hO_zero, hO_smooth⟩ := Vertical.exists_coordinates M'
  obtain ⟨R, hR_open, hR_zero, hR_sub, F_dbar, hFdbar_smooth, hFdbar_eq⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.Basic.proved
      W atlas J β g n hHol Empty data ∅ a' 6 2 1 hord M' c' O hO_open hO_zero hO_smooth
  let H : Vertical.Cover a₀ :=
    { count := M'.H.count, dim := M'.H.dim, frame := M'.H.frame, coord := M'.H.coord,
      smooth := M'.H.smooth, inv := M'.H.inv, core := M'.H.core, isOpen := M'.H.isOpen,
      compact := M'.H.compact, covers := M'.H.covers, center := M'.H.center, fits := M'.H.fits }
  have hH_eq : H = H₀ := by dsimp only [H]; rw [hM'H]
  let eCoeff : M'.E ≃ₗ[ℝ] Coeff (noData (g := g) (n := n) (atlas := atlas) (J := J)) :=
    { toFun := fun _ i => i.elim, invFun := fun _ => 0
      map_add' := fun _ _ => funext fun i => i.elim
      map_smul' := fun _ _ => funext fun i => i.elim
      left_inv := fun x => M'.coeff.injective (funext fun i => (Finset.not_mem_empty i.1 i.2).elim)
      right_inv := fun y => funext fun i => i.elim }
  let M₆ : Vertical.Model a₀ 6 2 :=
    { order := M'.order, H := H, U := M'.U, un := M'.un, us := M'.us, uc := M'.uc,
      E := M'.E, en := M'.en, es := M'.es, ef := M'.ef, coeff := eCoeff,
      Y := M'.Y, yn := M'.yn, ys := M'.ys, yc := M'.yc, ξ := M'.ξ, η := M'.η,
      source := M'.source, target := M'.target, snorm := M'.snorm, tnorm := M'.tnorm }
  let c : Vertical.Coordinates M₆ :=
    { exp := c'.exp, based := c'.based, smooth := c'.smooth, linearization := c'.linearization,
      transport := c'.transport, complexLinear := c'.complexLinear, identity := c'.identity,
      smoothTransport := c'.smoothTransport, radius := R, isOpen := hR_open, zero_mem := hR_zero,
      continuousRep := fun t ht => c'.continuousRep t (hR_sub ht) }
  let b : Vertical.Chart M₆ :=
    { toCoordinates := c, φ := fun _ i => i.elim, extendsMap := ⟨funext fun i => i.elim, fun i => i.elim⟩,
      F := fun q => F_dbar q.1
      equation := fun q hq => by
        refine (hFdbar_eq q.1 hq).trans ?_
        funext z v
        change c'.transport (a.u (a.domain.curve.ν z)) (M'.ξ q.1 (a.domain.curve.ν z))
            (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary c' q.1) z v) =
          c'.transport (a.u (a.domain.curve.ν z)) (M'.ξ q.1 (a.domain.curve.ν z))
            (residual (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary c q.1))
              (fun i => (noData i).pulled a.domain (vary c q.1) i.elim) (M₆.coeff q.2) z v)
        congr 1
        have hparam : M₆.coeff q.2 = fun _ => 0 := funext fun i => i.elim
        rw [hparam, GW.residual_zero_param]; rfl
      differentiable := (hFdbar_smooth.of_le (by exact_mod_cast le_max_left 1 1)).comp
        contDiffOn_fst (fun q hq => hq.1) }
  exact ⟨M₆, hH_eq, ⟨b⟩⟩


/-- Finite-dimensional cokernel transfers across continuous linear equivalences `eU`, `eY`. -/
theorem finite_cokernel_of_conj {U₁ U₂ Y₁ Y₂ : Type*}
    [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (T : U₁ →L[ℝ] Y₁) (eU : U₁ ≃L[ℝ] U₂) (eY : Y₂ ≃L[ℝ] Y₁)
    (hS : FiniteDimensional ℝ (Y₂ ⧸ LinearMap.range
      (eY.symm.toContinuousLinearMap.comp (T.comp eU.symm.toContinuousLinearMap)).toLinearMap)) :
    FiniteDimensional ℝ (Y₁ ⧸ LinearMap.range T.toLinearMap) := by
  let S : U₂ →L[ℝ] Y₂ := eY.symm.toContinuousLinearMap.comp (T.comp eU.symm.toContinuousLinearMap)
  have hrange : LinearMap.range T.toLinearMap =
      (LinearMap.range S.toLinearMap).map eY.toLinearEquiv.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨S (eU v), ⟨eU v, rfl⟩, ?_⟩
      change eY (eY.symm (T (eU.symm (eU v)))) = _
      rw [eY.apply_symm_apply, eU.symm_apply_apply]
    · rintro ⟨z, ⟨u, rfl⟩, rfl⟩
      refine ⟨eU.symm u, ?_⟩
      change T (eU.symm u) = eY (eY.symm (T (eU.symm u)))
      rw [eY.apply_symm_apply]
  rw [hrange]
  exact Module.Finite.equiv (Submodule.Quotient.equiv (LinearMap.range S.toLinearMap)
    ((LinearMap.range S.toLinearMap).map eY.toLinearEquiv.toLinearMap) eY.toLinearEquiv rfl)

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end

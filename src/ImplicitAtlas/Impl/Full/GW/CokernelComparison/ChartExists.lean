import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Impl.Full.GW.VerticalCover.Main
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.Basic

/-!
# Existence of a vertical chart at an unthickened stable map

Proves the first conjunct of `CokernelComparison (unthickened a)`: for any stable map `a` and
holomorphic thickening atlas, there exist `(k₀, p₀)`, a `Vertical.Model`, and a `Vertical.Chart`.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W}
  {β : H₂ X} {g n : ℕ}

/-- First conjunct of `CokernelComparison`: a vertical model and chart exist at `unthickened a`. -/
theorem exists_chart_unthickened (hHol : atlas.Holomorphic) (a : StableMap J β g n) :
    ∃ (k₀ : ℕ) (p₀ : ℝ) (M : Vertical.Model (unthickened (atlas := atlas) a) k₀ p₀),
      Nonempty (Vertical.Chart M) := by
  let a₀ : ThickenedMap J β (noData (g := g) (n := n) (atlas := atlas) (J := J)) :=
    unthickened (atlas := atlas) a
  let data : Empty → ThickeningDatum g n atlas J := noData
  haveI : IsEmpty ↥(∅ : Finset Empty) := ⟨fun x => Finset.not_mem_empty x.1 x.2⟩
  let a' : StableThickened J β (FinFam data (∅ : Finset Empty)) :=
    stableToEmpty (α := FinFam data (∅ : Finset Empty)) a
  have hord : EL.evaluationOrder 6 1 2 := by
    refine ⟨by norm_num, ?_⟩
    show (2 : ℝ) < ((6 : ℝ) - (1 : ℕ)) * 2
    norm_num
  obtain ⟨H', -, -⟩ := Vertical.exists_cover a'.val
  obtain ⟨M', -⟩ := Vertical.exists_model a'.val H' 6 2 hord
  obtain ⟨c', O, hO_open, hO_zero, hO_smooth⟩ := Vertical.exists_coordinates M'
  obtain ⟨R, hR_open, hR_zero, hR_sub, F_dbar, hFdbar_smooth, hFdbar_eq⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.Basic.proved
      W atlas J β g n hHol Empty data ∅ a' 6 2 1 hord M' c' O hO_open hO_zero hO_smooth
  let H : Vertical.Cover a₀ :=
    { count := M'.H.count
      dim := M'.H.dim
      frame := M'.H.frame
      coord := M'.H.coord
      smooth := M'.H.smooth
      inv := M'.H.inv
      core := M'.H.core
      isOpen := M'.H.isOpen
      compact := M'.H.compact
      covers := M'.H.covers
      center := M'.H.center
      fits := M'.H.fits }
  let eCoeff : M'.E ≃ₗ[ℝ] Coeff (noData (g := g) (n := n) (atlas := atlas) (J := J)) :=
    { toFun := fun _ i => i.elim
      invFun := fun _ => 0
      map_add' := fun _ _ => funext fun i => i.elim
      map_smul' := fun _ _ => funext fun i => i.elim
      left_inv := fun x => M'.coeff.injective (funext fun i => (Finset.not_mem_empty i.1 i.2).elim)
      right_inv := fun y => funext fun i => i.elim }
  let M : Vertical.Model a₀ 6 2 :=
    { order := M'.order
      H := H
      U := M'.U
      un := M'.un
      us := M'.us
      uc := M'.uc
      E := M'.E
      en := M'.en
      es := M'.es
      ef := M'.ef
      coeff := eCoeff
      Y := M'.Y
      yn := M'.yn
      ys := M'.ys
      yc := M'.yc
      ξ := M'.ξ
      η := M'.η
      source := M'.source
      target := M'.target
      snorm := M'.snorm
      tnorm := M'.tnorm }
  let c : Vertical.Coordinates M :=
    { exp := c'.exp
      based := c'.based
      smooth := c'.smooth
      linearization := c'.linearization
      transport := c'.transport
      complexLinear := c'.complexLinear
      identity := c'.identity
      smoothTransport := c'.smoothTransport
      radius := R
      isOpen := hR_open
      zero_mem := hR_zero
      continuousRep := fun t ht => c'.continuousRep t (hR_sub ht) }
  let b : Vertical.Chart M :=
    { toCoordinates := c
      φ := fun _ i => i.elim
      extendsMap := ⟨funext fun i => i.elim, fun i => i.elim⟩
      F := fun q => F_dbar q.1
      equation := fun q hq => by
        have heq := hFdbar_eq q.1 hq
        refine heq.trans ?_
        funext z v
        change c'.transport (a.u (a.domain.curve.ν z)) (M'.ξ q.1 (a.domain.curve.ν z))
            (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary c' q.1) z v) =
          c'.transport (a.u (a.domain.curve.ν z)) (M'.ξ q.1 (a.domain.curve.ν z))
            (residual (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary c q.1))
              (fun i => (noData i).pulled a.domain (vary c q.1) i.elim) (M.coeff q.2) z v)
        congr 1
        have hparam : M.coeff q.2 = fun _ => 0 := funext fun i => i.elim
        rw [hparam, GW.residual_zero_param]
        rfl
      differentiable :=
        (hFdbar_smooth.of_le (by exact_mod_cast le_max_left 1 1)).comp
          contDiffOn_fst (fun q hq => hq.1) }
  exact ⟨6, 2, M, ⟨b⟩⟩

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end

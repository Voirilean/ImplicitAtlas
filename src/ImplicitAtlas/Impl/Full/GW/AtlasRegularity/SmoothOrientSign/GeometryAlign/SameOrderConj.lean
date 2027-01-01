import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ExactSeqAlign
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.PullChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivCLE
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivSameOrder
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.DerivCompatSameOrder
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.SplittingShear

/-!
# Same-order Banach equivalences and linearization conjugation on isomorphic thickened maps
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.PullChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivCLE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivSameOrder
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.DerivCompatSameOrder

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.SameOrderConj

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

def sourceEquiv {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M₁ M₂ : Model a k p) :
    letI := M₁.un; letI := M₁.us; letI := M₂.un; letI := M₂.us
    M₁.U ≃L[ℝ] M₂.U :=
  sourceEquivOfRange M₁ M₂ (source_mem_range M₁ M₂) (source_mem_range M₂ M₁)

lemma sourceEquiv_ξ {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M₁ M₂ : Model a k p) (u : M₁.U) :
    M₂.ξ (sourceEquiv M₁ M₂ u) = M₁.ξ u :=
  sourceEquivOfRange_ξ M₁ M₂ (source_mem_range M₁ M₂) (source_mem_range M₂ M₁) u

def targetEquiv {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M₁ M₂ : Model a k p) :
    letI := M₁.yn; letI := M₁.ys; letI := M₂.yn; letI := M₂.ys
    M₁.Y ≃L[ℝ] M₂.Y :=
  targetEquivOfRange M₁ M₂ (target_mem_range M₁ M₂) (target_mem_range M₂ M₁)

lemma targetEquiv_η {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M₁ M₂ : Model a k p) (y : M₁.Y) :
    M₂.η (targetEquiv M₁ M₂ y) = M₁.η y :=
  targetEquivOfRange_η M₁ M₂ (target_mem_range M₁ M₂) (target_mem_range M₂ M₁) y

theorem fderiv_conj_iso
    (hCO : ChartObligations J β α) {a b : StableThickened J β α}
    (e : ThickenedMap.Iso a.val b.val) {k : ℕ}
    (M₁ : Model a.val k 2) (M₂ : Model b.val k 2)
    (f₁ : Chart M₁) (f₂ : Chart M₂)
    (u : M₁.U) (c₁ : M₁.E) (c₂ : M₂.E) (hce : M₁.coeff c₁ = M₂.coeff c₂) :
    letI := M₁.un; letI := M₁.us; letI := M₁.yn; letI := M₁.ys
    letI := M₂.un; letI := M₂.us; letI := M₂.yn; letI := M₂.ys
    targetEquiv M₁ (pullModel e M₂) (fderiv ℝ f₁.F f₁.center (u, c₁)) =
      fderiv ℝ f₂.F f₂.center (sourceEquiv M₁ (pullModel e M₂) u, c₂) := by
  letI := M₁.un; letI := M₁.us; letI := M₁.yn; letI := M₁.ys
  letI := M₂.un; letI := M₂.us; letI := M₂.yn; letI := M₂.ys
  let M₂' := pullModel e M₂
  let f₂' := pullChart e f₂
  apply η_injective M₂'
  rw [targetEquiv_η M₁ M₂']
  have hcompat := fderiv_eta_eq_of_chartObligations hCO a M₁ M₂' f₁ f₂'
    u c₁ (sourceEquiv M₁ M₂' u) c₂ (sourceEquiv_ξ M₁ M₂' u).symm hce
  rw [pullChart_center e f₂] at hcompat
  exact hcompat

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.SameOrderConj

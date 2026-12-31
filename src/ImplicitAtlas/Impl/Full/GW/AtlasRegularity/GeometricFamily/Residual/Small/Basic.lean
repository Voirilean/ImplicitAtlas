import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.Linearity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.NeckBound

/-!
# Pardon B.6.2 · Preglued Kernel Vector Smallness (`Basic`)

Assembles `PregluedSmallBound` from:
- `pregluedSmall_of_pointwise_bounded` (`Linearity.lean`): linearity of `w.pre p` on the
  finite-dimensional nodal kernel `w.K` reduces `PregluedSmall` to uniform-in-`p` bounds on
  `‖w.pre p κ‖` for fixed `κ : w.K`.
- `compactSq_unique` (`WeakJetUnique.lean`): invariance of core `CompactSq` norms.
- `neck_norm_bounded` (`NeckBound.lean`): uniform-in-`p` bounds on bubble-neck `CylSq` norms.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidual ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.Basic

/-- Pardon B.6.2: `w.pre p κ → 0` as `(p, κ) → (0, 0)`. -/
theorem proved : PregluedSmallBound := by
  intro I g w σ hg hw hσ
  refine pregluedSmall_of_pointwise_bounded hg hw hσ fun κ => ?_
  have hsp0 : w.SpacesAt 0 := (hw.2.2.2.2.2.self_of_nhds).1
  obtain ⟨_, a₀, _, ha₀, _, _⟩ := hsp0.2.2.1 κ.val
  choose Bj hBj using fun j : Fin g.D.N => neck_norm_bounded hg hw κ j
  have hBall : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j : Fin g.D.N,
      ∀ r : ℝ, CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p (w.fld p (w.pre p κ)) j)
        (g.nodeFrame j (w.fld p (w.pre p κ) (g.c.pair p j 0))) r → r ≤ Bj j :=
    Filter.eventually_all.mpr hBj
  let Bsq : ℝ := ‖w.coeff 0 κ.val‖ ^ 2 + (∑ i : Fin g.c.m, a₀ i) + ∑ j : Fin g.D.N, Bj j
  refine ⟨√(max Bsq 0), ?_⟩
  filter_upwards [hw.2.2.2.2.2, hBall] with p hwp hBp
  have hsp := hwp.1.2.2.1 (w.pre p κ)
  have hins := hwp.2.2.1 κ
  obtain ⟨_, a_p, b_p, ha_p, hb_p, hnorm_eq⟩ := hsp
  have ha_eq : ∀ i : Fin g.c.m, a_p i = a₀ i := fun i =>
    compactSq_unique_of_eqOn (fun z hz => hins.2.1 i z hz) (ha_p i) (ha₀ i)
  have hb_le : ∀ j : Fin g.D.N, b_p j ≤ Bj j := fun j => hBp j (b_p j) (hb_p j)
  have hsq_le : ‖w.pre p κ‖ ^ 2 ≤ max Bsq 0 := by
    rw [hnorm_eq, hins.1]
    have hsum_a : ∑ i : Fin g.c.m, a_p i = ∑ i : Fin g.c.m, a₀ i :=
      Finset.sum_congr rfl fun i _ => ha_eq i
    have hsum_b : ∑ j : Fin g.D.N, b_p j ≤ ∑ j : Fin g.D.N, Bj j :=
      Finset.sum_le_sum fun j _ => hb_le j
    exact (by dsimp only [Bsq]; linarith : _ ≤ Bsq).trans (le_max_left _ _)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.Basic

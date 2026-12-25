import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Stalk.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.Basic

/-!
# Relief cycles give pulled-back sections of the glued orientation sheaf (Pardon Def. 4.1.3, A.6)

Proves the backward direction of `SheafIdentification` for `gluedSystem`: every regular section
`t` of `Hom(o_{E_I}, pr₂^* o_{X_I^reg})` over an open subset `S` of the regular zero set
`RegularZero A I` corresponds under `(gluedE ...).symm` to a local section of the pulled-back
sheaf `pr₁^* o_{X,A}` (`IsPulledBackSection`).

Near a point `z₀ ∈ S` over `x₀ = z₀.base`, `SheafSection.exists_glued_frame` supplies a local
frame `σ₀` of `gluedOpen` on an open neighbourhood `V ⊆ X` of `x₀` whose value generates every
fibre freely and whose chart `I`-component `chartFamily ... σ₀ I` is a regular section on
`overSet A I V`.  By `SheafLocal.exists_local_frame` at `z₀.chart`, both `t` and
`chartFamily ... σ₀ I` are locally constant multiples `r₁ • τ` and `r₂ • τ` of one local chart
frame `τ` on an open neighbourhood `N₁ ∩ N₂ ∩ U` of `z₀.chart`.  Because `chartFamily ... σ₀ I`
generates the fibre at `z₀` freely, `r₂` has a left inverse `a : R`, and the rescaled section
`(r₁ * a) • σ₀` on `V` represents `(gluedE ...).symm ∘ t` on the open neighbourhood
`{z ∈ S | z.base ∈ V ∧ z.chart ∈ N₁ ∩ N₂ ∩ U}` of `z₀`.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Stalk
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Backward

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

set_option linter.unusedVariables false in
/-- Backward direction of `SheafIdentification` for `gluedSystem` (Pardon Def. 4.1.3, A.6.2–A.6.5):
every regular section `t` on an open `S ⊆ RegularZero A I` pulls back under `gluedE.symm` to a
pulled-back section of `gluedSystem`. -/
theorem gluedBackward
    (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : UnitsAt A.lab R) (hO : LocallyOrientable A)
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u)
    (I : Finset ι) (S : Set (RegularZero A I)) (hS : IsOpen S)
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (ht : IsRegularSection A I R S t) :
    IsPulledBackSection (gluedSystem A R hU hO hm hlines u hF F) (fun z : S => z.1.base)
      (fun z => (gluedE A R hU hO hm hlines u hF F I z.1.base z.1.chart z.1.foot).symm (t z)) := by
  intro z0
  obtain ⟨V, hxV, σ0, hgen, _⟩ :=
    exists_glued_frame A R hU hO hm hlines u hF F z0.1.base
  obtain ⟨U, hUo, hyU, τ, hfree, _, huniq⟩ :=
    exists_local_frame A R hlines I z0.1.chart
  obtain ⟨N1, hN1o, hyN1, r1, hr1⟩ := huniq S t ht z0 hyU
  let z0V : overSet A I V := ⟨z0.1, hxV⟩
  obtain ⟨N2, hN2o, hyN2, r2, hr2⟩ :=
    huniq (overSet A I V) (chartFamily A R F V σ0.1 I) (σ0.2 I) z0V hyU
  have hσgen : Function.Bijective
      (fun r : R => r • chartFamily A R F V σ0.1 I z0V) := by
    have e : (fun r : R => r • chartFamily A R F V σ0.1 I z0V) =
        (F.identify I z0.1.base z0.1.chart z0.1.foot) ∘
          (fun r : R => r • gluedValue A R hU hO hm hlines u hF F V z0.1.base hxV σ0) := by
      funext r
      exact (map_smul (F.identify I z0.1.base z0.1.chart z0.1.foot) r _).symm
    rw [e]
    exact (F.identify I z0.1.base z0.1.chart z0.1.foot).bijective.comp (hgen z0.1.base hxV)
  obtain ⟨a, ha⟩ := hσgen.surjective (τ z0.1.chart hyU)
  have har2 : a * r2 = 1 := by
    refine (hfree z0.1.chart hyU).injective ?_
    show (a * r2) • τ z0.1.chart hyU = (1 : R) • τ z0.1.chart hyU
    rw [one_smul, mul_smul, ← hr2 z0V hyN2 hyU]
    exact ha
  let W : Opens S :=
    ⟨{z : S | z.1.base ∈ V ∧ z.1.chart ∈ N1 ∩ N2 ∩ U},
      (V.2.preimage ((RegularZero.pr₁ A I).continuous.comp continuous_subtype_val)).inter
        (((hN1o.inter hN2o).inter hUo).preimage
          ((RegularZero.pr₂ A I).continuous.comp continuous_subtype_val))⟩
  refine ⟨W, ⟨hxV, ⟨hyN1, hyN2⟩, hyU⟩, V, fun z => z.2.1, (r1 * a) • σ0, fun z => ?_⟩
  apply (gluedE A R hU hO hm hlines u hF F I z.1.1.base z.1.1.chart z.1.1.foot).injective
  dsimp only [gluedSystem]
  rw [LinearEquiv.apply_symm_apply,
    gluedE_germ A R hU hO hm hlines u hF F I z.1.1.base z.1.1.chart z.1.1.foot V z.2.1
      ((r1 * a) • σ0),
    map_smul, map_smul]
  have h1 : t z.1 = r1 • τ z.1.1.chart z.2.2.2 := hr1 z.1 z.2.2.1.1 z.2.2.2
  have h2 : F.identify I z.1.1.base z.1.1.chart z.1.1.foot
      (gluedValue A R hU hO hm hlines u hF F V z.1.1.base z.2.1 σ0) =
      r2 • τ z.1.1.chart z.2.2.2 :=
    hr2 ⟨z.1.1, z.2.1⟩ z.2.2.1.2 z.2.2.2
  rw [h1, h2, ← mul_smul, mul_assoc, har2, mul_one]

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Backward

end

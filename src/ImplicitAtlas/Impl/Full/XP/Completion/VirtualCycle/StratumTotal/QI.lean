import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Boundary
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Compare

/-!
# The stratified virtual cycle complex computes the virtual cochains

Both presheaves are pure homotopy `K`-sheaves, so it is enough to compare them on
points.  There the degree-zero homology of both sides is cyclic, the target is free of
rank one, and a generator of the target is hit.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PureGluingProof ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

/-- A map from a cyclic module to a free module of rank one which hits a generator is
bijective. -/
theorem bijective_of_cyclic {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (e : R ≃ₗ[R] N) (g : M)
    (hg : Gen (R := R) g) (a : M) (ha : Gen (R := R) (f a)) : Function.Bijective f := by
  have hex : ∀ x : R, e x = x • e 1 := fun x => by
    rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨(injective_iff_map_eq_zero f).2 fun m hm => ?_, fun n => ?_⟩
  · obtain ⟨s, hs⟩ := hg a
    obtain ⟨r, hr⟩ := ha (e 1)
    obtain ⟨t, ht⟩ := hg m
    obtain ⟨c, hfg⟩ : ∃ c : R, f g = c • e 1 :=
      ⟨e.symm (f g), by rw [← hex, e.apply_symm_apply]⟩
    have hfa : f a = (s * c) • e 1 := by rw [← hs, map_smul, hfg, smul_smul]
    have h1 : r * (s * c) = 1 := by
      apply e.injective
      rw [hex, ← smul_smul, ← hfa, hr]
    have h2 : t * c = 0 := by
      apply e.injective
      rw [map_zero, hex, ← smul_smul, ← hfg, ← map_smul, ht, hm]
    have h3 : t = 0 := by
      calc t = t * (r * (s * c)) := by rw [h1, mul_one]
        _ = (t * c) * (r * s) := by ring
        _ = 0 := by rw [h2, zero_mul]
    rw [← ht, h3, zero_smul]
  · obtain ⟨r, hr⟩ := ha n
    exact ⟨r • a, by rw [map_smul, hr]⟩

section Stratum
variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)
  (F : StratumFrames SA)

/-- The degree-zero comparison is bijective at every point. -/
theorem projection_point_bijective (hlo : GA.LocallyOrientable SA.atlas)
    (hA : CoboundaryAnticommute SA) (hI : InteriorFacesCancel SA F) (x : X) :
    Function.Bijective ((HomologicalComplex.homologyMap
      (stratumProjectionMap SA hv R h ⟨{x}, isCompact_singleton⟩ F hA hI) 0).hom) := by
  obtain ⟨g, hg⟩ := stratumK_cyc SA hv R h hA hlo x
  obtain ⟨e⟩ := abs_point SA.atlas h hlo x
  obtain ⟨a, ha⟩ : ∃ a : (stratumTotal SA hv R h ⟨{x}, isCompact_singleton⟩ hA).homology 0,
      Gen (R := R) ((HomologicalComplex.homologyMap
        (stratumProjectionMap SA hv R h ⟨{x}, isCompact_singleton⟩ F hA hI) 0).hom a) := by
    rcases Classical.em (x ∈ SA.atlas.boundary) with hx | hx
    · exact boundary_gen SA hv R h F hlo hA hI x hx
    · exact interior_gen SA hv R h F hlo hA hI x hx
  exact bijective_of_cyclic _ e g hg a ha

/-- (6.2.6) is a quasi-isomorphism on every compact set. -/
theorem stratumQuasiIso :
    StratumQuasiIsoStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) := by
  intro hlo hA hI K
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have hG := (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved
    X ι d SA.atlas R h hlo).1
  have hF := pureK_stratumK SA hv R h hA hlo
  refine bijective_of_pure_stalks (projK SA hv R h hA F hI) hF hG (fun x j => ?_) K i
  by_cases hj : j = 0
  · subst hj
    exact projection_point_bijective SA hv R h F hlo hA hI x
  · haveI : Subsingleton (((stratumK SA hv R h hA).obj ⟨{x}, isCompact_singleton⟩).homology j) :=
      hF.2.1 x j hj
    haveI : Subsingleton (((virtualAbs SA.atlas R h).obj ⟨{x}, isCompact_singleton⟩).homology j) :=
      hG.2.1 x j hj
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

end Stratum

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

end

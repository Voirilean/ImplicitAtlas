import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry.Basic
import ImplicitAtlas.Specs.Full.GA.OrientationDescent

/-! Converse to scalar extension for the stabilizer condition, under Convention 4.0.1. -/

open CategoryTheory
open ImplicitAtlas.Full.GA ImplicitAtlas.Full.GA.Impl.ScalarOrient
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-- Reduction into a nonzero ring separates integral roots of unity of invertible order.
Use the divided difference, so even residue characteristic two is allowed. -/
theorem separate_roots (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : IsUnit (n : R))
    (m k : ℤ) (hm : m ^ n = 1) (hk : k ^ n = 1)
    (h : algebraMap ℤ R m = algebraMap ℤ R k) : m = k := by
  have aux (j : ℕ) : ∃ z : ℤ, k * (m ^ j - k ^ j) = (m - k) * z ∧
      algebraMap ℤ R z = (j : R) * algebraMap ℤ R k ^ j := by
    induction j with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨z, hz, hz'⟩ := ih
      refine ⟨m * z + k ^ (j+1), ?_, ?_⟩
      · rw [pow_succ, pow_succ]
        linear_combination m * hz
      · rw [map_add, map_mul, map_pow, hz', h, Nat.cast_succ, pow_succ]
        ring
  obtain ⟨z, hz, hz'⟩ := aux n
  rw [hm, hk, sub_self, mul_zero] at hz
  rw [← map_pow, hk, map_one, mul_one] at hz'
  rcases mul_eq_zero.mp hz.symm with hmk | hzero
  · exact sub_eq_zero.mp hmk
  · rw [hzero, map_zero] at hz'
    exact (hn.ne_zero hz'.symm).elim

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)

theorem transfer (K R : Type) [CommRing K] [CommRing R] [Algebra K R]
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (sep : ∀ (I : Finset ι) (m k : K), m ^ Fintype.card (Gamma A.lab I) = 1 →
      k ^ Fintype.card (Gamma A.lab I) = 1 → algebraMap K R m = algebraMap K R k → m = k) :
    GA.LocallyOrientableOver A K := by
  intro I y hy g hg f
  obtain ⟨x, hx⟩ := A.base.surjective (A.transitions.psi ∅ I (Finset.empty_subset I) ⟨y.val, hy⟩).val
  have p : GA.Foot A.transitions ∅ I y.val (A.base x) := ⟨Finset.empty_subset I, hy, hx.symm⟩
  obtain ⟨m, hm, hmR⟩ := scalar_of_good K R _ _ (good_obs K R A.lab I)
    (rhoMap A.lab I g) (rhoMap_mapsTo A.lab I g)
  obtain ⟨k, ⟨c, hc⟩, hk, hkR⟩ := chart_data K R A I y g hg
  have ho (a : ObsLine A.lab I K) : obsLineAction A.lab I g a = m • a := hm a
  have hor (a : ObsLine A.lab I R) : obsLineAction A.lab I g a = algebraMap K R m • a := hmR a
  have heq : algebraMap K R m = algebraMap K R k := by
    obtain ⟨E⟩ := (GA.Impl.LineRank.lineRanks ι X d A R).1 I
    obtain ⟨C⟩ := (GA.Impl.LineRank.lineRanks ι X d A R).2.1 I y
    obtain ⟨v, hv⟩ := (e I x y p).surjective (E.symm.trans C).toLinearMap
    have H := he.2.1.2 I x y p g hg v (E 1)
    change e I x y p v (obsLineAction A.lab I g (E 1)) =
      chartLineAction A I y g hg (e I x y p v (E 1)) at H
    rw [hor, map_smul, hkR, hv] at H
    apply C.injective
    simpa only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      ← map_smul, smul_eq_mul, mul_one] using H
  let n := Fintype.card (Gamma A.lab I)
  have hp : g ^ n = 1 := pow_card_eq_one
  have hm' : m ^ n = 1 := by
    obtain ⟨a, _, _, ha, _⟩ := good_obs K R A.lab I
    have act (j : ℕ) : obsLineAction A.lab I (g ^ j) (show ObsLine A.lab I K from a) =
        m ^ j • a := by
      induction j with
      | zero => rw [pow_zero, pow_zero, one_smul, obsLineAction_one]; rfl
      | succ j ih =>
        rw [pow_succ', obsLineAction_mul, ModuleCat.comp_apply, ih, ho, pow_succ', mul_smul]
    have H := act n
    rw [hp, obsLineAction_one] at H
    apply ha.1
    exact H.symm.trans (one_smul K a).symm
  have hk' : k ^ n = 1 := by
    have fix (j : ℕ) : A.charts.act I (g ^ j) y.val = y.val := by
      induction j with
      | zero => rw [pow_zero, A.charts.act_one]
      | succ j ih => rw [pow_succ', A.charts.act_mul, ih, hg]
    have act (j : ℕ) : ∀ (h : A.charts.act I (g ^ j) y.val = y.val),
        chartLineAction A I y (g ^ j) h c = k ^ j • c := by
      induction j with
      | zero =>
        rw [pow_zero, pow_zero, one_smul]
        intro h
        rw [chartLineAction_one]
        rfl
      | succ j ih =>
        rw [pow_succ', pow_succ']
        intro h
        rw [chartLineAction_mul A I y g _ hg (fix j), ModuleCat.comp_apply, ih, hk, mul_smul]
    have H := act n
    rw [hp] at H
    specialize H (A.charts.act_one I y.val)
    rw [chartLineAction_one] at H
    apply hc.1
    exact H.symm.trans (one_smul K c).symm
  have hmk := sep I m k hm' hk' heq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change f (obsLineAction A.lab I g a) = chartLineAction A I y g hg (f a)
  rw [ho, map_smul, hk, hmk]

/-- The two integral line characters of a stabilizer agree if they agree after
extension to the given nonzero coefficient ring. -/
theorem integral_orientable (R : Type) [CommRing R] [Nontrivial R] (hu : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e) : GA.LocallyOrientable A := by
  exact transfer A ℤ R O e he (fun I => separate_roots R _ (label_unitsAtGamma A.lab I R hu))

end ImplicitAtlas.Full.SA.LiftedBoundary

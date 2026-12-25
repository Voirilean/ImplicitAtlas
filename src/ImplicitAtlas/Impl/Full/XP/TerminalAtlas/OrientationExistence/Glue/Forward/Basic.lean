import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Stalk.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.Basic

/-!
# Forward direction of `SheafIdentification` (Pardon, Def. 4.1.3, A.3.2–A.3.3, A.6.3–A.6.4)

Every pulled-back local section `s` of `gluedSystem` over an open subset `S` of `RegularZero A I`
is carried by `gluedE` to a regular section on `S`: locally around `z₀ ∈ S`, `s` agrees on an
open neighbourhood `W ⊆ S` with the germs of a compatible family `a ∈ (gluedOpen).obj V`.
By definition of `compatibleFamilies`, the `I`-chart component of `a` is already a regular section
over `overSet A I V`, giving a compact neighbourhood `K₀` of `z₀.chart` on which each `w ∈ o_E`
is represented by a relief cycle. Since `RegularZero.graphHomeomorph` exhibits `z ↦ z.chart` as a
topological embedding of `RegularZero A I` into `A.Regular I`, `W` is the preimage of an open
subset `U ⊆ A.Regular I`; shrinking `K₀` to a compact neighbourhood `K ⊆ U ∩ interior K₀` and
applying `reliefRestrict` represents the `gluedE`-image of `s` on all of `S ∩ pr₂⁻¹(K)`.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Stalk
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Forward

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-- Every point of an open subset `U` of the regular locus `A.Regular I` has a compact
neighbourhood contained in `U`. -/
theorem exists_compact_nhd_subset (A : ImplicitAtlas.Full.GA.Atlas X ι d) (I : Finset ι)
    {U : Set (A.Regular I)} (hU : IsOpen U) {y : A.Regular I} (hy : y ∈ U) :
    ∃ K : KSet (A.Regular I), y ∈ interior K.1 ∧ K.1 ⊆ U := by
  have hV : IsOpen (Subtype.val '' U : Set (A.charts.space I)) :=
    (A.reg_open I).isOpenMap_subtype_val U hU
  have hyV : y.val ∈ (Subtype.val '' U : Set (A.charts.space I)) := ⟨y, hy, rfl⟩
  have key : ∃ K : Set (A.charts.space I), IsCompact K ∧ y.val ∈ interior K ∧
      K ⊆ (Subtype.val '' U : Set (A.charts.space I)) := by
    rcases ImplicitAtlas.Full.GA.Impl.LineRank.projection A I y with
      ⟨m, _, e, hye, _⟩ | ⟨m, _, e, hye, _, _⟩
    · exact compact_nhd_of_chart e hV hye hyV
    · haveI : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
      exact compact_nhd_of_chart e hV hye hyV
  obtain ⟨K, hK, hyK, hKU⟩ := key
  have hKr : K ⊆ A.charts.reg I := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := hKU hx
    exact z.property
  refine ⟨⟨Subtype.val ⁻¹' K, ?_⟩, ?_, ?_⟩
  · rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset (by simpa using hKr)]
    exact hK
  · exact preimage_interior_subset_interior_preimage continuous_subtype_val hyK
  · intro z hz
    obtain ⟨z', hz', heq⟩ := hKU hz
    exact Subtype.ext heq ▸ hz'

/-- Every open subset of `RegularZero A I` is the preimage under `z ↦ z.chart` of an open subset
of `A.Regular I`, via `RegularZero.graphHomeomorph`. -/
theorem exists_open_preimage_chart (A : ImplicitAtlas.Full.GA.Atlas X ι d) (I : Finset ι)
    {W : Set (RegularZero A I)} (hW : IsOpen W) :
    ∃ U : Set (A.Regular I), IsOpen U ∧ ∀ z : RegularZero A I, z.chart ∈ U ↔ z ∈ W := by
  let E := RegularZero.graphHomeomorph A I
  have hE : IsOpen (E ⁻¹' W) := hW.preimage E.continuous
  obtain ⟨U₁, hU₁, hpre₁⟩ := isOpen_induced_iff.mp hE
  obtain ⟨U₀, hU₀, hpre₀⟩ := isOpen_induced_iff.mp hU₁
  refine ⟨Subtype.val ⁻¹' U₀, hU₀.preimage continuous_subtype_val, fun z => ?_⟩
  have h1 : E.symm z ∈ E ⁻¹' W ↔ z ∈ W := by
    change E (E.symm z) ∈ W ↔ z ∈ W
    rw [E.apply_symm_apply]
  have h2 : (E.symm z).val ∈ U₁ ↔ E.symm z ∈ E ⁻¹' W := by
    rw [← hpre₁]
    rfl
  have h3 : (E.symm z).val.val ∈ U₀ ↔ (E.symm z).val ∈ U₁ := by
    rw [← hpre₀]
    rfl
  exact h3.trans (h2.trans h1)

/-- Forward direction of `SheafIdentification` for `gluedSystem` and `gluedE`:
pulled-back sections of `gluedSystem` on an open `S ⊆ RegularZero A I` map to regular sections
represented locally by relief cycles. -/
theorem gluedForward
    (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
    (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u)
    (I : Finset ι) (S : Set (RegularZero A I)) (hS : IsOpen S)
    (s : ∀ z : S, (gluedSystem A R hU hO hm hlines u hF F).fiber z.1.base)
    (hs : IsPulledBackSection (gluedSystem A R hU hO hm hlines u hF F) (fun z : S => z.1.base) s) :
    IsRegularSection A I R S
      (fun z => gluedE A R hU hO hm hlines u hF F I z.1.base z.1.chart z.1.foot (s z)) := by
  intro z₀
  obtain ⟨W, hz₀W, V, hWV, a, ha⟩ := hs z₀
  obtain ⟨K₀, hz₀K₀, hc₀⟩ := a.2 I ⟨z₀.1, hWV ⟨z₀, hz₀W⟩⟩
  have hW' : IsOpen (Subtype.val '' (W : Set S) : Set (RegularZero A I)) :=
    hS.isOpenMap_subtype_val _ W.isOpen
  obtain ⟨U, hUopen, hUW'⟩ := exists_open_preimage_chart A I hW'
  have hz₀U : z₀.1.chart ∈ U := (hUW' z₀.1).mpr ⟨z₀, hz₀W, rfl⟩
  obtain ⟨K, hz₀K, hKU'⟩ :=
    exists_compact_nhd_subset A I (hUopen.inter isOpen_interior) ⟨hz₀U, hz₀K₀⟩
  have hKK₀ : K.1 ⊆ K₀.1 := hKU'.trans (Set.inter_subset_right.trans interior_subset)
  have hKU : K.1 ⊆ U := hKU'.trans Set.inter_subset_left
  refine ⟨K, hz₀K, fun w => ?_⟩
  obtain ⟨c₀, hc₀w⟩ := hc₀ w
  refine ⟨reliefRestrict hKK₀ c₀, fun z hz => ?_⟩
  obtain ⟨z', hz'W, hz'eq⟩ := (hUW' z.1).mp (hKU hz)
  have hzW : z ∈ W := Subtype.ext hz'eq ▸ hz'W
  have hzV : z.1.base ∈ V := hWV ⟨z, hzW⟩
  have hrep := represents_restrict hKK₀ hz (hc₀w ⟨z.1, hzV⟩ (hKK₀ hz))
  have heq : gluedE A R hU hO hm hlines u hF F I z.1.base z.1.chart z.1.foot (s z) =
      chartFamily A R F V a.1 I ⟨z.1, hzV⟩ :=
    (congrArg (gluedE A R hU hO hm hlines u hF F I z.1.base z.1.chart z.1.foot)
      (ha ⟨z, hzW⟩)).trans
      (gluedE_germ A R hU hO hm hlines u hF F I z.1.base z.1.chart z.1.foot V hzV a)
  dsimp only
  rw [heq]
  exact hrep

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Forward

end

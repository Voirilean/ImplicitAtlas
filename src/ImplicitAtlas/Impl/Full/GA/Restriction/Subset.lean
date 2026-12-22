import Mathlib
import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Impl.Full.GA.Restriction.Subatlas

/-!
# A subatlas restricts to an atlas (card GA05, proofs)

Pardon 5.1.1, 5.2.1: for `S : Set ι` the data of `A` indexed by the finite subsets of `S`
(`Atlas.restrictPre`) satisfy all atlas axioms exactly when `S` satisfies the covering condition.
All other axioms are inherited; the local product models are re-indexed along the coordinate
homeomorphism `eDown`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

variable {ι : Type} [DecidableEq ι] {S : Set ι}

theorem upSet_union (J K : Finset ↥S) : upSet S (J ∪ K) = upSet S J ∪ upSet S K := by
  simp [upSet, Finset.map_union]

open Classical in
theorem upSet_subtype (I : Finset ι) (hI : (↑I : Set ι) ⊆ S) :
    upSet S (I.subtype (· ∈ S)) = I := by
  ext b
  rw [mem_upSet]
  constructor
  · rintro ⟨_, hb⟩
    exact Finset.mem_subtype.1 hb
  · intro hb
    exact ⟨hI hb, Finset.mem_subtype.2 hb⟩

theorem mem_upSet_sdiff {J I : Finset ↥S} {b : ι} :
    b ∈ upSet S J \ upSet S I ↔ ∃ hS : b ∈ S, (⟨b, hS⟩ : ↥S) ∈ J \ I := by
  rw [Finset.mem_sdiff, mem_upSet, mem_upSet]
  constructor
  · rintro ⟨⟨hS, hJ⟩, hI⟩
    exact ⟨hS, Finset.mem_sdiff.2 ⟨hJ, fun h => hI ⟨hS, h⟩⟩⟩
  · rintro ⟨hS, hmem⟩
    obtain ⟨hJ, hI⟩ := Finset.mem_sdiff.1 hmem
    exact ⟨⟨hS, hJ⟩, fun ⟨_, h⟩ => hI h⟩

/-- Re-indexing of the added obstruction coordinates along `S → ι`. -/
def eDown (L : Labels.{0, 0} ι) (I J : Finset ↥S) :
    E (L.restrict S) (J \ I) ≃ₜ E L (upSet S J \ upSet S I) where
  toFun v b := v ⟨⟨b.val, (mem_upSet_sdiff.1 b.property).1⟩, (mem_upSet_sdiff.1 b.property).2⟩
  invFun w a := w ⟨a.val.val, mem_upSet_sdiff.2 ⟨a.val.property, a.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

theorem dimE_restrict (L : Labels.{0, 0} ι) (I : Finset ↥S) :
    dimE (L.restrict S) I = dimE L (upSet S I) := by
  unfold dimE upSet
  rw [Finset.sum_map]
  rfl

variable {L : Labels.{0, 0} ι} {C : Charts.{0, 0, 0} L} (P : Footprints C)

theorem foot_restrict_iff (I J : Finset ↥S) (y : C.space (upSet S J)) (x : C.space (upSet S I)) :
    Foot (P.restrict S) I J y x ↔ Foot P (upSet S I) (upSet S J) y x := by
  constructor
  · rintro ⟨h, z, hψ⟩
    exact ⟨upSet_subset h, (Set.ext_iff.1 (extraZero_restrict C I J) y).1 z, hψ⟩
  · rintro ⟨h, z, hψ⟩
    exact ⟨Finset.map_subset_map.1 h, (Set.ext_iff.1 (extraZero_restrict C I J) y).2 z, hψ⟩

theorem restrict_compatible (hc : Compatible P) : Compatible (P.restrict S) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    rw [foot_restrict_iff]
    exact c1 (upSet S I) x y
  · intro I J K hIJ hJK z x
    rw [foot_restrict_iff, c2 _ _ _ (upSet_subset hIJ) (upSet_subset hJK) z x]
    simp only [foot_restrict_iff]
    exact Iff.rfl
  · intro I J h y x hf a
    exact c3 (upSet S I) (upSet S J) (upSet_subset h) y x
      ((foot_restrict_iff P I J y x).1 hf) ⟨a.val.val, mem_upSet.2 ⟨a.val.property, a.property⟩⟩
  · intro I
    exact c4 (upSet S I)
  · intro I J K hIJ hIK
    have := c5 (upSet S I) (upSet S J) (upSet S K) (upSet_subset hIJ) (upSet_subset hIK)
    show C.foot (upSet S I) (upSet S J) ∩ C.foot (upSet S I) (upSet S K) =
      C.foot (upSet S I) (upSet S (J ∪ K))
    rw [upSet_union]
    exact this
  · intro I J K hJK y x hf
    exact c6 (upSet S I) (upSet S J) (upSet S K) (upSet_subset hJK) y x
      ((foot_restrict_iff P I J y x).1 hf)
  · intro I J y x hf
    exact c7 (upSet S I) (upSet S J) y x ((foot_restrict_iff P I J y x).1 hf)

/-- Local product models for `X_{up J}` give local product models for the re-indexed charts. -/
theorem localProjection_restrict {d : ℤ} {I J : Finset ↥S} (y : C.space (upSet S J))
    (hp : LocalProjection C d (upSet S I) (upSet S J) y) :
    LocalProjection (C.restrict S) d I J y := by
  rcases hp with ⟨m, hm, e, he, h⟩ | ⟨m, hm, e, he, hbd, h⟩
  · refine Or.inl ⟨m, by rw [dimE_restrict]; exact hm,
      e.transHomeomorph (Homeomorph.prodCongr (Homeomorph.refl _) (eDown L I J).symm), ?_, ?_⟩
    · simpa using he
    · intro z hz
      have hz' : z ∈ e.source := by simpa using hz
      obtain ⟨h1, h2⟩ := h z hz'
      refine ⟨?_, h2⟩
      show (eDown L I J).symm (e z).2 = _
      rw [h1]
      rfl
  · refine Or.inr ⟨m, by rw [dimE_restrict]; exact hm,
      e.transHomeomorph (Homeomorph.prodCongr (Homeomorph.refl _) (eDown L I J).symm),
      ?_, hbd, ?_⟩
    · simpa using he
    · intro z hz
      have hz' : z ∈ e.source := by simpa using hz
      obtain ⟨h1, h2⟩ := h z hz'
      refine ⟨?_, h2⟩
      show (eDown L I J).symm (e z).2 = _
      rw [h1]
      rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}

/-- A subatlas restricts to an atlas. -/
theorem restrictionValid_of_isSubatlas (A : Atlas X ι d) (h : IsSubatlas A S) :
    RestrictionValid A S := by
  refine ⟨restrict_compatible A.transitions A.compatible, fun I => A.reg_open _, ?_, ?_⟩
  · intro I J hIJ y x hf hx
    obtain ⟨hyreg, hlp, hfree⟩ := A.lifts (upSet S I) (upSet S J) (upSet_subset hIJ) y x
      ((foot_restrict_iff A.transitions I J y x).1 hf) hx
    refine ⟨hyreg, localProjection_restrict (C := A.charts) y hlp, ?_⟩
    intro g hg hact
    have h1 : gammaRes A.lab (upSet_subset hIJ) (gammaUp g) = gammaOne A.lab (upSet S I) := by
      funext b
      obtain ⟨hS, hI⟩ := mem_upSet.1 b.property
      exact congrFun hg ⟨⟨b.val, hS⟩, hI⟩
    have h2 := hfree (gammaUp g) h1 hact
    funext a
    exact congrFun h2 ⟨a.val.val, mem_upSet.2 ⟨a.val.property, a.property⟩⟩
  · intro x
    obtain ⟨I, hI, hx⟩ := h x
    obtain ⟨y, hyreg, hf⟩ := hx
    obtain ⟨I', hI'⟩ : ∃ I' : Finset ↥S, upSet S I' = I := ⟨_, upSet_subtype I hI⟩
    subst hI'
    exact ⟨I', y, hyreg, (foot_restrict_iff A.transitions ∅ I' y _).2 hf⟩

/-- **Pardon 5.1.1, 5.2.1**: the restriction to `S` is an atlas exactly when `S` is a subatlas. -/
theorem restrictionIffSubatlas (A : Atlas X ι d) (S : Set ι) : RestrictionIffSubatlas A S :=
  ⟨isSubatlas_of_restrictionValid A, restrictionValid_of_isSubatlas A⟩

/-- The subatlas of `A` indexed by a subatlas `S`, re-indexed by the inclusion. -/
def Atlas.restrictSubatlas (A : Atlas X ι d) (S : Set ι) (h : IsSubatlas A S) :
    Atlas X ↥S d :=
  A.restrict S (restrictionValid_of_isSubatlas A h)

end ImplicitAtlas.Full.GA

end

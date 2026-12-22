import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation

/-! Pardon (4.2.1). The new obstruction coordinates are free, but their times are zero. -/

noncomputable section
namespace ImplicitAtlas.Full.VA.Adjoin

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] (S : Set ι) [Fintype ↥S]

theorem outside {a : ι} (h : a ∉ S) :
    a ∈ (Finset.univ \ GA.upSet S Finset.univ : Finset ι) :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun he => h (GA.mem_upSet.mp he).choose⟩

theorem not_old (a : ↥(Finset.univ \ GA.upSet S Finset.univ : Finset ι)) :
    a.val ∉ S :=
  fun h => (Finset.mem_sdiff.mp a.property).2 (GA.mem_upSet.mpr ⟨h, Finset.mem_univ _⟩)

def times (t : ↥S → ℝ) (a : ι) : ℝ := by
  classical
  exact if h : a ∈ S then t ⟨a,h⟩ else 0

omit [DecidableEq ι] [Fintype ι] [Fintype ↥S] in
theorem times_in (t : ↥S → ℝ) {a : ι} (h : a ∈ S) :
    times S t a = t ⟨a,h⟩ := by simp only [times, dif_pos h]

omit [DecidableEq ι] [Fintype ι] [Fintype ↥S] in
theorem times_out (t : ↥S → ℝ) {a : ι} (h : a ∉ S) :
    times S t a = 0 := by simp only [times, dif_neg h]

omit [DecidableEq ι] [Fintype ι] [Fintype ↥S] in
theorem times_continuous : Continuous (times S) := by
  apply continuous_pi
  intro a
  by_cases h : a ∈ S
  · simp only [times_in S _ h]
    exact continuous_apply _
  · simp only [times_out S _ h]
    exact continuous_const

theorem times_positive (t : ↥S → ℝ) :
    positiveIndex (times S t) = GA.upSet S (positiveIndex t) := by
  ext a
  rw [mem_positiveIndex, GA.mem_upSet]
  by_cases h : a ∈ S
  · rw [times_in S t h]
    exact ⟨fun k => ⟨h, mem_positiveIndex.mpr k⟩, fun ⟨_, k⟩ => mem_positiveIndex.mp k⟩
  · rw [times_out S t h]
    exact ⟨fun k => (lt_irrefl _ k).elim, fun ⟨hh,_⟩ => (h hh).elim⟩

variable (L : GA.Labels.{0,0} ι)

def vec (u : GA.E (L.restrict S) Finset.univ)
    (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ)) : GA.E L Finset.univ := by
  classical
  exact fun a => if h : a.val ∈ S then u ⟨⟨a.val,h⟩,Finset.mem_univ _⟩
    else v ⟨a.val,outside S h⟩

variable (u : GA.E (L.restrict S) Finset.univ)
  (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ))

theorem vec_in (a : ↥(Finset.univ : Finset ι)) (h : a.val ∈ S) :
    vec S L u v a = u ⟨⟨a.val,h⟩,Finset.mem_univ _⟩ := by simp only [vec, dif_pos h]

theorem vec_out (a : ↥(Finset.univ : Finset ι)) (h : a.val ∉ S) :
    vec S L u v a = v ⟨a.val,outside S h⟩ := by simp only [vec, dif_neg h]

theorem vec_continuous :
    Continuous (fun p : GA.E (L.restrict S) Finset.univ ×
      GA.E L (Finset.univ \ GA.upSet S Finset.univ) => vec S L p.1 p.2) := by
  apply continuous_pi
  intro a
  by_cases h : a.val ∈ S
  · simp only [vec_in S L _ _ a h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [vec_out S L _ _ a h]
    exact (continuous_apply _).comp continuous_snd

theorem vec_eq_zero : vec S L u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro hz
    constructor
    · funext a
      exact (vec_in S L u v ⟨a.val.val, Finset.mem_univ _⟩ a.val.property).symm.trans
        (congrFun hz _)
    · funext a
      exact (vec_out S L u v ⟨a.val, Finset.mem_univ _⟩ (not_old S a)).symm.trans
        (congrFun hz _)
  · rintro ⟨rfl, rfl⟩
    funext a
    by_cases h : a.val ∈ S
    · exact vec_in S L _ _ a h
    · exact vec_out S L _ _ a h

def oldGroup : GA.Gamma L Finset.univ →* GA.Gamma (L.restrict S) Finset.univ where
  toFun γ a := γ ⟨a.val.val, Finset.mem_univ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem vec_action (γ : GA.Gamma L Finset.univ) :
    vec S L (GA.rhoI (L.restrict S) _ (oldGroup S L γ) u)
      (GA.rhoI L _ (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) =
    GA.rhoI L _ γ (vec S L u v) := by
  funext a
  rw [GA.rhoI_apply L _ γ, GA.obsAction]
  by_cases h : a.val ∈ S
  · rw [vec_in S L _ _ a h, vec_in S L u v a h]
    rfl
  · rw [vec_out S L _ _ a h, vec_out S L u v a h]
    rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : GA.Atlas X ι d) (g : GA.RestrictionValid A S)

omit [Fintype ι] [Fintype ↥S] in
theorem foot_iff (I J : Finset ↥S)
    (x : A.charts.space (GA.upSet S J)) (y : A.charts.space (GA.upSet S I)) :
    GA.Foot (A.restrict S g).transitions I J x y ↔
      GA.Foot A.transitions (GA.upSet S I) (GA.upSet S J) x y := by
  constructor
  · rintro ⟨h,z,hz⟩
    exact ⟨GA.upSet_subset h, (GA.extraZero_restrict A.charts I J) ▸ z, hz⟩
  · rintro ⟨h,z,hz⟩
    have hh : I ⊆ J := Finset.map_subset_map.mp h
    have zz : x ∈ GA.extraZero (A.charts.restrict S) I J := by
      rw [GA.extraZero_restrict]
      exact z
    exact ⟨hh, zz, hz⟩

end ImplicitAtlas.Full.VA.Adjoin
end

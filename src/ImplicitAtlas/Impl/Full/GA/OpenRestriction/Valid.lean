import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Transitions

noncomputable section

namespace ImplicitAtlas.Full.GA.OpenRestriction

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1000000

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
  (A : Atlas X ι d) (f : ι₀ ≃ ι) {j : X₀ → X}
  {V : ∀ I : Finset ι, Set (A.charts.space I)}
  (hV : IsSaturatedOpenFamily A j V)

/-- Saturation ensures that the intermediate witness in the composition
law still lies in the restricted chart. -/
theorem compatible : Compatible (transitions A f hV) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := A.compatible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    rw [graph, c1]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  · intro I J K hIJ hJK z x
    rw [graph, c2 _ _ _ (mono f hIJ) (mono f hJK)]
    constructor
    · rintro ⟨y, hy, hy'⟩
      have hv := (hV.2.2.1 _ _ _ _ hy).mp z.property
      exact ⟨⟨y, hv⟩, (graph A f hV J K z _).mpr hy, (graph A f hV I J _ x).mpr hy'⟩
    · rintro ⟨y, hy, hy'⟩
      exact ⟨y.val, (graph A f hV J K z y).mp hy, (graph A f hV I J y x).mp hy'⟩
  · intro I J h y x hf a
    exact c3 _ _ (mono f h) y.val x.val ((graph A f hV I J y x).mp hf) (idx f I a)
  · intro I
    change Subtype.val ⁻¹' A.charts.foot (I.image f) (I.image f) = _
    rw [c4]
    rfl
  · intro I J K hIJ hIK
    ext x
    change x.val ∈ A.charts.foot (I.image f) (J.image f) ∩
      A.charts.foot (I.image f) (K.image f) ↔
      x.val ∈ A.charts.foot (I.image f) ((J ∪ K).image f)
    rw [c5 _ _ _ (mono f hIJ) (mono f hIK), Finset.image_union]
  · intro I J K hJK y x hf
    exact c6 _ _ _ (mono f hJK) y.val x.val ((graph A f hV I J y x).mp hf)
  · intro I J y x hf
    exact c7 _ _ y.val x.val ((graph A f hV I J y x).mp hf)

/-- The first model factor, including the boundary coordinate in the second
case, is left unchanged. The second factor is the reindexed obstruction space. -/
theorem projection (I J : Finset ι₀) (y : (charts A f hV).space J)
    (hp : LocalProjection A.charts d (I.image f) (J.image f) y.val) :
    LocalProjection (charts A f hV) d I J y := by
  haveI : Nonempty ↥(V (J.image f)) := ⟨y⟩
  have ho := (hV.1 (J.image f)).isOpenEmbedding_subtypeVal
  let u := ho.toPartialHomeomorph _
  have hu : ∀ z : ↥(V (J.image f)), u z = z.val :=
    fun z => congrFun ho.toPartialHomeomorph_apply z
  rcases hp with ⟨m, hm, e, hy, he⟩ | ⟨m, hm, e, hy, hb, he⟩
  · left
    refine ⟨m, by rw [dim]; exact hm,
      (u.trans e).transHomeomorph (Homeomorph.prodCongr (Homeomorph.refl _) (obs A.lab f I J)),
      ?_, ?_⟩
    · have h : y ∈ (u.trans e).source :=
        ⟨Set.mem_univ _, by change u y ∈ e.source; rw [hu]; exact hy⟩
      simpa using h
    · intro z hz
      have hz' : z ∈ (u.trans e).source := by simpa using hz
      have hz'' : z.val ∈ e.source := (hu z) ▸ hz'.2
      obtain ⟨h1, h2⟩ := he z.val hz''
      refine ⟨?_, h2⟩
      change obs A.lab f I J (e (u z)).2 = _
      rw [hu, h1]
      rfl
  · right
    refine ⟨m, by rw [dim]; exact hm,
      (u.trans e).transHomeomorph (Homeomorph.prodCongr (Homeomorph.refl _) (obs A.lab f I J)),
      ?_, hb, ?_⟩
    · have h : y ∈ (u.trans e).source :=
        ⟨Set.mem_univ _, by change u y ∈ e.source; rw [hu]; exact hy⟩
      simpa using h
    · intro z hz
      have hz' : z ∈ (u.trans e).source := by simpa using hz
      have hz'' : z.val ∈ e.source := (hu z) ▸ hz'.2
      obtain ⟨h1, h2⟩ := he z.val hz''
      change obs A.lab f I J (e (u z)).2 = _ ∧ (_ ↔ (e (u z)).1.1.val = 0)
      rw [hu, h1]
      exact ⟨rfl, h2⟩

end ImplicitAtlas.Full.GA.OpenRestriction

end

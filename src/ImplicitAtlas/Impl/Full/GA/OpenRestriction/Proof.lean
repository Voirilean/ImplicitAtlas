import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Valid

noncomputable section

namespace ImplicitAtlas.Full.GA.OpenRestriction

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1000000

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
  (A : Atlas X ι d) (f : ι₀ ≃ ι) {j : X₀ → X}
  {V : ∀ I : Finset ι, Set (A.charts.space I)}
  (hV : IsSaturatedOpenFamily A j V)

include hV in
theorem memBase (x : X₀) : A.base (j x) ∈ V ∅ := by
  rw [hV.2.2.2]
  exact ⟨j x, ⟨x, rfl⟩, rfl⟩

variable [TopologicalSpace X₀] [CompactSpace X₀] (hj : Continuous j) (hi : Function.Injective j)

/-- The image condition gives a continuous bijection onto the empty chart. -/
def baseHomeo : X₀ ≃ₜ ↥(V ∅) :=
  let b : X₀ → ↥(V ∅) := fun x => ⟨A.base (j x), memBase A hV x⟩
  let e := Equiv.ofBijective b (by
    constructor
    · intro x y h
      exact hi (A.base.injective (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [hV.2.2.2] at hz
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hz
      exact ⟨x, Subtype.ext hx⟩)
  have hc : Continuous e := (A.base.continuous.comp hj).subtype_mk _
  hc.homeoOfEquivCompactToT2

def pre : PreAtlas X₀ (labels A.lab f) where
  charts := charts A f hV
  transitions := transitions A f hV
  base := baseHomeo A hV hj hi

theorem valid : (pre A f hV hj hi).Valid d := by
  refine ⟨compatible A f hV, ?_, ?_, ?_⟩
  · intro I
    exact (A.reg_open (I.image f)).preimage continuous_subtype_val
  · intro I J h y x hf hx
    obtain ⟨hy, hp, hfree⟩ := A.lifts _ _ (mono f h) y.val x.val
      ((graph A f hV I J y x).mp hf) hx
    refine ⟨hy, projection A f hV I J y hp, ?_⟩
    intro g hg ha
    have he := hfree (up A.lab f J g) ((kernel A.lab f h g).mpr hg) (congrArg Subtype.val ha)
    apply (up A.lab f J).injective
    exact he.trans (up_one A.lab f J).symm
  · intro x
    obtain ⟨K, z, hz, hf⟩ := A.covering (j x)
    obtain ⟨I, rfl⟩ : ∃ I : Finset ι₀, I.image f = K := by
      refine ⟨K.image f.symm, ?_⟩
      ext a
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        rwa [f.apply_symm_apply]
      · intro ha
        exact ⟨f.symm a, ⟨a, ha, rfl⟩, f.apply_symm_apply a⟩
    have hv := (hV.2.2.1 _ _ _ _ hf).mpr (memBase A hV x)
    exact ⟨I, ⟨z, hv⟩, hz, (graph A f hV ∅ I ⟨z, hv⟩ _).mpr hf⟩

/-- The inclusions compare the full graphs and all marked subspaces. -/
def comparison : OpenRestriction A f (pre A f hV hj hi) j V where
  label _ := rfl
  e _ y := y.val
  openEmbedding I := (hV.1 (I.image f)).isOpenEmbedding_subtypeVal
  range_eq I := by
    ext y
    exact ⟨by rintro ⟨z, rfl⟩; exact z.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  act I g g' hg y := by
    have he : up A.lab f I g = g' := by
      funext b
      obtain ⟨a, rfl⟩ := (idx f I).surjective b
      exact (up_apply A.lab f I g a).trans (eq_of_heq (hg a)).symm
    exact congrArg (fun k => A.charts.act _ k y.val) he
  coord _ _ _ := HEq.rfl
  foot _ _ _ _ := Iff.rfl
  reg _ _ := Iff.rfl
  bd _ _ := Iff.rfl
  foot_iff := graph A f hV
  base _ := HEq.rfl

end ImplicitAtlas.Full.GA.OpenRestriction

namespace ImplicitAtlas.Full.GA

/-- Open restriction of a geometric implicit atlas with boundary, reindexed
along a bijection (Pardon, Definitions 3.1.1 and 3.2.1, Remark 3.1.5). -/
theorem atlas_open_restrict : AtlasOpenRestrictStatement := by
  intro X X₀ _ _ _ _ _ _ ι ι₀ _ _ d A f j V hj hi hV
  exact ⟨OpenRestriction.labels A.lab f, OpenRestriction.pre A f hV hj hi,
    OpenRestriction.valid A f hV hj hi, ⟨OpenRestriction.comparison A f hV hj hi⟩⟩

end ImplicitAtlas.Full.GA

end

import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Charts

noncomputable section

namespace ImplicitAtlas.Full.GA.OpenRestriction

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1000000

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι ι₀ : Type} [DecidableEq ι] {d : ℤ}
  (A : Atlas X ι d) (f : ι₀ ≃ ι) {j : X₀ → X}
  {V : ∀ I : Finset ι, Set (A.charts.space I)}
  (hV : IsSaturatedOpenFamily A j V)

/-- The inverse image of an open set in the ambient zero set has the
corresponding inverse image as its footprint, by saturation. -/
theorem psi_open (I J : Finset ι₀) (h : I ⊆ J) : IsOpenMap (psi A f hV I J h) := by
  intro U hU
  obtain ⟨S, hS, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.mp hS
  let W := {y : ↥(extraZero A.charts (I.image f) (J.image f)) | y.val ∈ T}
  have hW : IsOpen W := hT.preimage continuous_subtype_val
  have he : psi A f hV I J h '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' T)) =
      includeFoot A f hV I J ⁻¹' (A.transitions.psi _ _ (mono f h) '' W) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨includeZero A f hV I J z, hz, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨z, rfl, hz⟩ := lift_zero A f hV h y x hyx
      exact ⟨z, hy, hz⟩
  rw [he]
  exact (A.transitions.opn _ _ (mono f h) W hW).preimage
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)

/-- Restricted footprint maps have precisely the orbits of the restricted kernel
as fibres. No choice of a continuous section of the quotient is needed. -/
def transitions : Footprints (charts A f hV) where
  psi := psi A f hV
  cont I J h := by
    have hc : Continuous (includeZero A f hV I J) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have hc' := continuous_subtype_val.comp ((A.transitions.cont _ _ (mono f h)).comp hc)
    exact Continuous.subtype_mk (Continuous.subtype_mk hc' _) _
  opn := psi_open A f hV
  surj I J h x := by
    obtain ⟨y, hy⟩ := A.transitions.surj _ _ (mono f h) (includeFoot A f hV I J x)
    obtain ⟨z, _, hz⟩ := lift_zero A f hV h y x hy
    exact ⟨z, hz⟩
  orbit I J h y z := by
    have ho := A.transitions.orbit _ _ (mono f h) (includeZero A f hV I J y)
      (includeZero A f hV I J z)
    constructor
    · intro hyz
      obtain ⟨g, hg, hact⟩ := ho.mp (congrArg (includeFoot A f hV I J) hyz)
      obtain ⟨g₀, rfl⟩ := (up A.lab f J).surjective g
      exact ⟨g₀, (kernel A.lab f h g₀).mp hg, Subtype.ext hact⟩
    · rintro ⟨g, hg, hact⟩
      have he := ho.mpr ⟨up A.lab f J g, (kernel A.lab f h g).mpr hg, congrArg Subtype.val hact⟩
      exact Subtype.ext (Subtype.ext (congrArg (fun p : ↥(A.charts.foot (I.image f) (J.image f)) => p.val) he))
  equivariant I J h g y := by
    apply Subtype.ext
    have he := A.transitions.equivariant _ _ (mono f h) (up A.lab f J g) (includeZero A f hV I J y)
    unfold Charts.resAct at he
    rw [res] at he
    exact he

theorem graph (I J : Finset ι₀) (y : (charts A f hV).space J) (x : (charts A f hV).space I) :
    Foot (transitions A f hV) I J y x ↔
      Foot A.transitions (I.image f) (J.image f) y.val x.val := by
  constructor
  · rintro ⟨h, z, he⟩
    exact ⟨mono f h, (zero_iff A f hV I J y).mp z, congrArg Subtype.val he⟩
  · rintro ⟨h, z, he⟩
    exact ⟨reflect f h, (zero_iff A f hV I J y).mpr z, Subtype.ext he⟩

end ImplicitAtlas.Full.GA.OpenRestriction

end

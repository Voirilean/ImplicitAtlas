import ImplicitAtlas.Impl.Full.VA.ShuffleAlternatingFaces

/-! The relative lattice-path product has the standard Eilenberg--Zilber
orientation after the maintenance FIX_HA_STANDARD_SHUFFLE. The all-degree
formula is the established generator induction, bilinearity, and zero-face
calculation. No additional assumptions are needed. -/

noncomputable section
namespace ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz

/-- Boundary of the actual relative shuffle, including degree-zero factors. -/
theorem relativeShuffleLeibniz (R : Type) [CommRing R] :
    RelativeShuffleLeibniz R :=
  VA.adjoin_shuffle_boundary R

end ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz

import ImplicitAtlas.Specs.Full.EL.FloerDerivative

/-!
# Complex-linear transport between the pull-back bundles of two Floer cylinders

Pardon, arXiv:1309.2370v6, proof of C.11.1 (and B.5): the linearized operators at two maps which
are close to each other are compared after identifying the two pull-back bundles by a
complex-linear transport.  The data are pointwise on the target: a smooth family of
`J_s`-linear isomorphisms `T_{m₁}M → T_{m₂}M` for `(m₁, m₂)` near the diagonal, equal to the
identity on the diagonal and independent of `s` near `±∞`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

/-- A smooth complex-linear transport near the diagonal of the target, for the path of almost
complex structures of the input `F`.  Smoothness is stated in the charts of the target. -/
structure FloerPullbackTransport (F : FloerCylinderInput) where
  /-- The neighbourhood of the diagonal on which the transport is invertible. -/
  dom : Set (F.target.M × F.target.M)
  isOpen_dom : IsOpen dom
  diag_mem : ∀ m : F.target.M, (m, m) ∈ dom
  /-- `T_{m₁}M → T_{m₂}M` at the axial parameter `s`. -/
  map : ℝ → (m₁ m₂ : F.target.M) →
    TangentSpace F.target.I m₁ →L[ℝ] TangentSpace F.target.I m₂
  /-- The inverse transport. -/
  inv : ℝ → (m₁ m₂ : F.target.M) →
    TangentSpace F.target.I m₂ →L[ℝ] TangentSpace F.target.I m₁
  inv_map : ∀ s m₁ m₂, (m₁, m₂) ∈ dom → ∀ v, inv s m₁ m₂ (map s m₁ m₂ v) = v
  map_inv : ∀ s m₁ m₂, (m₁, m₂) ∈ dom → ∀ w, map s m₁ m₂ (inv s m₁ m₂ w) = w
  map_self : ∀ s m, map s m m = ContinuousLinearMap.id ℝ (TangentSpace F.target.I m)
  complex : ∀ s m₁ m₂, (m₁, m₂) ∈ dom → ∀ v,
    (F.path.J s).endo m₂ (map s m₁ m₂ v) = map s m₁ m₂ ((F.path.J s).endo m₁ v)
  smooth_map : ∀ a b : F.target.M,
    ContDiffOn ℝ ∞
      (fun z : ℝ × F.target.E × F.target.E =>
        ((F.toCoords b ((F.localChart b).symm z.2.2)).comp
          ((map z.1 ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)).comp
            (F.fromCoords a z.2.1)) : F.target.E →L[ℝ] F.target.E))
      {z | z.2.1 ∈ (F.localChart a).target ∧ z.2.2 ∈ (F.localChart b).target ∧
        ((F.localChart a).symm z.2.1, (F.localChart b).symm z.2.2) ∈ dom}
  smooth_inv : ∀ a b : F.target.M,
    ContDiffOn ℝ ∞
      (fun z : ℝ × F.target.E × F.target.E =>
        ((F.toCoords a ((F.localChart a).symm z.2.1)).comp
          ((inv z.1 ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)).comp
            (F.fromCoords b z.2.2)) : F.target.E →L[ℝ] F.target.E))
      {z | z.2.1 ∈ (F.localChart a).target ∧ z.2.2 ∈ (F.localChart b).target ∧
        ((F.localChart a).symm z.2.1, (F.localChart b).symm z.2.2) ∈ dom}
  stationary : ∃ R : ℝ, (∀ s, R ≤ s → map s = map R ∧ inv s = inv R) ∧
    ∀ s, s ≤ -R → map s = map (-R) ∧ inv s = inv (-R)

namespace FloerPullbackTransport

variable {x : FloerOperatorDatum}

/-- Transport of a section along `u` to a section along the map `U`. -/
def along (τ : FloerPullbackTransport x.raw) (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (ξ : FloerAlong x.raw) : FloerAlong { x.raw with map := U } :=
  fun y => τ.map (y 1) (x.raw.liftMap y) (U.outward true y)
    (ξ y : TangentSpace x.raw.target.I (x.raw.liftMap y))

/-- Transport of a form with values in `u^*TM` to a form with values in `U^*TM`. -/
def forms (τ : FloerPullbackTransport x.raw) (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (η : FloerForms x.raw) : FloerForms { x.raw with map := U } :=
  fun y => (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)).comp
    (η y : PlaneCoord →L[ℝ] TangentSpace x.raw.target.I (x.raw.liftMap y))

end FloerPullbackTransport

end ImplicitAtlas.Full.EL
end

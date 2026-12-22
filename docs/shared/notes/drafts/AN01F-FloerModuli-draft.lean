import ImplicitAtlas.Specs.Full.AN.FloerData

/-! Pardon, Appendix C.1.5 (pp. ~130–131): the local solution space `M̄(M)` of tuples
`(α, w, y, u, e, {xⁱ}_{1≤i≤r})` — gluing parameters `α ∈ ℂ^d × (ℝ^{k-1}_{≥0})^{≤𝔰}`, weights
`w ∈ ∏ (Hⁱ)^{≤𝔰}`, transverse coordinates `y ∈ ℝ^*` and points `xⁱ` (the components of the
`λ`-parameters `a.z`), the map `u` on `C_α \ {q_0, …, q_k}`, the coefficient `e ∈ E` and the marks
`xⁱ ∈ C_α` — satisfying (C.1.5) (i)–(vii): `ℓ = ℓ_{α,w}` is the glued trajectory, the equation
`(C.1.7)` (`L.residual` vanishes), the marks are non-nodal points of `C_α` and
`(id_{M×S¹} × ℓ_{α,w})((u × A_y)(xⁱ)) ∈ Dᵢ` with transverse intersection.

This file is the sink of the cards `FloerBrokenSource` (the base `M̄` and the capped cylinders
`C̄^$ → M̄`) and `FloerDeformedMap` (smoothness, finite energy, asymptotics and `(C.1.7)`); the
topology of `M̄(M)` (C.1.5: the topology of uniform convergence — the product topology on
`w, y, e, {xⁱ}` and the Hausdorff topology on the graph of `u` inside `C̄^$ × M`, with the Hausdorff
metric as an explicit input) is to be assembled here from these two modules.  Nothing is assumed
about compactness or regularity; the regular locus `M̄(M)^reg` (C.1.6) is not part of this
definition, and the base point `(0, 0, 0, u₀, e₀, {x⁰ⁱ})` is left to be exhibited elsewhere. -/

noncomputable section
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type} [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} {M : Type} [TopologicalSpace M] [ChartedSpace B M]

namespace FloerModuli

/-- The tuple `(α, w, y, u, e, {xⁱ})` of C.1.5: the parameters `a = (α, w, y, {xⁱ})` of `λ` (the
gluing `α`, the weights `w`, the transverse coordinates `y` and the points `xⁱ` are the components
of `a.z`), the trajectory `ℓ_{α,w}`, the map `u` on the normalization of `C_α` and the coefficient
`e ∈ E`. -/
structure Tuple (L : FloerLocalInput I M) where
  a : L.Parameters
  ℓ : Fin L.k → ℝ → FloerSimplex L.n
  map : L.T.Preimage → M
  param : L.Coefficients

variable (L : FloerLocalInput I M)

/-- The deformed trajectory map `(u × A_y)` of a tuple, in the ambient `M × S¹ × Δⁿ`. -/
def trajectoryMap (t : Tuple L) (q : L.T.Preimage) : FloerAmbient M L.n :=
  (t.map q, AddCircle.toCircle (L.cylinder t.a q).1, (t.ℓ (L.T.pieceOf q.1) (L.cylinder t.a q).2).val)

/-- The `i`-th marked point `xⁱ` of a tuple, on the normalization of `C_α`. -/
def markPoint (t : Tuple L) (i : Fin L.S.markCount) : L.T.Preimage :=
  L.S.movingMark L.D t.a.z (L.S.intersection.index.symm i).1 (L.S.intersection.index.symm i).2

/-- The class of the `i`-th mark `xⁱ ∈ C_α`, when the marks are defined. -/
def mark (t : Tuple L) (hz : t.a.z ∈ L.Csub.domain) (i : Fin L.S.markCount) :
    L.D.GluedCurve (L.Csub.alpha t.a.z hz) :=
  L.Csub.mark t.a.z hz (L.S.intersection.index.symm i).1 (L.S.intersection.index.symm i).2

/-- The conditions of C.1.5 on a tuple: `ℓ = ℓ_{α,w}` is the glued trajectory (i)–(ii); the marks
`xⁱ` are non-nodal points of `C_α` (`a.z` lies in the domain of the marked subcurves); `(C.1.7)`
holds on `C_α \ {q}` via `L.residual`; `(id_{M×S¹} × ℓ_{α,w})((u × A_y)(xⁱ)) ∈ Dᵢ` with transverse
intersection. -/
structure IsModuliPoint (t : Tuple L) : Prop where
  trajectory : L.IsTrajectory t.a t.ℓ
  domain : t.a.z ∈ L.Csub.domain
  equation : ∀ q : L.T.Preimage, L.D.Kept (L.alpha t.a) q → L.T.IsSmoothPoint q →
    ∀ v, L.residual t.a t.ℓ t.map t.param q v = 0
  incidence : ∀ i : Fin L.S.markCount, trajectoryMap L t (markPoint L t i) ∈ L.S.intersection.thickSet i
  transverse : ∀ i : Fin L.S.markCount,
    (L.S.faceNbhd (L.S.block (L.S.intersection.index.symm i).1)).IsTransverseAt
      (L.S.thickening (L.S.intersection.index.symm i).1).D 𝓘(ℝ, ℂ)
      (fun x : RiemannSphere => trajectoryMap L t ((L.S.intersection.pointOf i).1, x))
      (markPoint L t i).2

end FloerModuli

/-- **`M̄(M)`** (Pardon C.1.5): the local solution space, the set of tuples of C.1.5 satisfying
`FloerModuli.IsModuliPoint`.  The topology of uniform convergence (Hausdorff topology on the graph
of `u` inside `C̄^$ × M`, product topology on `w, y, e, {xⁱ}`) is assembled from `FloerBrokenSource`
and `FloerDeformedMap`; no compactness or regularity is assumed. -/
def FloerLocalModuli (L : FloerLocalInput I M) : Type :=
  {t : FloerModuli.Tuple L // FloerModuli.IsModuliPoint L t}

end ImplicitAtlas.Full.AN
end

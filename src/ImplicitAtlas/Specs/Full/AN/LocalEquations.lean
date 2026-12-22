import Mathlib
import ImplicitAtlas.Specs.Full.AN.PointwiseEquations
import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Specs.Full.AN.FloerModuli

/-!
# The local equations of the Gromov–Witten and Floer local moduli problems

Pardon, *The implicit atlas of J-holomorphic curves* (arXiv:1309.2370v6), §B.1 and §C.1.1–7.

This file is the single import point for the two local moduli problems of appendices B and C.

* `ImplicitAtlas.Specs.Full.AN.PointwiseEquations`: the pointwise expressions `gwResidual` and
  `floerResidual`, i.e. `∂̄u + λ = ½ (du + J ∘ du ∘ j) + λ` of (B.1.5) and
  `(du + 2 dt ⊗ X_H + λ)^{0,1} = ½ ((du + 2 dt ⊗ X_H + λ) + J ((du + 2 dt ⊗ X_H + λ) ∘ j))`
  of (C.1.1), (C.1.7), with the factor `2` and the position of the projection fixed as in the paper.
* `ImplicitAtlas.Specs.Full.AN.GWModuli`: the local geometric input `GWLocalInput` of
  (B.1.2)–(B.1.4) (smooth almost complex target, nodal curve family over `M̄` with étale structure
  map and normalization, `β`, the movable extra markings landing transversally inside the
  `D_i`, the finite-dimensional `E` and the linear perturbation vanishing near the nodes of the
  last variable) and the solution space `GWLocalModuli` of (B.1.5).
* `ImplicitAtlas.Specs.Full.AN.FloerModuli`: the Floer input `FloerLocalInput` (symplectic
  target, simplicial family `H, J`, main cylinder, bubbles, broken trajectories, Morse parameters,
  nondegenerate asymptotic orbits, finite energy, the slices of `D` and `H`, and the incidence
  conditions for the `D_i`) and the solution space `FloerLocalModuli` of (C.1.5).

Graphs carry the Hausdorff topology, and the Floer side uses the boundary circle `C^$` at the
break points.  Neither solution space is assumed compact or regular.  The regular loci of
(B.1.6)–(B.1.8) and (C.1.6), the Fredholm property and Theorem B.1.1 are *statements to be
proven* by the downstream cards `EL02`, `EL03`, `AN03`, `AN04`, `AN08`; nothing here presupposes
them.  What is implemented here is the parametrized bundle section of (B.1.8) and (C.1.7) at the
pointwise level: the residual is a `(0,1)`-form with values in `u * TX` (so that "the last
equation makes sense", (B.1.5)), and the two solution spaces are its zero loci.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Full.AN

section Pointwise

variable {U V : Type} [AddCommGroup V] [Module ℝ V] {j : U → U}

/-- Multiplication by `i` on the real tangent plane of a Riemann surface. -/
theorem NormalizingSurface.j_apply (S : NormalizingSurface) (z : S.carrier) (v : ℂ) :
    S.j z v = Complex.I * v := rfl

/-- `j² = -1` on the normalization. -/
theorem NormalizingSurface.j_sq (S : NormalizingSurface) (z : S.carrier)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) : S.j z (S.j z v) = -v := by
  change ℂ at v
  show Complex.I * (Complex.I * v) = -v
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- (B.1.5): the GW residual of a `J`-antilinear perturbation is itself a `(0,1)`-form. -/
theorem isAntilinear_gwResidual (J : V →ₗ[ℝ] V) (hJ : ∀ w, J (J w) = -w) (du : U → V)
    (hj : ∀ v, du (j (j v)) = -du v) (L : U → V) (hL : IsAntilinear j (⇑J) L) :
    IsAntilinear j (⇑J) (gwResidual j (⇑J) du L) :=
  fun v =>
    (gwResidual_eq_antilinearPart J hJ hL (j v)).trans
      ((isAntilinear_antilinearPart J hJ (fun w => du w + L w)
          (by
            intro v
            show du (j (j v)) + L (j (j v)) = -(du v + L v)
            simp only [hj v, hL (j v), hL v, map_neg, hJ, neg_neg, neg_add]) v).trans
        (congrArg (fun w => -(⇑J w)) (gwResidual_eq_antilinearPart J hJ hL v).symm))

/-- (C.1.1), (C.1.7): the Floer residual of a `J`-antilinear perturbation, with `dt` odd under
`j²`, is itself a `(0,1)`-form. -/
theorem isAntilinear_floerResidual (J : V →ₗ[ℝ] V) (hJ : ∀ w, J (J w) = -w) (du : U → V)
    (hj : ∀ v, du (j (j v)) = -du v) (L : U → V) (hL : IsAntilinear j (⇑J) L) (dt : U → ℝ)
    (hdt : ∀ v, dt (j (j v)) = -dt v) (Xh : V) :
    IsAntilinear j (⇑J) (floerResidual j (⇑J) du L dt Xh) := by
  show IsAntilinear j (⇑J)
    (antilinearPart j (⇑J) fun w => du w + (2 * dt w) • Xh + L w)
  apply isAntilinear_antilinearPart J hJ
  intro v
  show du (j (j v)) + (2 * dt (j (j v))) • Xh + L (j (j v))
    = -(du v + (2 * dt v) • Xh + L v)
  simp only [hj v, hdt v, hL (j v), hL v, map_neg, hJ, neg_neg, mul_neg, smul_neg, neg_smul,
    neg_add]

end Pointwise

section GWLocalEquations

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
variable {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {IM : ModelWithCorners ℝ EM HM} {Mbar : Type} [TopologicalSpace Mbar] [ChartedSpace HM Mbar]
  {IC : ModelWithCorners ℝ EC HC} {C : Type} [TopologicalSpace C] [ChartedSpace HC C]
  {n ℓ r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The residual `∂̄u + λ(e)(x₁, …, x_r, ·, u(·))` of (B.1.5), (B.1.8) as a parametrized section:
for the tuple `t = (s, u, {x_i}, e)` it is the form on the normalization `C̃_s` with values in
`u * TX` given by the antilinear part of `d (u ∘ ν)` for `j` and `J` plus the pulled-back
perturbation. -/
def GWTuple.residualSection (I : GWLocalInput IX X IM Mbar IC C n ℓ r E) (t : GWTuple I)
    (hx : ∀ i, (t.pts i).1 ∈ I.family.smoothLocus IM IC)
    (z : (I.geometry.norm t.base).surface.carrier) :
    TangentSpace 𝓘(ℝ, ℂ) z → TangentSpace IX (t.map ((I.geometry.norm t.base).ν z)) :=
  fun v =>
    gwResidual ((I.geometry.norm t.base).surface.j z)
      (⇑(I.J.endo (t.map ((I.geometry.norm t.base).ν z))))
      (⇑(mfderiv 𝓘(ℝ, ℂ) IX (fun q => t.map ((I.geometry.norm t.base).ν q)) z))
      (fun w => I.perturbation.pullback t.param t.base (fun i => (t.pts i).1)
        (fun i => ⟨hx i, (t.pts i).2⟩) z (t.map ((I.geometry.norm t.base).ν z)) w) v

/-- The equation of (B.1.5) is the vanishing of the parametrized residual section. -/
theorem GWTuple.equation_iff (I : GWLocalInput IX X IM Mbar IC C n ℓ r E) (t : GWTuple I)
    (hx : ∀ i, (t.pts i).1 ∈ I.family.smoothLocus IM IC) :
    t.Equation I hx ↔ ∀ (z : (I.geometry.norm t.base).surface.carrier)
      (v : TangentSpace 𝓘(ℝ, ℂ) z), t.residualSection I hx z v = 0 :=
  Iff.rfl

/-- **(B.1.5): `M̄(X)` is the zero locus of the parametrized residual section**, inside the
tuples satisfying the smoothness, fundamental-class, incidence and transversality conditions. -/
theorem GWTuple.residualSection_eq_zero (I : GWLocalInput IX X IM Mbar IC C n ℓ r E)
    {t : GWTuple I} (h : t.IsModuliPoint I)
    (hx : ∀ i, (t.pts i).1 ∈ I.family.smoothLocus IM IC)
    (z : (I.geometry.norm t.base).surface.carrier)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    t.residualSection I hx z v = 0 := by
  obtain ⟨hx, _, _, _, _, _, heq⟩ := h
  exact heq z v

/-- **The residual section is a `(0,1)`-form with values in `u * TX`** ((B.1.5): "λ(e)(…) is a
smooth section of `Ω^{0,1}_{C̃_s} ⊗ u*TX` over `C_s` supported away from the nodes; hence the
last equation makes sense"). -/
theorem GWTuple.isAntilinear_residualSection (I : GWLocalInput IX X IM Mbar IC C n ℓ r E)
    (t : GWTuple I) (hx : ∀ i, (t.pts i).1 ∈ I.family.smoothLocus IM IC)
    (z : (I.geometry.norm t.base).surface.carrier) :
    IsAntilinear ((I.geometry.norm t.base).surface.j z)
      (⇑(I.J.endo (t.map ((I.geometry.norm t.base).ν z)))) (t.residualSection I hx z) :=
  isAntilinear_gwResidual ((I.J.endo (t.map ((I.geometry.norm t.base).ν z))).toLinearMap)
    (I.J.sq _)
    (⇑(mfderiv 𝓘(ℝ, ℂ) IX (fun q => t.map ((I.geometry.norm t.base).ν q)) z))
    (fun v => by
      rw [(I.geometry.norm t.base).surface.j_sq]
      exact map_neg _ v)
    (fun w => I.perturbation.pullback t.param t.base (fun i => (t.pts i).1)
      (fun i => ⟨hx i, (t.pts i).2⟩) z (t.map ((I.geometry.norm t.base).ν z)) w)
    (fun w => I.perturbation.pullback_antilinear t.param t.base (fun i => (t.pts i).1)
      (fun i => ⟨hx i, (t.pts i).2⟩) z (t.map ((I.geometry.norm t.base).ν z)) w)

end GWLocalEquations

section FloerLocalEquations

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type} [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} {M : Type} [TopologicalSpace M] [ChartedSpace B M]

/-- **(C.1.5), (C.1.7): `M̄(M)` is the zero locus of the residual** at every retained smooth
point, for every representative of the point. -/
theorem FloerLocalModuli.residual_eq_zero (L : FloerLocalInput I M) (t : FloerLocalModuli L)
    (q : L.T.Preimage) (hk : L.D.Kept (L.alpha t.param) q) (hs : L.T.IsSmoothPoint q)
    (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    ∃ ℓ : Fin L.k → ℝ → FloerSimplex L.n, ∃ f : L.T.Preimage → M,
      FloerLocalModuli.IsPoint L ⟨t.param, ℓ, f, t.coeff⟩ ∧ L.residual t.param ℓ f t.coeff q v = 0 := by
  obtain ⟨ℓ, f, hp, -⟩ := t.exists_rep
  exact ⟨ℓ, f, hp, hp.equation.2 q hk hs v⟩

end FloerLocalEquations

end ImplicitAtlas.Full.AN

end

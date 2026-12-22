import Mathlib
import ImplicitAtlas.Impl.Full.SA.FaceHorizontal

/-!
# The total complex of a face system (Pardon, Def. A.9.2–3)

Pardon, arXiv:1309.2370v6, Appendix A.9, pp. 130–131: Definition A.9.3, formula (A.9.2), for a
fixed rigid cover, before passing to the direct limit over covers. Compare Definition A.4.10
(mainline `ImplicitAtlas.CechTotal`).

For a `FaceSystem R I` the cochains of total degree `q` are the **direct sum** over `p ≥ 0` of
the columns `Column p (q - p)` (each column is a product over the `(p+1)`-element subsets of `I`);
this is `⨁_{p ≥ 0} ∏_{|S|=p+1} F^{q-p}(⋂_{x∈S} U_x)` of (A.9.2). The total differential
`cechD q` sends the `p`-th column summand to the `(p+1)`-st summand by the Čech differential
(`hStep`, with the equality of internal degrees `q - p = q + 1 - (p + 1)` transported) and to the
`p`-th summand by the internal differential twisted by `(-1)^p` (`vertical`).

No finiteness is assumed: `R` is an arbitrary commutative ring, `I` an arbitrary linearly ordered
type, and the sum over `p` is a direct sum, not a product.
-/

open CategoryTheory
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.SA

namespace FaceSystem

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] (A : FaceSystem R I)

/-- The cochains of total degree `q`: the direct sum over `p` of the columns `Column p (q - p)`
(Pardon (A.9.2)). -/
abbrev Cochains (q : ℤ) : Type := ⨁ p : ℕ, A.Column p (q - (p : ℤ))

/-- The total differential on the `p`-th column summand: the Čech step into column `p + 1` plus
the sign-twisted internal differential in column `p`. -/
def cechDOn (q : ℤ) (p : ℕ) : A.Column p (q - (p : ℤ)) →ₗ[R] A.Cochains (q + 1) :=
  DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 - (p : ℤ))) (p + 1) ∘ₗ
      A.hStep p (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) +
    DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 - (p : ℤ))) p ∘ₗ
      A.vertical p (q - (p : ℤ)) (q + 1 - (p : ℤ))

/-- The total differential `Cochains q → Cochains (q + 1)`, assembled from the column summands. -/
def cechD (q : ℤ) : A.Cochains q →ₗ[R] A.Cochains (q + 1) :=
  DirectSum.toModule R ℕ (A.Cochains (q + 1)) (fun p => A.cechDOn q p)

/-- The formula for the total differential on a column summand (Pardon (A.9.2)). -/
theorem cechD_lof (q : ℤ) (p : ℕ) (x : A.Column p (q - (p : ℤ))) :
    A.cechD q (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 - (p : ℤ))) (p + 1)
          (A.hStep p (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) x) +
        DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 - (p : ℤ))) p
          (A.vertical p (q - (p : ℤ)) (q + 1 - (p : ℤ)) x) := by
  simp only [cechD, DirectSum.toModule_lof, cechDOn, LinearMap.add_apply, LinearMap.comp_apply]

/-- The Čech step twice, along transported degrees, vanishes (`horizontal_sq`). -/
theorem hStep_hStep (p : ℕ) {i j k : ℤ} (e : i = j) (e' : j = k) (x : A.Column p i) :
    A.hStep (p + 1) e' (A.hStep p e x) = 0 := by
  subst j
  subst k
  exact A.horizontal_sq p i x

/-- The square of the total differential vanishes. -/
theorem cechD_sq (q : ℤ) (x : A.Cochains q) : A.cechD (q + 1) (A.cechD q x) = 0 := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_basic p x =>
    rw [← DirectSum.lof_eq_of R, A.cechD_lof, map_add, A.cechD_lof, A.cechD_lof]
    have hh := A.hStep_hStep p
      (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega)
      (show q + 1 - ((p + 1 : ℕ) : ℤ) = q + 1 + 1 - ((p + 1 + 1 : ℕ) : ℤ) by omega) x
    have hm := A.mixed_hStep p
      (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega)
      (show q + 1 - (p : ℤ) = q + 1 + 1 - ((p + 1 : ℕ) : ℤ) by omega) x
    have hv := A.vertical_sq p (q - (p : ℤ)) (q + 1 - (p : ℤ)) (q + 1 + 1 - (p : ℤ)) x
    have e1 := congrArg (DirectSum.lof R ℕ
      (fun p : ℕ => A.Column p (q + 1 + 1 - (p : ℤ))) (p + 1 + 1)) hh
    have e2 := congrArg (DirectSum.lof R ℕ
      (fun p : ℕ => A.Column p (q + 1 + 1 - (p : ℤ))) (p + 1)) hm
    have e3 := congrArg (DirectSum.lof R ℕ
      (fun p : ℕ => A.Column p (q + 1 + 1 - (p : ℤ))) p) hv
    rw [map_zero] at e1 e3
    rw [map_add, map_zero] at e2
    calc _ = DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 + 1 - (p : ℤ))) (p + 1 + 1)
              (A.hStep (p + 1) (show q + 1 - ((p + 1 : ℕ) : ℤ) =
                q + 1 + 1 - ((p + 1 + 1 : ℕ) : ℤ) by omega)
                (A.hStep p (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) x)) +
            (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 + 1 - (p : ℤ))) (p + 1)
              (A.vertical (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)) (q + 1 + 1 - ((p + 1 : ℕ) : ℤ))
                (A.hStep p (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) x)) +
             DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 + 1 - (p : ℤ))) (p + 1)
              (A.hStep p (show q + 1 - (p : ℤ) = q + 1 + 1 - ((p + 1 : ℕ) : ℤ) by omega)
                (A.vertical p (q - (p : ℤ)) (q + 1 - (p : ℤ)) x))) +
            DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 + 1 - (p : ℤ))) p
              (A.vertical p (q + 1 - (p : ℤ)) (q + 1 + 1 - (p : ℤ))
                (A.vertical p (q - (p : ℤ)) (q + 1 - (p : ℤ)) x)) := by
          abel
      _ = 0 := by rw [e1, e2, e3]; simp
  | H_plus x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end FaceSystem

namespace FaceSystem

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] (A : FaceSystem R I)

/-- The total complex of a face system, one cochain group for every integer `q`
(Pardon (A.9.2), for a fixed rigid cover): `total.X q` is the direct sum over `p` of the
columns. -/
def total : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun q => ModuleCat.of R (A.Cochains q))
    (fun q => ModuleCat.ofHom (A.cechD q))
    (fun q => ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        LinearMap.comp_apply, LinearMap.zero_apply]
      exact A.cechD_sq q x))

/-- The cochain groups of the total complex. -/
theorem total_X (q : ℤ) :
    A.total.X q = ModuleCat.of R (⨁ p : ℕ, A.Column p (q - (p : ℤ))) := rfl

/-- The differential of the total complex is the total differential. -/
theorem total_d (q : ℤ) : A.total.d q (q + 1) = ModuleCat.ofHom (A.cechD q) :=
  CochainComplex.of_d _ _ _ q

end FaceSystem

end ImplicitAtlas.Full.SA
end

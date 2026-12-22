import ImplicitAtlas.Impl.Full.VA.RegradedExteriorProduct

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (R : Type) [CommRing R] (B C D : ChainComplex (ModuleCat.{0} R) ℕ) (m n k : ℤ) (hk : k = m + n)
    (P : ∀ p q : ℕ, B.X p →ₗ[R] C.X q →ₗ[R] D.X (p+q))
    (hp : ∀ (p q : ℕ) (x : B.X (p+1)) (y : C.X (q+1)),
      D.d (p+1+(q+1)) (p+1+q) (P (p+1) (q+1) x y) =
      HA.relCast R (congrArg D.X (show p+(q+1) = p+1+q by omega))
        (P p (q+1) (B.d (p+1) p x) y) + (-1:R)^(p+1) • P (p+1) q x (C.d (q+1) q y))
    (hl : ∀ (q : ℕ) (x : B.X 0) (y : C.X (q+1)),
      D.d (0+(q+1)) (0+q) (P 0 (q+1) x y) = P 0 q x (C.d (q+1) q y))
    (hr : ∀ (p : ℕ) (x : B.X (p+1)) (y : C.X 0),
      D.d (p+1+0) (p+0) (P (p+1) 0 x y) = P p 0 (B.d (p+1) p x) y) :
    ∃ F : HA.tensorCx ((HA.regradeFunctor R m).obj B) ((HA.regradeFunctor R n).obj C) ⟶
        (HA.regradeFunctor R k).obj D,
      ∀ (p q : ℕ) (x : (B).X p) (y : (C).X q),
      (F).f (k - ((p+q : ℕ) : ℤ))
        (HA.tensorIn ((HA.regradeFunctor R m).obj (B)) ((HA.regradeFunctor R n).obj (C))
          (k - ((p+q : ℕ) : ℤ)) (m - (p:ℤ)) (n - (q:ℤ)) (by omega)
          (((HA.regradeIso R m (B) p).inv x) ⊗ₜ[R] ((HA.regradeIso R n (C) q).inv y))) =
      HA.shiftSign R (m * (n - (q:ℤ))) • (HA.regradeIso R k (D) (p+q)).inv (P p q x y) := by
  exact adjoin_regraded_product R B C D m n k hk P hp hl hr

end ImplicitAtlas.Full.VA
end

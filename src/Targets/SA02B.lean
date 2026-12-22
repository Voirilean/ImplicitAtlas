import Mathlib
import ImplicitAtlas.Specs.Full.SA.ChainProductTotal
noncomputable section
namespace ImplicitAtlas.Full.SA
open CategoryTheory
variable {R I : Type} [CommRing R] [Preorder I]
example {n : ℕ} (a : Fin (n + 1)) : Monotone a.succAbove := mono_succAbove a
example {q : ℕ} (σ : Fin (q + 2) →o I) (k : Fin (q + 2)) (b : Fin (q + 1)) :
    faceChain σ k b = σ (k.succAbove b) := rfl
example (F : InverseComplex R I) (n : ℤ) :
    ((derivedLimit F).X n : Type) = ((q : ℕ) → (σ : Fin (q + 1) →o I) → (F.obj (σ 0)).X (n - (q : ℤ))) := rfl
example (F : InverseComplex R I) (n : ℤ) :
    (derivedLimit F).X n ≃ₗ[R] ((q : ℕ) → (σ : Fin (q + 1) →o I) → (F.obj (σ 0)).X (n - (q : ℤ))) :=
  limitCoordinates F n
example (F : InverseComplex R I) (n : ℤ) (x : (derivedLimit F).X n) (q : ℕ) (σ : Fin (q + 2) →o I) :
    (derivedLimit F).d n (n + 1) x (q + 1) σ =
      cast (congrArg (fun a => ((F.obj (σ 0)).X a : Type))
          (by omega : (n : ℤ) - ((q + 1 : ℕ) : ℤ) + 1 = (n + 1) - ((q + 1 : ℕ) : ℤ)))
        (@HAdd.hAdd _ _ _ _
          ((-1 : R) ^ (q + 1) •
            ((F.obj (σ 0)).d (n - ((q + 1 : ℕ) : ℤ)) (n - ((q + 1 : ℕ) : ℤ) + 1) (x (q + 1) σ)))
          (cast (congrArg (fun a => ((F.obj (σ 0)).X a : Type))
              (by omega : (n : ℤ) - (q : ℤ) = (n : ℤ) - ((q + 1 : ℕ) : ℤ) + 1))
              (∑ k : Fin (q + 2), (-1 : R) ^ (k : ℕ) •
                ((F.step (σ.mono (Fin.le_def.2 (Nat.zero_le (k.succAbove 0)) :
                  (0 : Fin (q + 2)) ≤ k.succAbove 0))).f (n - (q : ℤ)) (x q (faceChain σ k)))))) :=
  derivedLimit_d_succ F n x q σ
example (F : InverseComplex R I) (n : ℤ) (x : (derivedLimit F).X n) (σ : Fin 1 →o I) :
    (derivedLimit F).d n (n + 1) x 0 σ =
      cast (congrArg (fun a => ((F.obj (σ 0)).X a : Type))
          (by omega : n - ((0 : ℕ) : ℤ) + 1 = (n + 1) - ((0 : ℕ) : ℤ)))
        ((-1 : R) ^ (0 : ℕ) • ((F.obj (σ 0)).d (n - ((0 : ℕ) : ℤ)) (n - ((0 : ℕ) : ℤ) + 1) (x 0 σ))) :=
  derivedLimit_d_zero F n x σ
end ImplicitAtlas.Full.SA
end

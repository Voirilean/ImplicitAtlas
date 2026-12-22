import ImplicitAtlas.Impl.Full.SA.ChainProductTotal.Total

/-!
# Derived inverse limit, Pardon Definition A.9.5 (A.9.3)

The full product totalization of the nerve with coefficients at the first
vertex. The signs are horizontal first, then internal multiplied by (-1)^q.
-/
noncomputable section
namespace ImplicitAtlas.Full.SA
open CategoryTheory
variable {R I : Type} [CommRing R] [Preorder I]

/-- Total complex with no finite support condition. -/
def derivedLimit (F : InverseComplex R I) : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of R (F.Total n))
    (fun n => ModuleCat.ofHom (F.totalD n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        LinearMap.comp_apply, LinearMap.zero_apply]
      exact F.totalD_sq n x))

/-- The coordinates of (A.9.3) in degree n. -/
def limitCoordinates (F : InverseComplex R I) (n : ℤ) :
    (derivedLimit F).X n ≃ₗ[R] ((q : ℕ) → (σ : Fin (q+1) →o I) →
      (F.obj (σ 0)).X (n - (q : ℤ))) := LinearEquiv.refl R _

theorem derivedLimit_d (F : InverseComplex R I) (n : ℤ) :
    (derivedLimit F).d n (n+1) = ModuleCat.ofHom (F.totalD n) :=
  CochainComplex.of_d _ _ _ n

private theorem degree_succ (F : InverseComplex R I) (q : ℕ)
    (σ : Fin (q+2) →o I) {i j k l : ℤ} (h : j = k) (e : l = j)
    (x : F.Column (q+1) i) (y : F.Column q l) :
    F.vertical (q+1) i k x σ + F.hStep q (e.trans h) y σ =
      cast (congrArg (fun a => ((F.obj (σ 0)).X a : Type)) h)
        (F.vertical (q+1) i j x σ +
         cast (congrArg (fun a => ((F.obj (σ 0)).X a : Type)) e)
            (F.horizontal q l y σ)) := by
  subst k l
  rfl

private theorem degree_zero (F : InverseComplex R I) (σ : Fin 1 →o I)
    {i j k : ℤ} (h : j = k) (x : F.Column 0 i) :
    F.vertical 0 i k x σ + 0 =
      cast (congrArg (fun a => ((F.obj (σ 0)).X a : Type)) h)
        (F.vertical 0 i j x σ) := by
  subst k
  exact add_zero _

theorem derivedLimit_d_succ (F : InverseComplex R I) (n : ℤ) (x : (derivedLimit F).X n) (q : ℕ) (σ : Fin (q + 2) →o I) :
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
                  (0 : Fin (q + 2)) ≤ k.succAbove 0))).f (n - (q : ℤ)) (x q (faceChain σ k)))))) := by
  rw [derivedLimit_d]
  exact degree_succ F q σ
    (by omega : n - ((q+1 : ℕ) : ℤ) + 1 = n+1-((q+1 : ℕ) : ℤ))
    (by omega : n - (q : ℤ) = n - ((q+1 : ℕ) : ℤ) + 1) (x (q+1)) (x q)

theorem derivedLimit_d_zero (F : InverseComplex R I) (n : ℤ) (x : (derivedLimit F).X n) (σ : Fin 1 →o I) :
    (derivedLimit F).d n (n + 1) x 0 σ =
      cast (congrArg (fun a => ((F.obj (σ 0)).X a : Type))
          (by omega : n - ((0 : ℕ) : ℤ) + 1 = (n + 1) - ((0 : ℕ) : ℤ)))
        ((-1 : R) ^ (0 : ℕ) • ((F.obj (σ 0)).d (n - ((0 : ℕ) : ℤ)) (n - ((0 : ℕ) : ℤ) + 1) (x 0 σ))) := by
  rw [derivedLimit_d]
  exact degree_zero F σ
    (by omega : n - ((0 : ℕ) : ℤ) + 1 = n+1-((0 : ℕ) : ℤ)) (x 0)

end ImplicitAtlas.Full.SA
end

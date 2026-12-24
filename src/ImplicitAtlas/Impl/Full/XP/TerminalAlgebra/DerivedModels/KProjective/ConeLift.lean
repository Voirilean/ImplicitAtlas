import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof

noncomputable section

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.DR.KProjective

variable {R : Type} [CommRing R]

private def fromPrevious {F : ℤ → Type} (a : ∀ m, F (m+1)) (i : ℤ) : F i :=
  (show i-1+1 = i by omega) ▸ a (i-1)

private theorem fromPrevious_succ {F : ℤ → Type} (a : ∀ m, F (m+1)) (m : ℤ) :
    fromPrevious a (m+1) = a m := by
  have transport (k : ℤ) (e : k = m) (e' : k+1 = m+1) :
      (e' ▸ a k) = a m := by
    subst k
    rfl
  exact transport (m+1-1) (by omega) _

/-- The cone comparison for the K-projective computation in Pardon A.9.12. -/
theorem lift_chain_map {P Q C : Cochains R}
    (hP : isKProjective P) (s : Q ⟶ C) (hs : HA.isQuasiIso s) (f : P ⟶ C) :
    ∃ g : P ⟶ Q, Homotopic (g ≫ s) f := by
  have hc : Acyclic (cone s) := (cone_acyclic_proof s).mp hs
  have hz (i : ℤ) : Subsingleton ↥((cone s).homology i) := by
    have hzero := (acyclicAt_iff_zero (cone s) i).mp (hc i)
    have hid : 𝟙 ((cone s).homology i) = 0 := hzero.eq_of_src _ _
    constructor
    intro x y
    have hx (z : (cone s).homology i) : z = 0 :=
      congrArg (fun k : (cone s).homology i ⟶ (cone s).homology i => k z) hid
    exact (hx x).trans (hx y).symm
  obtain ⟨h, eh⟩ := hP (cone s) hz (f ≫ coneIncl s)
  let aStep (m : ℤ) : P.X (m+1) →ₗ[R] Q.X (m+1) :=
    (LinearMap.fst R _ _).comp (h (m+1) m)
  let a (i : ℤ) : P.X i →ₗ[R] Q.X i := fromPrevious (F := fun n => P.X n →ₗ[R] Q.X n) aStep i
  have ha (m : ℤ) : a (m+1) = aStep m := fromPrevious_succ (F := fun n => P.X n →ₗ[R] Q.X n) aStep m
  let b (i j : ℤ) : P.X i →ₗ[R] C.X j :=
    (LinearMap.snd R _ _).comp (h i j)
  let EqAt (m i : ℤ) : Prop :=
    ∀ x : P.X i, (f ≫ coneIncl s).f i x =
      (cone s).d m i (h i m x) + h (i+1) i (P.d i (i+1) x)
  have he (m : ℤ) : EqAt m (m+1) := by
    have e : EqAt (m+1-1) (m+1) := eh (m+1)
    rwa [show m+1-1 = m by omega] at e
  have parts (m : ℤ) (x : P.X (m+1)) :
      (0, f.f (m+1) x) =
        ((-Q.d (m+1) (m+1+1) (a (m+1) x), s.f (m+1) (a (m+1) x) +
          C.d m (m+1) (b (m+1) m x)) +
          (a (m+1+1) (P.d (m+1) (m+1+1) x),
            b (m+1+1) (m+1) (P.d (m+1) (m+1+1) x)) :
          Q.X (m+1+1) × C.X (m+1)) := by
    rw [ha m, ha (m+1)]
    have e := he m x
    change (coneIncl s).f (m+1) (f.f (m+1) x) = _ at e
    rw [coneIncl_apply] at e
    change _ = (cone s).d m (m+1) ((aStep m) x, b (m+1) m x) + _ at e
    rw [cone_d_pair] at e
    exact e
  let g : P ⟶ Q :=
    { f := fun i => ModuleCat.ofHom (a i)
      comm' := by
        intro i j hij
        change i+1 = j at hij
        subst j
        obtain ⟨m, rfl⟩ : ∃ m : ℤ, m+1 = i := ⟨i-1, by omega⟩
        ext x
        change Q.d (m+1) (m+1+1) (a (m+1) x) =
          a (m+1+1) (P.d (m+1) (m+1+1) x)
        have e := congrArg Prod.fst (parts m x)
        change 0 = -Q.d (m+1) (m+1+1) (a (m+1) x) +
          a (m+1+1) (P.d (m+1) (m+1+1) x) at e
        exact neg_add_eq_zero.mp e.symm }
  refine ⟨g, fun i j => -b i j, ?_⟩
  let HomotopyAt (m i : ℤ) : Prop :=
    ∀ x : P.X i, s.f i (a i x) - f.f i x =
      C.d m i (-(b i m x)) + -(b (i+1) i (P.d i (i+1) x))
  have hh (m : ℤ) : HomotopyAt m (m+1) := by
    intro x
    have e := congrArg Prod.snd (parts m x)
    change f.f (m+1) x = s.f (m+1) (a (m+1) x) + C.d m (m+1) (b (m+1) m x) +
      b (m+1+1) (m+1) (P.d (m+1) (m+1+1) x) at e
    rw [map_neg, e]
    abel
  intro i
  have hi : HomotopyAt (i-1) (i-1+1) := hh (i-1)
  rw [show i-1+1 = i by omega] at hi
  exact hi

end ImplicitAtlas.Full.DR.KProjective

import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Shifts.Result

/-!
# Composing with a quasi-isomorphism reflects null-homotopy

The injectivity half of the cone comparison used for the K-projective computation in Pardon,
Lemma A.9.12: for a K-projective `P` and a quasi-isomorphism `s : Q → C`, a chain map `g : P → Q`
with `g ≫ s` null-homotopic is null-homotopic.

If `g ≫ s = d k + k d`, then `(g, -k) : P[1] → cone s` is a chain map into an acyclic complex.
`P[1]` is K-projective, so `(g, -k)` is null-homotopic, and the first component of a null-homotopy
is a null-homotopy of `g[1]`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.KProjective

variable {R : Type} [CommRing R]

private theorem shift_one_d (P : Cochains R) (m : ℤ) (x : P.X (m+1)) :
    (shiftComplex P 1).d m (m+1) x = -(P.d (m+1) (m+1+1) x) := by
  rw [shiftComplex_d]
  change shiftSign R 1 • P.d (m+1) (m+1+1) x = _
  rw [shiftSign_one, neg_one_smul]

private theorem cone_subsingleton {Q C : Cochains R} (s : Q ⟶ C) (hs : HA.isQuasiIso s) (i : ℤ) :
    Subsingleton ↥((cone s).homology i) := by
  have hc : Acyclic (cone s) := (cone_acyclic_proof s).mp hs
  have hzero := (acyclicAt_iff_zero (cone s) i).mp (hc i)
  have hid : 𝟙 ((cone s).homology i) = 0 := hzero.eq_of_src _ _
  have hx (z : (cone s).homology i) : z = 0 :=
    congrArg (fun k : (cone s).homology i ⟶ (cone s).homology i => k z) hid
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

/-- **Composing with a quasi-isomorphism reflects null-homotopy** out of a K-projective complex
(Pardon, Lemma A.9.12). -/
theorem reflect_null_chain {P Q C : Cochains R}
    (hP : isKProjective P) (s : Q ⟶ C) (hs : HA.isQuasiIso s) (g : P ⟶ Q) :
    nullChain (g ≫ s) → nullChain g := by
  intro hgs
  obtain ⟨k, e⟩ := hgs
  have e' (m : ℤ) (x : P.X (m+1)) : s.f (m+1) (g.f (m+1) x) =
      C.d m (m+1) (k (m+1) m x) + k (m+1+1) (m+1) (P.d (m+1) (m+1+1) x) := by
    have h : ∀ j : ℤ, j = m+1-1 → s.f (m+1) (g.f (m+1) x) =
        C.d j (m+1) (k (m+1) j x) + k (m+1+1) (m+1) (P.d (m+1) (m+1+1) x) := by
      rintro j rfl
      exact e (m+1) x
    exact h m (by omega)
  have hg (i : ℤ) (x : P.X i) : Q.d i (i+1) (g.f i x) = g.f (i+1) (P.d i (i+1) x) :=
    congrArg (fun f : P.X i ⟶ Q.X (i+1) => f x) (g.comm i (i+1))
  -- the chain map `(g, -k) : P[1] ⟶ cone s`
  let φ : shiftComplex P 1 ⟶ cone s :=
    { f := fun m => ModuleCat.ofHom (LinearMap.prod (g.f (m+1)).hom (-(k (m+1) m)) :
        P.X (m+1) →ₗ[R] Q.X (m+1) × C.X m)
      comm' := by
        intro i j hij
        change i+1 = j at hij
        subst hij
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : P.X (i+1)) => ?_)
        change (cone s).d i (i+1) ((g.f (i+1) x, -(k (i+1) i x)) : Q.X (i+1) × C.X i) =
          ((g.f (i+1+1) ((shiftComplex P 1).d i (i+1) x),
            -(k (i+1+1) (i+1) ((shiftComplex P 1).d i (i+1) x))) : Q.X (i+1+1) × C.X (i+1))
        rw [cone_d_pair, shift_one_d, map_neg, map_neg, map_neg, neg_neg, hg (i+1) x, e' i x]
        refine Prod.ext rfl ?_
        show C.d i (i+1) (k (i+1) i x) + k (i+1+1) (i+1) (P.d (i+1) (i+1+1) x) +
          -(C.d i (i+1) (k (i+1) i x)) = k (i+1+1) (i+1) (P.d (i+1) (i+1+1) x)
        abel }
  obtain ⟨H, eH⟩ := Shifts.shiftKProjective P 1 hP (cone s) (cone_subsingleton s hs) φ
  -- the first component of the cone differential is the differential of `Q[1]`
  have fst_d : ∀ (j i : ℤ), j+1 = i → ∀ (a : Q.X (j+1)) (b : C.X j),
      (show Q.X (i+1) × C.X i from (cone s).d j i (a, b)).1 = (shiftComplex Q 1).d j i a := by
    intro j i hji a b
    subst hji
    change (show Q.X (j+1+1) × C.X (j+1) from (cone s).d j (j+1) (a, b)).1 = _
    rw [cone_d_pair, shift_one_d]
  have h1 : nullChain (shiftMap g 1) := by
    refine ⟨fun i j => (LinearMap.fst R (Q.X (j+1)) (C.X j)).comp (H i j), fun i x => ?_⟩
    have h := congrArg (fun z : Q.X (i+1) × C.X i => z.1) (eH i x)
    let z : Q.X (i-1+1) × C.X (i-1) := H i (i-1) x
    exact h.trans (congrArg (· + (show Q.X (i+1) × C.X i from
      H (i+1) i ((shiftComplex P 1).d i (i+1) x)).1) (fst_d (i-1) i (by omega) z.1 z.2))
  have h0 : shiftMap (0 : P ⟶ Q) 1 = 0 := HomologicalComplex.hom_ext _ _ fun _ => rfl
  have h2 : Homotopic (shiftMap g 1) (shiftMap (0 : P ⟶ Q) 1) := by
    unfold Homotopic
    rwa [h0, sub_zero]
  have h3 : Homotopic g 0 := ((Shifts.shiftKHom P Q 1).1 g 0).mpr h2
  unfold Homotopic at h3
  rwa [sub_zero] at h3

end ImplicitAtlas.Full.DR.KProjective

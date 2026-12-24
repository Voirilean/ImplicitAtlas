import ImplicitAtlas.Specs.Full.DR.ProjectiveModels

/-!
Pardon, arXiv:1309.2370, proof of Lemma A.9.12 (Spaltenstein): a bounded above complex of
projective modules is K-projective.  The null homotopy is built by descending induction, indexing
its components as `h k : P^{k+1} → D^k` so that no transport between degrees is needed.
-/

noncomputable section

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Bounded

variable {R : Type} [CommRing R] {P D : Cochains R}

/-- An acyclic complex is exact in every degree. -/
theorem exists_preimage_of_acyclic (hD : ∀ i : ℤ, Subsingleton ↥(D.homology i)) (k : ℤ)
    (x : D.X (k+1)) (hx : D.d (k+1) (k+1+1) x = 0) : ∃ y : D.X k, D.d k (k+1) y = x := by
  have h0 : D.ExactAt (k+1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    haveI := hD (k+1)
    exact ModuleCat.isZero_of_subsingleton _
  rw [HomologicalComplex.exactAt_iff' D k (k+1) (k+1+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h0
  exact h0 x hx

/-- The components of a null homotopy of `f`. -/
abbrev Family (P D : Cochains R) := ∀ j : ℤ, P.X (j+1) →ₗ[R] D.X j

/-- The homotopy identity in degree `j+1`. -/
def Identity (f : P ⟶ D) (F : Family P D) (j : ℤ) : Prop :=
  ∀ x : P.X (j+1), f.f (j+1) x = D.d j (j+1) (F j x) + F (j+1) (P.d (j+1) (j+1+1) x)

/-- Projectivity solves the identity in degree `k+1` once it holds in degree `k+2`. -/
theorem exists_component (hD : ∀ i : ℤ, Subsingleton ↥(D.homology i))
    (hP : ∀ i : ℤ, Module.Projective R ↥(P.X i)) (f : P ⟶ D) (F : Family P D) (k : ℤ)
    (hF : Identity f F (k+1)) :
    ∃ φ : P.X (k+1) →ₗ[R] D.X k,
      ∀ x, D.d k (k+1) (φ x) = f.f (k+1) x - F (k+1) (P.d (k+1) (k+1+1) x) := by
  haveI := hP (k+1)
  set dk : D.X k →ₗ[R] D.X (k+1) := (D.d k (k+1)).hom with hdk
  set g : P.X (k+1) →ₗ[R] D.X (k+1) :=
    (f.f (k+1)).hom - (F (k+1)).comp (P.d (k+1) (k+1+1)).hom with hg
  have hrange : ∀ x, g x ∈ LinearMap.range dk := by
    intro x
    refine exists_preimage_of_acyclic hD k (g x) ?_
    have hcomm : D.d (k+1) (k+1+1) (f.f (k+1) x) =
        f.f (k+1+1) (P.d (k+1) (k+1+1) x) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm (k+1) (k+1+1))) x
    have hdd : P.d (k+1+1) (k+1+1+1) (P.d (k+1) (k+1+1) x) = 0 :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (P.d_comp_d (k+1) (k+1+1) (k+1+1+1))) x
    have hnext := hF (P.d (k+1) (k+1+1) x)
    rw [hdd, map_zero, add_zero] at hnext
    change D.d (k+1) (k+1+1) (f.f (k+1) x - F (k+1) (P.d (k+1) (k+1+1) x)) = 0
    rw [map_sub, hcomm, hnext, sub_self]
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property dk.rangeRestrict
    (g.codRestrict (LinearMap.range dk) hrange) dk.surjective_rangeRestrict
  refine ⟨φ, fun x => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hφ x)

open Classical in
/-- A chosen solution in degree `k`, or zero. -/
def component (f : P ⟶ D) (F : Family P D) (k : ℤ) : P.X (k+1) →ₗ[R] D.X k :=
  if h : ∃ φ : P.X (k+1) →ₗ[R] D.X k,
      ∀ x, D.d k (k+1) (φ x) = f.f (k+1) x - F (k+1) (P.d (k+1) (k+1+1) x)
  then h.choose else 0

/-- Successive approximations, correcting one more degree below `N` at each step. -/
def approx (f : P ⟶ D) (N : ℤ) : ℕ → Family P D
  | 0 => fun _ => 0
  | n+1 => Function.update (approx f N n) (N - n - 1) (component f (approx f N n) (N - n - 1))

theorem approx_identity (hD : ∀ i : ℤ, Subsingleton ↥(D.homology i))
    (hP : ∀ i : ℤ, Module.Projective R ↥(P.X i)) (f : P ⟶ D) (N : ℤ)
    (hN : ∀ i > N, Subsingleton ↥(P.X i)) (n : ℕ) :
    ∀ j, N - n ≤ j → Identity f (approx f N n) j := by
  induction n with
  | zero =>
    intro j hj x
    have : Subsingleton ↥(P.X (j+1)) := hN (j+1) (by simp at hj; omega)
    rw [Subsingleton.elim x 0]
    simp [approx]
  | succ n ih =>
    intro j hj x
    push_cast at hj
    set k : ℤ := N - n - 1 with hk
    have hkj : k ≤ j := by omega
    have hsucc : approx f N (n+1) =
        Function.update (approx f N n) k (component f (approx f N n) k) := rfl
    have hne : j + 1 ≠ k := by omega
    rcases eq_or_lt_of_le hkj with h | h
    · subst h
      have hex := exists_component hD hP f (approx f N n) k (ih (k+1) (by omega))
      rw [hsucc, Function.update_self, Function.update_of_ne hne]
      unfold component
      rw [dif_pos hex, hex.choose_spec x]
      exact (sub_add_cancel _ _).symm
    · rw [hsucc, Function.update_of_ne h.ne', Function.update_of_ne hne]
      exact ih j (by omega) x

theorem approx_stable (f : P ⟶ D) (N : ℤ) (n d : ℕ) (j : ℤ) (hj : N - n ≤ j) :
    approx f N (n+d) j = approx f N n j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hne : j ≠ N - ((n+d : ℕ) : ℤ) - 1 := by push_cast; omega
    change Function.update (approx f N (n+d)) (N - ((n+d : ℕ) : ℤ) - 1) _ j = _
    rw [Function.update_of_ne hne]
    exact ih

/-- A bounded above complex of projective modules is K-projective (Pardon A.9.12, proof). -/
theorem bounded_main (R : Type) [CommRing R] : BoundedAboveProjectiveStatement R := by
  rintro P ⟨N, hN⟩ hP D hD f
  set H : Family P D := fun j => approx f N (N - j).toNat j with hH
  have key : ∀ j, Identity f H j := by
    intro j x
    have h1 := approx_identity hD hP f N hN (N - j).toNat j (by omega) x
    have h2 : H (j+1) = approx f N (N - j).toNat (j+1) := by
      by_cases hj : j < N
      · have e : (N - j).toNat = (N - (j+1)).toNat + 1 := by omega
        rw [e]
        exact (approx_stable f N _ 1 (j+1) (by omega)).symm
      · have e : (N - (j+1)).toNat = (N - j).toNat := by omega
        simp only [hH, e]
    rw [h2]
    exact h1
  let h : ∀ i j : ℤ, P.X i →ₗ[R] D.X j := fun i j => if e : j + 1 = i then e ▸ H j else 0
  have hh : ∀ j, h (j+1) j = H j := fun j => dif_pos rfl
  refine ⟨h, fun i x => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, i = k + 1 := ⟨i - 1, by ring⟩
  have e : k + 1 - 1 = k := by ring
  rw [e, hh k, hh (k+1)]
  exact key k x

end ImplicitAtlas.Full.DR.Bounded

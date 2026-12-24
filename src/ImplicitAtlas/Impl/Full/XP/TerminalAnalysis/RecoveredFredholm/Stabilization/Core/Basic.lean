import ImplicitAtlas.Specs.Full.EL.StabilizationCharts

/-!
# Determinant frames: finite dimensional linear algebra

Change of frame, concatenation, block determinants and block permutation signs, used for the
determinant coordinates of Pardon, Appendix C.13.2–3.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

open ImplicitAtlas.Full.EL DetFrame

/-! ## Coordinates and change of frame -/

section Coord

variable {A C K F : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup C] [Module ℝ C]
  [AddCommGroup K] [Module ℝ K] [AddCommGroup F] [Module ℝ F]

theorem coord_apply (a : DetFrame.Frame A) (c : DetFrame.Frame C)
    (y : topRealForms A →ₗ[ℝ] topRealForms C) : DetFrame.coord a c y = y a.det c := by
  change y ((1 : ℝ) • a.det) c = y a.det c
  rw [one_smul]

theorem coord_symm_apply (P : DetFrame.Frame K) (Q : DetFrame.Frame F) (t : ℝ)
    (ω : topRealForms K) : (DetFrame.coord P Q).symm t ω = (t * ω P) • Q.det := by
  change ((ω P) • t : ℝ) • Q.det = _
  rw [smul_eq_mul, mul_comm]

theorem det_frame_mul (p q r : DetFrame.Frame A) : p.det r = p.det q * q.det r := by
  have h : p.det = p.det q • q.det := AlternatingMap.eq_smul_basis_det q p.det
  exact congrArg (fun f : AlternatingMap ℝ A ℝ (Fin (Module.finrank ℝ A)) => f r) h

theorem det_frame_swap (p q : DetFrame.Frame A) : p.det q * q.det p = 1 := by
  rw [← det_frame_mul p q p, Basis.det_self]

theorem coord_frameChange [FiniteDimensional ℝ A] [FiniteDimensional ℝ C]
    (a a' : DetFrame.Frame A) (c c' : DetFrame.Frame C)
    (y : topRealForms A →ₗ[ℝ] topRealForms C) :
    DetFrame.coord a' c' y = (a'.det a * c.det c') • DetFrame.coord a c y := by
  rw [coord_apply, coord_apply]
  have h1 : y a'.det = a'.det a • y a.det := by
    conv_lhs => rw [show a'.det = a'.det a • a.det from AlternatingMap.eq_smul_basis_det a a'.det]
    rw [map_smul]
  have h2 : y a.det = (y a.det c) • c.det := AlternatingMap.eq_smul_basis_det c (y a.det)
  rw [h1, AlternatingMap.smul_apply, h2]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_self]
  ring

end Coord

/-! ## Concatenation of frames -/

section Append

variable {A B C K : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup K] [Module ℝ K]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]

/-- The reindexing used by `DetFrame.append`. -/
def appendIndex (e : (A × B) ≃ₗ[ℝ] K) :
    Fin (Module.finrank ℝ A) ⊕ Fin (Module.finrank ℝ B) ≃ Fin (Module.finrank ℝ K) :=
  finSumFinEquiv.trans
    (finCongr (show Module.finrank ℝ A + Module.finrank ℝ B = Module.finrank ℝ K from
      Module.finrank_prod.symm.trans e.finrank_eq))

theorem prod_inl (a : DetFrame.Frame A) (b : DetFrame.Frame B) (j) :
    (a.prod b) (Sum.inl j) = (a j, 0) := by
  rw [Basis.prod_apply]
  rfl

theorem prod_inr (a : DetFrame.Frame A) (b : DetFrame.Frame B) (k) :
    (a.prod b) (Sum.inr k) = (0, b k) := by
  rw [Basis.prod_apply]
  rfl

theorem append_apply (a : DetFrame.Frame A) (b : DetFrame.Frame B) (e : (A × B) ≃ₗ[ℝ] K) (s) :
    DetFrame.append a b e (appendIndex e s) = e ((a.prod b) s) := by
  change ((a.prod b).map e).reindex (appendIndex e) (appendIndex e s) = _
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply]

theorem append_apply_inl (a : DetFrame.Frame A) (b : DetFrame.Frame B) (e : (A × B) ≃ₗ[ℝ] K)
    (j : Fin (Module.finrank ℝ A)) :
    DetFrame.append a b e (appendIndex e (Sum.inl j)) = e (a j, 0) := by
  rw [append_apply, prod_inl]

theorem append_apply_inr (a : DetFrame.Frame A) (b : DetFrame.Frame B) (e : (A × B) ≃ₗ[ℝ] K)
    (k : Fin (Module.finrank ℝ B)) :
    DetFrame.append a b e (appendIndex e (Sum.inr k)) = e (0, b k) := by
  rw [append_apply, prod_inr]

theorem append_congr (a : DetFrame.Frame A) (b : DetFrame.Frame B) (e e' : (A × B) ≃ₗ[ℝ] K)
    (h : ∀ p, e p = e' p) : DetFrame.append a b e = DetFrame.append a b e' := by
  rw [LinearEquiv.ext h]

theorem append_assoc [FiniteDimensional ℝ K] (a : DetFrame.Frame A) (b : DetFrame.Frame B)
    (c : DetFrame.Frame C) (e : ((A × B) × C) ≃ₗ[ℝ] K) :
    DetFrame.append (DetFrame.append a b (LinearEquiv.refl ℝ (A × B))) c e =
      DetFrame.append a (DetFrame.append b c (LinearEquiv.refl ℝ (B × C)))
        ((LinearEquiv.prodAssoc ℝ A B C).symm.trans e) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  obtain ⟨s, rfl⟩ := (appendIndex e).surjective i
  rw [append_apply]
  rcases s with m | k
  · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ (A × B))).surjective m
    rcases t with j | l
    · have hi : appendIndex e (Sum.inl (appendIndex (LinearEquiv.refl ℝ (A × B)) (Sum.inl j)))
          = appendIndex ((LinearEquiv.prodAssoc ℝ A B C).symm.trans e) (Sum.inl j) := Fin.ext rfl
      rw [hi, append_apply a (DetFrame.append b c (LinearEquiv.refl ℝ (B × C)))
        ((LinearEquiv.prodAssoc ℝ A B C).symm.trans e) (Sum.inl j), prod_inl, prod_inl,
        append_apply_inl]
      rfl
    · have hi : appendIndex e (Sum.inl (appendIndex (LinearEquiv.refl ℝ (A × B)) (Sum.inr l)))
          = appendIndex ((LinearEquiv.prodAssoc ℝ A B C).symm.trans e)
              (Sum.inr (appendIndex (LinearEquiv.refl ℝ (B × C)) (Sum.inl l))) := Fin.ext rfl
      rw [hi, append_apply a (DetFrame.append b c (LinearEquiv.refl ℝ (B × C)))
        ((LinearEquiv.prodAssoc ℝ A B C).symm.trans e)
        (Sum.inr (appendIndex (LinearEquiv.refl ℝ (B × C)) (Sum.inl l))), prod_inl, prod_inr,
        append_apply_inr, append_apply_inl]
      rfl
  · have hi : appendIndex e (Sum.inr k)
        = appendIndex ((LinearEquiv.prodAssoc ℝ A B C).symm.trans e)
            (Sum.inr (appendIndex (LinearEquiv.refl ℝ (B × C)) (Sum.inr k))) := by
      refine Fin.ext ?_
      change Module.finrank ℝ (A × B) + k.val
        = Module.finrank ℝ A + (Module.finrank ℝ B + k.val)
      rw [Module.finrank_prod, add_assoc]
    rw [hi, append_apply a (DetFrame.append b c (LinearEquiv.refl ℝ (B × C)))
      ((LinearEquiv.prodAssoc ℝ A B C).symm.trans e)
      (Sum.inr (appendIndex (LinearEquiv.refl ℝ (B × C)) (Sum.inr k))), prod_inr, prod_inr,
      append_apply_inr]
    rfl

end Append

/-! ## Block determinants -/

section Block

variable {X Y K : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [FiniteDimensional ℝ K]

theorem prod_det (x x' : DetFrame.Frame X) (y y' : DetFrame.Frame Y) :
    (x'.prod y').det (x.prod y) = x'.det x * y'.det y := by
  have h : (x'.prod y').toMatrix (x.prod y)
      = Matrix.fromBlocks (x'.toMatrix x) 0 0 (y'.toMatrix y) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [Basis.toMatrix_apply, prod_inl, Basis.prod_repr_inl]
      rfl
    · rw [Basis.toMatrix_apply, prod_inr, Basis.prod_repr_inl]
      simp
    · rw [Basis.toMatrix_apply, prod_inl, Basis.prod_repr_inr]
      simp
    · rw [Basis.toMatrix_apply, prod_inr, Basis.prod_repr_inr]
      rfl
  rw [Basis.det_apply, h, Matrix.det_fromBlocks_zero₂₁, Basis.det_apply, Basis.det_apply]

theorem det_append_eq (e e' : (X × Y) ≃ₗ[ℝ] K) (x x' : DetFrame.Frame X)
    (y y' : DetFrame.Frame Y) :
    (DetFrame.append x' y' e').det (DetFrame.append x y e)
      = LinearMap.det (e'.symm.toLinearMap ∘ₗ e.toLinearMap) * (x'.det x * y'.det y) := by
  have key : (DetFrame.append x' y' e').det (DetFrame.append x y e)
      = (x'.prod y').det ((e'.symm.toLinearMap ∘ₗ e.toLinearMap) ∘ (x.prod y)) := by
    change (((x'.prod y').map e').reindex (appendIndex e')).det
      (fun i => DetFrame.append x y e i) = _
    rw [Basis.det_reindex, Basis.det_map]
    congr 1
    funext s
    change e'.symm (DetFrame.append x y e (appendIndex e' s)) = e'.symm (e ((x.prod y) s))
    rw [show appendIndex e' s = appendIndex e s from rfl, append_apply]
  rw [key, Basis.det_comp, prod_det]

theorem det_append_block (π : K →ₗ[ℝ] X) (e e' : (X × Y) ≃ₗ[ℝ] K)
    (hπ : ∀ p, π (e p) = p.1) (hπ' : ∀ p, π (e' p) = p.1) (hY : ∀ η, e (0, η) = e' (0, η))
    (x x' : DetFrame.Frame X) (y y' : DetFrame.Frame Y) :
    (DetFrame.append x' y' e').det (DetFrame.append x y e) = x'.det x * y'.det y := by
  have hg1 (p : X × Y) : (e'.symm (e p)).1 = p.1 := by
    rw [← hπ' (e'.symm (e p)), e'.apply_symm_apply, hπ]
  have hg2 (η : Y) : e'.symm (e (0, η)) = (0, η) := by rw [hY, e'.symm_apply_apply]
  have hdet : LinearMap.det (e'.symm.toLinearMap ∘ₗ e.toLinearMap) = 1 := by
    rw [← LinearMap.det_toMatrix (x.prod y)]
    have h : LinearMap.toMatrix (x.prod y) (x.prod y) (e'.symm.toLinearMap ∘ₗ e.toLinearMap)
        = Matrix.fromBlocks 1 0 (Matrix.of fun i j => y.repr (e'.symm (e (x j, 0))).2 i) 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · rw [LinearMap.toMatrix_apply, prod_inl, Basis.prod_repr_inl]
        change x.repr (e'.symm (e (x j, 0))).1 i = (1 : Matrix _ _ ℝ) i j
        rw [hg1, Basis.repr_self_apply, Matrix.one_apply]
        simp only [eq_comm]
      · rw [LinearMap.toMatrix_apply, prod_inr, Basis.prod_repr_inl]
        change x.repr (e'.symm (e (0, y j))).1 i = 0
        rw [hg2]
        simp
      · rw [LinearMap.toMatrix_apply, prod_inl, Basis.prod_repr_inr]
        rfl
      · rw [LinearMap.toMatrix_apply, prod_inr, Basis.prod_repr_inr]
        change y.repr (e'.symm (e (0, y j))).2 i = (1 : Matrix _ _ ℝ) i j
        rw [hg2, Basis.repr_self_apply, Matrix.one_apply]
        simp only [eq_comm]
    rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  rw [det_append_eq, hdet, one_mul]

theorem det_append_block_upper (θ : K →ₗ[ℝ] Y) (e e' : (X × Y) ≃ₗ[ℝ] K)
    (hθ : ∀ p, θ (e p) = p.2) (hθ' : ∀ p, θ (e' p) = p.2) (hX : ∀ ξ, e (ξ, 0) = e' (ξ, 0))
    (x x' : DetFrame.Frame X) (y y' : DetFrame.Frame Y) :
    (DetFrame.append x' y' e').det (DetFrame.append x y e) = x'.det x * y'.det y := by
  have hg1 (p : X × Y) : (e'.symm (e p)).2 = p.2 := by
    rw [← hθ' (e'.symm (e p)), e'.apply_symm_apply, hθ]
  have hg2 (ξ : X) : e'.symm (e (ξ, 0)) = (ξ, 0) := by rw [hX, e'.symm_apply_apply]
  have hdet : LinearMap.det (e'.symm.toLinearMap ∘ₗ e.toLinearMap) = 1 := by
    rw [← LinearMap.det_toMatrix (x.prod y)]
    have h : LinearMap.toMatrix (x.prod y) (x.prod y) (e'.symm.toLinearMap ∘ₗ e.toLinearMap)
        = Matrix.fromBlocks 1 (Matrix.of fun i j => x.repr (e'.symm (e (0, y j))).1 i) 0 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · rw [LinearMap.toMatrix_apply, prod_inl, Basis.prod_repr_inl]
        change x.repr (e'.symm (e (x j, 0))).1 i = (1 : Matrix _ _ ℝ) i j
        rw [hg2, Basis.repr_self_apply, Matrix.one_apply]
        simp only [eq_comm]
      · rw [LinearMap.toMatrix_apply, prod_inr, Basis.prod_repr_inl]
        rfl
      · rw [LinearMap.toMatrix_apply, prod_inl, Basis.prod_repr_inr]
        change y.repr (e'.symm (e (x j, 0))).2 i = 0
        rw [hg2]
        simp
      · rw [LinearMap.toMatrix_apply, prod_inr, Basis.prod_repr_inr]
        change y.repr (e'.symm (e (0, y j))).2 i = (1 : Matrix _ _ ℝ) i j
        rw [hg1, Basis.repr_self_apply, Matrix.one_apply]
        simp only [eq_comm]
    rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  rw [det_append_eq, hdet, one_mul]

theorem det_append_self (x : DetFrame.Frame X) (y : DetFrame.Frame Y) (e : (X × Y) ≃ₗ[ℝ] K) :
    (DetFrame.append x y e).det (DetFrame.append x y e) = 1 :=
  Basis.det_self _

end Block

/-! ## Signs of permutations of frames -/

theorem finRotate_pow_val (N n : ℕ) (i : Fin (N + 1)) :
    ((finRotate (N + 1) ^ n) i).val = (i.val + n) % (N + 1) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_succ_apply, Fin.val_add, ih, Fin.val_one',
      ← Nat.add_mod, add_assoc]

/-- The sign of the cyclic shift by `n` of `m + n` letters. -/
theorem sign_shift {N m n : ℕ} (h : N = m + n) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ i, (σ i).val = (i.val + n) % N) : Equiv.Perm.sign σ = (-1) ^ (m * n) := by
  cases N with
  | zero =>
    have h1 : σ = 1 := Subsingleton.elim _ _
    have hm : m = 0 := by omega
    rw [h1, map_one, hm, zero_mul, pow_zero]
  | succ N =>
    have h1 : σ = finRotate (N + 1) ^ n := by
      refine Equiv.ext fun i => Fin.ext ?_
      rw [hσ, finRotate_pow_val]
    rw [h1, map_pow, sign_finRotate, ← pow_mul]
    rcases n with _ | k
    · simp
    · have hN : N = m + k := by omega
      rw [hN, show (m + k) * (k + 1) = m * (k + 1) + k * (k + 1) by ring, pow_add,
        (Nat.even_mul_succ_self k).neg_one_pow, mul_one]

theorem det_self_perm {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℝ M]
    (b : Basis ι ℝ M) (π : Equiv.Perm ι) : b.det (b ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
  rw [AlternatingMap.map_perm, Basis.det_self, Units.smul_def, zsmul_eq_mul, mul_one]

theorem push_apply {A A' : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
    (a : DetFrame.Frame A) (u : A ≃ₗ[ℝ] A') (j : Fin (Module.finrank ℝ A)) :
    DetFrame.push a u (finCongr u.finrank_eq j) = u (a j) := by
  change ((a.map u).reindex (finCongr u.finrank_eq)) (finCongr u.finrank_eq j) = _
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply]

theorem det_push {A A' : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ A'] (a a' : DetFrame.Frame A)
    (u : A ≃ₗ[ℝ] A') : (DetFrame.push a u).det (DetFrame.push a' u) = a.det a' := by
  change ((a.map u).reindex (finCongr u.finrank_eq)).det (fun i => DetFrame.push a' u i) = _
  rw [Basis.det_reindex, Basis.det_map]
  congr 1
  funext j
  change u.symm (DetFrame.push a' u (finCongr u.finrank_eq j)) = a' j
  rw [push_apply, u.symm_apply_apply]

section Swap

variable {X Y K : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [FiniteDimensional ℝ K]

theorem det_append_swap (x : DetFrame.Frame X) (y : DetFrame.Frame Y) (e : (X × Y) ≃ₗ[ℝ] K) :
    (DetFrame.append y x ((LinearEquiv.prodComm ℝ Y X).trans e)).det (DetFrame.append x y e)
      = (-1) ^ (Module.finrank ℝ X * Module.finrank ℝ Y) := by
  let ρ : Equiv.Perm (Fin (Module.finrank ℝ Y) ⊕ Fin (Module.finrank ℝ X)) :=
    ((appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e)).trans (appendIndex e).symm).trans
      (Equiv.sumComm _ _)
  have hsw (t : Fin (Module.finrank ℝ X) ⊕ Fin (Module.finrank ℝ Y)) :
      ((x.prod y) t).swap = (y.prod x) t.swap := by
    rcases t with j | k
    · rw [Sum.swap_inl, prod_inl, prod_inr, Prod.swap_prod_mk]
    · rw [Sum.swap_inr, prod_inr, prod_inl, Prod.swap_prod_mk]
  have key : (DetFrame.append y x ((LinearEquiv.prodComm ℝ Y X).trans e)).det
      (DetFrame.append x y e) = (y.prod x).det ((y.prod x) ∘ ρ) := by
    change (((y.prod x).map ((LinearEquiv.prodComm ℝ Y X).trans e)).reindex
        (appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e))).det
      (fun i => DetFrame.append x y e i) = _
    rw [Basis.det_reindex, Basis.det_map]
    congr 1
    funext s
    have h : DetFrame.append x y e (appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e) s)
        = e ((x.prod y) ((appendIndex e).symm
          (appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e) s))) := by
      rw [← append_apply, Equiv.apply_symm_apply]
    change (LinearEquiv.prodComm ℝ Y X).symm (e.symm (DetFrame.append x y e
      (appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e) s))) = (y.prod x) (ρ s)
    rw [h, e.symm_apply_apply]
    exact hsw _
  have hsign : Equiv.Perm.sign ρ = (-1) ^ (Module.finrank ℝ X * Module.finrank ℝ Y) := by
    rw [← Equiv.Perm.sign_permCongr finSumFinEquiv ρ]
    refine sign_shift (add_comm _ _) _ fun i => ?_
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hv : (finSumFinEquiv s).val = (finSumFinEquiv ((appendIndex e).symm
        (appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e) s))).val :=
      (congrArg Fin.val ((appendIndex e).apply_symm_apply
        (appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e) s))).symm
    rw [hv]
    change (finSumFinEquiv (Sum.swap ((appendIndex e).symm
      (appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e) s)))).val = _
    rcases (appendIndex e).symm (appendIndex ((LinearEquiv.prodComm ℝ Y X).trans e) s) with j | k
    · have hj := j.isLt
      change Module.finrank ℝ Y + j.val
        = (j.val + Module.finrank ℝ Y) % (Module.finrank ℝ Y + Module.finrank ℝ X)
      rw [Nat.mod_eq_of_lt (by omega), add_comm]
    · have hk := k.isLt
      change k.val = (Module.finrank ℝ X + k.val + Module.finrank ℝ Y)
        % (Module.finrank ℝ Y + Module.finrank ℝ X)
      rw [show Module.finrank ℝ X + k.val + Module.finrank ℝ Y
          = k.val + (Module.finrank ℝ Y + Module.finrank ℝ X) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [key, det_self_perm, hsign]
  simp

end Swap

theorem det_append_trans {X Y X' Y' X'' Y'' K : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
    [AddCommGroup X''] [Module ℝ X''] [AddCommGroup Y''] [Module ℝ Y''] [AddCommGroup K]
    [Module ℝ K] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X']
    [FiniteDimensional ℝ Y'] [FiniteDimensional ℝ X''] [FiniteDimensional ℝ Y'']
    [FiniteDimensional ℝ K] (e : (X × Y) ≃ₗ[ℝ] K) (e' : (X' × Y') ≃ₗ[ℝ] K)
    (e'' : (X'' × Y'') ≃ₗ[ℝ] K) (x : DetFrame.Frame X) (y : DetFrame.Frame Y)
    (x' : DetFrame.Frame X') (y' : DetFrame.Frame Y') (x'' : DetFrame.Frame X'')
    (y'' : DetFrame.Frame Y'') :
    (DetFrame.append x'' y'' e'').det (DetFrame.append x y e)
      = (DetFrame.append x'' y'' e'').det (DetFrame.append x' y' e')
          * (DetFrame.append x' y' e').det (DetFrame.append x y e) :=
  det_frame_mul _ _ _

/-- The exchange of the two middle factors. -/
def middleSwap (X₁ X₂ X₃ X₄ : Type) [AddCommGroup X₁] [Module ℝ X₁] [AddCommGroup X₂]
    [Module ℝ X₂] [AddCommGroup X₃] [Module ℝ X₃] [AddCommGroup X₄] [Module ℝ X₄] :
    ((X₁ × X₃) × (X₂ × X₄)) ≃ₗ[ℝ] ((X₁ × X₂) × (X₃ × X₄)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem det_append_middle_swap {X₁ X₂ X₃ X₄ K : Type} [AddCommGroup X₁] [Module ℝ X₁]
    [AddCommGroup X₂] [Module ℝ X₂] [AddCommGroup X₃] [Module ℝ X₃] [AddCommGroup X₄]
    [Module ℝ X₄] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X₁]
    [FiniteDimensional ℝ X₂] [FiniteDimensional ℝ X₃] [FiniteDimensional ℝ X₄]
    [FiniteDimensional ℝ K] (a₁ : DetFrame.Frame X₁) (a₂ : DetFrame.Frame X₂)
    (a₃ : DetFrame.Frame X₃) (a₄ : DetFrame.Frame X₄)
    (e : ((X₁ × X₂) × (X₃ × X₄)) ≃ₗ[ℝ] K) :
    (DetFrame.append (DetFrame.append a₁ a₃ (LinearEquiv.refl ℝ (X₁ × X₃)))
        (DetFrame.append a₂ a₄ (LinearEquiv.refl ℝ (X₂ × X₄)))
        ((middleSwap X₁ X₂ X₃ X₄).trans e)).det
        (DetFrame.append (DetFrame.append a₁ a₂ (LinearEquiv.refl ℝ (X₁ × X₂)))
          (DetFrame.append a₃ a₄ (LinearEquiv.refl ℝ (X₃ × X₄))) e)
      = (-1) ^ (Module.finrank ℝ X₂ * Module.finrank ℝ X₃) := by
  set w := DetFrame.append (DetFrame.append a₁ a₃ (LinearEquiv.refl ℝ (X₁ × X₃)))
    (DetFrame.append a₂ a₄ (LinearEquiv.refl ℝ (X₂ × X₄)))
    ((middleSwap X₁ X₂ X₃ X₄).trans e) with hw
  set v := DetFrame.append (DetFrame.append a₁ a₂ (LinearEquiv.refl ℝ (X₁ × X₂)))
    (DetFrame.append a₃ a₄ (LinearEquiv.refl ℝ (X₃ × X₄))) e with hv
  let iv : (Fin (Module.finrank ℝ X₁) ⊕ Fin (Module.finrank ℝ X₂)) ⊕
      (Fin (Module.finrank ℝ X₃) ⊕ Fin (Module.finrank ℝ X₄)) ≃ Fin (Module.finrank ℝ K) :=
    (Equiv.sumCongr (appendIndex (LinearEquiv.refl ℝ (X₁ × X₂)))
      (appendIndex (LinearEquiv.refl ℝ (X₃ × X₄)))).trans (appendIndex e)
  let iw : (Fin (Module.finrank ℝ X₁) ⊕ Fin (Module.finrank ℝ X₃)) ⊕
      (Fin (Module.finrank ℝ X₂) ⊕ Fin (Module.finrank ℝ X₄)) ≃ Fin (Module.finrank ℝ K) :=
    (Equiv.sumCongr (appendIndex (LinearEquiv.refl ℝ (X₁ × X₃)))
      (appendIndex (LinearEquiv.refl ℝ (X₂ × X₄)))).trans
      (appendIndex ((middleSwap X₁ X₂ X₃ X₄).trans e))
  let β := Equiv.sumSumSumComm (Fin (Module.finrank ℝ X₁)) (Fin (Module.finrank ℝ X₃))
    (Fin (Module.finrank ℝ X₂)) (Fin (Module.finrank ℝ X₄))
  have hvec : ∀ s, v (iv s) = w (iw (β.symm s)) := by
    rintro ((j | k) | (l | m))
    all_goals
      rw [hv, hw]
      change DetFrame.append _ _ e (appendIndex e _) =
        DetFrame.append _ _ ((middleSwap X₁ X₂ X₃ X₄).trans e)
          (appendIndex ((middleSwap X₁ X₂ X₃ X₄).trans e) _)
      rw [append_apply, append_apply]
    · change e ((_ : (X₁ × X₂) × (X₃ × X₄))) = e (middleSwap X₁ X₂ X₃ X₄ _)
      refine congrArg e ?_
      change (Basis.prod _ _) (Sum.inl (appendIndex _ (Sum.inl j)))
        = middleSwap X₁ X₂ X₃ X₄ ((Basis.prod _ _) (Sum.inl (appendIndex _ (Sum.inl j))))
      rw [prod_inl, prod_inl, append_apply_inl, append_apply_inl]
      rfl
    · change e ((_ : (X₁ × X₂) × (X₃ × X₄))) = e (middleSwap X₁ X₂ X₃ X₄ _)
      refine congrArg e ?_
      change (Basis.prod _ _) (Sum.inl (appendIndex _ (Sum.inr k)))
        = middleSwap X₁ X₂ X₃ X₄ ((Basis.prod _ _) (Sum.inr (appendIndex _ (Sum.inl k))))
      rw [prod_inl, prod_inr, append_apply_inr, append_apply_inl]
      rfl
    · change e ((_ : (X₁ × X₂) × (X₃ × X₄))) = e (middleSwap X₁ X₂ X₃ X₄ _)
      refine congrArg e ?_
      change (Basis.prod _ _) (Sum.inr (appendIndex _ (Sum.inl l)))
        = middleSwap X₁ X₂ X₃ X₄ ((Basis.prod _ _) (Sum.inl (appendIndex _ (Sum.inr l))))
      rw [prod_inr, prod_inl, append_apply_inl, append_apply_inr]
      rfl
    · change e ((_ : (X₁ × X₂) × (X₃ × X₄))) = e (middleSwap X₁ X₂ X₃ X₄ _)
      refine congrArg e ?_
      change (Basis.prod _ _) (Sum.inr (appendIndex _ (Sum.inr m)))
        = middleSwap X₁ X₂ X₃ X₄ ((Basis.prod _ _) (Sum.inr (appendIndex _ (Sum.inr m))))
      rw [prod_inr, prod_inr, append_apply_inr, append_apply_inr]
      rfl
  let π : Equiv.Perm (Fin (Module.finrank ℝ K)) := iv.symm.trans (β.symm.trans iw)
  have hvw : (v : Fin (Module.finrank ℝ K) → K) = w ∘ π := by
    funext i
    obtain ⟨s, rfl⟩ := iv.surjective i
    rw [hvec]
    change w (iw (β.symm s)) = w (iw (β.symm (iv.symm (iv s))))
    rw [iv.symm_apply_apply]
  have hrank : Module.finrank ℝ K = Module.finrank ℝ X₁ +
      ((Module.finrank ℝ X₂ + Module.finrank ℝ X₃) + Module.finrank ℝ X₄) := by
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
    omega
  let E : Fin (Module.finrank ℝ X₁) ⊕
      (Fin (Module.finrank ℝ X₂ + Module.finrank ℝ X₃) ⊕ Fin (Module.finrank ℝ X₄))
        ≃ Fin (Module.finrank ℝ K) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr hrank.symm))
  let σ : Equiv.Perm (Fin (Module.finrank ℝ X₂ + Module.finrank ℝ X₃)) :=
    finRotate _ ^ Module.finrank ℝ X₃
  have hσ : ∀ i, (σ i).val = (i.val + Module.finrank ℝ X₃) %
      (Module.finrank ℝ X₂ + Module.finrank ℝ X₃) := by
    have key : ∀ (N n : ℕ) (i : Fin N), ((finRotate N ^ n) i).val = (i.val + n) % N := by
      intro N n i
      cases N with
      | zero => exact i.elim0
      | succ N => exact finRotate_pow_val N n i
    exact fun i => key _ _ i
  let θ : Equiv.Perm (Fin (Module.finrank ℝ X₁) ⊕
      (Fin (Module.finrank ℝ X₂ + Module.finrank ℝ X₃) ⊕ Fin (Module.finrank ℝ X₄))) :=
    Equiv.Perm.sumCongr 1 (Equiv.Perm.sumCongr σ 1)
  have hX12 : Module.finrank ℝ (X₁ × X₂) = Module.finrank ℝ X₁ + Module.finrank ℝ X₂ :=
    Module.finrank_prod
  have hX13 : Module.finrank ℝ (X₁ × X₃) = Module.finrank ℝ X₁ + Module.finrank ℝ X₃ :=
    Module.finrank_prod
  have hπθ : π = E.permCongr θ := by
    refine Equiv.ext fun i => ?_
    obtain ⟨s, rfl⟩ := iv.surjective i
    have hπs : π (iv s) = iw (β.symm s) := by
      change iw (β.symm (iv.symm (iv s))) = _
      rw [iv.symm_apply_apply]
    have main : ∀ u, iv s = E u → iw (β.symm s) = E (θ u) → π (iv s) = E.permCongr θ (iv s) := by
      intro u h1 h2
      rw [hπs, Equiv.permCongr_apply, h1, E.symm_apply_apply]
      exact h2
    rcases s with (j | k) | (l | m)
    · exact main (Sum.inl j) (Fin.ext rfl) (Fin.ext rfl)
    · have hk := k.isLt
      refine main (Sum.inr (Sum.inl (Fin.castAdd _ k))) (Fin.ext rfl) (Fin.ext ?_)
      change Module.finrank ℝ (X₁ × X₃) + k.val
        = Module.finrank ℝ X₁ + (σ (Fin.castAdd (Module.finrank ℝ X₃) k)).val
      rw [hσ, hX13]
      change _ = _ + (k.val + Module.finrank ℝ X₃) % _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hl := l.isLt
      refine main (Sum.inr (Sum.inl (Fin.natAdd _ l))) (Fin.ext ?_) (Fin.ext ?_)
      · change Module.finrank ℝ (X₁ × X₂) + l.val
          = Module.finrank ℝ X₁ + (Module.finrank ℝ X₂ + l.val)
        rw [hX12, add_assoc]
      · change Module.finrank ℝ X₁ + l.val
          = Module.finrank ℝ X₁ + (σ (Fin.natAdd (Module.finrank ℝ X₂) l)).val
        rw [hσ]
        change _ = _ + (Module.finrank ℝ X₂ + l.val + Module.finrank ℝ X₃) % _
        rw [show Module.finrank ℝ X₂ + l.val + Module.finrank ℝ X₃
            = l.val + (Module.finrank ℝ X₂ + Module.finrank ℝ X₃) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    · refine main (Sum.inr (Sum.inr m)) (Fin.ext ?_) (Fin.ext ?_)
      · change Module.finrank ℝ (X₁ × X₂) + (Module.finrank ℝ X₃ + m.val)
          = Module.finrank ℝ X₁ + (Module.finrank ℝ X₂ + Module.finrank ℝ X₃ + m.val)
        rw [hX12]
        omega
      · change Module.finrank ℝ (X₁ × X₃) + (Module.finrank ℝ X₂ + m.val)
          = Module.finrank ℝ X₁ + (Module.finrank ℝ X₂ + Module.finrank ℝ X₃ + m.val)
        rw [hX13]
        omega
  have hsign : Equiv.Perm.sign π = (-1) ^ (Module.finrank ℝ X₂ * Module.finrank ℝ X₃) := by
    rw [hπθ, Equiv.Perm.sign_permCongr]
    change Equiv.Perm.sign (Equiv.Perm.sumCongr 1 (Equiv.Perm.sumCongr σ 1)) = _
    rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr, map_one, map_one, one_mul, mul_one]
    exact sign_shift rfl σ hσ
  rw [hvw, det_self_perm, hsign]
  simp

theorem push_append_compat {X Y X' Y' K K' : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
    [AddCommGroup K] [Module ℝ K] [AddCommGroup K'] [Module ℝ K'] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X'] [FiniteDimensional ℝ Y']
    [FiniteDimensional ℝ K] [FiniteDimensional ℝ K'] (e : (X × Y) ≃ₗ[ℝ] K)
    (e' : (X' × Y') ≃ₗ[ℝ] K') (ξ : X ≃ₗ[ℝ] X') (η : Y ≃ₗ[ℝ] Y') (ζ : K ≃ₗ[ℝ] K')
    (x : DetFrame.Frame X) (y : DetFrame.Frame Y) (h : ∀ p, ζ (e p) = e' (ξ p.1, η p.2)) :
    DetFrame.push (DetFrame.append x y e) ζ
      = DetFrame.append (DetFrame.push x ξ) (DetFrame.push y η) e' := by
  refine Basis.eq_of_apply_eq fun i => ?_
  obtain ⟨s, rfl⟩ := (appendIndex e').surjective i
  rw [append_apply]
  rcases s with j | k
  · obtain ⟨j, rfl⟩ := (finCongr ξ.finrank_eq).surjective j
    have hi : appendIndex e' (Sum.inl (finCongr ξ.finrank_eq j))
        = finCongr ζ.finrank_eq (appendIndex e (Sum.inl j)) := Fin.ext rfl
    rw [hi, push_apply, append_apply_inl, prod_inl, push_apply]
    exact (h _).trans (by rw [map_zero])
  · obtain ⟨k, rfl⟩ := (finCongr η.finrank_eq).surjective k
    have hi : appendIndex e' (Sum.inr (finCongr η.finrank_eq k))
        = finCongr ζ.finrank_eq (appendIndex e (Sum.inr k)) := by
      refine Fin.ext ?_
      change Module.finrank ℝ X' + k.val = Module.finrank ℝ X + k.val
      rw [ξ.finrank_eq]
    rw [hi, push_apply, append_apply_inr, prod_inr, push_apply]
    exact (h _).trans (by rw [map_zero])

theorem transport_frameIndependent {A A' C C' : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup A'] [Module ℝ A'] [AddCommGroup C] [Module ℝ C] [AddCommGroup C']
    [Module ℝ C'] [FiniteDimensional ℝ A] [FiniteDimensional ℝ A'] [FiniteDimensional ℝ C]
    [FiniteDimensional ℝ C'] (a a'' : DetFrame.Frame A) (c c'' : DetFrame.Frame C)
    (u : A ≃ₗ[ℝ] A') (v : C ≃ₗ[ℝ] C') (x : topRealForms A →ₗ[ℝ] topRealForms C) :
    DetFrame.transport a'' c'' u v x = DetFrame.transport a c u v x := by
  change (DetFrame.coord (DetFrame.push a'' u) (DetFrame.push c'' v)).symm
      (DetFrame.coord a'' c'' x)
    = (DetFrame.coord (DetFrame.push a u) (DetFrame.push c v)).symm (DetFrame.coord a c x)
  apply (DetFrame.coord (DetFrame.push a u) (DetFrame.push c v)).injective
  rw [LinearEquiv.apply_symm_apply,
    coord_frameChange (DetFrame.push a'' u) (DetFrame.push a u) (DetFrame.push c'' v)
      (DetFrame.push c v), LinearEquiv.apply_symm_apply, det_push, det_push,
    coord_frameChange a a'' c c'' x, smul_smul]
  have h : a.det a'' * c''.det c * (a''.det a * c.det c'') = 1 := by
    rw [mul_mul_mul_comm, det_frame_swap, det_frame_swap, one_mul]
  rw [h, one_smul]

theorem pair_frameIndependent {A A' A'' C C' C'' : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup A'] [Module ℝ A'] [AddCommGroup A''] [Module ℝ A''] [AddCommGroup C]
    [Module ℝ C] [AddCommGroup C'] [Module ℝ C'] [AddCommGroup C''] [Module ℝ C'']
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ A'] [FiniteDimensional ℝ A'']
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ C'] [FiniteDimensional ℝ C'']
    (a a'' : DetFrame.Frame A) (c c'' : DetFrame.Frame C) (a' a''' : DetFrame.Frame A')
    (c' c''' : DetFrame.Frame C') (u : (A × A') ≃ₗ[ℝ] A'') (v : (C × C') ≃ₗ[ℝ] C'')
    (x : topRealForms A →ₗ[ℝ] topRealForms C) (y : topRealForms A' →ₗ[ℝ] topRealForms C') :
    DetFrame.pair a'' c'' a''' c''' u v x y = DetFrame.pair a c a' c' u v x y := by
  have hA : (DetFrame.append a a' u).det (DetFrame.append a'' a''' u)
      = a.det a'' * a'.det a''' :=
    det_append_block ((LinearMap.fst ℝ A A') ∘ₗ u.symm.toLinearMap) u u (fun p => by simp)
      (fun p => by simp) (fun _ => rfl) a'' a a''' a'
  have hC : (DetFrame.append c'' c''' v).det (DetFrame.append c c' v)
      = c''.det c * c'''.det c' :=
    det_append_block ((LinearMap.fst ℝ C C') ∘ₗ v.symm.toLinearMap) v v (fun p => by simp)
      (fun p => by simp) (fun _ => rfl) c c'' c' c'''
  apply (DetFrame.coord (DetFrame.append a a' u) (DetFrame.append c c' v)).injective
  rw [coord_frameChange (DetFrame.append a'' a''' u) (DetFrame.append a a' u)
    (DetFrame.append c'' c''' v) (DetFrame.append c c' v)]
  unfold DetFrame.pair
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hA, hC,
    coord_frameChange a a'' c c'' x, coord_frameChange a' a''' c' c''' y]
  simp only [smul_eq_mul]
  have h1 := det_frame_swap a a''
  have h2 := det_frame_swap a' a'''
  have h3 := det_frame_swap c'' c
  have h4 := det_frame_swap c''' c'
  set s : ℝ := (-1) ^ ((Module.finrank ℝ A + Module.finrank ℝ C) * Module.finrank ℝ C')
  set X := DetFrame.coord a c x
  set Y := DetFrame.coord a' c' y
  calc a.det a'' * a'.det a''' * (c''.det c * c'''.det c') *
        (s * (a''.det a * c.det c'' * X) * (a'''.det a' * c'.det c''' * Y))
      = (a.det a'' * a''.det a) * (a'.det a''' * a'''.det a') * (c''.det c * c.det c'')
          * (c'''.det c' * c'.det c''') * (s * X * Y) := by ring
    _ = s * X * Y := by
        rw [h1, h2, h3, h4]
        ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

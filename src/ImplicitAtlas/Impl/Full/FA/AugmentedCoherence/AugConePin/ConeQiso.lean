import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# A five lemma for a square of mapping cones

Let `u : P ⟶ Q` and `a : F ⟶ G` be chain maps, and `θ : P^{• - k} ⟶ F`, `σ : Q^{• - k} ⟶ G`
quasi-isomorphisms with `θ ≫ a = u^{• - k} ≫ σ`.  Then `(x, y) ↦ (θ x, σ y)` induces an
isomorphism `H^0(cone u) ≃ H^k(mappingCone a)`.
-/

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

variable {R : Type} [CommRing R]

/-! ### Degree casts -/

/-- The identity `C^i → C^j` for equal degrees. -/
def castE (C : ComplexOf R) {i j : ℤ} (h : i = j) : C.X i →ₗ[R] C.X j :=
  (C.XIsoOfEq h).hom.hom

theorem castE_self (C : ComplexOf R) {i : ℤ} (h : i = i) (x : C.X i) : castE C h x = x := rfl

theorem castE_castE (C : ComplexOf R) {i j l : ℤ} (h : i = j) (h' : j = l) (x : C.X i) :
    castE C h' (castE C h x) = castE C (h.trans h') x := by
  subst h h'
  rfl

theorem castE_cancel (C : ComplexOf R) {i j : ℤ} (h : i = j) (h' : j = i) (x : C.X i) :
    castE C h' (castE C h x) = x := by
  subst h
  rfl

theorem castE_d (C : ComplexOf R) {i j i' j' : ℤ} (hi : i = i') (hj : j = j') (x : C.X i) :
    C.d i' j' (castE C hi x) = castE C hj (C.d i j x) := by
  subst hi hj
  rfl

theorem castE_map {C D : ComplexOf R} (f : C ⟶ D) {i j : ℤ} (h : i = j) (x : C.X i) :
    f.f j (castE C h x) = castE D h (f.f i x) := by
  subst h
  rfl

/-! ### Elements of a mapping cone -/

section Cone

variable {F G : ComplexOf R} (a : F ⟶ G)

/-- The element `(x, y)` of `mappingCone a` in degree `n`. -/
def ce (n m : ℤ) (h : m = n + 1) (x : F.X m) (y : G.X n) : (CochainComplex.mappingCone a).X n :=
  (CochainComplex.mappingCone.inl a).v m n (by omega) x +
    (CochainComplex.mappingCone.inr a).f n y

theorem ce_d (n m m' : ℤ) (h : m = n + 1) (h' : m' = m + 1) (x : F.X m) (y : G.X n) :
    (CochainComplex.mappingCone a).d n m (ce a n m h x y) =
      ce a m m' h' (-(F.d m m' x)) (a.f m x + G.d n m y) := by
  have h1 : (CochainComplex.mappingCone a).d n m
        ((CochainComplex.mappingCone.inl a).v m n (by omega) x) =
      (CochainComplex.mappingCone.inr a).f m (a.f m x) -
        (CochainComplex.mappingCone.inl a).v m' m (by omega) (F.d m m' x) := by
    rw [← ModuleCat.comp_apply,
      CochainComplex.mappingCone.inl_v_d a m n m' (by omega) (by omega)]
    rfl
  have h2 : (CochainComplex.mappingCone a).d n m ((CochainComplex.mappingCone.inr a).f n y) =
      (CochainComplex.mappingCone.inr a).f m (G.d n m y) := by
    rw [← ModuleCat.comp_apply, CochainComplex.mappingCone.inr_f_d, ModuleCat.comp_apply]
  unfold ce
  rw [map_add, h1, h2, map_neg, map_add]
  abel

theorem ce_surj (n m : ℤ) (h : m = n + 1) (z : (CochainComplex.mappingCone a).X n) :
    ∃ (x : F.X m) (y : G.X n), z = ce a n m h x y := by
  have hid := congrArg
    (fun f : (CochainComplex.mappingCone a).X n ⟶ (CochainComplex.mappingCone a).X n => f z)
    (CochainComplex.mappingCone.id_X a n m h.symm)
  exact ⟨_, _, hid.symm⟩

theorem ce_fst (n m : ℤ) (h : m = n + 1) (x : F.X m) (y : G.X n) :
    (CochainComplex.mappingCone.fst a).1.v n m h.symm (ce a n m h x y) = x := by
  unfold ce
  rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    CochainComplex.mappingCone.inl_v_fst_v a m n h.symm,
    CochainComplex.mappingCone.inr_f_fst_v a n m h.symm]
  exact add_zero x

theorem ce_snd (n m : ℤ) (h : m = n + 1) (x : F.X m) (y : G.X n) :
    (CochainComplex.mappingCone.snd a).v n n (add_zero n) (ce a n m h x y) = y := by
  unfold ce
  rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    CochainComplex.mappingCone.inl_v_snd_v a m n (by omega),
    CochainComplex.mappingCone.inr_f_snd_v a n]
  exact zero_add y

theorem ce_inj (n m : ℤ) (h : m = n + 1) (x x' : F.X m) (y y' : G.X n)
    (e : ce a n m h x y = ce a n m h x' y') : x = x' ∧ y = y' := by
  refine ⟨?_, ?_⟩
  · rw [← ce_fst a n m h x y, e, ce_fst]
  · rw [← ce_snd a n m h x y, e, ce_snd]

theorem ce_zero (n m : ℤ) (h : m = n + 1) : ce a n m h 0 0 = 0 := by
  unfold ce
  rw [map_zero, map_zero, add_zero]

theorem ce_sub (n m : ℤ) (h : m = n + 1) (x x' : F.X m) (y y' : G.X n) :
    ce a n m h x y - ce a n m h x' y' = ce a n m h (x - x') (y - y') := by
  unfold ce
  rw [map_sub, map_sub]
  abel

end Cone

/-! ### Elementwise quasi-isomorphisms -/

theorem qiso_surj {C D : ComplexOf R} (f : C ⟶ D) (hf : HA.isQuasiIso f) (l m n : ℤ)
    (hl : l + 1 = m) (hn : m + 1 = n) (z : D.X m) (hz : D.d m n z = 0) :
    ∃ (x : C.X m) (w : D.X l), C.d m n x = 0 ∧ z = f.f m x + D.d l m w := by
  obtain ⟨cz, hcz⟩ := LongExact.exists_cycle (C := D) m n hn z hz
  obtain ⟨h, hh⟩ := (hf m).2 (D.homologyπ m cz)
  obtain ⟨cx, hcx⟩ := LongExact.π_surjective (C := C) m h
  have hd : D.homologyπ m (cz - HomologicalComplex.cyclesMap f m cx) = 0 := by
    rw [map_sub, ← LongExact.map_π, hcx, hh, sub_self]
  obtain ⟨w, hw⟩ := (LongExact.π_eq_zero_iff l m hl _).1 hd
  refine ⟨C.iCycles m cx, w, LongExact.d_iCycles_apply _ _ _, ?_⟩
  rw [hw, map_sub, LongExact.iCycles_map, hcz]
  abel

theorem qiso_inj {C D : ComplexOf R} (f : C ⟶ D) (hf : HA.isQuasiIso f) (l m n : ℤ)
    (hl : l + 1 = m) (hn : m + 1 = n) (x : C.X m) (hx : C.d m n x = 0) (w : D.X l)
    (hw : f.f m x = D.d l m w) : ∃ x0 : C.X l, C.d l m x0 = x := by
  obtain ⟨cx, hcx⟩ := LongExact.exists_cycle (C := C) m n hn x hx
  have h0 : D.homologyπ m (HomologicalComplex.cyclesMap f m cx) = 0 := by
    refine (LongExact.π_eq_zero_iff l m hl _).2 ⟨w, ?_⟩
    rw [LongExact.iCycles_map, hcx, hw]
  rw [← LongExact.map_π] at h0
  have h1 : C.homologyπ m cx = 0 := (hf m).1 (by rw [h0, map_zero])
  obtain ⟨x0, hx0⟩ := (LongExact.π_eq_zero_iff l m hl _).1 h1
  exact ⟨x0, hx0.trans hcx⟩

/-! ### The five lemma on elements -/

section Five

variable {P Q F G : ComplexOf R} (u : P ⟶ Q) (a : F ⟶ G) (θ : P ⟶ F) (σ : Q ⟶ G)
  (hsq : θ ≫ a = u ≫ σ) (hθ : HA.isQuasiIso θ) (hσ : HA.isQuasiIso σ)

include hsq in
theorem sq_apply (m : ℤ) (z : P.X m) : a.f m (θ.f m z) = σ.f m (u.f m z) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply]
  exact congrArg (fun φ : P ⟶ G => φ.f m z) hsq

include hsq hθ hσ in
theorem five_surj (p n q r : ℤ) (hp : p + 1 = n) (hq : n + 1 = q) (hr : q + 1 = r)
    (x' : F.X q) (y' : G.X n) (hx : F.d q r x' = 0) (hxy : a.f q x' + G.d n q y' = 0) :
    ∃ (x : P.X q) (y : Q.X n) (b : F.X n) (c : G.X p),
      P.d q r x = 0 ∧ u.f q x + Q.d n q y = 0 ∧
      x' = θ.f q x - F.d n q b ∧ y' = σ.f n y + a.f n b + G.d p n c := by
  obtain ⟨x, b1, hx0, hb1⟩ := qiso_surj θ hθ n q r hq hr x' hx
  have hux : Q.d q r (u.f q x) = 0 := by rw [LongExact.u_d, hx0, map_zero]
  have hσux : σ.f q (u.f q x) = G.d n q (-(y' + a.f n b1)) := by
    have hx'' : θ.f q x = x' - F.d n q b1 := by rw [hb1]; abel
    rw [← sq_apply u a θ σ hsq, hx'', map_sub, ← LongExact.u_d, map_neg, map_add,
      eq_neg_of_add_eq_zero_left hxy]
    abel
  obtain ⟨y1, hy1⟩ := qiso_inj σ hσ n q r hq hr _ hux _ hσux
  have hz : G.d n q (y' + a.f n b1 + σ.f n y1) = 0 := by
    rw [map_add, map_add, LongExact.u_d a, LongExact.u_d σ, hy1, ← sq_apply u a θ σ hsq]
    have h1 : G.d n q y' = -(a.f q x') := eq_neg_of_add_eq_zero_right hxy
    have h2 : F.d n q b1 = x' - θ.f q x := by rw [hb1]; abel
    rw [h1, h2, map_sub]
    abel
  obtain ⟨y2, c, hy2, hc⟩ := qiso_surj σ hσ p n q hp hq _ hz
  refine ⟨x, y2 - y1, -b1, c, hx0, ?_, ?_, ?_⟩
  · rw [map_sub, hy2, hy1]
    abel
  · rw [map_neg, hb1]
    abel
  · have : y' = σ.f n y2 + G.d p n c - a.f n b1 - σ.f n y1 := by
      rw [← hc]; abel
    rw [this, map_sub, map_neg]
    abel

include hsq hθ hσ in
theorem five_inj (p n q r : ℤ) (hp : p + 1 = n) (hq : n + 1 = q) (hr : q + 1 = r)
    (x : P.X q) (y : Q.X n) (hx : P.d q r x = 0) (hxy : u.f q x + Q.d n q y = 0)
    (b : F.X n) (c : G.X p) (h1 : θ.f q x = -(F.d n q b))
    (h2 : σ.f n y = a.f n b + G.d p n c) :
    ∃ (x0 : P.X n) (y0 : Q.X p), x = -(P.d n q x0) ∧ y = u.f n x0 + Q.d p n y0 := by
  obtain ⟨x1, hx1⟩ := qiso_inj θ hθ n q r hq hr x hx (-b) (by rw [h1, map_neg])
  have hclosed : F.d n q (b + θ.f n x1) = 0 := by
    rw [map_add, LongExact.u_d θ, hx1, h1, add_neg_cancel]
  obtain ⟨x2, b2, hx2, hb2⟩ := qiso_surj θ hθ p n q hp hq _ hclosed
  have hx0 : x = -(P.d n q (x2 - x1)) := by
    rw [map_sub, hx2, hx1]
    abel
  have hclosed' : Q.d n q (y - u.f n (x2 - x1)) = 0 := by
    rw [map_sub, LongExact.u_d u]
    have h3 : P.d n q (x2 - x1) = -x := by rw [hx0, neg_neg]
    rw [h3, map_neg, sub_neg_eq_add, add_comm]
    exact hxy
  have hσ' : σ.f n (y - u.f n (x2 - x1)) = G.d p n (a.f p b2 + c) := by
    have h4 : b = θ.f n x2 + F.d p n b2 - θ.f n x1 := by rw [← hb2]; abel
    rw [map_sub, ← sq_apply u a θ σ hsq, h2, map_add, LongExact.u_d a, h4]
    simp only [map_add, map_sub]
    abel
  obtain ⟨y0, hy0⟩ := qiso_inj σ hσ p n q hp hq _ hclosed' _ hσ'
  refine ⟨x2 - x1, y0, hx0, ?_⟩
  rw [hy0]
  abel

end Five

/-! ### The induced isomorphism `H^k(mappingCone a) ≃ H^0(cone u)` -/

section Iso

variable (k : ℤ) {P Q F G : ComplexOf R} (u : P ⟶ Q) (a : F ⟶ G)
  (θ : shiftCx k P ⟶ F) (σ : shiftCx k Q ⟶ G)

/-- `x ↦ θ x` in degree `1` of `P`. -/
def θ1 : P.X (0 + 1) →ₗ[R] F.X (k + 1) :=
  (θ.f (k + 1)).hom ∘ₗ castE P (show (0 + 1 : ℤ) = k + 1 - k by omega)

/-- `y ↦ σ y` in degree `0` of `Q`. -/
def σ0 : Q.X 0 →ₗ[R] G.X k :=
  (σ.f k).hom ∘ₗ castE Q (show (0 : ℤ) = k - k by omega)

/-- `(x, y) ↦ (θ x, σ y)`. -/
def PsiX : (HA.cone u).X 0 →ₗ[R] (CochainComplex.mappingCone a).X k :=
  ((CochainComplex.mappingCone.inl a).v (k + 1) k (by omega)).hom ∘ₗ θ1 k θ ∘ₗ
      (LinearMap.fst R (P.X (0 + 1)) (Q.X 0)) +
    ((CochainComplex.mappingCone.inr a).f k).hom ∘ₗ σ0 k σ ∘ₗ
      (LinearMap.snd R (P.X (0 + 1)) (Q.X 0))

theorem PsiX_apply (x : P.X (0 + 1)) (y : Q.X 0) :
    PsiX k u a θ σ ((x, y) : P.X (0 + 1) × Q.X 0) = ce a k (k + 1) rfl (θ1 k θ x) (σ0 k σ y) :=
  rfl

variable (hsq : θ ≫ a = AugmentedFlow.shiftMap u k ≫ σ) (hθ : HA.isQuasiIso θ) (hσ : HA.isQuasiIso σ)

theorem closed_components (W : (HA.cone u).cycles 0) :
    ∃ (x : P.X (0 + 1)) (y : Q.X 0), (HA.cone u).iCycles 0 W = ((x, y) : P.X (0 + 1) × Q.X 0) ∧
      P.d (0 + 1) (0 + 1 + 1) x = 0 ∧ u.f (0 + 1) x + Q.d 0 (0 + 1) y = 0 := by
  obtain ⟨x, y, hxy⟩ : ∃ (x : P.X (0 + 1)) (y : Q.X 0),
      (HA.cone u).iCycles 0 W = ((x, y) : P.X (0 + 1) × Q.X 0) :=
    ⟨_, _, rfl⟩
  have hd : (HA.cone u).d 0 (0 + 1) ((HA.cone u).iCycles 0 W) = 0 :=
    LongExact.d_iCycles_apply _ _ _
  rw [hxy] at hd
  have hd' := (LongExact.cdiff u 0 x y).symm.trans hd
  have h1 := congrArg Prod.fst hd'
  have h2 := congrArg Prod.snd hd'
  exact ⟨x, y, hxy, neg_eq_zero.1 h1, h2⟩

theorem θ1_d (x : P.X (0 + 1)) :
    F.d (k + 1) (k + 1 + 1) (θ1 k θ x) =
      θ.f (k + 1 + 1) (castE P (show (0 + 1 + 1 : ℤ) = k + 1 + 1 - k by omega)
        (P.d (0 + 1) (0 + 1 + 1) x)) := by
  unfold θ1
  rw [LinearMap.comp_apply]
  refine (LongExact.u_d θ (k + 1) (k + 1 + 1) _).trans (congrArg _ ?_)
  exact castE_d P _ _ x

theorem σ0_d (y : Q.X 0) :
    G.d k (k + 1) (σ0 k σ y) =
      σ.f (k + 1) (castE Q (show (0 + 1 : ℤ) = k + 1 - k by omega) (Q.d 0 (0 + 1) y)) := by
  unfold σ0
  rw [LinearMap.comp_apply]
  refine (LongExact.u_d σ k (k + 1) _).trans (congrArg _ ?_)
  exact castE_d Q _ _ y

include hsq in
theorem a_θ1 (x : P.X (0 + 1)) :
    a.f (k + 1) (θ1 k θ x) =
      σ.f (k + 1) (castE Q (show (0 + 1 : ℤ) = k + 1 - k by omega) (u.f (0 + 1) x)) := by
  unfold θ1
  rw [LinearMap.comp_apply]
  refine (sq_apply (AugmentedFlow.shiftMap u k) a θ σ hsq (k + 1) _).trans (congrArg _ ?_)
  exact castE_map u _ x

include hsq in
theorem PsiX_closed (W : (HA.cone u).cycles 0) :
    (CochainComplex.mappingCone a).d k (k + 1) (PsiX k u a θ σ ((HA.cone u).iCycles 0 W)) = 0 := by
  obtain ⟨x, y, hW, hx, hxy⟩ := closed_components u W
  rw [hW, PsiX_apply, ce_d a k (k + 1) (k + 1 + 1) rfl rfl, θ1_d, hx, map_zero, map_zero,
    neg_zero, a_θ1 k u a θ σ hsq, σ0_d]
  refine (congrArg (ce a (k + 1) (k + 1 + 1) rfl 0) ?_).trans (ce_zero a _ _ _)
  exact (map_add _ _ _).symm.trans ((congrArg _ ((map_add _ _ _).symm.trans
    ((congrArg _ hxy).trans (map_zero _)))).trans (map_zero _))

/-- The map on cycles. -/
def PsiZ : (HA.cone u).cycles 0 →ₗ[R] (CochainComplex.mappingCone a).cycles k :=
  ((CochainComplex.mappingCone a).liftCycles
    (ModuleCat.ofHom (PsiX k u a θ σ ∘ₗ ((HA.cone u).iCycles 0).hom)) (k + 1) (by simp) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro W
      exact PsiX_closed k u a θ σ hsq W)).hom

theorem iCycles_PsiZ (W : (HA.cone u).cycles 0) :
    (CochainComplex.mappingCone a).iCycles k (PsiZ k u a θ σ hsq W) =
      PsiX k u a θ σ ((HA.cone u).iCycles 0 W) := by
  unfold PsiZ
  change (CochainComplex.mappingCone a).iCycles k
    ((CochainComplex.mappingCone a).liftCycles _ (k + 1) _ _ W) = _
  rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]
  rfl

include hθ hσ in
theorem Psi_surj (η : (CochainComplex.mappingCone a).homology k) :
    ∃ W : (HA.cone u).cycles 0,
      (CochainComplex.mappingCone a).homologyπ k (PsiZ k u a θ σ hsq W) = η := by
  obtain ⟨z, hz⟩ := LongExact.π_surjective (C := CochainComplex.mappingCone a) k η
  obtain ⟨x', y', hzz⟩ := ce_surj a k (k + 1) rfl ((CochainComplex.mappingCone a).iCycles k z)
  have hzd : (CochainComplex.mappingCone a).d k (k + 1)
      ((CochainComplex.mappingCone a).iCycles k z) = 0 := LongExact.d_iCycles_apply _ _ _
  rw [hzz, ce_d a k (k + 1) (k + 1 + 1) rfl rfl, ← ce_zero a (k + 1) (k + 1 + 1) rfl] at hzd
  obtain ⟨hx', hxy'⟩ := ce_inj a _ _ _ _ _ _ _ hzd
  rw [neg_eq_zero] at hx'
  obtain ⟨x, y, b, c, hx, hxy, ex, ey⟩ :=
    five_surj (AugmentedFlow.shiftMap u k) a θ σ hsq hθ hσ (k - 1) k (k + 1) (k + 1 + 1) (by omega) rfl rfl
      x' y' hx' hxy'
  obtain ⟨W1, hW1⟩ : ∃ W1 : P.X (0 + 1), W1 = castE P (show k + 1 - k = (0 + 1 : ℤ) by omega) x :=
    ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W2 : Q.X 0, W2 = castE Q (show k - k = (0 : ℤ) by omega) y := ⟨_, rfl⟩
  have hWd : (HA.cone u).d 0 (0 + 1) ((W1, W2) : P.X (0 + 1) × Q.X 0) = 0 := by
    refine (LongExact.cdiff u 0 W1 W2).trans (Prod.ext ?_ ?_)
    · change -(P.d (0 + 1) (0 + 1 + 1) W1) = 0
      rw [hW1, castE_d P (i := k + 1 - k) (j := k + 1 + 1 - k) _ (by omega)]
      exact neg_eq_zero.2 (by rw [show P.d (k + 1 - k) (k + 1 + 1 - k) x = 0 from hx, map_zero])
    · change u.f (0 + 1) W1 + Q.d 0 (0 + 1) W2 = 0
      rw [hW1, hW2, castE_map u,
        castE_d Q (i := k - k) (j := k + 1 - k) _ (by omega), ← map_add]
      exact (congrArg _ hxy).trans (map_zero _)
  obtain ⟨W, hW⟩ := LongExact.exists_cycle (C := HA.cone u) 0 (0 + 1) rfl
    ((W1, W2) : P.X (0 + 1) × Q.X 0) hWd
  refine ⟨W, ?_⟩
  have hθ1 : θ1 k θ W1 = θ.f (k + 1) x := by
    rw [hW1]
    exact congrArg _ (castE_cancel P _ _ x)
  have hσ0 : σ0 k σ W2 = σ.f k y := by
    rw [hW2]
    exact congrArg _ (castE_cancel Q _ _ y)
  have hdiff : (CochainComplex.mappingCone a).homologyπ k (z - PsiZ k u a θ σ hsq W) = 0 := by
    refine (LongExact.π_eq_zero_iff (k - 1) k (by omega) _).2 ⟨ce a (k - 1) k (by omega) b c, ?_⟩
    rw [map_sub, iCycles_PsiZ, hW, PsiX_apply, hθ1, hσ0, hzz, ce_sub,
      ce_d a (k - 1) k (k + 1) (by omega) rfl]
    congr 1
    · rw [ex]; abel
    · rw [ey]; abel
  rw [map_sub, sub_eq_zero] at hdiff
  rw [← hdiff, hz]

include hθ hσ in
theorem Psi_inj (W : (HA.cone u).cycles 0)
    (h0 : (CochainComplex.mappingCone a).homologyπ k (PsiZ k u a θ σ hsq W) = 0) :
    (HA.cone u).homologyπ 0 W = 0 := by
  obtain ⟨t, ht⟩ := (LongExact.π_eq_zero_iff (k - 1) k (by omega) _).1 h0
  obtain ⟨b, c, rfl⟩ := ce_surj a (k - 1) k (by omega) t
  obtain ⟨W1, W2, hW, hx, hxy⟩ := closed_components u W
  rw [iCycles_PsiZ, hW, PsiX_apply, ce_d a (k - 1) k (k + 1) (by omega) rfl] at ht
  obtain ⟨e1, e2⟩ := ce_inj a _ _ _ _ _ _ _ ht
  obtain ⟨x, hxW⟩ : ∃ x : (shiftCx k P).X (k + 1),
      x = castE P (show (0 + 1 : ℤ) = k + 1 - k by omega) W1 := ⟨_, rfl⟩
  obtain ⟨y, hyW⟩ : ∃ y : (shiftCx k Q).X k,
      y = castE Q (show (0 : ℤ) = k - k by omega) W2 := ⟨_, rfl⟩
  have hxd : (shiftCx k P).d (k + 1) (k + 1 + 1) x = 0 := by
    rw [hxW]
    refine (castE_d P (i := 0 + 1) (j := 0 + 1 + 1) _ (by omega) W1).trans ?_
    rw [hx, map_zero]
  have hxyd : (AugmentedFlow.shiftMap u k).f (k + 1) x + (shiftCx k Q).d k (k + 1) y = 0 := by
    rw [hxW, hyW]
    change u.f (k + 1 - k) (castE P _ W1) + Q.d (k - k) (k + 1 - k) (castE Q _ W2) = 0
    rw [castE_map u, castE_d Q (i := 0) (j := 0 + 1) _ (by omega), ← map_add, hxy, map_zero]
  have hθx : θ.f (k + 1) x = -(F.d k (k + 1) b) := by
    rw [hxW]; exact e1.symm
  have hσy : σ.f k y = a.f k b + G.d (k - 1) k c := by
    rw [hyW]; exact e2.symm
  obtain ⟨x0, y0, hx0, hy0⟩ :=
    five_inj (AugmentedFlow.shiftMap u k) a θ σ hsq hθ hσ (k - 1) k (k + 1) (k + 1 + 1) (by omega) rfl rfl
      x y hxd hxyd b c hθx hσy
  obtain ⟨a0, ha0⟩ : ∃ a0 : P.X (-1 + 1), a0 = castE P (show k - k = (-1 + 1 : ℤ) by omega) x0 :=
    ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0 : Q.X (-1), b0 = castE Q (show k - 1 - k = (-1 : ℤ) by omega) y0 :=
    ⟨_, rfl⟩
  refine (LongExact.π_eq_zero_iff (-1) 0 (by omega) _).2
    ⟨((a0, b0) : P.X (-1 + 1) × Q.X (-1)), ?_⟩
  rw [hW]
  refine (LongExact.cdiff u (-1) a0 b0).trans (Prod.ext ?_ ?_)
  · change -(P.d (-1 + 1) (-1 + 1 + 1) a0) = W1
    have h1 : W1 = castE P (show k + 1 - k = (0 + 1 : ℤ) by omega) x := by
      rw [hxW, castE_castE, castE_self]
    rw [h1, hx0, map_neg, ha0,
      castE_d P (i := k - k) (j := k + 1 - k) _ (by omega : k + 1 - k = (-1 + 1 + 1 : ℤ))]
    rfl
  · change u.f (-1 + 1) a0 + Q.d (-1) (-1 + 1) b0 = W2
    have h2 : W2 = castE Q (show k - k = (0 : ℤ) by omega) y := by
      rw [hyW, castE_castE, castE_self]
    rw [h2, hy0, map_add, ha0, hb0, castE_map u,
      castE_d Q (i := k - 1 - k) (j := k - k) _ (by omega : k - k = (-1 + 1 : ℤ))]
    rfl

include hθ hσ in
theorem Psi_of_boundary (W : (HA.cone u).cycles 0) (h0 : (HA.cone u).homologyπ 0 W = 0) :
    (CochainComplex.mappingCone a).homologyπ k (PsiZ k u a θ σ hsq W) = 0 := by
  obtain ⟨t, ht⟩ := (LongExact.π_eq_zero_iff (-1) 0 (by omega) _).1 h0
  obtain ⟨a0, b0, rfl⟩ : ∃ (a0 : P.X (-1 + 1)) (b0 : Q.X (-1)),
      t = ((a0, b0) : P.X (-1 + 1) × Q.X (-1)) := ⟨_, _, rfl⟩
  obtain ⟨W1, W2, hW, -, -⟩ := closed_components u W
  rw [hW] at ht
  have ht' := (LongExact.cdiff u (-1) a0 b0).symm.trans ht
  have h1 : -(P.d (-1 + 1) (-1 + 1 + 1) a0) = W1 := congrArg Prod.fst ht'
  have h2 : u.f (-1 + 1) a0 + Q.d (-1) (-1 + 1) b0 = W2 := congrArg Prod.snd ht'
  obtain ⟨x0, hx0⟩ : ∃ x0 : (shiftCx k P).X k,
      x0 = castE P (show (-1 + 1 : ℤ) = k - k by omega) a0 := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0 : (shiftCx k Q).X (k - 1),
      y0 = castE Q (show (-1 : ℤ) = k - 1 - k by omega) b0 := ⟨_, rfl⟩
  refine (LongExact.π_eq_zero_iff (k - 1) k (by omega) _).2
    ⟨ce a (k - 1) k (by omega) (θ.f k x0) (σ.f (k - 1) y0), ?_⟩
  rw [iCycles_PsiZ, hW, PsiX_apply, ce_d a (k - 1) k (k + 1) (by omega) rfl]
  congr 1
  · have h3 : F.d k (k + 1) (θ.f k x0) = θ.f (k + 1) ((shiftCx k P).d k (k + 1) x0) :=
      LongExact.u_d θ _ _ _
    have h4 : (shiftCx k P).d k (k + 1) x0 =
        castE P (show (-1 + 1 + 1 : ℤ) = k + 1 - k by omega) (P.d (-1 + 1) (-1 + 1 + 1) a0) := by
      rw [hx0]
      exact castE_d P (i := -1 + 1) (j := -1 + 1 + 1) _ (by omega) a0
    rw [h3, h4]
    exact (map_neg _ _).symm.trans (congrArg _ ((map_neg _ _).symm.trans (congrArg _ h1)))
  · have h3 : G.d (k - 1) k (σ.f (k - 1) y0) = σ.f k ((shiftCx k Q).d (k - 1) k y0) :=
      LongExact.u_d σ _ _ _
    have h4 : (shiftCx k Q).d (k - 1) k y0 =
        castE Q (show (-1 + 1 : ℤ) = k - k by omega) (Q.d (-1) (-1 + 1) b0) := by
      rw [hy0]
      exact castE_d Q (i := -1) (j := -1 + 1) _ (by omega) b0
    have h5 : a.f k (θ.f k x0) =
        σ.f k (castE Q (show (-1 + 1 : ℤ) = k - k by omega) (u.f (-1 + 1) a0)) := by
      rw [sq_apply (AugmentedFlow.shiftMap u k) a θ σ hsq]
      refine congrArg _ ?_
      rw [hx0]
      exact castE_map u _ a0
    rw [h3, h4, h5]
    exact (map_add _ _ _).symm.trans (congrArg _ ((map_add _ _ _).symm.trans (congrArg _ h2)))

include hsq hθ hσ in
/-- The five lemma, packaged: `H^k(mappingCone a) ≃ H^0(cone u)` compatibly with `(θ, σ)`. -/
theorem cone_equiv :
    ∃ e : (CochainComplex.mappingCone a).homology k ≃ₗ[R] (HA.cone u).homology 0,
      (∀ W : (HA.cone u).cycles 0, ∃ z : (CochainComplex.mappingCone a).cycles k,
        (CochainComplex.mappingCone a).iCycles k z =
            PsiX k u a θ σ ((HA.cone u).iCycles 0 W) ∧
          e ((CochainComplex.mappingCone a).homologyπ k z) = (HA.cone u).homologyπ 0 W) ∧
      (∀ η : (CochainComplex.mappingCone a).homology k,
        ∃ (W : (HA.cone u).cycles 0) (z : (CochainComplex.mappingCone a).cycles k),
          (CochainComplex.mappingCone a).iCycles k z =
              PsiX k u a θ σ ((HA.cone u).iCycles 0 W) ∧
            (CochainComplex.mappingCone a).homologyπ k z = η) := by
  let Ψ : (HA.cone u).cycles 0 →ₗ[R] (CochainComplex.mappingCone a).homology k :=
    ((CochainComplex.mappingCone a).homologyπ k).hom ∘ₗ PsiZ k u a θ σ hsq
  let π : (HA.cone u).cycles 0 →ₗ[R] (HA.cone u).homology 0 := ((HA.cone u).homologyπ 0).hom
  have hΨ : Function.Surjective Ψ := fun η => Psi_surj k u a θ σ hsq hθ hσ η
  have hπ : Function.Surjective π := LongExact.π_surjective (C := HA.cone u) 0
  have hker : LinearMap.ker Ψ = LinearMap.ker π := by
    ext W
    exact ⟨fun h => Psi_inj k u a θ σ hsq hθ hσ W h,
      fun h => Psi_of_boundary k u a θ σ hsq hθ hσ W h⟩
  let e := (Ψ.quotKerEquivOfSurjective hΨ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (π.quotKerEquivOfSurjective hπ))
  have he : ∀ W, e (Ψ W) = π W := by
    intro W
    have h1 : (Ψ.quotKerEquivOfSurjective hΨ).symm (Ψ W) = Submodule.Quotient.mk W := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (π.quotKerEquivOfSurjective hπ) (Submodule.quotEquivOfEq _ _ hker
      ((Ψ.quotKerEquivOfSurjective hΨ).symm (Ψ W))) = π W
    rw [h1]
    rfl
  refine ⟨e, fun W => ⟨PsiZ k u a θ σ hsq W, iCycles_PsiZ k u a θ σ hsq W, he W⟩, fun η => ?_⟩
  obtain ⟨W, hW⟩ := hΨ η
  exact ⟨W, PsiZ k u a θ σ hsq W, iCycles_PsiZ k u a θ σ hsq W, hW⟩

end Iso

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

end

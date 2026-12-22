import ImplicitAtlas.Specs.CechHorizontal

/-! Pardon, Definition A.4.10 (A.4.6). Totalization for one finite compact cover. -/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KPresheaf X)

/-- Only columns strictly below n can contribute. -/
abbrev CechGraded (q : ℤ) := (p : ℕ) → CechColumn C F p (q - (p : ℤ))

theorem cechColumn_high (p : ℕ) (i : ℤ) (hp : n ≤ p) (x : CechColumn C F p i) :
    x = 0 := by
  funext T
  have h := Finset.card_le_univ T.val
  rw [Fintype.card_fin, T.property] at h
  omega

/-- Horizontal map with an explicit identification of internal degrees. -/
private def hStep (p : ℕ) {i j : ℤ} (e : i = j) :
    CechColumn C F p i →ₗ[ℚ] CechColumn C F (p+1) j := by
  subst j
  exact cechHorizontal C F p i

private theorem hStep_apply (p : ℕ) {i j : ℤ} (e : i = j) (x : CechColumn C F p i) :
    hStep C F p e x =
      cast (congrArg (CechColumn C F (p+1)) e) (cechHorizontal C F p i x) := by
  subst j
  rfl

private theorem hStep_sq (p : ℕ) {i j k : ℤ} (e : i = j) (e' : j = k)
    (x : CechColumn C F p i) :
    hStep C F (p+1) e' (hStep C F p e x) = 0 := by
  subst k
  subst j
  exact cechHorizontal_sq C F p i x

/-- Internal differential with the sign of its column. -/
private def vStep (p : ℕ) (i j : ℤ) : CechColumn C F p i →ₗ[ℚ] CechColumn C F p j where
  toFun x T := ((-1 : ℚ)^p) • (F.obj (C.overlap T.val)).d i j (x T)
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add, smul_add]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
    exact smul_comm _ _ _

private theorem vStep_sq (p : ℕ) (i j k : ℤ) (x : CechColumn C F p i) :
    vStep C F p j k (vStep C F p i j x) = 0 := by
  funext T
  simp only [vStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_smul,
    ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  change ((-1 : ℚ)^p) • (((-1 : ℚ)^p) • (0 : (F.obj (C.overlap T.val)).X k)) = 0
  rw [smul_zero, smul_zero]

private theorem face_comm (S T : Finset (Fin n)) (h : S ⊆ T) (i j : ℤ)
    (z : (F.obj (C.overlap S)).X i) :
    (F.obj (C.overlap T)).d i j ((C.faceRes F S T h).f i z) =
      (C.faceRes F S T h).f j ((F.obj (C.overlap S)).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

private theorem mixed (p : ℕ) {i i' j j' : ℤ} (e : i = i') (e' : j = j')
    (x : CechColumn C F p i) :
    vStep C F (p+1) i' j' (hStep C F p e x) +
      hStep C F p e' (vStep C F p i j x) = 0 := by
  subst i'
  subst j'
  funext T
  simp only [Pi.add_apply, Pi.zero_apply, hStep, vStep, cechHorizontal, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, face_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro a _
  rw [smul_smul, smul_smul, ← add_smul, pow_succ]
  ring_nf
  simp

private def hor (q : ℤ) : CechGraded C F q →ₗ[ℚ] CechGraded C F (q+1) :=
  LinearMap.pi fun p => match p with
    | 0 => 0
    | p+1 => (hStep C F p (i := q - (p : ℤ)) (j := q+1 - ((p+1 : ℕ) : ℤ))
        (by omega)).comp (LinearMap.proj p)

private def ver (q : ℤ) : CechGraded C F q →ₗ[ℚ] CechGraded C F (q+1) :=
  LinearMap.pi fun p => (vStep C F p (q - p) (q+1 - p)).comp (LinearMap.proj p)

private theorem hor_zero (q : ℤ) (x : CechGraded C F q) : hor C F q x 0 = 0 := rfl

private theorem hor_succ (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    hor C F q x (p+1) = hStep C F p (j := q+1 - ((p+1 : ℕ) : ℤ))
      (i := q - (p : ℤ)) (by omega) (x p) := rfl

private theorem ver_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    ver C F q x p = vStep C F p (q-p) (q+1-p) (x p) := rfl

/-- Total differential with the horizontal direction first. -/
def cechD (q : ℤ) : CechGraded C F q →ₗ[ℚ] CechGraded C F (q+1) := hor C F q + ver C F q

theorem cechD_sq (q : ℤ) (x : CechGraded C F q) :
    cechD C F (q+1) (cechD C F q x) = 0 := by
  have hh : hor C F (q+1) (hor C F q x) = 0 := by
    funext p
    match p with
    | 0 => exact hor_zero C F _ _
    | 1 => rw [hor_succ, hor_zero, map_zero, Pi.zero_apply]
    | p+2 => rw [hor_succ, hor_succ, hStep_sq, Pi.zero_apply]
  have vv : ver C F (q+1) (ver C F q x) = 0 := by
    funext p
    rw [ver_apply, ver_apply, vStep_sq, Pi.zero_apply]
  simp only [cechD, LinearMap.add_apply, map_add, hh, vv, zero_add, add_zero]
  funext p
  cases p with
  | zero => rw [Pi.add_apply, ver_apply, hor_zero, hor_zero, map_zero, add_zero, Pi.zero_apply]
  | succ p =>
    rw [Pi.add_apply, ver_apply, hor_succ, hor_succ, ver_apply, Pi.zero_apply]
    apply mixed

theorem cechD_zero (q : ℤ) (x : CechGraded C F q) (T : {T : Finset (Fin n) // T.card = 0+1}) :
    cechD C F q x 0 T =
      (F.obj (C.overlap T.val)).d (q - (0 : ℕ)) (q+1 - (0 : ℕ)) (x 0 T) := by
  rw [cechD, LinearMap.add_apply, Pi.add_apply, hor_zero, zero_add (ver C F q x 0), ver_apply]
  simp only [vStep, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul]

theorem cechD_succ (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    cechD C F q x (p+1) =
      cast (congrArg (CechColumn C F (p+1))
        (show q - (p : ℤ) = q + 1 - ((p+1 : ℕ) : ℤ) by omega))
        (cechHorizontal C F p (q - (p : ℤ)) (x p)) +
      fun T => ((-1 : ℚ) ^ (p+1)) •
        (F.obj (C.overlap T.val)).d (q - ((p+1 : ℕ) : ℤ)) (q + 1 - ((p+1 : ℕ) : ℤ))
          (x (p+1) T) := by
  rw [cechD, LinearMap.add_apply, Pi.add_apply, hor_succ, hStep_apply, ver_apply]
  rfl

/-- The complex inside the cohomology in Pardon (A.4.6), before refinement. -/
def cechTotal : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  CochainComplex.of (fun q => ModuleCat.of ℚ (CechGraded C F q))
    (fun q => ModuleCat.ofHom (cechD C F q)) (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact cechD_sq C F q x)

theorem cechTotal_d (q : ℤ) :
    (cechTotal C F).d q (q+1) = ModuleCat.ofHom (cechD C F q) :=
  CochainComplex.of_d _ _ _ q

end ImplicitAtlas
end

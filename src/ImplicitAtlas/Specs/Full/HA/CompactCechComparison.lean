import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent

open CategoryTheory
open scoped DirectSum
noncomputable section
namespace ImplicitAtlas.Full.HA
namespace CompactCech

/-- Contravariant restriction from a face to a larger index set, for a complex of K-presheaves
over an arbitrary commutative ring. -/
def compactFaceRes {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KComplex R X) (S T : Finset (Fin n)) (h : S ⊆ T) :
    F.obj (C.overlap S) ⟶ F.obj (C.overlap T) :=
  F.res _ _ (C.overlap_antitone h)

section
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KComplex R X) (p : ℕ) (i : ℤ)

/-- The finite product model of the direct sum in bidegree (p,i). -/
abbrev CechColumn :=
  (S : {S : Finset (Fin n) // S.card = p + 1}) → (F.obj (C.overlap S.val)).X i

private def faceSign (R : Type) [CommRing R] {n : ℕ} (T : Finset (Fin n)) (a : Fin n) : R :=
  (-1 : R) ^ (T.filter (fun b => b < a)).card

/-- The alternating sum of restrictions to the intersection indexed by T. -/
def cechHorizontal : CechColumn C F p i →ₗ[R] CechColumn C F (p+1) i where
  toFun x T := ∑ a : ↥T.val, faceSign R T.val a.val •
    (compactFaceRes C F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
      (x ⟨T.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩)
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem faceSign_lt {T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T) (h : a < b) :
    faceSign R T a * faceSign R (T.erase a) b + faceSign R T b * faceSign R (T.erase b) a = 0 := by
  have e := Finset.card_erase_add_one
    (show a ∈ T.filter (fun c => c < b) from Finset.mem_filter.mpr ⟨ha, h⟩)
  have h' : b ∉ T.filter (fun c => c < a) :=
    fun hb => (not_lt_of_gt h) (Finset.mem_filter.mp hb).2
  unfold faceSign
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_not_mem h', ← e, pow_succ]
  ring

private theorem faceSign_cancel {T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T)
    (hb : b ∈ T.erase a) :
    faceSign R T a * faceSign R (T.erase a) b + faceSign R T b * faceSign R (T.erase b) a = 0 := by
  obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
  rcases lt_or_gt_of_ne hne with h | h
  · rw [add_comm]
    exact faceSign_lt hb' h
  · exact faceSign_lt ha h

private abbrev PairOfFaces (T : Finset (Fin n)) := (a : ↥T) × ↥(T.erase a.val)

private def swapFaces {T : Finset (Fin n)} (ab : PairOfFaces T) : PairOfFaces T :=
  ⟨⟨ab.2.val, (Finset.mem_erase.mp ab.2.property).2⟩,
   ⟨ab.1.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ab.2.property).1.symm,
    ab.1.property⟩⟩⟩

private theorem pair_cancel {T : Finset (Fin n)} {M : Type} [AddCommMonoid M]
    (f : (a : ↥T) → ↥(T.erase a.val) → M)
    (cancel : ∀ ab : PairOfFaces T, f ab.1 ab.2 + f (swapFaces ab).1 (swapFaces ab).2 = 0) :
    ∑ a : ↥T, ∑ b : ↥(T.erase a.val), f a b = 0 := by
  rw [Finset.sum_sigma' Finset.univ (fun a : ↥T => (Finset.univ : Finset ↥(T.erase a.val))) f]
  apply Finset.sum_involution (fun ab _ => swapFaces ab)
  · exact fun ab _ => cancel ab
  · intro ab _ _ he
    exact (Finset.mem_erase.mp ab.2.property).1
      (congrArg (fun u : PairOfFaces T => u.1.val) he)
  · intro ab _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intros
    rfl

private theorem restrict_twice (S U T : Finset (Fin n)) (h : S ⊆ U)
    (k : U ⊆ T) (z : (F.obj (C.overlap S)).X i) :
    (compactFaceRes C F U T k).f i ((compactFaceRes C F S U h).f i z) =
      (compactFaceRes C F S T (h.trans k)).f i z := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
  unfold compactFaceRes
  rw [F.res_comp]

private theorem restrict_congr (x : CechColumn C F p i) (S U T : Finset (Fin n))
    (h : S ⊆ T) (k : U ⊆ T) (hs : S.card = p + 1) (hu : U.card = p + 1)
    (e : S = U) :
    (compactFaceRes C F S T h).f i (x ⟨S, hs⟩) = (compactFaceRes C F U T k).f i (x ⟨U, hu⟩) := by
  subst U
  rfl

/-- Each codimension-two face occurs with the two opposite incidence signs. -/
theorem cechHorizontal_sq (x : CechColumn C F p i) :
    cechHorizontal C F (p+1) i (cechHorizontal C F p i x) = 0 := by
  funext T
  simp only [cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_sum,
    Finset.smul_sum, map_smul, smul_smul, restrict_twice]
  apply pair_cancel
  intro ab
  dsimp only [swapFaces]
  rw [restrict_congr C F p i x _ _ T.val _ _ _ _ Finset.erase_right_comm,
    ← add_smul, faceSign_cancel ab.1.property ab.2.property, zero_smul]
end

section
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KComplex R X)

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
    CechColumn C F p i →ₗ[R] CechColumn C F (p+1) j := by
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
private def vStep (p : ℕ) (i j : ℤ) : CechColumn C F p i →ₗ[R] CechColumn C F p j where
  toFun x T := ((-1 : R)^p) • (F.obj (C.overlap T.val)).d i j (x T)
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
  change ((-1 : R)^p) • (((-1 : R)^p) • (0 : (F.obj (C.overlap T.val)).X k)) = 0
  rw [smul_zero, smul_zero]

private theorem face_comm (S T : Finset (Fin n)) (h : S ⊆ T) (i j : ℤ)
    (z : (F.obj (C.overlap S)).X i) :
    (F.obj (C.overlap T)).d i j ((compactFaceRes C F S T h).f i z) =
      (compactFaceRes C F S T h).f j ((F.obj (C.overlap S)).d i j z) := by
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

private def hor (q : ℤ) : CechGraded C F q →ₗ[R] CechGraded C F (q+1) :=
  LinearMap.pi fun p => match p with
    | 0 => 0
    | p+1 => (hStep C F p (i := q - (p : ℤ)) (j := q+1 - ((p+1 : ℕ) : ℤ))
        (by omega)).comp (LinearMap.proj p)

private def ver (q : ℤ) : CechGraded C F q →ₗ[R] CechGraded C F (q+1) :=
  LinearMap.pi fun p => (vStep C F p (q - p) (q+1 - p)).comp (LinearMap.proj p)

private theorem hor_zero (q : ℤ) (x : CechGraded C F q) : hor C F q x 0 = 0 := rfl

private theorem hor_succ (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    hor C F q x (p+1) = hStep C F p (j := q+1 - ((p+1 : ℕ) : ℤ))
      (i := q - (p : ℤ)) (by omega) (x p) := rfl

private theorem ver_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    ver C F q x p = vStep C F p (q-p) (q+1-p) (x p) := rfl

/-- Total differential with the horizontal direction first. -/
def cechD (q : ℤ) : CechGraded C F q →ₗ[R] CechGraded C F (q+1) := hor C F q + ver C F q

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
      fun T => ((-1 : R) ^ (p+1)) •
        (F.obj (C.overlap T.val)).d (q - ((p+1 : ℕ) : ℤ)) (q + 1 - ((p+1 : ℕ) : ℤ))
          (x (p+1) T) := by
  rw [cechD, LinearMap.add_apply, Pi.add_apply, hor_succ, hStep_apply, ver_apply]
  rfl

/-- The complex inside the cohomology in Pardon (A.4.6), before refinement. -/
def compactTotal : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun q => ModuleCat.of R (CechGraded C F q))
    (fun q => ModuleCat.ofHom (cechD C F q)) (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact cechD_sq C F q x)

theorem cechTotal_d (q : ℤ) :
    (compactTotal C F).d q (q+1) = ModuleCat.ofHom (cechD C F q) :=
  CochainComplex.of_d _ _ _ q
end

section
variable {R : Type} [CommRing R] {n m : ℕ} (f : Fin m → Fin n)

/-- The sign `(-1)^(number of inversions of f on T)` of the standard refinement of the
ordered simplex `T`. -/
def refineSign (R : Type) [CommRing R] {n m : ℕ} (f : Fin m → Fin n) (T : Finset (Fin m)) : R :=
  (-1 : R) ^ ((T ×ˢ T).filter (fun ab => ab.1 < ab.2 ∧ f ab.2 < f ab.1)).card

namespace RefineSignAux

/-- Indicator of an inversion of `f`. -/
def inv1 (x y : Fin m) : ℕ := if x < y ∧ f y < f x then 1 else 0

/-- The number of inversions of `f` on `T`, as a double sum. -/
def invSum (T : Finset (Fin m)) : ℕ := ∑ x ∈ T, ∑ y ∈ T, inv1 f x y

theorem card_inv_eq (T : Finset (Fin m)) :
    ((T ×ˢ T).filter (fun ab => ab.1 < ab.2 ∧ f ab.2 < f ab.1)).card = invSum f T := by
  rw [Finset.card_filter, Finset.sum_product]
  rfl

theorem refineSign_eq (T : Finset (Fin m)) : refineSign R f T = (-1 : R) ^ invSum f T := by
  unfold refineSign
  rw [card_inv_eq]

theorem neg_one_pow_congr {j k : ℕ} (h : j % 2 = k % 2) : (-1 : R) ^ j = (-1) ^ k := by
  rw [neg_one_pow_eq_pow_mod_two (n := j), neg_one_pow_eq_pow_mod_two (n := k), h]

theorem invSum_insert {a : Fin m} {T : Finset (Fin m)} (ha : a ∉ T) :
    invSum f (insert a T) = invSum f T + ∑ y ∈ T, inv1 f a y + ∑ x ∈ T, inv1 f x a := by
  have h0 : inv1 f a a = 0 := by simp [inv1]
  simp only [invSum, Finset.sum_insert ha, Finset.sum_add_distrib, h0]
  ring

theorem invSum_erase {a : Fin m} {T : Finset (Fin m)} (ha : a ∈ T) :
    invSum f T = invSum f (T.erase a) + ∑ y ∈ T.erase a, inv1 f a y +
      ∑ x ∈ T.erase a, inv1 f x a := by
  have := invSum_insert f (Finset.not_mem_erase a T)
  rwa [Finset.insert_erase ha] at this

/-- Removing one point changes the sign by the position of the point and the position of its
image. -/
theorem sign_erase {a : Fin m} {T : Finset (Fin m)} (ha : a ∈ T)
    (hinj : ∀ x ∈ T, x ≠ a → f x ≠ f a) :
    (-1 : R) ^ invSum f T =
      (-1) ^ invSum f (T.erase a) * (-1) ^ (T.filter (fun b => b < a)).card *
        (-1) ^ (T.filter (fun c => f c < f a)).card := by
  have hp : (T.filter (fun b => b < a)).card = ∑ x ∈ T.erase a, (if x < a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase T _ ha]
    simp
  have hq : (T.filter (fun c => f c < f a)).card =
      ∑ x ∈ T.erase a, (if f x < f a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase T _ ha]
    simp
  have heven : 2 ∣ ∑ x ∈ T.erase a,
      (inv1 f a x + inv1 f x a + (if x < a then 1 else 0) + (if f x < f a then 1 else 0)) := by
    refine Finset.dvd_sum fun x hx => ?_
    have hxa : x ≠ a := Finset.ne_of_mem_erase hx
    have hfx : f x ≠ f a := hinj x (Finset.mem_of_mem_erase hx) hxa
    simp only [inv1, Fin.lt_def]
    have hfx' : (f x).val ≠ (f a).val := fun h => hfx (Fin.ext h)
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib] at heven
  rw [← pow_add, ← pow_add, hp, hq, invSum_erase f ha]
  refine neg_one_pow_congr ?_
  omega

/-- Two colliding points of `T` give opposite contributions when either is removed. -/
theorem sign_pair {a b : Fin m} {T : Finset (Fin m)} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hfab : f a = f b) (hinj : ∀ x ∈ T, x ≠ a → x ≠ b → f x ≠ f a) :
    (-1 : R) ^ (T.filter (fun c => c < a)).card * refineSign R f (T.erase a) +
      (-1 : R) ^ (T.filter (fun c => c < b)).card * refineSign R f (T.erase b) = 0 := by
  have hba : b ≠ a := ne_of_gt hab
  have hbT : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
  have haT : a ∈ T.erase b := Finset.mem_erase.mpr ⟨ne_of_lt hab, ha⟩
  have hU : (T.erase b).erase a = (T.erase a).erase b := Finset.erase_right_comm
  set U := (T.erase a).erase b with hUdef
  have hIa : invSum f (T.erase a) =
      invSum f U + ∑ y ∈ U, inv1 f b y + ∑ x ∈ U, inv1 f x b := invSum_erase f hbT
  have hIb : invSum f (T.erase b) =
      invSum f U + ∑ y ∈ U, inv1 f a y + ∑ x ∈ U, inv1 f x a := by
    have := invSum_erase f haT
    rwa [hU] at this
  have hpa : (T.filter (fun c => c < a)).card = ∑ x ∈ U, (if x < a then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase T _ ha, ← Finset.add_sum_erase (T.erase a) _ hbT]
    simp [not_lt_of_gt hab]
    rfl
  have hpb : (T.filter (fun c => c < b)).card = 1 + ∑ x ∈ U, (if x < b then 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase T _ hb, ← Finset.add_sum_erase (T.erase b) _ haT, hU]
    simp [hab]
  have heven : 2 ∣ ∑ x ∈ U, (inv1 f b x + inv1 f x b + inv1 f a x + inv1 f x a +
      (if x < a then 1 else 0) + (if x < b then 1 else 0)) := by
    refine Finset.dvd_sum fun x hx => ?_
    have hxb : x ≠ b := Finset.ne_of_mem_erase hx
    have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxT : x ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hfx : f x ≠ f a := hinj x hxT hxa hxb
    have hfx' : (f x).val ≠ (f a).val := fun h => hfx (Fin.ext h)
    have hfab' : (f a).val = (f b).val := by rw [hfab]
    have hab' : a.val < b.val := hab
    simp only [inv1, Fin.lt_def]
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib] at heven
  have hodd : (invSum f (T.erase a) + (T.filter (fun c => c < a)).card +
      (invSum f (T.erase b) + (T.filter (fun c => c < b)).card)) % 2 = 1 := by
    rw [hIa, hIb, hpa, hpb]
    omega
  have hprod : ((-1 : R) ^ (T.filter (fun c => c < a)).card * refineSign R f (T.erase a)) *
      ((-1 : R) ^ (T.filter (fun c => c < b)).card * refineSign R f (T.erase b)) = -1 := by
    rw [refineSign_eq, refineSign_eq]
    have : (-1 : R) ^ (T.filter (fun c => c < a)).card * (-1) ^ invSum f (T.erase a) *
        ((-1) ^ (T.filter (fun c => c < b)).card * (-1) ^ invSum f (T.erase b)) =
        (-1) ^ (invSum f (T.erase a) + (T.filter (fun c => c < a)).card +
          (invSum f (T.erase b) + (T.filter (fun c => c < b)).card)) := by
      simp only [pow_add]
      ring
    rw [this, neg_one_pow_congr (k := 1) (by omega)]
    norm_num
  have hsq : ((-1 : R) ^ (T.filter (fun c => c < b)).card * refineSign R f (T.erase b)) *
      ((-1 : R) ^ (T.filter (fun c => c < b)).card * refineSign R f (T.erase b)) = 1 := by
    rw [refineSign_eq]
    have : (-1 : R) ^ (T.filter (fun c => c < b)).card * (-1) ^ invSum f (T.erase b) =
        (-1) ^ ((T.filter (fun c => c < b)).card + invSum f (T.erase b)) := by rw [pow_add]
    rw [this, ← mul_pow]
    norm_num
  set x := (-1 : R) ^ (T.filter (fun c => c < a)).card * refineSign R f (T.erase a)
  set y := (-1 : R) ^ (T.filter (fun c => c < b)).card * refineSign R f (T.erase b)
  have hx : x = -y := by
    calc x = x * (y * y) := by rw [hsq, mul_one]
      _ = (x * y) * y := by ring
      _ = -y := by rw [hprod]; ring
  rw [hx]
  ring

/-- The shared case: `f` injective on `T`. -/
theorem face_injective {T : Finset (Fin m)} (hinj : Set.InjOn f ↑T) (W : Finset (Fin n)) (a : Fin m)
    (ha : a ∈ T) :
    (if (T.erase a).image f = W then
      ((-1 : R) ^ (T.filter (fun b => b < a)).card) * refineSign R f (T.erase a) else 0) =
    if (T.image f).erase (f a) = W then
      refineSign R f T * ((-1 : R) ^ ((T.image f).filter (fun c => c < f a)).card) else 0 := by
  have herase : (T.erase a).image f = (T.image f).erase (f a) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨hxa, hx⟩, rfl⟩
      exact ⟨fun h => hxa (hinj hx ha h), x, hx, rfl⟩
    · rintro ⟨hb, x, hx, rfl⟩
      exact ⟨x, ⟨fun h => hb (by rw [h]), hx⟩, rfl⟩
  rw [herase]
  by_cases hR : (T.image f).erase (f a) = W
  · rw [if_pos hR, if_pos hR]
    have hinjx : ∀ x ∈ T, x ≠ a → f x ≠ f a := fun x hx hxa h => hxa (hinj hx ha h)
    have key := sign_erase (R := R) f ha hinjx
    have hq : ((T.image f).filter (fun c => c < f a)).card =
        (T.filter (fun c => f c < f a)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injOn]
      exact hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    rw [hq, refineSign_eq, refineSign_eq, key]
    have hsq : ((-1 : R) ^ (T.filter (fun c => f c < f a)).card) *
        (-1) ^ (T.filter (fun c => f c < f a)).card = 1 := by
      rw [← mul_pow]
      norm_num
    calc (-1 : R) ^ (T.filter (fun b => b < a)).card * (-1) ^ invSum f (T.erase a)
        = (-1) ^ invSum f (T.erase a) * (-1) ^ (T.filter (fun b => b < a)).card *
          ((-1) ^ (T.filter (fun c => f c < f a)).card *
            (-1) ^ (T.filter (fun c => f c < f a)).card) := by rw [hsq]; ring
      _ = _ := by ring
  · rw [if_neg hR, if_neg hR]

/-- Pardon, footnote 42 and (A.4.6): the signs of the standard refinement are compatible with
the Čech faces, for every function `f`. -/
theorem refineSign_face_aux (T : Finset (Fin m)) (W : Finset (Fin n)) (hr : W.card + 1 = T.card) :
    (∑ a ∈ T, if (T.erase a).image f = W then
      ((-1 : R) ^ (T.filter (fun b => b < a)).card) * refineSign R f (T.erase a) else 0) =
    if (T.image f).card = T.card then
      ∑ b ∈ T.image f, if (T.image f).erase b = W then
        refineSign R f T * ((-1 : R) ^ ((T.image f).filter (fun c => c < b)).card) else 0
    else 0 := by
  split_ifs with hc
  · have hinj : Set.InjOn f ↑T := Finset.card_image_iff.mp hc
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun a ha => face_injective f hinj W a ha
  · by_cases hex : ∃ a ∈ T, (T.erase a).image f = W
    · obtain ⟨a₀, ha₀, hR₀⟩ := hex
      have hcard : ((T.erase a₀).image f).card = (T.erase a₀).card := by
        rw [hR₀, Finset.card_erase_of_mem ha₀]
        omega
      have hinj0 : Set.InjOn f ↑(T.erase a₀) := Finset.card_image_iff.mp hcard
      have hninj : ¬ Set.InjOn f ↑T := fun h => hc (Finset.card_image_iff.mpr h)
      obtain ⟨a₁, ha₁, hne, hfeq⟩ : ∃ a₁ ∈ T, a₁ ≠ a₀ ∧ f a₁ = f a₀ := by
        by_contra hcon
        push_neg at hcon
        apply hninj
        intro x hx y hy hxy
        by_cases hx0 : x = a₀
        · by_cases hy0 : y = a₀
          · rw [hx0, hy0]
          · exact absurd (by rw [← hxy, hx0]) (hcon y hy hy0)
        · by_cases hy0 : y = a₀
          · exact absurd (by rw [hxy, hy0]) (hcon x hx hx0)
          · exact hinj0 (Finset.mem_erase.mpr ⟨hx0, hx⟩) (Finset.mem_erase.mpr ⟨hy0, hy⟩) hxy
      have hR₁ : (T.erase a₁).image f = W := by
        rw [← hR₀]
        ext b
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, ⟨hx1, hx⟩, rfl⟩
          by_cases hx0 : x = a₀
          · exact ⟨a₁, ⟨hne, ha₁⟩, by rw [hx0, hfeq]⟩
          · exact ⟨x, ⟨hx0, hx⟩, rfl⟩
        · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
          by_cases hx1 : x = a₁
          · exact ⟨a₀, ⟨hne.symm, ha₀⟩, by rw [hx1, hfeq]⟩
          · exact ⟨x, ⟨hx1, hx⟩, rfl⟩
      have hinjx : ∀ x ∈ T, x ≠ a₀ → x ≠ a₁ → f x ≠ f a₀ := by
        intro x hx hx0 hx1 h
        exact hx1 (hinj0 (Finset.mem_erase.mpr ⟨hx0, hx⟩) (Finset.mem_erase.mpr ⟨hne, ha₁⟩)
          (h.trans hfeq.symm))
      rw [Finset.sum_eq_add_of_mem a₀ a₁ ha₀ ha₁ hne.symm]
      · rw [if_pos hR₀, if_pos hR₁]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := sign_pair (R := R) f ha₁ ha₀ hlt hfeq (fun x hx h1 h0 => by
            rw [hfeq]; exact hinjx x hx h0 h1)
          rw [add_comm]
          exact this
        · exact sign_pair (R := R) f ha₀ ha₁ hgt hfeq.symm hinjx
      · intro c hc' hcc
        rw [if_neg]
        intro hcR
        have hcard' : ((T.erase c).image f).card = (T.erase c).card := by
          rw [hcR, Finset.card_erase_of_mem hc']
          omega
        have hinjc : Set.InjOn f ↑(T.erase c) := Finset.card_image_iff.mp hcard'
        exact hne (hinjc (Finset.mem_erase.mpr ⟨hcc.2.symm, ha₁⟩)
          (Finset.mem_erase.mpr ⟨hcc.1.symm, ha₀⟩) hfeq)
    · exact Finset.sum_eq_zero fun a ha => if_neg fun h => hex ⟨a, ha, h⟩

end RefineSignAux

/-- The signs of the standard refinement are compatible with the Čech faces (Pardon, Remark A.4.1,
footnote 42 and (A.4.6)).  For a fixed coarse face `W` of `f(T)`, with `W.card + 1 = T.card`, the
sum over the points `a` of `T` whose deletion has image `W` (sign `(-1)^(position of a in T)`
times the refinement sign of `T ∖ {a}`) equals the sum over the points `b` of `f(T)` whose
deletion gives `W` (refinement sign of `T` times `(-1)^(position of b in f(T))`) when `f` is
injective on `T`, and `0` otherwise.  No monotonicity or injectivity assumption on `f`. -/
theorem refineSign_face (T : Finset (Fin m)) (W : Finset (Fin n)) (hr : W.card + 1 = T.card) :
    (∑ a ∈ T, if (T.erase a).image f = W then
      ((-1 : R) ^ (T.filter (fun b => b < a)).card) * refineSign R f (T.erase a) else 0) =
    if (T.image f).card = T.card then
      ∑ b ∈ T.image f, if (T.image f).erase b = W then
        refineSign R f T * ((-1 : R) ^ ((T.image f).filter (fun c => c < b)).card) else 0
    else 0 :=
  RefineSignAux.refineSign_face_aux f T W hr
end

section
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
  (f : Fin m → Fin n) (h : C.Refines D f) (F : KComplex R X)

namespace CechRefineAux

omit [CompactSpace X] [T2Space X] in
/-- Restrictions commute with the internal differentials. -/
theorem res_comm (K L : KSet X) (hKL : L.1 ⊆ K.1) (i j : ℤ) (z : (F.obj K).X i) :
    (F.obj L).d i j ((F.res K L hKL).f i z) = (F.res K L hKL).f j ((F.obj K).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

omit [CompactSpace X] [T2Space X] in
/-- Composition of restrictions. -/
theorem res_res {K L M : KSet X} (hKL : L.1 ⊆ K.1) (hLM : M.1 ⊆ L.1) (i : ℤ)
    (z : (F.obj K).X i) :
    (F.res L M hLM).f i ((F.res K L hKL).f i z) = (F.res K M (hLM.trans hKL)).f i z := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, F.res_comp]

end CechRefineAux

/-- The refinement map on a single column, at a fixed internal degree. -/
def refineCol (p : ℕ) (i : ℤ) : CechColumn C F p i →ₗ[R] CechColumn D F p i where
  toFun x T :=
    if e : (T.val.image f).card = p + 1 then
      refineSign R f T.val •
        (F.res _ _ (C.refinement_subset D f h T.val)).f i (x ⟨T.val.image f, e⟩)
    else 0
  map_add' x y := by
    funext T
    by_cases e : (T.val.image f).card = p + 1
    · simp only [Pi.add_apply, dif_pos e, Pi.add_apply, map_add, smul_add]
    · simp only [Pi.add_apply, dif_neg e, add_zero]
  map_smul' c x := by
    funext T
    by_cases e : (T.val.image f).card = p + 1
    · simp only [RingHom.id_apply, Pi.smul_apply, dif_pos e, map_smul]
      exact smul_comm _ _ _
    · simp only [RingHom.id_apply, Pi.smul_apply, dif_neg e, smul_zero]

theorem refineCol_apply (p : ℕ) (i : ℤ) (x : CechColumn C F p i)
    (T : {T : Finset (Fin m) // T.card = p + 1}) :
    refineCol C D f h F p i x T =
      if e : (T.val.image f).card = p + 1 then
        refineSign R f T.val •
          (F.res _ _ (C.refinement_subset D f h T.val)).f i (x ⟨T.val.image f, e⟩)
      else 0 := rfl

/-- The internal differentials commute with the column refinement. -/
theorem refineCol_vertical (p : ℕ) (i j : ℤ) (y : CechColumn C F p i) :
    refineCol C D f h F p j (fun S => (F.obj (C.overlap S.val)).d i j (y S)) =
      fun T => (F.obj (D.overlap T.val)).d i j (refineCol C D f h F p i y T) := by
  funext T
  rw [refineCol_apply, refineCol_apply]
  by_cases e : (T.val.image f).card = p + 1
  · rw [dif_pos e, dif_pos e, map_smul, CechRefineAux.res_comm]
  · rw [dif_neg e, dif_neg e, map_zero]

/-- Column refinement commutes with identifications of the internal degree. -/
theorem refineCol_cast (p : ℕ) {i j : ℤ} (e : i = j) (y : CechColumn C F p i) :
    refineCol C D f h F p j (cast (congrArg (CechColumn C F p) e) y) =
      cast (congrArg (CechColumn D F p) e) (refineCol C D f h F p i y) := by
  subst e
  rfl


namespace CechRefineAux

/-- Grouping a family of scalar multiples by the value of a map. -/
theorem sum_fiber {α β M : Type*} [DecidableEq β] [AddCommMonoid M] [Module R M]
    (B : Finset α) (S : Finset β) (φ : α → β) (hφ : ∀ b ∈ B, φ b ∈ S) (s : α → R)
    (atom : β → M) :
    ∑ b ∈ B, s b • atom (φ b) = ∑ W ∈ S, (∑ b ∈ B, if φ b = W then s b else 0) • atom W := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp_rw [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq, if_pos (hφ b hb)]

end CechRefineAux

/-- The restriction to `D.overlap T` of the component `x_R` of a `C`-cochain, for faces `W` of
`f(T)` of the right size, and zero otherwise. -/
def refineAtom (p : ℕ) (i : ℤ) (x : CechColumn C F p i) (T : Finset (Fin m))
    (W : Finset (Fin n)) : (F.obj (D.overlap T)).X i :=
  if hR : W.card = p + 1 ∧ W ⊆ T.image f then
    (F.res _ _ ((C.refinement_subset D f h T).trans (C.overlap_antitone hR.2))).f i
      (x ⟨W, hR.1⟩)
  else 0

theorem refineAtom_eq {p : ℕ} {i : ℤ} (x : CechColumn C F p i) (T : Finset (Fin m))
    {W : Finset (Fin n)} (hR : W.card = p + 1) (hRT : W ⊆ T.image f)
    (pf : (D.overlap T).1 ⊆ (C.overlap W).1) :
    refineAtom C D f h F p i x T W = (F.res _ _ pf).f i (x ⟨W, hR⟩) := by
  unfold refineAtom
  rw [dif_pos ⟨hR, hRT⟩]

/-- The faces of `T` weighted by a scalar, grouped by the coarse face. -/
theorem face_left {p : ℕ} {i : ℤ} (x : CechColumn C F p i) (T U : Finset (Fin m))
    (hUT : U ⊆ T) (hU : U.card = p + 1) (c : R) :
    c • (compactFaceRes D F U T hUT).f i (refineCol C D f h F p i x ⟨U, hU⟩) =
      ∑ W ∈ (T.image f).powersetCard (p + 1),
        (if U.image f = W then c * refineSign R f U else 0) •
          refineAtom C D f h F p i x T W := by
  rw [refineCol_apply]
  by_cases e : (U.image f).card = p + 1
  · rw [dif_pos e]
    have hsub : U.image f ⊆ T.image f := Finset.image_subset_image hUT
    have hmem : U.image f ∈ (T.image f).powersetCard (p + 1) :=
      Finset.mem_powersetCard.mpr ⟨hsub, e⟩
    simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_eq, if_pos hmem, map_smul, smul_smul,
      refineAtom_eq C D f h F x T e hsub
        ((C.refinement_subset D f h T).trans (C.overlap_antitone hsub))]
    congr 1
    exact CechRefineAux.res_res F (C.refinement_subset D f h U) (D.overlap_antitone hUT) i _
  · rw [dif_neg e, map_zero, smul_zero]
    symm
    refine Finset.sum_eq_zero fun W hR => ?_
    have : U.image f ≠ W := fun h' => e (by rw [h']; exact (Finset.mem_powersetCard.mp hR).2)
    rw [if_neg this, zero_smul]

theorem cechHorizontal_apply' {p : ℕ} {i : ℤ} (x : CechColumn C F p i)
    (T : {T : Finset (Fin n) // T.card = p + 1 + 1}) :
    cechHorizontal C F p i x T =
      ∑ a : ↥T.val, ((-1 : R) ^ (T.val.filter (fun b => b < a.val)).card) •
        (compactFaceRes C F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
          (x ⟨T.val.erase a.val, by
            rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩) := rfl

/-- A face of `f(T)` of the Čech differential, restricted to `D.overlap T`. -/
theorem res_face_atom {p : ℕ} {i : ℤ} (x : CechColumn C F p i) (T : Finset (Fin m))
    (b : Fin n) (hR : ((T.image f).erase b).card = p + 1) :
    (F.res _ _ (C.refinement_subset D f h T)).f i
      ((compactFaceRes C F ((T.image f).erase b) (T.image f) (Finset.erase_subset _ _)).f i
        (x ⟨(T.image f).erase b, hR⟩)) =
      refineAtom C D f h F p i x T ((T.image f).erase b) := by
  rw [refineAtom_eq C D f h F x T hR (Finset.erase_subset _ _)
    ((C.refinement_subset D f h T).trans (C.overlap_antitone (Finset.erase_subset b (T.image f))))]
  exact CechRefineAux.res_res F _ _ i _

/-- The Čech differential of `x` at the simplex `f(T)`, restricted to `D.overlap T`. -/
theorem face_right {p : ℕ} {i : ℤ} (x : CechColumn C F p i) (T : Finset (Fin m))
    (e' : (T.image f).card = p + 1 + 1) :
    (F.res _ _ (C.refinement_subset D f h T)).f i (cechHorizontal C F p i x ⟨T.image f, e'⟩) =
      ∑ W ∈ (T.image f).powersetCard (p + 1),
        (∑ b ∈ T.image f, if (T.image f).erase b = W then
          (-1 : R) ^ ((T.image f).filter (fun c => c < b)).card else 0) •
          refineAtom C D f h F p i x T W := by
  rw [cechHorizontal_apply', map_sum]
  have hterm : ∀ b : ↥(T.image f),
      (F.res _ _ (C.refinement_subset D f h T)).f i
        (((-1 : R) ^ ((T.image f).filter (fun c => c < b.val)).card) •
          (compactFaceRes C F ((T.image f).erase b.val) (T.image f) (Finset.erase_subset _ _)).f i
            (x ⟨(T.image f).erase b.val, by
              rw [Finset.card_erase_of_mem b.property, e']; rfl⟩)) =
        ((-1 : R) ^ ((T.image f).filter (fun c => c < b.val)).card) •
          refineAtom C D f h F p i x T ((T.image f).erase b.val) := by
    intro b
    rw [map_smul]
    congr 1
    exact res_face_atom C D f h F x T b.val _
  rw [Finset.sum_congr rfl fun b _ => hterm b]
  rw [Finset.sum_coe_sort (T.image f) (fun b => ((-1 : R) ^
    ((T.image f).filter (fun c => c < b)).card) • refineAtom C D f h F p i x T ((T.image f).erase b))]
  exact CechRefineAux.sum_fiber (T.image f) ((T.image f).powersetCard (p + 1))
    (fun b => (T.image f).erase b)
    (fun b hb => Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, by
      rw [Finset.card_erase_of_mem hb, e']; rfl⟩)
    (fun b => (-1 : R) ^ ((T.image f).filter (fun c => c < b)).card)
    (refineAtom C D f h F p i x T)

/-- The Čech differential commutes with the refinement of columns. -/
theorem cechHorizontal_refineCol (p : ℕ) (i : ℤ) (x : CechColumn C F p i) :
    cechHorizontal D F p i (refineCol C D f h F p i x) =
      refineCol C D f h F (p + 1) i (cechHorizontal C F p i x) := by
  funext T
  have hr : ∀ W ∈ (T.val.image f).powersetCard (p + 1), W.card + 1 = T.val.card := by
    intro W hR
    rw [(Finset.mem_powersetCard.mp hR).2, T.property]
  have hL : cechHorizontal D F p i (refineCol C D f h F p i x) T =
      ∑ W ∈ (T.val.image f).powersetCard (p + 1),
        (∑ a ∈ T.val, if (T.val.erase a).image f = W then
          (-1 : R) ^ (T.val.filter (fun b => b < a)).card * refineSign R f (T.val.erase a)
          else 0) • refineAtom C D f h F p i x T.val W := by
    rw [cechHorizontal_apply']
    calc _ = ∑ a : ↥T.val, ∑ W ∈ (T.val.image f).powersetCard (p + 1),
          (if (T.val.erase a.val).image f = W then
            (-1 : R) ^ (T.val.filter (fun b => b < a.val)).card *
              refineSign R f (T.val.erase a.val) else 0) •
            refineAtom C D f h F p i x T.val W :=
          Finset.sum_congr rfl fun a _ =>
            face_left C D f h F x T.val (T.val.erase a.val) (Finset.erase_subset _ _) _ _
      _ = ∑ W ∈ (T.val.image f).powersetCard (p + 1), ∑ a : ↥T.val,
          (if (T.val.erase a.val).image f = W then
            (-1 : R) ^ (T.val.filter (fun b => b < a.val)).card *
              refineSign R f (T.val.erase a.val) else 0) •
            refineAtom C D f h F p i x T.val W := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          exact Finset.sum_coe_sort T.val (fun a => if (T.val.erase a).image f = W then
            (-1 : R) ^ (T.val.filter (fun b => b < a)).card * refineSign R f (T.val.erase a)
            else 0)
  rw [hL, refineCol_apply]
  by_cases e' : (T.val.image f).card = p + 1 + 1
  · rw [dif_pos e', face_right C D f h F x T.val e', Finset.smul_sum]
    refine Finset.sum_congr rfl fun W hR => ?_
    rw [smul_smul]
    congr 1
    rw [refineSign_face f T.val W (hr W hR), if_pos (by rw [e', T.property]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  · rw [dif_neg e']
    refine Finset.sum_eq_zero fun W hR => ?_
    rw [refineSign_face f T.val W (hr W hR), if_neg (by rw [T.property]; exact e'), zero_smul]

/-- Degree-`q` component of the refinement on the graded pieces: column by column. -/
def refineGraded (q : ℤ) : CechGraded C F q →ₗ[R] CechGraded D F q :=
  LinearMap.pi fun p => (refineCol C D f h F p (q - (p : ℤ))).comp (LinearMap.proj p)

theorem refineGraded_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    refineGraded C D f h F q x p = refineCol C D f h F p (q - (p : ℤ)) (x p) := rfl

/-- The refinement commutes with the total differential: the vertical part by the commutation
of the restrictions with the internal differentials, the horizontal part by `refineSign_face`
and the composition law of the presheaf. -/
theorem cechD_refine (q : ℤ) (x : CechGraded C F q) :
    cechD D F q (refineGraded C D f h F q x) = refineGraded C D f h F (q + 1) (cechD C F q x) := by
  funext p
  cases p with
  | zero =>
    have h0 : cechD C F q x 0 = fun S => (F.obj (C.overlap S.val)).d (q - ((0 : ℕ) : ℤ))
        (q + 1 - ((0 : ℕ) : ℤ)) (x 0 S) := funext fun S => cechD_zero C F q x S
    have hV := refineCol_vertical C D f h F 0 (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (x 0)
    funext T
    rw [cechD_zero, refineGraded_apply, refineGraded_apply, h0, hV]
  | succ p =>
    have e : q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) := by omega
    have hH := cechHorizontal_refineCol C D f h F p (q - (p : ℤ)) (x p)
    have hV := refineCol_vertical C D f h F (p + 1) (q - ((p + 1 : ℕ) : ℤ))
      (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1))
    have hC := refineCol_cast C D f h F (p + 1) e (cechHorizontal C F p (q - (p : ℤ)) (x p))
    have hS : refineCol C D f h F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ))
        (fun T => ((-1 : R) ^ (p + 1)) • (F.obj (C.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) =
        fun T => ((-1 : R) ^ (p + 1)) • (F.obj (D.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (refineCol C D f h F (p + 1) (q - ((p + 1 : ℕ) : ℤ))
            (x (p + 1)) T) := by
      have hm : ∀ y : CechColumn C F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)),
          refineCol C D f h F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)) (((-1 : R) ^ (p + 1)) • y) =
            ((-1 : R) ^ (p + 1)) •
              refineCol C D f h F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)) y :=
        fun y => map_smul _ _ _
      rw [show (fun T => ((-1 : R) ^ (p + 1)) • (F.obj (C.overlap T.val)).d
          (q - ((p + 1 : ℕ) : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) =
          ((-1 : R) ^ (p + 1)) • (fun T => (F.obj (C.overlap T.val)).d
          (q - ((p + 1 : ℕ) : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) from rfl,
        hm, hV]
      rfl
    rw [cechD_succ D F q (refineGraded C D f h F q x) p,
      refineGraded_apply C D f h F (q + 1) (cechD C F q x) (p + 1),
      cechD_succ C F q x p, map_add, hC, hS]
    simp only [refineGraded_apply]
    rw [hH]

theorem cechD_comp_zero {k : ℕ} (G : CompactCover X k) (q : ℤ) :
    ModuleCat.ofHom (cechD G F q) ≫ ModuleCat.ofHom (cechD G F (q + 1)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact cechD_sq G F q x

/-- The refinement map of Čech total complexes (Pardon, Remark A.4.1 with (A.4.6)). -/
def cechRefine : compactTotal C F ⟶ compactTotal D F :=
  CochainComplex.ofHom (fun q => ModuleCat.of R (CechGraded C F q))
    (fun q => ModuleCat.ofHom (cechD C F q)) (cechD_comp_zero F C)
    (fun q => ModuleCat.of R (CechGraded D F q))
    (fun q => ModuleCat.ofHom (cechD D F q)) (cechD_comp_zero F D)
    (fun q => ModuleCat.ofHom (refineGraded C D f h F q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact cechD_refine C D f h F q x)

/-- The components of the refinement map: the sign of the standard refinement times the
restriction of the coarse component at the image simplex, when `f` is injective on the simplex,
and `0` otherwise. -/
theorem cechRefine_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (T : {T : Finset (Fin m) // T.card = p + 1}) :
    (cechRefine C D f h F).f q x p T =
      if e : (T.val.image f).card = p + 1 then
        refineSign R f T.val • (F.res _ _ (C.refinement_subset D f h T.val)).f (q - (p : ℤ))
          (x p ⟨T.val.image f, e⟩)
      else 0 := rfl
end

section
open scoped Classical DirectSum
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The direct sum of the cohomology groups of the Čech total complexes over all finite compact
covers. -/
abbrev sumCovers (F : KComplex R X) (q : ℤ) : Type :=
  ⨁ U : CoverIndex X, ↥((compactTotal U.2 F).homology q)

/-- The inclusion of the summand of the cover `C`. -/
def coverIn (F : KComplex R X) (q : ℤ) {n : ℕ} (C : CompactCover X n) :
    ↥((compactTotal C F).homology q) →ₗ[R] sumCovers F q :=
  DirectSum.lof R (CoverIndex X) (fun U => ↥((compactTotal U.2 F).homology q)) ⟨n, C⟩

/-- The relations of the colimit: a class on a coarse cover is identified with its image in the
cohomology of any refinement. -/
def refinementRelations (F : KComplex R X) (q : ℤ) : Submodule R (sumCovers F q) :=
  Submodule.span R {v | ∃ (n m : ℕ) (C : CompactCover X n) (D : CompactCover X m)
    (f : Fin m → Fin n) (h : C.Refines D f) (x : (compactTotal C F).homology q),
    v = coverIn F q C x - coverIn F q D
      (HomologicalComplex.homologyMap (cechRefine C D f h F) q x)}

/-- Čech cohomology of `F` in degree `q`, as the direct limit over finite compact covers. -/
abbrev compactCechH (F : KComplex R X) (q : ℤ) : Type := sumCovers F q ⧸ refinementRelations F q

/-- A class on a cover and its image under any refinement have the same image in `compactCechH`. -/
theorem coverIn_refine {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
    (f : Fin m → Fin n) (h : C.Refines D f) (F : KComplex R X) (q : ℤ)
    (x : (compactTotal C F).homology q) :
    (refinementRelations F q).mkQ (coverIn F q C x) =
      (refinementRelations F q).mkQ (coverIn F q D
        (HomologicalComplex.homologyMap (cechRefine C D f h F) q x)) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨n, m, C, D, f, h, x, rfl⟩
end

section
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KComplex R X)

/-- Restriction of a global degree-`i` element to the pieces `C_j` (the column `p = 0`). -/
private def augRes (i : ℤ) : (F.obj ⟨Set.univ, isCompact_univ⟩).X i →ₗ[R] CechColumn C F 0 i where
  toFun x T := (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f i x
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]

/-- `augRes` with an explicit identification of the internal degrees. -/
private def augStep (q i : ℤ) (e : q = i) :
    (F.obj ⟨Set.univ, isCompact_univ⟩).X q →ₗ[R] CechColumn C F 0 i := by
  subst i
  exact augRes C F q

private theorem augStep_apply (q i : ℤ) (e : q = i) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    augStep C F q i e x = cast (congrArg (CechColumn C F 0) e) (augRes C F q x) := by
  subst i
  rfl

/-- Degree-`q` component of the augmentation on the graded pieces. -/
private def augGraded (q : ℤ) :
    (F.obj ⟨Set.univ, isCompact_univ⟩).X q →ₗ[R] CechGraded C F q :=
  LinearMap.pi fun p => match p with
    | 0 => augStep C F q (q - ((0 : ℕ) : ℤ)) (by omega)
    | p+1 => 0

private theorem augGraded_zero (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    augGraded C F q x 0 = augStep C F q (q - ((0 : ℕ) : ℤ)) (by omega) x := rfl

private theorem augGraded_succ (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) (p : ℕ) :
    augGraded C F q x (p+1) = 0 := rfl


private theorem res_comm (K L : KSet X) (h : L.1 ⊆ K.1) (i j : ℤ) (z : (F.obj K).X i) :
    (F.obj L).d i j ((F.res K L h).f i z) = (F.res K L h).f j ((F.obj K).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

private theorem cast_zero_col (p : ℕ) {a b : ℤ} (h : a = b) :
    cast (congrArg (CechColumn C F p) h) (0 : CechColumn C F p a) = 0 := by
  subst h
  rfl

/-- The alternating signs of a two-element face cancel. -/
private theorem sign_sum_lt (x y : Fin n) (h : x < y) :
    ∑ a ∈ ({x, y} : Finset (Fin n)),
      (-1 : R) ^ (({x, y} : Finset (Fin n)).filter (fun b => b < a)).card = 0 := by
  have hxy : x ≠ y := h.ne
  have h1 : ({x, y} : Finset (Fin n)).filter (fun b => b < x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact lt_irrefl _
    · rw [Finset.mem_singleton.mp hb']
      exact not_lt_of_gt h
  have h2 : ({x, y} : Finset (Fin n)).filter (fun b => b < y) = {x} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hb⟩
      · rfl
      · exact absurd hb (lt_irrefl _)
    · rintro rfl
      exact ⟨Or.inl rfl, h⟩
  rw [Finset.sum_pair hxy, h1, h2]
  simp

private theorem sign_sum (T : Finset (Fin n)) (hT : T.card = 2) :
    ∑ a : ↥T, (-1 : R) ^ (T.filter (fun b => b < a.val)).card = 0 := by
  rw [Finset.sum_coe_sort T (fun a => (-1 : R) ^ (T.filter (fun b => b < a)).card)]
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
  rcases lt_or_gt_of_ne hxy with h | h
  · exact sign_sum_lt x y h
  · rw [Finset.pair_comm]
    exact sign_sum_lt y x h

/-- The restrictions of a global element to the pieces are compatible, so the first
horizontal differential kills the augmentation. -/
private theorem augRes_horizontal (i : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X i) :
    cechHorizontal C F 0 i (augRes C F i x) = 0 := by
  funext T
  have hT : T.val.card = 2 := T.property
  have key : ∀ a : ↥T.val,
      (compactFaceRes C F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
        (augRes C F i x ⟨T.val.erase a.val, by
          rw [Finset.card_erase_of_mem a.property, T.property]⟩) =
      (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f i x := by
    intro a
    show (compactFaceRes C F (T.val.erase a.val) T.val _).f i
      ((F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap (T.val.erase a.val)) (Set.subset_univ _)).f i x)
        = _
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
    unfold compactFaceRes
    rw [F.res_comp]
  simp only [cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  simp only [key]
  rw [← Finset.sum_smul]
  have h0 := congrArg (fun r : R => r • (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val)
    (Set.subset_univ _)).f i x) (sign_sum T.val hT)
  simp only [zero_smul] at h0
  exact h0

private theorem augStep_horizontal (q i : ℤ) (e : q = i)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    cechHorizontal C F 0 i (augStep C F q i e x) = 0 := by
  subst e
  rw [augStep_apply, cast_eq]
  exact augRes_horizontal C F q x

private theorem augStep_d (q i j : ℤ) (e : q = i) (e' : q + 1 = j)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) (T : {T : Finset (Fin n) // T.card = 0 + 1}) :
    augStep C F (q+1) j e' ((F.obj ⟨Set.univ, isCompact_univ⟩).d q (q+1) x) T =
      (F.obj (C.overlap T.val)).d i j (augStep C F q i e x T) := by
  subst e
  subst e'
  rw [augStep_apply, augStep_apply, cast_eq, cast_eq]
  simp only [augRes, LinearMap.coe_mk, AddHom.coe_mk]
  exact (res_comm F ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _) q (q+1) x).symm

/-- The augmentation commutes with the total differential. -/
private theorem cechD_aug (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    cechD C F q (augGraded C F q x) =
      augGraded C F (q+1) ((F.obj ⟨Set.univ, isCompact_univ⟩).d q (q+1) x) := by
  funext p
  cases p with
  | zero =>
    funext T
    rw [cechD_zero, augGraded_zero, augGraded_zero]
    exact (augStep_d C F q (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (by omega) (by omega) x T).symm
  | succ p =>
    rw [cechD_succ, augGraded_succ C F (q+1)]
    have h1 : (fun T : {T : Finset (Fin n) // T.card = p + 1 + 1} => ((-1 : R) ^ (p+1)) •
        (F.obj (C.overlap T.val)).d (q - ((p+1 : ℕ) : ℤ)) (q + 1 - ((p+1 : ℕ) : ℤ))
          (augGraded C F q x (p+1) T)) = 0 := by
      funext T
      rw [augGraded_succ]
      simp
    have h2 : cechHorizontal C F p (q - (p : ℤ)) (augGraded C F q x p) = 0 := by
      cases p with
      | zero =>
        rw [augGraded_zero]
        exact augStep_horizontal C F q _ _ x
      | succ p =>
        rw [augGraded_succ, map_zero]
    rw [h1, h2, cast_zero_col C F (p+1)
      (show q - (p : ℤ) = q + 1 - ((p+1 : ℕ) : ℤ) by omega), add_zero]

/-- The augmentation `F(X) → Tot(Čech(C, F))` of Pardon (A.4.6), p. 122: restriction to the single
pieces in column `0`, zero in the columns `p ≥ 1`. -/
def cechAugmentation : F.obj ⟨Set.univ, isCompact_univ⟩ ⟶ compactTotal C F where
  f q := ModuleCat.ofHom (augGraded C F q)
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [cechTotal_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact cechD_aug C F i x

theorem cechAugmentation_zero (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    (cechAugmentation C F).f q x 0 =
      cast (congrArg (CechColumn C F 0) (show q = q - ((0 : ℕ) : ℤ) by omega))
        (show CechColumn C F 0 q from fun T =>
          (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f q x) := by
  show augGraded C F q x 0 = _
  rw [augGraded_zero, augStep_apply]
  rfl

theorem cechAugmentation_succ (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) (p : ℕ) :
    (cechAugmentation C F).f q x (p+1) = 0 :=
  augGraded_succ C F q x p
end

section
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

section Compatible

variable {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
  (f : Fin m → Fin n) (h : C.Refines D f) (F : KComplex R X)

/-- The sign of the refinement of a singleton simplex is `1`. -/
theorem refineSign_singleton (j : Fin m) : refineSign R f {j} = 1 := by
  unfold refineSign
  have e : (({j} ×ˢ {j} : Finset (Fin m × Fin m)).filter
      (fun ab => ab.1 < ab.2 ∧ f ab.2 < f ab.1)) = ∅ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.not_mem_empty,
      iff_false, not_and]
    rintro ⟨rfl, rfl⟩ h'
    exact absurd h' (lt_irrefl _)
  rw [e]
  simp

/-- Column `0` of the composite of the augmentation and the refinement, at a degree identified by
`e : q = i`. -/
theorem aug_refine_zero_col (q i : ℤ) (e : q = i)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q)
    (T : {T : Finset (Fin m) // T.card = 0 + 1}) (hc : (T.val.image f).card = 0 + 1) :
    (F.res _ _ (C.refinement_subset D f h T.val)).f i
      ((cast (congrArg (CechColumn C F 0) e)
        (show CechColumn C F 0 q from fun S =>
          (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S.val) (Set.subset_univ _)).f q x))
        ⟨T.val.image f, hc⟩) =
    (cast (congrArg (CechColumn D F 0) e)
        (show CechColumn D F 0 q from fun S =>
          (F.res ⟨Set.univ, isCompact_univ⟩ (D.overlap S.val) (Set.subset_univ _)).f q x)) T := by
  subst e
  simp only [cast_eq]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, F.res_comp]

/-- The augmentations are compatible with the refinement maps of Čech total complexes. -/
theorem cechAugmentation_refine :
    cechAugmentation C F ≫ cechRefine C D f h F = cechAugmentation D F := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show (cechRefine C D f h F).f q ((cechAugmentation C F).f q x) = (cechAugmentation D F).f q x
  funext p
  cases p with
  | zero =>
    funext T
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show T.val.card = 1 from T.property)
    have hc : (T.val.image f).card = 0 + 1 := by
      rw [hj, Finset.image_singleton]
      rfl
    have hs : refineSign R f T.val = 1 := by
      rw [hj]
      exact refineSign_singleton f j
    rw [cechRefine_apply, dif_pos hc, cechAugmentation_zero C F q x,
      cechAugmentation_zero D F q x, hs, one_smul]
    exact aug_refine_zero_col C D f h F q (q - ((0 : ℕ) : ℤ)) (by omega) x T hc
  | succ p =>
    funext T
    rw [cechRefine_apply, cechAugmentation_succ C F q x p, cechAugmentation_succ D F q x p]
    split_ifs <;> simp

end Compatible

/-- The canonical map from the cohomology of `F(X)` to the Čech cohomology `ˇH^q(X; F)` of the
direct limit (Pardon, Proposition A.4.14 and (A.5.3), first arrow): the class of the augmentation
to the Čech total complex of the cover by the single piece `X`. -/
def augment (F : KComplex R X) (q : ℤ) :
    ↥((F.obj ⟨Set.univ, isCompact_univ⟩).homology q) →ₗ[R] compactCechH F q :=
  (refinementRelations F q).mkQ.comp
    ((coverIn F q (trivialCover X)).comp
      (HomologicalComplex.homologyMap (cechAugmentation (trivialCover X) F) q).hom)

/-- The generator formula: on any finite compact cover `C`, the canonical map is the class of the
image under the map on cohomology induced by the augmentation of `C`. -/
theorem cechAugmentH_cover (F : KComplex R X) {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    augment F q x = (refinementRelations F q).mkQ (coverIn F q C
      (HomologicalComplex.homologyMap (cechAugmentation C F) q x)) := by
  have hR : (trivialCover X).Refines C (fun _ => 0) := fun j => Set.subset_univ _
  have hc := coverIn_refine (trivialCover X) C (fun _ => 0) hR F q
    (HomologicalComplex.homologyMap (cechAugmentation (trivialCover X) F) q x)
  have e : HomologicalComplex.homologyMap (cechRefine (trivialCover X) C (fun _ => 0) hR F) q
      (HomologicalComplex.homologyMap (cechAugmentation (trivialCover X) F) q x) =
      HomologicalComplex.homologyMap (cechAugmentation C F) q x := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
      cechAugmentation_refine]
  rw [e] at hc
  exact hc
end

section
variable {R X : Type} [CommRing R] [TopologicalSpace X]

namespace CoeffMapAux

variable {F G : KComplex R X} (u : KArrow F G)

/-- Each component of `u` commutes with the internal differentials. -/
theorem app_d (K : KSet X) (i j : ℤ) (z : (F.obj K).X i) :
    (G.obj K).d i j ((u.app K).f i z) = (u.app K).f j ((F.obj K).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

/-- Naturality with respect to the restrictions, componentwise. -/
theorem app_res (K L : KSet X) (h : L.1 ⊆ K.1) (i : ℤ) (z : (F.obj K).X i) :
    (G.res K L h).f i ((u.app K).f i z) = (u.app L).f i ((F.res K L h).f i z) := by
  have h' := congrArg (fun φ => φ.f i z) (u.naturality K L h)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at h'
  exact h'.symm

end CoeffMapAux

section Cech

variable [CompactSpace X] [T2Space X] {F G : KComplex R X} {n : ℕ} (C : CompactCover X n)
  (u : KArrow F G)

/-- The map `u` on a single column, at a fixed internal degree. -/
def coeffCol (p : ℕ) (i : ℤ) : CechColumn C F p i →ₗ[R] CechColumn C G p i where
  toFun x T := (u.app (C.overlap T.val)).f i (x T)
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]

theorem coeffCol_apply (p : ℕ) (i : ℤ) (x : CechColumn C F p i)
    (T : {T : Finset (Fin n) // T.card = p + 1}) :
    coeffCol C u p i x T = (u.app (C.overlap T.val)).f i (x T) := rfl

theorem coeffCol_cast (p : ℕ) {i j : ℤ} (e : i = j) (y : CechColumn C F p i) :
    coeffCol C u p j (cast (congrArg (CechColumn C F p) e) y) =
      cast (congrArg (CechColumn C G p) e) (coeffCol C u p i y) := by
  subst e
  rfl

/-- The internal differentials commute with the column map. -/
theorem coeffCol_vertical (p : ℕ) (i j : ℤ) (y : CechColumn C F p i) :
    coeffCol C u p j (fun S => (F.obj (C.overlap S.val)).d i j (y S)) =
      fun T => (G.obj (C.overlap T.val)).d i j (coeffCol C u p i y T) := by
  funext T
  exact (CoeffMapAux.app_d u _ i j (y T)).symm

/-- The Čech horizontal differential commutes with the column map, by naturality. -/
theorem cechHorizontal_coeffCol (p : ℕ) (i : ℤ) (x : CechColumn C F p i) :
    cechHorizontal C G p i (coeffCol C u p i x) =
      coeffCol C u (p + 1) i (cechHorizontal C F p i x) := by
  funext T
  simp only [cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk, coeffCol, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact CoeffMapAux.app_res u _ _ _ _ _

/-- Degree-`q` component on the graded pieces: column by column, internal degree `q - p`. -/
def coeffGraded (q : ℤ) : CechGraded C F q →ₗ[R] CechGraded C G q :=
  LinearMap.pi fun p => (coeffCol C u p (q - (p : ℤ))).comp (LinearMap.proj p)

theorem coeffGraded_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    coeffGraded C u q x p = coeffCol C u p (q - (p : ℤ)) (x p) := rfl

/-- The map commutes with the total differential. -/
theorem cechD_coeff (q : ℤ) (x : CechGraded C F q) :
    cechD C G q (coeffGraded C u q x) = coeffGraded C u (q + 1) (cechD C F q x) := by
  funext p
  cases p with
  | zero =>
    have h0 : cechD C F q x 0 = fun S => (F.obj (C.overlap S.val)).d (q - ((0 : ℕ) : ℤ))
        (q + 1 - ((0 : ℕ) : ℤ)) (x 0 S) := funext fun S => cechD_zero C F q x S
    have hV := coeffCol_vertical C u 0 (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (x 0)
    funext T
    rw [cechD_zero, coeffGraded_apply, coeffGraded_apply, h0, hV]
  | succ p =>
    have e : q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) := by omega
    have hH := cechHorizontal_coeffCol C u p (q - (p : ℤ)) (x p)
    have hV := coeffCol_vertical C u (p + 1) (q - ((p + 1 : ℕ) : ℤ))
      (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1))
    have hC := coeffCol_cast C u (p + 1) e (cechHorizontal C F p (q - (p : ℤ)) (x p))
    have hS : coeffCol C u (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ))
        (fun T => ((-1 : R) ^ (p + 1)) • (F.obj (C.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) =
        fun T => ((-1 : R) ^ (p + 1)) • (G.obj (C.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (coeffCol C u (p + 1) (q - ((p + 1 : ℕ) : ℤ))
            (x (p + 1)) T) := by
      funext T
      simp only [coeffCol, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
      rw [CoeffMapAux.app_d]
    rw [cechD_succ C G q (coeffGraded C u q x) p,
      coeffGraded_apply C u (q + 1) (cechD C F q x) (p + 1),
      cechD_succ C F q x p, map_add, hC, hS]
    simp only [coeffGraded_apply]
    rw [hH]

theorem cechD_comp_zero' (q : ℤ) (H : KComplex R X) :
    ModuleCat.ofHom (cechD C H q) ≫ ModuleCat.ofHom (cechD C H (q + 1)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact cechD_sq C H q x

/-- The chain map of Čech total complexes induced by a morphism of complexes of K-presheaves
(Pardon, (A.4.6) and (A.5.3)). -/
def cechCoeffMap : compactTotal C F ⟶ compactTotal C G :=
  CochainComplex.ofHom (fun q => ModuleCat.of R (CechGraded C F q))
    (fun q => ModuleCat.ofHom (cechD C F q)) (fun q => cechD_comp_zero' C q F)
    (fun q => ModuleCat.of R (CechGraded C G q))
    (fun q => ModuleCat.ofHom (cechD C G q)) (fun q => cechD_comp_zero' C q G)
    (fun q => ModuleCat.ofHom (coeffGraded C u q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact cechD_coeff C u q x)

/-- The components of the induced map: `u` applied to the component at each simplex, in internal
degree `q - p`. -/
theorem cechCoeffMap_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (T : {S : Finset (Fin n) // S.card = p + 1}) :
    (cechCoeffMap C u).f q x p T =
      (u.app (C.overlap T.val)).f (q - p) (x p T) := rfl

end Cech
end

section
open scoped Classical DirectSum
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F G : KComplex R X} (u : KArrow F G) {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
  (f : Fin m → Fin n) (h : C.Refines D f)

/-- The coefficient map commutes with every refinement chain map. -/
theorem cechCoeffMap_refine :
    cechCoeffMap C u ≫ cechRefine C D f h G = cechRefine C D f h F ≫ cechCoeffMap D u := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => funext fun T => ?_
  show (cechRefine C D f h G).f q ((cechCoeffMap C u).f q x) p T =
    (cechCoeffMap D u).f q ((cechRefine C D f h F).f q x) p T
  simp only [cechRefine_apply, cechCoeffMap_apply]
  by_cases e : (T.val.image f).card = p + 1
  · simp only [dif_pos e, map_smul]
    rw [CoeffMapAux.app_res]
  · simp only [dif_neg e, map_zero]

namespace CechCoeffAux

/-- The induced cohomology maps commute with the refinement maps on cohomology. -/
theorem homologyMap_coeff_refine (q : ℤ) (x : (compactTotal C F).homology q) :
    HomologicalComplex.homologyMap (cechRefine C D f h G) q
        (HomologicalComplex.homologyMap (cechCoeffMap C u) q x) =
      HomologicalComplex.homologyMap (cechCoeffMap D u) q
        (HomologicalComplex.homologyMap (cechRefine C D f h F) q x) := by
  have h' := congrArg (fun φ : compactTotal C F ⟶ compactTotal D G =>
      HomologicalComplex.homologyMap φ q x)
    (cechCoeffMap_refine u C D f h)
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at h'
  exact h'

end CechCoeffAux

/-- On the direct sum of the cohomology groups of all covers: apply the cohomology map of the
coefficient map on each summand and include it into the target model. -/
def cechCoeffSum (q : ℤ) : sumCovers F q →ₗ[R] compactCechH G q :=
  DirectSum.toModule R (CoverIndex X) (compactCechH G q) fun U =>
    ((refinementRelations G q).mkQ.comp (coverIn G q U.2)).comp
      (HomologicalComplex.homologyMap (cechCoeffMap U.2 u) q).hom

theorem cechCoeffSum_coverIn (q : ℤ) (x : (compactTotal C F).homology q) :
    cechCoeffSum u q (coverIn F q C x) =
      (refinementRelations G q).mkQ (coverIn G q C
        (HomologicalComplex.homologyMap (cechCoeffMap C u) q x)) := by
  simp only [cechCoeffSum, coverIn, DirectSum.toModule_lof]
  rfl

/-- The relations of the model for `F` are sent to zero. -/
theorem cechCoeffSum_relations (q : ℤ) :
    refinementRelations F q ≤ LinearMap.ker (cechCoeffSum u q) := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨n, m, C, D, f, h, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, cechCoeffSum_coverIn, cechCoeffSum_coverIn,
    sub_eq_zero, coverIn_refine C D f h G q (HomologicalComplex.homologyMap (cechCoeffMap C u) q x),
    CechCoeffAux.homologyMap_coeff_refine]

/-- The map induced on the direct-limit Čech cohomology by a morphism of K-presheaves. -/
def coefficient (q : ℤ) : compactCechH F q →ₗ[R] compactCechH G q :=
  Submodule.liftQ (refinementRelations F q) (cechCoeffSum u q) (cechCoeffSum_relations u q)

/-- The generator formula: on the class of `x` from the cover `C`, `coefficient u q` is the class of
`H^q(cechCoeffMap C u) x` in the same cover. -/
theorem cechHMap_in (q : ℤ) (x : (compactTotal C F).homology q) :
    coefficient u q ((refinementRelations F q).mkQ (coverIn F q C x)) =
      (refinementRelations G q).mkQ (coverIn G q C
        (HomologicalComplex.homologyMap (cechCoeffMap C u) q x)) := by
  unfold coefficient
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact cechCoeffSum_coverIn u C q x
end

section
variable {R X : Type} [CommRing R] [TopologicalSpace X] (F : KComplex R X)

/-- Apply canonical truncation at zero to each compact set. Degree zero
is taken modulo coboundaries, so every restriction descends to it. -/
def truncKComplex : KComplex R X where
  obj K := (F.obj K).truncGE 0
  res K L h := CochainComplex.truncGEMap (F.res K L h) 0
  res_id K := by
    dsimp only
    rw [F.res_id]
    exact HomologicalComplex.truncGEMap_id (F.obj K) (ComplexShape.embeddingUpIntGE 0)
  res_comp K L M h g := by
    dsimp only
    rw [← F.res_comp K L M h g]
    exact (HomologicalComplex.truncGEMap_comp (F.res K L h) (F.res L M g)
      (ComplexShape.embeddingUpIntGE 0)).symm

/-- The coefficient morphism inducing the second arrow in (A.5.3)
for a single complex, natural in compact subsets. -/
def truncArrow : KArrow F (truncKComplex F) where
  app K := (F.obj K).πTruncGE 0
  naturality K L h := (CochainComplex.πTruncGE_naturality (F.res K L h) 0).symm
end

section
/-- The coefficient presheaf of Pardon (A.5.1), placed in degree zero as
in Definition A.4.10. Purity is only needed for the subsequent sheaf
and comparison theorems. -/
noncomputable def zeroKComplex {R X : Type} [CommRing R] [TopologicalSpace X]
    (F : KComplex R X) : KComplex R X where
  obj K := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj ((F.obj K).homology 0)
  res K L h := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
    (HomologicalComplex.homologyMap (F.res K L h) 0)
  res_id K := by
    simp only [F.res_id, HomologicalComplex.homologyMap_id]
    exact (CochainComplex.singleFunctor (ModuleCat.{0} R) (0 : ℤ)).map_id _
  res_comp K L M h g := by
    rw [← Functor.map_comp, ← HomologicalComplex.homologyMap_comp, F.res_comp]
end

section
/-! ### The map for a single complex -/

section Single

variable {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ)

/-- The zero-cycles of `K` map to the degree zero term of the truncation by the projection. -/
def zeroCyclesToTrunc : K.cycles 0 ⟶ (K.truncGE 0).X 0 :=
  K.iCycles 0 ≫ (K.πTruncGE 0).f 0

/-- Coboundaries project to zero in the truncation: the degree `-1` term of the truncation
vanishes. -/
theorem toCycles_zeroCyclesToTrunc : (K.sc 0).toCycles ≫ zeroCyclesToTrunc K = 0 := by
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 := ComplexShape.prev_eq' _ (by simp)
  have hz : Limits.IsZero ((K.truncGE 0).X ((ComplexShape.up ℤ).prev 0)) := by
    refine HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntGE 0) _ ?_
    intro i
    rw [ComplexShape.embeddingUpIntGE_f, hprev]
    omega
  unfold zeroCyclesToTrunc
  rw [← Category.assoc]
  have h1 : (K.sc 0).toCycles ≫ K.iCycles 0 = K.d ((ComplexShape.up ℤ).prev 0) 0 :=
    HomologicalComplex.toCycles_i K _ _
  rw [h1, ← HomologicalComplex.Hom.comm]
  rw [hz.eq_of_tgt ((K.πTruncGE 0).f _) 0, Limits.zero_comp]

/-- The map `H⁰K ⟶ (τ_{≥0}K)⁰`, from the universal property of `H⁰K` as a quotient of the
zero-cycles: a cycle goes to the class of its image under the projection to the truncation. -/
def homologyToTruncGE0 : K.homology 0 ⟶ (K.truncGE 0).X 0 :=
  (K.sc 0).descHomology (zeroCyclesToTrunc K) (toCycles_zeroCyclesToTrunc K)

/-- The defining formula: first take the cycle to its class and then embed, or first include
the cycle into `K` and then project. -/
theorem homologyπ_homologyToTruncGE0 :
    K.homologyπ 0 ≫ homologyToTruncGE0 K = K.iCycles 0 ≫ (K.πTruncGE 0).f 0 :=
  (K.sc 0).π_descHomology (zeroCyclesToTrunc K) (toCycles_zeroCyclesToTrunc K)

/-- The degree zero component is determined by the defining formula. -/
theorem homologyToTruncGE0_ext {g g' : K.homology 0 ⟶ (K.truncGE 0).X 0}
    (h : K.homologyπ 0 ≫ g = K.homologyπ 0 ≫ g') : g = g' :=
  (cancel_epi (K.homologyπ 0)).mp h

/-- The map vanishes on the next differential of the truncation. -/
theorem homologyToTruncGE0_d (k : ℤ) :
    homologyToTruncGE0 K ≫ (K.truncGE 0).d 0 k = 0 := by
  refine (cancel_epi (K.homologyπ 0)).mp ?_
  rw [← Category.assoc, homologyπ_homologyToTruncGE0, Category.assoc,
    HomologicalComplex.Hom.comm, ← Category.assoc, HomologicalComplex.iCycles_d,
    Limits.zero_comp, Limits.comp_zero]

/-- The cochain map from the one-term complex `H⁰K[0]` to the truncation `τ_{≥0}K`. -/
def degreeZeroInclusionApp :
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (K.homology 0) ⟶ K.truncGE 0 :=
  HomologicalComplex.mkHomFromSingle (homologyToTruncGE0 K)
    (fun k _ => homologyToTruncGE0_d K k)

theorem degreeZeroInclusionApp_f :
    (degreeZeroInclusionApp K).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.homology 0)).hom ≫
        homologyToTruncGE0 K :=
  HomologicalComplex.mkHomFromSingle_f _ _

end Single

/-! ### Naturality and the morphism of K-presheaves -/

section Natural

variable {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{0} R) ℤ} (φ : K ⟶ L)

/-- The map `H⁰K → (τ_{≥0}K)⁰` is natural in the complex. -/
theorem homologyToTruncGE0_natural :
    HomologicalComplex.homologyMap φ 0 ≫ homologyToTruncGE0 L =
      homologyToTruncGE0 K ≫ (CochainComplex.truncGEMap φ 0).f 0 := by
  refine (cancel_epi (K.homologyπ 0)).mp ?_
  have hn : (K.πTruncGE 0).f 0 ≫ (CochainComplex.truncGEMap φ 0).f 0 =
      φ.f 0 ≫ (L.πTruncGE 0).f 0 := by
    rw [← HomologicalComplex.comp_f, CochainComplex.πTruncGE_naturality,
      HomologicalComplex.comp_f]
  have e1 : K.homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0 ≫ homologyToTruncGE0 L =
      K.iCycles 0 ≫ φ.f 0 ≫ (L.πTruncGE 0).f 0 := by
    rw [HomologicalComplex.homologyπ_naturality_assoc, homologyπ_homologyToTruncGE0,
      HomologicalComplex.cyclesMap_i_assoc]
  have e2 : K.homologyπ 0 ≫ homologyToTruncGE0 K ≫ (CochainComplex.truncGEMap φ 0).f 0 =
      K.iCycles 0 ≫ φ.f 0 ≫ (L.πTruncGE 0).f 0 := by
    rw [reassoc_of% (homologyπ_homologyToTruncGE0 K), hn]
  rw [e1, e2]

end Natural

variable {R X : Type} [CommRing R] [TopologicalSpace X] (F : KComplex R X)

/-- The natural embedding of the degree-zero cohomology presheaf into the canonical truncation
(Pardon, (A.5.3), third arrow, for a single complex of K-presheaves). -/
def zeroArrow : KArrow (zeroKComplex F) (truncKComplex F) where
  app K := degreeZeroInclusionApp (F.obj K)
  naturality K L h := by
    have key := homologyToTruncGE0_natural (F.res K L h)
    refine HomologicalComplex.from_single_hom_ext ?_
    show ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (HomologicalComplex.homologyMap (F.res K L h) 0) ≫
          degreeZeroInclusionApp (F.obj L)).f 0 =
      (degreeZeroInclusionApp (F.obj K) ≫ CochainComplex.truncGEMap (F.res K L h) 0).f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.single_map_f_self, degreeZeroInclusionApp_f, degreeZeroInclusionApp_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [key]

/-- On zero-cycles the embedding is the projection: first take the class of a cycle and then
embed, or first include the cycle into the complex and then project to the truncation. -/
theorem degreeZeroInclusion_cycles (K : KSet X) :
    (F.obj K).homologyπ 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv ≫
      ((zeroArrow F).app K).f 0 =
    (F.obj K).iCycles 0 ≫ ((truncArrow F).app K).f 0 := by
  show (F.obj K).homologyπ 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv ≫
      (degreeZeroInclusionApp (F.obj K)).f 0 =
    (F.obj K).iCycles 0 ≫ ((F.obj K).πTruncGE 0).f 0
  rw [degreeZeroInclusionApp_f, Iso.inv_hom_id_assoc]
  exact homologyπ_homologyToTruncGE0 _
end


/-! ## The public API of Definition A.4.10 and the comparison (A.5.3) -/

section API
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Pardon (A.5.3) for a single complex: in every degree the three arrows
`H^q F(X) → Ȟ^q(X; F) → Ȟ^q(X; τ_{≥0} F) ← Ȟ^q(X; H^0 F)` are bijective.  Only a definition of
the *predicate*; Proposition A.5.4 below asserts it for pure homotopy K-sheaves. -/
def comparison (F : KComplex R X) : Prop :=
  ∀ q : ℤ, Function.Bijective (augment F q) ∧
    Function.Bijective (coefficient (truncArrow F) q) ∧
    Function.Bijective (coefficient (zeroArrow F) q)

/-- The canonical comparison `H^q F(X) → Ȟ^q(X; H^0 F)` of (A.5.1): the composite of the first
two arrows of (A.5.3) with the *inverse of the third arrow*, which is only available once the
third arrow is bijective.  Nothing here replaces the canonical composite by "some isomorphism". -/
def canonicalComparison (F : KComplex R X) (q : ℤ)
    (h3 : Function.Bijective (coefficient (zeroArrow F) q)) :
    ↥((F.obj ⟨Set.univ, isCompact_univ⟩).homology q) →ₗ[R] compactCechH (zeroKComplex F) q :=
  ((LinearEquiv.ofBijective (coefficient (zeroArrow F) q) h3).symm : _ →ₗ[R] _) ∘ₗ
    (coefficient (truncArrow F) q ∘ₗ augment F q)

/-- Uniqueness formula for the inverse of the third arrow: the canonical comparison is the
unique linear map `φ` with `third ∘ φ = second ∘ first`. -/
theorem canonicalComparison_spec (F : KComplex R X) (q : ℤ)
    (h3 : Function.Bijective (coefficient (zeroArrow F) q)) :
    coefficient (zeroArrow F) q ∘ₗ canonicalComparison F q h3 =
      coefficient (truncArrow F) q ∘ₗ augment F q :=
  LinearMap.ext fun x => (LinearEquiv.ofBijective _ h3).apply_symm_apply _

theorem canonicalComparison_unique (F : KComplex R X) (q : ℤ)
    (h3 : Function.Bijective (coefficient (zeroArrow F) q))
    (φ : ↥((F.obj ⟨Set.univ, isCompact_univ⟩).homology q) →ₗ[R] compactCechH (zeroKComplex F) q)
    (hφ : coefficient (zeroArrow F) q ∘ₗ φ = coefficient (truncArrow F) q ∘ₗ augment F q) :
    φ = canonicalComparison F q h3 :=
  LinearMap.ext fun x => h3.1 (by
    have h1 := congrArg (fun ψ => ψ x) hφ
    have h2 := congrArg (fun ψ => ψ x) (canonicalComparison_spec F q h3)
    exact h1.trans h2.symm)

end API

/-! ## K-presheaves of modules as complexes in degree zero; stupid columns; hypotheses -/

section Modules
variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- A K-presheaf of modules viewed as a complex of K-presheaves concentrated in degree zero
(Definition A.4.10, last sentence). -/
def moduleKComplex (G : CompactModule R X) : KComplex R X where
  obj K := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (G.obj K)
  res K L h := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (G.res K L (show L ≤ K from h))
  res_id K := by
    dsimp only
    rw [G.res_id]
    exact (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_id _
  res_comp K L M h g := by
    dsimp only
    rw [← Functor.map_comp, G.res_comp]

/-- A morphism of K-presheaves of modules, as a morphism of complexes in degree zero. -/
def moduleKArrow {G H : CompactModule R X} (u : G.Hom H) :
    KArrow (moduleKComplex G) (moduleKComplex H) where
  app K := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (u.app (Opposite.op K))
  naturality K L h := by
    dsimp only [moduleKComplex]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact u.naturality (homOfLE (show L ≤ K from h)).op

/-- The `p`-th graded piece `K ↦ F(K)^p` of a complex of K-presheaves, a K-presheaf of modules. -/
def stupidColumn (F : KComplex R X) (p : ℤ) : CompactModule R X where
  obj K := (F.obj K).X p
  res K L h := (F.res K L h).f p
  res_id K := by
    dsimp only
    rw [F.res_id]
    rfl
  res_comp K L M h g := by
    dsimp only
    rw [← HomologicalComplex.comp_f, F.res_comp]

/-- The differential `F^p → F^{p+1}` as a morphism of K-presheaves of modules. -/
def stupidDiff (F : KComplex R X) (p : ℤ) : (stupidColumn F p).Hom (stupidColumn F (p + 1)) where
  app K := (F.obj K.unop).d p (p + 1)
  naturality K L h := by
    exact (F.res K.unop L.unop (show L.unop.1 ⊆ K.unop.1 from leOfHom h.unop)).comm p (p + 1)

/-- `F^p = 0` for `p` small, uniformly in `K` (Lemma A.4.13: bounded below). -/
def boundedBelowK (F : KComplex R X) : Prop :=
  ∃ N : ℤ, ∀ (K : KSet X) (i : ℤ), i < N → Subsingleton ↥((F.obj K).X i)

/-- `H^i F = 0` for `i << 0`, uniformly in the compact set (Lemmas A.4.17–19). -/
def lowerVanishing (F : KComplex R X) : Prop :=
  ∃ N : ℤ, ∀ (K : KSet X) (i : ℤ), i < N → Subsingleton ↥((F.obj K).homology i)

/-- All stalks of `F` are acyclic: `H^q F_x = 0` for every `x` and `q`. -/
def acyclicStalks (F : KComplex R X) : Prop :=
  ∀ (x : X) (q : ℤ), Subsingleton ↥((pointValue F x).homology q)

/-- The stalks of a K-presheaf of modules vanish. -/
def vanishingStalks (G : CompactModule R X) : Prop :=
  ∀ x : X, Subsingleton ↥(compactStalk G x)

end Modules

/-! ## Statements A.4.11–A.4.19 (not proved here) -/

section Statements
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Lemma A.4.12: `Ȟ^•` preserves quasi-isomorphisms of complexes of K-presheaves.  No
hypothesis on the K-presheaves beyond the objectwise quasi-isomorphism. -/
def QuasiIsoInvarianceStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ (F G : KComplex R X) (u : KArrow F G), objectwiseIso u →
    ∀ q : ℤ, Function.Bijective (coefficient u q)

/-- Proposition A.4.14: for `F` satisfying (hShK 1) and (hShK 2), the canonical map
`H^q F(X) → Ȟ^q(X; F)` (the augmentation, first arrow of (A.5.3)) is an isomorphism. -/
def HomotopySheafSelfStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ F : KComplex R X, emptyDescent F → mvDescent F →
    ∀ q : ℤ, Function.Bijective (augment F q)

/-- Lemma A.4.15: for a K-presheaf of modules satisfying (ShK 1) and (ShK 2), the canonical map
`F(X) → Ȟ^0(X; F)` is an isomorphism (the augmentation of `F` placed in degree zero; the
identification `H^0(F(X)[0]) = F(X)` is the canonical one). -/
def ModuleZeroStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ F : CompactModule R X, shKOne F → shKTwo F →
    Function.Bijective (augment (moduleKComplex F) 0)

/-- Lemma A.4.16: if `F` satisfies (ShK 1) and (ShK 3) and all stalks of `F` vanish, then
`Ȟ^• (X; F) = 0`.  The hypothesis (ShK 1) `F(∅) = 0` (Def A.1.1) is necessary: without it the
statement is false (see `Impl/Full/HA/CechEmptyNormalizationRegression.lean`). -/
def StalksVanishStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ F : CompactModule R X, shKOne F → shKThree F → vanishingStalks F →
    ∀ q : ℤ, Subsingleton (compactCechH (moduleKComplex F) q)

/-- Lemma A.4.17: if `F` satisfies (hShK 1), (hShK 3), `H^i F = 0` for `i << 0`, and `F` has acyclic
stalks, then `Ȟ^•(X; F) = 0`.  The hypothesis (hShK 1) `emptyDescent F` (Def A.2.5) is necessary:
without it the statement is false (see `Impl/Full/HA/CechEmptyNormalizationRegression.lean`). -/
def AcyclicStalksStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ F : KComplex R X, emptyDescent F → compactContinuity F → lowerVanishing F → acyclicStalks F →
    ∀ q : ℤ, Subsingleton (compactCechH F q)

/-- Proposition A.4.18: for `F`, `G` satisfying (hShK 1) and (hShK 3) with `H^i = 0` for `i << 0`, a
morphism inducing a quasi-isomorphism on all stalks induces an isomorphism on `Ȟ^•`.  The hypotheses
(hShK 1) `emptyDescent F`, `emptyDescent G` (Def A.2.5) are necessary: without them the statement
is false (see `Impl/Full/HA/CechEmptyNormalizationRegression.lean`). -/
def StalkwiseInvarianceStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ (F G : KComplex R X), emptyDescent F → emptyDescent G → compactContinuity F →
    compactContinuity G →
    lowerVanishing F → lowerVanishing G → ∀ u : KArrow F G, stalkQuasiIso u →
      ∀ q : ℤ, Function.Bijective (coefficient u q)

/-- Corollary A.4.19: a morphism of homotopy K-sheaves with `H^i = 0` for `i << 0` is an
objectwise quasi-isomorphism iff it is a quasi-isomorphism on every stalk. -/
def QuasiIsoOnStalksStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ (F G : KComplex R X), homK F → homK G → lowerVanishing F → lowerVanishing G →
    ∀ u : KArrow F G, objectwiseIso u ↔ stalkQuasiIso u

end Statements

/-! ## Lemma A.4.13: the hypercohomology spectral sequence -/

section SpectralSequences
variable (R : Type) [CommRing R]

/-- A cohomological spectral sequence of `R`-modules starting at `E₁`.  `E r p q` is the page
`E_{r+1}^{p,q}`; the differential `d r` has bidegree `(r+1, -r)`; the bidegrees of source and
target are given by explicit equations so that no transport of structure is needed; and
`E_{r+2} = H(E_{r+1}, d_{r+1})` is data (`pageIso`), computed as the homology of the short complex
through `(p,q)`. -/
structure SpectralSequence where
  E : ℕ → ℤ → ℤ → ModuleCat.{0} R
  d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r + 1 → q' = q - r → (E r p q ⟶ E r p' q')
  d_sq : ∀ (r : ℕ) (p q p' q' p'' q'' : ℤ) (h₁ : p' = p + r + 1) (h₂ : q' = q - r)
    (h₃ : p'' = p' + r + 1) (h₄ : q'' = q' - r),
    d r p q p' q' h₁ h₂ ≫ d r p' q' p'' q'' h₃ h₄ = 0
  pageIso : ∀ (r : ℕ) (p q p₀ q₀ p₁ q₁ : ℤ) (h₁ : p = p₀ + r + 1) (h₂ : q = q₀ - r)
      (h₃ : p₁ = p + r + 1) (h₄ : q₁ = q - r),
    E (r + 1) p q ≅ (ShortComplex.mk (d r p₀ q₀ p q h₁ h₂) (d r p q p₁ q₁ h₃ h₄)
      (d_sq r p₀ q₀ p q p₁ q₁ h₁ h₂ h₃ h₄)).homology

variable {R}

/-- Strong convergence of `S` to the abutment `H`: a decreasing filtration of each `H n`,
exhaustive and separated (finite in each degree), and every `(p, q)` entry stabilizes
(all differentials into and out of it vanish from some page on) to the graded piece
`Fil^p H^{p+q} / Fil^{p+1} H^{p+q}`. -/
def SpectralSequence.ConvergesTo (S : SpectralSequence R) (H : ℤ → Type)
    [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)] : Prop :=
  ∃ fil : ∀ n : ℤ, ℤ → Submodule R (H n),
    (∀ n s, fil n (s + 1) ≤ fil n s) ∧
    (∀ n, ∃ s₀, ∀ s ≤ s₀, fil n s = ⊤) ∧
    (∀ n, ∃ s₁, ∀ s ≥ s₁, fil n s = ⊥) ∧
    ∀ p q : ℤ, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (∀ (p' q' : ℤ) (h₁ : p' = p + r + 1) (h₂ : q' = q - r), S.d r p q p' q' h₁ h₂ = 0) ∧
      (∀ (p₀ q₀ : ℤ) (h₁ : p = p₀ + r + 1) (h₂ : q = q₀ - r), S.d r p₀ q₀ p q h₁ h₂ = 0) ∧
      Nonempty ((↥(fil (p + q) p) ⧸ (fil (p + q) (p + 1)).comap (fil (p + q) p).subtype) ≃ₗ[R]
        S.E r p q)

end SpectralSequences

section HyperSS
variable (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Lemma A.4.13: for a *bounded below* complex `F` of K-presheaves there is a convergent
spectral sequence `E₁^{p,q} = Ȟ^q(X; F^p) ⇒ Ȟ^{p+q}(X; F)`.  The identification of `E₁` is part
of the statement, and `d₁` is the map induced on `Ȟ^q` by the differential `F^p → F^{p+1}`;
the abutment filtration is existential, as in the paper. -/
def HypercohomologySpectralSequenceStatement : Prop :=
  ∀ F : KComplex R X, boundedBelowK F →
    ∃ S : SpectralSequence R,
      (∃ e1 : ∀ p q : ℤ, S.E 0 p q ≃ₗ[R] compactCechH (moduleKComplex (stupidColumn F p)) q,
        ∀ (p q : ℤ) (x : S.E 0 p q),
          e1 (p + 1) q (S.d 0 p q (p + 1) q (by simp) (by simp) x) =
            coefficient (moduleKArrow (stupidDiff F p)) q (e1 p q x)) ∧
      S.ConvergesTo (fun n => compactCechH F n)

end HyperSS


section ColsBody

/-! ## Finite-column total complexes (Pardon, (A.5.2)–(A.5.3))

We first work with a single sequence of complexes `C p` and maps `w p : C p ⟶ C (p+1)` with
`w p ≫ w (p+1) = 0`, and build the total complex `[C_0 → C_1[-1] → ⋯ → C_n[-n]]`
with differential `(d x)_p = (-1)^p d (x_p) + w_{p-1} (x_{p-1})`. -/

namespace ColTot

section
variable {R : Type} [CommRing R] (C : ℕ → ComplexOf R) (w : ∀ p : ℕ, C p ⟶ C (p+1)) (n : ℕ)

/-- Graded piece of the total complex in degree `m`. -/
abbrev Gr (m : ℤ) : Type := ∀ p : Fin (n+1), ↥((C (p : ℕ)).X (m - ((p : ℕ) : ℤ)))

/-- Horizontal map with an explicit identification of internal degrees (no sign). -/
def hStep (p : ℕ) {i j : ℤ} (e : i = j) : (C p).X i →ₗ[R] (C (p+1)).X j := by
  subst j
  exact ((w p).f i).hom

theorem hStep_apply (p : ℕ) {i j : ℤ} (e : i = j) (y : (C p).X i) :
    hStep C w p e y = cast (congrArg (fun k => ↥((C (p+1)).X k)) e) ((w p).f i y) := by
  subst j
  rfl

theorem hStep_sq (hw : ∀ p, w p ≫ w (p+1) = 0) (p : ℕ) {i j k : ℤ} (e : i = j) (e' : j = k)
    (y : (C p).X i) : hStep C w (p+1) e' (hStep C w p e y) = 0 := by
  subst k
  subst j
  change ((w (p+1)).f i) (((w p).f i) y) = 0
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, hw p, HomologicalComplex.zero_f]
  rfl

/-- Vertical map of column `p`, with the sign `(-1)^p`. -/
def vStep (p : ℕ) (i j : ℤ) : (C p).X i →ₗ[R] (C p).X j :=
  ((-1 : R) ^ p) • ((C p).d i j).hom

theorem vStep_apply (p : ℕ) (i j : ℤ) (y : (C p).X i) :
    vStep C p i j y = ((-1 : R) ^ p) • (C p).d i j y := rfl

theorem vStep_sq (p : ℕ) (i j k : ℤ) (y : (C p).X i) :
    vStep C p j k (vStep C p i j y) = 0 := by
  rw [vStep_apply, vStep_apply, map_smul, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  change ((-1 : R) ^ p) • (((-1 : R) ^ p) • (0 : (C p).X k)) = 0
  rw [smul_zero, smul_zero]

theorem mixed (p : ℕ) {i i' j j' : ℤ} (e : i = i') (e' : j = j') (y : (C p).X i) :
    vStep C (p+1) i' j' (hStep C w p e y) + hStep C w p e' (vStep C p i j y) = 0 := by
  subst i'
  subst j'
  change ((-1 : R) ^ (p+1)) • (C (p+1)).d i j ((w p).f i y) +
    (w p).f j (((-1 : R) ^ p) • (C p).d i j y) = 0
  rw [map_smul, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm,
    ← add_smul, show ((-1 : R) ^ (p+1) + (-1) ^ p) = 0 by ring, zero_smul]

/-- The horizontal part of the total differential, component `p`. -/
def hor (m : ℤ) : (p : Fin (n+1)) → (Gr C n m →ₗ[R] (C (p : ℕ)).X (m + 1 - ((p : ℕ) : ℤ)))
  | ⟨0, _⟩ => 0
  | ⟨p+1, hp⟩ => (hStep C w p (i := m - (p : ℤ)) (j := m + 1 - ((p+1 : ℕ) : ℤ)) (by omega)).comp
      (LinearMap.proj (R := R) (φ := fun q : Fin (n+1) => ↥((C (q : ℕ)).X (m - ((q : ℕ) : ℤ))))
        (⟨p, by omega⟩ : Fin (n+1)))

theorem hor_zero (m : ℤ) (h : 0 < n + 1) (x : Gr C n m) : hor C w n m ⟨0, h⟩ x = 0 := rfl

theorem hor_succ (m : ℤ) (p : ℕ) (hp : p + 1 < n + 1) (x : Gr C n m) :
    hor C w n m ⟨p+1, hp⟩ x =
      hStep C w p (i := m - (p : ℤ)) (j := m + 1 - ((p+1 : ℕ) : ℤ)) (by omega)
        (x ⟨p, by omega⟩) := rfl

/-- The total differential. -/
def D (m : ℤ) : Gr C n m →ₗ[R] Gr C n (m+1) :=
  LinearMap.pi fun p => (vStep C (p : ℕ) (m - ((p : ℕ) : ℤ)) (m + 1 - ((p : ℕ) : ℤ))).comp
    (LinearMap.proj p) + hor C w n m p

theorem D_apply (m : ℤ) (x : Gr C n m) (p : Fin (n+1)) :
    D C w n m x p = vStep C (p : ℕ) (m - ((p : ℕ) : ℤ)) (m + 1 - ((p : ℕ) : ℤ)) (x p) +
      hor C w n m p x := rfl

theorem D_sq (hw : ∀ p, w p ≫ w (p+1) = 0) (m : ℤ) (x : Gr C n m) :
    D C w n (m+1) (D C w n m x) = 0 := by
  funext ⟨p, hp⟩
  match p with
  | 0 =>
    change vStep C 0 (m + 1 - ((0 : ℕ) : ℤ)) (m + 1 + 1 - ((0 : ℕ) : ℤ))
      (vStep C 0 (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) (x ⟨0, hp⟩) + 0) + 0 = 0
    rw [add_zero, add_zero, vStep_sq]
  | p+1 =>
    have h2 : hStep C w p (i := m + 1 - (p : ℤ)) (j := m + 1 + 1 - ((p+1 : ℕ) : ℤ)) (by omega)
        (hor C w n m ⟨p, by omega⟩ x) = 0 := by
      match p with
      | 0 => rw [hor_zero, map_zero]
      | q+1 => rw [hor_succ, hStep_sq C w hw]
    change vStep C (p+1) (m + 1 - ((p+1 : ℕ) : ℤ)) (m + 1 + 1 - ((p+1 : ℕ) : ℤ))
        (vStep C (p+1) (m - ((p+1 : ℕ) : ℤ)) (m + 1 - ((p+1 : ℕ) : ℤ)) (x ⟨p+1, hp⟩) +
          hStep C w p (i := m - (p : ℤ)) (j := m + 1 - ((p+1 : ℕ) : ℤ)) (by omega)
            (x ⟨p, by omega⟩)) +
      hStep C w p (i := m + 1 - (p : ℤ)) (j := m + 1 + 1 - ((p+1 : ℕ) : ℤ)) (by omega)
        (vStep C p (m - (p : ℤ)) (m + 1 - (p : ℤ)) (x ⟨p, by omega⟩) +
          hor C w n m ⟨p, by omega⟩ x) = 0
    rw [map_add, map_add, vStep_sq, h2, zero_add, add_zero]
    exact mixed C w p _ _ _

/-- The total complex. -/
def tot (hw : ∀ p, w p ≫ w (p+1) = 0) : ComplexOf R :=
  CochainComplex.of (fun m => ModuleCat.of R (Gr C n m))
    (fun m => ModuleCat.ofHom (D C w n m)) (by
      intro m
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact D_sq C w n hw m x)

theorem tot_d (hw : ∀ p, w p ≫ w (p+1) = 0) (m : ℤ) :
    (tot C w n hw).d m (m+1) = ModuleCat.ofHom (D C w n m) :=
  CochainComplex.of_d _ _ _ m

end

section
variable {R : Type} [CommRing R] {C C' C'' : ℕ → ComplexOf R} {w : ∀ p : ℕ, C p ⟶ C (p+1)}
  {w' : ∀ p : ℕ, C' p ⟶ C' (p+1)} {w'' : ∀ p : ℕ, C'' p ⟶ C'' (p+1)} (n : ℕ)
  (hw : ∀ p, w p ≫ w (p+1) = 0) (hw' : ∀ p, w' p ≫ w' (p+1) = 0)
  (hw'' : ∀ p, w'' p ≫ w'' (p+1) = 0)

/-- Columnwise map on graded pieces. -/
def G (g : ∀ p, C p ⟶ C' p) (m : ℤ) : Gr C n m →ₗ[R] Gr C' n m :=
  LinearMap.pi fun p => ((g (p : ℕ)).f (m - ((p : ℕ) : ℤ))).hom.comp (LinearMap.proj p)

theorem G_apply (g : ∀ p, C p ⟶ C' p) (m : ℤ) (x : Gr C n m) (p : Fin (n+1)) :
    G n g m x p = (g (p : ℕ)).f (m - ((p : ℕ) : ℤ)) (x p) := rfl

theorem g_vStep (g : ∀ p, C p ⟶ C' p) (p : ℕ) (i j : ℤ) (y : (C p).X i) :
    (g p).f j (vStep C p i j y) = vStep C' p i j ((g p).f i y) := by
  rw [vStep_apply, vStep_apply, map_smul, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.Hom.comm]

theorem g_hStep (g : ∀ p, C p ⟶ C' p) (hg : ∀ p, w p ≫ g (p+1) = g p ≫ w' p)
    (p : ℕ) {i j : ℤ} (e : i = j) (y : (C p).X i) :
    (g (p+1)).f j (hStep C w p e y) = hStep C' w' p e ((g p).f i y) := by
  subst j
  change (g (p+1)).f i ((w p).f i y) = (w' p).f i ((g p).f i y)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, hg p]

theorem D_G (g : ∀ p, C p ⟶ C' p) (hg : ∀ p, w p ≫ g (p+1) = g p ≫ w' p) (m : ℤ)
    (x : Gr C n m) : D C' w' n m (G n g m x) = G n g (m+1) (D C w n m x) := by
  funext ⟨p, hp⟩
  match p with
  | 0 =>
    change vStep C' 0 (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ))
        ((g 0).f (m - ((0 : ℕ) : ℤ)) (x ⟨0, hp⟩)) + 0 =
      (g 0).f (m + 1 - ((0 : ℕ) : ℤ)) (vStep C 0 (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ))
        (x ⟨0, hp⟩) + 0)
    rw [add_zero, add_zero, g_vStep]
  | p+1 =>
    change vStep C' (p+1) (m - ((p+1 : ℕ) : ℤ)) (m + 1 - ((p+1 : ℕ) : ℤ))
        ((g (p+1)).f (m - ((p+1 : ℕ) : ℤ)) (x ⟨p+1, hp⟩)) +
        hStep C' w' p (i := m - (p : ℤ)) (j := m + 1 - ((p+1 : ℕ) : ℤ)) (by omega)
          ((g p).f (m - (p : ℤ)) (x ⟨p, by omega⟩)) =
      (g (p+1)).f (m + 1 - ((p+1 : ℕ) : ℤ))
        (vStep C (p+1) (m - ((p+1 : ℕ) : ℤ)) (m + 1 - ((p+1 : ℕ) : ℤ)) (x ⟨p+1, hp⟩) +
          hStep C w p (i := m - (p : ℤ)) (j := m + 1 - ((p+1 : ℕ) : ℤ)) (by omega)
            (x ⟨p, by omega⟩))
    rw [map_add, g_vStep, g_hStep g hg]

/-- The induced chain map of total complexes. -/
def colMap (g : ∀ p, C p ⟶ C' p) (hg : ∀ p, w p ≫ g (p+1) = g p ≫ w' p) :
    tot C w n hw ⟶ tot C' w' n hw' :=
  CochainComplex.ofHom (fun m => ModuleCat.of R (Gr C n m))
    (fun m => ModuleCat.ofHom (D C w n m)) (fun m => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact D_sq C w n hw m x)
    (fun m => ModuleCat.of R (Gr C' n m))
    (fun m => ModuleCat.ofHom (D C' w' n m)) (fun m => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact D_sq C' w' n hw' m x)
    (fun m => ModuleCat.ofHom (G n g m))
    (fun m => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact D_G n g hg m x)

theorem colMap_apply (g : ∀ p, C p ⟶ C' p) (hg : ∀ p, w p ≫ g (p+1) = g p ≫ w' p) (m : ℤ)
    (x : Gr C n m) (p : Fin (n+1)) :
    (colMap n hw hw' g hg).f m x p = (g (p : ℕ)).f (m - ((p : ℕ) : ℤ)) (x p) := rfl

theorem colMap_congr (g g' : ∀ p, C p ⟶ C' p) (hg : ∀ p, w p ≫ g (p+1) = g p ≫ w' p)
    (hg' : ∀ p, w p ≫ g' (p+1) = g' p ≫ w' p) (h : ∀ p, g p = g' p) :
    colMap n hw hw' g hg = colMap n hw hw' g' hg' := by
  have e : g = g' := funext h
  subst e
  rfl

theorem colMap_id (hg : ∀ p, w p ≫ 𝟙 (C (p+1)) = 𝟙 (C p) ≫ w p) :
    colMap n hw hw (fun p => 𝟙 (C p)) hg = 𝟙 (tot C w n hw) := by
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem colMap_comp (g : ∀ p, C p ⟶ C' p) (hg : ∀ p, w p ≫ g (p+1) = g p ≫ w' p)
    (g' : ∀ p, C' p ⟶ C'' p) (hg' : ∀ p, w' p ≫ g' (p+1) = g' p ≫ w'' p)
    (hgg : ∀ p, w p ≫ (g (p+1) ≫ g' (p+1)) = (g p ≫ g' p) ≫ w'' p) :
    colMap n hw hw' g hg ≫ colMap n hw' hw'' g' hg' =
      colMap n hw hw'' (fun p => g p ≫ g' p) hgg := by
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end
end ColTot


/-- Finite-column data: columns of complexes of K-presheaves with horizontal maps squaring to
zero (Pardon, (A.5.2)). -/
structure KColumns (R X : Type) [CommRing R] [TopologicalSpace X] where
  col : ℕ → KComplex R X
  v : ∀ p : ℕ, KArrow (col p) (col (p+1))
  v_sq : ∀ (p : ℕ) (K : KSet X), (v p).app K ≫ (v (p+1)).app K = 0

/-- Morphisms of finite-column data. -/
structure KColumnsHom {R X : Type} [CommRing R] [TopologicalSpace X] (A B : KColumns R X) where
  app : ∀ p : ℕ, KArrow (A.col p) (B.col p)
  comm : ∀ (p : ℕ) (K : KSet X),
    (A.v p).app K ≫ (app (p+1)).app K = (app p).app K ≫ (B.v p).app K

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- the total complex `[A_0 → A_1[-1] → ⋯ → A_n[-n]]` of one compact set, a cochain complex of
R-modules -/
def KColumns.totalAt (A : KColumns R X) (n : ℕ) (K : KSet X) : ComplexOf R :=
  ColTot.tot (fun p => (A.col p).obj K) (fun p => (A.v p).app K) n (fun p => A.v_sq p K)

theorem KColumns.totalAt_X (A : KColumns R X) (n : ℕ) (K : KSet X) (m : ℤ) :
    (A.totalAt n K).X m =
      ModuleCat.of R (∀ p : Fin (n+1), ↥(((A.col p).obj K).X (m - ((p : ℕ) : ℤ)))) := rfl

theorem KColumns.totalAt_d (A : KColumns R X) (n : ℕ) (K : KSet X) (m : ℤ) :
    (A.totalAt n K).d m (m+1) =
      ModuleCat.ofHom (ColTot.D (fun p => (A.col p).obj K) (fun p => (A.v p).app K) n m) :=
  ColTot.tot_d _ _ _ _ m

theorem KColumns.totalAt_d_apply (A : KColumns R X) (n : ℕ) (K : KSet X) (m : ℤ)
    (x : (A.totalAt n K).X m) (p : Fin (n+1)) :
    (A.totalAt n K).d m (m+1) x p =
      ((-1 : R) ^ (p : ℕ)) • ((A.col p).obj K).d (m - ((p : ℕ) : ℤ)) (m + 1 - ((p : ℕ) : ℤ))
        (x p) +
      ColTot.hor (fun p => (A.col p).obj K) (fun p => (A.v p).app K) n m p x := by
  rw [KColumns.totalAt_d]
  rfl

/-- The total differential in column `0`: only the internal differential. -/
theorem KColumns.totalAt_d_apply_zero (A : KColumns R X) (n : ℕ) (K : KSet X) (m : ℤ)
    (x : (A.totalAt n K).X m) (h : 0 < n + 1) :
    (A.totalAt n K).d m (m+1) x ⟨0, h⟩ =
      ((A.col 0).obj K).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) (x ⟨0, h⟩) := by
  rw [KColumns.totalAt_d_apply]
  show ((-1 : R) ^ (0 : ℕ)) • ((A.col 0).obj K).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ))
    (x ⟨0, h⟩) + 0 = _
  rw [pow_zero, one_smul, add_zero]

/-- The total differential in column `p'+1`: signed internal differential plus the horizontal
map from column `p'` (with the degree identification `m - p' = m + 1 - (p'+1)`). -/
theorem KColumns.totalAt_d_apply_succ (A : KColumns R X) (n : ℕ) (K : KSet X) (m : ℤ)
    (x : (A.totalAt n K).X m) (p' : ℕ) (hp : p' + 1 < n + 1) :
    (A.totalAt n K).d m (m+1) x ⟨p'+1, hp⟩ =
      ((-1 : R) ^ (p' + 1)) •
        ((A.col (p'+1)).obj K).d (m - ((p'+1 : ℕ) : ℤ)) (m + 1 - ((p'+1 : ℕ) : ℤ))
          (x ⟨p'+1, hp⟩) +
      cast (congrArg (fun k => ↥(((A.col (p'+1)).obj K).X k))
          (show m - (p' : ℤ) = m + 1 - ((p'+1 : ℕ) : ℤ) by omega))
        (((A.v p').app K).f (m - (p' : ℤ)) (x ⟨p', by omega⟩)) := by
  rw [KColumns.totalAt_d_apply]
  exact congrArg _ (ColTot.hStep_apply _ _ p' _ _)

/-- the complex of K-presheaves (restriction maps induced columnwise) -/
def KColumns.total (A : KColumns R X) (n : ℕ) : KComplex R X where
  obj K := A.totalAt n K
  res K L h := ColTot.colMap n _ _ (fun p => (A.col p).res K L h)
    (fun p => ((A.v p).naturality K L h).symm)
  res_id K := by
    dsimp only
    rw [ColTot.colMap_congr n _ _ _ (fun p => 𝟙 _) _ (fun p => by simp)
      (fun p => (A.col p).res_id K)]
    exact ColTot.colMap_id n _ _
  res_comp K L M h g := by
    dsimp only
    rw [ColTot.colMap_comp n _ _ _ _ _ _ _ (fun p => by
      rw [← Category.assoc, ← (A.v p).naturality K L h, Category.assoc,
        ← (A.v p).naturality L M g, Category.assoc])]
    exact ColTot.colMap_congr n _ _ _ _ _ _ (fun p => (A.col p).res_comp K L M h g)

theorem KColumns.total_res_apply (A : KColumns R X) (n : ℕ) (K L : KSet X) (h : L.1 ⊆ K.1)
    (m : ℤ) (x : (A.totalAt n K).X m) (p : Fin (n+1)) :
    ((A.total n).res K L h).f m x p = ((A.col p).res K L h).f (m - ((p : ℕ) : ℤ)) (x p) := rfl

/-- functoriality in the column data -/
def KColumnsHom.totalMap {A B : KColumns R X} (φ : KColumnsHom A B) (n : ℕ) :
    KArrow (A.total n) (B.total n) where
  app K := ColTot.colMap n _ _ (fun p => (φ.app p).app K) (fun p => φ.comm p K)
  naturality K L h := by
    dsimp only [KColumns.total]
    rw [ColTot.colMap_comp n _ _ _ _ _ _ _ (fun p => by
        rw [← Category.assoc, ← (A.v p).naturality K L h, Category.assoc, φ.comm p L,
          ← Category.assoc]),
      ColTot.colMap_comp n _ _ _ _ _ _ _ (fun p => by
        rw [← Category.assoc, φ.comm p K, Category.assoc, Category.assoc,
          (B.v p).naturality K L h])]
    exact ColTot.colMap_congr n _ _ _ _ _ _ (fun p => (φ.app p).naturality K L h)

theorem KColumnsHom.totalMap_apply {A B : KColumns R X} (φ : KColumnsHom A B) (n : ℕ)
    (K : KSet X) (m : ℤ) (x : (A.totalAt n K).X m) (p : Fin (n+1)) :
    ((φ.totalMap n).app K).f m x p = ((φ.app p).app K).f (m - ((p : ℕ) : ℤ)) (x p) := rfl

/-- Identity morphism of column data. -/
def KColumnsHom.id (A : KColumns R X) : KColumnsHom A A where
  app p := KArrow.id (A.col p)
  comm p K := by simp [KArrow.id]

/-- Composition of morphisms of column data. -/
def KColumnsHom.comp {A B C : KColumns R X} (φ : KColumnsHom A B) (ψ : KColumnsHom B C) :
    KColumnsHom A C where
  app p := KArrow.comp (φ.app p) (ψ.app p)
  comm p K := by
    simp only [KArrow.comp]
    rw [← Category.assoc, φ.comm p K, Category.assoc, ψ.comm p K, Category.assoc]

theorem KColumnsHom.totalMap_id (A : KColumns R X) (n : ℕ) :
    (KColumnsHom.id A).totalMap n = KArrow.id (A.total n) := by
  apply KArrow.ext
  intro K
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem KColumnsHom.totalMap_comp {A B C : KColumns R X} (φ : KColumnsHom A B)
    (ψ : KColumnsHom B C) (n : ℕ) :
    (φ.comp ψ).totalMap n = KArrow.comp (φ.totalMap n) (ψ.totalMap n) := by
  apply KArrow.ext
  intro K
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-! ## Zero lemmas for functoriality of truncation / cohomology columns -/

section zeroLemmas
variable {R : Type} [CommRing R]

/-- Truncation `τ^{≥ i}` sends the zero chain map to zero. -/
theorem truncGEMap_zero (K L : ComplexOf R) (i : ℤ) :
    CochainComplex.truncGEMap (0 : K ⟶ L) i = 0 := by
  dsimp only [CochainComplex.truncGEMap]
  rw [← cancel_epi (HomologicalComplex.πTruncGE K (ComplexShape.embeddingUpIntGE i)),
    HomologicalComplex.πTruncGE_naturality, Limits.zero_comp, Limits.comp_zero]

/-- Truncation `τ^{≥ i}` is functorial. -/
theorem truncGEMap_comp' {K L M : ComplexOf R} (u : K ⟶ L) (v : L ⟶ M) (i : ℤ) :
    CochainComplex.truncGEMap (u ≫ v) i =
      CochainComplex.truncGEMap u i ≫ CochainComplex.truncGEMap v i :=
  HomologicalComplex.truncGEMap_comp u v _

/-- Truncation `τ^{≥ i}` preserves composites that vanish. -/
theorem truncGEMap_comp_eq_zero {K L M : ComplexOf R} (u : K ⟶ L) (v : L ⟶ M)
    (h : u ≫ v = 0) (i : ℤ) :
    CochainComplex.truncGEMap u i ≫ CochainComplex.truncGEMap v i = 0 := by
  rw [← truncGEMap_comp', h, truncGEMap_zero]

/-- Cohomology in a fixed degree preserves composites that vanish. -/
theorem homologyMap_comp_eq_zero {K L M : ComplexOf R} (u : K ⟶ L) (v : L ⟶ M)
    (h : u ≫ v = 0) (i : ℤ) :
    HomologicalComplex.homologyMap u i ≫ HomologicalComplex.homologyMap v i = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_zero]

/-- The degree-`0` single complex functor preserves composites that vanish. -/
theorem singleMap_comp_eq_zero {M N P : ModuleCat.{0} R} (f : M ⟶ N) (g : N ⟶ P)
    (h : f ≫ g = 0) :
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map f ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map g = 0 := by
  rw [← Functor.map_comp, h, Functor.map_zero]

end zeroLemmas


end ColsBody

/-! ## Definition A.4.21: pullback `f^* : Ȟ^•(Y; f_* F) → Ȟ^•(X; F)` -/

section Pullback
open scoped Classical DirectSum
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] (f : C(X, Y))

/-- Preimages of compact subsets of the Hausdorff space `Y` are compact, since `X` is compact. -/
theorem preimage_isCompact (L : KSet Y) : IsCompact (f ⁻¹' L.1) :=
  (L.2.isClosed.preimage f.continuous).isCompact

/-- A finite compact cover of `Y` pulls back to a finite compact cover of `X` with the same
index set (Definition A.4.21). -/
def pullCover {n : ℕ} (C : CompactCover Y n) : CompactCover X n where
  piece j := ⟨f ⁻¹' (C.piece j).1, preimage_isCompact f (C.piece j)⟩
  cover x := (C.cover (f x)).imp fun _ h => h

theorem pullCover_refines {n m : ℕ} {C : CompactCover Y n} {D : CompactCover Y m}
    {φ : Fin m → Fin n} (h : C.Refines D φ) : (pullCover f C).Refines (pullCover f D) φ :=
  fun j => Set.preimage_mono (h j)

/-- The identification of the Čech complex of the cover `C` of `Y` with coefficients in
`f_* F` with the Čech complex of the pulled back cover of `X` with coefficients in `F`
(Definition A.4.21): the two complexes have literally the same terms, since
`(f_* F)(⋂ C_S) = F(f⁻¹ ⋂ C_S) = F(⋂ f⁻¹ C_S)`. -/
def pullbackTotal {n : ℕ} (C : CompactCover Y n) (F : KComplex R X) :
    compactTotal C (directK f (preimage_isCompact f) F) ⟶ compactTotal (pullCover f C) F :=
  CochainComplex.ofHom
    (fun q => ModuleCat.of R (CechGraded C (directK f (preimage_isCompact f) F) q))
    (fun q => ModuleCat.ofHom (cechD C (directK f (preimage_isCompact f) F) q))
    (fun q => cechD_comp_zero' C q (directK f (preimage_isCompact f) F))
    (fun q => ModuleCat.of R (CechGraded (pullCover f C) F q))
    (fun q => ModuleCat.ofHom (cechD (pullCover f C) F q))
    (fun q => cechD_comp_zero' (pullCover f C) q F)
    (fun q => ModuleCat.ofHom LinearMap.id)
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

/-- The pullback chain map is compatible with the refinement maps. -/
theorem pullbackTotal_refine {n m : ℕ} (C : CompactCover Y n) (D : CompactCover Y m)
    (g : Fin m → Fin n) (h : C.Refines D g) (F : KComplex R X) :
    pullbackTotal f C F ≫ cechRefine (pullCover f C) (pullCover f D) g (pullCover_refines f h) F =
      cechRefine C D g h (directK f (preimage_isCompact f) F) ≫ pullbackTotal f D F := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => funext fun T => ?_
  show (cechRefine (pullCover f C) (pullCover f D) g (pullCover_refines f h) F).f q x p T =
    (cechRefine C D g h (directK f (preimage_isCompact f) F)).f q x p T
  simp only [cechRefine_apply]
  by_cases e : (T.val.image g).card = p + 1
  · simp only [dif_pos e]
    rfl
  · simp only [dif_neg e]

/-- The ambient map of `f^*` on the direct sum of the cohomologies of all covers. -/
def pullbackSum (F : KComplex R X) (q : ℤ) :
    sumCovers (directK f (preimage_isCompact f) F) q →ₗ[R] compactCechH F q :=
  DirectSum.toModule R (CoverIndex Y) (compactCechH F q) fun U =>
    ((refinementRelations F q).mkQ.comp (coverIn F q (pullCover f U.2))).comp
      (HomologicalComplex.homologyMap (pullbackTotal f U.2 F) q).hom

theorem pullbackSum_coverIn (F : KComplex R X) (q : ℤ) {n : ℕ} (C : CompactCover Y n)
    (x : (compactTotal C (directK f (preimage_isCompact f) F)).homology q) :
    pullbackSum f F q (coverIn (directK f (preimage_isCompact f) F) q C x) =
      (refinementRelations F q).mkQ (coverIn F q (pullCover f C)
        (HomologicalComplex.homologyMap (pullbackTotal f C F) q x)) := by
  simp only [pullbackSum, coverIn, DirectSum.toModule_lof]
  rfl

/-- Definition A.4.21: the ambient map of `f^*` kills the relations of the direct limit. -/
theorem pullbackSum_relations (F : KComplex R X) (q : ℤ) :
    refinementRelations (directK f (preimage_isCompact f) F) q ≤
      LinearMap.ker (pullbackSum f F q) := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨n, m, C, D, g, h, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, pullbackSum_coverIn, pullbackSum_coverIn,
    sub_eq_zero, coverIn_refine (pullCover f C) (pullCover f D) g (pullCover_refines f h) F q
      (HomologicalComplex.homologyMap (pullbackTotal f C F) q x)]
  have h' := congrArg
    (fun φ : compactTotal C (directK f (preimage_isCompact f) F) ⟶
      compactTotal (pullCover f D) F => HomologicalComplex.homologyMap φ q x)
    (pullbackTotal_refine f C D g h F)
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at h'
  rw [h']

/-- Definition A.4.21: the pullback `f^* : Ȟ^q(Y; f_* F) → Ȟ^q(X; F)`. -/
def pullback (F : KComplex R X) (q : ℤ) :
    compactCechH (directK f (preimage_isCompact f) F) q →ₗ[R] compactCechH F q :=
  Submodule.liftQ _ (pullbackSum f F q) (pullbackSum_relations f F q)

/-- The generator formula of `f^*`: the class of `x` on the cover `C` of `Y` goes to the class of
`H^q(pullbackTotal) x` on the pulled back cover of `X`. -/
theorem pullback_in (F : KComplex R X) (q : ℤ) {n : ℕ} (C : CompactCover Y n)
    (x : (compactTotal C (directK f (preimage_isCompact f) F)).homology q) :
    pullback f F q ((refinementRelations (directK f (preimage_isCompact f) F) q).mkQ
        (coverIn (directK f (preimage_isCompact f) F) q C x)) =
      (refinementRelations F q).mkQ (coverIn F q (pullCover f C)
        (HomologicalComplex.homologyMap (pullbackTotal f C F) q x)) := by
  unfold pullback
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact pullbackSum_coverIn f F q C x

end Pullback

/-! ## The long exact sequences of Ȟ^• (equation (A.4.9) and Lemma A.4.20) -/

section ConeSequences
variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Objectwise shift of a morphism of complexes of K-presheaves. -/
def shiftKArrow {F G : KComplex R X} (u : KArrow F G) (n : ℤ) :
    KArrow (objectwiseShift F n) (objectwiseShift G n) where
  app K := shiftMap (u.app K) n
  naturality K L h := by
    dsimp only [objectwiseShift]
    rw [← shiftMap_comp, ← shiftMap_comp, u.naturality K L h]

/-- The inclusion `G → cone(u)` as a morphism of complexes of K-presheaves. -/
def kConeIncl {F G : KComplex R X} (u : KArrow F G) : KArrow G (kCone u) where
  app K := coneIncl (u.app K)
  naturality K L h := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    simp [kCone, coneRestriction, coneIncl_apply]
    exact Prod.ext (map_zero (ModuleCat.Hom.hom ((F.res K L h).f (m + 1)))).symm rfl

/-- The projection `cone(u) → F[1]` as a morphism of complexes of K-presheaves. -/
def kConeProj {F G : KComplex R X} (u : KArrow F G) : KArrow (kCone u) (objectwiseShift F 1) where
  app K := coneProj (u.app K)
  naturality K L h := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    rfl

/-- A complex `F → G → H` of K-presheaves of modules (`v ∘ u = 0` objectwise). -/
structure KShortComplex (R X : Type) [CommRing R] [TopologicalSpace X] where
  F : CompactModule R X
  G : CompactModule R X
  H : CompactModule R X
  u : F.Hom G
  v : G.Hom H
  comp_zero : ∀ K : KSet X, u.app (Opposite.op K) ≫ v.app (Opposite.op K) = 0

/-- `0 → F → G → H → 0` is exact on stalks (Lemma A.4.20).  For K-presheaves satisfying (ShK 3)
the value on the singleton `{x}` is the stalk at `x`. -/
def KShortComplex.stalkExact (S : KShortComplex R X) : Prop :=
  ∀ x : X,
    Function.Injective (S.u.app (Opposite.op ⟨{x}, isCompact_singleton⟩)).hom ∧
    Function.Exact (S.u.app (Opposite.op ⟨{x}, isCompact_singleton⟩)).hom
      (S.v.app (Opposite.op ⟨{x}, isCompact_singleton⟩)).hom ∧
    Function.Surjective (S.v.app (Opposite.op ⟨{x}, isCompact_singleton⟩)).hom

theorem KShortComplex.comp_zero_apply (S : KShortComplex R X) (K : KSet X) (m : ℤ)
    (a : ↥(((moduleKComplex S.F).obj K).X m)) :
    ((moduleKArrow S.v).app K).f m (((moduleKArrow S.u).app K).f m a) = 0 := by
  have h : (moduleKArrow S.u).app K ≫ (moduleKArrow S.v).app K = 0 := by
    change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (S.u.app (Opposite.op K)) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (S.v.app (Opposite.op K)) = 0
    rw [← Functor.map_comp, S.comp_zero, Functor.map_zero]
  have := congrArg (fun φ => (φ.f m) a) h
  simpa using this

/-- The map `cone(u) → H` of Lemma A.4.20, `(a, b) ↦ v(b)`, on one compact set. -/
def KShortComplex.coneToCodomain (S : KShortComplex R X) (K : KSet X) :
    cone ((moduleKArrow S.u).app K) ⟶ (moduleKComplex S.H).obj K :=
  HomologicalComplex.Hom.mk
    (fun m => ModuleCat.ofHom
      ((((moduleKArrow S.v).app K).f m).hom ∘ₗ
        LinearMap.snd R ↥(((moduleKComplex S.F).obj K).X (m + 1))
          ↥(((moduleKComplex S.G).obj K).X m)))
    (by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨a, b⟩
      rw [cone_d]
      have hc0 := congrArg (fun φ => (ModuleCat.Hom.hom φ) b)
        (((moduleKArrow S.v).app K).comm i (i + 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc0
      show ((moduleKComplex S.H).obj K).d i (i + 1) (((moduleKArrow S.v).app K).f i b) =
        ((moduleKArrow S.v).app K).f (i + 1) (((moduleKArrow S.u).app K).f (i + 1) a +
          ((moduleKComplex S.G).obj K).d i (i + 1) b)
      rw [map_add, KShortComplex.comp_zero_apply, zero_add]
      exact hc0)

/-- The morphism `cone(u) → H` of complexes of K-presheaves. -/
def KShortComplex.coneMap (S : KShortComplex R X) :
    KArrow (kCone (moduleKArrow S.u)) (moduleKComplex S.H) where
  app K := S.coneToCodomain K
  naturality K L h := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    have := congrArg (fun φ => (φ.f m) b) ((moduleKArrow S.v).naturality K L h)
    simpa [KShortComplex.coneToCodomain, kCone, coneRestriction] using this

variable [CompactSpace X] [T2Space X]

/-- The connecting morphism `δ : Ȟ^q(X; H) → Ȟ^q(X; F[1])` of Lemma A.4.20: the projection
`cone(u) → F[1]` composed with the *inverse of the bijection* `Ȟ^q(cone u) → Ȟ^q(H)`; it exists
as a map only once the bijectivity (part of the lemma) is available. -/
def KShortComplex.connecting (S : KShortComplex R X) (q : ℤ)
    (hκ : Function.Bijective (coefficient S.coneMap q)) :
    compactCechH (moduleKComplex S.H) q →ₗ[R]
      compactCechH (objectwiseShift (moduleKComplex S.F) 1) q :=
  coefficient (kConeProj (moduleKArrow S.u)) q ∘ₗ
    ((LinearEquiv.ofBijective _ hκ).symm : _ →ₗ[R] _)

/-- The long exact sequence for a cone (equation (A.4.9)), all of whose maps are coefficient maps:
`Ȟ^q(F) → Ȟ^q(G) → Ȟ^q(cone u) → Ȟ^q(F[1]) → Ȟ^q(G[1])`, exact at the three middle terms. -/
def ConeSequenceStatement (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Prop :=
  ∀ (F G : KComplex R X) (u : KArrow F G) (q : ℤ),
    Function.Exact (coefficient u q) (coefficient (kConeIncl u) q) ∧
    Function.Exact (coefficient (kConeIncl u) q) (coefficient (kConeProj u) q) ∧
    Function.Exact (coefficient (kConeProj u) q) (coefficient (shiftKArrow u 1) q)

/-- Lemma A.4.20: for `F, G, H` satisfying (ShK 1) and (ShK 3) and `0 → F → G → H → 0` exact on
stalks, `cone(u) → H` induces an isomorphism on `Ȟ^•` and the resulting long exact sequence
`Ȟ^q(F) → Ȟ^q(G) → Ȟ^q(H) → Ȟ^q(F[1])` is exact (the connecting map is that of
`KShortComplex.connecting`).  The hypotheses (ShK 1) `shKOne` (Def A.1.1) on `F`, `G`, `H` are
necessary: without them the statement is false (see
`Impl/Full/HA/CechEmptyNormalizationRegression.lean`). -/
def LongExactSequenceStatement (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Prop :=
  ∀ S : KShortComplex R X, shKOne S.F → shKOne S.G → shKOne S.H →
    shKThree S.F → shKThree S.G → shKThree S.H → S.stalkExact →
    ∀ q : ℤ, ∃ hκ : Function.Bijective (coefficient S.coneMap q),
      Function.Exact (coefficient (moduleKArrow S.u) q) (coefficient (moduleKArrow S.v) q) ∧
      Function.Exact (coefficient (moduleKArrow S.v) q) (S.connecting q hκ) ∧
      Function.Exact (S.connecting q hκ) (coefficient (shiftKArrow (moduleKArrow S.u) 1) q)

end ConeSequences

/-! ## Finite columns: Pardon (A.5.2)–(A.5.3) -/

section FiniteColumns
variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Functoriality of the canonical truncation `τ_{≥0}` on morphisms of K-complexes. -/
def truncKMap {F G : KComplex R X} (u : KArrow F G) :
    KArrow (truncKComplex F) (truncKComplex G) where
  app K := CochainComplex.truncGEMap (u.app K) 0
  naturality K L h := by
    show CochainComplex.truncGEMap (F.res K L h) 0 ≫ CochainComplex.truncGEMap (u.app L) 0 =
      CochainComplex.truncGEMap (u.app K) 0 ≫ CochainComplex.truncGEMap (G.res K L h) 0
    rw [← truncGEMap_comp', ← truncGEMap_comp', u.naturality K L h]

/-- Functoriality of the degree-zero cohomology presheaf on morphisms of K-complexes. -/
def zeroKMap {F G : KComplex R X} (u : KArrow F G) :
    KArrow (zeroKComplex F) (zeroKComplex G) where
  app K := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
    (HomologicalComplex.homologyMap (u.app K) 0)
  naturality K L h := by
    show (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (F.res K L h) 0) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (u.app L) 0) =
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (u.app K) 0) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (G.res K L h) 0)
    rw [← Functor.map_comp, ← Functor.map_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, u.naturality K L h]

/-- The embedding `H⁰ K → τ_{≥0} K` is natural in the complex `K`. -/
theorem degreeZeroInclusionApp_natural {K L : ComplexOf R} (φ : K ⟶ L) :
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap φ 0) ≫ degreeZeroInclusionApp L =
      degreeZeroInclusionApp K ≫ CochainComplex.truncGEMap φ 0 := by
  have key := homologyToTruncGE0_natural φ
  refine HomologicalComplex.from_single_hom_ext ?_
  show ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
      (HomologicalComplex.homologyMap φ 0) ≫ degreeZeroInclusionApp L).f 0 =
    (degreeZeroInclusionApp K ≫ CochainComplex.truncGEMap φ 0).f 0
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.single_map_f_self, degreeZeroInclusionApp_f, degreeZeroInclusionApp_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [key]

/-- The columns `τ_{≥0} F_p` (equivalently Pardon's `τ_{≥p} F_p^{•-p}`: the column `p` enters the
total complex shifted by `p`, so truncating the unshifted column at `0` is truncating the shifted
column at `p`). -/
def KColumns.trunc (A : KColumns R X) : KColumns R X where
  col p := truncKComplex (A.col p)
  v p := truncKMap (A.v p)
  v_sq p K := truncGEMap_comp_eq_zero _ _ (A.v_sq p K) 0

/-- The columns `H⁰ F_p` (degree zero cohomology presheaves, placed in degree zero). -/
def KColumns.zero (A : KColumns R X) : KColumns R X where
  col p := zeroKComplex (A.col p)
  v p := zeroKMap (A.v p)
  v_sq p K := singleMap_comp_eq_zero _ _ (homologyMap_comp_eq_zero _ _ (A.v_sq p K) 0)

/-- The columnwise second arrow of (A.5.3): `F_p → τ_{≥0} F_p`. -/
def KColumns.truncHom (A : KColumns R X) : KColumnsHom A A.trunc where
  app p := truncArrow (A.col p)
  comm p K := (CochainComplex.πTruncGE_naturality ((A.v p).app K) 0).symm

/-- The columnwise third arrow of (A.5.3): `H⁰ F_p → τ_{≥0} F_p`. -/
def KColumns.zeroHom (A : KColumns R X) : KColumnsHom A.zero A.trunc where
  app p := zeroArrow (A.col p)
  comm p K := degreeZeroInclusionApp_natural ((A.v p).app K)

/-- Second arrow of (A.5.3) for `n+1` columns, as a morphism of total K-complexes. -/
def colTruncArrow (A : KColumns R X) (n : ℕ) : KArrow (A.total n) (A.trunc.total n) :=
  A.truncHom.totalMap n

/-- Third arrow of (A.5.3) for `n+1` columns, as a morphism of total K-complexes. -/
def colZeroArrow (A : KColumns R X) (n : ℕ) : KArrow (A.zero.total n) (A.trunc.total n) :=
  A.zeroHom.totalMap n

variable [CompactSpace X] [T2Space X]

/-- Pardon (A.5.3) for `[F_0 → F_1[-1] → ⋯ → F_n[-n]]`: in every degree the three arrows
`H^q (total F)(X) → Ȟ^q(X; total F) → Ȟ^q(X; total τ_{≥0}F) ← Ȟ^q(X; total H^0 F)` are
bijective. -/
def comparisonCols (A : KColumns R X) (n : ℕ) : Prop :=
  ∀ q : ℤ, Function.Bijective (augment (A.total n) q) ∧
    Function.Bijective (coefficient (colTruncArrow A n) q) ∧
    Function.Bijective (coefficient (colZeroArrow A n) q)

/-- The canonical comparison (A.5.2): the composite of the first two arrows of (A.5.3) with the
inverse of the third arrow, available once the third arrow is bijective. -/
def canonicalComparisonCols (A : KColumns R X) (n : ℕ) (q : ℤ)
    (h3 : Function.Bijective (coefficient (colZeroArrow A n) q)) :
    ↥(((A.total n).obj ⟨Set.univ, isCompact_univ⟩).homology q) →ₗ[R]
      compactCechH (A.zero.total n) q :=
  ((LinearEquiv.ofBijective (coefficient (colZeroArrow A n) q) h3).symm : _ →ₗ[R] _) ∘ₗ
    (coefficient (colTruncArrow A n) q ∘ₗ augment (A.total n) q)

theorem canonicalComparisonCols_spec (A : KColumns R X) (n : ℕ) (q : ℤ)
    (h3 : Function.Bijective (coefficient (colZeroArrow A n) q)) :
    coefficient (colZeroArrow A n) q ∘ₗ canonicalComparisonCols A n q h3 =
      coefficient (colTruncArrow A n) q ∘ₗ augment (A.total n) q :=
  LinearMap.ext fun x => (LinearEquiv.ofBijective _ h3).apply_symm_apply _

theorem canonicalComparisonCols_unique (A : KColumns R X) (n : ℕ) (q : ℤ)
    (h3 : Function.Bijective (coefficient (colZeroArrow A n) q))
    (φ : ↥(((A.total n).obj ⟨Set.univ, isCompact_univ⟩).homology q) →ₗ[R]
      compactCechH (A.zero.total n) q)
    (hφ : coefficient (colZeroArrow A n) q ∘ₗ φ =
      coefficient (colTruncArrow A n) q ∘ₗ augment (A.total n) q) :
    φ = canonicalComparisonCols A n q h3 :=
  LinearMap.ext fun x => h3.1 (by
    have h1 := congrArg (fun ψ => ψ x) hφ
    have h2 := congrArg (fun ψ => ψ x) (canonicalComparisonCols_spec A n q h3)
    exact h1.trans h2.symm)

/-- Proposition A.5.4, equation (A.5.1): for a pure homotopy K-sheaf `F`, the three arrows of
(A.5.3) are isomorphisms, so `H^• F(X) ≅ Ȟ^•(X; H^0 F)`. -/
def PureComparisonStatement (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Prop :=
  ∀ F : KComplex R X, pureK F → comparison F

/-- Proposition A.5.4, equation (A.5.2): for columns `F_0, …, F_n` each of which is a pure homotopy
K-sheaf, the three arrows of (A.5.3) for the total complex `[F_0 → F_1[-1] → ⋯ → F_n[-n]]` are
isomorphisms. -/
def PureColumnsComparisonStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ (A : KColumns R X) (n : ℕ), (∀ p : ℕ, p ≤ n → pureK (A.col p)) → comparisonCols A n

end FiniteColumns

/-! ## Lemma A.4.11: the open Čech cohomology agrees with the compact Čech cohomology of `α_* F` -/

section OpenComparison
open scoped Classical DirectSum
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The cohomology class of a cocycle of a complex of `R`-modules. -/
def cocycleClass (K : ComplexOf R) (i : ℤ) (c : ↥(K.X i)) (hc : K.d i (i + 1) c = 0) :
    ↥(K.homology i) :=
  (K.homologyπ i).hom
    ((K.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(K.X i) c)) (i + 1)
      (CochainComplex.next ℤ i) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp [hc])).hom 1)

/-- The cochain of the Čech complex of a module `G` (a complex in degree `0`) in total degree `k`
given by a family `x_T ∈ G(⋂_T K_i)` indexed by the `(k+1)`-element subsets `T`; it sits in the
column `p = k`, where the internal degree `k - k` is `0`. -/
def topChain (G : CompactModule R X) {n : ℕ} (C : CompactCover X n) (k : ℕ)
    (x : ∀ T : {S : Finset (Fin n) // S.card = k + 1}, ↥(G.obj (C.overlap T.val))) :
    ↥((compactTotal C (moduleKComplex G)).X (k : ℤ)) :=
  fun p => if h : p = k then (by
      subst h
      exact fun T => (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (G.obj (C.overlap T.val)) ((p : ℤ) - p) (by omega)).inv (x T)) else 0

/-- The germs along `⋂_{i ∈ T} K_i` of an open cochain `z` of `V`, for a finite compact cover
`{K_i}` refined by `V` through `g` (`K_i ⊆ V_{g i}`); the subset `T` is read as the increasing
tuple `g ∘ (order embedding of T)` (this is how a cochain indexed by tuples is read as a cochain
indexed by subsets, as in (A.4.6)). -/
def germFamily (F : OpenModule R X) (V : OpenCechCover X) {n : ℕ} (C : CompactCover X n)
    (g : Fin n → V.ι) (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (k : ℕ)
    (z : CechCochains F V k) (T : {S : Finset (Fin n) // S.card = k + 1}) :
    ↥((alphaToCompact F).obj (C.overlap T.val)) :=
  (aroundι F (cechPatch V (g ∘ T.val.orderEmbOfFin T.property)) (C.overlap T.val) (by
      intro x hx j
      exact hg _ (hx _ (Finset.orderEmbOfFin_mem T.val T.property j)))).hom
    (z (g ∘ T.val.orderEmbOfFin T.property))

/-- The class in `Ȟ^p(X; F)` (open covers, A.4.1/(A.4.1)) of an alternating cocycle on a cover. -/
def openClass (F : OpenModule R X) (V : OpenCechCover X) (p : ℕ) (z : CechCochains F V p)
    (hz : z ∈ cechCocycles F V p) : openCechH F p :=
  Submodule.Quotient.mk ⟨DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) V z, by
    unfold cechZ
    exact Submodule.mem_iSup_of_mem V
      (Submodule.mem_iSup_of_mem (Set.mem_univ V) (Submodule.mem_map_of_mem hz))⟩

/-- The germs of a cocycle on a refining compact cover are a cocycle of the compact Čech complex
of `α_* F` (the cochain `germFamily` placed in the top column). -/
def GermCocycleStatement (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Prop :=
  ∀ (F : OpenModule R X) (V : OpenCechCover X) (p : ℕ) (z : CechCochains F V p),
    z ∈ cechCocycles F V p → ∀ {n : ℕ} (C : CompactCover X n) (g : Fin n → V.ι)
      (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)),
      (compactTotal C (moduleKComplex (alphaToCompact F))).d (p : ℤ) ((p : ℤ) + 1)
        (topChain (alphaToCompact F) C p (germFamily F V C g hg p z)) = 0

/-- The formula pinning down the comparison map of Lemma A.4.11: it sends the class of a cocycle
`z` of an open cover `V` to the class, on any finite compact cover `{K_i}` refined by `V`, of the
cocycle of germs of `z`. -/
def IsOpenCompactComparison (F : OpenModule R X) (p : ℕ)
    (Φ : openCechH F p →ₗ[R] compactCechH (moduleKComplex (alphaToCompact F)) (p : ℤ)) : Prop :=
  ∀ (V : OpenCechCover X) (z : CechCochains F V p) (hz : z ∈ cechCocycles F V p)
    {n : ℕ} (C : CompactCover X n) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X))
    (hc : (compactTotal C (moduleKComplex (alphaToCompact F))).d (p : ℤ) ((p : ℤ) + 1)
      (topChain (alphaToCompact F) C p (germFamily F V C g hg p z)) = 0),
    Φ (openClass F V p z hz) =
      (refinementRelations (moduleKComplex (alphaToCompact F)) (p : ℤ)).mkQ
        (coverIn (moduleKComplex (alphaToCompact F)) (p : ℤ) C
          (cocycleClass (compactTotal C (moduleKComplex (alphaToCompact F))) (p : ℤ)
            (topChain (alphaToCompact F) C p (germFamily F V C g hg p z)) hc))

/-- Lemma A.4.11: for a sheaf `F` on a compact Hausdorff space there is a unique linear map
`Ȟ^p(X; F) → Ȟ^p(X; α_* F)` given on classes of cocycles by the germ formula
(`IsOpenCompactComparison`), and it is an isomorphism. -/
def OpenCompactComparisonStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ F : OpenModule R X, OpenSheafCondition F → ∀ p : ℕ,
    ∃! Φ : openCechH F p →ₗ[R] compactCechH (moduleKComplex (alphaToCompact F)) (p : ℤ),
      IsOpenCompactComparison F p Φ ∧ Function.Bijective Φ

end OpenComparison

/-! ## Compatibility with the rational Čech complexes of Phase One -/

/-- For `ℚ` coefficients the Čech total complex of a complex of K-presheaves is the Čech total
complex of the underlying Phase One K-presheaf (so Proposition A.4.14 and the comparison (A.5.3)
for `ℚ` are the Phase One statements). -/
example {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {n : ℕ} (C : CompactCover X n) (F : KPresheaf X) :
    compactTotal C (ofKPresheaf F) = cechTotal C F := rfl

end CompactCech

/-! ### Public names

The names required by the verification target live in the namespace `CompactCech` (the namespace
`ImplicitAtlas.Full.HA` already contains `compactCechH` and `cechD` for open covers of sheaves of
modules).  They are re-exported here; Lean resolves the overloaded `compactCechH` by the type of the
coefficient (`KComplex R X` against `OpenModule R X`). -/
export CompactCech (compactTotal sumCovers refinementRelations compactCechH augment coefficient
  truncArrow zeroArrow comparison)

end ImplicitAtlas.Full.HA
end

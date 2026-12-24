import Mathlib
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

/-!
# The cube complex of a family of compacta

For a complex of K-presheaves `F` and an antitone assignment `V` of compacta to the subsets of
`Fin n`, the cube complex has as elements the families `x T i ∈ F(V T)^i`.  Its differential is the
Čech differential plus `(-1)^{|T|}` times the internal one; no total degree has to be fixed.

If `V T = U ∩ ⋂_{j ∈ T} P_j` with `U ⊆ ⋃ P_j`, then the cube complex is exact whenever `F` is a
homotopy K-sheaf (Pardon, Proposition A.4.14).  The proof is by induction on the number of pieces,
and the inductive step is Mayer–Vietoris descent.
-/

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.HA.CompactCech.SelfProof

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-! ## Restrictions as linear maps -/

section Res
variable (F : KComplex R X)

/-- Restriction of a cochain. -/
def rr (K L : KSet X) (h : L.1 ⊆ K.1) (i : ℤ) : (F.obj K).X i →ₗ[R] (F.obj L).X i :=
  ((F.res K L h).f i).hom

/-- The internal differential. -/
def dF (K : KSet X) (i j : ℤ) : (F.obj K).X i →ₗ[R] (F.obj K).X j :=
  ((F.obj K).d i j).hom

theorem rr_rr {K L M : KSet X} (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1) (i : ℤ) (z : (F.obj K).X i) :
    rr F L M g i (rr F K L h i z) = rr F K M (g.trans h) i z := by
  have := F.res_comp K L M h g
  exact congrArg (fun f : F.obj K ⟶ F.obj M => f.f i z) this

theorem rr_self (K : KSet X) (h : K.1 ⊆ K.1) (i : ℤ) (z : (F.obj K).X i) :
    rr F K K h i z = z := by
  have := F.res_id K
  exact congrArg (fun f : F.obj K ⟶ F.obj K => f.f i z) this

theorem dF_rr (K L : KSet X) (h : L.1 ⊆ K.1) (i j : ℤ) (z : (F.obj K).X i) :
    dF F L i j (rr F K L h i z) = rr F K L h j (dF F K i j z) :=
  congrArg (fun f : (F.obj K).X i ⟶ (F.obj L).X j => f z) ((F.res K L h).comm i j)

theorem dF_dF (K : KSet X) (i j k : ℤ) (z : (F.obj K).X i) :
    dF F K j k (dF F K i j z) = 0 :=
  congrArg (fun f : (F.obj K).X i ⟶ (F.obj K).X k => f z) ((F.obj K).d_comp_d i j k)

end Res

/-! ## The cube complex -/

/-- Cochains of the cube complex. -/
abbrev E (F : KComplex R X) {n : ℕ} (V : Finset (Fin n) → KSet X) :=
  (T : Finset (Fin n)) → (i : ℤ) → (F.obj (V T)).X i

/-- Incidence sign. -/
def sgn (R : Type) [CommRing R] {n : ℕ} (T : Finset (Fin n)) (a : Fin n) : R :=
  (-1 : R) ^ (T.filter (fun b => b < a)).card

theorem sgn_cancel_lt {n : ℕ} {T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T) (h : a < b) :
    sgn R T a * sgn R (T.erase a) b + sgn R T b * sgn R (T.erase b) a = 0 := by
  have e := Finset.card_erase_add_one
    (show a ∈ T.filter (fun c => c < b) from Finset.mem_filter.mpr ⟨ha, h⟩)
  have h' : b ∉ T.filter (fun c => c < a) :=
    fun hb => (not_lt_of_gt h) (Finset.mem_filter.mp hb).2
  unfold sgn
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_not_mem h', ← e, pow_succ]
  ring

theorem sgn_cancel {n : ℕ} {T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≠ b) :
    sgn R T a * sgn R (T.erase a) b + sgn R T b * sgn R (T.erase b) a = 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact sgn_cancel_lt ha h
  · rw [add_comm]
    exact sgn_cancel_lt hb h

/-- A double sum over ordered pairs of distinct faces with antisymmetric summand vanishes. -/
theorem sum_erase_cancel {α M : Type*} [DecidableEq α] [AddCommMonoid M] (T : Finset α)
    (f : α → α → M) (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → f a b + f b a = 0) :
    ∑ a ∈ T, ∑ b ∈ T.erase a, f a b = 0 := by
  rw [Finset.sum_sigma' T (fun a => T.erase a) f]
  refine Finset.sum_involution (fun ab _ => ⟨ab.2, ab.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hab
    obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
    exact h a ha b hb' (Ne.symm hne)
  · rintro ⟨a, b⟩ hab _ he
    obtain ⟨_, hb⟩ := Finset.mem_sigma.mp hab
    exact (Finset.mem_erase.mp hb).1 (congrArg Sigma.fst he)
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hab
    obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
    exact Finset.mem_sigma.mpr ⟨hb', Finset.mem_erase.mpr ⟨Ne.symm hne, ha⟩⟩
  · rintro ⟨a, b⟩ _
    rfl

section Cube
variable (F : KComplex R X) {n : ℕ} (V : Finset (Fin n) → KSet X)
  (hV : ∀ S T : Finset (Fin n), S ⊆ T → (V T).1 ⊆ (V S).1)

/-- The value of the differential at the simplex `T` in internal degree `i`. -/
def Dval (x : E F V) (T : Finset (Fin n)) (i : ℤ) : (F.obj (V T)).X i :=
  (∑ a ∈ T, sgn R T a •
      rr F (V (T.erase a)) (V T) (hV _ _ (Finset.erase_subset _ _)) i (x (T.erase a) i))
    + (-1 : R) ^ T.card • dF F (V T) (i - 1) i (x T (i - 1))

/-- The differential of the cube complex. -/
def D : E F V →ₗ[R] E F V where
  toFun x T i := Dval F V hV x T i
  map_add' x y := by
    funext T i
    simp only [Dval, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    funext T i
    simp only [Dval, Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, Finset.smul_sum,
      smul_comm c]

theorem D_apply (x : E F V) (T : Finset (Fin n)) (i : ℤ) :
    D F V hV x T i = Dval F V hV x T i := rfl

theorem D_empty (x : E F V) (i : ℤ) :
    D F V hV x ∅ i = dF F (V ∅) (i - 1) i (x ∅ (i - 1)) := by
  simp [D_apply, Dval]

/-- Cochains indexed by equal sets have the same restrictions. -/
theorem rr_congr (x : E F V) {A B : Finset (Fin n)} (e : A = B) (L : KSet X)
    (h : L.1 ⊆ (V A).1) (g : L.1 ⊆ (V B).1) (i : ℤ) :
    rr F (V A) L h i (x A i) = rr F (V B) L g i (x B i) := by
  subst e
  rfl

theorem D_sq (x : E F V) : D F V hV (D F V hV x) = 0 := by
  funext T i
  change Dval F V hV (D F V hV x) T i = 0
  have h1 : ∀ a ∈ T,
      sgn R T a • rr F (V (T.erase a)) (V T) (hV _ _ (Finset.erase_subset _ _)) i
        (D F V hV x (T.erase a) i) =
      (∑ b ∈ T.erase a, (sgn R T a * sgn R (T.erase a) b) •
        rr F (V ((T.erase a).erase b)) (V T)
          (hV _ _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) i
          (x ((T.erase a).erase b) i))
      + (sgn R T a * (-1 : R) ^ (T.erase a).card) •
        rr F (V (T.erase a)) (V T) (hV _ _ (Finset.erase_subset _ _)) i
          (dF F (V (T.erase a)) (i - 1) i (x (T.erase a) (i - 1))) := by
    intro a _
    rw [D_apply, Dval, map_add, map_sum, smul_add, Finset.smul_sum, map_smul, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_smul, rr_rr]
  have h2 : dF F (V T) (i - 1) i (D F V hV x T (i - 1)) =
      ∑ a ∈ T, sgn R T a •
        rr F (V (T.erase a)) (V T) (hV _ _ (Finset.erase_subset _ _)) i
          (dF F (V (T.erase a)) (i - 1) i (x (T.erase a) (i - 1))) := by
    rw [D_apply, Dval, map_add, map_sum, map_smul, dF_dF, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, dF_rr]
  unfold Dval
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2, Finset.smul_sum]
  have h3 : ∑ a ∈ T, ∑ b ∈ T.erase a, (sgn R T a * sgn R (T.erase a) b) •
      rr F (V ((T.erase a).erase b)) (V T)
        (hV _ _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) i
        (x ((T.erase a).erase b) i) = 0 := by
    refine sum_erase_cancel T _ fun a ha b hb hab => ?_
    rw [rr_congr F V x (Finset.erase_right_comm (a := b) (b := a) (s := T)) (V T) _
      (hV _ _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))), ← add_smul,
      sgn_cancel ha hb hab, zero_smul]
  rw [h3, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [smul_smul, ← add_smul]
  have hc : (T.erase a).card + 1 = T.card := Finset.card_erase_add_one ha
  have : sgn R T a * (-1 : R) ^ (T.erase a).card + (-1 : R) ^ T.card * sgn R T a = 0 := by
    rw [← hc, pow_succ]
    ring
  rw [this, zero_smul]

/-- Exactness of the cube complex. -/
def Exact : Prop := ∀ x : E F V, D F V hV x = 0 → ∃ y : E F V, D F V hV y = x

end Cube

/-! ## Restriction of cube cochains -/

section ResE
variable (F : KComplex R X) {n : ℕ} {V V' V'' : Finset (Fin n) → KSet X}

/-- Restriction of a cube cochain to smaller compacta. -/
def resE (h : ∀ S, (V' S).1 ⊆ (V S).1) : E F V →ₗ[R] E F V' where
  toFun x S i := rr F (V S) (V' S) (h S) i (x S i)
  map_add' x y := by
    funext S i
    exact map_add _ _ _
  map_smul' c x := by
    funext S i
    exact map_smul _ _ _

theorem resE_apply (h : ∀ S, (V' S).1 ⊆ (V S).1) (x : E F V) (S : Finset (Fin n)) (i : ℤ) :
    resE F h x S i = rr F (V S) (V' S) (h S) i (x S i) := rfl

theorem resE_resE (h : ∀ S, (V' S).1 ⊆ (V S).1) (g : ∀ S, (V'' S).1 ⊆ (V' S).1) (x : E F V) :
    resE F g (resE F h x) = resE F (fun S => (g S).trans (h S)) x := by
  funext S i
  simp only [resE_apply, rr_rr]

theorem D_resE (hV : ∀ S T : Finset (Fin n), S ⊆ T → (V T).1 ⊆ (V S).1)
    (hV' : ∀ S T : Finset (Fin n), S ⊆ T → (V' T).1 ⊆ (V' S).1)
    (h : ∀ S, (V' S).1 ⊆ (V S).1) (x : E F V) :
    D F V' hV' (resE F h x) = resE F h (D F V hV x) := by
  funext T i
  simp only [D_apply, Dval, resE_apply, map_add, map_sum, map_smul, rr_rr, dF_rr]

/-- A cochain concentrated at the empty simplex. -/
def conc (V : Finset (Fin n) → KSet X) (a : (i : ℤ) → (F.obj (V ∅)).X i) : E F V :=
  fun S i => if h : S = ∅ then h ▸ a i else 0

theorem conc_empty (a : (i : ℤ) → (F.obj (V ∅)).X i) (i : ℤ) : conc F V a ∅ i = a i := by
  simp [conc]

/-- Replace the values of `w` away from the empty simplex, and put `a` at the empty simplex. -/
def glue (w : E F V') (h : ∀ S : Finset (Fin n), S ≠ ∅ → (V S).1 ⊆ (V' S).1)
    (a : (i : ℤ) → (F.obj (V ∅)).X i) : E F V :=
  fun S i => if e : S = ∅ then e ▸ a i else rr F (V' S) (V S) (h S e) i (w S i)

theorem glue_empty (w : E F V') (h : ∀ S : Finset (Fin n), S ≠ ∅ → (V S).1 ⊆ (V' S).1)
    (a : (i : ℤ) → (F.obj (V ∅)).X i) (i : ℤ) : glue F w h a ∅ i = a i := by
  simp [glue]

theorem glue_ne (w : E F V') (h : ∀ S : Finset (Fin n), S ≠ ∅ → (V S).1 ⊆ (V' S).1)
    (a : (i : ℤ) → (F.obj (V ∅)).X i) {S : Finset (Fin n)} (e : S ≠ ∅) (i : ℤ) :
    glue F w h a S i = rr F (V' S) (V S) (h S e) i (w S i) := by
  simp [glue, e]

/-- Restricting a glued cochain gives back `w` when the values at the empty simplex agree. -/
theorem resE_glue (w : E F V') (h : ∀ S : Finset (Fin n), S ≠ ∅ → (V S).1 ⊆ (V' S).1)
    (a : (i : ℤ) → (F.obj (V ∅)).X i) (g : ∀ S, (V' S).1 ⊆ (V S).1)
    (e0 : ∀ i, rr F (V ∅) (V' ∅) (g ∅) i (a i) = w ∅ i) : resE F g (glue F w h a) = w := by
  funext S i
  by_cases e : S = ∅
  · subst e
    rw [resE_apply, glue_empty, e0]
  · rw [resE_apply, glue_ne F w h a e, rr_rr, rr_self]

/-- A cochain is determined by its value at the empty simplex and its restriction to a family which
agrees with `V` away from the empty simplex. -/
theorem ext_resE (x y : E F V) (g : ∀ S, (V' S).1 ⊆ (V S).1)
    (h : ∀ S : Finset (Fin n), S ≠ ∅ → (V S).1 ⊆ (V' S).1)
    (h0 : ∀ i, x ∅ i = y ∅ i) (hr : resE F g x = resE F g y) : x = y := by
  funext S i
  by_cases e : S = ∅
  · subst e
    exact h0 i
  · have := congrArg (rr F (V' S) (V S) (h S e) i) (congrFun (congrFun hr S) i)
    simpa only [resE_apply, rr_rr, rr_self] using this

end ResE

/-! ## Acyclicity and Mayer–Vietoris with free indices -/

theorem acyclic_at (C : ComplexOf R) (h : Acyclic C) (a b c : ℤ) (h1 : a = b - 1) (h2 : c = b + 1)
    (z : C.X b) (hz : C.d b c z = 0) : ∃ w : C.X a, C.d a b w = z := by
  subst h1 h2
  exact h b z hz

theorem mv_at (F : KComplex R X) (hM : mvDescent F) (A B U I : KSet X)
    (hU : U.1 = A.1 ∪ B.1) (hI : I.1 = A.1 ∩ B.1) (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1)
    (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1) (n a b c m : ℤ) (h1 : a = n - 1) (h2 : b = n - 2)
    (h3 : c = n - 3) (h4 : m = n + 1) (z : (F.obj U).X n) (α : (F.obj A).X a)
    (β : (F.obj B).X a) (t : (F.obj I).X b) (hz : dF F U n m z = 0)
    (hα : rr F U A ha n z = dF F A a n α) (hβ : rr F U B hb n z = dF F B a n β)
    (ht : rr F A I ia a α - rr F B I ib a β + dF F I b a t = 0) :
    ∃ (y : (F.obj U).X a) (u : (F.obj A).X b) (v : (F.obj B).X b) (w : (F.obj I).X c),
      dF F U a n y = z ∧ rr F U A ha a y - dF F A b a u = α ∧
      rr F U B hb a y - dF F B b a v = β ∧
      rr F A I ia b u - rr F B I ib b v + dF F I c b w = t := by
  subst h1 h2 h3 h4
  exact hM A B U I hU hI ha hb ia ib n z α β t hz hα hβ ht

/-! ## Exactness for families -/

section Exactness
variable (F : KComplex R X)

theorem cube_exact_zero (hE : emptyDescent F) (V : Finset (Fin 0) → KSet X)
    (hV : ∀ S T : Finset (Fin 0), S ⊆ T → (V T).1 ⊆ (V S).1) (hU : (V ∅).1 = ∅) :
    Exact F V hV := by
  intro x hx
  have h0 : (∅ : Set X) ⊆ (V ∅).1 := Set.empty_subset _
  have h1 : (V ∅).1 ⊆ (∅ : Set X) := hU.le
  have hc : ∀ j, dF F (V ∅) j (j + 1) (x ∅ j) = 0 := by
    intro j
    have := congrFun (congrFun hx ∅) (j + 1)
    rw [D_empty, add_sub_cancel_right] at this
    exact this
  have hp : ∀ j, ∃ w : (F.obj (V ∅)).X j, dF F (V ∅) j (j + 1) w = x ∅ (j + 1) := by
    intro j
    have hz : dF F ⟨∅, isCompact_empty⟩ (j + 1) (j + 1 + 1)
        (rr F (V ∅) ⟨∅, isCompact_empty⟩ h0 (j + 1) (x ∅ (j + 1))) = 0 := by
      rw [dF_rr, hc, map_zero]
    obtain ⟨w, hw⟩ := acyclic_at (F.obj ⟨∅, isCompact_empty⟩) hE j (j + 1) (j + 1 + 1)
      (by omega) rfl _ hz
    refine ⟨rr F ⟨∅, isCompact_empty⟩ (V ∅) h1 j w, ?_⟩
    rw [dF_rr]
    change rr F _ _ h1 (j + 1) ((F.obj ⟨∅, isCompact_empty⟩).d j (j + 1) w) = _
    rw [hw, rr_rr, rr_self]
  choose w hw using hp
  refine ⟨conc F V w, ?_⟩
  funext T i
  have hT : T = ∅ := Subsingleton.elim _ _
  subst hT
  rw [D_empty, conc_empty]
  have h' := hw (i - 1)
  rw [sub_add_cancel] at h'
  exact h'

end Exactness

end ImplicitAtlas.Full.HA.CompactCech.SelfProof

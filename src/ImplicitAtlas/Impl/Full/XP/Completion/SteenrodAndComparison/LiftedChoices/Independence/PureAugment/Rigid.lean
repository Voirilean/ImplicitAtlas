import ImplicitAtlas.Impl.Full.SA.DerivedVirtualClass.Partition
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Augment

/-!
# The rigid Čech augmentation of a homotopy K-sheaf

A rigid cover is labelled by the points of `X`, but takes only finitely many open values.
Choosing one label for every value gives a finite compact cover.  Forgetting the other labels
is a surjective map of total complexes whose kernel is contracted by coning with the chosen
label of the same open set.  Together with descent for finite compact covers this shows that
the augmentation into the rigid Čech complex of a homotopy K-sheaf is a quasi-isomorphism.
-/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum Classical
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech ImplicitAtlas.Full.SA

noncomputable section

set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment

/-! ### Face systems over an arbitrary ordered label set -/

section Columns

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] (A : FaceSystem R I)

theorem lof_ne {M : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    {p p' : ℕ} (h : p' ≠ p) (x : M p') : (DirectSum.lof R ℕ M p' x) p = 0 :=
  DirectSum.of_eq_of_ne _ _ _ h

theorem sum_lof_comp {M : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    (s : Finset ℕ) (f : ∀ p, M p) (p : ℕ) :
    (∑ p' ∈ s, DirectSum.lof R ℕ M p' (f p')) p = if p ∈ s then f p else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [DirectSum.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, DirectSum.add_apply, ih]
    by_cases h : a = p
    · subst h
      rw [DirectSum.lof_apply, if_neg ha, if_pos (Finset.mem_insert_self _ _), add_zero]
    · rw [lof_ne (R := R) h, zero_add]
      simp [Finset.mem_insert, Ne.symm h]

theorem cechD_comp_zero' (q : ℤ) (c : A.Cochains q) :
    A.cechD q c 0 = A.vertical 0 (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (c 0) := by
  induction c using DirectSum.induction_on with
  | H_zero => simp only [map_zero, DirectSum.zero_apply]
  | H_basic p x =>
    rw [← DirectSum.lof_eq_of R, A.cechD_lof, DirectSum.add_apply,
      lof_ne (R := R) (Nat.succ_ne_zero p), zero_add]
    by_cases h : p = 0
    · subst h
      rw [DirectSum.lof_apply, DirectSum.lof_apply]
    · rw [lof_ne (R := R) h, lof_ne (R := R) h, map_zero]
  | H_plus x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]

theorem cechD_comp_succ (q : ℤ) (c : A.Cochains q) (p : ℕ) :
    A.cechD q c (p + 1) =
      A.hStep p (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) (c p) +
        A.vertical (p + 1) (q - ((p + 1 : ℕ) : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ)) (c (p + 1)) := by
  induction c using DirectSum.induction_on with
  | H_zero => simp only [map_zero, DirectSum.zero_apply, add_zero]
  | H_basic p' x =>
    rw [← DirectSum.lof_eq_of R, A.cechD_lof, DirectSum.add_apply]
    congr 1
    · by_cases h : p' = p
      · subst h
        rw [DirectSum.lof_apply, DirectSum.lof_apply]
      · rw [lof_ne (R := R) (fun e => h (Nat.succ_injective e)), lof_ne (R := R) h, map_zero]
    · by_cases h : p' = p + 1
      · subst h
        rw [DirectSum.lof_apply, DirectSum.lof_apply]
      · rw [lof_ne (R := R) h, lof_ne (R := R) h, map_zero]
  | H_plus x y hx hy =>
    simp only [map_add, DirectSum.add_apply, hx, hy]
    abel

theorem exists_bound (q : ℤ) (c : A.Cochains q) : ∃ P : ℕ, ∀ p, P ≤ p → c p = 0 := by
  induction c using DirectSum.induction_on with
  | H_zero => exact ⟨0, fun p _ => rfl⟩
  | H_basic p x =>
    refine ⟨p + 1, fun p' hp => ?_⟩
    rw [← DirectSum.lof_eq_of R]
    exact DirectSum.of_eq_of_ne _ _ _ (show p ≠ p' by omega)
  | H_plus x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨max a b, fun p hp => ?_⟩
    rw [DirectSum.add_apply, ha p (le_trans (le_max_left _ _) hp),
      hb p (le_trans (le_max_right _ _) hp), add_zero]

theorem faceSign_mul_self (T : Finset I) (a : I) : faceSign R T a * faceSign R T a = 1 := by
  unfold faceSign
  rw [← mul_pow]
  simp

theorem faceSign_swap {x a : I} {T : Finset I} (hx : x ∉ T) (ha : a ∈ T) :
    faceSign R T a * faceSign R ((insert x T).erase a) x =
      -(faceSign R (insert x T) x * faceSign R (insert x T) a) := by
  have hax : a ≠ x := fun h => hx (h ▸ ha)
  unfold faceSign
  rcases lt_or_gt_of_ne hax with h | h
  · have e1 : (insert x T).filter (fun b => b < a) = T.filter (fun b => b < a) := by
      rw [Finset.filter_insert, if_neg (not_lt.2 h.le)]
    have e2 : ((insert x T).erase a).filter (fun b => b < x) =
        ((insert x T).filter (fun b => b < x)).erase a := Finset.filter_erase _ _ _
    have hm : a ∈ (insert x T).filter (fun b => b < x) :=
      Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem ha, h⟩
    rw [e1, e2, ← Finset.card_erase_add_one hm, pow_succ]
    ring
  · have e1 : (insert x T).filter (fun b => b < a) = insert x (T.filter (fun b => b < a)) := by
      rw [Finset.filter_insert, if_pos h]
    have e2 : ((insert x T).erase a).filter (fun b => b < x) =
        (insert x T).filter (fun b => b < x) := by
      rw [Finset.filter_erase, Finset.erase_eq_of_not_mem]
      intro hm
      exact absurd (Finset.mem_filter.1 hm).2 (not_lt.2 h.le)
    rw [e1, e2, Finset.card_insert_of_not_mem (fun hm => hx (Finset.mem_filter.1 hm).1),
      pow_succ]
    ring

end Columns

/-! ### Restrictions of a K-complex -/

section Res

variable {R X : Type} [CommRing R] [TopologicalSpace X] (G : KComplex R X)

theorem res_res_f {K L M : KSet X} (h1 : L.1 ⊆ K.1) (h2 : M.1 ⊆ L.1) (i : ℤ)
    (z : (G.obj K).X i) :
    (G.res L M h2).f i ((G.res K L h1).f i z) = (G.res K M (h2.trans h1)).f i z := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, G.res_comp]

theorem res_self_f {K : KSet X} (h : K.1 ⊆ K.1) (i : ℤ) (z : (G.obj K).X i) :
    (G.res K K h).f i z = z := by
  rw [show G.res K K h = 𝟙 _ from G.res_id K]
  rfl

theorem res_d {K L : KSet X} (h : L.1 ⊆ K.1) (i j : ℤ) (z : (G.obj K).X i) :
    (G.obj L).d i j ((G.res K L h).f i z) = (G.res K L h).f j ((G.obj K).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

end Res

/-! ### Representative labels of a rigid cover -/

section Reps

variable {X : Type} [TopologicalSpace X] (V : RigidCover X)

/-- A chosen label with the same open set. -/
def rep (x : X) : X := @Classical.epsilon X ⟨x⟩ (fun y => V.U y = V.U x)

theorem U_rep (x : X) : V.U (rep V x) = V.U x :=
  Classical.epsilon_spec (p := fun y => V.U y = V.U x) ⟨x, rfl⟩

theorem rep_congr {x y : X} (h : V.U x = V.U y) : rep V x = rep V y := by
  unfold rep
  simp only [h]

theorem finite_range_rep : (Set.range (rep V)).Finite := by
  refine Set.Finite.of_finite_image (f := V.U) (V.finite_values.subset ?_) ?_
  · rintro _ ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [U_rep, U_rep] at h
    exact rep_congr V h

/-- The finite set of representative labels. -/
def reps : Finset (RigidIndex X) := (finite_range_rep V).toFinset

theorem rep_mem_reps (x : X) : ((rep V x : X) : RigidIndex X) ∈ reps V :=
  (Set.Finite.mem_toFinset _).2 ⟨x, rfl⟩

/-- The increasing enumeration of the representatives. -/
def enum : Fin (reps V).card ↪o RigidIndex X := (reps V).orderEmbOfFin rfl

theorem exists_enum {x : RigidIndex X} (hx : x ∈ reps V) : ∃ j, enum V j = x := by
  have h : x ∈ Set.range ((reps V).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  exact h

theorem enum_mem (j : Fin (reps V).card) : enum V j ∈ reps V :=
  Finset.orderEmbOfFin_mem _ _ _

/-- The labels of a finite set which are not representatives. -/
def nonreps (T : Finset (RigidIndex X)) : Finset (RigidIndex X) :=
  T.filter (fun x => x ∉ reps V)

theorem nonreps_insert {x : RigidIndex X} (hx : x ∈ reps V) (T : Finset (RigidIndex X)) :
    nonreps V (insert x T) = nonreps V T := by
  unfold nonreps
  rw [Finset.filter_insert, if_neg (not_not_intro hx)]

theorem nonreps_erase (T : Finset (RigidIndex X)) (a : RigidIndex X) :
    nonreps V (T.erase a) = (nonreps V T).erase a := Finset.filter_erase _ _ _

theorem nonreps_erase_rep {a : RigidIndex X} (ha : a ∈ reps V) (T : Finset (RigidIndex X)) :
    nonreps V (T.erase a) = nonreps V T := by
  rw [nonreps_erase, Finset.erase_eq_of_not_mem]
  exact fun h => (Finset.mem_filter.1 h).2 ha

theorem card_nonreps_erase {a : RigidIndex X} {T : Finset (RigidIndex X)} (haT : a ∈ T)
    (ha : a ∉ reps V) : (nonreps V (T.erase a)).card + 1 = (nonreps V T).card := by
  rw [nonreps_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨haT, ha⟩)

/-- The representative of the first non-representative label. -/
def piv (T : Finset (RigidIndex X)) (h : (nonreps V T).Nonempty) : RigidIndex X :=
  ((rep V ((nonreps V T).min' h : X) : X) : RigidIndex X)

theorem piv_mem (T : Finset (RigidIndex X)) (h : (nonreps V T).Nonempty) :
    piv V T h ∈ reps V := rep_mem_reps V ((nonreps V T).min' h : X)

theorem piv_congr {T T' : Finset (RigidIndex X)} (e : nonreps V T = nonreps V T')
    (h : (nonreps V T).Nonempty) (h' : (nonreps V T').Nonempty) :
    piv V T h = piv V T' h' := by
  have key : ∀ (s t : Finset (RigidIndex X)), s = t → ∀ (hs : s.Nonempty) (ht : t.Nonempty),
      s.min' hs = t.min' ht := by
    intro s t e hs ht
    subst e
    rfl
  exact congrArg (rep V) (key _ _ e h h')

variable [CompactSpace X]

theorem face_subset_insert_piv (T : Finset (RigidIndex X)) (h : (nonreps V T).Nonempty) :
    (rigidFace V T).1 ⊆ (rigidFace V (insert (piv V T h) T : Finset (RigidIndex X))).1 := by
  intro z hz
  have key : ∀ i : RigidIndex X, i ∈ insert (piv V T h) T → z ∈ closure (V.U i) := by
    intro i hi
    rcases Finset.mem_insert.1 hi with hi | hi
    · have hy := hz _ (Finset.mem_filter.1 ((nonreps V T).min'_mem h)).1
      rw [hi]
      show z ∈ closure (V.U (rep V ((nonreps V T).min' h : X)))
      rw [U_rep]
      exact hy
    · exact hz i hi
  exact key

end Reps

/-! ### The homotopy on the cochains vanishing on the representatives -/

section Kernel

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X]
  (G : KComplex R X) (V : RigidCover X)

/-- The compact face of a finite set of labels. -/
abbrev face (S : Finset (RigidIndex X)) : KSet X := rigidFace V S

theorem face_anti {S T : Finset (RigidIndex X)} (h : S ⊆ T) : (face V T).1 ⊆ (face V S).1 :=
  rigidCompactFace_antitone V h

/-- The value of a column on the simplex `S`, restricted to a smaller compactum. -/
def ev {p : ℕ} {j : ℤ} (y : (RigidCech.kSystem G V).Column p j) (L : KSet X)
    (S : Finset (RigidIndex X)) : (G.obj L).X j :=
  if h : S.card = p + 1 ∧ L.1 ⊆ (face V S).1 then
    (G.res (face V S) L h.2).f j (y ⟨S, h.1⟩)
  else 0

theorem ev_eq {p : ℕ} {j : ℤ} (y : (RigidCech.kSystem G V).Column p j) (L : KSet X)
    (S : Finset (RigidIndex X)) (hS : S.card = p + 1) (hL : L.1 ⊆ (face V S).1) :
    ev G V y L S = (G.res (face V S) L hL).f j (y ⟨S, hS⟩) :=
  dif_pos ⟨hS, hL⟩

theorem ev_self {p : ℕ} {j : ℤ} (y : (RigidCech.kSystem G V).Column p j)
    (T : {T : Finset (RigidIndex X) // T.card = p + 1}) :
    ev G V y (face V T.1) T.1 = y T := by
  rw [ev_eq G V y _ T.1 T.2 (Set.Subset.refl _)]
  exact res_self_f G _ _ _

theorem res_ev {p : ℕ} {j : ℤ} (y : (RigidCech.kSystem G V).Column p j) {L L' : KSet X}
    (h : L'.1 ⊆ L.1) (S : Finset (RigidIndex X)) (hS : S.card = p + 1)
    (hL : L.1 ⊆ (face V S).1) :
    (G.res L L' h).f j (ev G V y L S) = ev G V y L' S := by
  rw [ev_eq G V y L S hS hL, ev_eq G V y L' S hS (h.trans hL)]
  exact res_res_f G hL h j _

theorem res_horizontal (p : ℕ) (j : ℤ) (y : (RigidCech.kSystem G V).Column p j)
    (U : {U : Finset (RigidIndex X) // U.card = p + 1 + 1}) (L : KSet X)
    (hL : L.1 ⊆ (face V U.1).1) :
    (G.res (face V U.1) L hL).f j ((RigidCech.kSystem G V).horizontal p j y U) =
      ∑ a ∈ U.1, faceSign R U.1 a • ev G V y L (U.1.erase a) := by
  rw [FaceSystem.horizontal_apply]
  erw [map_sum]
  rw [← Finset.sum_coe_sort U.1 (fun a => faceSign R U.1 a • ev G V y L (U.1.erase a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  erw [map_smul]
  have hc : (U.1.erase a.1).card = p + 1 := by
    rw [Finset.card_erase_of_mem a.2, U.2]
    rfl
  have hs : L.1 ⊆ (face V (U.1.erase a.1)).1 := hL.trans (face_anti V (Finset.erase_subset _ _))
  rw [ev_eq G V y L _ hc hs]
  exact congrArg (fun w => faceSign R U.1 a.1 • w) (res_res_f G _ hL j _)

/-- The cone operator towards the chosen representative, in the part with `k`
non-representative labels. -/
def hcol (k p : ℕ) (i : ℤ) (y : (RigidCech.kSystem G V).Column (p + 1) i) :
    (RigidCech.kSystem G V).Column p i :=
  fun T => if h : (nonreps V T.1).card = k ∧ (nonreps V T.1).Nonempty then
    if piv V T.1 h.2 ∉ T.1 then
      faceSign R (insert (piv V T.1 h.2) T.1) (piv V T.1 h.2) •
        ev G V y (face V T.1) (insert (piv V T.1 h.2) T.1)
    else 0
  else 0

theorem hcol_of_card_ne (k p : ℕ) (i : ℤ) (y : (RigidCech.kSystem G V).Column (p + 1) i)
    (T : {T : Finset (RigidIndex X) // T.card = p + 1}) (h : (nonreps V T.1).card ≠ k) :
    hcol G V k p i y T = 0 :=
  dif_neg (fun e => h e.1)

theorem hcol_zero (k p : ℕ) (i : ℤ) : hcol G V k p i 0 = 0 := by
  funext T
  unfold hcol
  have h0 : ∀ (L : KSet X) (S : Finset (RigidIndex X)),
      ev G V (0 : (RigidCech.kSystem G V).Column (p + 1) i) L S = 0 := by
    intro L S
    unfold ev
    split_ifs
    · exact map_zero _
    · rfl
  simp only [h0, smul_zero, ite_self, dite_eq_ite, Pi.zero_apply]

/-- The part of the differential of the cone operator which adds a label. -/
def hsum (k p : ℕ) (j : ℤ) (y : (RigidCech.kSystem G V).Column p j)
    (T : {T : Finset (RigidIndex X) // T.card = p + 1}) : (G.obj (face V T.1)).X j :=
  ∑ a ∈ T.1, faceSign R T.1 a •
    (if h : a ∈ reps V ∧ (nonreps V T.1).card = k ∧ (nonreps V T.1).Nonempty then
      if piv V T.1 h.2.2 ∉ T.1.erase a then
        faceSign R (insert (piv V T.1 h.2.2) (T.1.erase a)) (piv V T.1 h.2.2) •
          ev G V y (face V T.1) (insert (piv V T.1 h.2.2) (T.1.erase a))
      else 0
    else 0)

theorem horizontal_hcol (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (j : ℤ)
    (y : (RigidCech.kSystem G V).Column (m + 1) j)
    (T : {T : Finset (RigidIndex X) // T.card = m + 1 + 1})
    (hT : (nonreps V T.1).card ≤ k) :
    (RigidCech.kSystem G V).horizontal m j (hcol G V k m j y) T = hsum G V k (m + 1) j y T := by
  have e := res_horizontal G V m j (hcol G V k m j y) T (face V T.1) (Set.Subset.refl _)
  rw [res_self_f] at e
  rw [e]
  unfold hsum
  refine Finset.sum_congr rfl fun a ha => ?_
  refine congrArg (fun w => faceSign R T.1 a • w) ?_
  have hc : (T.1.erase a).card = m + 1 := by
    rw [Finset.card_erase_of_mem ha, T.2]
    rfl
  have hs : (face V T.1).1 ⊆ (face V (T.1.erase a)).1 := face_anti V (Finset.erase_subset _ _)
  rw [ev_eq G V _ _ _ hc hs]
  by_cases har : a ∈ reps V
  · have hn : nonreps V (T.1.erase a) = nonreps V T.1 := nonreps_erase_rep V har T.1
    by_cases h : (nonreps V T.1).card = k ∧ (nonreps V T.1).Nonempty
    · have h' : (nonreps V (T.1.erase a)).card = k ∧ (nonreps V (T.1.erase a)).Nonempty := by
        rw [hn]
        exact h
      have hp : piv V (T.1.erase a) h'.2 = piv V T.1 h.2 := piv_congr V hn _ _
      rw [dif_pos (show a ∈ reps V ∧ (nonreps V T.1).card = k ∧ (nonreps V T.1).Nonempty from
        ⟨har, h⟩)]
      unfold hcol
      rw [dif_pos h']
      simp only [hp]
      split_ifs with hx
      · erw [map_zero]
      · erw [map_smul]
        refine congrArg (fun w => faceSign R (insert (piv V T.1 h.2) (T.1.erase a))
          (piv V T.1 h.2) • w) ?_
        have hcard : (insert (piv V T.1 h.2) (T.1.erase a)).card = m + 1 + 1 := by
          rw [Finset.card_insert_of_not_mem hx, hc]
        have hface : (face V (T.1.erase a)).1 ⊆
            (face V (insert (piv V T.1 h.2) (T.1.erase a))).1 := by
          have := face_subset_insert_piv V (T.1.erase a) h'.2
          rwa [hp] at this
        exact res_ev G V y hs _ hcard hface
    · rw [dif_neg (fun e : a ∈ reps V ∧ _ => h e.2)]
      rw [hcol_of_card_ne, map_zero]
      intro e'
      apply h
      have e2 : (nonreps V T.1).card = k := by rw [← hn]; exact e'
      exact ⟨e2, Finset.card_pos.1 (by omega)⟩
  · rw [dif_neg (fun e : a ∈ reps V ∧ _ => har e.1)]
    rw [hcol_of_card_ne, map_zero]
    have := card_nonreps_erase V ha har
    show (nonreps V (T.1.erase a)).card ≠ k
    omega

/-- A value of the rigid system, typed as a value of the coefficient complex. -/
abbrev cellVal {T : Finset (RigidIndex X)} {j : ℤ}
    (x : (((RigidCech.kSystem G V).obj T).X j : Type)) : (G.obj (face V T)).X j := x

theorem local_identity (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (i : ℤ)
    (cp : (RigidCech.kSystem G V).Column p (i + 1))
    (cn : (RigidCech.kSystem G V).Column (p + 1) i)
    (hz : (RigidCech.kSystem G V).horizontal p (i + 1) cp +
      (RigidCech.kSystem G V).vertical (p + 1) i (i + 1) cn = 0)
    (hv : ∀ T : {T : Finset (RigidIndex X) // T.card = p + 1},
      (nonreps V T.1).card < k → cp T = 0)
    (T : {T : Finset (RigidIndex X) // T.card = p + 1})
    (hT : (nonreps V T.1).card ≤ k) :
    cellVal G V ((RigidCech.kSystem G V).vertical p i (i + 1) (hcol G V k p i cn) T) +
      hsum G V k p (i + 1) cp T = cp T := by
  have hev : ∀ S : Finset (RigidIndex X), (nonreps V S).card < k →
      ∀ L : KSet X, ev G V cp L S = 0 := by
    intro S hS L
    unfold ev
    split_ifs with h
    · rw [hv ⟨S, h.1⟩ hS, map_zero]
    · rfl
  rcases lt_or_eq_of_le hT with hlt | heq
  · have h1 : hcol G V k p i cn T = 0 := hcol_of_card_ne G V k p i cn T (Nat.ne_of_lt hlt)
    have h2 : hsum G V k p (i + 1) cp T = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [dif_neg (fun e : a ∈ reps V ∧ _ => Nat.ne_of_lt hlt e.2.1), smul_zero]
    have h3 : cp T = 0 := hv T hlt
    rw [h2, h3, add_zero, FaceSystem.vertical_apply, h1]
    erw [map_zero]
    rw [smul_zero]
  · have hne : (nonreps V T.1).Nonempty := Finset.card_pos.1 (by omega)
    have h : (nonreps V T.1).card = k ∧ (nonreps V T.1).Nonempty := ⟨heq, hne⟩
    set x := piv V T.1 hne with hxdef
    have hxr : x ∈ reps V := piv_mem V _ _
    by_cases hx : x ∈ T.1
    · have h1 : hcol G V k p i cn T = 0 := by
        unfold hcol
        rw [dif_pos h, if_neg (not_not_intro hx)]
      have h2 : hsum G V k p (i + 1) cp T = cp T := by
        unfold hsum
        rw [Finset.sum_eq_single x]
        · rw [dif_pos (show x ∈ reps V ∧ (nonreps V T.1).card = k ∧ (nonreps V T.1).Nonempty
            from ⟨hxr, h⟩), ← hxdef, if_pos (Finset.not_mem_erase x T.1),
            Finset.insert_erase hx, smul_smul, faceSign_mul_self, one_smul]
          exact ev_self G V cp T
        · intro a ha hax
          split_ifs with h' h''
          all_goals first
            | exact smul_zero _
            | exact absurd (Finset.mem_erase.2 ⟨Ne.symm hax, hx⟩) h''
        · exact fun c => absurd hx c
      rw [h2, FaceSystem.vertical_apply, h1]
      erw [map_zero]
      rw [smul_zero, zero_add]
    · set U : Finset (RigidIndex X) := insert x T.1 with hUdef
      have hU : U.card = p + 1 + 1 := by rw [hUdef, Finset.card_insert_of_not_mem hx, T.2]
      have hTU : (face V T.1).1 ⊆ (face V U).1 := face_subset_insert_piv V T.1 hne
      set s : R := faceSign R U x with hsdef
      have hss : s * s = 1 := faceSign_mul_self U x
      set W : (G.obj (face V T.1)).X (i + 1) :=
        (G.res (face V U) (face V T.1) hTU).f (i + 1) ((G.obj (face V U)).d i (i + 1) (cn ⟨U, hU⟩))
        with hWdef
      set Q : (G.obj (face V T.1)).X (i + 1) :=
        ∑ a ∈ T.1, faceSign R U a • ev G V cp (face V T.1) (U.erase a) with hQdef
      have hcn : hcol G V k p i cn T = s • (G.res (face V U) (face V T.1) hTU).f i (cn ⟨U, hU⟩) := by
        unfold hcol
        rw [dif_pos h, if_pos (show piv V T.1 h.2 ∉ T.1 from hx)]
        exact congrArg (fun w => s • w) (ev_eq G V cn _ U hU hTU)
      have hvert : (RigidCech.kSystem G V).vertical p i (i + 1) (hcol G V k p i cn) T =
          ((-1 : R) ^ p) • (s • W) := by
        rw [FaceSystem.vertical_apply, hcn]
        refine congrArg (fun w => ((-1 : R) ^ p) • w) ?_
        change (G.obj (face V T.1)).d i (i + 1)
            (s • (G.res (face V U) (face V T.1) hTU).f i (cn ⟨U, hU⟩)) = s • W
        rw [map_smul, res_d]
      have hcoc : s • cellVal G V (cp T) + Q + ((-1 : R) ^ (p + 1)) • W = 0 := by
        have e := congrArg (fun w => (G.res (face V U) (face V T.1) hTU).f (i + 1) (w ⟨U, hU⟩)) hz
        have e0 : (G.res (face V U) (face V T.1) hTU).f (i + 1)
              (cellVal G V ((RigidCech.kSystem G V).horizontal p (i + 1) cp ⟨U, hU⟩) +
                ((-1 : R) ^ (p + 1)) •
                  (G.obj (face V U)).d i (i + 1) (cn ⟨U, hU⟩)) =
            (G.res (face V U) (face V T.1) hTU).f (i + 1) 0 := e
        rw [map_add, map_smul, map_zero, res_horizontal G V p (i + 1) cp ⟨U, hU⟩] at e0
        have esum : (∑ a ∈ U, faceSign R U a • ev G V cp (face V T.1) (U.erase a)) =
            s • cellVal G V (cp T) + Q := by
          rw [hQdef, hsdef]
          conv_lhs => arg 1; rw [hUdef]
          rw [Finset.sum_insert hx]
          congr 1
          have : U.erase x = T.1 := by rw [hUdef, Finset.erase_insert hx]
          rw [this, ev_self G V cp T]
        rw [esum] at e0
        exact e0
      have hsm : hsum G V k p (i + 1) cp T = -(s • Q) := by
        unfold hsum
        rw [hQdef, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hax : a ≠ x := fun e => hx (e ▸ ha)
        have hUa : insert x (T.1.erase a) = U.erase a := by
          rw [hUdef, Finset.erase_insert_of_ne (Ne.symm hax)]
        by_cases har : a ∈ reps V
        · rw [dif_pos (show a ∈ reps V ∧ (nonreps V T.1).card = k ∧ (nonreps V T.1).Nonempty
            from ⟨har, h⟩), ← hxdef,
            if_pos (show x ∉ T.1.erase a from fun c => hx (Finset.mem_of_mem_erase c)), hUa,
            smul_smul, smul_smul, ← neg_smul]
          exact congrArg (· • ev G V cp (face V T.1) (U.erase a)) (faceSign_swap hx ha)
        · rw [dif_neg (fun e : a ∈ reps V ∧ _ => har e.1), smul_zero]
          have h0 : ev G V cp (face V T.1) (U.erase a) = 0 := by
            apply hev
            have h1 := card_nonreps_erase V ha har
            rw [← hUa, nonreps_insert V hxr]
            omega
          rw [h0, smul_zero, smul_zero, neg_zero]
      rw [hvert, hsm]
      change ((-1 : R) ^ p) • (s • W) + -(s • Q) = cellVal G V (cp T)
      have hQ : Q = -(s • cellVal G V (cp T)) - ((-1 : R) ^ (p + 1)) • W := by
        rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
        rw [← hcoc]
        abel
      rw [hQ]
      match_scalars <;> first
        | linear_combination hss
        | ring

/-- Vanishing of a total cochain on all simplices with fewer than `k` non-representatives. -/
def Vanish {q : ℤ} (c : (RigidCech.kSystem G V).Cochains q) (k : ℕ) : Prop :=
  ∀ (p : ℕ) (T : {T : Finset (RigidIndex X) // T.card = p + 1}),
    (nonreps V T.1).card < k → c p T = 0

theorem step (r : ℤ) (c : (RigidCech.kSystem G V).Cochains (r + 1))
    (hc : (RigidCech.kSystem G V).cechD (r + 1) c = 0) (k : ℕ) (hk : 1 ≤ k)
    (hv : Vanish G V c k) (P : ℕ) (hP : ∀ p, P ≤ p → c p = 0) :
    ∃ b : (RigidCech.kSystem G V).Cochains r, Vanish G V b 1 ∧
      (∀ p, P ≤ p → (c - (RigidCech.kSystem G V).cechD r b) p = 0) ∧
      Vanish G V (c - (RigidCech.kSystem G V).cechD r b) (k + 1) := by
  let e : ∀ p : ℕ, r + 1 - ((p + 1 : ℕ) : ℤ) = r - (p : ℤ) := fun p => by push_cast; ring
  let y : ∀ p : ℕ, (RigidCech.kSystem G V).Column (p + 1) (r - (p : ℤ)) := fun p =>
    cast (congrArg ((RigidCech.kSystem G V).Column (p + 1)) (e p)) (c (p + 1))
  let b : (RigidCech.kSystem G V).Cochains r := ∑ p ∈ Finset.range P,
    DirectSum.lof R ℕ (fun p : ℕ => (RigidCech.kSystem G V).Column p (r - (p : ℤ))) p
      (hcol G V k p (r - (p : ℤ)) (y p))
  have hy0 : ∀ p, P ≤ p + 1 → y p = 0 := by
    intro p hp
    have key : ∀ (i j : ℤ) (h : i = j),
        cast (congrArg ((RigidCech.kSystem G V).Column (p + 1)) h) 0 = 0 := by
      intro i j h
      subst h
      rfl
    show cast _ (c (p + 1)) = 0
    rw [hP (p + 1) hp]
    exact key _ _ (e p)
  have hb : ∀ p, b p = hcol G V k p (r - (p : ℤ)) (y p) := by
    intro p
    refine (sum_lof_comp (R := R)
      (M := fun p : ℕ => (RigidCech.kSystem G V).Column p (r - (p : ℤ))) (Finset.range P)
      (fun p' => hcol G V k p' (r - (p' : ℤ)) (y p')) p).trans ?_
    split_ifs with h
    · rfl
    · rw [Finset.mem_range] at h
      rw [hy0 p (by omega), hcol_zero]
  have hb0 : ∀ p, P ≤ p + 1 → b p = 0 := fun p hp => by rw [hb, hy0 p hp, hcol_zero]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro p T hT
    rw [hb]
    have : (hcol G V k p (r - (p : ℤ)) (y p)) T = 0 :=
      hcol_of_card_ne G V k p _ _ T (by omega)
    exact this
  · intro p hp
    rw [DirectSum.sub_apply, hP p hp, zero_sub, neg_eq_zero]
    cases p with
    | zero =>
      rw [cechD_comp_zero', hb0 0 (by omega), map_zero]
    | succ m =>
      rw [cechD_comp_succ, hb0 (m + 1) (by omega), hb0 m hp, map_zero, map_zero, add_zero]
  · intro p T hT
    have hT' : (nonreps V T.1).card ≤ k := by omega
    rw [DirectSum.sub_apply]
    refine (sub_eq_zero.2 ?_ : c p T - (RigidCech.kSystem G V).cechD r b p T = 0)
    -- the local identity, with the internal degree of `c p` written as `i + 1`
    have transport : ∀ (p : ℕ) (i : ℤ) (j : ℤ) (h : j = i)
        (w : (RigidCech.kSystem G V).Column (p + 1) j)
        (T : {T : Finset (RigidIndex X) // T.card = p + 1}),
        (RigidCech.kSystem G V).vertical p i (i + 1)
            (hcol G V k p i (cast (congrArg ((RigidCech.kSystem G V).Column (p + 1)) h) w)) T =
          cast (congrArg (fun t => ((G.obj (face V T.1)).X (t + 1) : Type)) h)
            ((RigidCech.kSystem G V).vertical p j (j + 1) (hcol G V k p j w) T) := by
      intro p i j h w T
      subst h
      rfl
    have main : ∀ (p : ℕ) (i : ℤ) (cp : (RigidCech.kSystem G V).Column p (i + 1))
        (cn : (RigidCech.kSystem G V).Column (p + 1) i)
        (hz : (RigidCech.kSystem G V).horizontal p (i + 1) cp +
          (RigidCech.kSystem G V).vertical (p + 1) i (i + 1) cn = 0)
        (hv' : ∀ T : {T : Finset (RigidIndex X) // T.card = p + 1},
          (nonreps V T.1).card < k → cp T = 0)
        (T : {T : Finset (RigidIndex X) // T.card = p + 1})
        (_ : (nonreps V T.1).card ≤ k),
        cp T = cellVal G V
            ((RigidCech.kSystem G V).vertical p i (i + 1) (hcol G V k p i cn) T) +
          hsum G V k p (i + 1) cp T :=
      fun p i cp cn hz hv' T hT => (local_identity G V k hk p i cp cn hz hv' T hT).symm
    -- the cocycle equation in column `p + 1`
    have coc : ∀ (p : ℕ) (i : ℤ) (hi : r + 1 - (p : ℤ) = i + 1)
        (hn : r + 1 - ((p + 1 : ℕ) : ℤ) = i),
        (RigidCech.kSystem G V).horizontal p (i + 1)
            (cast (congrArg ((RigidCech.kSystem G V).Column p) hi) (c p)) +
          (RigidCech.kSystem G V).vertical (p + 1) i (i + 1)
            (cast (congrArg ((RigidCech.kSystem G V).Column (p + 1)) hn) (c (p + 1))) = 0 := by
      intro p i hi hn
      have h0 : (RigidCech.kSystem G V).cechD (r + 1) c (p + 1) = 0 := by rw [hc]; rfl
      rw [cechD_comp_succ] at h0
      have gen : ∀ (a a' n' d : ℤ) (ha : a = i + 1) (hn' : n' = i) (hd : d = i + 1)
          (h1 : a = a') (h2 : a' = d) (h3 : n' + 1 = d)
          (u : (RigidCech.kSystem G V).Column p a)
          (w : (RigidCech.kSystem G V).Column (p + 1) n'),
          (RigidCech.kSystem G V).hStep p (h1.trans h2) u +
            (RigidCech.kSystem G V).vertical (p + 1) n' d w = 0 →
          (RigidCech.kSystem G V).horizontal p (i + 1)
              (cast (congrArg ((RigidCech.kSystem G V).Column p) ha) u) +
            (RigidCech.kSystem G V).vertical (p + 1) i (i + 1)
              (cast (congrArg ((RigidCech.kSystem G V).Column (p + 1)) hn') w) = 0 := by
        intro a a' n' d ha hn' hd h1 h2 h3 u w h
        subst ha
        subst hn'
        subst hd
        exact h
      exact gen (r + 1 - (p : ℤ)) _ (r + 1 - ((p + 1 : ℕ) : ℤ)) _ hi hn
        (by omega) rfl (by omega) (by omega) (c p) (c (p + 1)) h0
    cases p with
    | zero =>
      rw [cechD_comp_zero', hb 0]
      have hzero : hsum G V k 0 (r + 1 - ((0 : ℕ) : ℤ)) (c 0) T = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [dif_neg, smul_zero]
        rintro ⟨har, _, hne⟩
        obtain ⟨z, hz⟩ := hne
        obtain ⟨hzT, hzr⟩ := Finset.mem_filter.1 hz
        obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show T.1.card = 1 from T.2)
        rw [hw, Finset.mem_singleton] at hzT ha
        rw [hzT, ← ha] at hzr
        exact hzr har
      have gen : ∀ (i a a' : ℤ) (h1 : a = i) (h2 : a' = i + 1)
          (u : (RigidCech.kSystem G V).Column 0 a')
          (w : (RigidCech.kSystem G V).Column 1 i),
          (RigidCech.kSystem G V).horizontal 0 (i + 1)
              (cast (congrArg ((RigidCech.kSystem G V).Column 0) h2) u) +
            (RigidCech.kSystem G V).vertical 1 i (i + 1) w = 0 →
          (∀ T : {T : Finset (RigidIndex X) // T.card = 0 + 1},
            (nonreps V T.1).card < k → u T = 0) →
          hsum G V k 0 a' u T = 0 →
          u T = (RigidCech.kSystem G V).vertical 0 i a' (hcol G V k 0 i w) T := by
        intro i a a' h1 h2 u w hz hv' hs
        subst h2
        have e := main 0 i u w hz hv' T hT'
        rw [hs, add_zero] at e
        exact e
      exact gen (r - ((0 : ℕ) : ℤ)) _ (r + 1 - ((0 : ℕ) : ℤ)) rfl (by push_cast; ring)
        (c 0) (y 0) (coc 0 _ (by push_cast; ring) (e 0)) (hv 0) hzero
    | succ m =>
      rw [cechD_comp_succ, hb (m + 1), hb m]
      have gen : ∀ (i a a' d : ℤ) (h2 : a = i + 1) (h3 : a' = i + 1) (h4 : d = a)
          (u : (RigidCech.kSystem G V).Column (m + 1) a)
          (w : (RigidCech.kSystem G V).Column (m + 1 + 1) i)
          (u' : (RigidCech.kSystem G V).Column (m + 1) a')
          (hu : u' = cast (congrArg ((RigidCech.kSystem G V).Column (m + 1))
            (h2.trans h3.symm)) u),
          (RigidCech.kSystem G V).horizontal (m + 1) (i + 1)
              (cast (congrArg ((RigidCech.kSystem G V).Column (m + 1)) h2) u) +
            (RigidCech.kSystem G V).vertical (m + 1 + 1) i (i + 1) w = 0 →
          (∀ T : {T : Finset (RigidIndex X) // T.card = m + 1 + 1},
            (nonreps V T.1).card < k → u T = 0) →
          u T = ((RigidCech.kSystem G V).hStep m (h3.trans h2.symm)
              (hcol G V k m a' u') +
            (RigidCech.kSystem G V).vertical (m + 1) i a (hcol G V k (m + 1) i w)) T := by
        intro i a a' d h2 h3 h4 u w u' hu hz hv'
        subst h2
        subst h3
        have hu' : u' = u := hu
        subst hu'
        have e := main (m + 1) i u' w hz hv' T hT'
        have e3 : hsum G V k (m + 1) (i + 1) u' T = cellVal G V
            ((RigidCech.kSystem G V).hStep m (rfl : i + 1 = i + 1)
              (hcol G V k m (i + 1) u') T) :=
          (horizontal_hcol G V k hk m (i + 1) u' T hT').symm
        exact e.trans ((add_comm _ _).trans (congrArg (fun z : (G.obj (face V T.1)).X (i + 1) =>
          z + cellVal G V ((RigidCech.kSystem G V).vertical (m + 1) i (i + 1)
            (hcol G V k (m + 1) i w) T)) e3))
      exact gen (r - ((m + 1 : ℕ) : ℤ)) (r + 1 - ((m + 1 : ℕ) : ℤ)) (r - (m : ℤ)) _
        (by omega) (by push_cast; ring) rfl (c (m + 1)) (y (m + 1)) (y m) rfl
        (coc (m + 1) _ (by omega) (e (m + 1))) (hv (m + 1))

theorem exact_aux (r : ℤ) (P : ℕ) : ∀ (m k : ℕ), k + m = P + 1 → 1 ≤ k →
    ∀ c : (RigidCech.kSystem G V).Cochains (r + 1),
      (RigidCech.kSystem G V).cechD (r + 1) c = 0 → (∀ p, P ≤ p → c p = 0) → Vanish G V c k →
      ∃ b : (RigidCech.kSystem G V).Cochains r, Vanish G V b 1 ∧
        (RigidCech.kSystem G V).cechD r b = c := by
  intro m
  induction m with
  | zero =>
    intro k hkm _ c _ hP hv
    have hc0 : c = 0 := by
      refine DFinsupp.ext fun p => ?_
      show c p = 0
      by_cases hp : P ≤ p
      · exact hP p hp
      · funext T
        refine hv p T ?_
        have h1 : (nonreps V T.1).card ≤ T.1.card := Finset.card_filter_le _ _
        rw [T.2] at h1
        omega
    refine ⟨0, fun _ _ _ => rfl, ?_⟩
    rw [map_zero, hc0]
  | succ m ih =>
    intro k hkm hk c hc hP hv
    obtain ⟨b, hb, hP', hv'⟩ := step G V r c hc k hk hv P hP
    have hc' : (RigidCech.kSystem G V).cechD (r + 1)
        (c - (RigidCech.kSystem G V).cechD r b) = 0 := by
      rw [map_sub, hc, (RigidCech.kSystem G V).cechD_sq, sub_zero]
    obtain ⟨b', hb', e⟩ := ih (k + 1) (by omega) (by omega) _ hc' hP' hv'
    refine ⟨b + b', fun p T hT => ?_, ?_⟩
    · rw [DirectSum.add_apply, Pi.add_apply, hb p T hT, hb' p T hT, add_zero]
    · rw [map_add, e, add_sub_cancel]

/-- A cocycle vanishing on the simplices of representatives is the differential of such a
cochain. -/
theorem kernel_exact (r : ℤ) (c : (RigidCech.kSystem G V).Cochains (r + 1))
    (hc : (RigidCech.kSystem G V).cechD (r + 1) c = 0) (hv : Vanish G V c 1) :
    ∃ b : (RigidCech.kSystem G V).Cochains r, Vanish G V b 1 ∧
      (RigidCech.kSystem G V).cechD r b = c := by
  obtain ⟨P, hP⟩ := exists_bound (RigidCech.kSystem G V) (r + 1) c
  exact exact_aux G V r P P 1 (by omega) le_rfl c hc hP hv

end Kernel

/-! ### Comparison with the finite cover by the representatives -/

section Finite

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (G : KComplex R X) (V : RigidCover X)

/-- The finite compact cover by the closures of the values of `V`. -/
def cover : CompactCover X (reps V).card where
  piece j := rigidFace V ({enum V j} : Finset (RigidIndex X))
  cover z := by
    obtain ⟨j, hj⟩ := exists_enum V (rep_mem_reps V z)
    refine ⟨j, fun i hi => ?_⟩
    rw [Finset.mem_singleton] at hi
    rw [hi, hj]
    show z ∈ closure (V.U (rep V z))
    rw [U_rep]
    exact subset_closure (V.mem_U z)

theorem overlap_eq (S : Finset (Fin (reps V).card)) :
    ((cover V).overlap S).1 = (face V (S.map (enum V).toEmbedding)).1 := by
  ext z
  constructor
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact h j hj _ (Finset.mem_singleton_self _)
  · intro h j hj i hi
    rw [Finset.mem_singleton] at hi
    rw [hi]
    exact h _ (Finset.mem_map_of_mem _ hj)

/-- Restriction of a column to the simplices of representatives. -/
def thetaCol (p : ℕ) (i : ℤ) :
    (RigidCech.kSystem G V).Column p i →ₗ[R] CompactCech.CechColumn (cover V) G p i where
  toFun x S := (G.res (face V (S.1.map (enum V).toEmbedding)) ((cover V).overlap S.1)
      (overlap_eq V S.1).le).f i
    (x ⟨S.1.map (enum V).toEmbedding, by rw [Finset.card_map]; exact S.2⟩)
  map_add' x y := by
    funext S
    simp only [Pi.add_apply]
    exact map_add _ _ _
  map_smul' c x := by
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply]
    exact map_smul _ _ _

theorem thetaCol_apply (p : ℕ) (i : ℤ) (x : (RigidCech.kSystem G V).Column p i)
    (S : {S : Finset (Fin (reps V).card) // S.card = p + 1}) :
    thetaCol G V p i x S =
      ev G V x ((cover V).overlap S.1) (S.1.map (enum V).toEmbedding) :=
  (ev_eq G V x _ _ (by rw [Finset.card_map]; exact S.2) (overlap_eq V S.1).le).symm

theorem thetaCol_horizontal (p : ℕ) (i : ℤ) (y : (RigidCech.kSystem G V).Column p i) :
    CompactCech.cechHorizontal (cover V) G p i (thetaCol G V p i y) =
      thetaCol G V (p + 1) i ((RigidCech.kSystem G V).horizontal p i y) := by
  funext T
  have hL : CompactCech.cechHorizontal (cover V) G p i (thetaCol G V p i y) T =
      ∑ a : ↥T.val, ((-1 : R) ^ (T.val.filter (fun b => b < a.val)).card) •
        (G.res ((cover V).overlap (T.val.erase a.val)) ((cover V).overlap T.val)
          ((cover V).overlap_antitone (Finset.erase_subset _ _))).f i
          (thetaCol G V p i y ⟨T.val.erase a.val, by
            rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩) := rfl
  rw [hL, thetaCol_apply]
  have hTc : (T.1.map (enum V).toEmbedding).card = p + 1 + 1 := by
    rw [Finset.card_map]; exact T.2
  rw [ev_eq G V _ _ _ hTc (overlap_eq V T.1).le,
    res_horizontal G V p i y ⟨_, hTc⟩ ((cover V).overlap T.1) (overlap_eq V T.1).le]
  rw [Finset.sum_map,
    ← Finset.sum_coe_sort T.1 (fun a => faceSign R (T.1.map (enum V).toEmbedding)
      ((enum V).toEmbedding a) • ev G V y ((cover V).overlap T.1)
        ((T.1.map (enum V).toEmbedding).erase ((enum V).toEmbedding a)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsign : faceSign R (T.1.map (enum V).toEmbedding) ((enum V).toEmbedding a.1) =
      (-1 : R) ^ (T.1.filter (fun b => b < a.1)).card := by
    unfold faceSign
    rw [Finset.filter_map, Finset.card_map]
    refine congrArg (fun s : Finset (Fin (reps V).card) => (-1 : R) ^ s.card)
      (Finset.filter_congr fun b _ => ?_)
    exact (enum V).lt_iff_lt
  rw [hsign, ← Finset.map_erase]
  refine congrArg (fun w => (-1 : R) ^ (T.1.filter (fun b => b < a.1)).card • w) ?_
  have hc : (T.1.erase a.1).card = p + 1 := by
    rw [Finset.card_erase_of_mem a.2, T.2]
    rfl
  have hmc : ((T.1.erase a.1).map (enum V).toEmbedding).card = p + 1 := by
    rw [Finset.card_map]; exact hc
  rw [thetaCol_apply, res_ev G V y _ _ hmc (overlap_eq V _).le]

/-- The map onto the Čech complex of the finite cover. -/
def theta (q : ℤ) : (RigidCech.kSystem G V).Cochains q →ₗ[R] CompactCech.CechGraded (cover V) G q :=
  DirectSum.toModule R ℕ _ fun p =>
    (LinearMap.single R (fun p : ℕ => CompactCech.CechColumn (cover V) G p (q - (p : ℤ))) p) ∘ₗ
      thetaCol G V p (q - (p : ℤ))

theorem theta_apply (q : ℤ) (c : (RigidCech.kSystem G V).Cochains q) (p : ℕ) :
    theta G V q c p = thetaCol G V p (q - (p : ℤ)) (c p) := by
  induction c using DirectSum.induction_on with
  | H_zero =>
    rw [map_zero, DirectSum.zero_apply, map_zero]
    rfl
  | H_basic p' x =>
    rw [← DirectSum.lof_eq_of R]
    unfold theta
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, LinearMap.coe_single]
    by_cases h : p' = p
    · subst h
      rw [Pi.single_eq_same, DirectSum.lof_apply]
    · rw [Pi.single_eq_of_ne (Ne.symm h), lof_ne (R := R) h, map_zero]
  | H_plus x y hx hy =>
    rw [map_add, Pi.add_apply, hx, hy, DirectSum.add_apply, map_add]

theorem thetaCol_cast (p : ℕ) {i j : ℤ} (e : i = j) (z : (RigidCech.kSystem G V).Column p i) :
    thetaCol G V p j (cast (congrArg ((RigidCech.kSystem G V).Column p) e) z) =
      cast (congrArg (CompactCech.CechColumn (cover V) G p) e) (thetaCol G V p i z) := by
  subst e
  rfl

theorem thetaCol_vertical (p : ℕ) (i j : ℤ) (x : (RigidCech.kSystem G V).Column p i)
    (T : {T : Finset (Fin (reps V).card) // T.card = p + 1}) :
    thetaCol G V p j ((RigidCech.kSystem G V).vertical p i j x) T =
      ((-1 : R) ^ p) • (G.obj ((cover V).overlap T.1)).d i j (thetaCol G V p i x T) := by
  have h : thetaCol G V p i x T = (G.res (face V (T.1.map (enum V).toEmbedding))
      ((cover V).overlap T.1) (overlap_eq V T.1).le).f i
      (x ⟨T.1.map (enum V).toEmbedding, by rw [Finset.card_map]; exact T.2⟩) := rfl
  rw [h, res_d]
  exact ((G.res (face V (T.1.map (enum V).toEmbedding)) ((cover V).overlap T.1)
    (overlap_eq V T.1).le).f j).hom.map_smul _ _

theorem theta_d (q : ℤ) (c : (RigidCech.kSystem G V).Cochains q) :
    theta G V (q + 1) ((RigidCech.kSystem G V).cechD q c) =
      CompactCech.cechD (cover V) G q (theta G V q c) := by
  funext p
  rw [theta_apply]
  cases p with
  | zero =>
    funext T
    rw [CompactCech.cechD_zero, cechD_comp_zero', thetaCol_vertical, theta_apply, pow_zero,
      one_smul]
  | succ p =>
    rw [cechD_comp_succ, map_add, CompactCech.cechD_succ, theta_apply, theta_apply]
    congr 1
    · rw [(RigidCech.kSystem G V).hStep_apply, thetaCol_cast, thetaCol_horizontal]
      all_goals (push_cast; ring)
    · funext T
      exact thetaCol_vertical G V (p + 1) _ _ _ T

/-- The map of total complexes. -/
def Theta : (RigidCech.kSystem G V).total ⟶ CompactCech.compactTotal (cover V) G where
  f q := ModuleCat.ofHom (theta G V q)
  comm' := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [(RigidCech.kSystem G V).total_d, CompactCech.cechTotal_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact (theta_d G V i c).symm

theorem kAugV_Theta : kAugV G V ≫ Theta G V = CompactCech.cechAugmentation (cover V) G := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change theta G V q ((kAugV G V).f q z) = (CompactCech.cechAugmentation (cover V) G).f q z
  funext p
  rw [theta_apply]
  unfold kAugV
  rw [ImplicitAtlas.Full.SA.augment_f]
  cases p with
  | zero =>
    rw [DirectSum.lof_apply, CompactCech.cechAugmentation_zero]
    have gen : ∀ (j : ℤ) (e : q = j),
        thetaCol G V 0 j (ImplicitAtlas.Full.SA.augColumn (RigidCech.kSystem G V)
          (fun S => G.res (globalK X) (rigidFace V S) (Set.subset_univ _)) q j e z) =
        cast (congrArg (CompactCech.CechColumn (cover V) G 0) e)
          (show CompactCech.CechColumn (cover V) G 0 q from fun T =>
            (G.res ⟨Set.univ, isCompact_univ⟩ ((cover V).overlap T.val)
              (Set.subset_univ _)).f q z) := by
      intro j e
      subst e
      funext T
      exact res_res_f G _ _ q z
    exact gen _ _
  | succ p =>
    rw [lof_ne (R := R) (Nat.succ_ne_zero p).symm, map_zero, CompactCech.cechAugmentation_succ]

/-- A lift of a finite column to all labels. -/
def liftCol (p : ℕ) (i : ℤ) (w : CompactCech.CechColumn (cover V) G p i) :
    (RigidCech.kSystem G V).Column p i :=
  fun T => if h : ∃ S : Finset (Fin (reps V).card), S.map (enum V).toEmbedding = T.1 then
    (G.res ((cover V).overlap h.choose) (face V T.1)
      (by rw [overlap_eq, h.choose_spec])).f i
      (w ⟨h.choose, by
        have e := congrArg Finset.card h.choose_spec
        rw [Finset.card_map, T.2] at e
        exact e⟩)
  else 0

theorem thetaCol_liftCol (p : ℕ) (i : ℤ) (w : CompactCech.CechColumn (cover V) G p i) :
    thetaCol G V p i (liftCol G V p i w) = w := by
  funext S
  have h : ∃ S' : Finset (Fin (reps V).card),
      S'.map (enum V).toEmbedding = S.1.map (enum V).toEmbedding := ⟨S.1, rfl⟩
  have hS : h.choose = S.1 := Finset.map_injective _ h.choose_spec
  change (G.res (face V (S.1.map (enum V).toEmbedding)) ((cover V).overlap S.1)
      (overlap_eq V S.1).le).f i (liftCol G V p i w ⟨S.1.map (enum V).toEmbedding, _⟩) = w S
  unfold liftCol
  rw [dif_pos h]
  rw [res_res_f]
  have key : ∀ (A : Finset (Fin (reps V).card)) (hA : A.card = p + 1) (_ : A = S.1)
      (hsub : ((cover V).overlap S.1).1 ⊆ ((cover V).overlap A).1),
      (G.res ((cover V).overlap A) ((cover V).overlap S.1) hsub).f i (w ⟨A, hA⟩) = w S := by
    intro A hA e hsub
    subst e
    exact res_self_f G _ _ _
  exact key _ _ hS _

theorem theta_surjective (q : ℤ) : Function.Surjective (theta G V q) := by
  intro z
  refine ⟨∑ p ∈ Finset.range (reps V).card,
    DirectSum.lof R ℕ (fun p : ℕ => (RigidCech.kSystem G V).Column p (q - (p : ℤ))) p
      (liftCol G V p (q - (p : ℤ)) (z p)), ?_⟩
  funext p
  rw [theta_apply, sum_lof_comp (R := R)
    (M := fun p : ℕ => (RigidCech.kSystem G V).Column p (q - (p : ℤ)))]
  split_ifs with h
  · exact thetaCol_liftCol G V p _ (z p)
  · rw [Finset.mem_range] at h
    rw [map_zero]
    exact (CompactCech.cechColumn_high (cover V) G p _ (by omega) (z p)).symm

theorem theta_eq_zero_iff (q : ℤ) (c : (RigidCech.kSystem G V).Cochains q) :
    theta G V q c = 0 ↔ Vanish G V c 1 := by
  constructor
  · intro h p T hT
    have hsub : ∀ x ∈ T.1, x ∈ reps V := by
      intro x hx
      by_contra hxr
      have : 0 < (nonreps V T.1).card := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hxr⟩⟩
      omega
    set S : Finset (Fin (reps V).card) := Finset.univ.filter (fun j => enum V j ∈ T.1)
    have hS : S.map (enum V).toEmbedding = T.1 := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
        exact (Finset.mem_filter.1 hj).2
      · intro hx
        obtain ⟨j, rfl⟩ := exists_enum V (hsub x hx)
        exact Finset.mem_map.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hSc : S.card = p + 1 := by
      have e := congrArg Finset.card hS
      rw [Finset.card_map, T.2] at e
      exact e
    have h0 : thetaCol G V p (q - (p : ℤ)) (c p) ⟨S, hSc⟩ = 0 := by
      rw [← theta_apply, h]
      rfl
    have h1 : (G.res (face V (S.map (enum V).toEmbedding)) ((cover V).overlap S)
        (overlap_eq V S).le).f (q - (p : ℤ))
        (c p ⟨S.map (enum V).toEmbedding, by rw [Finset.card_map]; exact hSc⟩) = 0 := h0
    have h2 := congrArg (fun w => (G.res ((cover V).overlap S)
      (face V (S.map (enum V).toEmbedding)) (overlap_eq V S).ge).f (q - (p : ℤ)) w) h1
    simp only at h2
    rw [res_res_f, res_self_f, map_zero] at h2
    have key : ∀ (A : Finset (RigidIndex X)) (hA : A.card = p + 1) (_ : A = T.1),
        c p ⟨A, hA⟩ = 0 → c p T = 0 := by
      intro A hA e hz
      subst e
      exact hz
    exact key _ _ hS h2
  · intro h
    funext p
    rw [theta_apply]
    funext S
    have h0 : c p ⟨S.1.map (enum V).toEmbedding, by rw [Finset.card_map]; exact S.2⟩ = 0 := by
      refine h p _ ?_
      have : nonreps V (S.1.map (enum V).toEmbedding) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x hx => ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hx
        exact not_not_intro (enum_mem V j)
      show (nonreps V (S.1.map (enum V).toEmbedding)).card < 1
      rw [this]
      exact Nat.zero_lt_one
    change (G.res (face V (S.1.map (enum V).toEmbedding)) ((cover V).overlap S.1)
      (overlap_eq V S.1).le).f _ (c p ⟨S.1.map (enum V).toEmbedding, _⟩) = 0
    rw [h0, map_zero]

theorem Theta_bijective (q : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (Theta G V) q).hom := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have dS : ∀ (s : ℤ) (w : (RigidCech.kSystem G V).Cochains s),
      (RigidCech.kSystem G V).total.d s (s + 1) w = (RigidCech.kSystem G V).cechD s w := by
    intro s w
    rw [(RigidCech.kSystem G V).total_d]
    rfl
  have dC : ∀ (s : ℤ) (w : CompactCech.CechGraded (cover V) G s),
      (CompactCech.compactTotal (cover V) G).d s (s + 1) w = CompactCech.cechD (cover V) G s w := by
    intro s w
    rw [CompactCech.cechTotal_d]
    rfl
  refine SelfProof.homologyMap_bijective_of_elements _ r (r + 1) (r + 1 + 1) rfl rfl ?_ ?_
  · rintro z hz ⟨x, hx⟩
    let z' : (RigidCech.kSystem G V).Cochains (r + 1) := z
    obtain ⟨w, hw⟩ := theta_surjective G V r x
    have hz' : (RigidCech.kSystem G V).cechD (r + 1) z' = 0 := (dS (r + 1) z').symm.trans hz
    have hx' : CompactCech.cechD (cover V) G r x = theta G V (r + 1) z' := (dC r x).symm.trans hx
    have hk : theta G V (r + 1) (z' - (RigidCech.kSystem G V).cechD r w) = 0 := by
      rw [map_sub, theta_d, hw, hx', sub_self]
    obtain ⟨b, _, hb⟩ := kernel_exact G V r _
      (by rw [map_sub, hz', (RigidCech.kSystem G V).cechD_sq, sub_zero])
      ((theta_eq_zero_iff G V _ _).1 hk)
    refine ⟨show (RigidCech.kSystem G V).Cochains r from w + b, (dS r _).trans ?_⟩
    change (RigidCech.kSystem G V).cechD r (w + b) = z'
    rw [map_add, hb, add_sub_cancel]
  · intro x hx
    let x' : CompactCech.CechGraded (cover V) G (r + 1) := x
    have hx' : CompactCech.cechD (cover V) G (r + 1) x' = 0 := (dC (r + 1) x').symm.trans hx
    obtain ⟨w, hw⟩ := theta_surjective G V (r + 1) x'
    have h0 : theta G V (r + 1 + 1) ((RigidCech.kSystem G V).cechD (r + 1) w) = 0 := by
      rw [theta_d, hw, hx']
    obtain ⟨b, hb0, hb⟩ := kernel_exact G V (r + 1) _
      ((RigidCech.kSystem G V).cechD_sq _ w) ((theta_eq_zero_iff G V _ _).1 h0)
    refine ⟨show (RigidCech.kSystem G V).Cochains (r + 1) from w - b,
      show CompactCech.CechGraded (cover V) G r from 0, (dS (r + 1) _).trans ?_, ?_⟩
    · change (RigidCech.kSystem G V).cechD (r + 1) (w - b) = 0
      rw [map_sub, hb, sub_self]
    · have h1 : (Theta G V).f (r + 1) (w - b) = x := by
        change theta G V (r + 1) (w - b) = x'
        rw [map_sub, (theta_eq_zero_iff G V _ _).2 hb0, sub_zero, hw]
      change (CompactCech.compactTotal (cover V) G).d r (r + 1) 0 + (Theta G V).f (r + 1) (w - b) = x
      rw [map_zero, zero_add]
      exact h1

/-- Descent along one rigid cover. -/
theorem kAugV_bijective (hE : emptyDescent G) (hM : mvDescent G) (q : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (kAugV G V) q).hom := by
  have h := SelfProof.augmentation_bijective G (cover V) hE hM q
  rw [← kAugV_Theta, HomologicalComplex.homologyMap_comp] at h
  exact (Function.Bijective.of_comp_iff' (Theta_bijective G V q) _).1 h

end Finite

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment

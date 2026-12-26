import ImplicitAtlas.Specs.Full.SA.RigidCech
import ImplicitAtlas.Specs.Full.DR.LocalDual
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.Combinatorics

/-!
Alternating cochains of a compact module presheaf on a rigid cover, their coboundary, the prism
homotopy for a label map, and the trace on a closed subset.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.SA.RigidCech

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

/-! ## Signs on faces -/

section Faces
variable {L : Type*} [LinearOrder L]

theorem image_succAbove {n : ℕ} (s : Fin (n + 1) → L) (hs : Function.Injective s)
    (j : Fin (n + 1)) :
    Finset.univ.image (s ∘ j.succAbove) = (Finset.univ.image s).erase (s j) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Function.comp]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne j m (hs h), _, rfl⟩
  · rintro ⟨h, i, rfl⟩
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (y := j) (x := i) fun e => h (e ▸ rfl)
    exact ⟨m, rfl⟩

theorem sgn_face {n : ℕ} (s : Fin (n + 1) → L) (hs : Function.Injective s) (j : Fin (n + 1)) :
    (-1 : ℤ) ^ ((Finset.univ.image s).filter (fun b => b < s j)).card * sgn (s ∘ j.succAbove) =
      sgn s * (-1 : ℤ) ^ (j : ℕ) := by
  have hne : ∀ m, s j ≠ s (j.succAbove m) := fun m h => Fin.succAbove_ne j m (hs h).symm
  have hP : (∏ m : Fin n, eps (s j) (s (j.succAbove m))) =
      (-1 : ℤ) ^ ((Finset.univ.image s).filter (fun b => b < s j)).card := by
    have h1 : ∀ m : Fin n, eps (s j) (s (j.succAbove m)) =
        if s (j.succAbove m) < s j then -1 else 1 := by
      intro m
      unfold eps
      rcases lt_or_gt_of_ne (hne m) with h | h
      · rw [if_pos h, if_neg h.asymm]
      · rw [if_neg h.asymm, if_pos h, if_pos h]
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have e : (Finset.univ.image s).filter (fun b => b < s j) =
        (Finset.univ.filter fun m : Fin n => s (j.succAbove m) < s j).image
          (s ∘ j.succAbove) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
      constructor
      · rintro ⟨⟨i, rfl⟩, h⟩
        obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (y := j) (x := i)
          fun e => (lt_irrefl _ (e ▸ h))
        exact ⟨m, h, rfl⟩
      · rintro ⟨m, h, rfl⟩
        exact ⟨⟨_, rfl⟩, h⟩
    rw [e, Finset.card_image_of_injective]
    exact hs.comp Fin.succAbove_right_injective
  rw [sgn_succ s j, hP]
  have h2 : (-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (j : ℕ) = 1 := by
    rw [← mul_pow]
    simp
  linear_combination -(sgn (s ∘ j.succAbove) *
    (-1 : ℤ) ^ ((Finset.univ.image s).filter (fun b => b < s j)).card) * h2

end Faces

/-! ## Enumerations of finite sets of labels -/

/-- A choice of enumeration of the finite sets of labels, compatible with deleting an entry. -/
structure Enum (L : Type) [DecidableEq L] where
  e : ∀ (p : ℕ), {S : Finset L // S.card = p + 1} → Fin (p + 1) → L
  inj : ∀ p S, Function.Injective (e p S)
  image : ∀ p S, Finset.univ.image (e p S) = S.val
  face : ∀ (p : ℕ) (S : {S : Finset L // S.card = p + 1 + 1}) (j : Fin (p + 2))
    (T : {S : Finset L // S.card = p + 1}), T.val = S.val.erase (e (p + 1) S j) →
    e p T = e (p + 1) S ∘ j.succAbove

section Enum
variable {L J : Type} [DecidableEq L] [LinearOrder J] (φ : L → J) (hφ : Function.Injective φ)

/-- The enumeration increasing for the order pulled back along `φ`. -/
def enumBy : Enum L :=
  have card : ∀ (p : ℕ) (S : {S : Finset L // S.card = p + 1}), (S.val.image φ).card = p + 1 :=
    fun _ S => (Finset.card_image_of_injective _ hφ).trans S.property
  have mem : ∀ (p : ℕ) (S : {S : Finset L // S.card = p + 1}) (i : Fin (p + 1)),
      ∃ l, l ∈ S.val ∧ φ l = (S.val.image φ).orderEmbOfFin (card p S) i := fun p S i =>
    Finset.mem_image.mp ((S.val.image φ).orderEmbOfFin_mem (card p S) i)
  let e : ∀ (p : ℕ), {S : Finset L // S.card = p + 1} → Fin (p + 1) → L :=
    fun p S i => (mem p S i).choose
  have val : ∀ p S i, φ (e p S i) = (S.val.image φ).orderEmbOfFin (card p S) i :=
    fun p S i => (mem p S i).choose_spec.2
  have mono : ∀ p S, StrictMono (φ ∘ e p S) := fun p S i j h => by
    simp only [Function.comp, val]
    exact (OrderEmbedding.strictMono _) h
  have inj : ∀ p S, Function.Injective (e p S) := fun p S i j h =>
    (mono p S).injective (congrArg φ h)
  have image : ∀ p S, Finset.univ.image (e p S) = S.val := fun p S => by
    refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hl
      exact (mem p S i).choose_spec.1
    · rw [Finset.card_image_of_injective _ (inj p S), S.property, Finset.card_univ,
        Fintype.card_fin]
  { e := e
    inj := inj
    image := image
    face := fun p S j T hT => by
      funext i
      apply hφ
      rw [val]
      have h1 : ∀ i, (φ ∘ (e (p + 1) S ∘ j.succAbove)) i ∈ T.val.image φ := by
        intro i
        refine Finset.mem_image_of_mem φ ?_
        rw [hT, ← image (p + 1) S, ← image_succAbove_aux (e (p + 1) S) (inj _ _) j]
        exact Finset.mem_image_of_mem (e (p + 1) S ∘ j.succAbove) (Finset.mem_univ i)
      have h2 := Finset.orderEmbOfFin_unique (card p T) h1
        ((mono (p + 1) S).comp (Fin.strictMono_succAbove j))
      exact (congrFun h2 i).symm }
where
  image_succAbove_aux {n : ℕ} (s : Fin (n + 1) → L) (hs : Function.Injective s)
      (j : Fin (n + 1)) :
      Finset.univ.image (s ∘ j.succAbove) = (Finset.univ.image s).erase (s j) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Function.comp]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun h => Fin.succAbove_ne j m (hs h), _, rfl⟩
    · rintro ⟨h, i, rfl⟩
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (y := j) (x := i) fun e => h (e ▸ rfl)
      exact ⟨m, rfl⟩

theorem enumBy_mono (p : ℕ) (S : {S : Finset L // S.card = p + 1}) :
    StrictMono (φ ∘ (enumBy φ hφ).e p S) := by
  intro i j h
  have val : ∀ i, φ ((enumBy φ hφ).e p S i) = (S.val.image φ).orderEmbOfFin
      ((Finset.card_image_of_injective _ hφ).trans S.property) i := fun i =>
    (Finset.mem_image.mp ((S.val.image φ).orderEmbOfFin_mem
      ((Finset.card_image_of_injective _ hφ).trans S.property) i)).choose_spec.2
  simp only [Function.comp, val]
  exact (OrderEmbedding.strictMono _) h

/-- A `φ`-increasing tuple with the right entries is the chosen enumeration. -/
theorem enumBy_unique (p : ℕ) (S : {S : Finset L // S.card = p + 1}) (t : Fin (p + 1) → L)
    (mem : ∀ i, t i ∈ S.val) (mono : StrictMono (φ ∘ t)) : (enumBy φ hφ).e p S = t := by
  have card : (S.val.image φ).card = p + 1 :=
    (Finset.card_image_of_injective _ hφ).trans S.property
  have h1 := Finset.orderEmbOfFin_unique card
    (f := φ ∘ t) (fun i => Finset.mem_image_of_mem φ (mem i)) mono
  have h2 := Finset.orderEmbOfFin_unique card (f := φ ∘ (enumBy φ hφ).e p S)
    (fun i => Finset.mem_image_of_mem φ (by
      rw [← (enumBy φ hφ).image p S]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (enumBy_mono φ hφ p S)
  funext i
  exact hφ (congrFun (h2.trans h1.symm) i)

end Enum

/-! ## Cochains -/

section Cochains
variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
  (F : HA.CompactModule R Z)

/-- Alternating cochains of degree `p` on a rigid cover. -/
abbrev Coch (V : RigidCover Z) (p : ℕ) : Type :=
  (S : {S : Finset (RigidIndex Z) // S.card = p + 1}) → ↑(F.obj (rigidFace V S.val))

/-- The compact set `K` lies in the closures of all the members labelled by `t`. -/
def Under (V : RigidCover Z) (K : KSet Z) {n : ℕ} (t : Fin n → RigidIndex Z) : Prop :=
  ∀ i, K.1 ⊆ closure (V.U (t i))

variable {F} {V W : RigidCover Z}

theorem Under.face {K : KSet Z} {n : ℕ} {t : Fin n → RigidIndex Z} (h : Under V K t) :
    K.1 ⊆ (rigidFace V (Finset.univ.image t : Finset (RigidIndex Z))).1 := by
  intro x hx (l : RigidIndex Z) hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp
    (show l ∈ (Finset.univ.image t : Finset (RigidIndex Z)) from hl)
  exact h i hx

theorem under_of_face {K : KSet Z} {n : ℕ} {t : Fin n → RigidIndex Z}
    {S : Finset (RigidIndex Z)} (ht : ∀ i, t i ∈ S) (h : K.1 ⊆ (rigidFace V S).1) :
    Under V K t := fun i _ hx => h hx (t i) (ht i)

theorem res_res (K L M : KSet Z) (h : L.1 ⊆ K.1) (k : M.1 ⊆ L.1) (y : F.obj K) :
    F.res L M k (F.res K L h y) = F.res K M (k.trans h) y :=
  ConcreteCategory.congr_hom (F.res_comp K L M h k) y

open Classical in
/-- The value of a cochain on a tuple of labels, restricted to `K`. -/
def val {p : ℕ} (c : Coch F V p) (K : KSet Z) (t : Fin (p + 1) → RigidIndex Z) : F.obj K :=
  if h : Under V K t ∧ (Finset.univ.image t).card = p + 1 then
    sgn t • F.res (rigidFace V (Finset.univ.image t : Finset (RigidIndex Z))) K h.1.face (c ⟨_, h.2⟩)
  else 0

theorem val_of_not_injective {p : ℕ} (c : Coch F V p) (K : KSet Z)
    (t : Fin (p + 1) → RigidIndex Z) (ht : ¬Function.Injective t) : val c K t = 0 := by
  unfold val
  rw [dif_neg]
  rintro ⟨-, h⟩
  refine ht fun a b hab => ?_
  have := Finset.card_image_iff.mp (h.trans
    ((Fintype.card_fin (p + 1)).symm.trans Finset.card_univ.symm))
  exact this (Finset.mem_univ a) (Finset.mem_univ b) hab

theorem val_eq {p : ℕ} (c : Coch F V p) (K : KSet Z) (t : Fin (p + 1) → RigidIndex Z)
    (ht : Function.Injective t) (S : {S : Finset (RigidIndex Z) // S.card = p + 1})
    (hS : Finset.univ.image t = S.val) (h : K.1 ⊆ (rigidFace V S.val).1) :
    val c K t = sgn t • F.res (rigidFace V S.val) K h (c S) := by
  obtain ⟨S, hc⟩ := S
  dsimp only at hS h ⊢
  subst hS
  have hu : Under V K t := under_of_face (fun i => Finset.mem_image_of_mem t (Finset.mem_univ i)) h
  unfold val
  rw [dif_pos ⟨hu, hc⟩]

theorem val_res {p : ℕ} (c : Coch F V p) (K L : KSet Z) (h : L.1 ⊆ K.1)
    (t : Fin (p + 1) → RigidIndex Z) (hu : Under V K t) :
    F.res K L h (val c K t) = val c L t := by
  by_cases ht : Function.Injective t
  · have hc : (Finset.univ.image t).card = p + 1 := by
      rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    rw [val_eq c K t ht ⟨_, hc⟩ rfl hu.face, val_eq c L t ht ⟨_, hc⟩ rfl (h.trans hu.face),
      map_zsmul, res_res]
  · rw [val_of_not_injective c K t ht, val_of_not_injective c L t ht, map_zero]

/-- The Čech coboundary. -/
def cbd {p : ℕ} (c : Coch F V p) : Coch F V (p + 1) := fun S =>
  ∑ a : ↥S.val, ((-1 : ℤ) ^ (S.val.filter (fun b => b < a.val)).card) •
    F.res (rigidFace V (S.val.erase a.val)) (rigidFace V S.val)
      (rigidCompactFace_antitone V (Finset.erase_subset _ _))
      (c ⟨S.val.erase a.val, by
        rw [Finset.card_erase_of_mem a.property, S.property]; rfl⟩)

/-- The coboundary evaluated along an enumeration of the face. -/
theorem cbd_apply {p : ℕ} (c : Coch F V p) (S : {S : Finset (RigidIndex Z) // S.card = p + 1 + 1})
    (s : Fin (p + 2) → RigidIndex Z) (hs : Function.Injective s)
    (himg : Finset.univ.image s = S.val) (X : Fin (p + 2) → F.obj (rigidFace V S.val))
    (hX : ∀ (j : Fin (p + 2)) (T : {S : Finset (RigidIndex Z) // S.card = p + 1})
      (hT : T.val = S.val.erase (s j)),
      F.res (rigidFace V T.val) (rigidFace V S.val)
        (rigidCompactFace_antitone V (hT ▸ Finset.erase_subset _ _)) (c T) = X j) :
    cbd c S = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (S.val.filter (fun b => b < s j)).card) • X j := by
  have mem : ∀ j, s j ∈ S.val := fun j => himg ▸ Finset.mem_image_of_mem s (Finset.mem_univ j)
  let e : Fin (p + 2) → ↥S.val := fun j => ⟨s j, mem j⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b h => hs (congrArg Subtype.val h), fun a => ?_⟩
    have ha : a.val ∈ Finset.univ.image s := by
      rw [himg]
      exact a.property
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ha
    exact ⟨j, Subtype.ext hj⟩
  unfold cbd
  rw [← (Equiv.ofBijective e he).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (((-1 : ℤ) ^ (S.val.filter (fun b => b < s j)).card) • ·)
    (hX j ⟨S.val.erase (s j), by
      rw [Finset.card_erase_of_mem (mem j), S.property]; rfl⟩ rfl)

theorem val_cbd {p : ℕ} (c : Coch F V p) (K : KSet Z) (t : Fin (p + 2) → RigidIndex Z)
    (hu : Under V K t) : val (cbd c) K t = cob (val c K) t := by
  unfold cob
  by_cases ht : Function.Injective t
  · have hc : (Finset.univ.image t).card = p + 1 + 1 := by
      rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    have face : ∀ j : Fin (p + 2), Under V K (t ∘ j.succAbove) := fun j i => hu _
    have inj : ∀ j : Fin (p + 2), Function.Injective (t ∘ j.succAbove) :=
      fun j => ht.comp Fin.succAbove_right_injective
    have card : ∀ j : Fin (p + 2), (Finset.univ.image (t ∘ j.succAbove)).card = p + 1 :=
      fun j => by
        rw [Finset.card_image_of_injective _ (inj j), Finset.card_univ, Fintype.card_fin]
    rw [val_eq (cbd c) K t ht ⟨_, hc⟩ rfl hu.face]
    rw [cbd_apply c ⟨_, hc⟩ t ht rfl (fun j => F.res (rigidFace V
      (Finset.univ.image (t ∘ j.succAbove) : Finset (RigidIndex Z))) (rigidFace V (Finset.univ.image t : Finset (RigidIndex Z)))
      (rigidCompactFace_antitone V (by
        rw [image_succAbove t ht]
        exact Finset.erase_subset _ _)) (c ⟨_, card j⟩))]
    · rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [val_eq c K (t ∘ j.succAbove) (inj j) ⟨_, card j⟩ rfl (face j).face, map_zsmul,
        res_res, smul_smul, smul_smul]
      refine congrArg (· • F.res _ K (face j).face (c ⟨_, card j⟩)) ?_
      have h1 := sgn_face t ht j
      have h2 : (-1 : ℤ) ^ ((Finset.univ.image t).filter (fun b => b < t j)).card *
          (-1 : ℤ) ^ ((Finset.univ.image t).filter (fun b => b < t j)).card = 1 := by
        rw [← mul_pow]
        simp
      have h4 : (-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (j : ℕ) = 1 := by
        rw [← mul_pow]
        simp
      linear_combination (-((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^
          ((Finset.univ.image t).filter (fun b => b < t j)).card)) * h1 +
        ((-1 : ℤ) ^ (j : ℕ) * sgn (t ∘ j.succAbove)) * h2 -
        (sgn t * (-1 : ℤ) ^ ((Finset.univ.image t).filter (fun b => b < t j)).card) * h4
    · intro j T hT
      have e : T = ⟨_, card j⟩ := Subtype.ext (hT.trans (image_succAbove t ht j).symm)
      subst e
      rfl
  · rw [val_of_not_injective (cbd c) K t ht]
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp ht
    have key : ∀ a b : Fin (p + 2), a < b → t a = t b →
        (∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • val c K (t ∘ j.succAbove)) = 0 := by
      intro a b hlt heq
      have other : ∀ j, j ≠ a → j ≠ b → val c K (t ∘ j.succAbove) = 0 := by
        intro j ha hb
        refine val_of_not_injective c K _ fun hinj => ?_
        obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq (y := j) (x := a) ha.symm
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (y := j) (x := b) hb.symm
        have : x = y := hinj (by simp only [Function.comp, hx, hy, heq])
        exact (ne_of_lt hlt) (hx.symm.trans ((congrArg _ this).trans hy))
      rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun j _ hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [other j hj.1 hj.2, smul_zero]),
        Finset.sum_pair (ne_of_lt hlt)]
      have himg : ∀ a b : Fin (p + 2), a ≠ b → t a = t b →
          Finset.univ.image (t ∘ a.succAbove) = Finset.univ.image t := by
        intro a b hab heq
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
        constructor
        · rintro ⟨m, rfl⟩
          exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩
          by_cases hi : i = a
          · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (y := a) (x := b) hab.symm
            exact ⟨m, by rw [hm, ← heq, hi]⟩
          · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (y := a) (x := i) hi
            exact ⟨m, by rw [hm]⟩
      have ia := himg a b (ne_of_lt hlt) heq
      have ib := himg b a (ne_of_gt hlt) heq.symm
      by_cases hinj : Function.Injective (t ∘ a.succAbove)
      · have card : (Finset.univ.image t).card = p + 1 := by
          rw [← ia, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hinjb : Function.Injective (t ∘ b.succAbove) := by
          have := Finset.card_image_iff.mp (show (Finset.univ.image (t ∘ b.succAbove)).card =
              (Finset.univ : Finset (Fin (p + 1))).card by
            rw [ib, card, Finset.card_univ, Fintype.card_fin])
          exact fun x y h => this (Finset.mem_univ x) (Finset.mem_univ y) h
        rw [val_eq c K _ hinj ⟨_, card⟩ ia hu.face, val_eq c K _ hinjb ⟨_, card⟩ ib hu.face,
          smul_smul, smul_smul, ← add_smul, sgn_repeat t hlt heq, zero_smul]
      · have hinjb : ¬Function.Injective (t ∘ b.succAbove) := by
          intro h
          refine hinj ?_
          have card : (Finset.univ.image t).card = p + 1 := by
            rw [← ib, Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]
          have := Finset.card_image_iff.mp (show (Finset.univ.image (t ∘ a.succAbove)).card =
              (Finset.univ : Finset (Fin (p + 1))).card by
            rw [ia, card, Finset.card_univ, Fintype.card_fin])
          exact fun x y e => this (Finset.mem_univ x) (Finset.mem_univ y) e
        rw [val_of_not_injective c K _ hinj, val_of_not_injective c K _ hinjb, smul_zero,
          smul_zero, add_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (key a b h hab).symm
    · exact (key b a h hab.symm).symm

/-! ### Restriction to a finer cover and change of coefficients -/

def rst (h : V ≤ W) {p : ℕ} (c : Coch F V p) : Coch F W p := fun S =>
  F.res (rigidFace V S.val) (rigidFace W S.val) (rigidCompactFace_refine h S.val) (c S)

theorem val_rst (h : V ≤ W) {p : ℕ} (c : Coch F V p) (K : KSet Z)
    (t : Fin (p + 1) → RigidIndex Z) (hu : Under W K t) : val (rst h c) K t = val c K t := by
  by_cases ht : Function.Injective t
  · have hc : (Finset.univ.image t).card = p + 1 := by
      rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    have hu' : Under V K t := fun i => (hu i).trans (closure_mono (h _))
    rw [val_eq (rst h c) K t ht ⟨_, hc⟩ rfl hu.face, val_eq c K t ht ⟨_, hc⟩ rfl hu'.face]
    exact congrArg (sgn t • ·) (res_res _ _ _ _ _ _)
  · rw [val_of_not_injective _ K t ht, val_of_not_injective c K t ht]

/-! ### The prism homotopy -/

variable (g : RigidIndex Z → RigidIndex Z) (E : Enum (RigidIndex Z))

/-- The labels of `V` are finer than those of `V'` and than their images under `g`. -/
structure Refines (g : RigidIndex Z → RigidIndex Z) (V' V : RigidCover Z) : Prop where
  le : ∀ l, V.U l ⊆ V'.U l
  map : ∀ l, V.U l ⊆ V'.U (g l)

variable {g} {V' : RigidCover Z} (hg : Refines g V' V)

theorem Refines.under (hg : Refines g V' V) {n m : ℕ} (s : Fin m → RigidIndex Z)
    (S : Finset (RigidIndex Z)) (hs : ∀ i, s i ∈ S) (v : Fin n → RigidIndex Z)
    (hv : ∀ i, (∃ m, v i = s m) ∨ ∃ m, v i = g (s m)) : Under V' (rigidFace V S) v := by
  intro i x hx
  rcases hv i with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm]
    exact closure_mono (hg.le _) (hx _ (hs m))
  · rw [hm]
    exact closure_mono (hg.map _) (hx _ (hs m))

def pullG (V : RigidCover Z) (g : RigidIndex Z → RigidIndex Z) {p : ℕ} (c : Coch F V' p) :
    Coch F V p := fun S =>
  sgn (E.e p S) • val c (rigidFace V S.val) (g ∘ E.e p S)

def hop (V : RigidCover Z) (g : RigidIndex Z → RigidIndex Z) {p : ℕ} (c : Coch F V' (p + 1)) :
    Coch F V p := fun S =>
  sgn (E.e p S) • prism g (p + 1) (val c (rigidFace V S.val)) (E.e p S)

theorem Enum.mem (E : Enum (RigidIndex Z)) (p : ℕ)
    (S : {S : Finset (RigidIndex Z) // S.card = p + 1}) (i : Fin (p + 1)) : E.e p S i ∈ S.val := by
  have h := Finset.mem_image_of_mem (E.e p S) (Finset.mem_univ i)
  rwa [E.image p S] at h

include hg in
theorem hop_cbd {p : ℕ} (c : Coch F V' (p + 1))
    (S : {S : Finset (RigidIndex Z) // S.card = p + 1 + 1}) :
    hop E V g (cbd c) S = sgn (E.e (p + 1) S) •
      prism g (p + 2) (cob (val c (rigidFace V S.val))) (E.e (p + 1) S) := by
  unfold hop
  refine congrArg (sgn (E.e (p + 1) S) • ·) (prism_congr g _ _ _ _ fun v hv => ?_)
  exact val_cbd c _ v (hg.under (E.e (p + 1) S) S.val (E.mem _ S) v hv)

include hg in
theorem self_val {p : ℕ} (c : Coch F V' p) (S : {S : Finset (RigidIndex Z) // S.card = p + 1}) :
    sgn (E.e p S) • val c (rigidFace V S.val) (E.e p S) =
      F.res (rigidFace V' S.val) (rigidFace V S.val)
        (fun _ hx l hl => closure_mono (hg.le l) (hx l hl)) (c S) := by
  have sub : (rigidFace V S.val).1 ⊆ (rigidFace V' S.val).1 :=
    fun _ hx l hl => closure_mono (hg.le l) (hx l hl)
  rw [val_eq c _ _ (E.inj p S) S (E.image p S) sub, smul_smul,
    sgn_mul_self (E.inj p S), one_smul]

include hg in
/-- `δh + hδ = g^* − res` in positive degrees. -/
theorem homotopy_succ {p : ℕ} (c : Coch F V' (p + 1)) :
    cbd (hop E V g c) + hop E V g (cbd c) =
      pullG E V g c - rst (show V' ≤ V from hg.le) c := by
  funext S
  set s := E.e (p + 1) S with hs
  set G := val c (rigidFace V S.val) with hG
  have hinj : Function.Injective s := E.inj _ S
  have himg : Finset.univ.image s = S.val := E.image _ S
  have h1 : cbd (hop E V g c) S = sgn s • cob (prism g (p + 1) G) s := by
    rw [cbd_apply (hop E V g c) S s hinj himg
      (fun j => sgn (s ∘ j.succAbove) • prism g (p + 1) G (s ∘ j.succAbove))]
    · unfold cob
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul]
      refine congrArg (· • prism g (p + 1) G (s ∘ j.succAbove)) ?_
      rw [← himg]
      exact sgn_face s hinj j
    · intro j T hT
      have hE : E.e p T = s ∘ j.succAbove := E.face p S j T hT
      have hsub : T.val ⊆ S.val := hT ▸ Finset.erase_subset _ _
      unfold hop
      rw [map_zsmul, hE]
      refine congrArg (sgn (s ∘ j.succAbove) • ·) ?_
      let φ : F.obj (rigidFace V T.val) →+ F.obj (rigidFace V S.val) :=
        (F.res (rigidFace V T.val) (rigidFace V S.val)
          (rigidCompactFace_antitone V hsub)).hom.toAddMonoidHom
      refine (prism_map g φ _ _ _).trans (prism_congr g _ _ _ _ fun v hv => ?_)
      refine val_res c _ _ _ v (hg.under (s ∘ j.succAbove) T.val (fun i => ?_) v hv)
      rw [← hE]
      exact E.mem p T i
  have h2 := hop_cbd E hg c S
  rw [← hs] at h2
  have h3 := prism_identity g (p + 1) G s
  have h4 := self_val E hg c S
  rw [← hs, ← hG] at h4
  change cbd (hop E V g c) S + hop E V g (cbd c) S =
    sgn s • G (g ∘ s) - F.res (rigidFace V' S.val) (rigidFace V S.val)
      (fun _ hx l hl => closure_mono (hg.le l) (hx l hl)) (c S)
  rw [h1, h2, ← smul_add, h3, smul_sub, h4]

include hg in
/-- `hδ = g^* − res` in degree zero. -/
theorem homotopy_zero (c : Coch F V' 0) :
    hop E V g (cbd c) = pullG E V g c - rst (show V' ≤ V from hg.le) c := by
  funext S
  set s := E.e 0 S with hs
  set G := val c (rigidFace V S.val) with hG
  have h2 : hop E V g (cbd c) S = sgn s • prism g 1 (cob G) s := by
    unfold hop
    refine congrArg (sgn s • ·) (prism_congr g _ _ _ _ fun v hv => ?_)
    exact val_cbd c _ v (hg.under s S.val (E.mem _ S) v hv)
  have h3 := prism_identity g 0 G s
  have h0 : cob (prism g 0 G) s = 0 := by simp [cob, prism]
  rw [h0] at h3
  replace h3 : prism g 1 (cob G) s = G (g ∘ s) - G s := (zero_add _).symm.trans h3
  have h4 := self_val E hg c S
  rw [← hs, ← hG] at h4
  change hop E V g (cbd c) S =
    sgn s • G (g ∘ s) - F.res (rigidFace V' S.val) (rigidFace V S.val)
      (fun _ hx l hl => closure_mono (hg.le l) (hx l hl)) (c S)
  rw [h2, h3, smul_sub, h4]

section Push
variable {F' : HA.CompactModule R Z} (u : F.Hom F')

def push {p : ℕ} (c : Coch F V p) : Coch F' V p := fun S =>
  u.app (op (rigidFace V S.val)) (c S)

theorem res_push (K L : KSet Z) (h : L.1 ⊆ K.1) (y : F.obj K) :
    F'.res K L h (u.app (op K) y) = u.app (op L) (F.res K L h y) :=
  (ConcreteCategory.congr_hom (u.naturality (homOfLE (show L ≤ K from h)).op) y).symm

theorem val_push {p : ℕ} (c : Coch F V p) (K : KSet Z) (t : Fin (p + 1) → RigidIndex Z) :
    val (push u c) K t = u.app (op K) (val c K t) := by
  unfold val
  split_ifs with h
  · rw [map_zsmul]
    exact congrArg (sgn t • ·) (res_push u _ _ _ _)
  · rw [map_zero]

include u in
theorem cbd_push {p : ℕ} (c : Coch F V p) : cbd (push u c) = push u (cbd c) := by
  funext S
  change _ = u.app (op (rigidFace V S.val)) (cbd c S)
  unfold cbd
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul]
  exact congrArg (_ • ·) (res_push u _ _ _ _)

theorem hop_push {p : ℕ} (c : Coch F V' (p + 1)) :
    hop E V g (push u c) = push u (hop E V g c) := by
  funext S
  change _ = u.app (op (rigidFace V S.val)) (hop E V g c S)
  unfold hop
  rw [map_zsmul]
  refine congrArg (_ • ·) ?_
  let φ : F.obj (rigidFace V S.val) →+ F'.obj (rigidFace V S.val) :=
    (u.app (op (rigidFace V S.val))).hom.toAddMonoidHom
  refine Eq.trans ?_ (prism_map g φ _ _ _).symm
  exact prism_congr g _ _ _ _ fun v _ => val_push u c _ v

end Push

end Cochains

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

end

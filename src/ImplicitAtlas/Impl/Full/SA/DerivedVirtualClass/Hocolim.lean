import Mathlib
import ImplicitAtlas.Specs.BarHorizontal

/-!
# The homotopy colimit over non-strict chains (Pardon, (A.9.16))

For a direct system `D : I ⥤ CochainComplex (ModuleCat R) ℤ` over a preorder, the cochains of
degree `m` are the direct sum, over `q` and over the chains `σ : Fin (q+1) →o I`, of
`D(σ 0)^{m+q}`.  The differential is the internal one twisted by `(-1)^q` plus the alternating
sum of the faces of the chain.  The augmentation to a cocone kills the columns `q > 0`.
-/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.SA.Hocolim

open Classical

variable {R : Type} [CommRing R] {I : Type} [Preorder I]
  (D : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

/-- The `j`-th face of a chain. -/
def chainFace {q : ℕ} (σ : Fin (q + 2) →o I) (j : Fin (q + 2)) : Fin (q + 1) →o I :=
  ⟨fun k => σ (j.succAbove k), σ.monotone.comp (Fin.strictMono_succAbove j).monotone⟩

theorem le_chainFace_zero {q : ℕ} (σ : Fin (q + 2) →o I) (j : Fin (q + 2)) :
    σ 0 ≤ chainFace σ j 0 := σ.monotone (Fin.zero_le _)

/-- The chains of length `q` with a cochain of internal degree `n` at their first term. -/
abbrev Column (q : ℕ) (n : ℤ) : Type := ⨁ σ : Fin (q + 1) →o I, ↥((D.obj (σ 0)).X n)

def inj (q : ℕ) (n : ℤ) (σ : Fin (q + 1) →o I) : ↥((D.obj (σ 0)).X n) →ₗ[R] Column D q n :=
  DirectSum.lof R _ (fun τ : Fin (q + 1) →o I => ↥((D.obj (τ 0)).X n)) σ

theorem column_ext {q : ℕ} {n : ℤ} {M : Type} [AddCommGroup M] [Module R M]
    {f g : Column D q n →ₗ[R] M} (h : ∀ σ x, f (inj D q n σ x) = g (inj D q n σ x)) : f = g :=
  DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => h σ x

/-- The internal differential, with the sign `(-1)^q`. -/
def internal (q : ℕ) (a b : ℤ) : Column D q a →ₗ[R] Column D q b :=
  DirectSum.toModule R _ _ fun σ => ((-1 : R) ^ q) • (inj D q b σ ∘ₗ ((D.obj (σ 0)).d a b).hom)

theorem internal_inj (q : ℕ) (a b : ℤ) (σ : Fin (q + 1) →o I) (x : (D.obj (σ 0)).X a) :
    internal D q a b (inj D q a σ x) =
      ((-1 : R) ^ q) • inj D q b σ ((D.obj (σ 0)).d a b x) := by
  unfold internal inj
  rw [DirectSum.toModule_lof]
  rfl

/-- The alternating sum of the faces of the chain. -/
def face (q : ℕ) (a : ℤ) : Column D (q + 1) a →ₗ[R] Column D q a :=
  DirectSum.toModule R _ _ fun σ => ∑ j : Fin (q + 2), ((-1 : R) ^ j.val) •
    (inj D q a (chainFace σ j) ∘ₗ ((D.map (homOfLE (le_chainFace_zero σ j))).f a).hom)

theorem face_inj (q : ℕ) (a : ℤ) (σ : Fin (q + 2) →o I) (x : (D.obj (σ 0)).X a) :
    face D q a (inj D (q + 1) a σ x) = ∑ j : Fin (q + 2), ((-1 : R) ^ j.val) •
      inj D q a (chainFace σ j) ((D.map (homOfLE (le_chainFace_zero σ j))).f a x) := by
  unfold face inj
  rw [DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

theorem internal_sq (q : ℕ) (a b c : ℤ) (x : Column D q a) :
    internal D q b c (internal D q a b x) = 0 := by
  have h : internal D q b c ∘ₗ internal D q a b = 0 := by
    refine column_ext D fun σ y => ?_
    rw [LinearMap.comp_apply, internal_inj, map_smul, internal_inj, LinearMap.zero_apply,
      ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    simp
  exact LinearMap.congr_fun h x

theorem face_internal (q : ℕ) (a b : ℤ) (x : Column D (q + 1) a) :
    face D q b (internal D (q + 1) a b x) = -internal D q a b (face D q a x) := by
  have h : face D q b ∘ₗ internal D (q + 1) a b = -(internal D q a b ∘ₗ face D q a) := by
    refine column_ext D fun σ y => ?_
    rw [LinearMap.comp_apply, internal_inj, map_smul, face_inj, LinearMap.neg_apply,
      LinearMap.comp_apply, face_inj, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : (D.map (homOfLE (le_chainFace_zero σ j))).f b ((D.obj (σ 0)).d a b y) =
        (D.obj (chainFace σ j 0)).d a b ((D.map (homOfLE (le_chainFace_zero σ j))).f a y) := by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm]
    rw [map_smul, internal_inj, hc, smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  exact LinearMap.congr_fun h x

/-- A summand of the double face, depending only on the resulting chain. -/
def faceTerm {p q : ℕ} (a : ℤ) (σ : Fin (p + 1) →o I) (τ : Fin (q + 1) →o I) (h : σ 0 ≤ τ 0)
    (x : (D.obj (σ 0)).X a) : Column D q a :=
  inj D q a τ ((D.map (homOfLE h)).f a x)

theorem faceTerm_congr {p q : ℕ} (a : ℤ) (σ : Fin (p + 1) →o I) {τ τ' : Fin (q + 1) →o I}
    (e : τ = τ') (h : σ 0 ≤ τ 0) (h' : σ 0 ≤ τ' 0) (x : (D.obj (σ 0)).X a) :
    faceTerm D a σ τ h x = faceTerm D a σ τ' h' x := by
  subst e
  rfl

theorem face_face (q : ℕ) (a : ℤ) (x : Column D (q + 2) a) :
    face D q a (face D (q + 1) a x) = 0 := by
  have h : face D q a ∘ₗ face D (q + 1) a = 0 := by
    refine column_ext D fun σ y => ?_
    let T : Fin (q + 3) × Fin (q + 2) → Column D q a := fun u =>
      ((-1 : R) ^ u.1.val * (-1 : R) ^ u.2.val) •
        faceTerm D a σ (chainFace (chainFace σ u.1) u.2)
          ((le_chainFace_zero σ u.1).trans (le_chainFace_zero _ u.2)) y
    have hT : face D q a (face D (q + 1) a (inj D (q + 2) a σ y)) = ∑ u, T u := by
      rw [face_inj, map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, face_inj, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hm : (D.map (homOfLE (le_chainFace_zero (chainFace σ j) k))).f a
            ((D.map (homOfLE (le_chainFace_zero σ j))).f a y) =
          (D.map (homOfLE ((le_chainFace_zero σ j).trans
            (le_chainFace_zero (chainFace σ j) k)))).f a y := by
        rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← D.map_comp, homOfLE_comp]
      dsimp only [T, faceTerm]
      rw [hm, smul_smul]
    have cancel : ∀ (j : Fin (q + 3)) (k : Fin (q + 2)) (j' : Fin (q + 3)) (k' : Fin (q + 2)),
        k.val < j.val → j'.val = k.val → k'.val + 1 = j.val → T (j, k) + T (j', k') = 0 := by
      intro j k j' k' h1 h2 h3
      have e : chainFace (chainFace σ j) k = chainFace (chainFace σ j') k' := by
        refine DFunLike.ext _ _ fun m => ?_
        show σ (j.succAbove (k.succAbove m)) = σ (j'.succAbove (k'.succAbove m))
        rw [fin_succAbove_succAbove_of_lt j k j' k' m h1 h2 h3]
      have hs : (-1 : R) ^ j.val * (-1 : R) ^ k.val +
          (-1 : R) ^ j'.val * (-1 : R) ^ k'.val = 0 := by
        rw [h2, ← h3, pow_succ]
        ring
      dsimp only [T]
      rw [faceTerm_congr D a σ e _ ((le_chainFace_zero σ j').trans (le_chainFace_zero _ k')),
        ← add_smul, hs, zero_smul]
    rw [LinearMap.comp_apply, hT, LinearMap.zero_apply]
    refine Finset.sum_involution (fun u _ => barPairInv q u) ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ _
      by_cases hjk : k.val < j.val
      · have e1 := barPairInv_fst_of_lt q (a := (j, k)) hjk
        have e2 := barPairInv_snd_of_lt q (a := (j, k)) hjk
        exact cancel j k (barPairInv q (j, k)).1 (barPairInv q (j, k)).2 hjk e1
          (by simp only at e2; omega)
      · have e1 := barPairInv_fst_of_ge q (a := (j, k)) hjk
        have e2 := barPairInv_snd_of_ge q (a := (j, k)) hjk
        rw [add_comm]
        exact cancel (barPairInv q (j, k)).1 (barPairInv q (j, k)).2 j k
          (by simp only at e1 e2 hjk ⊢; omega) (by simp only at e2 ⊢; omega)
          (by simp only at e1 ⊢; omega)
    · intro u _ _
      exact barPairInv_ne q u
    · intro u _
      exact Finset.mem_univ _
    · intro u _
      exact barPairInv_barPairInv q u
  exact LinearMap.congr_fun h x

/-- Transport of the internal degree along an equality. -/
def shift (q : ℕ) {a b : ℤ} (e : a = b) : Column D q a →ₗ[R] Column D q b := by
  subst e
  exact LinearMap.id

theorem internal_shift (q : ℕ) {a a' b b' : ℤ} (e : a = a') (e' : b = b') (x : Column D q a) :
    internal D q a' b' (shift D q e x) = shift D q e' (internal D q a b x) := by
  subst e e'
  rfl

theorem face_shift (q : ℕ) {a b : ℤ} (e : a = b) (x : Column D (q + 1) a) :
    face D q b (shift D (q + 1) e x) = shift D q e (face D q a x) := by
  subst e
  rfl

theorem shift_shift (q : ℕ) {a b c : ℤ} (e : a = b) (e' : b = c) (x : Column D q a) :
    shift D q e' (shift D q e x) = shift D q (e.trans e') x := by
  subst e e'
  rfl

/-- The cochains of degree `m`. -/
abbrev Cochains (m : ℤ) : Type := ⨁ q : ℕ, Column D q (m + (q : ℤ))

def tinj (m : ℤ) (q : ℕ) : Column D q (m + (q : ℤ)) →ₗ[R] Cochains D m :=
  DirectSum.lof R ℕ (fun q : ℕ => Column D q (m + (q : ℤ))) q

theorem face_degree (m : ℤ) (q : ℕ) : m + ((q + 1 : ℕ) : ℤ) = m + 1 + (q : ℤ) := by
  push_cast
  ring

def dOn (m : ℤ) : (q : ℕ) → Column D q (m + (q : ℤ)) →ₗ[R] Cochains D (m + 1)
  | 0 => tinj D (m + 1) 0 ∘ₗ internal D 0 _ _
  | q + 1 => tinj D (m + 1) (q + 1) ∘ₗ internal D (q + 1) _ _ +
      tinj D (m + 1) q ∘ₗ shift D q (face_degree m q) ∘ₗ face D q _

/-- The differential of (A.9.16). -/
def hoD (m : ℤ) : Cochains D m →ₗ[R] Cochains D (m + 1) :=
  DirectSum.toModule R ℕ _ (dOn D m)

theorem hoD_tinj (m : ℤ) (q : ℕ) (x : Column D q (m + (q : ℤ))) :
    hoD D m (tinj D m q x) = dOn D m q x := by
  unfold hoD tinj
  rw [DirectSum.toModule_lof]

theorem dOn_zero (m : ℤ) (x : Column D 0 (m + ((0 : ℕ) : ℤ))) :
    dOn D m 0 x = tinj D (m + 1) 0 (internal D 0 _ _ x) := rfl

theorem dOn_succ (m : ℤ) (q : ℕ) (x : Column D (q + 1) (m + ((q + 1 : ℕ) : ℤ))) :
    dOn D m (q + 1) x = tinj D (m + 1) (q + 1) (internal D (q + 1) _ _ x) +
      tinj D (m + 1) q (shift D q (face_degree m q) (face D q _ x)) := rfl

theorem hoD_sq (m : ℤ) (x : Cochains D m) : hoD D (m + 1) (hoD D m x) = 0 := by
  have h : hoD D (m + 1) ∘ₗ hoD D m = 0 := by
    refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
    change hoD D (m + 1) (hoD D m (tinj D m q y)) = 0
    rw [hoD_tinj]
    match q, y with
    | 0, y => rw [dOn_zero, hoD_tinj, dOn_zero, internal_sq, map_zero]
    | 1, y =>
      rw [dOn_succ, map_add, hoD_tinj, hoD_tinj, dOn_succ, dOn_zero, internal_sq, map_zero,
        zero_add, ← map_add, face_internal, map_neg,
        internal_shift D 0 (face_degree m 0) (face_degree (m + 1) 0), neg_add_cancel, map_zero]
    | q + 2, y =>
      rw [dOn_succ, map_add, hoD_tinj, hoD_tinj, dOn_succ, dOn_succ, internal_sq, map_zero,
        zero_add, face_shift, face_face, map_zero, map_zero, map_zero, add_zero, ← map_add,
        face_internal, map_neg,
        internal_shift D (q + 1) (face_degree m (q + 1)) (face_degree (m + 1) (q + 1)),
        neg_add_cancel, map_zero]
  exact LinearMap.congr_fun h x

/-- The complex (A.9.16) of a direct system. -/
def hocolim : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun m => ModuleCat.of R (Cochains D m))
    (fun m => ModuleCat.ofHom (hoD D m))
    (fun m => ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        LinearMap.comp_apply, LinearMap.zero_apply]
      exact hoD_sq D m x))

theorem hocolim_d (m : ℤ) : (hocolim D).d m (m + 1) = ModuleCat.ofHom (hoD D m) :=
  CochainComplex.of_d _ _ _ m

/-! ### The augmentation to a cocone -/

section Augment
variable (c : Cocone D)

/-- The values of the chains of length zero in the vertex of the cocone. -/
def augZero (a b : ℤ) (e : a = b) : Column D 0 a →ₗ[R] c.pt.X b := by
  subst e
  exact DirectSum.toModule R _ _ fun σ => ((c.ι.app (σ 0)).f a).hom

theorem augZero_inj (a : ℤ) (σ : Fin (0 + 1) →o I) (x : (D.obj (σ 0)).X a) :
    augZero D c a a rfl (inj D 0 a σ x) = (c.ι.app (σ 0)).f a x := by
  unfold augZero inj
  rw [DirectSum.toModule_lof]
  rfl

theorem augZero_internal (a a' b b' : ℤ) (ea : a = a') (eb : b = b') (x : Column D 0 a) :
    augZero D c b b' eb (internal D 0 a b x) = c.pt.d a' b' (augZero D c a a' ea x) := by
  subst ea eb
  have h : augZero D c b b rfl ∘ₗ internal D 0 a b = (c.pt.d a b).hom ∘ₗ augZero D c a a rfl := by
    refine column_ext D fun σ y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, internal_inj, pow_zero, one_smul,
      augZero_inj, augZero_inj]
    exact congrArg (fun f : (D.obj (σ 0)).X a ⟶ c.pt.X b => f y) ((c.ι.app (σ 0)).comm a b).symm
  exact LinearMap.congr_fun h x

theorem augZero_face (a b : ℤ) (e : a = b) (x : Column D 1 a) :
    augZero D c a b e (face D 0 a x) = 0 := by
  subst e
  have h : augZero D c a a rfl ∘ₗ face D 0 a = 0 := by
    refine column_ext D fun σ y => ?_
    have value : ∀ j : Fin (0 + 2), augZero D c a a rfl (inj D 0 a (chainFace σ j)
        ((D.map (homOfLE (le_chainFace_zero σ j))).f a y)) = (c.ι.app (σ 0)).f a y := by
      intro j
      rw [augZero_inj, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
      exact congrArg (fun f : D.obj (σ 0) ⟶ c.pt => f.f a y)
        (c.w (homOfLE (le_chainFace_zero σ j)))
    rw [LinearMap.comp_apply, face_inj, map_sum, LinearMap.zero_apply]
    simp only [map_smul, value]
    rw [Fin.sum_univ_two]
    simp
  exact LinearMap.congr_fun h x

def augOn (m : ℤ) : (q : ℕ) → Column D q (m + (q : ℤ)) →ₗ[R] c.pt.X m
  | 0 => augZero D c _ m (by simp)
  | _ + 1 => 0

def augLinear (m : ℤ) : Cochains D m →ₗ[R] c.pt.X m := DirectSum.toModule R ℕ _ (augOn D c m)

theorem augLinear_tinj (m : ℤ) (q : ℕ) (x : Column D q (m + (q : ℤ))) :
    augLinear D c m (tinj D m q x) = augOn D c m q x := by
  unfold augLinear tinj
  rw [DirectSum.toModule_lof]

/-- The augmentation from (A.9.16) to the vertex of any cocone, in particular to the colimit. -/
def aug : hocolim D ⟶ c.pt where
  f m := ModuleCat.ofHom (augLinear D c m)
  comm' := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [hocolim_d]
    apply ModuleCat.hom_ext
    change (c.pt.d i (i + 1)).hom ∘ₗ augLinear D c i = augLinear D c (i + 1) ∘ₗ hoD D i
    refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
    change c.pt.d i (i + 1) (augLinear D c i (tinj D i q y)) =
      augLinear D c (i + 1) (hoD D i (tinj D i q y))
    rw [augLinear_tinj, hoD_tinj]
    match q, y with
    | 0, y =>
      rw [dOn_zero, augLinear_tinj]
      exact (augZero_internal D c _ i _ (i + 1) (by simp) (by simp) y).symm
    | 1, y =>
      rw [dOn_succ, map_add, augLinear_tinj, augLinear_tinj]
      change c.pt.d i (i + 1) 0 = 0 + augZero D c _ (i + 1) _ (shift D 0 _ (face D 0 _ y))
      rw [map_zero, zero_add]
      have h : ∀ (a b : ℤ) (e : a = b) (f : b = i + 1) (z : Column D 0 a),
          augZero D c b (i + 1) f (shift D 0 e z) = augZero D c a (i + 1) (e.trans f) z := by
        intro a b e f z
        subst e
        rfl
      rw [h, augZero_face]
    | q + 2, y =>
      rw [dOn_succ, map_add, augLinear_tinj, augLinear_tinj]
      change c.pt.d i (i + 1) 0 = 0 + 0
      rw [map_zero, add_zero]

theorem aug_tinj (m : ℤ) (q : ℕ) (x : Column D q (m + (q : ℤ))) :
    (aug D c).f m (tinj D m q x) = augOn D c m q x := augLinear_tinj D c m q x

end Augment

/-! ### Functoriality in the index order and the system -/

section Map
variable {D} {J : Type} [Preorder J] {E : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
  (u : I →o J) (α : D ⟶ u.monotone.functor ⋙ E)

def mapColumn (q : ℕ) (n : ℤ) : Column D q n →ₗ[R] Column E q n :=
  DirectSum.toModule R _ _ fun σ => inj E q n (u.comp σ) ∘ₗ ((α.app (σ 0)).f n).hom

theorem mapColumn_inj (q : ℕ) (n : ℤ) (σ : Fin (q + 1) →o I) (x : (D.obj (σ 0)).X n) :
    mapColumn u α q n (inj D q n σ x) = inj E q n (u.comp σ) ((α.app (σ 0)).f n x) := by
  unfold mapColumn inj
  rw [DirectSum.toModule_lof]
  rfl

theorem mapColumn_internal (q : ℕ) (a b : ℤ) (x : Column D q a) :
    mapColumn u α q b (internal D q a b x) = internal E q a b (mapColumn u α q a x) := by
  have h : mapColumn u α q b ∘ₗ internal D q a b = internal E q a b ∘ₗ mapColumn u α q a := by
    refine column_ext D fun σ y => ?_
    have hc : (α.app (σ 0)).f b ((D.obj (σ 0)).d a b y) =
        (E.obj (u (σ 0))).d a b ((α.app (σ 0)).f a y) := by
      change _ = ((u.monotone.functor ⋙ E).obj (σ 0)).d a b ((α.app (σ 0)).f a y)
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, internal_inj, map_smul, mapColumn_inj,
      mapColumn_inj, internal_inj, hc]
    rfl
  exact LinearMap.congr_fun h x

theorem mapColumn_face (q : ℕ) (a : ℤ) (x : Column D (q + 1) a) :
    mapColumn u α q a (face D q a x) = face E q a (mapColumn u α (q + 1) a x) := by
  have h : mapColumn u α q a ∘ₗ face D q a = face E q a ∘ₗ mapColumn u α (q + 1) a := by
    refine column_ext D fun σ y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, face_inj, mapColumn_inj, face_inj, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, mapColumn_inj]
    have hn : (α.app (chainFace σ j 0)).f a
          ((D.map (homOfLE (le_chainFace_zero σ j))).f a y) =
        (E.map (homOfLE (u.monotone (le_chainFace_zero σ j)))).f a ((α.app (σ 0)).f a y) := by
      exact congrArg (fun f : D.obj (σ 0) ⟶ (u.monotone.functor ⋙ E).obj (chainFace σ j 0) =>
        f.f a y) (α.naturality (homOfLE (le_chainFace_zero σ j)))
    rw [hn]
    rfl
  exact LinearMap.congr_fun h x

theorem mapColumn_shift (q : ℕ) {a b : ℤ} (e : a = b) (x : Column D q a) :
    mapColumn u α q b (shift D q e x) = shift E q e (mapColumn u α q a x) := by
  subst e
  rfl

def mapLinear (m : ℤ) : Cochains D m →ₗ[R] Cochains E m :=
  DirectSum.toModule R ℕ _ fun q => tinj E m q ∘ₗ mapColumn u α q _

theorem mapLinear_tinj (m : ℤ) (q : ℕ) (x : Column D q (m + (q : ℤ))) :
    mapLinear u α m (tinj D m q x) = tinj E m q (mapColumn u α q _ x) := by
  unfold mapLinear
  conv_lhs => unfold tinj
  rw [DirectSum.toModule_lof]
  rfl

/-- A map of direct systems along a monotone map of index preorders. -/
def map : hocolim D ⟶ hocolim E where
  f m := ModuleCat.ofHom (mapLinear u α m)
  comm' := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [hocolim_d, hocolim_d]
    apply ModuleCat.hom_ext
    change hoD E i ∘ₗ mapLinear u α i = mapLinear u α (i + 1) ∘ₗ hoD D i
    refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
    change hoD E i (mapLinear u α i (tinj D i q y)) =
      mapLinear u α (i + 1) (hoD D i (tinj D i q y))
    rw [mapLinear_tinj, hoD_tinj, hoD_tinj]
    match q, y with
    | 0, y => rw [dOn_zero, dOn_zero, mapLinear_tinj, mapColumn_internal]
    | q + 1, y =>
      rw [dOn_succ, dOn_succ, map_add, mapLinear_tinj, mapLinear_tinj, mapColumn_internal,
        mapColumn_shift, mapColumn_face]

end Map

end ImplicitAtlas.Full.SA.Hocolim
end

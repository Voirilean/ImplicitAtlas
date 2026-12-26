import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Coefficients
import ImplicitAtlas.Impl.Full.DR.CompactDual.Alpha
import ImplicitAtlas.Impl.Full.DR.CompactDual.RelativeDuality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic

/-!
# Thickened Čech cochains: coefficient changes, refinements and homotopies
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

open ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Maps of total complexes, component by component -/

section Total
variable {R : Type} [CommRing R]

theorem directSum_lift {M N : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    [∀ p, AddCommGroup (N p)] [∀ p, Module R (N p)]
    (F : (⨁ p, M p) →ₗ[R] (⨁ p, N p)) (f : ∀ p, M p →ₗ[R] N p)
    (hF : ∀ x p, F x p = f p (x p)) (z : ⨁ p, N p) (hz : ∀ p, ∃ m, f p m = z p) :
    ∃ x, F x = z := by
  classical
  choose m hm using hz
  refine ⟨DFinsupp.mk z.support (fun p => m p.1), DFinsupp.ext fun q => ?_⟩
  rw [hF, DFinsupp.mk_apply]
  by_cases h : q ∈ z.support
  · rw [dif_pos h, hm]
  · rw [dif_neg h, map_zero]
    exact (DFinsupp.not_mem_support_iff.mp h).symm

variable {I J : Type} [LinearOrder I] [LinearOrder J]

theorem totalMap_apply {A B : FaceSystem R I} (u : FaceSystem.Hom A B) (q : ℤ)
    (x : A.Cochains q) (p : ℕ) :
    u.totalMap q x p = u.column p (q - (p : ℤ)) (x p) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp only [map_zero, DirectSum.zero_apply]
  | H_basic i c =>
    rw [← DirectSum.lof_eq_of R, u.totalMap_lof]
    by_cases h : i = p
    · subst h
      simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | H_plus y z hy hz => simp only [map_add, DirectSum.add_apply, hy, hz]

theorem pullbackMap_apply {g : I → J} {A : FaceSystem R I} {B : FaceSystem R J}
    (D : PullDatum g A B) (q : ℤ) (x : B.Cochains q) (p : ℕ) :
    D.pullbackMap q x p = D.column p (q - (p : ℤ)) (x p) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp only [map_zero, DirectSum.zero_apply]
  | H_basic i c =>
    rw [← DirectSum.lof_eq_of R, D.pullbackMap_lof]
    by_cases h : i = p
    · subst h
      simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | H_plus y z hy hz => simp only [map_add, DirectSum.add_apply, hy, hz]

end Total

section Face
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {I J : Type} [LinearOrder I]
  [LinearOrder J] {F G H : HA.KComplex R X}
  (φ : Finset I → KSet X) (hφ : ∀ S T : Finset I, S ⊆ T → (φ T).1 ⊆ (φ S).1)

theorem faceT_apply (u : HA.KArrow F G) (q : ℤ) (x : (faceSys F φ hφ).Cochains q) (p : ℕ)
    (T : {T : Finset I // T.card = p + 1}) :
    ((faceMap u φ hφ).totalMap q x p) T = (u.app (φ T.val)).f (q - (p : ℤ)) (x p T) := by
  rw [totalMap_apply]
  rfl

theorem faceT_injective (u : HA.KArrow F G)
    (hu : ∀ (K : KSet X) (i : ℤ), Function.Injective ((u.app K).f i)) (q : ℤ) :
    Function.Injective ((faceMap u φ hφ).totalMap q) := by
  intro x y e
  refine DFinsupp.ext fun p => funext fun T => hu (φ T.val) (q - (p : ℤ)) ?_
  rw [← faceT_apply φ hφ u q x p T, ← faceT_apply φ hφ u q y p T, e]

theorem faceT_mem (u : HA.KArrow F G) (q : ℤ) (y : (faceSys G φ hφ).Cochains q)
    (h : ∀ (p : ℕ) (T : {T : Finset I // T.card = p + 1}),
      ∃ a : (F.obj (φ T.val)).X (q - (p : ℤ)), (u.app (φ T.val)).f (q - (p : ℤ)) a = y p T) :
    ∃ x : (faceSys F φ hφ).Cochains q, (faceMap u φ hφ).totalMap q x = y := by
  refine directSum_lift (R := R) ((faceMap u φ hφ).totalMap q)
    (fun p => (faceMap u φ hφ).column p (q - (p : ℤ))) (totalMap_apply _ _) y (fun p => ?_)
  choose a ha using h p
  exact ⟨a, funext ha⟩

theorem faceT_exact (u : HA.KArrow F G) (v : HA.KArrow G H)
    (h : ∀ (K : KSet X) (i : ℤ) (y : (G.obj K).X i), (v.app K).f i y = 0 →
      ∃ x, (u.app K).f i x = y)
    (q : ℤ) (y : (faceSys G φ hφ).Cochains q) (hy : (faceMap v φ hφ).totalMap q y = 0) :
    ∃ x : (faceSys F φ hφ).Cochains q, (faceMap u φ hφ).totalMap q x = y := by
  refine faceT_mem φ hφ u q y (fun p T => h _ _ _ ?_)
  rw [← faceT_apply φ hφ v q y p T, hy]
  rfl

theorem faceT_zero (u : HA.KArrow F G) (v : HA.KArrow G H)
    (h : ∀ (K : KSet X) (i : ℤ) (x : (F.obj K).X i), (v.app K).f i ((u.app K).f i x) = 0)
    (q : ℤ) (x : (faceSys F φ hφ).Cochains q) :
    (faceMap v φ hφ).totalMap q ((faceMap u φ hφ).totalMap q x) = 0 := by
  refine DFinsupp.ext fun p => funext fun T => ?_
  rw [faceT_apply φ hφ v, faceT_apply φ hφ u]
  exact h _ _ _

variable (G)

/-- Restriction of face cochains along a map of labels. -/
abbrev pb (χ : Finset J → KSet X) (hχ : ∀ S T : Finset J, S ⊆ T → (χ T).1 ⊆ (χ S).1)
    (g : I → J) (h : ∀ S : Finset I, (φ S).1 ⊆ (χ (S.image g)).1) :
    (faceSys G χ hχ).total ⟶ (faceSys G φ hφ).total :=
  (faceDatum G χ hχ φ hφ g h).pullback

theorem pb_congr (χ : Finset J → KSet X) (hχ : ∀ S T : Finset J, S ⊆ T → (χ T).1 ⊆ (χ S).1)
    {g g' : I → J} (e : g = g') (h : ∀ S : Finset I, (φ S).1 ⊆ (χ (S.image g)).1)
    (h' : ∀ S : Finset I, (φ S).1 ⊆ (χ (S.image g')).1) :
    pb G φ hφ χ hχ g h = pb G φ hφ χ hχ g' h' := by
  subst e
  rfl

end Face

/-! ## The colimit over thickenings -/

section Thick
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
  {F G H : HA.KComplex R X}

theorem tc_rep (G : HA.KComplex R X) (n : ℤ) (z : (thickColim G).X n) :
    ∃ (a : SA.Thickening X) (y : (thickCech G a).X n), (thickIn G a).f n y = z :=
  DR.CompactDual.Alpha.colim_rep (thickFunctor G) n z

theorem tc_zero (G : HA.KComplex R X) (n : ℤ) (a : SA.Thickening X) (y : (thickCech G a).X n)
    (h : (thickIn G a).f n y = 0) :
    ∃ b, ∃ hab : a ≤ b, (thickStep G hab).f n y = 0 := by
  obtain ⟨b, f, e⟩ := DR.CompactDual.Alpha.colim_zero (thickFunctor G) n a y h
  exact ⟨b, leOfHom f, e⟩

theorem tc_cycle (G : HA.KComplex R X) (n : ℤ) (z : (thickColim G).X n)
    (hz : (thickColim G).d n (n + 1) z = 0) :
    ∃ (a : SA.Thickening X) (y : (thickCech G a).X n),
      (thickIn G a).f n y = z ∧ (thickCech G a).d n (n + 1) y = 0 :=
  DR.CompactDual.Alpha.colim_cycle (thickFunctor G) n z hz

theorem tc_step (G : HA.KComplex R X) {a b : SA.Thickening X} (h : a ≤ b) (n : ℤ)
    (y : (thickCech G a).X n) :
    (thickIn G b).f n ((thickStep G h).f n y) = (thickIn G a).f n y :=
  congrArg (fun f : thickCech G a ⟶ thickColim G => f.f n y)
    (colimit.w (thickFunctor G) (homOfLE h))

/-- A change of coefficients on thickened cochains. -/
def tMap (u : HA.KArrow F G) : thickColim F ⟶ thickColim G :=
  colimMap
    { app := fun a => (faceMap u (thickFace a) (thickFace_mono a)).total
      naturality := fun a b _ => (faceMap_datum u _ _ _ _ _ _).symm }

theorem tMap_in (u : HA.KArrow F G) (a : SA.Thickening X) :
    thickIn F a ≫ tMap u = (faceMap u (thickFace a) (thickFace_mono a)).total ≫ thickIn G a :=
  ι_colimMap _ _

theorem tMap_f (u : HA.KArrow F G) (a : SA.Thickening X) (n : ℤ) (y : (thickCech F a).X n) :
    (tMap u).f n ((thickIn F a).f n y) =
      (thickIn G a).f n ((faceMap u (thickFace a) (thickFace_mono a)).total.f n y) :=
  congrArg (fun f : thickCech F a ⟶ thickColim G => f.f n y) (tMap_in u a)

theorem tMap_step (u : HA.KArrow F G) {a b : SA.Thickening X} (h : a ≤ b) (n : ℤ)
    (y : (thickCech F a).X n) :
    (thickStep G h).f n ((faceMap u (thickFace a) (thickFace_mono a)).total.f n y) =
      (faceMap u (thickFace b) (thickFace_mono b)).total.f n ((thickStep F h).f n y) :=
  congrArg (fun f : thickCech F a ⟶ thickCech G b => f.f n y)
    (faceMap_datum u (thickFace a) (thickFace_mono a) (thickFace b) (thickFace_mono b)
      (PieceLabel.coarse h.choose) (thickFace_coarse h))

theorem tMap_alpha (u : HA.KArrow F G) : tMap u ≫ SA.alpha G = SA.alpha F ≫ kMap u := by
  refine colimit.hom_ext fun a => ?_
  change thickIn F a ≫ tMap u ≫ SA.alpha G = thickIn F a ≫ SA.alpha F ≫ kMap u
  rw [← Category.assoc, tMap_in, Category.assoc, thickIn_alpha, ← Category.assoc (thickIn F a),
    thickIn_alpha]
  unfold alphaAt
  rw [Category.assoc, kCechIn_kMap, ← Category.assoc, ← Category.assoc]
  congr 1
  exact faceMap_datum u _ _ _ _ _ _

theorem tMap_injective (u : HA.KArrow F G)
    (hu : ∀ (K : KSet X) (i : ℤ), Function.Injective ((u.app K).f i)) (n : ℤ) :
    Function.Injective ((tMap u).f n) := by
  intro x y e
  have e' : (tMap u).f n (x - y) = 0 := by rw [map_sub, e, sub_self]
  apply sub_eq_zero.mp
  generalize x - y = z at e' ⊢
  obtain ⟨a, z0, rfl⟩ := tc_rep F n z
  rw [tMap_f] at e'
  obtain ⟨b, hab, h0⟩ := tc_zero _ _ _ _ e'
  rw [tMap_step u hab] at h0
  have h1 : (thickStep F hab).f n z0 = 0 :=
    faceT_injective (thickFace b) (thickFace_mono b) u hu n (h0.trans (map_zero _).symm)
  rw [← tc_step F hab, h1, map_zero]

theorem tMap_exact (u : HA.KArrow F G) (v : HA.KArrow G H)
    (h : ∀ (K : KSet X) (i : ℤ) (y : (G.obj K).X i), (v.app K).f i y = 0 →
      ∃ x, (u.app K).f i x = y)
    (n : ℤ) (y : (thickColim G).X n) (hy : (tMap v).f n y = 0) :
    ∃ x, (tMap u).f n x = y := by
  obtain ⟨a, y0, rfl⟩ := tc_rep G n y
  rw [tMap_f] at hy
  obtain ⟨b, hab, h0⟩ := tc_zero _ _ _ _ hy
  rw [tMap_step v hab] at h0
  obtain ⟨x0, hx0⟩ := faceT_exact (thickFace b) (thickFace_mono b) u v h n _ h0
  refine ⟨(thickIn F b).f n x0, ?_⟩
  rw [tMap_f, ← tc_step G hab]
  exact congrArg _ hx0

theorem tMap_zero (u : HA.KArrow F G) (v : HA.KArrow G H)
    (h : ∀ (K : KSet X) (i : ℤ) (x : (F.obj K).X i), (v.app K).f i ((u.app K).f i x) = 0)
    (n : ℤ) (x : (thickColim F).X n) : (tMap v).f n ((tMap u).f n x) = 0 := by
  obtain ⟨a, x0, rfl⟩ := tc_rep F n x
  rw [tMap_f, tMap_f]
  have e : (faceMap v (thickFace a) (thickFace_mono a)).total.f n
      ((faceMap u (thickFace a) (thickFace_mono a)).total.f n x0) = 0 :=
    faceT_zero (thickFace a) (thickFace_mono a) u v h n x0
  rw [e, map_zero]

end Thick

/-! ## Two maps of labels give homotopic restrictions -/

section Homotopy
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [T2Space X]
  {I J : Type} [LinearOrder I] [LinearOrder J] (G : HA.KComplex R X)
  (φ : Finset I → KSet X) (hφ : ∀ S T : Finset I, S ⊆ T → (φ T).1 ⊆ (φ S).1)
  (φ' : Finset J → KSet X) (hφ' : ∀ S T : Finset J, S ⊆ T → (φ' T).1 ⊆ (φ' S).1)

theorem join_homotopy_aux {Λ : Type} [LinearOrder Λ] (e : Λ ≃ I ⊕ J)
    (hcap : ∀ S T : Finset I, (φ S).1 ∩ (φ T).1 ⊆ (φ (S ∪ T)).1)
    (g1 g2 : J → I) (h1 : ∀ S : Finset J, (φ' S).1 ⊆ (φ (S.image g1)).1)
    (h2 : ∀ S : Finset J, (φ' S).1 ⊆ (φ (S.image g2)).1) (n : ℤ)
    (z : (faceSys G φ hφ).total.X n) (hz : (faceSys G φ hφ).total.d n (n + 1) z = 0) :
    ∃ h : (faceSys G φ' hφ').total.X (n - 1),
      (faceSys G φ' hφ').total.d (n - 1) n h =
        (pb G φ' hφ' φ hφ g1 h1).f n z - (pb G φ' hφ' φ hφ g2 h2).f n z := by
  have key : ∃ (ψ : Finset Λ → KSet X) (hψ : ∀ S T : Finset Λ, S ⊆ T → (ψ T).1 ⊆ (ψ S).1),
      ∃ (j : Λ → I) (ir : J → Λ) (τ : Λ → Λ)
        (hj : ∀ T : Finset Λ, (ψ T).1 ⊆ (φ (T.image j)).1)
        (hτ : ∀ T U : Finset Λ, U ⊆ T ∪ T.image τ → (ψ T).1 ⊆ (ψ U).1)
        (hQ : ∀ S : Finset J, (φ' S).1 ⊆ (ψ (S.image ir)).1),
        j ∘ ir = g1 ∧ (j ∘ τ) ∘ ir = g2 := by
    let il : I → Λ := fun i => e.symm (Sum.inl i)
    let ir : J → Λ := fun w => e.symm (Sum.inr w)
    have hil : Function.Injective il := fun a b h => Sum.inl_injective (e.symm.injective h)
    have hir : Function.Injective ir := fun a b h => Sum.inr_injective (e.symm.injective h)
    have hne : ∀ i w, il i ≠ ir w := fun i w h => Sum.inl_ne_inr (e.symm.injective h)
    have hcases : ∀ s : Λ, (∃ i, s = il i) ∨ ∃ w, s = ir w := fun s => by
      rcases h : e s with i | w
      · exact Or.inl ⟨i, e.injective (by simp only [il, Equiv.apply_symm_apply, h])⟩
      · exact Or.inr ⟨w, e.injective (by simp only [ir, Equiv.apply_symm_apply, h])⟩
    let lS : Finset Λ → Finset I := fun T => T.preimage il hil.injOn
    let rS : Finset Λ → Finset J := fun T => T.preimage ir hir.injOn
    let ψ : Finset Λ → KSet X := fun T =>
      ⟨(φ (lS T)).1 ∩ (φ' (rS T)).1, (φ (lS T)).2.inter_right (φ' (rS T)).2.isClosed⟩
    have hlS : ∀ S T, S ⊆ T → lS S ⊆ lS T := fun S T h i hi => by
      simp only [lS, Finset.mem_preimage] at hi ⊢
      exact h hi
    have hrS : ∀ S T, S ⊆ T → rS S ⊆ rS T := fun S T h i hi => by
      simp only [rS, Finset.mem_preimage] at hi ⊢
      exact h hi
    have hψ : ∀ S T : Finset Λ, S ⊆ T → (ψ T).1 ⊆ (ψ S).1 := fun S T h =>
      Set.inter_subset_inter (hφ _ _ (hlS S T h)) (hφ' _ _ (hrS S T h))
    let j : Λ → I := fun s => Sum.elim id g1 (e s)
    let τ : Λ → Λ := fun s => il (Sum.elim id g2 (e s))
    have hjl : ∀ i, j (il i) = i := fun i => by simp only [j, il, Equiv.apply_symm_apply, Sum.elim_inl, id_eq]
    have hjr : ∀ w, j (ir w) = g1 w := fun w => by simp only [j, ir, Equiv.apply_symm_apply, Sum.elim_inr]
    have hτl : ∀ i, τ (il i) = il i := fun i => by simp only [τ, il, Equiv.apply_symm_apply, Sum.elim_inl, id_eq]
    have hτr : ∀ w, τ (ir w) = il (g2 w) := fun w => by simp only [τ, ir, Equiv.apply_symm_apply, Sum.elim_inr]
    have hj : ∀ T : Finset Λ, (ψ T).1 ⊆ (φ (T.image j)).1 := by
      intro T x hx
      have hx' : x ∈ (φ (lS T ∪ (rS T).image g1)).1 := hcap _ _ ⟨hx.1, h1 _ hx.2⟩
      refine hφ _ _ (fun i hi => ?_) hx'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
      rcases hcases s with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [hjl]
        exact Finset.mem_union_left _ (Finset.mem_preimage.mpr hs)
      · rw [hjr]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem g1 (Finset.mem_preimage.mpr hs))
    have hτ : ∀ T U : Finset Λ, U ⊆ T ∪ T.image τ → (ψ T).1 ⊆ (ψ U).1 := by
      intro T U hU x hx
      have hx2 : x ∈ (φ (lS T ∪ (rS T).image g2)).1 := hcap _ _ ⟨hx.1, h2 _ hx.2⟩
      refine ⟨hφ _ _ (fun i hi => ?_) hx2, hφ' _ _ (fun w hw => ?_) hx.2⟩
      · have hi' : il i ∈ U := Finset.mem_preimage.mp hi
        rcases Finset.mem_union.mp (hU hi') with h | h
        · exact Finset.mem_union_left _ (Finset.mem_preimage.mpr h)
        · obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp h
          rcases hcases s with ⟨a, rfl⟩ | ⟨b, rfl⟩
          · rw [hτl] at hse
            exact Finset.mem_union_left _ (Finset.mem_preimage.mpr (hil hse ▸ hs))
          · rw [hτr] at hse
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_preimage.mpr hs, hil hse⟩)
      · have hw' : ir w ∈ U := Finset.mem_preimage.mp hw
        rcases Finset.mem_union.mp (hU hw') with h | h
        · exact Finset.mem_preimage.mpr h
        · obtain ⟨s, _, hse⟩ := Finset.mem_image.mp h
          exact absurd hse (hne _ _)
    have hQ : ∀ S : Finset J, (φ' S).1 ⊆ (ψ (S.image ir)).1 := by
      intro S x hx
      refine ⟨hφ _ _ (fun i hi => ?_) (h1 S hx), hφ' _ _ (fun w hw => ?_) hx⟩
      · obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp (Finset.mem_preimage.mp hi)
        exact absurd hwe.symm (hne _ _)
      · obtain ⟨w', hw', hwe⟩ := Finset.mem_image.mp (Finset.mem_preimage.mp hw)
        exact hir hwe ▸ hw'
    refine ⟨ψ, hψ, j, ir, τ, hj, hτ, hQ, funext hjr, funext fun w => ?_⟩
    change j (τ (ir w)) = g2 w
    rw [hτr, hjl]
  obtain ⟨ψ, hψ, j, ir, τ, hj, hτ, hQ, e1, e2⟩ := key
  have h1' : ∀ S : Finset J, (φ' S).1 ⊆ (φ (S.image (j ∘ ir))).1 := by rw [e1]; exact h1
  have h2' : ∀ S : Finset J, (φ' S).1 ⊆ (φ (S.image ((j ∘ τ) ∘ ir))).1 := by rw [e2]; exact h2
  have hc : ∀ S : Finset Λ, (ψ S).1 ⊆ (φ (S.image (j ∘ τ))).1 := fun S => by
    rw [← Finset.image_image]
    exact (hτ S _ Finset.subset_union_right).trans (hj _)
  have hPQ : pb G ψ hψ φ hφ j hj ≫ pb G φ' hφ' ψ hψ ir hQ = pb G φ' hφ' φ hφ g1 h1 :=
    (faceDatum_comp G ψ hψ φ' hφ' φ hφ ir j (j ∘ ir) rfl hQ hj h1').trans
      (pb_congr G φ' hφ' φ hφ e1 h1' h1)
  have hPD : pb G ψ hψ φ hφ j hj ≫ (DR.CompactDual.Alpha.Dτ G ψ hψ τ hτ).pullback =
      pb G ψ hψ φ hφ (j ∘ τ) hc :=
    faceDatum_comp G ψ hψ ψ hψ φ hφ τ j (j ∘ τ) rfl _ hj hc
  have hPDQ : (pb G ψ hψ φ hφ j hj ≫ (DR.CompactDual.Alpha.Dτ G ψ hψ τ hτ).pullback) ≫
      pb G φ' hφ' ψ hψ ir hQ = pb G φ' hφ' φ hφ g2 h2 := by
    rw [hPD]
    exact (faceDatum_comp G ψ hψ φ' hφ' φ hφ ir (j ∘ τ) ((j ∘ τ) ∘ ir) rfl hQ hc h2').trans
      (pb_congr G φ' hφ' φ hφ e2 h2' h2)
  have hw : (faceSys G ψ hψ).total.d n (n + 1) ((pb G ψ hψ φ hφ j hj).f n z) = 0 := by
    rw [HA.differential_map_int, hz, map_zero]
  obtain ⟨y, hy⟩ := DR.CompactDual.Alpha.homotopy_cycle G ψ hψ τ hτ n _ hw
  refine ⟨-((pb G φ' hφ' ψ hψ ir hQ).f (n - 1) y), ?_⟩
  rw [map_neg, HA.differential_map_int, hy, map_sub, neg_sub]
  have r1 : (pb G φ' hφ' ψ hψ ir hQ).f n ((pb G ψ hψ φ hφ j hj).f n z) =
      (pb G φ' hφ' φ hφ g1 h1).f n z :=
    congrArg (fun f : (faceSys G φ hφ).total ⟶ (faceSys G φ' hφ').total => f.f n z) hPQ
  have r2 : (pb G φ' hφ' ψ hψ ir hQ).f n ((DR.CompactDual.Alpha.Dτ G ψ hψ τ hτ).pullback.f n
        ((pb G ψ hψ φ hφ j hj).f n z)) = (pb G φ' hφ' φ hφ g2 h2).f n z :=
    congrArg (fun f : (faceSys G φ hφ).total ⟶ (faceSys G φ' hφ').total => f.f n z) hPDQ
  rw [r1, r2]

theorem join_homotopy (hcap : ∀ S T : Finset I, (φ S).1 ∩ (φ T).1 ⊆ (φ (S ∪ T)).1)
    (g1 g2 : J → I) (h1 : ∀ S : Finset J, (φ' S).1 ⊆ (φ (S.image g1)).1)
    (h2 : ∀ S : Finset J, (φ' S).1 ⊆ (φ (S.image g2)).1) (n : ℤ)
    (z : (faceSys G φ hφ).total.X n) (hz : (faceSys G φ hφ).total.d n (n + 1) z = 0) :
    ∃ h : (faceSys G φ' hφ').total.X (n - 1),
      (faceSys G φ' hφ').total.d (n - 1) n h =
        (pb G φ' hφ' φ hφ g1 h1).f n z - (pb G φ' hφ' φ hφ g2 h2).f n z :=
  join_homotopy_aux (Λ := I ⊕ₗ J) G φ hφ φ' hφ' ofLex hcap g1 g2 h1 h2 n z hz

end Homotopy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

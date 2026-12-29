import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof

/-!
# Convex-top diagram vertex quasi-isomorphism for `StepCorner`

For a finite poset `S`, a diagram `D : HA.Diagram R S`, and a convex subset `T ⊆ S` with a
maximum element `J_max ∈ T`, if:
1. `D.obj a b hab` is acyclic whenever `a ∉ T ∨ b ∉ T`, and
2. `D.map hab hce l r` is a quasi-isomorphism whenever `a, b, c, e ∈ T`,
then for every `I ∈ T`, the vertex inclusion `HA.vertexIncl D I : D.obj I I le_rfl ⟶ HA.totalDiagram D`
is a quasi-isomorphism (`HA.isQuasiIso`).
-/

open CategoryTheory CategoryTheory.Limits
open scoped Classical DirectSum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 600000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.DiagQiso

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Impl.Full.XP.HocolimFiltration

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

/-! ### 1. Zero-extended diagram on a convex subset `T ⊆ S` -/

private def zeroComplex (R : Type) [CommRing R] : ComplexOf R where
  X _ := ModuleCat.of R PUnit
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := rfl

private lemma zeroComplex_X_eq_zero (q : ℤ) (x : (zeroComplex R).X q) : x = 0 :=
  Subsingleton.elim (α := PUnit) x 0

private lemma zeroComplex_hom_ext {C : ComplexOf R} (f g : zeroComplex R ⟶ C) : f = g := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x = 0 := zeroComplex_X_eq_zero q x
  rw [hx, map_zero, map_zero]

private lemma zeroComplex_hom_ext_of_eq {C1 C2 : ComplexOf R} (h : C1 = zeroComplex R)
    (f g : C1 ⟶ C2) : f = g := by
  subst h
  exact zeroComplex_hom_ext f g

def zeroDiagram (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) : Diagram R S where
  obj a b hab := if a ∈ T ∧ b ∈ T then D.obj a b hab else zeroComplex R
  map {a b c e} hab hce l r :=
    if h1 : a ∈ T ∧ b ∈ T then
      have h2 : c ∈ T ∧ e ∈ T :=
        ⟨hT_conv a c b h1.1 h1.2 l (hce.trans r), hT_conv a e b h1.1 h1.2 (l.trans hce) r⟩
      eqToHom (if_pos h1) ≫ D.map hab hce l r ≫ eqToHom (if_pos h2).symm
    else
      0
  map_id {a b} hab := by
    by_cases h1 : a ∈ T ∧ b ∈ T
    · simp only [dif_pos h1, D.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · simp only [dif_neg h1]
      exact zeroComplex_hom_ext_of_eq (if_neg h1) _ _
  map_comp {a b c e f g} hab hce hfg l r l' r' := by
    by_cases h1 : a ∈ T ∧ b ∈ T
    · have h2 : c ∈ T ∧ e ∈ T :=
        ⟨hT_conv a c b h1.1 h1.2 l (hce.trans r), hT_conv a e b h1.1 h1.2 (l.trans hce) r⟩
      have h3 : f ∈ T ∧ g ∈ T :=
        ⟨hT_conv c f e h2.1 h2.2 l' (hfg.trans r'), hT_conv c g e h2.1 h2.2 (l'.trans hfg) r'⟩
      simp only [dif_pos h1, dif_pos h2, Category.assoc]
      rw [← Category.assoc (eqToHom (if_pos h2).symm), eqToHom_trans, eqToHom_refl,
        Category.id_comp, ← Category.assoc (D.map hab hce l r), D.map_comp]
    · simp only [dif_neg h1, Limits.zero_comp]

def zeroDiagramIncl (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) :
    DiagramHom (zeroDiagram D T hT_conv) D where
  app a b hab :=
    if h1 : a ∈ T ∧ b ∈ T then
      eqToHom (if_pos h1)
    else
      0
  naturality {a b c e} hab hce l r := by
    dsimp only [zeroDiagram]
    by_cases h1 : a ∈ T ∧ b ∈ T
    · have h2 : c ∈ T ∧ e ∈ T :=
        ⟨hT_conv a c b h1.1 h1.2 l (hce.trans r), hT_conv a e b h1.1 h1.2 (l.trans hce) r⟩
      rw [dif_pos h1, dif_pos h1, dif_pos h2]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · rw [dif_neg h1, dif_neg h1]
      simp only [Limits.zero_comp]

private theorem isQuasiIso_zero_of_subsingleton {C1 C2 : ComplexOf R} (h1 : C1 = zeroComplex R)
    (hC : ∀ q : ℤ, Subsingleton (C2.homology q)) :
    isQuasiIso (0 : C1 ⟶ C2) := by
  subst h1
  intro q
  haveI : Subsingleton ((zeroComplex R).homology q) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨z1, hz1, rfl⟩ := cls_surj q (q + 1) rfl x
    obtain ⟨z2, hz2, rfl⟩ := cls_surj q (q + 1) rfl y
    have h0 : z1 = z2 := (zeroComplex_X_eq_zero q z1).trans (zeroComplex_X_eq_zero q z2).symm
    subst h0
    rfl
  haveI := hC q
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

private theorem isQuasiIso_eqToHom {C1 C2 : ComplexOf R} (h : C1 = C2) :
    isQuasiIso (eqToHom h) := by
  subst h
  intro q
  exact (ConcreteCategory.isIso_iff_bijective (HomologicalComplex.homologyMap (𝟙 C1) q)).1 inferInstance

theorem zeroDiagramIncl_total_quasiIso (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (hOff : ∀ (a b : S) (hab : a ≤ b), (a ∉ T ∨ b ∉ T) →
      ∀ q : ℤ, Subsingleton ((D.obj a b hab).homology q)) :
    isQuasiIso (totalMap (zeroDiagramIncl D T hT_conv)) := by
  refine totalMap_quasiIso (zeroDiagramIncl D T hT_conv) fun a b hab => ?_
  dsimp only [zeroDiagramIncl]
  by_cases h1 : a ∈ T ∧ b ∈ T
  · rw [dif_pos h1]
    exact isQuasiIso_eqToHom (if_pos h1)
  · rw [dif_neg h1]
    exact isQuasiIso_zero_of_subsingleton (if_neg h1) (hOff a b hab (not_and_or.mp h1))

/-! ### 2. Restriction to `T_sub = {s : S // s ∈ T}` and isomorphism with `zeroDiagram` -/

private def restrictDiagram (D : Diagram R S) (T : Set S) : Diagram R ↥T where
  obj a b hab := D.obj a.1 b.1 hab
  map hab hce l r := D.map hab hce l r
  map_id hab := D.map_id hab
  map_comp hab hce hfg l r l' r' := D.map_comp hab hce hfg l r l' r'

private def liftFlag {T : Set S} {p : ℕ} (σ : BarFlag ↥T p) : BarFlag S p where
  toFun i := (σ i).1
  inj' i j h := σ.injective (Subtype.ext h)
  map_rel_iff' := σ.map_rel_iff'

private def unliftFlag {T : Set S}
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    {p : ℕ} (σ : BarFlag S p) (h0 : σ 0 ∈ T) (hl : σ (Fin.last p) ∈ T) : BarFlag ↥T p where
  toFun i := ⟨σ i, hT_conv (σ 0) (σ i) (σ (Fin.last p)) h0 hl
    (σ.monotone (Fin.zero_le i)) (σ.monotone (Fin.le_last i))⟩
  inj' i j h := σ.injective (congrArg Subtype.val h)
  map_rel_iff' := σ.map_rel_iff'

private lemma liftFlag_unliftFlag {T : Set S}
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    {p : ℕ} (σ : BarFlag S p) (h0 : σ 0 ∈ T) (hl : σ (Fin.last p) ∈ T) :
    liftFlag (unliftFlag hT_conv σ h0 hl) = σ := by
  ext i; rfl

private lemma unliftFlag_liftFlag {T : Set S}
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    {p : ℕ} (σ : BarFlag ↥T p) :
    unliftFlag hT_conv (liftFlag σ) (σ 0).2 (σ (Fin.last p)).2 = σ := by
  ext i; rfl

private lemma liftFlag_face {T : Set S} {p : ℕ} (σ : BarFlag ↥T (p + 1)) (i : Fin (p + 2)) :
    liftFlag (flagFace σ i) = flagFace (liftFlag σ) i := by
  ext j; rfl

private lemma flagIn_congr {P : Type} [PartialOrder P] [Fintype P] (F : Diagram R P)
    (p : ℕ) (q : ℤ) {σ τ : BarFlag P p} (hστ : σ = τ)
    (x : (flagValue F σ).X q) (y : (flagValue F τ).X q) (hxy : HEq x y) :
    flagIn F p q σ x = flagIn F p q τ y := by
  subst hστ
  cases eq_of_heq hxy
  rfl

private def restrictToZeroObj (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (a b : ↥T) (hab : a ≤ b) :
    (restrictDiagram D T).obj a b hab ⟶ (zeroDiagram D T hT_conv).obj a.1 b.1 hab :=
  eqToHom (if_pos ⟨a.2, b.2⟩).symm

private def colLift {P : Type} [PartialOrder P] [Fintype P] {F : Diagram R P} {p : ℕ} {q : ℤ}
    {M : Type*} [AddCommGroup M] [Module R M]
    (f : ∀ σ : BarFlag P p, ↥((flagValue F σ).X q) →ₗ[R] M) :
    flagColumn F p q →ₗ[R] M :=
  DirectSum.toModule R (BarFlag P p) M f

private lemma colLift_in {P : Type} [PartialOrder P] [Fintype P] {F : Diagram R P} {p : ℕ} {q : ℤ}
    {M : Type*} [AddCommGroup M] [Module R M]
    (f : ∀ σ : BarFlag P p, ↥((flagValue F σ).X q) →ₗ[R] M)
    (σ : BarFlag P p) (x : (flagValue F σ).X q) :
    colLift f (flagIn F p q σ x) = f σ x := by
  simp only [colLift, flagIn, DirectSum.toModule_lof]

private lemma col_ext {P : Type} [PartialOrder P] [Fintype P] {F : Diagram R P} {p : ℕ} {q : ℤ}
    {M : Type*} [AddCommGroup M] [Module R M] {f g : flagColumn F p q →ₗ[R] M}
    (H : ∀ σ x, f (flagIn F p q σ x) = g (flagIn F p q σ x)) : f = g :=
  DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => H σ x

private def sumLift {P : Type} [PartialOrder P] [Fintype P] {F : Diagram R P} {q : ℤ}
    {M : Type*} [AddCommGroup M] [Module R M]
    (f : ∀ p : ℕ, flagColumn F p (q + (p : ℤ)) →ₗ[R] M) :
    flagSum F q →ₗ[R] M :=
  DirectSum.toModule R ℕ M f

private lemma sumLift_in {P : Type} [PartialOrder P] [Fintype P] {F : Diagram R P} {q : ℤ}
    {M : Type*} [AddCommGroup M] [Module R M]
    (f : ∀ p : ℕ, flagColumn F p (q + (p : ℤ)) →ₗ[R] M)
    (p : ℕ) (y : flagColumn F p (q + (p : ℤ))) :
    sumLift f (flagSumIn F p q y) = f p y := by
  simp only [sumLift, flagSumIn, DirectSum.toModule_lof]

private def restrictToZeroCol (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (p : ℕ) (q : ℤ) :
    flagColumn (restrictDiagram D T) p q →ₗ[R] flagColumn (zeroDiagram D T hT_conv) p q :=
  colLift fun σ =>
    (flagIn (zeroDiagram D T hT_conv) p q (liftFlag σ)).comp
      ((restrictToZeroObj D T hT_conv (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f q).hom

private def zeroToRestrictCol (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (p : ℕ) (q : ℤ) :
    flagColumn (zeroDiagram D T hT_conv) p q →ₗ[R] flagColumn (restrictDiagram D T) p q :=
  colLift fun σ =>
    if h : σ 0 ∈ T ∧ σ (Fin.last p) ∈ T then
      (flagIn (restrictDiagram D T) p q (unliftFlag hT_conv σ h.1 h.2)).comp
        ((eqToHom (if_pos h) : (zeroDiagram D T hT_conv).obj (σ 0) (σ (Fin.last p)) _ ⟶
          D.obj (σ 0) (σ (Fin.last p)) _).f q).hom
    else
      0

private lemma restrictToZeroCol_in (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (p : ℕ) (q : ℤ) (σ : BarFlag ↥T p) (x : (flagValue (restrictDiagram D T) σ).X q) :
    restrictToZeroCol D T hT_conv p q (flagIn (restrictDiagram D T) p q σ x) =
      flagIn (zeroDiagram D T hT_conv) p q (liftFlag σ)
        (((restrictToZeroObj D T hT_conv (σ 0) (σ (Fin.last p))
          (σ.monotone (Fin.zero_le _))).f q).hom x) :=
  colLift_in _ σ x

private lemma zeroToRestrictCol_in (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (p : ℕ) (q : ℤ) (σ : BarFlag S p) (x : (flagValue (zeroDiagram D T hT_conv) σ).X q) :
    zeroToRestrictCol D T hT_conv p q (flagIn (zeroDiagram D T hT_conv) p q σ x) =
      if h : σ 0 ∈ T ∧ σ (Fin.last p) ∈ T then
        flagIn (restrictDiagram D T) p q (unliftFlag hT_conv σ h.1 h.2)
          (((eqToHom (if_pos h) : (zeroDiagram D T hT_conv).obj (σ 0) (σ (Fin.last p)) _ ⟶
            D.obj (σ 0) (σ (Fin.last p)) _).f q).hom x)
      else 0 := by
  refine (colLift_in _ σ x).trans ?_
  by_cases h : σ 0 ∈ T ∧ σ (Fin.last p) ∈ T
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; rfl

private lemma zeroToRestrictCol_comp (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) (p : ℕ) (q : ℤ) :
    (zeroToRestrictCol D T hT_conv p q).comp (restrictToZeroCol D T hT_conv p q) = LinearMap.id := by
  refine col_ext fun σ x => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [restrictToZeroCol_in, zeroToRestrictCol_in]
  have h1 : (liftFlag σ) 0 ∈ T ∧ (liftFlag σ) (Fin.last p) ∈ T :=
    ⟨(σ 0).2, (σ (Fin.last p)).2⟩
  rw [dif_pos h1]
  refine flagIn_congr (restrictDiagram D T) p q (unliftFlag_liftFlag hT_conv σ) _ _ ?_
  have hcancel : (((eqToHom (if_pos h1).symm : D.obj _ _ _ ⟶ (zeroDiagram D T hT_conv).obj _ _ _) ≫
      (eqToHom (if_pos h1) : (zeroDiagram D T hT_conv).obj _ _ _ ⟶ D.obj _ _ _)).f q).hom x = x := by
    simp only [eqToHom_trans, eqToHom_refl, HomologicalComplex.id_f, ModuleCat.id_apply]
  exact heq_of_eq hcancel

private lemma restrictToZeroCol_comp (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) (p : ℕ) (q : ℤ) :
    (restrictToZeroCol D T hT_conv p q).comp (zeroToRestrictCol D T hT_conv p q) = LinearMap.id := by
  refine col_ext fun σ x => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [zeroToRestrictCol_in]
  by_cases h1 : σ 0 ∈ T ∧ σ (Fin.last p) ∈ T
  · rw [dif_pos h1, restrictToZeroCol_in]
    refine flagIn_congr (zeroDiagram D T hT_conv) p q (liftFlag_unliftFlag hT_conv σ h1.1 h1.2) _ _ ?_
    have hcancel : (((eqToHom (if_pos h1) : (zeroDiagram D T hT_conv).obj _ _ _ ⟶ D.obj _ _ _) ≫
        (eqToHom (if_pos h1).symm : D.obj _ _ _ ⟶ (zeroDiagram D T hT_conv).obj _ _ _)).f q).hom x = x := by
      simp only [eqToHom_trans, eqToHom_refl, HomologicalComplex.id_f, ModuleCat.id_apply]
    exact heq_of_eq hcancel
  · rw [dif_neg h1, map_zero]
    have heq : (zeroDiagram D T hT_conv).obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) =
        zeroComplex R := if_neg h1
    have hx0 : x = 0 := by
      revert x
      change ∀ x : ((zeroDiagram D T hT_conv).obj (σ 0) (σ (Fin.last p)) _).X q, x = 0
      rw [heq]
      exact zeroComplex_X_eq_zero q
    rw [hx0, map_zero]

private def restrictToZeroMap (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) (q : ℤ) :
    flagSum (restrictDiagram D T) q →ₗ[R] flagSum (zeroDiagram D T hT_conv) q :=
  sumLift fun p =>
    (flagSumIn (zeroDiagram D T hT_conv) p q).comp (restrictToZeroCol D T hT_conv p (q + (p : ℤ)))

private def zeroToRestrictMap (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) (q : ℤ) :
    flagSum (zeroDiagram D T hT_conv) q →ₗ[R] flagSum (restrictDiagram D T) q :=
  sumLift fun p =>
    (flagSumIn (restrictDiagram D T) p q).comp (zeroToRestrictCol D T hT_conv p (q + (p : ℤ)))

private lemma restrictToZeroMap_in (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (p : ℕ) (q : ℤ) (σ : BarFlag ↥T p) (x : (flagValue (restrictDiagram D T) σ).X (q + (p : ℤ))) :
    restrictToZeroMap D T hT_conv q (flagSumIn (restrictDiagram D T) p q
      (flagIn (restrictDiagram D T) p (q + (p : ℤ)) σ x)) =
      flagSumIn (zeroDiagram D T hT_conv) p q
        (flagIn (zeroDiagram D T hT_conv) p (q + (p : ℤ)) (liftFlag σ)
          (((restrictToZeroObj D T hT_conv (σ 0) (σ (Fin.last p))
            (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom x)) := by
  refine (sumLift_in _ p _).trans ?_
  exact congrArg (flagSumIn (zeroDiagram D T hT_conv) p q) (restrictToZeroCol_in D T hT_conv p _ σ x)

private lemma sum_ext_gen {P : Type} [PartialOrder P] [Fintype P] {F : Diagram R P} {q : ℤ}
    {M : Type*} [AddCommGroup M] [Module R M] {f g : flagSum F q →ₗ[R] M}
    (H : ∀ p σ x, f (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ x)) =
      g (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ x))) : f = g :=
  DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => H p σ x

private def restrictToZeroHom (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) :
    totalDiagram (restrictDiagram D T) ⟶ totalDiagram (zeroDiagram D T hT_conv) where
  f q := ModuleCat.ofHom (restrictToZeroMap D T hT_conv q)
  comm' q r hqr := by
    rw [ComplexShape.up_Rel] at hqr
    subst hqr
    apply ModuleCat.hom_ext
    have hcomm_lm :
        (flagD (zeroDiagram D T hT_conv) q).comp (restrictToZeroMap D T hT_conv q) =
          (restrictToZeroMap D T hT_conv (q + 1)).comp (flagD (restrictDiagram D T) q) := by
      refine sum_ext_gen fun p σ x => ?_
      change flagD (zeroDiagram D T hT_conv) q
          (restrictToZeroMap D T hT_conv q (flagSumIn _ p q (flagIn _ p (q + (p : ℤ)) σ x))) =
        restrictToZeroMap D T hT_conv (q + 1)
          (flagD (restrictDiagram D T) q (flagSumIn _ p q (flagIn _ p (q + (p : ℤ)) σ x)))
      rw [restrictToZeroMap_in]
      simp only [flagD, LinearMap.add_apply, map_add]
      congr 1
      · cases p with
        | zero =>
          rw [flagHor_in_zero, flagHor_in_zero, map_zero]
        | succ p =>
          rw [flagHor_in_succ, flagHor_in_succ]
          have hstep_gen : ∀ (P : Type) [PartialOrder P] [Fintype P] (F : Diagram R P)
              (τ : BarFlag P (p + 1)) (a' b' : ℤ) (e : a' = b') (y : (flagValue F τ).X a'),
              flagHStep F p e (flagIn F (p + 1) a' τ y) =
              ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) •
                flagIn F p b' (flagFace τ i)
                  (castX (flagValue F (flagFace τ i)) e ((flagFaceMap F τ i).f a' y)) := by
            intro P _ _ F τ a' b' e y
            subst e
            exact flagHorizontal_in F p a' τ y
          rw [hstep_gen _ _ _ _ _ (by omega), hstep_gen _ _ _ _ _ (by omega),
            map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, map_smul, restrictToZeroMap_in]
          congr 2
          refine flagIn_congr (zeroDiagram D T hT_conv) p (q + 1 + (p : ℤ))
            (liftFlag_face σ i).symm _ _ ?_
          have hcast : ∀ {C1 C2 : ComplexOf R} (u : C1 ⟶ C2) {a b : ℤ} (e : a = b) (z : C1.X a),
              (u.f b).hom (castX C1 e z) = castX C2 e ((u.f a).hom z) := by
            intro C1 C2 u a b e z; subst e; rfl
          erw [hcast]
          apply heq_of_eq
          congr 1
          dsimp only [flagFaceMap, restrictDiagram, zeroDiagram, restrictToZeroObj]
          have h1 : (liftFlag σ) 0 ∈ T ∧ (liftFlag σ) (Fin.last (p + 1)) ∈ T :=
            ⟨(σ 0).2, (σ (Fin.last (p + 1))).2⟩
          rw [dif_pos h1]
          have hcancel : ∀ {A B C : ComplexOf R} (hAB : B = A) (u : A ⟶ C) (k : ℤ) (z : A.X k),
              ((eqToHom hAB ≫ u).f k).hom (((eqToHom hAB.symm).f k).hom z) = (u.f k).hom z := by
            intro A B C hAB u k z; subst hAB; simp
          exact hcancel (if_pos h1) _ _ x
      · rw [flagVer_in, flagVer_in, flagInternal_in, flagInternal_in, map_smul, restrictToZeroMap_in]
        congr 2
        have hcomm := ConcreteCategory.congr_hom
          ((restrictToZeroObj D T hT_conv (σ 0) (σ (Fin.last p))
            (σ.monotone (Fin.zero_le _))).comm (q + (p : ℤ)) (q + 1 + (p : ℤ))) x
        exact congrArg _ hcomm
    exact LinearMap.ext fun y => by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
      erw [totalDiagram_d, totalDiagram_d]
      exact LinearMap.congr_fun hcomm_lm y

private theorem restrictToZeroHom_isIso (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) :
    IsIso (restrictToZeroHom D T hT_conv) := by
  haveI : ∀ q : ℤ, IsIso ((restrictToZeroHom D T hT_conv).f q) := fun q => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    refine Function.bijective_iff_has_inverse.2 ⟨zeroToRestrictMap D T hT_conv q, ?_, ?_⟩
    · intro x
      have hcomp : (zeroToRestrictMap D T hT_conv q).comp (restrictToZeroMap D T hT_conv q) =
          LinearMap.id := by
        refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
        change zeroToRestrictMap D T hT_conv q
          (restrictToZeroMap D T hT_conv q (flagSumIn (restrictDiagram D T) p q y)) =
          flagSumIn (restrictDiagram D T) p q y
        unfold restrictToZeroMap zeroToRestrictMap
        rw [sumLift_in, LinearMap.comp_apply, sumLift_in, LinearMap.comp_apply]
        exact congrArg (flagSumIn (restrictDiagram D T) p q)
          (LinearMap.congr_fun (zeroToRestrictCol_comp D T hT_conv p (q + (p : ℤ))) y)
      exact LinearMap.congr_fun hcomp x
    · intro y
      have hcomp : (restrictToZeroMap D T hT_conv q).comp (zeroToRestrictMap D T hT_conv q) =
          LinearMap.id := by
        refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => ?_
        change restrictToZeroMap D T hT_conv q
          (zeroToRestrictMap D T hT_conv q (flagSumIn (zeroDiagram D T hT_conv) p q x)) =
          flagSumIn (zeroDiagram D T hT_conv) p q x
        unfold restrictToZeroMap zeroToRestrictMap
        rw [sumLift_in, LinearMap.comp_apply, sumLift_in, LinearMap.comp_apply]
        exact congrArg (flagSumIn (zeroDiagram D T hT_conv) p q)
          (LinearMap.congr_fun (restrictToZeroCol_comp D T hT_conv p (q + (p : ℤ))) x)
      exact LinearMap.congr_fun hcomp y
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem vertexIncl_factor (D : Diagram R S) (T : Set S)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (I : ↥T) :
    vertexIncl (restrictDiagram D T) I ≫ restrictToZeroHom D T hT_conv ≫
      totalMap (zeroDiagramIncl D T hT_conv) = vertexIncl D I.1 := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change flagSumMap (zeroDiagramIncl D T hT_conv) q
      (restrictToZeroMap D T hT_conv q (vertexInclAux (restrictDiagram D T) I q x)) =
    vertexInclAux D I.1 q x
  simp only [vertexInclAux, LinearMap.comp_apply]
  rw [restrictToZeroMap_in, flagSumMap_in, flagColumnMap_in]
  have h1 : (liftFlag (vertexFlag I)) 0 ∈ T ∧ (liftFlag (vertexFlag I)) (Fin.last 0) ∈ T :=
    ⟨I.2, I.2⟩
  have hvf : liftFlag (vertexFlag I) = vertexFlag I.1 := by ext i; rfl
  congr 1
  refine flagIn_congr D 0 (q + ((0 : ℕ) : ℤ)) hvf _ _ ?_
  dsimp only [zeroDiagramIncl, restrictToZeroObj]
  rw [dif_pos h1]
  have hcancel : (((eqToHom (if_pos h1).symm : D.obj I.1 I.1 le_rfl ⟶
        (zeroDiagram D T hT_conv).obj I.1 I.1 le_rfl) ≫
      (eqToHom (if_pos h1) : (zeroDiagram D T hT_conv).obj I.1 I.1 le_rfl ⟶
        D.obj I.1 I.1 le_rfl)).f (q + ((0 : ℕ) : ℤ))).hom
      (castX (D.obj I.1 I.1 le_rfl) (by simp) x) =
      castX (D.obj I.1 I.1 le_rfl) (by simp) x := by
    simp only [eqToHom_trans, eqToHom_refl, HomologicalComplex.id_f, ModuleCat.id_apply]
  exact heq_of_eq hcancel

/-! ### 3. Moving `vertexIncl` from `top` to any `I ≤ top` along the 1-flag -/

private def edgeFlag {P : Type} [PartialOrder P] {a b : P} (hab : a < b) : BarFlag P 1 where
  toFun i := if i = 0 then a else b
  inj' i j h := by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    · exact absurd h hab.ne
    · exact absurd h.symm hab.ne
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> simp [hab.le, not_le_of_gt hab]

private theorem vertexIncl_homology_edge {P : Type} [PartialOrder P] [Fintype P]
    (F : Diagram R P) {a b : P} (hab : a < b) (q : ℤ) :
    HomologicalComplex.homologyMap (F.map hab.le le_rfl hab.le le_rfl ≫ vertexIncl F b) q =
      HomologicalComplex.homologyMap (F.map hab.le le_rfl le_rfl hab.le ≫ vertexIncl F a) q := by
  obtain ⟨p, rfl⟩ : ∃ p : ℤ, q = p + 1 := ⟨q - 1, by omega⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  obtain ⟨z, hz, rfl⟩ := cls_surj (p + 1) (p + 1 + 1) rfl c
  rw [homologyMap_cls, homologyMap_cls]
  have hdiff : cls (p + 1) (p + 1 + 1) rfl
      (((F.map hab.le le_rfl hab.le le_rfl ≫ vertexIncl F b).f (p + 1)).hom z -
        ((F.map hab.le le_rfl le_rfl hab.le ≫ vertexIncl F a).f (p + 1)).hom z)
      (by
        rw [map_sub, map_cocycle _ (p + 1) (p + 1 + 1) z hz,
          map_cocycle _ (p + 1) (p + 1 + 1) z hz, sub_self]) = 0 := by
    rw [cls_eq_zero_iff p (p + 1) (p + 1 + 1) rfl rfl]
    let e := edgeFlag hab
    have hq : p + 1 = p + ((1 : ℕ) : ℤ) := by omega
    refine ⟨flagSumIn F 1 p (flagIn F 1 (p + ((1 : ℕ) : ℤ)) e
      (castX (flagValue F e) hq z)), ?_⟩
    rw [totalDiagram_d]
    change flagHor F p (flagSumIn F 1 p (flagIn F 1 (p + ((1 : ℕ) : ℤ)) e
        (castX (flagValue F e) hq z))) +
      flagVer F p (flagSumIn F 1 p (flagIn F 1 (p + ((1 : ℕ) : ℤ)) e
        (castX (flagValue F e) hq z))) = _
    have hver : flagVer F p (flagSumIn F 1 p
        (flagIn F 1 (p + ((1 : ℕ) : ℤ)) e (castX (flagValue F e) hq z))) = 0 := by
      rw [flagVer_in, flagInternal_in]
      have hd0 : (flagValue F e).d (p + ((1 : ℕ) : ℤ)) (p + 1 + ((1 : ℕ) : ℤ))
          (castX (flagValue F e) hq z) = 0 := by
        have hq1 : p + 1 + 1 = p + 1 + ((1 : ℕ) : ℤ) := by omega
        have heq : (flagValue F e).d (p + ((1 : ℕ) : ℤ)) (p + 1 + ((1 : ℕ) : ℤ))
            (castX (flagValue F e) hq z) =
            castX (flagValue F e) hq1 ((flagValue F e).d (p + 1) (p + 1 + 1) z) := by
          cases hq; cases hq1; rfl
        have hz' : (flagValue F e).d (p + 1) (p + 1 + 1) z = 0 := hz
        rw [heq, hz', map_zero]
      rw [hd0, map_zero, map_zero, smul_zero]
    rw [hver, add_zero, flagHor_in_succ]
    have hstep_gen : ∀ (a' b' : ℤ) (he : a' = b') (y : (flagValue F e).X a'),
        flagHStep F 0 he (flagIn F 1 a' e y) =
          ∑ i : Fin 2, ((-1 : R) ^ i.val) •
            flagIn F 0 b' (flagFace e i)
              (castX (flagValue F (flagFace e i)) he ((flagFaceMap F e i).f a' y)) := by
      intro a' b' he y
      subst he
      exact flagHorizontal_in F 0 a' e y
    have hstep := hstep_gen (p + ((1 : ℕ) : ℤ)) (p + 1 + ((0 : ℕ) : ℤ)) (by omega)
      (castX (flagValue F e) hq z)
    rw [hstep, Fin.sum_univ_two, map_add, map_smul, map_smul]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    have hf0 : flagFace e 0 = vertexFlag b := by ext j; fin_cases j; rfl
    have hf1 : flagFace e 1 = vertexFlag a := by ext j; fin_cases j; rfl
    have hcast0 : flagIn F 0 (p + 1 + ((0 : ℕ) : ℤ)) (flagFace e 0)
        (castX (flagValue F (flagFace e 0)) (by omega)
          ((flagFaceMap F e 0).f (p + ((1 : ℕ) : ℤ)) (castX (flagValue F e) hq z))) =
        flagIn F 0 (p + 1 + ((0 : ℕ) : ℤ)) (vertexFlag b)
          (castX (flagValue F (vertexFlag b)) (by simp)
            ((F.map hab.le le_rfl hab.le le_rfl).f (p + 1) z)) := by
      refine flagIn_congr F 0 (p + 1 + ((0 : ℕ) : ℤ)) hf0 _ _ ?_
      have h1 : ∀ (τ : BarFlag P 0) (hτ : flagFace e 0 = τ)
          (a' b' : ℤ) (ha : p + 1 = a') (hab' : a' = b') (hb' : p + 1 = b'),
          HEq (castX (flagValue F (flagFace e 0)) hab'
                ((flagFaceMap F e 0).f a' (castX (flagValue F e) ha z)))
              (castX (flagValue F τ) hb'
                ((F.map hab.le (τ.monotone (Fin.zero_le _)) (by rw [← hτ]; exact hab.le)
                  (by rw [← hτ]; exact le_rfl)).f (p + 1) z)) := by
        intro τ hτ a' b' ha hab' hb'
        subst hτ; subst ha; subst hab'; exact HEq.rfl
      exact h1 (vertexFlag b) hf0 (p + ((1 : ℕ) : ℤ)) (p + 1 + ((0 : ℕ) : ℤ)) hq (by omega) (by simp)
    have hcast1 : flagIn F 0 (p + 1 + ((0 : ℕ) : ℤ)) (flagFace e 1)
        (castX (flagValue F (flagFace e 1)) (by omega)
          ((flagFaceMap F e 1).f (p + ((1 : ℕ) : ℤ)) (castX (flagValue F e) hq z))) =
        flagIn F 0 (p + 1 + ((0 : ℕ) : ℤ)) (vertexFlag a)
          (castX (flagValue F (vertexFlag a)) (by simp)
            ((F.map hab.le le_rfl le_rfl hab.le).f (p + 1) z)) := by
      refine flagIn_congr F 0 (p + 1 + ((0 : ℕ) : ℤ)) hf1 _ _ ?_
      have h1 : ∀ (τ : BarFlag P 0) (hτ : flagFace e 1 = τ)
          (a' b' : ℤ) (ha : p + 1 = a') (hab' : a' = b') (hb' : p + 1 = b'),
          HEq (castX (flagValue F (flagFace e 1)) hab'
                ((flagFaceMap F e 1).f a' (castX (flagValue F e) ha z)))
              (castX (flagValue F τ) hb'
                ((F.map hab.le (τ.monotone (Fin.zero_le _)) (by rw [← hτ]; exact le_rfl)
                  (by rw [← hτ]; exact hab.le)).f (p + 1) z)) := by
        intro τ hτ a' b' ha hab' hb'
        subst hτ; subst ha; subst hab'; exact HEq.rfl
      exact h1 (vertexFlag a) hf1 (p + ((1 : ℕ) : ℤ)) (p + 1 + ((0 : ℕ) : ℤ)) hq (by omega) (by simp)
    rw [hcast0, hcast1, sub_eq_add_neg]
    rfl
  rw [cls_sub (p + 1) (p + 1 + 1) rfl _ _ (map_cocycle _ (p + 1) (p + 1 + 1) z hz)
    (map_cocycle _ (p + 1) (p + 1 + 1) z hz)] at hdiff
  exact sub_eq_zero.mp hdiff

/-! ### 4. Main theorem -/

/-- If `T ⊆ S` is a convex subset with maximum `J_max ∈ T`, `D.obj a b` is acyclic off `T × T`,
and all structure maps inside `T` are quasi-isomorphisms, then `vertexIncl D I` is a
quasi-isomorphism for every `I ∈ T`. -/
theorem vertexIncl_quasiIso_of_convex_top
    (D : Diagram R S) (T : Set S) (J_max : S)
    (hJ_mem : J_max ∈ T) (hJ_top : ∀ a ∈ T, a ≤ J_max)
    (hT_conv : ∀ a b c : S, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T)
    (hOff : ∀ (a b : S) (hab : a ≤ b), (a ∉ T ∨ b ∉ T) →
      ∀ q : ℤ, Subsingleton ((D.obj a b hab).homology q))
    (hOn : ∀ (a b c e : S) (hab : a ≤ b) (hce : c ≤ e) (l : a ≤ c) (r : e ≤ b),
      a ∈ T → b ∈ T → c ∈ T → e ∈ T → isQuasiIso (D.map hab hce l r))
    (I : S) (hI : I ∈ T) :
    isQuasiIso (vertexIncl D I) := by
  let D_T := restrictDiagram D T
  let top : ↥T := ⟨J_max, hJ_mem⟩
  have htop : ∀ a : ↥T, a ≤ top := fun a => hJ_top a.1 a.2
  have hRS : RightShrinkQuasiIso D_T := fun {a b c} hab hca hcb q =>
    hOn a.1 b.1 a.1 c.1 hab hca le_rfl hcb a.2 b.2 a.2 c.2 q
  have htop_qi : isQuasiIso (vertexIncl D_T top) :=
    vertexIncl_quasiIso D_T top htop hRS
  have hI_qi : isQuasiIso (vertexIncl D_T ⟨I, hI⟩) := by
    by_cases hEq : (⟨I, hI⟩ : ↥T) = top
    · rw [hEq]; exact htop_qi
    · have hlt : (⟨I, hI⟩ : ↥T) < top := lt_of_le_of_ne (htop ⟨I, hI⟩) hEq
      intro q
      have hedge := vertexIncl_homology_edge D_T hlt q
      rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hedge
      have hb_right : Function.Bijective
          (HomologicalComplex.homologyMap (D_T.map hlt.le le_rfl hlt.le le_rfl) q).hom :=
        hOn I J_max J_max J_max hlt.le le_rfl hlt.le le_rfl hI hJ_mem hJ_mem hJ_mem q
      have hb_left : Function.Bijective
          (HomologicalComplex.homologyMap (D_T.map hlt.le le_rfl le_rfl hlt.le) q).hom :=
        hOn I J_max I I hlt.le le_rfl le_rfl hlt.le hI hJ_mem hI hI q
      have hb_lhs : Function.Bijective
          ((HomologicalComplex.homologyMap (D_T.map hlt.le le_rfl hlt.le le_rfl) q ≫
            HomologicalComplex.homologyMap (vertexIncl D_T top) q).hom) :=
        (htop_qi q).comp hb_right
      rw [hedge] at hb_lhs
      exact (Function.Bijective.of_comp_iff _ hb_left).mp hb_lhs
  haveI : IsIso (restrictToZeroHom D T hT_conv) := restrictToZeroHom_isIso D T hT_conv
  have h_iso_qi : isQuasiIso (restrictToZeroHom D T hT_conv) := fun q =>
    (ConcreteCategory.isIso_iff_bijective
      (HomologicalComplex.homologyMap (restrictToZeroHom D T hT_conv) q)).1 inferInstance
  have h_tot_qi : isQuasiIso (totalMap (zeroDiagramIncl D T hT_conv)) :=
    zeroDiagramIncl_total_quasiIso D T hT_conv hOff
  intro q
  rw [← vertexIncl_factor D T hT_conv ⟨I, hI⟩, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  exact ((h_tot_qi q).comp (h_iso_qi q)).comp (hI_qi q)

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.DiagQiso

end

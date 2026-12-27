import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Lift
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
The inverse limit of a tower of F-modules, taken object by object. A tower which becomes
constant at a triple has the stable value there, and compatible maps of the levels induce a map
of the limit.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists.Solve

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FModule ImplicitAtlas.Full.FA.FlowFactors

universe v u

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## Stable towers -/

theorem isIso_limit_π_of_stable (F : ℕᵒᵖ ⥤ C) [HasLimit F] (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE n.le_succ).op)) : IsIso (limit.π F (op N)) := by
  have iso : ∀ {m n : ℕ}, N ≤ m → ∀ (hmn : m ≤ n), IsIso (F.map (homOfLE hmn).op) := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      have e : (homOfLE (le_refl m)).op = 𝟙 (op m) := rfl
      rw [e, F.map_id]
      infer_instance
    | succ n hmn ih =>
      have e : (homOfLE (hmn.trans n.le_succ)).op =
          (homOfLE n.le_succ).op ≫ (homOfLE hmn).op := rfl
      rw [e, F.map_comp]
      have := h n (hm.trans hmn)
      infer_instance
  have isoN : ∀ M, IsIso (F.map (homOfLE (le_max_left N M)).op) := fun M => iso le_rfl _
  let g : ∀ n, F.obj (op N) ⟶ F.obj (op n) := fun n =>
    haveI := isoN n
    inv (F.map (homOfLE (le_max_left N n)).op) ≫ F.map (homOfLE (le_max_right N n)).op
  have g_eq : ∀ (n M : ℕ) (hNM : N ≤ M) (hnM : n ≤ M), max N n ≤ M →
      haveI := iso (le_refl N) hNM
      g n = inv (F.map (homOfLE hNM).op) ≫ F.map (homOfLE hnM).op := by
    intro n M hNM hnM hle
    haveI := iso (le_refl N) hNM
    haveI := isoN n
    have e1 : (homOfLE hNM).op = (homOfLE hle).op ≫ (homOfLE (le_max_left N n)).op := rfl
    have e2 : (homOfLE hnM).op = (homOfLE hle).op ≫ (homOfLE (le_max_right N n)).op := rfl
    rw [IsIso.eq_inv_comp, e1, e2, F.map_comp, F.map_comp]
    simp only [g, Category.assoc, IsIso.hom_inv_id_assoc]
  have nat : ∀ n, g (n + 1) ≫ F.map (homOfLE n.le_succ).op = g n := by
    intro n
    have hNM : N ≤ max N (n + 1) := le_max_left _ _
    have hn1 : n + 1 ≤ max N (n + 1) := le_max_right _ _
    haveI := iso (le_refl N) hNM
    rw [g_eq (n + 1) _ hNM hn1 le_rfl,
      g_eq n _ hNM (n.le_succ.trans hn1) (max_le_max le_rfl n.le_succ), Category.assoc,
      ← F.map_comp]
    rfl
  let c : Cone F :=
    { pt := F.obj (op N)
      π :=
        { app := fun j => g j.unop
          naturality := by
            have key : ∀ (n m : ℕ) (hnm : n ≤ m), g m ≫ F.map (homOfLE hnm).op = g n := by
              intro n m hnm
              induction m, hnm using Nat.le_induction with
              | base =>
                have e : (homOfLE (le_refl n)).op = 𝟙 (op n) := rfl
                rw [e, F.map_id, Category.comp_id]
              | succ m hnm ih =>
                have e : (homOfLE (hnm.trans m.le_succ)).op =
                    (homOfLE m.le_succ).op ≫ (homOfLE hnm).op := rfl
                rw [e, F.map_comp, ← Category.assoc, nat, ih]
            intro a b f
            have e : f = (homOfLE (leOfHom f.unop)).op := rfl
            refine (Category.id_comp _).trans ?_
            rw [e]
            exact (key b.unop a.unop (leOfHom f.unop)).symm } }
  refine ⟨limit.lift F c, ?_, ?_⟩
  · refine limit.hom_ext fun j => ?_
    obtain ⟨n⟩ := j
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    change limit.π F (op N) ≫ g n = limit.π F (op n)
    haveI := isoN n
    have w1 := limit.w F (homOfLE (le_max_left N n)).op
    have w2 := limit.w F (homOfLE (le_max_right N n)).op
    have w1' : limit.π F (op N) ≫ inv (F.map (homOfLE (le_max_left N n)).op) =
        limit.π F (op (max N n)) := by
      rw [IsIso.comp_inv_eq]
      exact w1.symm
    change limit.π F (op N) ≫ inv (F.map (homOfLE (le_max_left N n)).op) ≫
      F.map (homOfLE (le_max_right N n)).op = _
    rw [← Category.assoc, w1']
    exact w2
  · rw [limit.lift_π]
    change g N = 𝟙 _
    haveI := iso (le_refl N) (le_refl N)
    rw [g_eq N N le_rfl le_rfl (max_le le_rfl le_rfl), IsIso.inv_hom_id]

/-! ## The limit F-module -/

variable [HasLimitsOfShape ℕᵒᵖ C] (A : ℕ → FModule C P)
  (ρ : ∀ n, TMor (Reindex.idR P) (A (n + 1)) (A n))

/-- The tower at a triple. -/
abbrev towF (t : FlowTriple P) : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun n => (A n).obj t) (fun n => (ρ n).app t)

theorem towF_map (t : FlowTriple P) (n : ℕ) :
    (towF A ρ t).map (homOfLE n.le_succ).op = (ρ n).app t :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

theorem tow_w (t : FlowTriple P) (n : ℕ) :
    limit.π (towF A ρ t) (op (n + 1)) ≫ (ρ n).app t = limit.π (towF A ρ t) (op n) := by
  have := limit.w (towF A ρ t) (homOfLE n.le_succ).op
  rwa [towF_map] at this

/-- A compatible family of maps into the levels. -/
def towLift {t : FlowTriple P} {M : C} (f : ∀ n, M ⟶ (A n).obj t)
    (hf : ∀ n, f (n + 1) ≫ (ρ n).app t = f n) : M ⟶ limit (towF A ρ t) :=
  limit.lift (towF A ρ t)
    { pt := M
      π := NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj M) (G := towF A ρ t) f
        (fun n => by
          rw [towF_map]
          exact (Category.id_comp _).trans (hf n).symm) }

theorem towLift_π {t : FlowTriple P} {M : C} (f : ∀ n, M ⟶ (A n).obj t)
    (hf : ∀ n, f (n + 1) ≫ (ρ n).app t = f n) (n : ℕ) :
    towLift A ρ f hf ≫ limit.π (towF A ρ t) (op n) = f n := by
  unfold towLift
  rw [limit.lift_π]
  rfl

theorem tow_ext {t : FlowTriple P} {M : C} {f g : M ⟶ limit (towF A ρ t)}
    (h : ∀ n, f ≫ limit.π (towF A ρ t) (op n) = g ≫ limit.π (towF A ρ t) (op n)) : f = g :=
  limit.hom_ext fun j => h j.unop

def prodLeg {T X Y : FlowTriple P} (d : ProdDatum T X Y) (n : ℕ) :
    limit (towF A ρ X) ⊗ limit (towF A ρ Y) ⟶ (A n).obj T :=
  (limit.π (towF A ρ X) (op n) ⊗ limit.π (towF A ρ Y) (op n)) ≫ (A n).toFModuleData.prodMap d

theorem prodLeg_w {T X Y : FlowTriple P} (d : ProdDatum T X Y) (n : ℕ) :
    prodLeg A ρ d (n + 1) ≫ (ρ n).app T = prodLeg A ρ d n := by
  unfold prodLeg
  rw [Category.assoc]
  refine (congrArg _ ((ρ n).prod d)).trans ?_
  rw [← Category.assoc, ← tensor_comp]
  change ((limit.π (towF A ρ X) (op (n + 1)) ≫ (ρ n).app X) ⊗
    (limit.π (towF A ρ Y) (op (n + 1)) ≫ (ρ n).app Y)) ≫ (A n).toFModuleData.prodMap d = _
  rw [tow_w, tow_w]

def faceLeg {T X : FlowTriple P} (d : FaceDatum T X) (n : ℕ) :
    limit (towF A ρ X) ⟶ (A n).obj T :=
  limit.π (towF A ρ X) (op n) ≫ (A n).toFModuleData.faceMap d

theorem faceLeg_w {T X : FlowTriple P} (d : FaceDatum T X) (n : ℕ) :
    faceLeg A ρ d (n + 1) ≫ (ρ n).app T = faceLeg A ρ d n := by
  unfold faceLeg
  rw [Category.assoc]
  refine (congrArg _ ((ρ n).face d)).trans ?_
  rw [← Category.assoc]
  change (limit.π (towF A ρ X) (op (n + 1)) ≫ (ρ n).app X) ≫ (A n).toFModuleData.faceMap d = _
  rw [tow_w]

def limData : FModuleData C P where
  obj t := limit (towF A ρ t)
  prod T k q hl hr := towLift A ρ (prodLeg A ρ (ProdDatum.self T k q hl hr))
    (prodLeg_w A ρ _)
  face T k h0 hn := towLift A ρ (faceLeg A ρ (FaceDatum.self T k h0 hn)) (faceLeg_w A ρ _)

theorem lim_prod_π {T X Y : FlowTriple P} (d : ProdDatum T X Y) (n : ℕ) :
    (limData A ρ).prodMap d ≫ limit.π (towF A ρ T) (op n) =
      (limit.π (towF A ρ X) (op n) ⊗ limit.π (towF A ρ Y) (op n)) ≫
        (A n).toFModuleData.prodMap d := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  refine (congrArg (fun z => z ≫ limit.π (towF A ρ T) (op n))
    ((limData A ρ).prodMap_self T k q hl hr)).trans ?_
  exact towLift_π A ρ (prodLeg A ρ (ProdDatum.self T k q hl hr)) (prodLeg_w A ρ _) n

theorem lim_face_π {T X : FlowTriple P} (d : FaceDatum T X) (n : ℕ) :
    (limData A ρ).faceMap d ≫ limit.π (towF A ρ T) (op n) =
      limit.π (towF A ρ X) (op n) ≫ (A n).toFModuleData.faceMap d := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  refine (congrArg (fun z => z ≫ limit.π (towF A ρ T) (op n))
    ((limData A ρ).faceMap_self T k h0 hn)).trans ?_
  exact towLift_π A ρ (faceLeg A ρ (FaceDatum.self T k h0 hn)) (faceLeg_w A ρ _) n

/-- The limit F-module of a tower. -/
def limMod : FModule C P where
  toFModuleData := limData A ρ
  assoc {T T1 T2 X Y D} d1 d2 d3 d4 := by
    rw [← tensorHom_id, ← id_tensorHom]
    refine tow_ext A ρ fun n => ?_
    simp only [Category.assoc]
    rw [lim_prod_π A ρ d2, lim_prod_π A ρ d4]
    exact LiftData.glue_assoc _ _ _ _ _ _ _ _ _ _ _ (lim_prod_π A ρ d1 n)
      (lim_prod_π A ρ d3 n)
      (by rw [tensorHom_id, id_tensorHom]; exact (A n).assoc d1 d2 d3 d4)
  face_face {T X Y V} a b c d h1 h2 h3 := by
    refine tow_ext A ρ fun n => ?_
    have l : (limData A ρ).faceMap c ≫ (limData A ρ).faceMap a ≫ limit.π (towF A ρ T) (op n) =
        limit.π (towF A ρ V) (op n) ≫ (A n).toFModuleData.faceMap c ≫
          (A n).toFModuleData.faceMap a := by
      rw [lim_face_π A ρ a, ← Category.assoc, lim_face_π A ρ c, Category.assoc]
    have r : (limData A ρ).faceMap d ≫ (limData A ρ).faceMap b ≫ limit.π (towF A ρ T) (op n) =
        limit.π (towF A ρ V) (op n) ≫ (A n).toFModuleData.faceMap d ≫
          (A n).toFModuleData.faceMap b := by
      rw [lim_face_π A ρ b, ← Category.assoc, lim_face_π A ρ d, Category.assoc]
    rw [Category.assoc, Category.assoc, l, r, (A n).face_face a b c d h1 h2 h3]
  prod_face_left {T X Y X' T'} d e d' e' h1 h2 := by
    rw [← tensorHom_id]
    refine tow_ext A ρ fun n => ?_
    have r : (limData A ρ).prodMap d' ≫ (limData A ρ).faceMap e' ≫
          limit.π (towF A ρ T) (op n) =
        (limit.π (towF A ρ X') (op n) ⊗ limit.π (towF A ρ Y) (op n)) ≫
          (A n).toFModuleData.prodMap d' ≫ (A n).toFModuleData.faceMap e' := by
      rw [lim_face_π A ρ e', ← Category.assoc, lim_prod_π A ρ d', Category.assoc]
    rw [Category.assoc, Category.assoc, r, lim_prod_π A ρ d]
    refine (LiftData.glue_left _ _ _ _ _ _ (lim_face_π A ρ e n)).trans ?_
    refine congrArg (fun z => _ ≫ z) ?_
    exact (congrArg (fun z => z ≫ (A n).toFModuleData.prodMap d) (tensorHom_id _ _)).trans
      ((A n).prod_face_left d e d' e' h1 h2)
  prod_face_right {T X Y Y' T'} d e d' e' h1 h2 := by
    rw [← id_tensorHom]
    refine tow_ext A ρ fun n => ?_
    have r : (limData A ρ).prodMap d' ≫ (limData A ρ).faceMap e' ≫
          limit.π (towF A ρ T) (op n) =
        (limit.π (towF A ρ X) (op n) ⊗ limit.π (towF A ρ Y') (op n)) ≫
          (A n).toFModuleData.prodMap d' ≫ (A n).toFModuleData.faceMap e' := by
      rw [lim_face_π A ρ e', ← Category.assoc, lim_prod_π A ρ d', Category.assoc]
    rw [Category.assoc, Category.assoc, r, lim_prod_π A ρ d]
    refine (LiftData.glue_right _ _ _ _ _ _ (lim_face_π A ρ e n)).trans ?_
    refine congrArg (fun z => _ ≫ z) ?_
    exact (congrArg (fun z => z ≫ (A n).toFModuleData.prodMap d) (id_tensorHom _ _)).trans
      ((A n).prod_face_right d e d' e' h1 h2)

/-- The projection of the limit onto a level. -/
def limProj (n : ℕ) : TMor (Reindex.idR P) (limMod A ρ) (A n) where
  app t := limit.π (towF A ρ t) (op n)
  prod d := lim_prod_π A ρ d n
  face d := lim_face_π A ρ d n

/-! ## Maps of the limit -/

section Map

variable {τ : Reindex P} (φ : ∀ n, TMor τ (A n) (A n))
  (h : ∀ (n : ℕ) (t : FlowTriple P),
    (φ (n + 1)).app t ≫ (ρ n).app (τ.tri t) = (ρ n).app t ≫ (φ n).app t)

def limApp (t : FlowTriple P) : limit (towF A ρ t) ⟶ limit (towF A ρ (τ.tri t)) :=
  towLift A ρ (fun n => limit.π (towF A ρ t) (op n) ≫ (φ n).app t) (fun n => by
    rw [Category.assoc, h, ← Category.assoc, tow_w])

theorem limApp_π (t : FlowTriple P) (n : ℕ) :
    limApp A ρ φ h t ≫ limit.π (towF A ρ (τ.tri t)) (op n) =
      limit.π (towF A ρ t) (op n) ≫ (φ n).app t :=
  towLift_π A ρ _ _ n

def limMap : TMor τ (limMod A ρ) (limMod A ρ) where
  app t := limApp A ρ φ h t
  prod {T X Y} d := by
    refine tow_ext A ρ fun n => ?_
    change ((limData A ρ).prodMap d ≫ limApp A ρ φ h T) ≫ limit.π (towF A ρ (τ.tri T)) (op n) =
      ((limApp A ρ φ h X ⊗ limApp A ρ φ h Y) ≫ (limData A ρ).prodMap (τ.prodDatum d)) ≫
        limit.π (towF A ρ (τ.tri T)) (op n)
    have l : (limData A ρ).prodMap d ≫ limit.π (towF A ρ T) (op n) ≫ (φ n).app T =
        (limit.π (towF A ρ X) (op n) ⊗ limit.π (towF A ρ Y) (op n)) ≫
          ((φ n).app X ⊗ (φ n).app Y) ≫ (A n).toFModuleData.prodMap (τ.prodDatum d) := by
      rw [← Category.assoc, lim_prod_π A ρ d, Category.assoc, (φ n).prod d]
    rw [Category.assoc, Category.assoc, limApp_π, l, lim_prod_π A ρ (τ.prodDatum d),
      ← Category.assoc, ← Category.assoc, ← tensor_comp, ← tensor_comp, limApp_π, limApp_π]
  face {T X} d := by
    refine tow_ext A ρ fun n => ?_
    change ((limData A ρ).faceMap d ≫ limApp A ρ φ h T) ≫ limit.π (towF A ρ (τ.tri T)) (op n) =
      (limApp A ρ φ h X ≫ (limData A ρ).faceMap (τ.faceDatum d)) ≫
        limit.π (towF A ρ (τ.tri T)) (op n)
    have l : (limData A ρ).faceMap d ≫ limit.π (towF A ρ T) (op n) ≫ (φ n).app T =
        limit.π (towF A ρ X) (op n) ≫ (φ n).app X ≫
          (A n).toFModuleData.faceMap (τ.faceDatum d) := by
      rw [← Category.assoc, lim_face_π A ρ d, Category.assoc, (φ n).face d]
    rw [Category.assoc, Category.assoc, limApp_π, l, lim_face_π A ρ (τ.faceDatum d),
      ← Category.assoc (limApp A ρ φ h X), limApp_π, Category.assoc]

end Map

end ImplicitAtlas.Full.FA.CofibrantExists.Solve
end

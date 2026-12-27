import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Support

/-!
# The relative exterior product as a map of sheaves (Pardon (6.3.3))

The external tensor product of the relative virtual cochains of the two factors has value
`F₁ (p₁ K) ⊗ F₂ (p₂ K)` on a compact set `K`, and the map is (6.3.1) followed by the restriction to
`K` (J. Pardon, arXiv:1309.2370v6, §6.3).  On a product `K₁ × K₂` with an empty factor both
`(p₁ K) × (p₂ K)` and `K₁ × K₂` give zero complexes, since the relative chains over the empty set
vanish.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Sheaf

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open scoped TensorProduct DirectSum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

section Zero

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R)

/-- The relative virtual cochains over the empty set vanish. -/
theorem virtualRel_eq_zero_of_empty (K : KSet X) (hK : K.1 = ∅) (q : ℤ)
    (x : ((virtualRel A R hA).obj K).X q) : x = 0 :=
  VA.StratumTotal.flagSum_eq_zero
    (fun a b _ m y => VirtualCycle.StratumTotal.partialRel_eq_zero_of_supp A R a b K m
      (fun p hp => by
        obtain ⟨-, z, hz, -⟩ := hp
        rw [hK] at hz
        exact hz) y) q x

end Zero

section Tensor

variable {R : Type} [CommRing R]

theorem tensorCx_eq_zero_left (A B : HA.ComplexOf R) (hA : ∀ i (a : A.X i), a = 0) (n : ℤ)
    (x : (HA.tensorCx A B).X n) : x = 0 := by
  change HA.tensorTerm A B n at x
  change x = (0 : HA.tensorTerm A B n)
  have key : ∀ (ij : HA.TensorIdx n) (t : A.X ij.1.1 ⊗[R] B.X ij.1.2), t = 0 := by
    intro ij t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [hA _ a, TensorProduct.zero_tmul]
    | add s t hs ht => rw [hs, ht, add_zero]
  refine DFinsupp.ext fun ij => ?_
  exact key ij _

theorem tensorCx_eq_zero_right (A B : HA.ComplexOf R) (hB : ∀ i (b : B.X i), b = 0) (n : ℤ)
    (x : (HA.tensorCx A B).X n) : x = 0 := by
  change HA.tensorTerm A B n at x
  change x = (0 : HA.tensorTerm A B n)
  have key : ∀ (ij : HA.TensorIdx n) (t : A.X ij.1.1 ⊗[R] B.X ij.1.2), t = 0 := by
    intro ij t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [hB _ b, TensorProduct.tmul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  refine DFinsupp.ext fun ij => ?_
  exact key ij _

/-- Two maps between complexes all of whose terms vanish are inverse to each other. -/
theorem isIso_of_eq_zero {C D : HA.ComplexOf R} (hC : ∀ n (x : C.X n), x = 0)
    (hD : ∀ n (x : D.X n), x = 0) (f : C ⟶ D) : IsIso f := by
  refine ⟨⟨0, ?_, ?_⟩⟩
  · refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [hC n x, map_zero, map_zero]
  · refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [hD n x, map_zero, map_zero]

theorem isIso_tensorMap {A A' B B' : HA.ComplexOf R} (f : A ⟶ A') (g : B ⟶ B') [IsIso f]
    [IsIso g] : IsIso (HA.tensorMap f g) := by
  refine ⟨⟨HA.tensorMap (inv f) (inv g), ?_, ?_⟩⟩
  · rw [← HA.tensorMap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, HA.tensorMap_id]
  · rw [← HA.tensorMap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, HA.tensorMap_id]

theorem isIso_res_of_eq {Y : Type} [TopologicalSpace Y] (F : HA.KComplex R Y) (K L : KSet Y)
    (h : L.1 ⊆ K.1) (e : L = K) : IsIso (F.res K L h) := by
  subst e
  rw [F.res_id]
  infer_instance

end Tensor

section Sheaf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def fstK (K : KSet (X × Y)) : KSet X := ⟨Prod.fst '' K.1, K.2.image continuous_fst⟩

def sndK (K : KSet (X × Y)) : KSet Y := ⟨Prod.snd '' K.1, K.2.image continuous_snd⟩

theorem fstK_mono {K L : KSet (X × Y)} (h : L.1 ⊆ K.1) : (fstK L).1 ⊆ (fstK K).1 :=
  Set.image_subset _ h

theorem sndK_mono {K L : KSet (X × Y)} (h : L.1 ⊆ K.1) : (sndK L).1 ⊆ (sndK K).1 :=
  Set.image_subset _ h

theorem subset_prodK (K : KSet (X × Y)) : K.1 ⊆ (productSupport (fstK K) (sndK K)).1 :=
  fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩

theorem fstK_prod_subset (K : KSet X) (L : KSet Y) : (fstK (productSupport K L)).1 ⊆ K.1 := by
  rintro _ ⟨p, hp, rfl⟩
  exact hp.1

theorem sndK_prod_subset (K : KSet X) (L : KSet Y) : (sndK (productSupport K L)).1 ⊆ L.1 := by
  rintro _ ⟨p, hp, rfl⟩
  exact hp.2

variable {R : Type} [CommRing R]

/-- The external tensor product of two K-complexes, before the identification on products. -/
def extObj (F₁ : HA.KComplex R X) (F₂ : HA.KComplex R Y) : HA.KComplex R (X × Y) where
  obj K := HA.tensorCx (F₁.obj (fstK K)) (F₂.obj (sndK K))
  res K L h := HA.tensorMap (F₁.res (fstK K) (fstK L) (fstK_mono h))
    (F₂.res (sndK K) (sndK L) (sndK_mono h))
  res_id K := by
    dsimp only
    rw [F₁.res_id, F₂.res_id, HA.tensorMap_id]
  res_comp K L M h g := by
    dsimp only
    rw [← HA.tensorMap_comp, F₁.res_comp, F₂.res_comp]

/-- The restriction from the tensor product on `K₁ × K₂` to the value of `extObj`. -/
def toExt (F₁ : HA.KComplex R X) (F₂ : HA.KComplex R Y) (K₁ : KSet X) (K₂ : KSet Y) :
    HA.tensorCx (F₁.obj K₁) (F₂.obj K₂) ⟶ (extObj F₁ F₂).obj (productSupport K₁ K₂) :=
  HA.tensorMap (F₁.res K₁ _ (fstK_prod_subset K₁ K₂)) (F₂.res K₂ _ (sndK_prod_subset K₁ K₂))

theorem toExt_res (F₁ : HA.KComplex R X) (F₂ : HA.KComplex R Y) ⦃K₁ L₁ : KSet X⦄
    (h₁ : L₁.1 ⊆ K₁.1) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.1 ⊆ K₂.1) :
    toExt F₁ F₂ K₁ K₂ ≫ (extObj F₁ F₂).res (productSupport K₁ K₂) (productSupport L₁ L₂)
        (productSupport_mono h₁ h₂) =
      HA.tensorMap (F₁.res K₁ L₁ h₁) (F₂.res K₂ L₂ h₂) ≫ toExt F₁ F₂ L₁ L₂ := by
  unfold toExt extObj
  dsimp only
  rw [← HA.tensorMap_comp, ← HA.tensorMap_comp, F₁.res_comp, F₂.res_comp, F₁.res_comp,
    F₂.res_comp]

theorem isIso_toExt (F₁ : HA.KComplex R X) (F₂ : HA.KComplex R Y)
    (h₁ : ∀ K : KSet X, K.1 = ∅ → ∀ q (x : (F₁.obj K).X q), x = 0)
    (h₂ : ∀ K : KSet Y, K.1 = ∅ → ∀ q (x : (F₂.obj K).X q), x = 0) (K₁ : KSet X) (K₂ : KSet Y) :
    IsIso (toExt F₁ F₂ K₁ K₂) := by
  by_cases h : K₁.1.Nonempty ∧ K₂.1.Nonempty
  · have e₁ : fstK (productSupport K₁ K₂) = K₁ := Subtype.ext (Set.fst_image_prod _ h.2)
    have e₂ : sndK (productSupport K₁ K₂) = K₂ := Subtype.ext (Set.snd_image_prod h.1 _)
    have := isIso_res_of_eq F₁ K₁ _ (fstK_prod_subset K₁ K₂) e₁
    have := isIso_res_of_eq F₂ K₂ _ (sndK_prod_subset K₁ K₂) e₂
    exact isIso_tensorMap _ _
  · have hp : (productSupport K₁ K₂).1 = ∅ := by
      refine Set.eq_empty_of_forall_not_mem fun p hp => h ⟨⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩⟩
    have hfst : (fstK (productSupport K₁ K₂)).1 = ∅ := by
      show Prod.fst '' (productSupport K₁ K₂).1 = ∅
      rw [hp, Set.image_empty]
    refine isIso_of_eq_zero (fun n x => ?_)
      (fun n x => tensorCx_eq_zero_left _ _ (h₁ _ hfst) n x) _
    rcases not_and_or.1 h with h' | h'
    · exact tensorCx_eq_zero_left _ _ (h₁ _ (Set.not_nonempty_iff_eq_empty.1 h')) n x
    · exact tensorCx_eq_zero_right _ _ (h₂ _ (Set.not_nonempty_iff_eq_empty.1 h')) n x

end Sheaf

/-- **Pardon (6.3.3)**: the relative exterior product induces a map of sheaves
`p₁* o_{X₁} ⊗ p₂* o_{X₂} → o_{X₁ × X₂}`. -/
theorem proved :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
      (T : RelativeExteriorProduct A B P hA hB hP),
    RelativeExteriorProductSheafStatement A B P hA hB hP T := by
  intro X Y _ _ _ _ _ _ ι κ _ _ _ _ d e A B R _ hA hB P hP T
  have hiso : ∀ (K₁ : KSet X) (K₂ : KSet Y),
      IsIso (toExt (virtualRel A R hA) (virtualRel B R hB) K₁ K₂) := fun K₁ K₂ =>
    isIso_toExt _ _ (virtualRel_eq_zero_of_empty A R hA) (virtualRel_eq_zero_of_empty B R hB)
      K₁ K₂
  refine ⟨
    { ext :=
        { obj := extObj (virtualRel A R hA) (virtualRel B R hB)
          iso := fun K₁ K₂ =>
            have := hiso K₁ K₂
            (asIso (toExt (virtualRel A R hA) (virtualRel B R hB) K₁ K₂)).symm
          iso_naturality := ?_ }
      app :=
        { app := fun K => T.rel (fstK K) (sndK K) ≫
            (virtualRel P R hP).res (productSupport (fstK K) (sndK K)) K (subset_prodK K)
          naturality := ?_ }
      app_prod := ?_ }⟩
  · intro K₁ L₁ h₁ K₂ L₂ h₂
    have := hiso K₁ K₂
    have := hiso L₁ L₂
    simp only [Iso.symm_hom, asIso_inv]
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact toExt_res _ _ h₁ h₂
  · intro K L h
    show HA.tensorMap ((virtualRel A R hA).res (fstK K) (fstK L) (fstK_mono h))
          ((virtualRel B R hB).res (sndK K) (sndK L) (sndK_mono h)) ≫
        T.rel (fstK L) (sndK L) ≫ (virtualRel P R hP).res _ L (subset_prodK L) =
      (T.rel (fstK K) (sndK K) ≫ (virtualRel P R hP).res _ K (subset_prodK K)) ≫
        (virtualRel P R hP).res K L h
    rw [← Category.assoc, T.rel_restrict (fstK_mono h) (sndK_mono h), Category.assoc,
      Category.assoc, (virtualRel P R hP).res_comp, (virtualRel P R hP).res_comp]
  · intro K₁ K₂
    have := hiso K₁ K₂
    show T.rel (fstK (productSupport K₁ K₂)) (sndK (productSupport K₁ K₂)) ≫
          (virtualRel P R hP).res _ (productSupport K₁ K₂) (subset_prodK _) =
        inv (toExt (virtualRel A R hA) (virtualRel B R hB) K₁ K₂) ≫ T.rel K₁ K₂
    rw [IsIso.eq_inv_comp]
    unfold toExt
    rw [← Category.assoc, T.rel_restrict (fstK_prod_subset K₁ K₂) (sndK_prod_subset K₁ K₂),
      Category.assoc, (virtualRel P R hP).res_comp, (virtualRel P R hP).res_id, Category.comp_id]

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Sheaf

end

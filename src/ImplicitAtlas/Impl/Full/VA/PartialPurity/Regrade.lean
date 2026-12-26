import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Degreewise facts about the regrading `C_n ↦ degree m - n`. -/

open CategoryTheory Limits HomologicalComplex
noncomputable section

namespace ImplicitAtlas.Full.VA.PartialPurity

open ImplicitAtlas.Full ImplicitAtlas.Full.HA

set_option maxHeartbeats 1000000

variable {R : Type} [CommRing R] {K L M : ChainComplex (ModuleCat.{0} R) ℕ}

theorem subsingleton_of_isZero_mod (X : ModuleCat.{0} R) (h : IsZero X) : Subsingleton X :=
  ⟨fun a b => by
    have e : 𝟙 X = (0 : X ⟶ X) := h.eq_of_src _ _
    have ha : a = 0 := by simpa using congrArg (fun f : X ⟶ X => f.hom a) e
    have hb : b = 0 := by simpa using congrArg (fun f : X ⟶ X => f.hom b) e
    rw [ha, hb]⟩

theorem iso_hom_inv {X Y : ModuleCat.{0} R} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  have := congrArg (fun f : Y ⟶ Y => f.hom y) e.inv_hom_id
  simpa using this

theorem regrade_isZero (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (i : ℤ)
    (h : ∀ n : ℕ, m - (n : ℤ) ≠ i) : IsZero (((regradeFunctor R m).obj K).X i) :=
  K.isZero_extend_X (chainIndex m) i h

theorem regrade_subsingleton (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (i : ℤ)
    (h : ¬ ∃ n : ℕ, m - (n : ℤ) = i) : Subsingleton (((regradeFunctor R m).obj K).X i) :=
  subsingleton_of_isZero_mod _ (regrade_isZero m K i (fun n e => h ⟨n, e⟩))

/-- The degree `i = m - n` identification. -/
def rIso (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (i : ℤ) (h : m - (n : ℤ) = i) :
    ((regradeFunctor R m).obj K).X i ≅ K.X n :=
  K.extendXIso (chainIndex m) h

theorem rIso_map (m : ℤ) (f : K ⟶ L) (n : ℕ) (i : ℤ) (h : m - (n : ℤ) = i)
    (x : ((regradeFunctor R m).obj K).X i) :
    (rIso m L n i h).hom (((regradeFunctor R m).map f).f i x) = f.f n ((rIso m K n i h).hom x) := by
  have e : ((regradeFunctor R m).map f).f i =
      (rIso m K n i h).hom ≫ f.f n ≫ (rIso m L n i h).inv :=
    HomologicalComplex.extendMap_f f (chainIndex m) h
  rw [e, ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact iso_hom_inv _ _

theorem rIso_d (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (i j : ℤ)
    (hi : m - ((k + 1 : ℕ) : ℤ) = i) (hj : m - (k : ℤ) = j)
    (x : ((regradeFunctor R m).obj K).X i) :
    (rIso m K k j hj).hom (((regradeFunctor R m).obj K).d i j x) =
      K.d (k + 1) k ((rIso m K (k + 1) i hi).hom x) := by
  have e : ((regradeFunctor R m).obj K).d i j =
      (rIso m K (k + 1) i hi).hom ≫ K.d (k + 1) k ≫ (rIso m K k j hj).inv :=
    K.extend_d_eq (chainIndex m) hi hj
  rw [e, ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact iso_hom_inv _ _

theorem rIso_hom_injective (m : ℤ) (n : ℕ) (i : ℤ) (h : m - (n : ℤ) = i) :
    Function.Injective (rIso m K n i h).hom :=
  (rIso m K n i h).toLinearEquiv.injective

theorem regrade_injective (m : ℤ) (f : K ⟶ L) (hf : ∀ n, Function.Injective (f.f n)) (i : ℤ) :
    Function.Injective (((regradeFunctor R m).map f).f i) := by
  intro x y hxy
  by_cases h : ∃ n : ℕ, m - (n : ℤ) = i
  · obtain ⟨n, hn⟩ := h
    apply rIso_hom_injective m n i hn
    apply hf n
    rw [← rIso_map m f, ← rIso_map m f, hxy]
  · have := regrade_subsingleton m K i h
    exact Subsingleton.elim _ _

theorem regrade_surjective (m : ℤ) (f : K ⟶ L) (hf : ∀ n, Function.Surjective (f.f n)) (i : ℤ) :
    Function.Surjective (((regradeFunctor R m).map f).f i) := by
  intro y
  by_cases h : ∃ n : ℕ, m - (n : ℤ) = i
  · obtain ⟨n, hn⟩ := h
    obtain ⟨x, hx⟩ := hf n ((rIso m L n i hn).hom y)
    refine ⟨(rIso m K n i hn).inv x, rIso_hom_injective m n i hn ?_⟩
    rw [rIso_map, iso_hom_inv, hx]
  · have := regrade_subsingleton m L i h
    exact ⟨0, Subsingleton.elim _ _⟩

theorem regrade_exact (m : ℤ) (f : K ⟶ L) (g : L ⟶ M)
    (hf : ∀ n x, g.f n x = 0 → ∃ x0, f.f n x0 = x) (i : ℤ)
    (x : ((regradeFunctor R m).obj L).X i) (hx : ((regradeFunctor R m).map g).f i x = 0) :
    ∃ x0, ((regradeFunctor R m).map f).f i x0 = x := by
  by_cases h : ∃ n : ℕ, m - (n : ℤ) = i
  · obtain ⟨n, hn⟩ := h
    obtain ⟨x0, hx0⟩ := hf n ((rIso m L n i hn).hom x) (by
      rw [← rIso_map, hx, map_zero])
    refine ⟨(rIso m K n i hn).inv x0, rIso_hom_injective m n i hn ?_⟩
    rw [rIso_map, iso_hom_inv, hx0]
  · have := regrade_subsingleton m L i h
    exact ⟨0, Subsingleton.elim _ _⟩

theorem regrade_comp_zero (m : ℤ) (f : K ⟶ L) (g : L ⟶ M)
    (h : ∀ n x, g.f n (f.f n x) = 0) (i : ℤ) (x : ((regradeFunctor R m).obj K).X i) :
    ((regradeFunctor R m).map g).f i (((regradeFunctor R m).map f).f i x) = 0 := by
  by_cases hn : ∃ n : ℕ, m - (n : ℤ) = i
  · obtain ⟨n, hn⟩ := hn
    apply rIso_hom_injective m n i hn
    rw [rIso_map, rIso_map, h, map_zero]
  · have := regrade_subsingleton m M i hn
    exact Subsingleton.elim _ _

/-- A quasi-isomorphism of chain complexes stays one after regrading. -/
theorem regrade_bijective (m : ℤ) (f : K ⟶ L)
    (h : ∀ n, Function.Bijective (homologyMap f n)) (q : ℤ) :
    Function.Bijective (homologyMap ((regradeFunctor R m).map f) q) := by
  have : QuasiIso f := ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap f n).2
    ((ConcreteCategory.isIso_iff_bijective _).2 (h n))⟩
  have : QuasiIso (extendMap f (chainIndex m)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _ f (chainIndex m)).2 inferInstance
  have hq : QuasiIsoAt (extendMap f (chainIndex m)) q := inferInstance
  rw [quasiIsoAt_iff_isIso_homologyMap] at hq
  exact (ConcreteCategory.isIso_iff_bijective _).1 hq

open Classical in
/-- Changing the regrading degree by `j` shifts degrees by `j`. -/
def rShift (m j : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (i i' : ℤ) (h : i + j = i') :
    ((regradeFunctor R m).obj K).X i ≃ₗ[R] ((regradeFunctor R (m + j)).obj K).X i' :=
  if hn : ∃ n : ℕ, m - (n : ℤ) = i then
    ((rIso m K hn.choose i hn.choose_spec) ≪≫ (rIso (m + j) K hn.choose i' (by
      have := hn.choose_spec
      omega)).symm).toLinearEquiv
  else
    ((regrade_isZero m K i (fun n e => hn ⟨n, e⟩)).iso (regrade_isZero (m + j) K i' (fun n e =>
      hn ⟨n, by omega⟩))).toLinearEquiv

open Classical in
theorem rShift_apply (m j : ℤ) (n : ℕ) (i i' : ℤ) (h : i + j = i') (hn : m - (n : ℤ) = i)
    (x : ((regradeFunctor R m).obj K).X i) :
    (rIso (m + j) K n i' (by omega)).hom (rShift m j K i i' h x) = (rIso m K n i hn).hom x := by
  have hex : ∃ n : ℕ, m - (n : ℤ) = i := ⟨n, hn⟩
  have key : ∀ (k : ℕ) (hk : m - (k : ℤ) = i), k = n →
      (rIso (m + j) K n i' (by omega)).hom
        (((rIso m K k i hk) ≪≫ (rIso (m + j) K k i' (by omega)).symm).toLinearEquiv x) =
      (rIso m K n i hn).hom x := by
    rintro k hk rfl
    exact iso_hom_inv (rIso (m + j) K k i' (by omega)) _
  unfold rShift
  rw [dif_pos hex]
  exact key hex.choose hex.choose_spec (by
    have := hex.choose_spec
    omega)

theorem rShift_d (m j : ℤ) (i i' : ℤ) (h : i + j = i') (x : ((regradeFunctor R m).obj K).X i) :
    rShift m j K (i + 1) (i' + 1) (by omega) (((regradeFunctor R m).obj K).d i (i + 1) x) =
      ((regradeFunctor R (m + j)).obj K).d i' (i' + 1) (rShift m j K i i' h x) := by
  by_cases hi : ∃ n : ℕ, m - (n : ℤ) = i
  swap
  · have := regrade_subsingleton m K i hi
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
  obtain ⟨n, hn⟩ := hi
  rcases n with _ | k
  · have : Subsingleton (((regradeFunctor R (m + j)).obj K).X (i' + 1)) :=
      regrade_subsingleton (m + j) K (i' + 1) (by
        rintro ⟨n, e⟩
        push_cast at hn
        omega)
    exact Subsingleton.elim _ _
  have hk : m - (k : ℤ) = i + 1 := by push_cast at hn ⊢; omega
  apply rIso_hom_injective (m + j) k (i' + 1) (by omega)
  rw [rShift_apply m j k (i + 1) (i' + 1) (by omega) hk,
    rIso_d m K k i (i + 1) hn hk,
    rIso_d (m + j) K k i' (i' + 1) (by push_cast at hn ⊢; omega) (by omega),
    rShift_apply m j (k + 1) i i' h hn]

theorem rShift_map (m j : ℤ) (f : K ⟶ L) (i i' : ℤ) (h : i + j = i')
    (x : ((regradeFunctor R m).obj K).X i) :
    rShift m j L i i' h (((regradeFunctor R m).map f).f i x) =
      ((regradeFunctor R (m + j)).map f).f i' (rShift m j K i i' h x) := by
  by_cases hi : ∃ n : ℕ, m - (n : ℤ) = i
  swap
  · have := regrade_subsingleton m K i hi
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
  obtain ⟨n, hn⟩ := hi
  apply rIso_hom_injective (m + j) n i' (by omega)
  rw [rShift_apply m j n i i' h hn, rIso_map, rIso_map, rShift_apply m j n i i' h hn]

end ImplicitAtlas.Full.VA.PartialPurity

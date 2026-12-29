import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Stratum
import ImplicitAtlas.Impl.Full.FA.FlowFactorsFaceLift.Order
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Main
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Detect

/-! The strata below a face stratum of `T` are the face strata of the strata of `X`, and a
proper one lies below a second codimension one stratum of `T`. -/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryFace

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.CofibrantExists
open ImplicitAtlas.Full.FA.FlowFactors.ProdFaceAux

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} (W : FModule TopCat.{0} P)

/-- The face map on strata preserves and reflects the order. -/
theorem faceStratum_le_iff {T X : FlowTriple P} (d : FaceDatum T X) (b b' : FModule.Strata W X) :
    ImplicitAtlas.Full.FA.faceStratum W d b ≤ ImplicitAtlas.Full.FA.faceStratum W d b' ↔ b ≤ b' := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact insertVertex_le_iff T k h0 hn b.1 b'.1

/-- Every stratum of `T` below the face stratum is the face of a stratum of `X`. -/
theorem exists_faceStratum_eq {T X : FlowTriple P} (d : FaceDatum T X) (hX : W.Supp X)
    (a : FModule.Strata W T)
    (ha : a ≤ ImplicitAtlas.Full.FA.faceStratum W d (FModule.Strata.top W X hX)) :
    ∃ b : FModule.Strata W X, ImplicitAtlas.Full.FA.faceStratum W d b = a := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  have ha' : a.1 ≤ CofibrantExists.faceStratum (t := T) k h0 hn := ha
  obtain ⟨e⟩ := (le_def _ _).mp ha'
  let y := fun i => word e i
  have hm : (CofibrantExists.faceStratum (t := T) k h0 hn).m = 1 := rfl
  let i0 : Fin (CofibrantExists.faceStratum (t := T) k h0 hn).m := ⟨0, by omega⟩
  have hXf : T.omit k h0 hn = (CofibrantExists.faceStratum (t := T) k h0 hn).factor i0 :=
    (faceStratum_factor k h0 hn i0).symm
  let y' : FlowFactors (T.omit k h0 hn) := cast (congrArg FlowFactors hXf.symm) (y i0)
  let w := insertVertex T k h0 hn y'
  have hw : w ≤ CofibrantExists.faceStratum (t := T) k h0 hn :=
    insertVertex_mono (FlowFactors.le_top y')
  obtain ⟨e'⟩ := (le_def _ _).mp hw
  have hell : w.ell = (y i0).ell := insertC_ell T k h0 hn hXf (y i0)
  have hmm : w.m = (y i0).m := insertC_m T k h0 hn hXf (y i0)
  have vert : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i0).ell + 1)), r.val = r'.val →
      w.j r = ((CofibrantExists.faceStratum (t := T) k h0 hn).pos i0).emb ((y i0).j r') := by
    intro r r' h
    apply Fin.ext
    rw [faceStratum_pos]
    rcases insertC_j T k h0 hn hXf (y i0) r r' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h2]; exact h1
    · rw [if_neg (not_lt.mpr h2)]; exact h1
  have brk : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i0).m + 1)), r.val = r'.val →
      bp w r = shift i0 (bp (y i0) r') := by
    intro r r' h
    refine Prod.ext ?_ (insertC_label T k h0 hn hXf (y i0) r r' h)
    exact vert _ _ (insertC_a T k h0 hn hXf (y i0) r r' h)
  have hi : ∀ i : Fin (CofibrantExists.faceStratum (t := T) k h0 hn).m, i = i0 := fun i =>
    Fin.ext (by have := i.isLt; show i.val = 0; omega)
  have hwords : ∀ i, word e' i = word e i := by
    intro i
    refine word_eq_of_sets e' y ?_ ?_ ?_ ?_ i
    · intro i k'
      obtain rfl := hi i
      exact ⟨⟨k'.val, by have := k'.isLt; omega⟩, vert _ _ rfl⟩
    · intro r
      exact ⟨i0, ⟨r.val, by have := r.isLt; omega⟩, vert _ _ rfl⟩
    · intro i k'
      obtain rfl := hi i
      exact ⟨⟨k'.val, by have := k'.isLt; omega⟩, brk _ _ rfl⟩
    · intro r
      exact ⟨i0, ⟨r.val, by have := r.isLt; omega⟩, brk _ _ rfl⟩
  have haw : a.1 = w :=
    le_antisymm (le_of_word e e' fun i => (hwords i).ge) (le_of_word e' e fun i => (hwords i).le)
  have hsupp : ∀ i, W.Supp (w.factor i) := by
    rw [← haw]
    exact a.2
  refine ⟨⟨y', fun j => (insertVertex_factor_eq T k h0 hn y' j) ▸ hsupp j⟩, ?_⟩
  exact Subtype.ext haw.symm

end ImplicitAtlas.Full.FA.AugBoundaryFace
end

/-! Components of total cochains of a homotopy diagram on a single strict flag, their behaviour
under the standard maps, and the component of a total differential on a saturated flag. -/

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryFace

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedFlow

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

/-- The component of a total cochain on the strict flag `σ`. -/
def flagComp (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p) :
    flagSum G q →ₗ[R] (flagValue G σ).X (q + (p : ℤ)) :=
  (DirectSum.component R (BarFlag S p) (fun τ => (flagValue G τ).X (q + (p : ℤ))) σ).comp
    (DirectSum.component R ℕ (fun k => flagColumn G k (q + (k : ℤ))) p)

/-- The inclusion of the term of a flag. -/
def flagGen (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p) :
    (flagValue G σ).X (q + (p : ℤ)) →ₗ[R] flagSum G q :=
  (flagSumIn G p q).comp (flagIn G p (q + (p : ℤ)) σ)

theorem flagGen_apply (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p)
    (x : (flagValue G σ).X (q + (p : ℤ))) :
    flagGen G q p σ x = flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) := rfl

theorem flagGen_ext {M : Type} [AddCommGroup M] [Module R M] {G : Diagram R S} {q : ℤ}
    {u v : flagSum G q →ₗ[R] M}
    (h : ∀ (p : ℕ) (σ : BarFlag S p) (x : (flagValue G σ).X (q + (p : ℤ))),
      u (flagGen G q p σ x) = v (flagGen G q p σ x)) : u = v :=
  flagSum_linearMap_ext h

theorem flagComp_gen_self (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p)
    (x : (flagValue G σ).X (q + (p : ℤ))) : flagComp G q p σ (flagGen G q p σ x) = x := by
  simp only [flagComp, flagGen, flagSumIn, flagIn, LinearMap.comp_apply,
    DirectSum.component.lof_self]

theorem flagComp_gen_len {G : Diagram R S} {q : ℤ} {p p' : ℕ} (σ : BarFlag S p)
    (τ : BarFlag S p') (hp : p' ≠ p) (x : (flagValue G τ).X (q + (p' : ℤ))) :
    flagComp G q p σ (flagGen G q p' τ x) = 0 := by
  simp only [flagComp, flagGen, flagSumIn, flagIn, LinearMap.comp_apply,
    DirectSum.component.of, dif_neg hp, map_zero]

theorem flagComp_gen_ne {G : Diagram R S} {q : ℤ} {p : ℕ} (σ τ : BarFlag S p) (hτ : τ ≠ σ)
    (x : (flagValue G τ).X (q + (p : ℤ))) :
    flagComp G q p σ (flagGen G q p τ x) = 0 := by
  simp only [flagComp, flagGen, flagSumIn, flagIn, LinearMap.comp_apply,
    DirectSum.component.lof_self]
  rw [DirectSum.component.of, dif_neg hτ]

/-- The structure map from the term of a flag to the term of a flag inside its interval. -/
def flagMapTo (G : Diagram R S) {p p' : ℕ} (τ : BarFlag S p) (σ : BarFlag S p')
    (l : τ 0 ≤ σ 0) (r : σ (Fin.last p') ≤ τ (Fin.last p)) : flagValue G τ ⟶ flagValue G σ :=
  G.map (τ.monotone (Fin.zero_le _)) (σ.monotone (Fin.zero_le _)) l r

theorem flagFaceMap_eq_mapTo (G : Diagram R S) {p : ℕ} (τ : BarFlag S (p + 1)) (i : Fin (p + 2)) :
    flagFaceMap G τ i = flagMapTo G τ (flagFace τ i) (τ.monotone (Fin.zero_le _))
      (τ.monotone (Fin.le_last _)) := rfl

theorem castX_hom_f {C D : ComplexOf R} (f : C ⟶ D) {a b : ℤ} (e : a = b) (x : C.X a) :
    castX D e ((f.f a).hom x) = (f.f b).hom (castX C e x) := by
  subst e
  rfl

theorem castX_rfl (C : ComplexOf R) (a : ℤ) (x : C.X a) : castX C rfl x = x := rfl

theorem flagD_gen_zero (G : Diagram R S) (q : ℤ) (τ : BarFlag S 0)
    (z : (flagValue G τ).X (q + ((0 : ℕ) : ℤ))) :
    flagD G q (flagGen G q 0 τ z) = flagGen G (q + 1) 0 τ
      (((flagValue G τ).d (q + ((0 : ℕ) : ℤ)) (q + 1 + ((0 : ℕ) : ℤ))).hom z) := by
  rw [flagGen_apply, flagD_zero_in, flagInternal_in]
  rfl

theorem flagHStep_gen (G : Diagram R S) (p : ℕ) {a b : ℤ} (e : a = b) (τ : BarFlag S (p + 1))
    (z : (flagValue G τ).X a) :
    flagHStep G p e (flagIn G (p + 1) a τ z) =
      ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) • flagIn G p b (flagFace τ i)
        (castX (flagValue G (flagFace τ i)) e (((flagFaceMap G τ i).f a).hom z)) := by
  subst e
  show flagHorizontal G p a (flagIn G (p + 1) a τ z) = _
  rw [flagHorizontal_in]
  rfl

theorem flagD_gen_succ (G : Diagram R S) (q : ℤ) (m : ℕ) (τ : BarFlag S (m + 1))
    (z : (flagValue G τ).X (q + ((m + 1 : ℕ) : ℤ))) :
    flagD G q (flagGen G q (m + 1) τ z) =
      (∑ i : Fin (m + 2), ((-1 : R) ^ i.val) • flagGen G (q + 1) m (flagFace τ i)
        (castX (flagValue G (flagFace τ i)) (flag_succ_eq q m)
          (((flagFaceMap G τ i).f _).hom z))) +
      ((-1 : R) ^ (m + 1)) • flagGen G (q + 1) (m + 1) τ
        (((flagValue G τ).d (q + ((m + 1 : ℕ) : ℤ)) (q + 1 + ((m + 1 : ℕ) : ℤ))).hom z) := by
  rw [flagGen_apply, flagD_succ_in, flagHStep_gen, flagInternal_in, map_sum]
  simp only [map_smul]
  rfl

/-- On a flag which is a face of another flag, the component of that face of a generator. -/
theorem flagComp_gen_face {G : Diagram R S} {q : ℤ} {p : ℕ} (σ : BarFlag S p)
    (τ : BarFlag S (p + 1)) (i : Fin (p + 2)) (e : flagFace τ i = σ)
    (l : τ 0 ≤ σ 0) (r : σ (Fin.last p) ≤ τ (Fin.last (p + 1)))
    {a : ℤ} (ha : a = q + (p : ℤ)) (z : (flagValue G τ).X a) :
    flagComp G q p σ (flagGen G q p (flagFace τ i)
        (castX (flagValue G (flagFace τ i)) ha (((flagFaceMap G τ i).f a).hom z))) =
      (((flagMapTo G τ σ l r).f (q + (p : ℤ))).hom (castX (flagValue G τ) ha z)) := by
  subst e
  rw [flagComp_gen_self, castX_hom_f]
  rfl

/-- The component of a total differential on a flag `σ` which has a single coface besides the ones
inserting a new bottom vertex, the latter being annihilated. -/
theorem flagComp_flagD {G : Diagram R S} {M : Type} [AddCommGroup M] [Module R M] (q : ℤ) (p : ℕ)
    (σ : BarFlag S p) (τs : BarFlag S (p + 1)) (hτs : flagFace τs (Fin.last (p + 1)) = σ)
    (l : τs 0 ≤ σ 0) (r : σ (Fin.last p) ≤ τs (Fin.last (p + 1)))
    (Ψ : (flagValue G σ).X (q + 1 + (p : ℤ)) →ₗ[R] M)
    (hd : ∀ y : (flagValue G σ).X (q + (p : ℤ)),
      Ψ (((flagValue G σ).d (q + (p : ℤ)) (q + 1 + (p : ℤ))).hom y) = 0)
    (huniq : ∀ (τ : BarFlag S (p + 1)) (i : Fin (p + 2)), flagFace τ i = σ → i ≠ 0 →
      i = Fin.last (p + 1) ∧ τ = τs)
    (hzero : ∀ (τ : BarFlag S (p + 1)) (l' : τ 0 ≤ σ 0)
      (r' : σ (Fin.last p) ≤ τ (Fin.last (p + 1))), flagFace τ 0 = σ →
      ∀ y : (flagValue G τ).X (q + 1 + (p : ℤ)),
        Ψ (((flagMapTo G τ σ l' r').f (q + 1 + (p : ℤ))).hom y) = 0)
    (β : flagSum G q) :
    Ψ (flagComp G (q + 1) p σ (flagD G q β)) = ((-1 : R) ^ (p + 1)) •
      Ψ (((flagMapTo G τs σ l r).f (q + 1 + (p : ℤ))).hom
        (castX (flagValue G τs) (flag_succ_eq q p) (flagComp G q (p + 1) τs β))) := by
  let L : flagSum G q →ₗ[R] M := Ψ.comp ((flagComp G (q + 1) p σ).comp (flagD G q))
  let Rr : flagSum G q →ₗ[R] M := ((-1 : R) ^ (p + 1)) •
    (Ψ.comp (((flagMapTo G τs σ l r).f (q + 1 + (p : ℤ))).hom.comp
      ((castX (flagValue G τs) (flag_succ_eq q p)).comp (flagComp G q (p + 1) τs))))
  have key : L = Rr := by
    refine flagGen_ext fun m τ z => ?_
    show Ψ (flagComp G (q + 1) p σ (flagD G q (flagGen G q m τ z))) = ((-1 : R) ^ (p + 1)) •
      Ψ (((flagMapTo G τs σ l r).f (q + 1 + (p : ℤ))).hom
        (castX (flagValue G τs) (flag_succ_eq q p) (flagComp G q (p + 1) τs (flagGen G q m τ z))))
    by_cases h1 : m = p + 1
    · subst h1
      rw [flagD_gen_succ, map_add, map_sum, map_add, map_sum, map_smul (flagComp G (q + 1) p σ),
        flagComp_gen_len σ τ (by omega), smul_zero, map_zero, add_zero]
      by_cases hτ : τ = τs
      · subst τ
        rw [flagComp_gen_self]
        rw [Finset.sum_eq_single (Fin.last (p + 1))]
        · rw [map_smul, map_smul, flagComp_gen_face σ τs _ hτs l r]
          rfl
        · intro i _ hi
          by_cases e : flagFace τs i = σ
          · have i0 : i = 0 := by
              by_contra h
              exact hi (huniq _ _ e h).1
            subst i0
            rw [map_smul, map_smul, flagComp_gen_face σ τs _ e l r, hzero τs l r e, smul_zero]
          · rw [map_smul, map_smul, flagComp_gen_ne σ _ e, map_zero, smul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [flagComp_gen_ne τs τ hτ, map_zero, map_zero, map_zero, smul_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases e : flagFace τ i = σ
        · have i0 : i = 0 := by
            by_contra h
            exact hτ (huniq _ _ e h).2
          subst i0
          have l' : τ 0 ≤ σ 0 := by
            rw [← e]
            exact τ.monotone (Fin.zero_le _)
          have r' : σ (Fin.last p) ≤ τ (Fin.last (p + 1)) := by
            rw [← e]
            exact τ.monotone (Fin.le_last _)
          rw [map_smul, map_smul, flagComp_gen_face σ τ _ e l' r', hzero τ l' r' e, smul_zero]
        · rw [map_smul, map_smul, flagComp_gen_ne σ _ e, map_zero, smul_zero]
    · rw [flagComp_gen_len τs τ h1, map_zero, map_zero, map_zero, smul_zero]
      cases m with
      | zero =>
        rw [flagD_gen_zero]
        by_cases hp : (0 : ℕ) = p
        · subst hp
          by_cases e : τ = σ
          · subst τ
            rw [flagComp_gen_self]
            exact hd _
          · rw [flagComp_gen_ne σ τ e, map_zero]
        · rw [flagComp_gen_len σ τ hp, map_zero]
      | succ m =>
        have h2 : m ≠ p := fun h => h1 (by omega)
        rw [flagD_gen_succ, map_add, map_sum, map_add, map_sum]
        refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_) rfl).trans ?_
        · rw [map_smul, map_smul, flagComp_gen_len σ _ h2, map_zero, smul_zero]
        rw [zero_add, map_smul, map_smul]
        by_cases hp : m + 1 = p
        · subst hp
          by_cases e : τ = σ
          · subst τ
            rw [flagComp_gen_self, hd, smul_zero]
          · rw [flagComp_gen_ne σ τ e, map_zero, smul_zero]
        · rw [flagComp_gen_len σ τ hp, map_zero, smul_zero]
  exact LinearMap.congr_fun key β

/-- If no face of a flag other than the bottom one gives `σ`, the component of a total
differential on `σ` is annihilated. -/
theorem flagComp_flagD_eq_zero {G : Diagram R S} {M : Type} [AddCommGroup M] [Module R M]
    (q : ℤ) (p : ℕ) (σ : BarFlag S p)
    (Ψ : (flagValue G σ).X (q + 1 + (p : ℤ)) →ₗ[R] M)
    (hd : ∀ y : (flagValue G σ).X (q + (p : ℤ)),
      Ψ (((flagValue G σ).d (q + (p : ℤ)) (q + 1 + (p : ℤ))).hom y) = 0)
    (hnone : ∀ (τ : BarFlag S (p + 1)) (i : Fin (p + 2)), flagFace τ i = σ → i = 0)
    (hzero : ∀ (τ : BarFlag S (p + 1)) (l' : τ 0 ≤ σ 0)
      (r' : σ (Fin.last p) ≤ τ (Fin.last (p + 1))), flagFace τ 0 = σ →
      ∀ y : (flagValue G τ).X (q + 1 + (p : ℤ)),
        Ψ (((flagMapTo G τ σ l' r').f (q + 1 + (p : ℤ))).hom y) = 0)
    (β : flagSum G q) :
    Ψ (flagComp G (q + 1) p σ (flagD G q β)) = 0 := by
  let L : flagSum G q →ₗ[R] M := Ψ.comp ((flagComp G (q + 1) p σ).comp (flagD G q))
  have key : L = 0 := by
    refine flagGen_ext fun m τ z => ?_
    show Ψ (flagComp G (q + 1) p σ (flagD G q (flagGen G q m τ z))) = 0
    cases m with
    | zero =>
      rw [flagD_gen_zero]
      by_cases hp : (0 : ℕ) = p
      · subst hp
        by_cases e : τ = σ
        · subst τ
          rw [flagComp_gen_self]
          exact hd _
        · rw [flagComp_gen_ne σ τ e, map_zero]
      · rw [flagComp_gen_len σ τ hp, map_zero]
    | succ m =>
      rw [flagD_gen_succ, map_add, map_sum, map_add, map_sum]
      have h1 : ∑ i : Fin (m + 2), Ψ (flagComp G (q + 1) p σ (((-1 : R) ^ i.val) •
          flagGen G (q + 1) m (flagFace τ i) (castX (flagValue G (flagFace τ i)) (flag_succ_eq q m)
            (((flagFaceMap G τ i).f (q + ((m + 1 : ℕ) : ℤ))).hom z)))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, map_smul]
        by_cases hm : m = p
        · subst hm
          by_cases e : flagFace τ i = σ
          · have i0 := hnone τ i e
            subst i0
            have l' : τ 0 ≤ σ 0 := by
              rw [← e]
              exact τ.monotone (Fin.zero_le _)
            have r' : σ (Fin.last m) ≤ τ (Fin.last (m + 1)) := by
              rw [← e]
              exact τ.monotone (Fin.le_last _)
            rw [flagComp_gen_face σ τ _ e l' r', hzero τ l' r' e, smul_zero]
          · rw [flagComp_gen_ne σ _ e, map_zero, smul_zero]
        · rw [flagComp_gen_len σ _ hm, map_zero, smul_zero]
      rw [h1, zero_add, map_smul, map_smul]
      by_cases hp : m + 1 = p
      · subst hp
        by_cases e : τ = σ
        · subst τ
          rw [flagComp_gen_self, hd, smul_zero]
        · rw [flagComp_gen_ne σ τ e, map_zero, smul_zero]
      · rw [flagComp_gen_len σ τ hp, map_zero, smul_zero]
  exact LinearMap.congr_fun key β

theorem flagComp_vertexIncl_self (G : Diagram R S) (s : S) (q : ℤ) (y : (G.obj s s le_rfl).X q) :
    flagComp G q 0 (vertexFlag s) (vertexInclAux G s q y) =
      castX (flagValue G (vertexFlag s)) (by simp) y :=
  flagComp_gen_self G q 0 (vertexFlag s) _

theorem flagComp_vertexIncl_eq_zero (G : Diagram R S) (s : S) (q : ℤ) (y : (G.obj s s le_rfl).X q)
    (p : ℕ) (σ : BarFlag S p) (hσ : σ (Fin.last p) ≠ s) :
    flagComp G q p σ (vertexInclAux G s q y) = 0 := by
  change flagComp G q p σ (flagGen G q 0 (vertexFlag s)
    (castX (flagValue G (vertexFlag s)) (by simp) y)) = 0
  by_cases hp : 0 = p
  · subst hp
    refine flagComp_gen_ne σ (vertexFlag s) (fun h => hσ ?_) _
    rw [← h]
    rfl
  · exact flagComp_gen_len σ (vertexFlag s) hp _

theorem flagSumMap_gen {F G : Diagram R S} (u : DiagramHom F G) (q : ℤ) (p : ℕ) (τ : BarFlag S p)
    (z : (flagValue F τ).X (q + (p : ℤ))) :
    flagSumMap u q (flagGen F q p τ z) = flagGen G q p τ
      (((u.app (τ 0) (τ (Fin.last p)) (τ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom z) := by
  rw [flagGen_apply, flagSumMap_in, flagColumnMap_in]
  rfl

theorem flagComp_flagSumMap {F G : Diagram R S} (u : DiagramHom F G) (q : ℤ) (p : ℕ)
    (σ : BarFlag S p) (x : flagSum F q) :
    flagComp G q p σ (flagSumMap u q x) =
      ((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom
        (flagComp F q p σ x) := by
  have key : (flagComp G q p σ).comp (flagSumMap u q) =
      (((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom).comp
        (flagComp F q p σ) := by
    refine flagGen_ext fun m τ z => ?_
    change flagComp G q p σ (flagSumMap u q (flagGen F q m τ z)) =
      ((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom
        (flagComp F q p σ (flagGen F q m τ z))
    rw [flagSumMap_gen]
    by_cases hm : m = p
    · subst hm
      by_cases hτ : τ = σ
      · subst τ
        rw [flagComp_gen_self]
        exact congrArg _ (flagComp_gen_self F q m σ z).symm
      · rw [flagComp_gen_ne σ τ hτ, flagComp_gen_ne σ τ hτ, map_zero]
    · rw [flagComp_gen_len σ τ hm, flagComp_gen_len σ τ hm, map_zero]
  exact LinearMap.congr_fun key x

theorem flagShift_gen {F G : Diagram R S} (k : ℤ)
    (f : ∀ (a b : S) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) (p : ℕ) (τ : BarFlag S p) (z : (flagValue F τ).X (q + (p : ℤ))) :
    flagShift F G k f q q' hq (flagGen F q p τ z) = flagGen G q' p τ
      (f (τ 0) (τ (Fin.last p)) (τ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
        (by omega) z) :=
  flagShift_in k f q q' hq p τ z

theorem flagComp_flagShift {F G : Diagram R S} (k : ℤ)
    (f : ∀ (a b : S) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) (p : ℕ) (σ : BarFlag S p) (x : flagSum F q) :
    flagComp G q' p σ (flagShift F G k f q q' hq x) =
      f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
        (by omega) (flagComp F q p σ x) := by
  have key : (flagComp G q' p σ).comp (flagShift F G k f q q' hq) =
      (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
        (by omega)).comp (flagComp F q p σ) := by
    refine flagGen_ext fun m τ z => ?_
    change flagComp G q' p σ (flagShift F G k f q q' hq (flagGen F q m τ z)) =
      f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
        (by omega) (flagComp F q p σ (flagGen F q m τ z))
    rw [flagShift_gen]
    by_cases hm : m = p
    · subst hm
      by_cases hτ : τ = σ
      · subst τ
        rw [flagComp_gen_self]
        exact congrArg _ (flagComp_gen_self F q m σ z).symm
      · rw [flagComp_gen_ne σ τ hτ, flagComp_gen_ne σ τ hτ, map_zero]
    · rw [flagComp_gen_len σ τ hm, flagComp_gen_len σ τ hm, map_zero]
  exact LinearMap.congr_fun key x

section Reindex

variable {T : Type} [PartialOrder T] [Fintype T]

theorem reindexSum_gen (φ : S → T) (hφ : StrictMono φ) (G : Diagram R T) (q : ℤ) (p : ℕ)
    (τ : BarFlag S p) (z : (flagValue (comapDiagram φ hφ G) τ).X (q + (p : ℤ))) :
    reindexSum φ hφ G q (flagGen (comapDiagram φ hφ G) q p τ z) =
      flagGen G q p (pushFlag φ hφ τ) z := by
  rw [flagGen_apply, reindexSum_in, reindexColumn_in]
  rfl

omit [Fintype S] [Fintype T] in
theorem pushFlag_injective (φ : S → T) (hφ : StrictMono φ) (hinj : Function.Injective φ) {p : ℕ} :
    Function.Injective (pushFlag φ hφ (p := p)) := by
  intro σ τ h
  refine RelEmbedding.ext fun i => ?_
  have := congrArg (fun e : BarFlag T p => e i) h
  change φ (σ i) = φ (τ i) at this
  exact hinj this

theorem flagComp_reindexSum (φ : S → T) (hφ : StrictMono φ) (hinj : Function.Injective φ)
    (G : Diagram R T) (q : ℤ) (p : ℕ) (σ : BarFlag S p) (x : flagSum (comapDiagram φ hφ G) q) :
    flagComp G q p (pushFlag φ hφ σ) (reindexSum φ hφ G q x) =
      flagComp (comapDiagram φ hφ G) q p σ x := by
  have key : (flagComp G q p (pushFlag φ hφ σ)).comp (reindexSum φ hφ G q) =
      flagComp (comapDiagram φ hφ G) q p σ := by
    refine flagGen_ext fun m τ z => ?_
    simp only [LinearMap.comp_apply]
    rw [reindexSum_gen]
    by_cases hm : m = p
    · subst hm
      by_cases hτ : τ = σ
      · subst τ
        exact (flagComp_gen_self G q m (pushFlag φ hφ σ) z).trans
          (flagComp_gen_self (comapDiagram φ hφ G) q m σ z).symm
      · exact (flagComp_gen_ne (G := G) (pushFlag φ hφ σ) (pushFlag φ hφ τ)
          (fun h => hτ (pushFlag_injective φ hφ hinj h)) z).trans
          (flagComp_gen_ne (G := comapDiagram φ hφ G) σ τ hτ z).symm
    · exact (flagComp_gen_len (G := G) (pushFlag φ hφ σ) (pushFlag φ hφ τ) hm z).trans
        (flagComp_gen_len (G := comapDiagram φ hφ G) σ τ hm z).symm
  exact LinearMap.congr_fun key x

end Reindex

section Restrict

variable {V T : Type} [PartialOrder V] [Fintype V] [PartialOrder T] [Fintype T]

theorem inclSum_gen (F : Diagram R V) (e : T ↪o V) (q : ℤ) (p : ℕ) (σ : BarFlag T p)
    (x : (flagValue (restrictDiagram F e) σ).X (q + (p : ℤ))) :
    inclSum F e q (flagGen (restrictDiagram F e) q p σ x) = flagGen F q p (σ.trans e) x := by
  simp only [inclSum, flagGen, flagSumIn, flagIn, LinearMap.comp_apply, DirectSum.toModule_lof]
  rfl

theorem inclSum_eq_reindexSum (F : Diagram R V) (e : T ↪o V) (q : ℤ)
    (x : flagSum (restrictDiagram F e) q) :
    inclSum F e q x = reindexSum (⇑e) e.strictMono F q x := by
  have key : inclSum F e q = reindexSum (⇑e) e.strictMono F q := by
    refine flagGen_ext fun m τ z => ?_
    rw [inclSum_gen]
    exact (reindexSum_gen (⇑e) e.strictMono F q m τ z).symm
  exact LinearMap.congr_fun key x

theorem inclSum_flagD_comm (F : Diagram R V) (e : T ↪o V) (q : ℤ)
    (x : flagSum (restrictDiagram F e) q) :
    flagD F q (inclSum F e q x) = inclSum F e (q + 1) (flagD (restrictDiagram F e) q x) := by
  rw [inclSum_eq_reindexSum, inclSum_eq_reindexSum]
  exact reindexSum_comm (⇑e) e.strictMono F q x

theorem flagComp_inclSum (F : Diagram R V) (e : T ↪o V) (q : ℤ) (p : ℕ) (σ : BarFlag T p)
    (x : flagSum (restrictDiagram F e) q) :
    flagComp F q p (pushFlag (⇑e) e.strictMono σ) (inclSum F e q x) =
      flagComp (restrictDiagram F e) q p σ x := by
  rw [inclSum_eq_reindexSum]
  exact flagComp_reindexSum (⇑e) e.strictMono e.injective F q p σ x

theorem resInr_gen (F : Diagram R V) (P : V → Prop) (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a) (q : ℤ)
    (p : ℕ) (σ : BarFlag V p) (x : (flagValue F σ).X (q + (p : ℤ))) (h : P (σ (Fin.last p))) :
    resInr F P hP q (flagGen F q p σ x) =
      flagGen (restrictDiagram F (inP P)) q p
        (OrderEmbedding.ofStrictMono
          (fun i => (⟨σ i, hP (σ.monotone (Fin.le_last i)) h⟩ : {a // P a}))
          (fun _ _ hij => σ.strictMono hij)) x := by
  simp only [resInr, flagGen, flagSumIn, flagIn, LinearMap.comp_apply, DirectSum.toModule_lof]
  rw [dif_pos h]
  rfl

theorem resInr_inclSum_self (F : Diagram R V) (P : V → Prop)
    (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a) (q : ℤ) (x : flagSum (restrictDiagram F (inP P)) q) :
    resInr F P hP q (inclSum F (inP P) q x) = x := by
  have key : (resInr F P hP q).comp (inclSum F (inP P) q) = LinearMap.id := by
    refine flagGen_ext fun m τ z => ?_
    rw [LinearMap.comp_apply, inclSum_gen,
      resInr_gen F P hP q m (τ.trans (inP P)) z (τ (Fin.last m)).2]
    rfl
  exact LinearMap.congr_fun key x

end Restrict

end ImplicitAtlas.Full.FA.AugBoundaryFace

end


noncomputable section
open CategoryTheory
open scoped Classical DirectSum TensorProduct
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
variable (c : GeomContext) {T X : FlowTriple c.P}

theorem faceInj (d : FaceDatum T X) : Function.Injective (faceStratum c.F.X d) :=
  fun a b e => le_antisymm ((faceStratum_le_iff c.F.X d a b).mp e.le)
    ((faceStratum_le_iff c.F.X d b a).mp e.ge)

/-- A saturated flag ending on the face uniquely lifts vertex by vertex. -/
theorem liftFaceFlag (d : FaceDatum T X) (hX : c.F.X.Supp X)
    {p : ℕ} (σ : BarFlag (c.F.X.Strata T) p)
    (hσ : σ (Fin.last p) = faceStratum c.F.X d (c.top X hX))
    (hc : (σ 0).codim = p + 1) :
    ∃ τ : BarFlag (c.F.X.Strata X) p, τ (Fin.last p) = c.top X hX ∧
      (τ 0).codim = p ∧ pushFlag (faceStratum c.F.X d)
        (faceStratum_strictMono (D := c.F.toFlowCategoryDiagram) d) τ = σ := by
  choose g hg using fun i => exists_faceStratum_eq c.F.X d hX (σ i)
    ((σ.monotone (Fin.le_last i)).trans_eq hσ)
  have hg' : StrictMono g := by
    intro i j hij
    have hlt := σ.strictMono hij
    apply lt_of_le_of_ne
    · apply (faceStratum_le_iff c.F.X d _ _).mp
      rw [hg, hg]
      exact hlt.le
    · intro e
      exact hlt.ne ((hg i).symm.trans ((congrArg _ e).trans (hg j)))
  refine ⟨OrderEmbedding.ofStrictMono g hg', faceInj c d ((hg _).trans hσ), ?_, ?_⟩
  · have h := codim_faceStratum (D := c.F.toFlowCategoryDiagram) d (g 0)
    rw [hg, hc] at h
    exact Nat.succ.inj h.symm
  · ext i
    exact hg i

theorem length_bound {p : ℕ} (σ : BarFlag (c.F.X.Strata T) p) :
    (σ (Fin.last p)).codim + p ≤ (σ 0).codim := by
  have key : ∀ i : Fin (p + 1), (σ i).codim + i.val ≤ (σ 0).codim := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hlt := FModule.Strata.codim_strictAnti (σ.strictMono (Fin.castSucc_lt_succ j))
      simp only [Fin.val_succ, Fin.coe_castSucc] at ih ⊢
      omega
  exact key (Fin.last p)

theorem coface_zero {p : ℕ} (σ : BarFlag (c.F.X.Strata T) p) (hc : (σ 0).codim = p)
    (τ : BarFlag (c.F.X.Strata T) (p + 1)) (i : Fin (p + 2)) (hi : flagFace τ i = σ) : i = 0 := by
  by_contra hn
  have h : τ (i.succAbove 0) = σ 0 := DFunLike.congr_fun hi 0
  rw [Fin.succAbove_ne_zero_zero hn] at h
  have := length_bound c τ
  rw [h, hc] at this
  omega

theorem coface_unique (hT : c.F.X.Supp T) {p : ℕ} (σ : BarFlag (c.F.X.Strata T) p)
    (hc : (σ 0).codim = p + 1) (hl : σ (Fin.last p) ≠ c.top T hT)
    (τs : BarFlag (c.F.X.Strata T) (p + 1))
    (hτs : flagFace τs (Fin.last (p + 1)) = σ)
    (ht : τs (Fin.last (p + 1)) = c.top T hT)
    (τ : BarFlag (c.F.X.Strata T) (p + 1)) (i : Fin (p + 2))
    (hi : flagFace τ i = σ) (hn : i ≠ 0) : i = Fin.last (p + 1) ∧ τ = τs := by
  have h : τ (i.succAbove 0) = σ 0 := DFunLike.congr_fun hi 0
  rw [Fin.succAbove_ne_zero_zero hn] at h
  have h0 := length_bound c τ
  rw [h, hc] at h0
  have htop : τ (Fin.last (p + 1)) = c.top T hT :=
    (FModule.Strata.codim_eq_zero_iff _ T hT _).mp (by omega)
  have hil : i = Fin.last (p + 1) := by
    by_contra hne
    have e : τ (i.succAbove (Fin.last p)) = σ (Fin.last p) := DFunLike.congr_fun hi _
    rw [Fin.succAbove_ne_last_last hne] at e
    exact hl (e.symm.trans htop)
  subst i
  refine ⟨rfl, DFunLike.ext _ _ fun k => ?_⟩
  refine Fin.lastCases (htop.trans ht.symm) (fun j => ?_) k
  have e : τ ((Fin.last (p + 1)).succAbove j) = τs ((Fin.last (p + 1)).succAbove j) :=
    DFunLike.congr_fun (hi.trans hτs.symm) j
  rwa [Fin.succAbove_last] at e

set_option synthInstance.maxHeartbeats 400000 in
theorem cornerSign_face (d : FaceDatum T X) (p : ℕ) :
    cornerSign c T (p+1) = (-1 : ℤ) ^ (p+1) * cornerSign c X p := by
  have h : (p+1) * (p+1-1) / 2 = p * (p-1) / 2 + p := by
    have h' : (p+1) * (p+1-1) = p * (p-1) + 2*p := by
      cases p with
      | zero => decide
      | succ n => simp only [Nat.add_sub_cancel]; ring
    rw [h', Nat.add_mul_div_left _ _ (by decide)]
  unfold cornerSign
  rw [h, pow_add, vdim_face d, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul]
  change _ * (_ * (-1 : ℤ)) = _
  ring

end ImplicitAtlas.Full.FA.AugBoundaryFace
end


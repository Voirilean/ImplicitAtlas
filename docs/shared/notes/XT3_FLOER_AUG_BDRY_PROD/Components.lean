import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.FComp
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs

/-!
# XT3_FLOER_AUG_BDRY_PROD: coefficients of the homotopy colimit differential
-/

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass (restrictDiagram inclSum)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S] (G : Diagram R S)

/-- The structure map deleting the `i`-th entry of `σ`, with target the flag `ρ`. -/
def faceTo {n : ℕ} (σ : BarFlag S (n + 1)) (i : Fin (n + 2)) (ρ : BarFlag S n)
    (h : flagFace σ i = ρ) : flagValue G σ ⟶ flagValue G ρ :=
  flagFaceMap G σ i ≫ eqToHom (congrArg (flagValue G) h)

/-- The contribution of the flag `σ` with its `i`-th entry deleted to the coefficient of `ρ`. -/
def faceContrib (n : ℕ) (ρ : BarFlag S n) (q : ℤ) (z : flagSum G q) (σ : BarFlag S (n + 1))
    (i : Fin (n + 2)) : (flagValue G ρ).X (q + 1 + (n : ℤ)) :=
  if h : flagFace σ i = ρ then
    castX (flagValue G ρ) (show q + ((n + 1 : ℕ) : ℤ) = q + 1 + (n : ℤ) by push_cast; ring)
      (((faceTo G σ i ρ h).f (q + ((n + 1 : ℕ) : ℤ))).hom (flagComp G (n + 1) σ q z))
  else 0

theorem flagComp_gen_same (n : ℕ) (ρ τ : BarFlag S n) (q : ℤ)
    (a : (flagValue G τ).X (q + (n : ℤ))) :
    flagComp G n ρ q (flagSumIn G n q (flagIn G n (q + (n : ℤ)) τ a)) =
      if h : τ = ρ then
        castX (flagValue G ρ) rfl (((eqToHom (congrArg (flagValue G) h)).f (q + (n : ℤ))).hom a)
      else 0 := by
  by_cases h : τ = ρ
  · subst h
    rw [dif_pos rfl, flagComp_self]
    rfl
  · rw [dif_neg h, flagComp_ne]
    intro _ h'
    exact h (eq_of_heq h')

theorem flagComp_gen_of_ne (n : ℕ) (ρ : BarFlag S n) (q : ℤ) (m : ℕ) (σ : BarFlag S m)
    (a : (flagValue G σ).X (q + (m : ℤ))) (h : m ≠ n) :
    flagComp G n ρ q (flagSumIn G m q (flagIn G m (q + (m : ℤ)) σ a)) = 0 :=
  flagComp_ne G n ρ q m σ a (fun e _ => h e)

theorem cast_flagColumn_flagIn (p : ℕ) {a b : ℤ} (e : a = b) (τ : BarFlag S p)
    (y : (flagValue G τ).X a) :
    cast (congrArg (flagColumn G p) e) (flagIn G p a τ y) =
      flagIn G p b τ (castX (flagValue G τ) e y) := by
  subst e
  simp [castX]

theorem cast_flagColumn_add (p : ℕ) {a b : ℤ} (e : a = b) (x y : flagColumn G p a) :
    cast (congrArg (flagColumn G p) e) (x + y) =
      cast (congrArg (flagColumn G p) e) x + cast (congrArg (flagColumn G p) e) y := by
  subst e
  rfl

theorem cast_flagColumn_smul (p : ℕ) {a b : ℤ} (e : a = b) (r : R) (x : flagColumn G p a) :
    cast (congrArg (flagColumn G p) e) (r • x) =
      r • cast (congrArg (flagColumn G p) e) x := by
  subst e
  rfl

theorem cast_flagColumn_sum (p : ℕ) {a b : ℤ} (e : a = b) {ι : Type} (s : Finset ι)
    (x : ι → flagColumn G p a) :
    cast (congrArg (flagColumn G p) e) (∑ i ∈ s, x i) =
      ∑ i ∈ s, cast (congrArg (flagColumn G p) e) (x i) := by
  subst e
  rfl

/-- The coefficient of `ρ` in `D z`: the internal differential of the coefficient of `ρ`, and the
contributions of the flags with one more entry. -/
theorem flagComp_flagD (n : ℕ) (ρ : BarFlag S n) (q : ℤ) (z : flagSum G q) :
    flagComp G n ρ (q + 1) (flagD G q z) =
      ((-1 : R) ^ n) • castX (flagValue G ρ)
          (show q + (n : ℤ) + 1 = q + 1 + (n : ℤ) by ring)
          (((flagValue G ρ).d (q + (n : ℤ)) (q + (n : ℤ) + 1)).hom (flagComp G n ρ q z)) +
        ∑ σ : BarFlag S (n + 1), ∑ i : Fin (n + 2),
          ((-1 : R) ^ i.val) • faceContrib G n ρ q z σ i := by
  induction z using flagSum_induction' with
  | zero =>
    simp only [map_zero, smul_zero, zero_add]
    symm
    refine Finset.sum_eq_zero (fun σ _ => Finset.sum_eq_zero (fun i _ => ?_))
    unfold faceContrib
    split <;> simp
  | add a b ha hb =>
    simp only [map_add, ha, hb, smul_add]
    have hsum : ∀ σ : BarFlag S (n + 1), ∀ i : Fin (n + 2),
        faceContrib G n ρ q (a + b) σ i = faceContrib G n ρ q a σ i + faceContrib G n ρ q b σ i := by
      intro σ i
      unfold faceContrib
      split
      · simp only [map_add]
      · simp
    simp only [hsum, smul_add, Finset.sum_add_distrib]
    abel
  | gen p σ x =>
    by_cases hp : p = n
    · -- only the internal differential contributes
      subst hp
      have hsum : ∀ τ : BarFlag S (p + 1), ∀ i : Fin (p + 2),
          faceContrib G p ρ q (flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x)) τ i = 0 := by
        intro τ i
        unfold faceContrib
        split
        · rw [flagComp_gen_of_ne G (p + 1) τ q p σ x (by omega), map_zero, map_zero]
        · rfl
      simp only [hsum, smul_zero, Finset.sum_const_zero, add_zero]
      have hD : flagComp G p ρ (q + 1)
          (flagD G q (flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x))) =
          ((-1 : R) ^ p) • flagComp G p ρ (q + 1)
            (flagSumIn G p (q + 1) (flagIn G p (q + 1 + (p : ℤ)) σ
              (((flagValue G σ).d (q + (p : ℤ)) (q + 1 + (p : ℤ))).hom x))) := by
        cases p with
        | zero =>
          rw [flagD_zero_in, flagInternal_in, pow_zero, one_smul]
        | succ m =>
          rw [flagD_succ_in, map_add, map_smul, flagInternal_in,
            show flagHStep G m (flag_succ_eq q m) (flagIn G (m + 1) (q + ((m + 1 : ℕ) : ℤ)) σ x) =
              flagHStep G m (flag_succ_eq q m) (flagIn G (m + 1) (q + ((m + 1 : ℕ) : ℤ)) σ x)
              from rfl]
          rw [add_left_eq_self]
          rw [flagHStep_apply, flagHorizontal_in, cast_flagColumn_sum G _ (flag_succ_eq _ _), map_sum, map_sum]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [cast_flagColumn_smul G _ (flag_succ_eq _ _), cast_flagColumn_flagIn G _ (flag_succ_eq _ _), map_smul, map_smul,
            flagComp_gen_of_ne G (m + 1) ρ (q + 1) m _ _ (by omega), smul_zero]
      rw [hD, flagComp_gen_same, flagComp_gen_same]
      by_cases h : σ = ρ
      · subst h
        rw [dif_pos rfl, dif_pos rfl]
        simp only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.id_apply, castX]
        congr 1
        have key : ∀ (b b' : ℤ) (e : b = b'),
            ((flagValue G σ).d (q + (p : ℤ)) b').hom x =
              (eqToHom (congrArg (flagValue G σ).X e)).hom
                (((flagValue G σ).d (q + (p : ℤ)) b).hom x) := by
          intro b b' e
          subst e
          simp
        exact key _ _ (by ring)
      · rw [dif_neg h, dif_neg h]
        simp
    · rw [flagComp_gen_of_ne G n ρ q p σ x hp]
      simp only [map_zero, smul_zero, zero_add]
      by_cases hp' : p = n + 1
      · subst hp'
        rw [flagD_succ_in, map_add, map_smul, flagInternal_in,
          flagComp_gen_of_ne G n ρ (q + 1) (n + 1) σ _ (by omega), smul_zero, add_zero,
          flagHStep_apply, flagHorizontal_in, cast_flagColumn_sum G _ (flag_succ_eq _ _), map_sum, map_sum]
        rw [Finset.sum_eq_single σ]
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [cast_flagColumn_smul G _ (flag_succ_eq _ _), cast_flagColumn_flagIn G _ (flag_succ_eq _ _), map_smul, map_smul,
            flagComp_gen_same]
          unfold faceContrib
          by_cases h : flagFace σ i = ρ
          · rw [dif_pos h, dif_pos h, flagComp_self]
            subst h
            simp [faceTo, castX]
          · rw [dif_neg h, dif_neg h]
        · intro τ _ hτ
          refine Finset.sum_eq_zero (fun i _ => ?_)
          unfold faceContrib
          split
          · rw [flagComp_ne G (n + 1) τ q (n + 1) σ x
              (fun _ h => hτ (eq_of_heq h).symm), map_zero, map_zero, smul_zero]
          · rw [smul_zero]
        · intro h
          exact absurd (Finset.mem_univ σ) h
      · have hsum : ∀ τ : BarFlag S (n + 1), ∀ i : Fin (n + 2),
            faceContrib G n ρ q (flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x)) τ i = 0 := by
          intro τ i
          unfold faceContrib
          split
          · rw [flagComp_gen_of_ne G (n + 1) τ q p σ x hp', map_zero, map_zero]
          · rfl
        simp only [hsum, smul_zero, Finset.sum_const_zero]
        cases p with
        | zero =>
          rw [flagD_zero_in, flagInternal_in,
            flagComp_gen_of_ne G n ρ (q + 1) 0 σ _ hp]
        | succ m =>
          rw [flagD_succ_in, map_add, map_smul, flagInternal_in,
            flagComp_gen_of_ne G n ρ (q + 1) (m + 1) σ _ hp, smul_zero, add_zero,
            flagHStep_apply, flagHorizontal_in, cast_flagColumn_sum G _ (flag_succ_eq _ _), map_sum, map_sum]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [cast_flagColumn_smul G _ (flag_succ_eq _ _), cast_flagColumn_flagIn G _ (flag_succ_eq _ _), map_smul, map_smul,
            flagComp_gen_of_ne G n ρ (q + 1) m _ _ (by omega), smul_zero]

/-! ## Inclusions and vertex inclusions -/

theorem flagComp_inclSum {T : Type} [PartialOrder T] [Fintype T] (e : T ↪o S) (n : ℕ)
    (τ : BarFlag T n) (q : ℤ) (z : flagSum (restrictDiagram G e) q) :
    flagComp G n (τ.trans e) q (inclSum G e q z) =
      flagComp (restrictDiagram G e) n τ q z := by
  induction z using flagSum_induction' with
  | zero => simp only [map_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
  | gen p σ x =>
    have h1 : inclSum G e q (flagSumIn (restrictDiagram G e) p q
        (flagIn (restrictDiagram G e) p (q + (p : ℤ)) σ x)) =
        flagSumIn G p q (flagIn G p (q + (p : ℤ)) (σ.trans e) x) := by
      unfold inclSum
      unfold flagSumIn
      rw [DirectSum.toModule_lof]
      unfold flagIn
      rw [LinearMap.comp_apply, DirectSum.toModule_lof]
      rfl
    rw [h1]
    by_cases hp : p = n
    · subst hp
      by_cases h : σ = τ
      · subst h
        rw [flagComp_self G p (σ.trans e) q x,
          flagComp_self (restrictDiagram G e) p σ q x]
      · rw [flagComp_ne G p (τ.trans e) q p (σ.trans e) x,
          flagComp_ne (restrictDiagram G e) p τ q p σ x]
        · exact fun _ h' => h (eq_of_heq h')
        · intro _ h'
          apply h
          refine DFunLike.ext _ _ (fun i => e.injective ?_)
          exact DFunLike.congr_fun (eq_of_heq h') i
    · rw [flagComp_gen_of_ne G n (τ.trans e) q p (σ.trans e) x hp,
        flagComp_gen_of_ne (restrictDiagram G e) n _ q p σ x hp]

theorem flagComp_vertexIncl_of_ne (s : S) (q : ℤ) (y : (G.obj s s le_rfl).X q) (n : ℕ)
    (ρ : BarFlag S n) (h : ρ 0 ≠ s ∨ n ≠ 0) :
    flagComp G n ρ q (((vertexIncl G s).f q).hom y) = 0 := by
  show flagComp G n ρ q (vertexInclAux G s q y) = 0
  unfold vertexInclAux
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  refine flagComp_ne G n ρ q 0 _ _ (fun e h' => ?_)
  subst e
  rcases h with h | h
  · exact h (by rw [← eq_of_heq h']; rfl)
  · exact h rfl

end ImplicitAtlas.Full.FA.AugBoundaryProd
end

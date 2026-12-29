import ImplicitAtlas.Specs.Full.FA.AugBoundaryProdPointCases
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Closed
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Stratum
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

set_option maxRecDepth 12000

/-!
# Product residues at a single vertex

Pardon (6.3.2), (7.2.4), Definition 7.5.1. The flag coefficient,
signed value and quotient arguments below adapt the shared AugBoundaryFace
(Base, Values, Combined, Top-v2) and AugBoundaryProd (EZCoeff, FComp)
drafts to the zero-dimensional flag. No draft module is imported.
-/
/-! Components of total cochains of a homotopy diagram on a single strict flag, their behaviour
under the standard maps, and the component of a total differential on a saturated flag. -/

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero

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
end Restrict

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero

end


noncomputable section
open CategoryTheory
open scoped Classical DirectSum TensorProduct
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
variable (c : GeomContext) {T X : FlowTriple c.P}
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

section
variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι μ : Type} [DecidableEq ι] [DecidableEq μ] {d d' : ℤ}
theorem refValue_scale (A : GA.Atlas X ι d) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f)))
    (p : Z) (sx : R ⊗[ℤ] ↥(O.fiber p))
    (I : Finset ι) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R) (n : ℤ)
    (h : RefValue A R pA O e f m p sx I y hy w c) :
    RefValue A R pA O e f m p (n • sx) I y hy w (n • c) := by
  obtain ⟨g,r,rfl,y',ey',hf',hy',φ,hφ,hφ',hd,χ,hχ,hχ',hn,wz,cz,cR,h1,h2,h3,rfl⟩ := h
  refine ⟨g,n • r,?_,y',ey',hf',hy',φ,hφ,hφ',hd,χ,hχ,hχ',hn,wz,cz,cR,h1,h2,h3,?_⟩
  · exact (TensorProduct.smul_tmul' n r g).symm
  · exact (smul_assoc n r cR).symm

theorem refValue_scale_iff (A : GA.Atlas X ι d) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f)))
    (p : Z) (sx : R ⊗[ℤ] ↥(O.fiber p))
    (I : Finset ι) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R) (n : ℤ) (hn : n * n = 1) :
    RefValue A R pA O e f m p (n • sx) I y hy w c ↔
      RefValue A R pA O e f m p sx I y hy w (n • c) := by
  constructor <;> intro h <;>
    simpa only [smul_smul, hn, one_smul] using
      refValue_scale A R pA O e f m p _ I y hy w _ n h

end

variable (c : GeomContext) {T X : FlowTriple c.P}

abbrev Pt (t : FlowTriple c.P) (s : c.F.X.Strata t) :=
  ↥(closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl s⟩)

def atValue (t : FlowTriple c.P) (s : c.F.X.Strata t) (x : Pt c t s)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl s)) c.R)
    (v : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x.val))
    (y : (relV c.data t (le_refl s)).X 0) : Prop :=
  HasRefValueAt (closedA c.data t (le_refl s)) c.R (c.data.units t s) u
    (c.Atl.atlas t s).atlas (c.ω.O t s) (c.ω.isOrientation t s) (Resolution.incIdx c.e t s)
    (fun I => ⟨fun z => c.hc t s I z.val, (c.hc t s I).continuous.comp continuous_subtype_val⟩)
    x x.val v y

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

theorem sign_twice {M : Type} [AddCommGroup M] (n : ℤ) (hn : n * n = 1) (z : M) :
    n • n • z = z := by rw [smul_smul, hn, one_smul]

variable (c : GeomContext) {T X : FlowTriple c.P}

theorem atValue_scale (t : FlowTriple c.P) (s : c.F.X.Strata t) (x : Pt c t s)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl s)) c.R)
    {v : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x.val)}
    {y : (relV c.data t (le_refl s)).X 0} (n : ℤ) (hn : n * n = 1)
    (hy : atValue c t s x u v y) : atValue c t s x u (n • v) (n • y) := by
  obtain ⟨z,hz,hv⟩ := hy
  refine ⟨n • z, by rw [map_zsmul, map_zsmul, hz], ?_⟩
  intro I a p ha hN b zx hb hzx w l hl r ζ hζ
  have h := hv I a p ha hN (n • b) (n • zx)
    (by simp only [map_zsmul, hb]; unfold virtualRel; rfl)
    (by rw [map_zsmul, ← hzx, map_zsmul, sign_twice n hn]) w (n • l)
    ((refValue_scale_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ n hn).mp hl)
    r (n • ζ) (by rw [map_zsmul, hζ, map_zsmul])
  have et : (n • l) ⊗ₜ[c.R] r = n • (l ⊗ₜ[c.R] r) :=
    map_zsmul ((TensorProduct.mk c.R _ _).flip r) n l
  rw [map_zsmul, et, map_zsmul] at h
  simpa only [sign_twice n hn] using congrArg (n • ·) h

theorem sign_sq (t : FlowTriple c.P) (p : ℕ) : cornerSign c t p * cornerSign c t p = 1 := by
  unfold cornerSign
  rw [mul_mul_mul_comm, neg_mul_neg, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact congrArg Units.val (Int.units_mul_self t.vdim.negOnePow)

theorem parity_sq (t : FlowTriple c.P) (k : ℕ) :
    SystemLift.eps t k * SystemLift.eps t k = 1 := by
  change (if (_ : ℤ) % 2 = 0 then (1 : ℤ) else -1) *
    (if (_ : ℤ) % 2 = 0 then (1 : ℤ) else -1) = 1
  split <;> norm_num

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

section Algebra
variable {R : Type} [CommRing R]
abbrev Q (D : ComplexOf R) := D.X 0 ⧸ LinearMap.range (D.d (-1) 0).hom
abbrev π (D : ComplexOf R) : D.X 0 →ₗ[R] Q D := (LinearMap.range (D.d (-1) 0).hom).mkQ

theorem π_zero_iff (D : ComplexOf R) (z : D.X 0) :
    π D z = 0 ↔ ∃ y, z = (D.d (-1) 0).hom y := by
  rw [π, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact exists_congr fun _ => eq_comm

variable {B C D : ComplexOf R} {k n : ℤ}
def localMap (φ : C ⟶ shiftCx k D) (e : n - k = 0) : C.X n →ₗ[R] Q D :=
  (π D).comp ((castX D e).comp (φ.f n).hom)

theorem localMap_d (φ : C ⟶ shiftCx k D) (e : n - k = 0)
    (i : ℤ) (hi : i - k = -1) (y : C.X i) :
    localMap φ e ((C.d i n).hom y) = 0 := by
  have he : (φ.f n).hom ((C.d i n).hom y) =
      (D.d (i-k) (n-k)).hom ((φ.f i).hom y) :=
    (ConcreteCategory.congr_hom (φ.comm i n) y).symm
  unfold localMap
  rw [LinearMap.comp_apply, LinearMap.comp_apply, π_zero_iff]
  erw [he]
  exact ⟨castX D hi ((φ.f i).hom y), (HA.castX_d D hi e _).symm⟩

theorem localMap_vanish (φ : C ⟶ shiftCx k D) (e : n - k = 0)
    (g : B ⟶ C) (h : g ≫ φ = 0) (y : B.X n) : localMap φ e ((g.f n).hom y) = 0 := by
  have hh : (φ.f n).hom ((g.f n).hom y) = 0 :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) y
  simp only [localMap, LinearMap.comp_apply]
  erw [hh]
  rw [map_zero, map_zero]

theorem localMap_comp (φ : C ⟶ shiftCx k D) (e : n - k = 0)
    (g : B ⟶ C) (y : B.X n) : localMap φ e ((g.f n).hom y) = localMap (g ≫ φ) e y := rfl

theorem localMap_cast (φ : C ⟶ shiftCx k D) (e : n - k = 0)
    {m : ℤ} (hm : m = n) (y : C.X m) :
    localMap φ e (castX C hm y) = localMap φ (hm.symm ▸ e : m - k = 0) y := by
  subst m
  rfl

end Algebra

variable (c : GeomContext) (t : FlowTriple c.P) {a b : c.F.X.Strata t}

abbrev stalk (x : Pt c t a) :=
  (virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).obj (pointK x)

abbrev restriction (x : Pt c t a) : relV c.data t (le_refl a) ⟶ stalk c t x :=
  (virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).res
    (fullSupport _) (pointK x) (Set.subset_univ _)

def readout (x : Pt c t a) : (relV c.data t (le_refl a)).X 0 →ₗ[c.R] Q (stalk c t x) :=
  (π _).comp ((restriction c t x).f 0).hom

theorem atValue_unique (x : Pt c t a)
    (hx : (c.subB.atlas t a).baseStrata.level x.val = ⟨a,le_refl _⟩)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl a)) c.R)
    {v : c.R ⊗[ℤ] ↥((c.ω.O t a).fiber x.val)}
    {y y' : (relV c.data t (le_refl a)).X 0}
    (hy : atValue c t a x u v y) (hy' : atValue c t a x u v y') :
    readout c t x y = readout c t x y' := by
  obtain ⟨z,hz,hv⟩ := hy
  obtain ⟨z',hz',hv'⟩ := hy'
  have he := ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.proved.1 c t a u x hx v z z'
    (by rintro w (rfl | hw); exact hv; obtain rfl := Set.mem_singleton_iff.mp hw; exact hv')
  rw [← sub_eq_zero, ← map_sub, PureGluingProof.homologyπ_eq_zero_iff] at he
  apply sub_eq_zero.mp
  change π (stalk c t x) _ - π (stalk c t x) _ = 0
  rw [← map_sub, π_zero_iff]
  obtain ⟨w,hw⟩ := he
  refine ⟨w, ?_⟩
  exact (congrArg₂ (· - ·) hz.symm hz'.symm).trans ((map_sub _ _ _).symm.trans hw.symm)

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum (evalAt bdMap_evalAt)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

section Flags
variable {S : Type} [PartialOrder S] {p : ℕ} (σ : BarFlag S p) (s : S)
  (hlt : σ (Fin.last p) < s)

abbrev appendTop : Fin (p+2) → S :=
  Fin.cases (σ 0) (fun j => Fin.snoc (α := fun _ => S) σ s j.succ)

theorem appendTop_eq : appendTop σ s = Fin.snoc (α := fun _ => S) σ s := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact (Fin.snoc_castSucc (α := fun _ => S) s σ (0 : Fin (p+1))).symm

abbrev snocFlag (hlt : σ (Fin.last p) < s) : BarFlag S (p+1) :=
  OrderEmbedding.ofStrictMono (appendTop σ s) (by
    rw [appendTop_eq]
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · exact fun h => (not_lt_of_ge (Fin.le_last j) h).elim
    · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
      · rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (σ.monotone (Fin.le_last _)).trans_lt hlt
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact σ.strictMono h)

theorem snocFlag_cast (i : Fin (p+1)) : snocFlag σ s hlt i.castSucc = σ i :=
  (congrFun (appendTop_eq σ s) i.castSucc).trans (Fin.snoc_castSucc (α := fun _ => S) s σ i)

theorem snocFlag_last : snocFlag σ s hlt (Fin.last (p+1)) = s :=
  (congrFun (appendTop_eq σ s) _).trans (Fin.snoc_last (α := fun _ => S) s σ)

theorem snocFlag_zero : snocFlag σ s hlt 0 = σ 0 := rfl

theorem snocFlag_face : flagFace (snocFlag σ s hlt) (Fin.last (p+1)) = σ := by
  refine DFunLike.ext _ _ fun i => ?_
  change snocFlag σ s hlt ((Fin.last (p+1)).succAbove i) = _
  rw [Fin.succAbove_last, snocFlag_cast]

theorem first_lt {τ : BarFlag S (p+1)} (h : flagFace τ 0 = σ) : τ 0 < σ 0 := by
  have e : τ ((0 : Fin (p+2)).succAbove 0) = σ 0 := DFunLike.congr_fun h 0
  rw [← e]
  exact τ.strictMono (Fin.pos_of_ne_zero (Fin.succAbove_ne _ _))
end Flags

variable (c : GeomContext) (t : FlowTriple c.P) {a b b' : c.F.X.Strata t}

theorem evalAt_right (h : a ≤ b) (i : a ≤ b') (r : b' ≤ b) (ha : a.codim ≠ 0)
    (x : Pt c t a) :
    bdMap c.data t h i le_rfl r ≫ evalAt c t i (fun e => ha e.1) x =
      evalAt c t h (fun e => ha e.1) x := by
  have hne : ¬ IsTopPair a b' := fun e => ha e.1
  rw [bdMap, dif_neg hne]
  simp only [evalAt, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [AugmentedFlow.shiftMap_comp, ← Category.assoc (relMap _ _ _ _ _ _),
      relMap_extend (c.coh t) h i le_rfl r (le_refl a) i, pushMap_self]
  erw [Category.comp_id]
  rfl

theorem cast_eq_iso {R : Type} [CommRing R] (C : ComplexOf R) {i j : ℤ} (e : i = j)
    (x : C.X i) : castX C e x = (C.XIsoOfEq e).hom.hom x := by
  subst e
  rfl

private theorem generic_eval {R : Type} [CommRing R] {B C D E : ComplexOf R}
    {n k : ℤ} (g : B ⟶ shiftCx k C) (f : C ⟶ D) (r : D ⟶ E)
    (e : n - k = 0) (z : B.X n) :
    localMap (g ≫ AugmentedFlow.shiftMap (f ≫ r) k) e z =
      ((π E).comp (r.f 0).hom) ((f.f 0).hom ((C.XIsoOfEq e).hom.hom ((g.f n).hom z))) := by
  change π E (castX E e (((f ≫ r).f (n-k)).hom ((g.f n).hom z))) = _
  rw [castX_hom_f, cast_eq_iso]
  rfl

theorem evalAt_apply (h : a ≤ b) (hn : ¬ IsTopPair a b) (x : Pt c t a)
    {n : ℤ} (e : n - a.codim = 0) (z : (bdTerm c.data t h).X n) :
    localMap (evalAt c t h hn x) e z =
      readout c t x (((extendMap c.data t (le_refl a) h).f 0).hom
        (((relV c.data t h).XIsoOfEq e).hom.hom
          (((eqToHom (bdTerm_of_not c.data t h hn)).f n).hom z))) := by
  exact generic_eval (C := relV c.data t h) (k := a.codim)
    (eqToHom (bdTerm_of_not c.data t h hn)) (extendMap c.data t (le_refl a) h)
    (restriction c t x) e z


variable {p : ℕ}

def onFlag (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p+1)
    (x : Pt c t (σ 0)) :
    flagSum (bdDiag (c.coh t)) (0+1) →ₗ[c.R] Q (stalk c t x) :=
  (localMap (evalAt c t (σ.monotone (Fin.zero_le (Fin.last p)))
    (fun e => by have := e.1; omega) x)
    (show (0:ℤ)+1+p-((σ 0).codim:ℤ) = 0 by omega)).comp
      (flagComp (bdDiag (c.coh t)) (0+1) p σ)


private theorem scale_rule {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (p : ℕ) (v : M) :
    -((-1:R)^(p+1) • v) = (-1:ℤ)^p • v := by
  rw [pow_succ, mul_neg_one, neg_smul, neg_neg]
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_smul, neg_smul, ih]

private theorem eval_corner {m : ℕ} (hm : 1 ≤ m)
    (τ : BarFlag (c.F.X.Strata t) m) (hc : (τ 0).codim = m)
    (x : Pt c t (τ 0)) (β : flagSum (bdDiag (c.coh t)) 0) :
    localMap (evalAt c t (τ.monotone (Fin.zero_le (Fin.last m)))
      (fun h => by have := h.1; omega) x)
        (show (0:ℤ)+(m:ℤ)-((τ 0).codim:ℤ) = 0 by omega)
        (flagComp (bdDiag (c.coh t)) 0 m τ β) =
        readout c t x
          (((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last m)))).f 0).hom
            (cornerComponent c t m hm τ hc β)) := by
  rw [evalAt_apply]
  rfl

set_option maxHeartbeats 1500000 in
theorem onFlag_d (h : c.F.X.Supp t)
    (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p+1)
    (hl : σ (Fin.last p) ≠ c.top t h)
    (x : Pt c t (σ 0)) (hx : (c.subB.atlas t (σ 0)).baseStrata.level x.val = ⟨σ 0, le_refl _⟩)
    (β : flagSum (bdDiag (c.coh t)) 0) :
    let τ := snocFlag σ (c.top t h) (lt_of_le_of_ne (FModule.Strata.le_top c.F.X t h _) hl)
    onFlag c t σ hc x (flagD (bdDiag (c.coh t)) 0 β) =
      (-1 : c.R)^(p+1) • readout c t x
        (((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last (p+1))))).f 0).hom
          (cornerComponent c t (p+1) (by omega) τ hc β)) := by
  intro τ
  have hf : flagFace τ (Fin.last (p+1)) = σ := snocFlag_face _ _ _
  have hτ : τ (Fin.last (p+1)) = c.top t h := snocFlag_last _ _ _
  have hr : σ (Fin.last p) ≤ τ (Fin.last (p+1)) := by
    rw [hτ]
    exact FModule.Strata.le_top c.F.X t h _
  have ha : (σ 0).codim ≠ 0 := by omega
  let H := σ.monotone (Fin.zero_le (Fin.last p))
  let φ := evalAt c t H (fun e => ha e.1) x
  have e : (0:ℤ)+1+p-((σ 0).codim:ℤ) = 0 := by omega
  have hzero : ∀ (η : BarFlag (c.F.X.Strata t) (p+1)) (l : η 0 ≤ σ 0)
      (r : σ (Fin.last p) ≤ η (Fin.last (p+1))), flagFace η 0 = σ →
      ∀ z : (flagValue (bdDiag (c.coh t)) η).X (0+1+(p:ℤ)),
        localMap φ e (((flagMapTo (bdDiag (c.coh t)) η σ l r).f (0+1+(p:ℤ))).hom z) = 0 := by
    intro η l r hη z
    have hlt := first_lt σ hη
    apply localMap_vanish
    exact bdMap_evalAt c t _ H l r hlt.ne (fun e => ha e.1) (fun h0 => by
      have hh := FModule.Strata.codim_strictAnti hlt
      have := h0.1
      omega) x hx
  have hd := flagComp_flagD (G := bdDiag (c.coh t)) 0 p σ τ hf (le_refl (σ 0)) hr
    (localMap φ e) (localMap_d φ e (0+(p:ℤ)) (by omega))
    (coface_unique c h σ hc hl τ hf hτ) hzero β
  have hmap : flagMapTo (bdDiag (c.coh t)) τ σ (le_refl (σ 0)) hr ≫ φ =
      evalAt c t (τ.monotone (Fin.zero_le (Fin.last _))) (fun e => ha e.1) x :=
    evalAt_right c t _ H hr ha x
  rw [localMap_comp, hmap, localMap_cast] at hd
  unfold onFlag
  rw [LinearMap.comp_apply]
  dsimp only [H,φ] at hd
  refine Eq.trans hd ?_
  refine congrArg (fun z : Q (stalk c t x) => ((-1:c.R)^(p+1)) • z) ?_
  dsimp only [τ]
  exact eval_corner c t (m := p+1) (by omega) τ hc x β

/-- Only the final deletion of a flag with the top stratum appended survives. -/
theorem beta_readout (h : c.F.X.Supp t)
    (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p+1)
    (hl : σ (Fin.last p) ≠ c.top t h)
    (x : Pt c t (σ 0)) (hx : (c.subB.atlas t (σ 0)).baseStrata.level x.val = ⟨σ 0, le_refl _⟩)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0+1))
    (hβ : BetaEq c t h W β κ) :
    let τ := snocFlag σ (c.top t h) (lt_of_le_of_ne (FModule.Strata.le_top c.F.X t h _) hl)
    onFlag c t σ hc x (c.incl t h (0+1) κ) =
      (-1 : ℤ)^p • readout c t x
        (((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last (p+1))))).f 0).hom
          (cornerComponent c t (p+1) (by omega) τ hc β)) := by
  intro τ
  have htop : ∀ v, flagComp (bdDiag (c.coh t)) (0+1) p σ
      (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom v) = 0 :=
    fun v => flagComp_vertexIncl_eq_zero (bdDiag (c.coh t)) (c.top t h) (0+1)
      (((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
        ⟨c.codim_top t h, c.codim_top t h⟩).symm).f 1).hom v) p σ hl
  have htop' : ∀ v, onFlag c t σ hc x
      (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom v) = 0 := by
    intro v
    unfold onFlag
    rw [LinearMap.comp_apply]
    erw [htop v]
    exact map_zero _
  unfold BetaEq at hβ
  rw [hβ, id_eq, map_sub, map_neg, htop', neg_zero, zero_sub, onFlag_d c t h σ hc hl x hx β]
  exact scale_rule (R := c.R) p _

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3000

variable (c : GeomContext) {T X : FlowTriple c.P}

private theorem beta_add {M : Type} [AddCommGroup M] (a b w : M) :
    a = -(-(a+w)-b)-(b+w) := by abel

theorem beta_of_basic {t : FlowTriple c.P} (h : c.F.X.Supp t)
    (μ : (augBd (c.coh t)).X 1) (y : (augRel (c.coh t)).X 0)
    (hb : c.IsBasicClass t h μ y) (κ : flagSum (c.below t h) (0+1))
    (w : flagSum (bdDiag (c.coh t)) 0)
    (hw : (μ : flagSum (bdDiag (c.coh t)) (0+1)) =
      c.incl t h (0+1) κ + flagD (bdDiag (c.coh t)) 0 w) :
    ∃ u W, ConeValueHyp c t h u W ∧
      ∃ (b : flagSum (bdDiag (c.coh t)) 0) (r : (augRel (c.coh t)).X (-1)),
      BetaEq c t h W (b+w) κ ∧
      ((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).2 =
        y + ((augArrow (c.coh t)).f 0).hom b + ((augRel (c.coh t)).d (-1) 0).hom r := by
  obtain ⟨u,W,hu,b,r,h1,h2⟩ := hb.2.2
  refine ⟨u,W,hu,b,r,?_,h2⟩
  have hD : ((augBd (c.coh t)).d 0 1).hom b = flagD (bdDiag (c.coh t)) 0 b := by
    change ((totalDiagram (bdDiag (c.coh t))).d 0 (0+1)).hom b = _
    erw [totalDiagram_d]
    rfl
  unfold BetaEq
  rw [id_eq, h1, hD, hw, map_add]
  exact beta_add _ _ _

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 5000

section Cone
variable {R : Type} [CommRing R] {C D : ComplexOf R} (f : C ⟶ D)

theorem cone_snd (h : Subsingleton (C.X (0+1))) (w : (HA.cone f).cycles 0) :
    ∃ z : D.cycles 0, (D.iCycles 0).hom z = (((HA.cone f).iCycles 0).hom w).2 ∧
      HomologicalComplex.cyclesMap (HA.coneIncl f) 0 z = w := by
  let a := ((HA.cone f).iCycles 0).hom w
  have he : a.1 = 0 := h.elim _ _
  have hcl : ((HA.cone f).d 0 (0+1)).hom a = 0 :=
    LongExact.d_iCycles_apply _ _ _
  have hcl' : (D.d 0 (0+1)).hom a.2 = 0 := by
    have hs := congrArg Prod.snd hcl
    change (HA.coneD f 0 (a.1,a.2)).2 = 0 at hs
    rw [HA.coneD_apply] at hs
    simpa only [he, map_zero, zero_add, add_zero] using hs
  obtain ⟨z,hz'⟩ := PureGluingProof.exists_cycle 0 _ hcl'
  refine ⟨z,hz',?_⟩
  apply LongExact.iCycles_injective 0
  refine (LongExact.iCycles_map (HA.coneIncl f) 0 z).trans ?_
  exact (HA.coneIncl_apply f 0 _).trans (Prod.ext he.symm hz')

theorem cone_incl_snd (z : D.cycles 0) :
    (((HA.cone f).iCycles 0).hom (HomologicalComplex.cyclesMap (HA.coneIncl f) 0 z)).2 =
      (D.iCycles 0).hom z := by
  exact congrArg Prod.snd ((LongExact.iCycles_map (HA.coneIncl f) 0 z).trans
    (HA.coneIncl_apply f 0 _))

end Cone

theorem cone_interior {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (U : GA.UnitsAt A.lab R) (u : GA.NormalProductLaws A R)
    (W : (HA.cone ((virtualBoundaryArrow A R U).app (fullSupport _))).cycles 0)
    (x : X) (hbd : x ∉ A.boundary)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop)
    (hv : IsConeValueAt A R U u W x int bdv) :
    ∃ z : ((virtualRel A R U).obj (pointK x)).cycles 0,
      (((virtualRel A R U).obj (pointK x)).iCycles 0).hom z =
      (((virtualRel A R U).res (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom
        ((((HA.cone ((virtualBoundaryArrow A R U).app (fullSupport _))).iCycles 0).hom W).2) ∧
      IsRelValueAt A R U u x z int := by
  let V := virtualBoundaryArrow A R U
  let r := (HA.kCone V).res (fullSupport _) (pointK x) (Set.subset_univ _)
  have hb := Pair.Squares.bd_subsingleton A R U (pointK x)
    (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hbd) (0+1)
  let i := HA.coneIncl (V.app (pointK x))
  obtain ⟨z,hz,he⟩ := cone_snd (V.app (pointK x)) hb (HomologicalComplex.cyclesMap r 0 W)
  refine ⟨z,hz.trans ?_,?_⟩
  · exact congrArg Prod.snd (LongExact.iCycles_map r 0 W)
  · intro I y p hy hN b zx hb' hzx
    refine hv.1 I y p hy hN b (HomologicalComplex.cyclesMap i 0 zx) ?_ ?_
    · dsimp only [i, V]
      rw [cone_incl_snd]
      exact hb'
    · refine (LongExact.map_π r 0 W).trans ?_
      rw [← he]
      exact (LongExact.map_π i 0 z).symm.trans
        ((congrArg (HomologicalComplex.homologyMap i 0).hom hzx).trans (LongExact.map_π i 0 zx))

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

theorem top_value
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (hv : ConeValueHyp c t h u W)
    (x : Pt c t (c.top t h))
    (hx : (c.subB.atlas t (c.top t h)).baseStrata.level x.val = ⟨c.top t h, le_refl _⟩) :
    atValue c t (c.top t h) x u
      (GA.sectionValue (c.ω.O t (c.top t h)) c.R x.val (c.sigma t h))
      ((((HA.cone (c.vArrow t h)).iCycles 0).hom W).2) := by
  let s := c.top t h
  let A := closedA c.data t (le_refl s)
  let U := c.data.units t s
  have hbd : x ∉ A.boundary := by
    intro hx0
    have hh : (c.subB.atlas t s).chartLevel ∅ ((c.subB.atlas t s).atlas.base x.val) <
        ⟨s, le_refl s⟩ := hx0
    rw [(c.subB.atlas t s).agree.2.1 x.val, hx] at hh
    exact lt_irrefl _ hh
  exact cone_interior A c.R U u W x hbd _ _ (hv x)

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t) {p : ℕ}

def relRead (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p) :
    (augRel (c.coh t)).X 0 →ₗ[c.R] (relV c.data t (le_refl (σ 0))).X 0 :=
  ((extendMap c.data t (le_refl (σ 0)) (σ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom.comp
    ((castX (relV c.data t (σ.monotone (Fin.zero_le (Fin.last p))))
      (show (0:ℤ)+p-((σ 0).codim:ℤ) = 0 by omega)).comp
      (flagComp (relDiag (c.coh t)) 0 p σ))

private theorem unshift_zero {R : Type} [CommRing R] {D : ComplexOf R} {k : ℤ}
    (hk : k = 0) (x : D.X 0) :
    castX D (show 0+(↑(0:ℕ):ℤ)-k = 0 by omega)
      (castX (shiftCx k D) (show (0:ℤ) = 0+(↑(0:ℕ):ℤ) by omega)
        (((toShift k hk D).f 0).hom x)) = x := by
  subst k
  rfl

theorem relRead_vertex (s : c.F.X.Strata t) (hs : s.codim = 0)
    (w : (relV c.data t (le_refl s)).X 0) :
    relRead c t (vertexFlag s) hs (((relTop (c.coh t) s hs).f 0).hom w) = w := by
  unfold relRead
  simp only [LinearMap.comp_apply]
  erw [flagComp_vertexIncl_self, (c.coh t).extend_self]
  exact unshift_zero (D := relV c.data t (le_refl s)) (k := s.codim) (by omega) w

theorem relRead_bd (s : c.F.X.Strata t) (hs : s.codim = 0)
    (b : flagSum (bdDiag (c.coh t)) 0) :
    ∃ w : (bdV c.data t (le_refl s)).X 0,
      relRead c t (vertexFlag s) hs (((augArrow (c.coh t)).f 0).hom b) =
      (((virtualBoundaryArrow (closedA c.data t (le_refl s)) c.R
        (c.data.units t s)).app (fullSupport _)).f 0).hom w := by
  have h1 := flagComp_flagSumMap (bdArrow (c.coh t)) 0 0 (vertexFlag s) b
  change _ = ((bdArrowApp c.data t (le_refl s)).f _).hom _ at h1
  rw [bdArrowApp, dif_pos (show IsTopPair s s from ⟨hs,hs⟩)] at h1
  let w := ((eqToHom (bdTerm_top c.data t (le_refl s) ⟨hs,hs⟩)).f 0).hom
    (flagComp (bdDiag (c.coh t)) 0 0 (vertexFlag s) b)
  refine ⟨w, ?_⟩
  unfold relRead
  simp only [LinearMap.comp_apply]
  erw [h1, (c.coh t).extend_self]
  exact unshift_zero (D := relV c.data t (le_refl s)) (k := s.codim) (by omega) _

theorem value_at_vertex
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (hv : ConeValueHyp c t h u W)
    (x : Pt c t (c.top t h))
    (hx : (c.subB.atlas t (c.top t h)).baseStrata.level x.val = ⟨c.top t h, le_refl _⟩)
    (b : flagSum (bdDiag (c.coh t)) 0) :
    atValue c t (c.top t h) x u
      (GA.sectionValue (c.ω.O t (c.top t h)) c.R x.val (c.sigma t h))
      (relRead c t (vertexFlag (c.top t h)) (c.codim_top t h)
        (((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).2 - ((augArrow (c.coh t)).f 0).hom b)) := by
  obtain ⟨z,hz,hl⟩ := top_value c t h u W hv x hx
  obtain ⟨w,hw⟩ := relRead_bd c t (c.top t h) (c.codim_top t h) b
  rw [map_sub, relRead_vertex, hw]
  refine ⟨z, ?_,hl⟩
  let s := c.top t h
  let A := closedA c.data t (le_refl s)
  let U := c.data.units t s
  let V := virtualBoundaryArrow A c.R U
  have hbd : x ∉ A.boundary := by
    intro hx0
    have hh : (c.subB.atlas t s).chartLevel ∅ ((c.subB.atlas t s).atlas.base x.val) <
        ⟨s, le_refl s⟩ := hx0
    rw [(c.subB.atlas t s).agree.2.1 x.val, hx] at hh
    exact lt_irrefl _ hh
  have hb := Pair.Squares.bd_subsingleton A c.R U (pointK x)
    (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hbd) 0
  have hn := V.naturality (fullSupport _) (pointK x) (Set.subset_univ _)
  have hh := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hn 0) w
  rw [map_sub, hz]
  refine (sub_zero _).symm.trans (congrArg (_ - ·) ?_)
  exact (map_zero ((V.app (pointK x)).f 0).hom).symm.trans
    ((congrArg ((V.app (pointK x)).f 0).hom (hb.elim _ _)).trans hh)
end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum (evalAt)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

variable (c : GeomContext) {T X : FlowTriple c.P}

abbrev laws (t : FlowTriple c.P) (s : c.F.X.Strata t) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    _ _ _ (closedA c.data t (le_refl s)) c.R

theorem normalized (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (μ : (augBd (c.coh t)).X 1) (y : (augRel (c.coh t)).X 0)
    (hb : c.IsBasicClass t h μ y) (κ : flagSum (c.below t h) (0+1))
    (hκ : c.incl t h (0+1) κ = μ) :
    ∃ u W, ConeValueHyp c t h u W ∧
      ∃ (b : flagSum (bdDiag (c.coh t)) 0) (r : (augRel (c.coh t)).X (-1)),
      BetaEq c t h W b κ ∧
      y = (((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).2 -
        ((augArrow (c.coh t)).f 0).hom b) - ((augRel (c.coh t)).d (-1) 0).hom r := by
  obtain ⟨u,W,hW,b,r,hb',hy⟩ := beta_of_basic c h μ y hb κ 0
    (by rw [map_zero, add_zero]; exact hκ.symm)
  rw [add_zero] at hb'
  refine ⟨u,W,hW,b,r,hb',?_⟩
  rw [hy]
  abel

theorem point_to_exact (t : FlowTriple c.P) (h : c.F.X.Supp t)
    {p : ℕ} (σ : BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p)
    (hc : (σ 0).val.codim = p+1) (x : Pt c t (σ 0).val)
    (κ : flagSum (c.below t h) (0+1))
    (hz : onFlag c t (pushFlag _ (belowTop (c.top t h)).strictMono σ) hc x
      (c.incl t h (0+1) κ) = 0) :
    ∃ y : (stalk c t x).X (-1),
      ((restriction c t x).f 0).hom
        (((extendMap c.data t (le_refl (σ 0).val)
          (show (σ 0).val ≤ (σ (Fin.last p)).val from σ.monotone (Fin.zero_le _))).f 0).hom
          (compVal0 c t h σ hc κ)) = ((stalk c t x).d (-1) 0).hom y := by
  apply (π_zero_iff (stalk c t x) _).mp
  unfold onFlag at hz
  rw [LinearMap.comp_apply, evalAt_apply] at hz
  unfold GeomContext.incl at hz
  erw [flagComp_inclSum (bdDiag (c.coh t)) (belowTop (c.top t h)) (0+1) p σ κ] at hz
  exact hz

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero.EZ

open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

/-! ## Coefficients of a flag -/

section Comp

variable {S : Type} [PartialOrder S] [Fintype S] (G : Diagram R S)

/-- The coefficient of the flag `ρ`. -/
def flagComp (n : ℕ) (ρ : BarFlag S n) (q : ℤ) :
    flagSum G q →ₗ[R] (flagValue G ρ).X (q + (n : ℤ)) :=
  (DirectSum.component R (BarFlag S n) (fun τ => (flagValue G τ).X (q + (n : ℤ))) ρ).comp
    (DirectSum.component R ℕ (fun k => flagColumn G k (q + (k : ℤ))) n)

theorem flagComp_self (n : ℕ) (ρ : BarFlag S n) (q : ℤ) (a : (flagValue G ρ).X (q + (n : ℤ))) :
    flagComp G n ρ q (flagSumIn G n q (flagIn G n (q + (n : ℤ)) ρ a)) = a := by
  unfold flagComp flagSumIn flagIn
  rw [LinearMap.comp_apply, DirectSum.component.lof_self, DirectSum.component.lof_self]

theorem flagComp_ne (n : ℕ) (ρ : BarFlag S n) (q : ℤ) (m : ℕ) (σ : BarFlag S m)
    (a : (flagValue G σ).X (q + (m : ℤ))) (h : ∀ _ : m = n, ¬ HEq σ ρ) :
    flagComp G n ρ q (flagSumIn G m q (flagIn G m (q + (m : ℤ)) σ a)) = 0 := by
  unfold flagComp flagSumIn flagIn
  rw [LinearMap.comp_apply]
  by_cases e : m = n
  · subst e
    rw [DirectSum.component.lof_self, DirectSum.component.of, dif_neg]
    exact fun h' => h rfl (heq_of_eq h')
  · rw [DirectSum.component.of, dif_neg e, map_zero]

end Comp

/-! ## The lattice path flags determine their data -/

theorem path_surj {p q : ℕ} (π : LatticePath p q) (f : Fin (p + 1) × Fin (q + 1) → ℕ)
    (N : ℕ) (h0 : f (π.pos 0) = 0) (hN : f (π.pos (Fin.last (p + q))) = N)
    (hstep : ∀ k : Fin (p + q), f (π.pos k.succ) ≤ f (π.pos k.castSucc) + 1) (i : ℕ)
    (hi : i ≤ N) : ∃ k, f (π.pos k) = i := by
  have key : ∀ (n : ℕ) (hn : n < p + q + 1) (i : ℕ), i ≤ f (π.pos ⟨n, hn⟩) →
      ∃ k, f (π.pos k) = i := by
    intro n
    induction n with
    | zero =>
      intro hn i hi
      have : (⟨0, hn⟩ : Fin (p + q + 1)) = 0 := rfl
      rw [this, h0] at hi
      exact ⟨0, by omega⟩
    | succ n ih =>
      intro hn i hi
      have hn' : n < p + q := by omega
      have hs := hstep ⟨n, hn'⟩
      by_cases h : i ≤ f (π.pos ⟨n, by omega⟩)
      · exact ih (by omega) i h
      · refine ⟨⟨n + 1, hn⟩, ?_⟩
        have e1 : (⟨n, hn'⟩ : Fin (p + q)).succ = ⟨n + 1, hn⟩ := rfl
        have e2 : (⟨n, hn'⟩ : Fin (p + q)).castSucc = ⟨n, by omega⟩ := rfl
        rw [e1, e2] at hs
        omega
  exact key (p + q) (Nat.lt_succ_self _) i (by
    have : (⟨p + q, Nat.lt_succ_self _⟩ : Fin (p + q + 1)) = Fin.last (p + q) := rfl
    rw [this, hN]
    exact hi)

theorem path_surj_fst {p q : ℕ} (π : LatticePath p q) (i : Fin (p + 1)) :
    ∃ k, (π.pos k).1 = i := by
  obtain ⟨k, hk⟩ := path_surj π (fun x => x.1.val) p (by simp only [π.start]; rfl)
    (by simp only [π.stop]; rfl) (fun k => by
      rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only <;> omega) i.val
    (Nat.le_of_lt_succ i.isLt)
  exact ⟨k, Fin.ext hk⟩

theorem path_surj_snd {p q : ℕ} (π : LatticePath p q) (i : Fin (q + 1)) :
    ∃ k, (π.pos k).2 = i := by
  obtain ⟨k, hk⟩ := path_surj π (fun x => x.2.val) q (by simp only [π.start]; rfl)
    (by simp only [π.stop]; rfl) (fun k => by
      rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only <;> omega) i.val
    (Nat.le_of_lt_succ i.isLt)
  exact ⟨k, Fin.ext hk⟩

section Flag

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

omit [Fintype S] [Fintype T] in
theorem flag_data {p q p' q' : ℕ} (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag T q)
    (π' : LatticePath p' q') (σ' : BarFlag S p') (τ' : BarFlag T q') (hn : p' + q' = p + q)
    (h : HEq (π'.flag σ' τ') (π.flag σ τ)) : p' = p ∧ q' = q := by
  have h' : Set.range (fun k => π'.flag σ' τ' k) = Set.range (fun k => π.flag σ τ k) := by
    revert h
    generalize π'.flag σ' τ' = a
    generalize π.flag σ τ = b
    revert a
    rw [hn]
    intro a h
    rw [eq_of_heq h]
  have r1 : ∀ {a b : ℕ} (π : LatticePath a b) (σ : BarFlag S a) (τ : BarFlag T b),
      Prod.fst '' Set.range (fun k => π.flag σ τ k) = Set.range σ := by
    intro a b π σ τ
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := path_surj_fst π i
      exact ⟨_, ⟨k, rfl⟩, congrArg σ hk⟩
  have r2 : ∀ {a b : ℕ} (π : LatticePath a b) (σ : BarFlag S a) (τ : BarFlag T b),
      Prod.snd '' Set.range (fun k => π.flag σ τ k) = Set.range τ := by
    intro a b π σ τ
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := path_surj_snd π i
      exact ⟨_, ⟨k, rfl⟩, congrArg τ hk⟩
  have e1 : Set.range σ' = Set.range σ := by rw [← r1 π' σ' τ', ← r1 π σ τ, h']
  have e2 : Set.range τ' = Set.range τ := by rw [← r2 π' σ' τ', ← r2 π σ τ, h']
  have card : ∀ {X : Type} [PartialOrder X] {m : ℕ} (f : BarFlag X m),
      (Set.range f).ncard = m + 1 := by
    intro X _ m f
    rw [← Set.image_univ, Set.ncard_image_of_injective _ f.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have c1 := congrArg Set.ncard e1
  have c2 := congrArg Set.ncard e2
  rw [card, card] at c1 c2
  omega

omit [Fintype S] [Fintype T] in
theorem flag_data_eq {p q : ℕ} (π π' : LatticePath p q) (σ σ' : BarFlag S p)
    (τ τ' : BarFlag T q) (h : π'.flag σ' τ' = π.flag σ τ) : σ' = σ ∧ τ' = τ ∧ π' = π := by
  have hk : ∀ k, σ' (π'.pos k).1 = σ (π.pos k).1 ∧ τ' (π'.pos k).2 = τ (π.pos k).2 := by
    intro k
    have := DFunLike.congr_fun h k
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have e1 : σ' = σ := by
    have : Set.range σ' = Set.range σ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := path_surj_fst π' i
        exact ⟨_, (hk k).1.symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := path_surj_fst π i
        exact ⟨_, (hk k).1⟩
    exact DFunLike.coe_injective ((StrictMono.range_inj σ'.strictMono σ.strictMono).1 this)
  have e2 : τ' = τ := by
    have : Set.range τ' = Set.range τ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := path_surj_snd π' i
        exact ⟨_, (hk k).2.symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := path_surj_snd π i
        exact ⟨_, (hk k).2⟩
    exact DFunLike.coe_injective ((StrictMono.range_inj τ'.strictMono τ.strictMono).1 this)
  refine ⟨e1, e2, ?_⟩
  subst e1 e2
  have : π'.pos = π.pos := by
    funext k
    exact Prod.ext (σ'.injective (hk k).1) (τ'.injective (hk k).2)
  cases π
  cases π'
  cases this
  rfl

end Flag

/-! ## The coefficient of the Eilenberg–Zilber map -/

section Coeff

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
  (F : Diagram R S) (G : Diagram R T)

theorem flagSum_induction' {q : ℤ} {motive : flagSum F q → Prop} (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (gen : ∀ (p : ℕ) (σ : BarFlag S p) (x : (flagValue F σ).X (q + (p : ℤ))),
      motive (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ x))) (z : flagSum F q) : motive z := by
  induction z using DirectSum.induction_on with
  | H_zero => exact zero
  | H_basic p y =>
    induction y using DirectSum.induction_on with
    | H_zero =>
      rw [map_zero]
      exact zero
    | H_basic σ x => exact gen p σ x
    | H_plus a b ha hb =>
      rw [map_add]
      exact add _ _ ha hb
  | H_plus a b ha hb => exact add _ _ ha hb

/-- On the flag of the lattice path `π` over `σ`, `τ`, the Eilenberg–Zilber map of `x ⊗ y`
is the `π`-term applied to the coefficients of `x` on `σ` and of `y` on `τ`. -/
theorem flagComp_ezBilin (n i j : ℤ) (h : i + j = n) {p q : ℕ} (π : LatticePath p q)
    (σ : BarFlag S p) (τ : BarFlag T q) (x : flagSum F i) (y : flagSum G j) :
    flagComp (F.tensor G) (p + q) (π.flag σ τ) n (ezBilin F G n i j h x y) =
      (exchangeSign R (parityOf i) (parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
        ((π.embed F G σ τ).f (n + ((p + q : ℕ) : ℤ))).hom
          (tensorIn (flagValue F σ) (flagValue G τ) (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ))
            (j + (q : ℤ)) (by omega) (flagComp F p σ i x ⊗ₜ[R] flagComp G q τ j y)) := by
  induction x using flagSum_induction' F with
  | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, smul_add]
    rw [ha, hb]
  | gen p' σ' a =>
    induction y using flagSum_induction' G with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, smul_zero]
    | add b c hb hc =>
      simp only [map_add, TensorProduct.tmul_add, smul_add]
      rw [hb, hc]
    | gen q' τ' b =>
      rw [ezBilin_gen]
      by_cases hc : ∃ (e1 : p' = p) (e2 : q' = q), HEq σ' σ ∧ HEq τ' τ
      · obtain ⟨rfl, rfl, hσ, hτ⟩ := hc
        obtain rfl := eq_of_heq hσ
        obtain rfl := eq_of_heq hτ
        rw [flagComp_self, flagComp_self]
        unfold ezTerm
        rw [LinearMap.sum_apply, map_sum, map_sum]
        rw [Finset.sum_eq_single π]
        · rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
            flagComp_self]
          rfl
        · intro π' _ hne
          rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
            flagComp_ne, smul_zero]
          intro _ hh
          exact hne (flag_data_eq π π' σ' σ' τ' τ' (eq_of_heq hh)).2.2
        · exact fun hh => absurd (Finset.mem_univ π) hh
      · have h0 : flagComp F p σ i (flagSumIn F p' i (flagIn F p' (i + (p' : ℤ)) σ' a)) ⊗ₜ[R]
            flagComp G q τ j (flagSumIn G q' j (flagIn G q' (j + (q' : ℤ)) τ' b)) = 0 := by
          by_cases h1 : ∃ _ : p' = p, HEq σ' σ
          · have h2 : ¬ ∃ _ : q' = q, HEq τ' τ := fun ⟨e2, hτ⟩ =>
              hc ⟨h1.1, e2, h1.2, hτ⟩
            rw [flagComp_ne G q τ j q' τ' b (fun e hh => h2 ⟨e, hh⟩), TensorProduct.tmul_zero]
          · rw [flagComp_ne F p σ i p' σ' a (fun e hh => h1 ⟨e, hh⟩), TensorProduct.zero_tmul]
        simp only [h0, map_zero, smul_zero]
        unfold ezTerm
        rw [LinearMap.sum_apply, map_sum, map_sum]
        refine Finset.sum_eq_zero fun π' _ => ?_
        rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
          flagComp_ne, smul_zero]
        intro e hh
        obtain ⟨e1, e2⟩ := flag_data π σ τ π' σ' τ' e hh
        subst e1 e2
        obtain ⟨hσ, hτ, _⟩ := flag_data_eq π π' σ σ' τ τ' (eq_of_heq hh)
        exact hc ⟨rfl, rfl, heq_of_eq hσ, heq_of_eq hτ⟩

end Coeff

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero.EZ
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero.EZ

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA.StratumTotal (flagShift)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

section Maps

variable {S : Type} [PartialOrder S] [Fintype S]

theorem flagComp_flagSumMap {F G : Diagram R S} (u : DiagramHom F G) (n : ℕ) (ρ : BarFlag S n)
    (q : ℤ) (x : flagSum F q) :
    flagComp G n ρ q (flagSumMap u q x) =
      ((u.app (ρ 0) (ρ (Fin.last n)) (ρ.monotone (Fin.zero_le _))).f (q + (n : ℤ))).hom
        (flagComp F n ρ q x) := by
  induction x using flagSum_induction' F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | gen p σ a =>
    rw [flagSumMap_in, flagColumnMap_in]
    by_cases h : ∃ e : p = n, HEq σ ρ
    · obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      rw [flagComp_self, flagComp_self]
    · rw [flagComp_ne G n ρ q p σ _ (fun e hh => h ⟨e, hh⟩),
        flagComp_ne F n ρ q p σ _ (fun e hh => h ⟨e, hh⟩), map_zero]

theorem flagComp_flagShift (F G : Diagram R S) (k : ℤ)
    (f : ∀ (a b : S) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) (n : ℕ) (ρ : BarFlag S n) (x : flagSum F q) :
    flagComp G n ρ q' (flagShift F G k f q q' hq x) =
      f (ρ 0) (ρ (Fin.last n)) (ρ.monotone (Fin.zero_le _)) (q + (n : ℤ)) (q' + (n : ℤ))
        (by omega) (flagComp F n ρ q x) := by
  induction x using flagSum_induction' F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | gen p σ a =>
    have e : flagShift F G k f q q' hq (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ a)) =
        flagSumIn G p q' (flagIn G p (q' + (p : ℤ)) σ
          (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
            (by omega) a)) := by
      simp only [flagShift, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
      try rfl
    rw [e]
    by_cases h : ∃ e : p = n, HEq σ ρ
    · obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      rw [flagComp_self, flagComp_self]
    · rw [flagComp_ne G n ρ q' p σ _ (fun e hh => h ⟨e, hh⟩),
        flagComp_ne F n ρ q p σ _ (fun e hh => h ⟨e, hh⟩), map_zero]

theorem flagComp_reindexSum {T : Type} [PartialOrder T] [Fintype T] (φ : S → T)
    (hφ : StrictMono φ) (hinj : Function.Injective φ) (G : Diagram R T) (n : ℕ)
    (ρ : BarFlag S n) (q : ℤ) (x : flagSum (comapDiagram φ hφ G) q) :
    flagComp G n (pushFlag φ hφ ρ) q (reindexSum φ hφ G q x) =
      flagComp (comapDiagram φ hφ G) n ρ q x := by
  induction x using flagSum_induction' (comapDiagram φ hφ G) with
  | zero => simp only [map_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
  | gen p σ a =>
    rw [reindexSum_in, reindexColumn_in]
    by_cases h : ∃ e : p = n, HEq σ ρ
    · obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      exact (flagComp_self G p (pushFlag φ hφ σ) q
          (show (flagValue G (pushFlag φ hφ σ)).X (q + (p : ℤ)) from a)).trans
        (flagComp_self (comapDiagram φ hφ G) p σ q a).symm
    · rw [flagComp_ne (comapDiagram φ hφ G) n ρ q p σ _ (fun e hh => h ⟨e, hh⟩)]
      refine flagComp_ne G n (pushFlag φ hφ ρ) q p (pushFlag φ hφ σ) a (fun e hh => h ?_)
      subst e
      refine ⟨rfl, heq_of_eq (DFunLike.ext _ _ fun i => hinj ?_)⟩
      exact DFunLike.congr_fun (eq_of_heq hh) i

theorem totalMap_f_apply {F G : Diagram R S} (u : DiagramHom F G) (n : ℤ) (z : flagSum F n) :
    ((totalMap u).f n).hom z = flagSumMap u n z := rfl

theorem reindexTotal_f_apply {T : Type} [PartialOrder T] [Fintype T] (φ : S → T)
    (hφ : StrictMono φ) (G : Diagram R T) (n : ℤ) (z : flagSum (comapDiagram φ hφ G) n) :
    ((reindexTotal φ hφ G).f n).hom z = reindexSum φ hφ G n z := rfl

theorem totalShift_f_apply (k : ℤ) (G : Diagram R S) (n : ℤ) (z : flagSum (shiftDiagram k G) n) :
    ((totalShift k G).f n).hom z =
      flagShift (shiftDiagram k G) G (-k)
        (fun a b h m m' e => castX (G.obj a b h) (show m - k = m' by omega)) n (n - k)
        (by omega) z := rfl

end Maps

section Prod

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

theorem prodStratum_injective {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    Function.Injective (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2) := by
  intro a b h
  have h1 := AugmentedCoherence.ProdInput.le_of_prodStratum_le (W := D.X) d (le_of_eq (show prodStratum D.X d a.1 a.2 = prodStratum D.X d b.1 b.2 from h))
  have h2 := AugmentedCoherence.ProdInput.le_of_prodStratum_le (W := D.X) d (le_of_eq (show prodStratum D.X d b.1 b.2 = prodStratum D.X d a.1 a.2 from h.symm))
  exact Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

variable {T X Y : FlowTriple P} {d : ProdDatum T X Y}
  {pin : ProductInput data d} (hp : ProductCoherent pin)
  (cohX : Coherent data X) (cohY : Coherent data Y) (cohT : Coherent data T)

/-- The coefficient of `prodMap (x ⊗ y)` on the image of the lattice path flag is the
Eilenberg–Zilber term followed by the product map of that flag. -/
theorem flagComp_prodMap (hez : HA.EZCommutes (relDiag cohX) (relDiag cohY))
    (n i j : ℤ) (hij : i + j = n) {p q : ℕ} (π : LatticePath p q)
    (α : BarFlag (D.X.Strata X) p) (β : BarFlag (D.X.Strata Y) q)
    (x : flagSum (relDiag cohX) i) (y : flagSum (relDiag cohY) j) :
    flagComp (bdDiag cohT) (p + q)
        (pushFlag _ (prodStratum_strictMono d) (π.flag α β)) (n - -1)
        (((prodMap hp cohX cohY cohT hez).f n).hom
          (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y))) =
      castX ((bdDiag cohT).obj
          (pushFlag _ (prodStratum_strictMono d) (π.flag α β) 0)
          (pushFlag _ (prodStratum_strictMono d) (π.flag α β) (Fin.last _))
          ((pushFlag _ (prodStratum_strictMono d) (π.flag α β)).monotone (Fin.zero_le _)))
        (show (n + ((p + q : ℕ) : ℤ)) - -1 = (n - -1) + ((p + q : ℕ) : ℤ) by omega)
        ((((prodHom hp cohX cohY cohT).app (π.flag α β 0) (π.flag α β (Fin.last _))
            ((π.flag α β).monotone (Fin.zero_le _))).f (n + ((p + q : ℕ) : ℤ))).hom
          ((exchangeSign R (parityOf i) (parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
            ((π.embed (relDiag cohX) (relDiag cohY) α β).f (n + ((p + q : ℕ) : ℤ))).hom
              (tensorIn (flagValue (relDiag cohX) α) (flagValue (relDiag cohY) β)
                (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) (by omega)
                (flagComp (relDiag cohX) p α i x ⊗ₜ[R] flagComp (relDiag cohY) q β j y)))) := by
  have h1 : ((ezArrow hez).f n).hom
      (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y)) =
      ezBilin (relDiag cohX) (relDiag cohY) n i j hij x y :=
    ezArrow_tensorIn _ _ hez n i j hij x y
  have h0 : ((prodMap hp cohX cohY cohT hez).f n).hom
        (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y)) =
      flagShift (shiftDiagram (-1) (bdDiag cohT)) (bdDiag cohT) (- -1)
        (fun a b h m m' e => castX ((bdDiag cohT).obj a b h) (show m - -1 = m' by omega))
        n (n - -1) (by omega)
        (reindexSum _ (prodStratum_strictMono d) (shiftDiagram (-1) (bdDiag cohT)) n
          (flagSumMap (prodHom hp cohX cohY cohT) n
            (ezBilin (relDiag cohX) (relDiag cohY) n i j hij x y))) := by
    unfold prodMap
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [h1, totalMap_f_apply, reindexTotal_f_apply, totalShift_f_apply]
  rw [h0]
  refine (flagComp_flagShift _ _ _ _ _ _ _ _ _ _).trans ?_
  refine congrArg _ ?_
  refine (flagComp_reindexSum _ (prodStratum_strictMono d) (prodStratum_injective d)
    (shiftDiagram (-1) (bdDiag cohT)) (p + q) (π.flag α β) n _).trans ?_
  refine (flagComp_flagSumMap _ _ _ _ _).trans ?_
  rw [flagComp_ezBilin (relDiag cohX) (relDiag cohY) n i j hij π α β x y]

end Prod

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero.EZ
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 12000

variable (c : GeomContext) (t : FlowTriple c.P) {a : c.F.X.Strata t}

/-- A class at a point is unchanged by a coboundary on that point. -/
theorem transfer (x : Pt c t a)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl a)) c.R)
    {v : c.R ⊗[ℤ] ↥((c.ω.O t a).fiber x.val)}
    {y y' : (relV c.data t (le_refl a)).X 0}
    (hy : atValue c t a x u v y) (he : readout c t x y = readout c t x y') :
    atValue c t a x u v y' := by
  let D := stalk c t x
  let r := (restriction c t x).f 0
  obtain ⟨z,hz,hv⟩ := hy
  have e : π D (r.hom y' - r.hom y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he.symm
  obtain ⟨b,hb⟩ := (π_zero_iff D _).mp e
  let w := (D.toCycles (-1) 0).hom b
  have hw : (D.iCycles 0).hom w = (D.d (-1) 0).hom b :=
    ConcreteCategory.congr_hom (D.toCycles_i (-1) 0) b
  have hp : (D.homologyπ 0).hom w = 0 :=
    (PureGluingProof.homologyπ_eq_zero_iff 0 w).mpr ⟨b,hw.symm⟩
  refine ⟨z + w, ?_, ?_⟩
  · change (D.iCycles 0).hom (z+w) = r.hom y'
    rw [map_add, hw, ← hb, show (D.iCycles 0).hom z = r.hom y from hz]
    abel
  · intro I a' p ha hN b' z' hb' hz'
    refine hv I a' p ha hN b' z' hb' ?_
    exact (show (D.homologyπ 0).hom z = (D.homologyπ 0).hom (z+w) by
      rw [map_add, hp, add_zero]).trans hz'

/-- Only a pushforward from a strictly deeper stratum can enter the top
vertex horizontally. Its restriction to this point is zero. -/
theorem vertex_exact (ha : a.codim = 0) (x : Pt c t a)
    (hx : (c.subB.atlas t a).baseStrata.level x.val = ⟨a, le_refl _⟩)
    (r : (augRel (c.coh t)).X (-1)) :
    readout c t x (relRead c t (vertexFlag a) ha (((augRel (c.coh t)).d (-1) 0).hom r)) = 0 := by
  let φ := AugmentedFlow.shiftMap (restriction c t x) (a.codim : ℤ)
  have e : (-1:ℤ)+1+(↑(0 : ℕ) : ℤ)-a.codim = 0 := by omega
  have hzero : ∀ (τ : BarFlag (c.F.X.Strata t) (0+1)) (l : τ 0 ≤ a)
      (r' : a ≤ τ (Fin.last (0+1))), flagFace τ 0 = vertexFlag a →
      ∀ z : (flagValue (relDiag (c.coh t)) τ).X ((-1:ℤ)+1+(↑(0 : ℕ) : ℤ)),
      localMap φ e (((flagMapTo (relDiag (c.coh t)) τ (vertexFlag a) l r').f
        ((-1:ℤ)+1+(↑(0 : ℕ) : ℤ))).hom z) = 0 := by
    intro τ l r' ht z
    apply localMap_vanish
    change relMap c.data t _ (le_refl a) l r' ≫ φ = 0
    rw [relMap, Category.assoc, show pushMap c.data t l (le_refl a) ≫ φ = 0 from
      AugBoundaryStratum.pushMap_res c t l (first_lt (vertexFlag a) ht).ne x hx, Limits.comp_zero]
  have hm := flagComp_flagD_eq_zero (G := relDiag (c.coh t)) (-1) 0 (vertexFlag a)
    (localMap φ e) (localMap_d φ e (-1+(↑(0:ℕ):ℤ)) (by omega)) (coface_zero c (vertexFlag a) ha) hzero r
  have hd : ((augRel (c.coh t)).d (-1) 0).hom r = flagD (relDiag (c.coh t)) (-1) r := by
    change ((totalDiagram (relDiag (c.coh t))).d (-1) (-1+1)).hom _ = _
    erw [totalDiagram_d]
    rfl
  rw [hd]
  unfold relRead
  simp only [LinearMap.comp_apply]
  erw [(c.coh t).extend_self]
  change π (stalk c t x) (((restriction c t x).f 0).hom
    (castX (relV c.data t (le_refl a)) e _)) = 0
  rw [← castX_hom_f]
  exact hm

def sg (X : FlowTriple c.P) : ℤ := ((X.vdim.negOnePow : ℤˣ) : ℤ)

theorem sg_sq : sg c t * sg c t = 1 :=
  congrArg Units.val (Int.units_mul_self t.vdim.negOnePow)

theorem source_vertex (h : c.F.X.Supp t)
    (μ : (augBd (c.coh t)).X 1) (y : (augRel (c.coh t)).X 0)
    (hb : c.IsBasicClass t h μ y) (κ : flagSum (c.below t h) (0+1))
    (hκ : c.incl t h (0+1) κ = μ)
    (x : Pt c t (c.top t h))
    (hx : (c.subB.atlas t (c.top t h)).baseStrata.level x.val = ⟨c.top t h, le_refl _⟩) :
    ∃ u, atValue c t (c.top t h) x u
      ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h 0 (vertexFlag (c.top t h)) rfl x.val)
      (sg c t • relRead c t (vertexFlag (c.top t h)) (c.codim_top t h) y) := by
  obtain ⟨u,W,hW,b,r,_,hy⟩ := normalized c t h μ y hb κ hκ
  have hv := value_at_vertex c t h u W hW x hx b
  have hv' := transfer c t x u (y' := relRead c t (vertexFlag (c.top t h)) (c.codim_top t h) y)
    hv (by rw [hy]; simp only [map_sub, vertex_exact c t (c.codim_top t h) x hx r, sub_zero])
  have hv'' := atValue_scale c t _ x u (sg c t) (sg_sq c t) hv'
  change atValue c t _ x u (sg c t • sg c t •
    ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h 0 (vertexFlag (c.top t h)) rfl x.val)) _ at hv''
  rw [sign_twice _ (sg_sq c t)] at hv''
  exact ⟨u,hv''⟩

variable {T A B : FlowTriple c.P} (d : ProdDatum T A B)

/-- Both preimages are interior, by order reflection for product strata. -/
theorem lift_point (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (z : Pt c T (prodStratum c.F.X d a b))
    (hz : (c.subB.atlas T (prodStratum c.F.X d a b)).baseStrata.level z.val =
      ⟨prodStratum c.F.X d a b, le_refl _⟩) :
    ∃ (x : Pt c A a) (y : Pt c B b),
      (c.subB.atlas A a).baseStrata.level x.val = ⟨a, le_refl _⟩ ∧
      (c.subB.atlas B b).baseStrata.level y.val = ⟨b, le_refl _⟩ ∧
      z.val.val = c.F.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.val.val, y.val.val)) := by
  obtain ⟨⟨x,y⟩,he⟩ := (c.data.ident.prod_isRestrictionOfProd d a b).2.2.2.2.2.2.2.2.2.2.2.1 z.val
  have hl : (c.F.toFlowCategoryDiagram.stratification T).level z.val.val = prodStratum c.F.X d a b := by
    have hlev : ∀ w, ((c.subB.atlas T (prodStratum c.F.X d a b)).baseStrata.level w).val =
        (c.F.toFlowCategoryDiagram.stratification T).level w.val := fun w => by
      rw [c.subB.baseStrata_eq]
      rfl
    exact (hlev z.val).symm.trans (congrArg Subtype.val hz)
  have hd : (c.F.toFlowCategoryDiagram.stratification T).level
      (c.F.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.val, y.val))) =
      prodStratum c.F.X d ((c.F.toFlowCategoryDiagram.stratification A).level x.val)
        ((c.F.toFlowCategoryDiagram.stratification B).level y.val) := by
    obtain ⟨k,q,h₁,h₂,rfl,rfl⟩ := d
    simp only [FModuleData.prodMap, eqToHom_refl, MonoidalCategory.tensor_id, Category.id_comp]
    exact c.F.toFlowCategoryDiagram.level_prod T k q h₁ h₂ x.val y.val
  have eq : ((c.F.toFlowCategoryDiagram.stratification A).level x.val,
      (c.F.toFlowCategoryDiagram.stratification B).level y.val) = (a,b) :=
    EZ.prodStratum_injective (D := c.F.toFlowCategoryDiagram) d (hd.symm.trans ((congrArg _ he.symm).trans hl))
  have hx : (c.subB.atlas A a).baseStrata.level x = ⟨a,le_refl _⟩ := by
    rw [c.subB.baseStrata_eq]
    exact Subtype.ext (congrArg Prod.fst eq)
  have hy : (c.subB.atlas B b).baseStrata.level y = ⟨b,le_refl _⟩ := by
    rw [c.subB.baseStrata_eq]
    exact Subtype.ext (congrArg Prod.snd eq)
  exact ⟨⟨x,hx.le⟩,⟨y,hy.le⟩,hx,hy,he⟩

open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence

def pathZero : LatticePath 0 0 := ⟨fun _ => (0,0),rfl,rfl,fun k => Fin.elim0 k⟩

theorem invZero : pathZero.invCount = 0 := by
  rw [CoherenceProd.invCount_eq_sum]
  simp

theorem signZero : cornerProdSign c d pathZero = SystemLift.eps T d.k.val := by
  simp only [cornerProdSign, invZero, Nat.cast_zero, zero_mul, add_zero, Int.negOnePow_zero,
    Units.val_one, mul_one]

include d in
theorem corner_sg : cornerSign c T 1 = sg c A * sg c B := by
  have hd := vdim_prod d
  simp only [cornerSign, sg, hd, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
    Units.val_neg, Units.val_one]
  norm_num

def multiply (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (y : (relV c.data A (le_refl a)).X 0) (z : (relV c.data B (le_refl b)).X 0) :
    (relV c.data T (le_refl (prodStratum c.F.X d a b))).X 0 :=
  ((prodVirtual (c.prods d).input (le_refl a) (le_refl b)).f 0).hom
    (tensorIn (relV c.data A (le_refl a)) (relV c.data B (le_refl b)) 0 0 0 (add_zero 0)
      (y ⊗ₜ[c.R] z))

theorem mul_scale (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (y : (relV c.data A (le_refl a)).X 0) (z : (relV c.data B (le_refl b)).X 0)
    (n m : ℤ) :
    multiply c d a b (n • y) (m • z) = (n*m) • multiply c d a b y z := by
  have e : (n • y) ⊗ₜ[c.R] (m • z) = (n*m) • (y ⊗ₜ[c.R] z) := by
    refine (map_zsmul ((TensorProduct.mk c.R _ _).flip (m • z)) n y).trans ?_
    rw [← smul_smul]
    exact congrArg (n • ·) (map_zsmul (TensorProduct.mk c.R _ _ y) m z)
  unfold multiply
  rw [e,map_zsmul,map_zsmul]

set_option allowUnsafeReducibility true in
attribute [local reducible] virtualRel
set_option allowUnsafeReducibility true in
attribute [local irreducible] prodVirtual prodApp

theorem value_prod (a : c.F.X.Strata A) (b : c.F.X.Strata B) (hb : b.codim = 0)
    (x : Pt c A a) (y : Pt c B b) (z : Pt c T (prodStratum c.F.X d a b))
    (hx : (c.subB.atlas A a).baseStrata.level x.val = ⟨a, le_refl _⟩)
    (hy : (c.subB.atlas B b).baseStrata.level y.val = ⟨b, le_refl _⟩)
    (he : z.val.val = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.val.val, y.val.val)))
    (v : ↥((c.ω.O A a).fiber x.val)) (v' : ↥((c.ω.O B b).fiber y.val))
    (V : ↥((c.ω.O T (prodStratum c.F.X d a b)).fiber z.val))
    (hV : IsProdValue c d a b x.val y.val z.val v v' V)
    (uA : GA.NormalProductLaws (closedA c.data A (le_refl a)) c.R)
    (uB : GA.NormalProductLaws (closedA c.data B (le_refl b)) c.R)
    (uT : GA.NormalProductLaws (closedA c.data T (le_refl (prodStratum c.F.X d a b))) c.R)
    (g : (relV c.data A (le_refl a)).X 0) (g' : (relV c.data B (le_refl b)).X 0)
    (hg : atValue c A a x uA ((1:c.R) ⊗ₜ[ℤ] v) g)
    (hg' : atValue c B b y uB ((1:c.R) ⊗ₜ[ℤ] v') g') :
    atValue c T _ z uT ((1:c.R) ⊗ₜ[ℤ] V) (multiply c d a b g g') := by
  obtain ⟨zA,hA,hvA⟩ := hg
  obtain ⟨zB,hB,hvB⟩ := hg'
  obtain ⟨zT,hT,hvT⟩ := Product.proved c d a b uA uB uT x y z hx hy he v v' V hV
    g g' zA zB hA.symm hB.symm hvA hvB
  unfold multiply
  refine ⟨zT,?_,?_⟩
  · with_reducible exact hT
  rw [hb,prodSignValue,Nat.cast_zero,mul_zero,Int.negOnePow_zero,Units.val_one,one_smul] at hvT
  exact hvT

/-- The unique zero-length shuffle acts by the identity on both endpoints. -/
theorem embedZero {R S U : Type} [CommRing R] [PartialOrder S] [Fintype S]
    [PartialOrder U] [Fintype U] (F : Diagram R S) (G : Diagram R U) (a : S) (b : U) :
    pathZero.embed F G (vertexFlag a) (vertexFlag b) =
      𝟙 ((F.tensor G).obj (a,b) (a,b) le_rfl) :=
  (F.tensor G).map_id (le_refl (a,b))

theorem sign_ez_zero (R : Type) [CommRing R] :
    exchangeSign R (parityOf 0) (parityOf (↑(0:ℕ):ℤ)) * (-1:R)^pathZero.invCount = 1 := by
  simp [exchangeSign, parityOf, invZero]

def imageProd (x : (augRel (c.coh A)).X 0) (y : (augRel (c.coh B)).X 0) :
    flagSum (bdDiag (c.coh T)) (0+1) :=
  ((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T) (c.prods d).ez).f 0).hom
    (tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0) (x ⊗ₜ[c.R] y))

def raw (s : c.F.X.Strata t) (x : (augRel (c.coh t)).X 0) :
    (relTerm c.data t (le_refl s)).X 0 :=
  flagComp (relDiag (c.coh t)) 0 0 (vertexFlag s) x

private theorem vertex_mapped {R S U : Type} [CommRing R] [PartialOrder S] [Fintype S]
    [PartialOrder U] [Fintype U] (F : Diagram R S) (G : Diagram R U) (H : Diagram R (S × U))
    (u : DiagramHom (F.tensor G) H) (a : S) (b : U) (x : flagSum F 0) (y : flagSum G 0) :
    let α := vertexFlag a
    let β := vertexFlag b
    let ρ := pathZero.flag α β
    let n := (0:ℤ) + (↑(0+0:ℕ):ℤ)
    ((u.app (ρ 0) (ρ (Fin.last _)) (ρ.monotone (Fin.zero_le _))).f n).hom
      ((exchangeSign R (parityOf 0) (parityOf (↑(0:ℕ):ℤ)) * (-1:R)^pathZero.invCount) •
       ((pathZero.embed F G α β).f n).hom
         (tensorIn (flagValue F α) (flagValue G β) n (0 + (↑(0:ℕ):ℤ)) (0 + (↑(0:ℕ):ℤ))
           (by unfold n; omega) (EZ.flagComp F 0 α 0 x ⊗ₜ[R] EZ.flagComp G 0 β 0 y))) =
    ((u.app (a,b) (a,b) le_rfl).f 0).hom
      (tensorIn (F.obj a a le_rfl) (G.obj b b le_rfl) 0 0 0 (add_zero 0)
        (EZ.flagComp F 0 α 0 x ⊗ₜ[R] EZ.flagComp G 0 β 0 y)) := by
  dsimp only
  rw [sign_ez_zero, one_smul, embedZero]
  rfl

theorem coefficient (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (x : (augRel (c.coh A)).X 0) (y : (augRel (c.coh B)).X 0) :
    flagComp (bdDiag (c.coh T)) (0+1) 0 (vertexFlag (prodStratum c.F.X d a b))
      (imageProd c d x y) =
      ((prodApp (c.prods d).input (le_refl a) (le_refl b)).f 0).hom
        (tensorIn (relTerm c.data A (le_refl a)) (relTerm c.data B (le_refl b)) 0 0 0
          (add_zero 0) (raw c A a x ⊗ₜ[c.R] raw c B b y)) := by
  have h := EZ.flagComp_prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T)
    (c.prods d).ez 0 0 0 (add_zero 0) pathZero (vertexFlag a) (vertexFlag b) x y
  refine h.trans ?_
  refine Eq.trans (show castX _ _ _ = _ from castX_rfl _ _ _) ?_
  have hh := vertex_mapped (relDiag (c.coh A)) (relDiag (c.coh B)) _
    (prodHom (c.prods d).prod (c.coh A) (c.coh B) (c.coh T)) a b x y
  dsimp only at hh
  with_reducible refine Eq.trans hh ?_
  dsimp only [prodHom, tensorDiagramHom, raw, EZ.flagComp, flagComp, relDiag]
  dsimp only [comapDiagram, shiftDiagram, bdDiag, Diagram.tensor, flagValue,
    pushFlag, shiftCx, relTerm, vertexFlag, LatticePath.flag, pathZero]

private theorem cancel_shift {R : Type} [CommRing R] {B C : ComplexOf R} (e : B = C)
    (n : ℤ) (v : C.X (n - -1)) :
    ((eqToHom e).f (n - -1)).hom
      (((eqToHom (congrArg (shiftCx (-1)) e.symm)).f n).hom v) = v := by
  subst e
  rfl

private theorem tensor_zero {R : Type} [CommRing R] {k l : ℤ}
    (C D : ComplexOf R) (hk : k = 0) (hl : l = 0)
    (x : C.X (0-k)) (y : D.X (0-l)) :
    castX (tensorCx C D) (show 0 - (k+l) = 0 by omega)
      (shiftTensorAux k l C D 0
        (tensorIn (shiftCx k C) (shiftCx l D) 0 0 0 (add_zero 0) (x ⊗ₜ[R] y))) =
      tensorIn C D 0 0 0 (add_zero 0)
        (castX C (show 0-k = 0 by omega) x ⊗ₜ[R] castX D (show 0-l = 0 by omega) y) := by
  subst k l
  rw [shiftTensorAux_in]
  have h : shiftSign R (0 * (0 - 0)) = 1 := by simp [shiftSign,parityOf]
  rw [h, one_smul]
  rfl

private theorem shift_product {R : Type} [CommRing R] {k l m : ℤ}
    (C D E : ComplexOf R) (f : tensorCx C D ⟶ E) (hk : k = 0) (hl : l = 0)
    (hm : 0 - -1 - m = 0) (hh : k + l = -1 + m)
    (x : C.X (0-k)) (y : D.X (0-l)) :
    (E.XIsoOfEq hm).hom.hom
      (((shiftTensor k l C D ≫ AugmentedFlow.shiftMap f (k+l) ≫ shiftCast (-1) m (k+l) hh E).f 0).hom
        (tensorIn (shiftCx k C) (shiftCx l D) 0 0 0 (add_zero 0) (x ⊗ₜ[R] y))) =
    (f.f 0).hom (tensorIn C D 0 0 0 (add_zero 0)
      (castX C (show 0-k = 0 by omega) x ⊗ₜ[R] castX D (show 0-l = 0 by omega) y)) := by
  subst k l
  have em : m = 1 := by omega
  subst m
  have h := tensor_zero C D (k := 0) (l := 0) rfl rfl x y
  exact congrArg (f.f 0).hom h

theorem prod_app (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (ha : a.codim = 0) (hb : b.codim = 0)
    (h : (prodStratum c.F.X d a b).codim = 1)
    (x : (relTerm c.data A (le_refl a)).X 0) (y : (relTerm c.data B (le_refl b)).X 0) :
    ((relV c.data T (le_refl (prodStratum c.F.X d a b))).XIsoOfEq
      (show 0 - -1 - ((prodStratum c.F.X d a b).codim : ℤ) = 0 by omega)).hom.hom
      (((eqToHom (bdTerm_of_not c.data T (le_refl (prodStratum c.F.X d a b))
        (not_isTopPair_prod (D := c.F.toFlowCategoryDiagram) (d := d) a a b b))).f (0 - -1)).hom
        (((prodApp (c.prods d).input (le_refl a) (le_refl b)).f 0).hom
          (tensorIn (relTerm c.data A (le_refl a)) (relTerm c.data B (le_refl b)) 0 0 0
            (add_zero 0) (x ⊗ₜ[c.R] y)))) =
      multiply c d a b (castX (relV c.data A (le_refl a)) (show 0-(a.codim:ℤ) = 0 by omega) x)
        (castX (relV c.data B (le_refl b)) (show 0-(b.codim:ℤ) = 0 by omega) y) := by
  simp only [prodApp, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [cancel_shift]
  unfold multiply prodComp
  have hs := shift_product (k := (a.codim:ℤ)) (l := (b.codim:ℤ))
    (m := ((prodStratum c.F.X d a b).codim:ℤ)) (relV c.data A (le_refl a)) (relV c.data B (le_refl b))
    (relV c.data T (le_refl (prodStratum c.F.X d a b)))
    (prodVirtual (c.prods d).input (le_refl a) (le_refl b)) (by omega) (by omega)
    (by omega) (by omega) x y
  unfold relTerm
  with_reducible exact hs

set_option maxHeartbeats 1700000 in
theorem on_product (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (ha : a.codim = 0) (hb : b.codim = 0)
    (h : (prodStratum c.F.X d a b).codim = 1)
    (x : (augRel (c.coh A)).X 0) (y : (augRel (c.coh B)).X 0)
    (z : Pt c T (prodStratum c.F.X d a b)) :
    onFlag c T (vertexFlag (prodStratum c.F.X d a b)) h z (imageProd c d x y) =
      readout c T z (multiply c d a b (relRead c A (vertexFlag a) ha x)
        (relRead c B (vertexFlag b) hb y)) := by
  unfold onFlag
  rw [LinearMap.comp_apply]
  erw [coefficient c d a b x y]
  rw [evalAt_apply]
  unfold relRead
  simp only [LinearMap.comp_apply]
  erw [(c.coh T).extend_self, (c.coh A).extend_self, (c.coh B).extend_self]
  exact congrArg (readout c T z) (prod_app c d a b ha hb h (raw c A a x) (raw c B b y))

/-- At the product vertex, the codimension one corner value on the target
equals the product of the two values with the system sign. -/
theorem compare_vertex (hT : c.F.X.Supp T) (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (x : Pt c A (c.top A hA)) (y : Pt c B (c.top B hB))
    (z : Pt c T (prodStratum c.F.X d (c.top A hA) (c.top B hB)))
    (hx : (c.subB.atlas A (c.top A hA)).baseStrata.level x.val = ⟨c.top A hA, le_refl _⟩)
    (hy : (c.subB.atlas B (c.top B hB)).baseStrata.level y.val = ⟨c.top B hB, le_refl _⟩)
    (hz : (c.subB.atlas T (prodStratum c.F.X d (c.top A hA) (c.top B hB))).baseStrata.level
      z.val = ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), le_refl _⟩)
    (he : z.val.val = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.val.val, y.val.val)))
    (hs : prodStratum c.F.X d (c.top A hA) (c.top B hB) ≠ c.top T hT)
    (uA : GA.NormalProductLaws (closedA c.data A (le_refl (c.top A hA))) c.R)
    (uB : GA.NormalProductLaws (closedA c.data B (le_refl (c.top B hB))) c.R)
    (uT : GA.NormalProductLaws (closedA c.data T
      (le_refl (prodStratum c.F.X d (c.top A hA) (c.top B hB)))) c.R)
    (g : (relV c.data A (le_refl (c.top A hA))).X 0)
    (g' : (relV c.data B (le_refl (c.top B hB))).X 0)
    (w : (relV c.data T (le_refl (prodStratum c.F.X d (c.top A hA) (c.top B hB)))).X 0)
    (hg : atValue c A _ x uA
      ((1:c.R) ⊗ₜ[ℤ] cornerSection c A hA 0 (vertexFlag (c.top A hA)) rfl x.val) (sg c A • g))
    (hg' : atValue c B _ y uB
      ((1:c.R) ⊗ₜ[ℤ] cornerSection c B hB 0 (vertexFlag (c.top B hB)) rfl y.val) (sg c B • g'))
    (hw : let s := prodStratum c.F.X d (c.top A hA) (c.top B hB)
          let τ := snocFlag (vertexFlag s) (c.top T hT)
            (lt_of_le_of_ne (FModule.Strata.le_top c.F.X T hT _) hs)
          atValue c T s z uT
            (cornerSign c T 1 • ((1:c.R) ⊗ₜ[ℤ] cornerSection c T hT 1 τ
              (snocFlag_last _ _ _) z.val)) w) :
    readout c T z w = SystemLift.eps T d.k.val •
      readout c T z (multiply c d (c.top A hA) (c.top B hB) g g') := by
  let a := c.top A hA
  let b := c.top B hB
  let s := prodStratum c.F.X d a b
  let τ := snocFlag (vertexFlag s) (c.top T hT)
    (lt_of_le_of_ne (FModule.Strata.le_top c.F.X T hT _) hs)
  have hτ : τ (Fin.last 1) = c.top T hT := snocFlag_last _ _ _
  let v := cornerSection c T hT 1 τ hτ z.val
  let ε := SystemLift.eps T d.k.val
  obtain ⟨V,hV,hpv⟩ := CoherenceProd.proved CoherenceChart.proved c d hT hA hB 0 0
    (vertexFlag a) (vertexFlag b) rfl rfl (c.codim_top A hA) (c.codim_top B hB)
    pathZero τ (fun i => snocFlag_cast _ _ _ i) hτ x.val y.val z.val z.val he rfl
  have ev : V = ε • v := by
    rw [signZero] at hV
    exact eq_of_heq hV
  have hv := value_prod c d a b (c.codim_top B hB) x y z hx hy he _ _ V hpv
    uA uB uT (sg c A • g) (sg c B • g') hg hg'
  have hv' := atValue_scale c T s z uT ε (parity_sq c T _) hv
  have et : (1:c.R) ⊗ₜ[ℤ] V = ε • ((1:c.R) ⊗ₜ[ℤ] v) := by
    rw [ev]
    exact map_zsmul (TensorProduct.mk ℤ c.R _ 1) _ _
  rw [et, sign_twice ε (parity_sq c T _), mul_scale] at hv'
  have hn := atValue_scale c T s z uT (cornerSign c T 1) (sign_sq c T 1) hw
  rw [sign_twice _ (sign_sq c T 1), corner_sg c d] at hn
  have hcomp := atValue_unique c T z hz uT hn hv'
  rw [map_zsmul, map_zsmul, map_zsmul, smul_comm ε] at hcomp
  have hs' : (sg c A * sg c B) * (sg c A * sg c B) = 1 := by
    rw [← corner_sg c d, sign_sq]
  simpa only [sign_twice _ hs'] using congrArg ((sg c A * sg c B) • ·) hcomp

theorem vertex_vanish (hT : c.F.X.Supp T) (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0)
    (h₀ : c.IsBasicClass T hT μ₀ x₀)
    (μA : (augBd (c.coh A)).X 1) (xA : (augRel (c.coh A)).X 0)
    (h₁ : c.IsBasicClass A hA μA xA)
    (μB : (augBd (c.coh B)).X 1) (xB : (augRel (c.coh B)).X 0)
    (h₂ : c.IsBasicClass B hB μB xB)
    (νA : flagSum (c.below A hA) (0 + 1)) (hνA : c.incl A hA (0 + 1) νA = μA)
    (νB : flagSum (c.below B hB) (0 + 1)) (hνB : c.incl B hB (0 + 1) νB = μB)
    (κ₀ : flagSum (c.below T hT) (0 + 1)) (w : flagSum (bdDiag (c.coh T)) 0)
    (hw : (μ₀ : flagSum (bdDiag (c.coh T)) (0 + 1)) =
      c.incl T hT (0 + 1) κ₀ + flagD (bdDiag (c.coh T)) 0 w)
    (hs : prodStratum c.F.X d (c.top A hA) (c.top B hB) ≠ c.top T hT)
    (hc : (prodStratum c.F.X d (c.top A hA) (c.top B hB)).codim = 1)
    (z : Pt c T (prodStratum c.F.X d (c.top A hA) (c.top B hB)))
    (hz : (c.subB.atlas T (prodStratum c.F.X d (c.top A hA) (c.top B hB))).baseStrata.level
      z.val = ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), le_refl _⟩) :
    onFlag c T (vertexFlag (prodStratum c.F.X d (c.top A hA) (c.top B hB))) hc z
      (c.incl T hT (0+1) κ₀ - SystemLift.eps T d.k.val • imageProd c d xA xB) = 0 := by
  let a := c.top A hA
  let b := c.top B hB
  let s := prodStratum c.F.X d a b
  obtain ⟨u,W,hW,bT,_,hβ,_⟩ := beta_of_basic c hT μ₀ x₀ h₀ κ₀ w hw
  obtain ⟨x,y,hx,hy,he⟩ := lift_point c d a b z hz
  obtain ⟨uA,hg⟩ := source_vertex c A hA μA xA h₁ νA hνA x hx
  obtain ⟨uB,hg'⟩ := source_vertex c B hB μB xB h₂ νB hνB y hy
  let τ := snocFlag (vertexFlag s) (c.top T hT)
    (lt_of_le_of_ne (FModule.Strata.le_top c.F.X T hT _) hs)
  have hτ : τ (Fin.last 1) = c.top T hT := snocFlag_last _ _ _
  have hcl := ClosedValue.proved c T hT u W hW (bT+w) κ₀ hβ
  let uT := laws c T s
  have hv := P1Value.proved c T hT u W hW (bT+w) κ₀ hβ hcl (le_refl 1) τ hτ hc z hz uT
  rw [map_sub, map_zsmul, beta_readout c T hT (vertexFlag s) hc hs z hz W (bT+w) κ₀ hβ,
    pow_zero, one_smul, on_product c d a b (c.codim_top A hA) (c.codim_top B hB) hc xA xB z]
  exact sub_eq_zero.mpr (compare_vertex c d hT hA hB x y z hx hy hz he hs
    uA uB uT _ _ _ hg hg' hv)

end ImplicitAtlas.Full.FA.AugBoundaryProd.PZero
end

namespace ImplicitAtlas.Full.FA.AugBoundaryProd
open PZero ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 600000

/-- The point restriction of the signed product difference is exact on the singleton flag. -/
theorem point_p0_proved : ProdPointZeroStatement := by
  intro c T A B d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ _ w hw f hf hs
  intro s p σ hσ hp
  change p = 0 at hp
  subst p
  intro hc x hx
  apply point_to_exact c T hT σ hc x
  rw [map_sub, map_zsmul, hf]
  let τ := pushFlag _ (belowTop (c.top T hT)).strictMono σ
  let a := prodStratum c.F.X d (c.top A hA) (c.top B hB)
  have hτ : vertexFlag a = τ := by
    refine DFunLike.ext _ _ fun i => ?_
    rw [show i = Fin.last 0 by omega]
    exact (congrArg Subtype.val hσ).symm
  have hk : ∀ γ : BarFlag (c.F.X.Strata T) 0, vertexFlag a = γ →
      ∀ (h : (γ 0).codim = 1) (z : Pt c T (γ 0)),
      (c.subB.atlas T (γ 0)).baseStrata.level z.val = ⟨γ 0,le_refl _⟩ →
      onFlag c T γ h z (c.incl T hT (0+1) κ₀ - SystemLift.eps T d.k.val •
        imageProd c d xA xB) = 0 := by
    rintro _ rfl h z hz
    exact vertex_vanish c d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂
      νA hνA νB hνB κ₀ w hw hs h z hz
  exact hk τ hτ hc x hx

end ImplicitAtlas.Full.FA.AugBoundaryProd


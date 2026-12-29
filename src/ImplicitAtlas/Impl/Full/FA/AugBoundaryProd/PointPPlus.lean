import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Input.Main
import ImplicitAtlas.Specs.Full.FA.AugBoundaryProdPointCases
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Closed
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Coherence.Main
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
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.Main
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Combinatorics
import ImplicitAtlas.Impl.Full.FA.CornerAtlas.Slots

/- Adapted from the shared FACE flag calculus and PROD shuffle calculations.
   The two namespaces separate the indexing conventions for projections. -/
/-! Components of total cochains of a homotopy diagram on a single strict flag, their behaviour
under the standard maps, and the component of a total differential on a saturated flag. -/

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag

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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag

end


noncomputable section
open CategoryTheory
open scoped Classical DirectSum TensorProduct
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end


/-! Transport of signed orientation values along a face, Pardon (7.2.5). -/
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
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
    (by simp only [map_zsmul, hb]; with_unfolding_all rfl)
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end


open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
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

theorem relRead_pos (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p)
    (hp : 1 ≤ p) (w : (relV c.data t (le_refl (c.top t h))).X 0)
    (b : flagSum (bdDiag (c.coh t)) 0) :
    relRead c t σ hc (((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom w -
      ((augArrow (c.coh t)).f 0).hom b) =
      -(((extendMap c.data t (le_refl (σ 0)) (σ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom
        (cornerComponent c t p hp σ hc b)) := by
  have h0 : flagComp (relDiag (c.coh t)) 0 p σ
      (((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom w) = 0 :=
    flagComp_gen_len σ (vertexFlag (c.top t h)) (by omega) _
  have hn : ¬ IsTopPair (σ 0) (σ (Fin.last p)) := fun e => by have := e.1; omega
  have h1 := flagComp_flagSumMap (bdArrow (c.coh t)) 0 p σ b
  change _ = ((bdArrowApp c.data t (σ.monotone (Fin.zero_le (Fin.last p)))).f _).hom _ at h1
  rw [bdArrowApp, dif_neg hn] at h1
  rw [map_sub]
  unfold relRead
  simp only [LinearMap.comp_apply]
  erw [h0]
  simp only [map_zero, zero_sub]
  erw [h1]
  rw [cast_eq_iso]
  rfl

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
end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum (evalAt residuePoint compVal0)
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

-- The following construction uses the corner theorem through its upstream interface.
theorem source_value (hCV : CornerValueStatement) (h : c.F.X.Supp X)
    (u : GA.NormalProductLaws (closedA c.data X (le_refl (c.top X h))) c.R)
    (W : (HA.cone (c.vArrow X h)).cycles 0)
    (hv : ConeValueHyp c X h u W)
    (b : flagSum (bdDiag (c.coh X)) 0) (κ : flagSum (c.below X h) (0+1))
    (hβ : BetaEq c X h W b κ)
    (p : ℕ) (σ : BarFlag (c.F.X.Strata X) p)
    (hσ : σ (Fin.last p) = c.top X h) (hc : (σ 0).codim = p)
    (x : Pt c X (σ 0)) (hx : (c.subB.atlas X (σ 0)).baseStrata.level x.val = ⟨σ 0,le_refl _⟩) :
    ∃ u0, atValue c X (σ 0) x u0
      ((-cornerSign c X p) • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c X h p σ hσ x.val))
      (relRead c X σ hc
        (((relTop (c.coh X) (c.top X h) (c.codim_top X h)).f 0).hom
          (((HA.cone (c.vArrow X h)).iCycles 0).hom W).2 - ((augArrow (c.coh X)).f 0).hom b)) := by
  by_cases hp : 1 ≤ p
  · let u0 := laws c X (σ 0)
    refine ⟨u0,?_⟩
    rw [relRead_pos c X h σ hc hp]
    have h0 : atValue c X (σ 0) x u0
        (cornerSign c X p • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c X h p σ hσ x.val))
        (((extendMap c.data X (le_refl (σ 0)) (σ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom
          (cornerComponent c X p hp σ hc b)) :=
      hCV c X h u W hv b κ hβ p hp σ hσ hc x hx u0
    simpa only [neg_one_smul, neg_zsmul, one_zsmul, one_smul] using
      atValue_scale c X _ x u0 (-1) (by decide) h0
  · have hp0 : p = 0 := by omega
    subst p
    obtain rfl : σ = vertexFlag (c.top X h) := by
      exact DFunLike.ext _ _ fun i => by rw [show i = Fin.last 0 by omega]; exact hσ
    refine ⟨u,?_⟩
    have key := value_at_vertex c X h u W hv x hx b

    have hsign : -cornerSign c X 0 = ((X.vdim.negOnePow : ℤˣ) : ℤ) := by
      simp [cornerSign]
    rw [hsign]
    exact key

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.Flag
end

open ImplicitAtlas.Full.FA.AugBoundaryProd
/-
The coefficient of the Eilenberg–Zilber map on a lattice path flag: only the pair of flags
it was built from, and that lattice path, contribute.  (XT3_FLOER_AUG_BDRY_PROD)
-/

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.EZ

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
    (a : (flagValue G σ).X (q + (m : ℤ))) (h : ∀ _e : m = n, ¬ HEq σ ρ) :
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

variable {S T : Type} [PartialOrder S] [PartialOrder T]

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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.EZ
end


open ImplicitAtlas.Full.FA.AugBoundaryProd
/-
Every stratum below a product stratum is a product stratum, the order on product strata is the
product order, and a saturated chain of pairs is a lattice path flag.  (XT3_FLOER_AUG_BDRY_PROD)
-/

open CategoryTheory
open scoped Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.EZ

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.FlowFactors.ProdFaceAux
open ImplicitAtlas.Full.FA.CofibrantExists
open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000

section Words

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

theorem flowCast_le {s s' : FlowTriple P} (hs : s = s') (h : FlowFactors s = FlowFactors s')
    (a b : FlowFactors s) : cast h a ≤ cast h b ↔ a ≤ b := by
  subst hs
  rfl

variable (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)

/-- The index of the left factor of the product stratum. -/
def leftIdx : Fin (CofibrantExists.prodStratum k q hl hr).m := ⟨0, Nat.succ_pos 1⟩

/-- The index of the right factor of the product stratum. -/
def rightIdx : Fin (CofibrantExists.prodStratum k q hl hr).m := ⟨1, Nat.lt_succ_self 1⟩

theorem left_eq_factor :
    t.left k q hl = (CofibrantExists.prodStratum k q hl hr).factor (leftIdx k q hl hr) :=
  ((concat_factor_left t k q hl hr (FlowFactors.top _) (FlowFactors.top _) (leftIdx k q hl hr)
    ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor _ _)).symm

theorem right_eq_factor :
    t.right k q hr = (CofibrantExists.prodStratum k q hl hr).factor (rightIdx k q hl hr) :=
  ((concat_factor_right t k q hl hr (FlowFactors.top _) (FlowFactors.top _) (rightIdx k q hl hr)
    ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor _ _)).symm

theorem idx_cases (i : Fin (CofibrantExists.prodStratum k q hl hr).m) :
    i = leftIdx k q hl hr ∨ i = rightIdx k q hl hr := by
  have h2 : i.val < 2 := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

/-- The blocks of the glued decomposition are the pieces it was glued from. -/
theorem words_glue
    (y : ∀ i : Fin (CofibrantExists.prodStratum k q hl hr).m,
      FlowFactors ((CofibrantExists.prodStratum k q hl hr).factor i))
    (e : Coarsens (concat t k q hl hr
        (cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm) (y (leftIdx k q hl hr)))
        (cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm) (y (rightIdx k q hl hr))))
      (CofibrantExists.prodStratum k q hl hr)) :
    ∀ i, word e i = y i := by
  let i0 := leftIdx k q hl hr
  let i1 := rightIdx k q hl hr
  have hA : t.left k q hl = (CofibrantExists.prodStratum k q hl hr).factor i0 :=
    left_eq_factor k q hl hr
  have hB : t.right k q hr = (CofibrantExists.prodStratum k q hl hr).factor i1 :=
    right_eq_factor k q hl hr
  let w := concat t k q hl hr (cast (congrArg FlowFactors hA.symm) (y i0))
    (cast (congrArg FlowFactors hB.symm) (y i1))
  have hell : w.ell = (y i0).ell + (y i1).ell := concatC_ell t k q hl hr hA hB (y i0) (y i1)
  have hmm : w.m = (y i0).m + (y i1).m := concatC_m t k q hl hr hA hB (y i0) (y i1)
  have ha0 : ((CofibrantExists.prodStratum k q hl hr).a i0.castSucc).val = 0 := by
    have e0 : i0.castSucc = 0 := rfl
    rw [e0, (CofibrantExists.prodStratum k q hl hr).a_first]
    rfl
  have ha1 : ((CofibrantExists.prodStratum k q hl hr).a i1.castSucc).val = k.val := by
    have := concatC_a_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
      (FlowFactors.top (t.right k q hr)) i1.castSucc 0 rfl
    refine this.trans ?_
    rw [(FlowFactors.top (t.right k q hr)).a_first]
    rfl
  have vert0 : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i0).ell + 1)), r.val = r'.val →
      w.j r = ((CofibrantExists.prodStratum k q hl hr).pos i0).emb ((y i0).j r') := by
    intro r r' h
    apply Fin.ext
    rw [prodStratum_pos, ha0, Nat.zero_add]
    exact concatC_j_left t k q hl hr hA hB (y i0) (y i1) r r' h
  have vert1 : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i1).ell + 1)),
      r.val = (y i0).ell + r'.val →
      w.j r = ((CofibrantExists.prodStratum k q hl hr).pos i1).emb ((y i1).j r') := by
    intro r r' h
    apply Fin.ext
    rw [prodStratum_pos, ha1]
    exact concatC_j_right t k q hl hr hA hB (y i0) (y i1) r r' h
  have brk0 : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i0).m + 1)), r.val = r'.val →
      bp w r = CofibrantExists.shift i0 (bp (y i0) r') := by
    intro r r' h
    refine Prod.ext ?_ (concatC_label_left t k q hl hr hA hB (y i0) (y i1) r r' h)
    exact vert0 _ _ (concatC_a_left t k q hl hr hA hB (y i0) (y i1) r r' h)
  have brk1 : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i1).m + 1)), r.val = (y i0).m + r'.val →
      bp w r = CofibrantExists.shift i1 (bp (y i1) r') := by
    intro r r' h
    refine Prod.ext ?_ (concatC_label_right t k q hl hr hA hB (y i0) (y i1) r r' h)
    exact vert1 _ _ (concatC_a_right t k q hl hr hA hB (y i0) (y i1) r r' h)
  have hi : ∀ i : Fin (CofibrantExists.prodStratum k q hl hr).m, i = i0 ∨ i = i1 :=
    idx_cases k q hl hr
  have hell' : (concat t k q hl hr
      (cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm) (y (leftIdx k q hl hr)))
      (cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm) (y (rightIdx k q hl hr)))).ell =
      (y i0).ell + (y i1).ell := hell
  have hmm' : (concat t k q hl hr
      (cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm) (y (leftIdx k q hl hr)))
      (cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm) (y (rightIdx k q hl hr)))).m =
      (y i0).m + (y i1).m := hmm
  intro i
  refine word_eq_of_sets e y ?_ ?_ ?_ ?_ i
  · intro i k'
    rcases hi i with rfl | rfl
    · exact ⟨⟨k'.val, by have := k'.isLt; omega⟩, vert0 _ _ rfl⟩
    · exact ⟨⟨(y i0).ell + k'.val, by have := k'.isLt; omega⟩, vert1 _ _ rfl⟩
  · intro r
    have := r.isLt
    by_cases h : r.val ≤ (y i0).ell
    · exact ⟨i0, ⟨r.val, by omega⟩, vert0 _ _ rfl⟩
    · exact ⟨i1, ⟨r.val - (y i0).ell, by omega⟩, vert1 _ _ (by simp; omega)⟩
  · intro i k'
    rcases hi i with rfl | rfl
    · exact ⟨⟨k'.val, by have := k'.isLt; omega⟩, brk0 _ _ rfl⟩
    · exact ⟨⟨(y i0).m + k'.val, by have := k'.isLt; omega⟩, brk1 _ _ rfl⟩
  · intro r
    have := r.isLt
    by_cases h : r.val ≤ (y i0).m
    · exact ⟨i0, ⟨r.val, by omega⟩, brk0 _ _ rfl⟩
    · exact ⟨i1, ⟨r.val - (y i0).m, by omega⟩, brk1 _ _ (by simp; omega)⟩

/-- The family of pieces over the two factors. -/
def fam (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) :
    ∀ i : Fin (CofibrantExists.prodStratum k q hl hr).m,
      FlowFactors ((CofibrantExists.prodStratum k q hl hr).factor i) := fun i =>
  if h : i = leftIdx k q hl hr then
    cast (congrArg FlowFactors (h ▸ left_eq_factor k q hl hr)) a
  else
    cast (congrArg FlowFactors
      (((idx_cases k q hl hr i).resolve_left h) ▸ right_eq_factor k q hl hr)) b

theorem fam_left (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) :
    cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm)
      (fam k q hl hr a b (leftIdx k q hl hr)) = a := by
  unfold fam
  rw [dif_pos rfl, cast_cast, cast_eq]

theorem fam_right (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) :
    cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm)
      (fam k q hl hr a b (rightIdx k q hl hr)) = b := by
  have hne : rightIdx k q hl hr ≠ leftIdx k q hl hr := fun h =>
    absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 0)
  unfold fam
  rw [dif_neg hne, cast_cast, cast_eq]

theorem words_concat (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))
    (e : Coarsens (concat t k q hl hr a b) (CofibrantExists.prodStratum k q hl hr)) :
    ∀ i, word e i = fam k q hl hr a b i := by
  have h := words_glue k q hl hr (fam k q hl hr a b)
  rw [fam_left, fam_right] at h
  exact h e

/-- A decomposition below the product stratum is glued from decompositions of the factors. -/
theorem exists_concat_of_le (u : FlowFactors t)
    (h : u ≤ CofibrantExists.prodStratum k q hl hr) :
    ∃ (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)),
      u = concat t k q hl hr a b := by
  obtain ⟨e⟩ := (le_def _ _).mp h
  set a := cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm)
    (word e (leftIdx k q hl hr)) with ha
  set b := cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm)
    (word e (rightIdx k q hl hr)) with hb
  have hw : concat t k q hl hr a b ≤ CofibrantExists.prodStratum k q hl hr :=
    concat_mono (FlowFactors.le_top a) (FlowFactors.le_top b)
  obtain ⟨e'⟩ := (le_def _ _).mp hw
  have hy := words_concat k q hl hr a b e'
  have hf : ∀ i, fam k q hl hr a b i = word e i := by
    intro i
    unfold fam
    rcases idx_cases k q hl hr i with rfl | rfl
    · rw [dif_pos rfl, ha, cast_cast, cast_eq]
    · have hne : rightIdx k q hl hr ≠ leftIdx k q hl hr := fun h =>
        absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 0)
      rw [dif_neg hne, hb, cast_cast, cast_eq]
  refine ⟨a, b, le_antisymm ?_ ?_⟩
  · exact le_of_word e e' fun i => le_of_eq (by rw [hy, hf])
  · exact le_of_word e' e fun i => le_of_eq (by rw [hy, hf])

theorem le_of_concat_le (a a' : FlowFactors (t.left k q hl)) (b b' : FlowFactors (t.right k q hr))
    (h : concat t k q hl hr a b ≤ concat t k q hl hr a' b') : a ≤ a' ∧ b ≤ b' := by
  have hw : concat t k q hl hr a' b' ≤ CofibrantExists.prodStratum k q hl hr :=
    concat_mono (FlowFactors.le_top a') (FlowFactors.le_top b')
  obtain ⟨e'⟩ := (le_def _ _).mp hw
  obtain ⟨d⟩ := (le_def _ _).mp h
  have h1 := words_concat k q hl hr a b (d.trans e')
  have h2 := words_concat k q hl hr a' b' e'
  have m0 := word_mono d e' (leftIdx k q hl hr)
  have m1 := word_mono d e' (rightIdx k q hl hr)
  rw [h1, h2] at m0 m1
  have hne : rightIdx k q hl hr ≠ leftIdx k q hl hr := fun h =>
    absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 0)
  unfold fam at m0 m1
  rw [dif_pos rfl, dif_pos rfl] at m0
  rw [dif_neg hne, dif_neg hne] at m1
  exact ⟨(flowCast_le (left_eq_factor k q hl hr) _ a a').mp m0,
    (flowCast_le (right_eq_factor k q hl hr) _ b b').mp m1⟩

end Words

/-! ## Strata -/

section Strata

variable {Z : SemiBase} {P : Generators Z} (W : FModule TopCat.{0} P) {T A B : FlowTriple P}

theorem exists_prodStratum_of_le (d : ProdDatum T A B) (s : FModule.Strata W T)
    (hA : W.Supp A) (hB : W.Supp B)
    (h : s ≤ ImplicitAtlas.Full.FA.prodStratum W d (FModule.Strata.top W A hA)
      (FModule.Strata.top W B hB)) :
    ∃ (a : FModule.Strata W A) (b : FModule.Strata W B),
      s = ImplicitAtlas.Full.FA.prodStratum W d a b := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  have h' : s.1 ≤ CofibrantExists.prodStratum k q hl hr := h
  obtain ⟨a, b, e⟩ := exists_concat_of_le k q hl hr s.1 h'
  have hs := s.2
  rw [e] at hs
  have hm := (concat_size T k q hl hr a b).1
  have ha : ∀ j : Fin a.m, W.Supp (a.factor j) := fun j => by
    have := hs ⟨j.val, by have := j.isLt; omega⟩
    rwa [concat_factor_left T k q hl hr a b _ j rfl] at this
  have hb : ∀ j : Fin b.m, W.Supp (b.factor j) := fun j => by
    have := hs ⟨a.m + j.val, by have := j.isLt; omega⟩
    rwa [concat_factor_right T k q hl hr a b _ j rfl] at this
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext e⟩

theorem le_of_prodStratum_le (d : ProdDatum T A B) (a a' : FModule.Strata W A)
    (b b' : FModule.Strata W B)
    (h : ImplicitAtlas.Full.FA.prodStratum W d a b ≤
      ImplicitAtlas.Full.FA.prodStratum W d a' b') : a ≤ a' ∧ b ≤ b' := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact le_of_concat_le k q hl hr a.1 a'.1 b.1 b'.1 h

end Strata

/-! ## Saturated chains of pairs -/

section Lattice

variable {S U : Type} [PartialOrder S] [PartialOrder U]

theorem eq_of_rank_eq (r : S → ℕ) (hr : StrictAnti r) {n : ℕ} (α : Fin n → S) (hα : Monotone α)
    (k k' : Fin n) (h : r (α k) = r (α k')) : α k = α k' := by
  rcases le_total k k' with hk | hk
  · rcases eq_or_lt_of_le (hα hk) with e | e
    · exact e
    · exact absurd h (ne_of_gt (hr e))
  · rcases eq_or_lt_of_le (hα hk) with e | e
    · exact e.symm
    · exact absurd h (ne_of_lt (hr e))

/-- A chain of pairs along which the total rank drops by exactly one at each step, ending in rank
zero, is the flag of a lattice path over two flags. -/
theorem exists_lattice (rS : S → ℕ) (rU : U → ℕ) (hS : StrictAnti rS) (hU : StrictAnti rU)
    {p q : ℕ} (α : Fin (p + q + 1) → S) (β : Fin (p + q + 1) → U) (hα : Monotone α)
    (hβ : Monotone β) (hsum : ∀ k, rS (α k) + rU (β k) + k.val = p + q)
    (_hne : ∀ k : Fin (p + q), α k.castSucc ≠ α k.succ ∨ β k.castSucc ≠ β k.succ)
    (hp : rS (α 0) = p) (hq : rU (β 0) = q) :
    ∃ (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag U q),
      ∀ k, σ (π.pos k).1 = α k ∧ τ (π.pos k).2 = β k := by
  have leS : ∀ k, rS (α k) ≤ p := fun k => hp ▸ hS.antitone (hα (Fin.zero_le k))
  have leU : ∀ k, rU (β k) ≤ q := fun k => hq ▸ hU.antitone (hβ (Fin.zero_le k))
  have zS : rS (α (Fin.last (p + q))) = 0 ∧ rU (β (Fin.last (p + q))) = 0 := by
    have := hsum (Fin.last (p + q))
    simp only [Fin.val_last] at this
    omega
  have step : ∀ k : Fin (p + q),
      (rS (α k.succ) + 1 = rS (α k.castSucc) ∧ rU (β k.succ) = rU (β k.castSucc)) ∨
      (rS (α k.succ) = rS (α k.castSucc) ∧ rU (β k.succ) + 1 = rU (β k.castSucc)) := by
    intro k
    have h1 := hsum k.succ
    have h2 := hsum k.castSucc
    simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h2
    have m1 := hS.antitone (hα (Fin.castSucc_le_succ k))
    have m2 := hU.antitone (hβ (Fin.castSucc_le_succ k))
    omega
  let π : LatticePath p q :=
    { pos := fun k => (⟨p - rS (α k), by omega⟩, ⟨q - rU (β k), by omega⟩)
      start := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · simp [hp]
        · simp [hq]
      stop := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · simp [zS.1]
        · simp [zS.2]
      step := by
        intro k
        have := step k
        have a1 := leS k.succ
        have a2 := leS k.castSucc
        have b1 := leU k.succ
        have b2 := leU k.castSucc
        dsimp only
        omega }
  have v1 : ∀ k, ((π.pos k).1 : ℕ) = p - rS (α k) := fun _ => rfl
  have v2 : ∀ k, ((π.pos k).2 : ℕ) = q - rU (β k) := fun _ => rfl
  let i1 : Fin (p + 1) → Fin (p + q + 1) := fun i => Classical.choose (path_surj_fst π i)
  let i2 : Fin (q + 1) → Fin (p + q + 1) := fun i => Classical.choose (path_surj_snd π i)
  have s1 : ∀ i, rS (α (i1 i)) + i.val = p := by
    intro i
    have h : (π.pos (i1 i)).1 = i := Classical.choose_spec (path_surj_fst π i)
    have := congrArg Fin.val h
    rw [v1] at this
    have := leS (i1 i)
    omega
  have s2 : ∀ i, rU (β (i2 i)) + i.val = q := by
    intro i
    have h : (π.pos (i2 i)).2 = i := Classical.choose_spec (path_surj_snd π i)
    have := congrArg Fin.val h
    rw [v2] at this
    have := leU (i2 i)
    omega
  have m1 : StrictMono (fun i => α (i1 i)) := by
    intro i i' hii
    have h1 := s1 i
    have h2 := s1 i'
    have hlt : i.val < i'.val := hii
    refine lt_of_le_of_ne (hα ?_) fun e => ?_
    · by_contra hc
      have := hS.antitone (hα (le_of_not_le hc))
      omega
    · have e' : α (i1 i) = α (i1 i') := e
      rw [e'] at h1
      omega
  have m2 : StrictMono (fun i => β (i2 i)) := by
    intro i i' hii
    have h1 := s2 i
    have h2 := s2 i'
    have hlt : i.val < i'.val := hii
    refine lt_of_le_of_ne (hβ ?_) fun e => ?_
    · by_contra hc
      have := hU.antitone (hβ (le_of_not_le hc))
      omega
    · have e' : β (i2 i) = β (i2 i') := e
      rw [e'] at h1
      omega
  refine ⟨π, OrderEmbedding.ofStrictMono _ m1, OrderEmbedding.ofStrictMono _ m2, fun k => ?_⟩
  constructor
  · refine eq_of_rank_eq rS hS α hα _ _ ?_
    have h1 := s1 (π.pos k).1
    have h2 := v1 k
    have h3 := leS k
    omega
  · refine eq_of_rank_eq rU hU β hβ _ _ ?_
    have h1 := s2 (π.pos k).2
    have h2 := v2 k
    have h3 := leU k
    omega

end Lattice

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.EZ
end


open ImplicitAtlas.Full.FA.AugBoundaryProd
/-
The coefficient of the product map `prodMap (x ⊗ y)` on the image of a lattice path flag.
(XT3_FLOER_AUG_BDRY_PROD)
-/

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.EZ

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

theorem comp4_f_apply {K0 K1 K2 K3 K4 : ComplexOf R} (f1 : K0 ⟶ K1) (f2 : K1 ⟶ K2)
    (f3 : K2 ⟶ K3) (f4 : K3 ⟶ K4) (n : ℤ) (x : K0.X n) :
    ((f1 ≫ f2 ≫ f3 ≫ f4).f n).hom x =
      (f4.f n).hom ((f3.f n).hom ((f2.f n).hom ((f1.f n).hom x))) := rfl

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
  have h1 := le_of_prodStratum_le D.X d _ _ _ _ (le_of_eq h)
  have h2 := le_of_prodStratum_le D.X d _ _ _ _ (le_of_eq h.symm)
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

end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.EZ
end


open CategoryTheory CategoryTheory.Limits
open scoped Classical DirectSum TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryProd.Positive
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryCornerProd
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
open Flag
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 15000
variable (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)

/-- The image in T of the shuffle of two saturated flags. -/
abbrev path {p q : ℕ} (L : LatticePath p q)
    (α : BarFlag (c.F.X.Strata A) p) (β : BarFlag (c.F.X.Strata B) q) :=
  pushFlag _ (prodStratum_strictMono (D := c.F.toFlowCategoryDiagram) d) (L.flag α β)

theorem rank_sat {n : ℕ} (σ : BarFlag (c.F.X.Strata T) n)
    (hc : (σ 0).codim = n + 1) (hl : (σ (Fin.last n)).codim = 1) :
    ∀ k, (σ k).codim + k.val = n + 1 := by
  have a : ∀ k : Fin (n+1), (σ k).codim + k.val ≤ n + 1 := by
    intro k
    induction k using Fin.induction with
    | zero => simp [hc]
    | succ i ih =>
      have h := FModule.Strata.codim_strictAnti (σ.strictMono (Fin.castSucc_lt_succ i))
      simp only [Fin.val_succ, Fin.coe_castSucc] at ih ⊢
      omega
  intro k
  induction k using Fin.reverseInduction with
  | last => simp [hl,Nat.add_comm]
  | cast i ih =>
    have h := FModule.Strata.codim_strictAnti (σ.strictMono (Fin.castSucc_lt_succ i))
    have hh := a i.castSucc
    simp only [Fin.val_succ, Fin.coe_castSucc] at ih hh ⊢
    omega

theorem path_induction (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (C : ∀ n, BarFlag (c.F.X.Strata T) n → Prop)
    (step : ∀ p q (L : LatticePath p q)
      (α : BarFlag (c.F.X.Strata A) p) (β : BarFlag (c.F.X.Strata B) q),
      α (Fin.last p) = c.top A hA → β (Fin.last q) = c.top B hB →
      (α 0).codim = p → (β 0).codim = q → C (p+q) (path c d L α β))
    {n : ℕ} (σ : BarFlag (c.F.X.Strata T) n)
    (hs : σ (Fin.last n) = prodStratum c.F.X d (c.top A hA) (c.top B hB))
    (hc : (σ 0).codim = n+1) : C n σ := by
  have he : ∀ i, ∃ a b, σ i = prodStratum c.F.X d a b := fun i =>
    EZ.exists_prodStratum_of_le c.F.X d _ hA hB
      ((σ.monotone (Fin.le_last i)).trans hs.le)
  choose u v hv using he
  have e : ∃ p q, (u 0).codim = p ∧ (v 0).codim = q ∧ n = p+q := by
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [hv, codim_prodStratum] at hc
    omega
  obtain ⟨p,q,hp,hq,rfl⟩ := e
  have hm : ∀ i j, i ≤ j → u i ≤ u j ∧ v i ≤ v j := by
    intro i j h
    exact EZ.le_of_prodStratum_le c.F.X d _ _ _ _ (by rw [← hv, ← hv]; exact σ.monotone h)
  have ht := EZ.prodStratum_injective (D := c.F.toFlowCategoryDiagram) d
     (a₁ := (u (Fin.last _), v (Fin.last _))) (a₂ := (c.top A hA, c.top B hB))
    ((hv _).symm.trans hs)
  have hl : (σ (Fin.last _)).codim = 1 := by
    rw [hs, codim_prodStratum, c.codim_top, c.codim_top]
  have hr : ∀ k, (u k).codim + (v k).codim + k.val = p+q := by
    intro k
    have h := rank_sat c σ hc hl k
    rw [hv, codim_prodStratum] at h
    omega
  have hne : ∀ k : Fin (p+q), u k.castSucc ≠ u k.succ ∨ v k.castSucc ≠ v k.succ := by
    intro k
    by_contra! h
    apply (σ.strictMono (Fin.castSucc_lt_succ k)).ne
    rw [hv, hv, h.1, h.2]
  obtain ⟨L,α,β,h⟩ := EZ.exists_lattice FModule.Strata.codim FModule.Strata.codim
    (fun _ _ e => FModule.Strata.codim_strictAnti e) (fun _ _ e => FModule.Strata.codim_strictAnti e) u v
    (fun _ _ hij => (hm _ _ hij).1) (fun _ _ hij => (hm _ _ hij).2) hr hne hp hq
  have hz := h 0
  have he := h (Fin.last _)
  rw [L.start] at hz
  rw [L.stop] at he
  have hσ : σ = path c d L α β := by
    apply DFunLike.ext
    intro k
    change σ k = prodStratum c.F.X d (α (L.pos k).1) (β (L.pos k).2)
    rw [(h k).1, (h k).2, hv]
  rw [hσ]
  exact step p q L α β (he.1.trans (congrArg Prod.fst ht)) (he.2.trans (congrArg Prod.snd ht))
    ((congrArg FModule.Strata.codim hz.1).trans hp) ((congrArg FModule.Strata.codim hz.2).trans hq)

theorem lift_point (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (x : Pt c T (prodStratum c.F.X d a b))
    (hx : (c.subB.atlas T (prodStratum c.F.X d a b)).baseStrata.level x.val =
      ⟨prodStratum c.F.X d a b, le_refl _⟩) :
    ∃ y : Pt c A a, ∃ z : Pt c B b,
      (c.subB.atlas A a).baseStrata.level y.val = ⟨a, le_refl _⟩ ∧
      (c.subB.atlas B b).baseStrata.level z.val = ⟨b, le_refl _⟩ ∧
      x.val.val = c.F.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (y.val.val,z.val.val)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsur, -⟩ :=
    c.data.ident.prod_isRestrictionOfProd d a b
  obtain ⟨⟨y,z⟩,he⟩ := hsur x.val
  change x.val.val = c.F.X.toFModuleData.prodMap d
    ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (y.val,z.val)) at he
  have h : (c.F.toFlowCategoryDiagram.stratification T).level x.val.val =
      prodStratum c.F.X d a b := by
    have ee : ∀ z, ((c.subB.atlas T (prodStratum c.F.X d a b)).baseStrata.level z).val =
        (c.F.toFlowCategoryDiagram.stratification T).level z.val := fun z => by
      rw [c.subB.baseStrata_eq]
      rfl
    exact (ee x.val).symm.trans (congrArg Subtype.val hx)
  rw [he, AugmentedCoherence.ProdInput.level_prodMap] at h
  have h' := EZ.le_of_prodStratum_le c.F.X d _ _ _ _ h.ge
  have hy : (c.subB.atlas A a).baseStrata.level y = ⟨a,le_refl a⟩ := by
    rw [c.subB.baseStrata_eq]
    exact Subtype.ext (le_antisymm y.property h'.1)
  have hz : (c.subB.atlas B b).baseStrata.level z = ⟨b,le_refl b⟩ := by
    rw [c.subB.baseStrata_eq]
    exact Subtype.ext (le_antisymm z.property h'.2)
  exact ⟨⟨y,hy.le⟩,⟨z,hz.le⟩,hy,hz,he⟩

private theorem triangle (p q : ℕ) :
    (p + q + 1) * (p + q + 1 - 1) / 2 =
      p * (p - 1) / 2 + q * (q - 1) / 2 + p*q + (p+q) := by
  have e : ∀ n : ℕ, n*(n-1) = 2 * (n*(n-1)/2) := by
    intro n
    have hd : 2 ∣ n*(n-1) := by
      rcases Nat.even_or_odd n with h|h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · obtain ⟨m,rfl⟩ := h
        exact dvd_mul_of_dvd_right (by simp) _
    exact (Nat.mul_div_cancel' hd).symm
  have e' : (p+q+1)*(p+q+1-1) = p*(p-1) + q*(q-1) + 2*(p*q) + 2*(p+q) := by
    cases p <;> cases q <;> simp only [Nat.add_sub_cancel, Nat.zero_mul] <;> ring
  conv_lhs => rw [e', e p, e q, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)]

private theorem pow_nat (n : ℕ) :
    (((n : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Units.val_mul, ih, Int.negOnePow_one, pow_succ]
    rfl

theorem sign_product {p q : ℕ} (L : LatticePath p q) :
    (-1 : ℤ)^(p+q) * cornerSign c T (p+q+1) =
    (SystemLift.eps T d.k.val * (-1 : ℤ)^L.invCount * (-cornerSign c A p) *
      (-cornerSign c B q)) * (((prodSignValue A.vdim q : ℤˣ) : ℤ) * cornerProdSign c d L) := by
  have e := parity_sq c T d.k.val
  have k : (((prodSignValue A.vdim q : ℤˣ) : ℤ) *
      (((q : ℤ) * (A.vdim - (p : ℤ)) + (L.invCount : ℤ)).negOnePow : ℤˣ)) =
      (-1 : ℤ)^(p*q) * (-1 : ℤ)^L.invCount := by
    rw [prodSignValue, ← Units.val_mul, ← Int.negOnePow_add,
      show A.vdim * (q : ℤ) + ((q : ℤ) * (A.vdim - (p : ℤ)) + (L.invCount : ℤ)) =
        (A.vdim*q + A.vdim*q) + (-((p*q : ℕ) : ℤ) + (L.invCount : ℤ)) by push_cast; ring,
      Int.negOnePow_add, Int.negOnePow_add, Int.units_mul_self, one_mul,
      Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul, pow_nat, pow_nat]
  unfold cornerProdSign
  rw [mul_left_comm (((prodSignValue A.vdim q : ℤˣ) : ℤ)) (SystemLift.eps T d.k.val), k]
  unfold cornerSign
  rw [triangle, pow_add, pow_add, pow_add, AugmentedCoherence.OddOmega.vdim_prod' d,
    Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_mul]
  have sq (n : ℕ) : (-1 : ℤ)^n * (-1)^n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  change _ * (-_ * (_ * (-1 : ℤ))) = _
  linear_combination ((-1:ℤ)^(p*(p-1)/2) * (-1:ℤ)^(q*(q-1)/2) * (-1:ℤ)^(p*q) * ((A.vdim.negOnePow : ℤˣ) : ℤ) *
    ((B.vdim.negOnePow : ℤˣ) : ℤ)) * (sq (p+q) - sq L.invCount -
    ((-1 : ℤ)^L.invCount * (-1)^L.invCount) * e)

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
private theorem cycle_of_same_class {R : Type} [CommRing R] (D : ComplexOf R)
    (z : D.cycles 0) (v : D.X 0) (h : Flag.π D ((D.iCycles 0).hom z) = Flag.π D v) :
    ∃ z' : D.cycles 0, (D.iCycles 0).hom z' = v ∧
      (D.homologyπ 0).hom z = (D.homologyπ 0).hom z' := by
  have he := sub_eq_zero.mpr h
  rw [← map_sub, π_zero_iff] at he
  obtain ⟨w,hw⟩ := he
  have hv : (D.d 0 (0+1)).hom v = 0 := by
    have hh := congrArg (D.d 0 (0+1)).hom hw
    rw [map_sub, LongExact.d_iCycles_apply, zero_sub] at hh
    have hz : (D.d 0 (0+1)).hom ((D.d (-1) 0).hom w) = 0 :=
      ConcreteCategory.congr_hom (D.d_comp_d (-1) 0 (0+1)) w
    exact neg_eq_zero.mp (hh.trans hz)
  obtain ⟨z',e⟩ := PureGluingProof.exists_cycle 0 v hv
  refine ⟨z',e,?_⟩
  rw [← sub_eq_zero, ← map_sub, PureGluingProof.homologyπ_eq_zero_iff]
  exact ⟨w, by rw [map_sub, e, hw]; rfl⟩

theorem atValue_congr (t : FlowTriple c.P) (s : c.F.X.Strata t)
    (x : Pt c t s) (u : GA.NormalProductLaws (closedA c.data t (le_refl s)) c.R)
    {v : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x.val)}
    {y y' : (relV c.data t (le_refl s)).X 0}
    (hy : atValue c t s x u v y) (e : readout c t x y = readout c t x y') :
    atValue c t s x u v y' := by
  obtain ⟨z,hz,hv⟩ := hy
  obtain ⟨z',hz',he⟩ := cycle_of_same_class (stalk c t x) z ((restriction c t x).f 0 y')
    (by rw [hz]; exact e)
  refine ⟨z',hz',?_⟩
  intro I a p ha hN b zx hb hzx
  exact hv I a p ha hN b zx hb (he.trans hzx)



theorem relRead_exact (t : FlowTriple c.P) (p : ℕ)
    (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p)
    (x : Pt c t (σ 0)) (hx : (c.subB.atlas t (σ 0)).baseStrata.level x.val = ⟨σ 0,le_refl _⟩)
    (r : (augRel (c.coh t)).X (-1)) :
    readout c t x (relRead c t σ hc (((augRel (c.coh t)).d (-1) 0).hom r)) = 0 := by
  let H := σ.monotone (Fin.zero_le (Fin.last p))
  let φ : flagValue (relDiag (c.coh t)) σ ⟶ shiftCx ((σ 0).codim : ℤ) (stalk c t x) :=
    AugmentedFlow.shiftMap (extendMap c.data t (le_refl (σ 0)) H ≫ restriction c t x) _
  have e : (-1 : ℤ)+1+p-((σ 0).codim : ℤ) = 0 := by omega
  have hd := flagComp_flagD_eq_zero (G := relDiag (c.coh t)) (-1) p σ
    (localMap φ e) (localMap_d φ e (-1+(p:ℤ)) (by omega))
    (coface_zero c σ hc)
  have hz : localMap φ e (flagComp (relDiag (c.coh t)) (-1+1) p σ
      (flagD (relDiag (c.coh t)) (-1) r)) = 0 := by
    refine hd ?_ r
    intro τ l j hτ z
    apply localMap_vanish
    have hlt := first_lt σ hτ
    let h' := τ.monotone (Fin.zero_le (Fin.last _))
    let a := σ 0
    have e1 : AugmentedFlow.shiftMap (extendMap c.data t (le_refl a) H) (a.codim : ℤ) =
        relMap c.data t H (le_refl a) (le_refl a) H := by
      rw [relMap, pushMap_self]
      exact (Category.comp_id _).symm
    have e2 : relMap c.data t l (le_refl a) l (le_refl a) =
        AugmentedFlow.shiftMap (extendMap c.data t (l.trans (le_refl a)) (le_refl a))
          ((τ 0).codim : ℤ) ≫ pushMap c.data t l (le_refl a) := rfl
    change relMap c.data t h' H l j ≫ AugmentedFlow.shiftMap
      (extendMap c.data t (le_refl a) H ≫ restriction c t x) (a.codim : ℤ) = 0
    rw [AugmentedFlow.shiftMap_comp, ← Category.assoc, e1,
      relMap_comp (c.coh t) h' H (le_refl a) l j (le_refl a) H,
      ← relMap_comp (c.coh t) h' l (le_refl a) (le_refl _) (H.trans j) l (le_refl a),
      Category.assoc, e2, Category.assoc, ImplicitAtlas.Full.FA.AugBoundaryStratum.pushMap_res c t l hlt.ne x hx, comp_zero, comp_zero]
  have hD : ((augRel (c.coh t)).d (-1) 0).hom r = flagD (relDiag (c.coh t)) (-1) r := by
    change ((totalDiagram (relDiag (c.coh t))).d (-1) (-1+1)).hom r = _
    erw [totalDiagram_d]
    rfl
  rw [hD]
  let g := extendMap c.data t (le_refl (σ 0)) H ≫ restriction c t x
  change Flag.π (stalk c t x) (castX (stalk c t x) e ((g.f _).hom _)) = 0 at hz
  rw [castX_hom_f] at hz
  exact hz

private theorem cancel_shift {R : Type} [CommRing R] {B C : ComplexOf R} (e : B = C)
    (n : ℤ) (v : C.X (n - -1)) :
    ((eqToHom e).f (n - -1)).hom
      (((eqToHom (congrArg (shiftCx (-1)) e.symm)).f n).hom v) = v := by
  subst e
  rfl

private theorem cast_cast {R : Type} [CommRing R] {C : ComplexOf R} {i j k : ℤ}
    (e : i = j) (e' : j = k) (v : C.X i) :
    (C.XIsoOfEq e').hom.hom ((C.XIsoOfEq e).hom.hom v) = castX C (e.trans e') v := by
  subst e
  subst e'
  rfl

private theorem move_term {R : Type} [CommRing R] {B C D E F : ComplexOf R} {k : ℤ}
    (u : B ⟶ C) (v : D ⟶ E) (f : B ⟶ shiftCx (-1) D) (g : C ⟶ shiftCx (-1) E)
    (h : u ≫ g = f ≫ AugmentedFlow.shiftMap v (-1))
    (φ : D ⟶ shiftCx k F) (ψ : E ⟶ shiftCx k F) (hv : v ≫ ψ = φ)
    {n : ℤ} (e : n - -1 - k = 0) (z : B.X n) :
    localMap φ e ((f.f n).hom z) = localMap ψ e ((g.f n).hom ((u.f n).hom z)) := by
  have he : (g.f n).hom ((u.f n).hom z) =
      (v.f (n - -1)).hom ((f.f n).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) z
  rw [he, localMap_comp, hv]

private theorem cast_tensor {R : Type} [CommRing R] (C D : ComplexOf R)
    {i j n : ℤ} (h : i+j=n) (hi : i=0) (hj : j=0) (hn : n=0)
    (x : C.X i) (y : D.X j) :
    castX (tensorCx C D) hn (tensorIn C D n i j h (x ⊗ₜ[R] y)) =
      tensorIn C D 0 0 0 (add_zero _) (castX C hi x ⊗ₜ[R] castX D hj y) := by
  subst i j n
  rfl

private theorem cross_unshift {R : Type} [CommRing R] {C D E : ComplexOf R}
    (f : tensorCx C D ⟶ E) (a b m n i j : ℤ) (hm : a + b = -1 + m)
    (hij : i + j = n) (en : n - -1 - m = 0) (ei : i - a = 0) (ej : j - b = 0)
    (x : C.X (i-a)) (y : D.X (j-b)) :
    (E.XIsoOfEq en).hom.hom
      (((shiftTensor a b C D ≫ AugmentedFlow.shiftMap f (a+b) ≫ shiftCast (-1) m (a+b) hm E).f n).hom
        (tensorIn (shiftCx a C) (shiftCx b D) n i j hij (x ⊗ₜ[R] y))) =
      (f.f 0).hom (tensorIn C D 0 0 0 (add_zero _) (castX C ei x ⊗ₜ[R] castX D ej y)) := by
  have e : n - (a+b) = 0 := by omega
  change (E.XIsoOfEq en).hom.hom ((E.XIsoOfEq (e.trans en.symm)).hom.hom
    ((f.f (n-(a+b))).hom (shiftTensorAux a b C D n
      (tensorIn (shiftCx a C) (shiftCx b D) n i j hij (x ⊗ₜ[R] y))))) = _
  rw [cast_cast, castX_hom_f, shiftTensorAux_in]
  have es : HA.shiftSign R (a * (j - b)) = 1 := by
    rw [ej, mul_zero]
    rfl
  rw [es, one_smul, cast_tensor C D _ ei ej]

attribute [local irreducible] ImplicitAtlas.Full.FA.AugmentedFlow.prodVirtual

private theorem prod_unshift {a u : c.F.X.Strata A} {b v : c.F.X.Strata B}
    (h : a ≤ u) (k : b ≤ v) (n i j : ℤ) (hij : i+j=n)
    (en : n - -1 - ((prodStratum c.F.X d a b).codim : ℤ) = 0)
    (ei : i - (a.codim : ℤ) = 0) (ej : j - (b.codim : ℤ) = 0)
    (x : (relTerm c.data A h).X i) (y : (relTerm c.data B k).X j) :
    ((relV c.data T (prodStratum_mono c.F.X d h k)).XIsoOfEq en).hom.hom
      (((eqToHom (bdTerm_of_not c.data T (prodStratum_mono c.F.X d h k)
        (not_isTopPair_prod (D := c.F.toFlowCategoryDiagram) (d := d) a u b v))).f (n - -1)).hom
        (((prodApp (c.prods d).input h k).f n).hom
          (tensorIn (relTerm c.data A h) (relTerm c.data B k) n i j hij (x ⊗ₜ[c.R] y)))) =
      ((prodVirtual (c.prods d).input h k).f 0).hom
        (tensorIn (relV c.data A h) (relV c.data B k) 0 0 0 (add_zero _)
          (castX (relV c.data A h) ei x ⊗ₜ[c.R] castX (relV c.data B k) ej y)) := by
  simp only [prodApp, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [cancel_shift]
  unfold prodComp
  exact cross_unshift (prodVirtual (c.prods d).input h k) a.codim b.codim (prodStratum c.F.X d a b).codim n i j
    (by rw [codim_prodStratum (D := c.F.toFlowCategoryDiagram)]; push_cast; ring) hij en ei ej x y

open ImplicitAtlas.Full.FA.AugBoundaryStratum (evalAt)

/-- Read at a named first vertex. This keeps the endpoints of a lattice path
out of the types of local cochains. -/
def atStart (t : FlowTriple c.P) {n : ℕ} (ρ : BarFlag (c.F.X.Strata t) n)
    (a : c.F.X.Strata t) (ea : ρ 0 = a) (hc : a.codim = n+1) (x : Pt c t a) :
    flagSum (bdDiag (c.coh t)) (0+1) →ₗ[c.R] Q (stalk c t x) :=
  let h := ρ.monotone (Fin.zero_le (Fin.last n))
  (localMap (bdMap c.data t h (le_refl a) ea.le (ea.ge.trans h) ≫
    evalAt c t (le_refl a) (fun z => by have := z.1; omega) x)
    (show (0:ℤ)+1+n-(a.codim:ℤ) = 0 by omega)).comp
      (Flag.flagComp (bdDiag (c.coh t)) (0+1) n ρ)

theorem atStart_eq (t : FlowTriple c.P) {n : ℕ} (ρ : BarFlag (c.F.X.Strata t) n)
    (hc : (ρ 0).codim = n+1) (x : Pt c t (ρ 0)) :
    atStart c t ρ (ρ 0) rfl hc x = onFlag c t ρ hc x := by
  unfold atStart onFlag
  dsimp only
  rw [evalAt_right c t _ _ _ (by omega) x]

abbrev mulAt (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (y : (relV c.data A (le_refl a)).X 0) (z : (relV c.data B (le_refl b)).X 0) :=
  ((prodVirtual (c.prods d).input (le_refl a) (le_refl b)).f 0).hom
    (tensorIn (relV c.data A (le_refl a)) (relV c.data B (le_refl b)) 0 0 0 (add_zero _)
      (y ⊗ₜ[c.R] z))

private theorem tensor_shifted {R : Type} [CommRing R] {C D C' D' : ComplexOf R}
    (f : C ⟶ C') (g : D ⟶ D') (a b i j n : ℤ) (h : i+j=n)
    (x : C.X (i-a)) (y : D.X (j-b)) :
    (((tensorMap (AugmentedFlow.shiftMap f a) (AugmentedFlow.shiftMap g b)).f n).hom
      (tensorIn (shiftCx a C) (shiftCx b D) n i j h (x ⊗ₜ[R] y))) =
      tensorIn (shiftCx a C') (shiftCx b D') n i j h
        (((f.f (i-a)).hom x) ⊗ₜ[R] ((g.f (j-b)).hom y)) := by
  exact tensorMapAux_in (AugmentedFlow.shiftMap f a) (AugmentedFlow.shiftMap g b)
    n i j h x y

theorem read_tensor {a u : c.F.X.Strata A} {b v : c.F.X.Strata B}
    (h : a ≤ u) (k : b ≤ v) (n i j : ℤ) (hij : i+j=n)
    (en : n - -1 - ((prodStratum c.F.X d a b).codim : ℤ) = 0)
    (ei : i - (a.codim : ℤ) = 0) (ej : j - (b.codim : ℤ) = 0)
    (z : Pt c T (prodStratum c.F.X d a b))
    (x : (relTerm c.data A h).X i) (y : (relTerm c.data B k).X j) :
    localMap (evalAt c T (le_refl (prodStratum c.F.X d a b))
      (not_isTopPair_prod (D := c.F.toFlowCategoryDiagram) (d := d) a a b b) z) en
      (((prodApp (c.prods d).input (le_refl a) (le_refl b)).f n).hom
        (((tensorMap (relMap c.data A h (le_refl a) le_rfl h)
          (relMap c.data B k (le_refl b) le_rfl k)).f n).hom
            (tensorIn (relTerm c.data A h) (relTerm c.data B k) n i j hij (x ⊗ₜ[c.R] y)))) =
      readout c T z (mulAt c d a b
        (((extendMap c.data A (le_refl a) h).f 0).hom (castX (relV c.data A h) ei x))
        (((extendMap c.data B (le_refl b) k).f 0).hom (castX (relV c.data B k) ej y))) := by
  rw [evalAt_apply, (c.coh T).extend_self]
  apply congrArg (readout c T z)
  simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
  have e1 : relMap c.data A h (le_refl a) le_rfl h =
      AugmentedFlow.shiftMap (extendMap c.data A (le_refl a) h) (a.codim : ℤ) := by
    rw [relMap, pushMap_self]; exact Category.comp_id _
  have e2 : relMap c.data B k (le_refl b) le_rfl k =
      AugmentedFlow.shiftMap (extendMap c.data B (le_refl b) k) (b.codim : ℤ) := by
    rw [relMap, pushMap_self]; exact Category.comp_id _
  rw [e1,e2]
  erw [tensor_shifted (extendMap c.data A (le_refl a) h) (extendMap c.data B (le_refl b) k)
    (a.codim : ℤ) (b.codim : ℤ) i j n hij x y]
  refine (prod_unshift c d (le_refl a) (le_refl b) n i j hij en ei ej
    (((extendMap c.data A (le_refl a) h).f (i-a.codim)).hom x)
    (((extendMap c.data B (le_refl b) k).f (j-b.codim)).hom y)).trans ?_
  unfold mulAt
  rw [castX_hom_f, castX_hom_f]

abbrev imageProd (y : (augRel (c.coh A)).X 0) (z : (augRel (c.coh B)).X 0) :
    flagSum (bdDiag (c.coh T)) (0+1) :=
  ((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T) (c.prods d).ez).f 0).hom
    (tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0) (y ⊗ₜ[c.R] z))

theorem start_path {p q : ℕ} (L : LatticePath p q)
    (α : BarFlag (c.F.X.Strata A) p) (β : BarFlag (c.F.X.Strata B) q) :
    path c d L α β 0 = prodStratum c.F.X d (α 0) (β 0) := by
  change prodStratum c.F.X d (α (L.pos 0).1) (β (L.pos 0).2) = _
  rw [L.start]

theorem rank_path {p q : ℕ} {a : c.F.X.Strata A} {b : c.F.X.Strata B}
    (ha : a.codim = p) (hb : b.codim = q) :
    (prodStratum c.F.X d a b).codim = p+q+1 := by
  rw [codim_prodStratum (D := c.F.toFlowCategoryDiagram), ha, hb]

private theorem coeff_sign {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (m n : ℕ) (v : M) :
    (exchangeSign R (parityOf 0) (parityOf (m : ℤ)) * (-1 : R)^n) • v = (-1 : ℤ)^n • v := by
  have e : exchangeSign R (parityOf 0) (parityOf (m : ℤ)) = 1 := by
    simp [exchangeSign, parityOf]
  rw [e, one_mul]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_smul, neg_smul, ih]

private theorem via_diagram {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    (G : Diagram R S) {a b a' b' : S} (h : a ≤ b) (i : a' ≤ b')
    (l : a ≤ a') (r : b' ≤ b) (l' : a' ≤ a) (r' : a ≤ b')
    {D E F : ComplexOf R} (v : D ⟶ E)
    (f : G.obj a' b' i ⟶ shiftCx (-1) D) (g : G.obj a a (le_refl _) ⟶ shiftCx (-1) E)
    (hnat : G.map i (le_refl a) l' r' ≫ g = f ≫ AugmentedFlow.shiftMap v (-1))
    {k n : ℤ} (ψ : E ⟶ shiftCx k F) (e : n - -1 - k = 0) (z : (G.obj a b h).X n) :
    localMap (v ≫ ψ) e ((f.f n).hom (((G.map h i l r).f n).hom z)) =
    localMap ψ e ((g.f n).hom (((G.map h (le_refl a) le_rfl h).f n).hom z)) := by
  refine (move_term _ v f g hnat _ ψ rfl e _).trans ?_
  have he := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (G.map_comp h i (le_refl a) l r l' r') n) z
  exact congrArg (fun u => localMap ψ e ((g.f n).hom u)) he

private theorem eval_coeff {R : Type} [CommRing R] {C D E F : ComplexOf R}
    {n m k : ℤ} (e : n - -1 = m) (h : m - k = 0)
    (φ : E ⟶ shiftCx k F) (f : D ⟶ shiftCx (-1) E) (g : C ⟶ D)
    (x : C.X n) (y : E.X m) (i j : ℕ)
    (hy : y = castX E e ((f.f n).hom
      ((exchangeSign R (parityOf 0) (parityOf (i : ℤ)) * (-1 : R)^j) • ((g.f n).hom x)))) :
    localMap φ h y = (-1:ℤ)^j • localMap φ (e.symm ▸ h : n - -1 - k = 0)
      ((f.f n).hom ((g.f n).hom x)) := by
  rw [hy, localMap_cast, coeff_sign, map_zsmul, map_zsmul]

attribute [local irreducible] ImplicitAtlas.Full.FA.AugmentedFlow.prodApp
  ImplicitAtlas.Full.FA.AugmentedFlow.bdMap ImplicitAtlas.Full.FA.AugmentedFlow.relMap
  ImplicitAtlas.Full.FA.AugBoundaryStratum.evalAt

set_option maxHeartbeats 1800000 in
theorem on_product {p q : ℕ} (L : LatticePath p q)
    (α : BarFlag (c.F.X.Strata A) p) (β : BarFlag (c.F.X.Strata B) q)
    (ha : (α 0).codim = p) (hb : (β 0).codim = q)
    (x : Pt c T (prodStratum c.F.X d (α 0) (β 0)))
    (y : (augRel (c.coh A)).X 0) (z : (augRel (c.coh B)).X 0) :
    atStart c T (path c d L α β) _ (start_path c d L α β) (rank_path c d ha hb) x
        (imageProd c d y z) =
      (-1 : ℤ)^L.invCount • readout c T x (mulAt c d (α 0) (β 0)
        (relRead c A α ha y) (relRead c B β hb z)) := by
  let n : ℤ := 0 + ((p+q : ℕ) : ℤ)
  let a := (α 0,β 0)
  let b := (α (Fin.last p), β (Fin.last q))
  let ρ := L.flag α β
  let G := (relDiag (c.coh A)).tensor (relDiag (c.coh B))
  let H := prodHom (c.prods d).prod (c.coh A) (c.coh B) (c.coh T)
  let h : a ≤ b := ⟨α.monotone (Fin.zero_le _), β.monotone (Fin.zero_le _)⟩
  let i := ρ.monotone (Fin.zero_le (Fin.last (p+q)))
  have l : a ≤ ρ 0 := ⟨α.monotone (Fin.zero_le _), β.monotone (Fin.zero_le _)⟩
  have r : ρ (Fin.last _) ≤ b := ⟨α.monotone (Fin.le_last _), β.monotone (Fin.le_last _)⟩
  have l' : ρ 0 ≤ a := by
    change (α (L.pos 0).1, β (L.pos 0).2) ≤ (α 0, β 0)
    rw [L.start]
  have r' := l.trans i
  let s := prodStratum c.F.X d (α 0) (β 0)
  let v := bdMap c.data T (prodStratum_mono c.F.X d i.1 i.2) (le_refl s)
    (prodStratum_mono c.F.X d l'.1 l'.2) (prodStratum_mono c.F.X d r'.1 r'.2)
  let ψ := evalAt c T (le_refl s)
    (not_isTopPair_prod (D := c.F.toFlowCategoryDiagram) (d := d) (α 0) (α 0) (β 0) (β 0)) x
  have e : n - -1 - (s.codim : ℤ) = 0 := by
    have : s.codim = p+q+1 := rank_path c d ha hb
    unfold n; omega
  let w := tensorIn (flagValue (relDiag (c.coh A)) α) (flagValue (relDiag (c.coh B)) β)
    n (0+(p:ℤ)) (0+(q:ℤ)) (by unfold n; omega)
    (Flag.flagComp (relDiag (c.coh A)) 0 p α y ⊗ₜ[c.R] Flag.flagComp (relDiag (c.coh B)) 0 q β z)
  have hp := via_diagram G h i l r l' r' v (H.app _ _ i) (H.app a a le_rfl)
    (H.naturality i (le_refl a) l' r') ψ e w
  have he := EZ.flagComp_prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T)
    (c.prods d).ez 0 0 0 (add_zero _) L α β y z
  have hcast := eval_coeff (n := n) (m := (0:ℤ)+1+((p+q:ℕ):ℤ))
    (by unfold n; omega) (show (0:ℤ)+1+((p+q:ℕ):ℤ)-s.codim = 0 by unfold n at e; omega)
    (v ≫ ψ) (H.app _ _ i) (L.embed (relDiag (c.coh A)) (relDiag (c.coh B)) α β) w
    (EZ.flagComp (bdDiag (c.coh T)) (p+q) (path c d L α β) (0 - -1) (imageProd c d y z))
    q L.invCount he
  refine hcast.trans ?_
  refine congrArg (fun u : Q (stalk c T x) => (-1:ℤ)^L.invCount • u) ?_
  exact hp.trans (read_tensor c d h.1 h.2 n (0+p) (0+q) (by unfold n; omega)
    e (show (0:ℤ) + p - ((α 0).codim:ℤ) = 0 by omega)
      (show (0:ℤ) + q - ((β 0).codim:ℤ) = 0 by omega) x
    (Flag.flagComp (relDiag (c.coh A)) 0 p α y) (Flag.flagComp (relDiag (c.coh B)) 0 q β z))

theorem input_value (hCV : CornerValueStatement)
    (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (μ : (augBd (c.coh t)).X 1) (y : (augRel (c.coh t)).X 0)
    (hb : c.IsBasicClass t h μ y) (κ : flagSum (c.below t h) (0+1))
    (hκ : c.incl t h (0+1) κ = μ)
    {p : ℕ} (σ : BarFlag (c.F.X.Strata t) p)
    (hσ : σ (Fin.last p) = c.top t h) (hc : (σ 0).codim = p)
    (x : Pt c t (σ 0)) (hx : (c.subB.atlas t (σ 0)).baseStrata.level x.val = ⟨σ 0,le_refl _⟩) :
    ∃ u, atValue c t (σ 0) x u
      ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h p σ hσ x.val)
      ((-cornerSign c t p) • relRead c t σ hc y) := by
  obtain ⟨u,W,hW,b,r,hb',hy⟩ := normalized c t h μ y hb κ hκ
  obtain ⟨u0,hu⟩ := source_value c hCV h u W hW b κ hb' p σ hσ hc x hx
  have hs := atValue_scale c t (σ 0) x u0 (-cornerSign c t p) (by rw [neg_mul_neg, sign_sq]) hu
  rw [smul_smul, neg_mul_neg, sign_sq, one_smul] at hs
  refine ⟨u0, atValue_congr c t _ x u0 hs ?_⟩
  conv_rhs =>
    rw [hy, map_zsmul, map_sub, map_sub (readout c t x), relRead_exact c t p σ hc x hx, sub_zero]
  rw [map_zsmul]

theorem target_value (hCV : CornerValueStatement)
    (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (μ : (augBd (c.coh t)).X 1) (y : (augRel (c.coh t)).X 0)
    (hb : c.IsBasicClass t h μ y) (κ : flagSum (c.below t h) (0+1))
    (w : flagSum (bdDiag (c.coh t)) 0)
    (hw : (μ : flagSum (bdDiag (c.coh t)) (0+1)) =
      c.incl t h (0+1) κ + flagD (bdDiag (c.coh t)) 0 w)
    {n : ℕ} (ρ : BarFlag (c.F.X.Strata t) n)
    (hl : ρ (Fin.last n) ≠ c.top t h)
    (a : c.F.X.Strata t) (ea : ρ 0 = a) (hc : a.codim = n+1) (x : Pt c t a)
    (hx : (c.subB.atlas t a).baseStrata.level x.val = ⟨a,le_refl _⟩) :
    let τ := snocFlag ρ (c.top t h) (lt_of_le_of_ne (FModule.Strata.le_top c.F.X t h _) hl)
    ∃ (x' : CornerSpace c.F.toFlowCategoryDiagram t (τ 0))
      (v : ↥((c.ω.O t a).fiber x.val)) (y' : (relV c.data t (le_refl a)).X 0),
      x'.val = x.val.val ∧
      HEq v (cornerSection c t h (n+1) τ (snocFlag_last _ _ _) x') ∧
      atValue c t a x (laws c t a) (cornerSign c t (n+1) • ((1 : c.R) ⊗ₜ[ℤ] v)) y' ∧
      atStart c t ρ a ea hc x (c.incl t h (0+1) κ) =
        (-1:ℤ)^n • readout c t x y' := by
  subst a
  intro τ
  obtain ⟨u,W,hW,b,_,hβ,_⟩ := beta_of_basic c h μ y hb κ w hw
  let y' := ((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last (n+1))))).f 0).hom
    (cornerComponent c t (n+1) (by omega) τ hc (b+w))
  refine ⟨x.val,cornerSection c t h (n+1) τ (snocFlag_last _ _ _) x.val,y',rfl,HEq.rfl,?_,?_⟩
  · exact hCV c t h u W hW (b+w) κ hβ (n+1) (by omega) τ (snocFlag_last _ _ _) hc x hx
      (laws c t _)
  · rw [atStart_eq]
    exact beta_readout c t h ρ hc hl x hx W (b+w) κ hβ

theorem multiply_value (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (x : Pt c T (prodStratum c.F.X d a b)) (xA : Pt c A a) (xB : Pt c B b)
    (hxA : (c.subB.atlas A a).baseStrata.level xA.val = ⟨a,le_refl _⟩)
    (hxB : (c.subB.atlas B b).baseStrata.level xB.val = ⟨b,le_refl _⟩)
    (he : x.val.val = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (xA.val.val,xB.val.val)))
    (vA : ↥((c.ω.O A a).fiber xA.val)) (vB : ↥((c.ω.O B b).fiber xB.val))
    (vT : ↥((c.ω.O T (prodStratum c.F.X d a b)).fiber x.val))
    (hV : AugBoundaryCornerCoherence.IsProdValue c d a b xA.val xB.val x.val vA vB vT)
    (y : (relV c.data A (le_refl a)).X 0) (z : (relV c.data B (le_refl b)).X 0)
    (hy : ∃ u, atValue c A a xA u ((1 : c.R) ⊗ₜ[ℤ] vA) y)
    (hz : ∃ u, atValue c B b xB u ((1 : c.R) ⊗ₜ[ℤ] vB) z) :
    atValue c T _ x (laws c T _)
      ((prodSignValue A.vdim b.codim : ℤ) • ((1 : c.R) ⊗ₜ[ℤ] vT))
      (mulAt c d a b y z) := by
  obtain ⟨uA,zA,eA,hA⟩ := hy
  obtain ⟨uB,zB,eB,hB⟩ := hz
  have hh := ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.proved c d a b
    uA uB (laws c T _) xA xB x hxA hxB he vA vB vT hV y z zA zB eA.symm eB.symm hA hB
  have eq : (1 : c.R) ⊗ₜ[ℤ] ((prodSignValue A.vdim b.codim : ℤ) • vT) =
      (prodSignValue A.vdim b.codim : ℤ) • ((1 : c.R) ⊗ₜ[ℤ] vT) :=
    map_zsmul (TensorProduct.mk ℤ c.R _ 1) _ _
  rw [← eq]
  exact hh

theorem mulAt_scale (a : c.F.X.Strata A) (b : c.F.X.Strata B)
    (y : (relV c.data A (le_refl a)).X 0) (z : (relV c.data B (le_refl b)).X 0) (m n : ℤ) :
    mulAt c d a b (m • y) (n • z) = (m*n) • mulAt c d a b y z := by
  have e : (m • y) ⊗ₜ[c.R] (n • z) = (m*n) • (y ⊗ₜ[c.R] z) := by
    rw [← smul_smul]
    exact (map_zsmul ((TensorProduct.mk c.R _ _).flip (n • z)) m y).trans
      (congrArg (m • ·) (map_zsmul (TensorProduct.mk c.R _ _ y) n z))
  unfold mulAt
  rw [e, map_zsmul, map_zsmul]

section Compare
variable (hT : c.F.X.Supp T) (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0)
    (h₀ : c.IsBasicClass T hT μ₀ x₀)
    (μA : (augBd (c.coh A)).X 1) (xA : (augRel (c.coh A)).X 0)
    (h₁ : c.IsBasicClass A hA μA xA)
    (μB : (augBd (c.coh B)).X 1) (xB : (augRel (c.coh B)).X 0)
    (h₂ : c.IsBasicClass B hB μB xB)
    (νA : flagSum (c.below A hA) (0+1)) (hνA : c.incl A hA (0+1) νA = μA)
    (νB : flagSum (c.below B hB) (0+1)) (hνB : c.incl B hB (0+1) νB = μB)
    (κ : flagSum (c.below T hT) (0+1))
    (w : flagSum (bdDiag (c.coh T)) 0)
    (hw : (μ₀ : flagSum (bdDiag (c.coh T)) (0+1)) =
      c.incl T hT (0+1) κ + flagD (bdDiag (c.coh T)) 0 w)

include h₀ h₁ h₂ hνA hνB hw in
theorem compare_path (hCV : CornerValueStatement)
    (p q : ℕ) (L : LatticePath p q)
    (α : BarFlag (c.F.X.Strata A) p) (β : BarFlag (c.F.X.Strata B) q)
    (htA : α (Fin.last p) = c.top A hA) (htB : β (Fin.last q) = c.top B hB)
    (ha : (α 0).codim = p) (hb : (β 0).codim = q)
    (x : Pt c T (prodStratum c.F.X d (α 0) (β 0)))
    (hx : (c.subB.atlas T (prodStratum c.F.X d (α 0) (β 0))).baseStrata.level x.val =
      ⟨prodStratum c.F.X d (α 0) (β 0),le_refl _⟩) :
    atStart c T (path c d L α β) _ (start_path c d L α β) (rank_path c d ha hb) x
      (c.incl T hT (0+1) κ - SystemLift.eps T d.k.val • imageProd c d xA xB) = 0 := by
  obtain ⟨u,v,hu,hv,he⟩ := lift_point c d _ _ x hx
  have hA' := input_value c hCV A hA μA xA h₁ νA hνA α htA ha u hu
  have hB' := input_value c hCV B hB μB xB h₂ νB hνB β htB hb v hv
  let ρ := path c d L α β
  have hl : ρ (Fin.last _) ≠ c.top T hT := by
    intro e
    have hh : (ρ (Fin.last _)).codim = _ :=
      codim_prodStratum (D := c.F.toFlowCategoryDiagram) d
        (α (L.pos (Fin.last _)).1) (β (L.pos (Fin.last _)).2)
    rw [e,c.codim_top] at hh
    omega
  let τ := snocFlag ρ (c.top T hT) (lt_of_le_of_ne (FModule.Strata.le_top c.F.X T hT _) hl)
  have ht : τ (Fin.last _) = c.top T hT := snocFlag_last _ _ _
  obtain ⟨x',vT,yT,ex,ev,hT',hread⟩ := target_value c hCV T hT μ₀ x₀ h₀ κ w hw ρ hl _
    (start_path c d L α β) (rank_path c d ha hb) x hx
  obtain ⟨V,hV,hprod⟩ := ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Coherence.proved.1
    c d hT hA hB p q α β htA htB ha hb L τ (snocFlag_cast _ _ _) ht u.val v.val x.val x' he ex
  have eqV : V = cornerProdSign c d L • vT := by
    apply eq_of_heq
    refine hV.trans ?_
    exact AugBoundaryCorner.CoherenceFace.zsmul_heq (AugBoundaryCorner.CoherenceFace.core c)
      T _ _ (start_path c d L α β) _ _ ex _ _ ev.symm _
  have htens : (1 : c.R) ⊗ₜ[ℤ] V = cornerProdSign c d L • ((1 : c.R) ⊗ₜ[ℤ] vT) := by
    rw [eqV]; exact map_zsmul (TensorProduct.mk ℤ c.R _ 1) _ _
  have hm := multiply_value c d _ _ x u v hu hv he _ _ V hprod _ _ hA' hB'
  let e := SystemLift.eps T d.k.val
  let r := e * (-1 : ℤ)^L.invCount * (-cornerSign c A p) * (-cornerSign c B q)
  have sq (m : ℕ) : (-1 : ℤ)^m * (-1)^m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have rr : r * r = 1 := by
    unfold r e
    rw [mul_mul_mul_comm, neg_mul_neg, sign_sq, mul_one, mul_mul_mul_comm,
      neg_mul_neg, sign_sq, mul_one, mul_mul_mul_comm, parity_sq, sq, one_mul]
  have hmul := atValue_scale c T _ x (laws c T _) r rr hm
  have htgt := atValue_scale c T _ x (laws c T _) ((-1:ℤ)^(p+q)) (sq _) hT'
  rw [smul_smul, sign_product c d L] at htgt
  rw [htens, hb, smul_smul ((prodSignValue A.vdim q : ℤˣ) : ℤ), smul_smul r] at hmul
  have key := atValue_unique c T x hx (laws c T _) htgt hmul
  rw [mulAt_scale, map_zsmul, map_zsmul, map_zsmul, smul_smul] at key
  rw [map_sub, map_zsmul, hread, on_product c d L α β ha hb x xA xB, sub_eq_zero, key, smul_smul]
  have heq : r * (-cornerSign c A p * -cornerSign c B q) = e * (-1:ℤ)^L.invCount := by
    unfold r
    rw [mul_assoc (e * _) (-cornerSign c A p) (-cornerSign c B q),
      mul_assoc (e * _) (-cornerSign c A p * -cornerSign c B q),
      mul_mul_mul_comm (-cornerSign c A p) (-cornerSign c B q) (-cornerSign c A p) (-cornerSign c B q),
      neg_mul_neg, neg_mul_neg, sign_sq, sign_sq, one_mul, mul_one]
  exact congrArg (fun n : ℤ => n • readout c T x
    (mulAt c d _ _ (relRead c A α ha xA) (relRead c B β hb xB))) heq
end Compare

theorem on_of_start {n : ℕ} (ρ : BarFlag (c.F.X.Strata T) n)
    (a : c.F.X.Strata T) (ea : ρ 0 = a) (hc : a.codim = n+1)
    (z : flagSum (bdDiag (c.coh T)) (0+1))
    (h : ∀ x : Pt c T a, (c.subB.atlas T a).baseStrata.level x.val = ⟨a,le_refl _⟩ →
      atStart c T ρ a ea hc x z = 0) :
    ∀ hc' : (ρ 0).codim = n+1, ∀ x : Pt c T (ρ 0),
      (c.subB.atlas T (ρ 0)).baseStrata.level x.val = ⟨ρ 0,le_refl _⟩ →
      onFlag c T ρ hc' x z = 0 := by
  subst a
  intro hc' x hx
  rw [← atStart_eq]
  exact h x hx

/-- The pointwise boundary comparison on positive flags, reduced to the
geometric corner-value theorem, with no change of representatives in the goal. -/
theorem from_corner (hCV : CornerValueStatement) : ProdPointPositiveStatement := by
  intro c T A B d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ _ w hw f hf hs
  intro s n σ hσ _ hc x hx
  apply Flag.point_to_exact c T hT σ hc x (κ - SystemLift.eps T d.k.val • f)
  rw [map_sub, map_zsmul, hf]
  let z := c.incl T hT (0+1) κ - SystemLift.eps T d.k.val • imageProd c d xA xB
  let ρ := pushFlag _ (belowTop (c.top T hT)).strictMono σ
  have eρ : ρ (Fin.last n) = prodStratum c.F.X d (c.top A hA) (c.top B hB) :=
    congrArg Subtype.val hσ
  let C := fun (k : ℕ) (η : BarFlag (c.F.X.Strata T) k) =>
    ∀ hc' : (η 0).codim = k+1, ∀ y : Pt c T (η 0),
      (c.subB.atlas T (η 0)).baseStrata.level y.val = ⟨η 0,le_refl _⟩ →
      onFlag c T η hc' y z = 0
  suffices h : C n ρ from h hc x hx
  refine path_induction c d hA hB C ?_ ρ eρ hc
  intro p q L α β htA htB ha hb
  refine on_of_start c (path c d L α β) _ (start_path c d L α β) (rank_path c d ha hb) z ?_
  exact compare_path c d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ w hw
    hCV p q L α β htA htB ha hb
end ImplicitAtlas.Full.FA.AugBoundaryProd.Positive
end

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

/-- The product-boundary discrepancy on every positive saturated flag
is an actual coboundary after restriction to an interior point. -/
theorem point_pplus_proved : ProdPointPositiveStatement :=
  Positive.from_corner ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.proved

end ImplicitAtlas.Full.FA.AugBoundaryProd

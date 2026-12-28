import ImplicitAtlas.Specs.Full.FA.AugCornerClosure

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedFlow

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerClosure

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

/-- The inclusion of the term of a flag. -/
private def flagGen (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p) :
    (flagValue G σ).X (q + (p : ℤ)) →ₗ[R] flagSum G q :=
  (flagSumIn G p q).comp (flagIn G p (q + (p : ℤ)) σ)

private theorem flagGen_apply (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p)
    (x : (flagValue G σ).X (q + (p : ℤ))) :
    flagGen G q p σ x = flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) := rfl

private theorem flagGen_ext {M : Type} [AddCommGroup M] [Module R M] {G : Diagram R S} {q : ℤ}
    {u v : flagSum G q →ₗ[R] M}
    (h : ∀ (p : ℕ) (σ : BarFlag S p) (x : (flagValue G σ).X (q + (p : ℤ))),
      u (flagGen G q p σ x) = v (flagGen G q p σ x)) : u = v :=
  flagSum_linearMap_ext h

private theorem flagComp_gen_self (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p)
    (x : (flagValue G σ).X (q + (p : ℤ))) : component G q p σ (flagGen G q p σ x) = x := by
  simp only [component, flagGen, flagSumIn, flagIn, LinearMap.comp_apply,
    DirectSum.component.lof_self]

private theorem flagComp_gen_len {G : Diagram R S} {q : ℤ} {p p' : ℕ} (σ : BarFlag S p)
    (τ : BarFlag S p') (hp : p' ≠ p) (x : (flagValue G τ).X (q + (p' : ℤ))) :
    component G q p σ (flagGen G q p' τ x) = 0 := by
  simp only [component, flagGen, flagSumIn, flagIn, LinearMap.comp_apply,
    DirectSum.component.of, dif_neg hp, map_zero]

private theorem flagComp_gen_ne {G : Diagram R S} {q : ℤ} {p : ℕ} (σ τ : BarFlag S p) (hτ : τ ≠ σ)
    (x : (flagValue G τ).X (q + (p : ℤ))) :
    component G q p σ (flagGen G q p τ x) = 0 := by
  simp only [component, flagGen, flagSumIn, flagIn, LinearMap.comp_apply,
    DirectSum.component.lof_self]
  rw [DirectSum.component.of, dif_neg hτ]

private theorem castX_hom_f {C D : ComplexOf R} (f : C ⟶ D) {a b : ℤ} (e : a = b) (x : C.X a) :
    castX D e ((f.f a).hom x) = (f.f b).hom (castX C e x) := by
  subst e
  rfl

private theorem flagD_gen_zero (G : Diagram R S) (q : ℤ) (τ : BarFlag S 0)
    (z : (flagValue G τ).X (q + ((0 : ℕ) : ℤ))) :
    flagD G q (flagGen G q 0 τ z) = flagGen G (q + 1) 0 τ
      (((flagValue G τ).d (q + ((0 : ℕ) : ℤ)) (q + 1 + ((0 : ℕ) : ℤ))).hom z) := by
  rw [flagGen_apply, flagD_zero_in, flagInternal_in]
  rfl

private theorem flagHStep_gen (G : Diagram R S) (p : ℕ) {a b : ℤ} (e : a = b) (τ : BarFlag S (p + 1))
    (z : (flagValue G τ).X a) :
    flagHStep G p e (flagIn G (p + 1) a τ z) =
      ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) • flagIn G p b (flagFace τ i)
        (castX (flagValue G (flagFace τ i)) e (((flagFaceMap G τ i).f a).hom z)) := by
  subst e
  show flagHorizontal G p a (flagIn G (p + 1) a τ z) = _
  rw [flagHorizontal_in]
  rfl

private theorem flagD_gen_succ (G : Diagram R S) (q : ℤ) (m : ℕ) (τ : BarFlag S (m + 1))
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
private theorem flagComp_gen_face {G : Diagram R S} {q : ℤ} {p : ℕ} (σ : BarFlag S p)
    (τ : BarFlag S (p + 1)) (i : Fin (p + 2)) (e : flagFace τ i = σ)
    (l : τ 0 ≤ σ 0) (r : σ (Fin.last p) ≤ τ (Fin.last (p + 1)))
    {a : ℤ} (ha : a = q + (p : ℤ)) (z : (flagValue G τ).X a) :
    component G q p σ (flagGen G q p (flagFace τ i)
        (castX (flagValue G (flagFace τ i)) ha (((flagFaceMap G τ i).f a).hom z))) =
      (((cofaceMap G σ τ l r).f (q + (p : ℤ))).hom (castX (flagValue G τ) ha z)) := by
  subst e
  rw [flagComp_gen_self, castX_hom_f]
  rfl


private theorem inclSum_gen {T : Type} [PartialOrder T] [Fintype T] (F : Diagram R S) (e : T ↪o S) (q : ℤ) (p : ℕ) (σ : BarFlag T p)
    (x : (flagValue (restrictDiagram F e) σ).X (q + (p : ℤ))) :
    inclSum F e q (flagGen (restrictDiagram F e) q p σ x) = flagGen F q p (σ.trans e) x := by
  simp only [inclSum, flagGen, flagSumIn, flagIn, LinearMap.comp_apply, DirectSum.toModule_lof]
  rfl


theorem flag_proved : FlagStatement := by
  intro R _ S _ _ G top p hp σ ht M _ _ Ψ hface a β κ h
  let P := Ψ.comp (component G (0 + 1) p σ)
  let D := ((flagValue G σ).d (0 + (p : ℤ)) (1 + (p : ℤ))).hom
  have hincl : P.comp (inclSum G (belowTop top) (0 + 1)) = 0 := by
    refine flagGen_ext fun m τ z => ?_
    change Ψ (component G (0 + 1) p σ (inclSum G (belowTop top) (0 + 1)
      (flagGen (restrictDiagram G (belowTop top)) (0 + 1) m τ z))) = 0
    rw [inclSum_gen]
    by_cases hm : m = p
    · subst m
      have hne : τ.trans (belowTop top) ≠ σ := by
        intro e
        apply (τ (Fin.last p)).property
        change (τ.trans (belowTop top)) (Fin.last p) = top
        rw [e, ht]
      rw [flagComp_gen_ne σ _ hne, map_zero]
    · rw [flagComp_gen_len σ _ hm, map_zero]
  have hv : P (vertexInclAux G top (0 + 1) a) = 0 := by
    change Ψ (component G (0 + 1) p σ (flagGen G (0 + 1) 0 (vertexFlag top)
      (castX (flagValue G (vertexFlag top)) (by simp) a))) = 0
    rw [flagComp_gen_len σ _ (by omega), map_zero]
  have hd : P.comp (flagD G 0) =
      ((-1 : R) ^ p) • (Ψ.comp (D.comp (component G 0 p σ))) := by
    refine flagGen_ext fun m τ z => ?_
    change Ψ (component G (0 + 1) p σ (flagD G 0 (flagGen G 0 m τ z))) =
      ((-1 : R) ^ p) • Ψ (D (component G 0 p σ (flagGen G 0 m τ z)))
    cases m with
    | zero =>
      have hlen : (0 : ℕ) ≠ p := by omega
      rw [flagD_gen_zero, flagComp_gen_len σ _ hlen, flagComp_gen_len σ _ hlen,
        map_zero, map_zero, map_zero, smul_zero]
    | succ m =>
      rw [flagD_gen_succ, map_add, map_sum, map_add, map_sum]
      have hh : ∑ i : Fin (m + 2), Ψ (component G (0 + 1) p σ (((-1 : R) ^ i.val) •
          flagGen G (0 + 1) m (flagFace τ i)
            (castX (flagValue G (flagFace τ i)) (flag_succ_eq 0 m)
              (((flagFaceMap G τ i).f _).hom z)))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, map_smul]
        by_cases hm : m = p
        · subst m
          by_cases e : flagFace τ i = σ
          · have l : τ 0 ≤ σ 0 := by
              rw [← e]
              exact τ.monotone (Fin.zero_le _)
            have r : σ (Fin.last p) ≤ τ (Fin.last (p + 1)) := by
              rw [← e]
              exact τ.monotone (Fin.le_last _)
            rw [flagComp_gen_face (G := G) (q := 0 + 1) σ τ i e l r (flag_succ_eq 0 p) z]
            have hz := hface τ i e l r (castX (flagValue G τ) (flag_succ_eq 0 p) z)
            exact (congrArg (fun u : M => ((-1 : R) ^ i.val) • u) hz).trans (smul_zero _)
          · rw [flagComp_gen_ne σ _ e, map_zero, smul_zero]
        · rw [flagComp_gen_len σ _ hm, map_zero, smul_zero]
      rw [hh, zero_add, map_smul, map_smul]
      by_cases hm : m + 1 = p
      · subst p
        by_cases e : τ = σ
        · subst τ
          rw [flagComp_gen_self, flagComp_gen_self]
          rfl
        · rw [flagComp_gen_ne σ τ e, flagComp_gen_ne σ τ e]
          simp only [map_zero, smul_zero]
      · rw [flagComp_gen_len σ _ hm, flagComp_gen_len σ _ hm]
        simp only [map_zero, smul_zero]
  have hbelow : P (inclSum G (belowTop top) (0 + 1) κ) = 0 := LinearMap.congr_fun hincl κ
  have htotal := congrArg P h
  rw [hbelow, map_sub, map_neg, hv, neg_zero, zero_sub] at htotal
  have hz : P (flagD G 0 β) = 0 := neg_eq_zero.mp htotal.symm
  have hs : ((-1 : R) ^ p) • Ψ (D (component G 0 p σ β)) = 0 :=
    (LinearMap.congr_fun hd β).symm.trans hz
  have hsign : ((-1 : R) ^ p) * ((-1 : R) ^ p) = 1 := by
    rw [← mul_pow]
    simp
  have hz' := congrArg (fun x : M => ((-1 : R) ^ p) • x) hs
  simpa only [smul_smul, hsign, one_smul, smul_zero] using hz'

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue

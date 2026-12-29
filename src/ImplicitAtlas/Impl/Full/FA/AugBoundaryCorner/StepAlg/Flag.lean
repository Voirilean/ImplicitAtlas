import ImplicitAtlas.Specs.Full.FA.AugCornerClosure
import ImplicitAtlas.Specs.Full.FA.AugCornerStepParts

/-!
Flag-level algebra for `StepAlg`: projecting `flagD` onto saturated suffix flags `σ` and
one-step prepended flags `s :: σ`, plus vanishing of `inclSum` and `vertexInclAux` components.
-/

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerClosure
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts

section FlagOps

variable {S : Type} [PartialOrder S]

/-- Prepend a strictly smaller vertex `s < σ 0` to a flag `σ` of length `m`. -/
def consFlag {m : ℕ} (s : S) (σ : BarFlag S m) (h : s < σ 0) : BarFlag S (m + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cases s (fun j => σ j)) (by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun h0 => absurd h0 (lt_irrefl _)) (fun j' _ => ?_) j
      exact lt_of_lt_of_le h (σ.monotone (Fin.zero_le j'))
    · refine Fin.cases (fun h0 => absurd h0 (not_lt_of_ge (Fin.zero_le _))) (fun j' hij' => ?_) j
      exact σ.strictMono (Fin.succ_lt_succ_iff.mp hij'))

@[simp] theorem consFlag_zero {m : ℕ} (s : S) (σ : BarFlag S m) (h : s < σ 0) :
    consFlag s σ h 0 = s := rfl

@[simp] theorem consFlag_succ {m : ℕ} (s : S) (σ : BarFlag S m) (h : s < σ 0) (j : Fin (m + 1)) :
    consFlag s σ h j.succ = σ j := rfl

theorem consFlag_last {m : ℕ} (s : S) (σ : BarFlag S m) (h : s < σ 0) :
    consFlag s σ h (Fin.last (m + 1)) = σ (Fin.last m) := by
  change consFlag s σ h (Fin.last m).succ = σ (Fin.last m)
  rfl

theorem flagFace_consFlag_zero {m : ℕ} (s : S) (σ : BarFlag S m) (h : s < σ 0) :
    flagFace (consFlag s σ h) 0 = σ := by
  ext j
  change consFlag s σ h (Fin.succAbove 0 j) = σ j
  simp [Fin.succAbove_zero]

theorem flagFace_consFlag_one {m : ℕ} (s u : S) (σ : BarFlag S m) (h1 : s < u) (h2 : u < σ 0) :
    flagFace (consFlag s (consFlag u σ h2) h1) 1 = consFlag s σ (h1.trans h2) := by
  ext j
  refine Fin.cases ?_ (fun j' => ?_) j
  · change consFlag s (consFlag u σ h2) h1 (Fin.succAbove 1 0) = s
    rfl
  · change consFlag s (consFlag u σ h2) h1 (Fin.succAbove 1 j'.succ) = σ j'
    have hsucc : Fin.succAbove (1 : Fin (m + 3)) j'.succ = j'.succ.succ := by
      ext
      simp [Fin.succAbove, Fin.lt_def]
    rw [hsucc]
    rfl

theorem consFlag_eq_of_flagFace_zero {m : ℕ} {σ : BarFlag S m} {η : BarFlag S (m + 1)}
    (e : flagFace η 0 = σ) :
    η = consFlag (η 0) σ (by
      have h0 : η 1 = σ 0 := by
        have := DFunLike.congr_fun e 0
        simpa [flagFace, Fin.succAbove_zero] using this
      rw [← h0]
      exact η.strictMono (show (0 : Fin (m + 2)) < 1 by simp [Fin.lt_def])) := by
  ext j
  refine Fin.cases rfl (fun j' => ?_) j
  have := DFunLike.congr_fun e j'
  simpa [flagFace, Fin.succAbove_zero] using this

theorem consFlag_injective {m : ℕ} (σ : BarFlag S m) :
    ∀ {s1 s2 : S} (h1 : s1 < σ 0) (h2 : s2 < σ 0),
      consFlag s1 σ h1 = consFlag s2 σ h2 → s1 = s2 := by
  intro s1 s2 h1 h2 heq
  simpa using DFunLike.congr_fun heq 0

theorem insertFlag_injective {m : ℕ} (s : S) (σ : BarFlag S m) :
    ∀ {u1 u2 : S} (h1 : s < u1) (h1' : u1 < σ 0) (h2 : s < u2) (h2' : u2 < σ 0),
      consFlag s (consFlag u1 σ h1') h1 = consFlag s (consFlag u2 σ h2') h2 → u1 = u2 := by
  intro u1 u2 h1 h1' h2 h2' heq
  have := DFunLike.congr_fun heq (Fin.succ 0)
  simpa using this

theorem eq_insertFlag_of_flagFace_one {m : ℕ} {s : S} {σ : BarFlag S m} {h : s < σ 0}
    {η : BarFlag S (m + 2)} (e : flagFace η 1 = consFlag s σ h) :
    ∃ (h1 : s < η 1) (h2 : η 1 < σ 0), η = consFlag s (consFlag (η 1) σ h2) h1 := by
  have h0 : η 0 = s := by
    have := DFunLike.congr_fun e 0
    simpa [flagFace] using this
  have h2eq : η (Fin.succ (Fin.succ 0)) = σ 0 := by
    have := DFunLike.congr_fun e (Fin.succ 0)
    have hsucc : Fin.succAbove (1 : Fin (m + 3)) (Fin.succ 0) = Fin.succ (Fin.succ 0) := by
      ext; simp [Fin.succAbove, Fin.lt_def]
    simpa [flagFace, hsucc] using this
  have h1 : s < η 1 := by
    rw [← h0]
    exact η.strictMono (show (0 : Fin (m + 3)) < 1 by simp [Fin.lt_def])
  have h2 : η 1 < σ 0 := by
    rw [← h2eq]
    exact η.strictMono (show (1 : Fin (m + 3)) < Fin.succ (Fin.succ 0) by simp [Fin.lt_def])
  refine ⟨h1, h2, ?_⟩
  ext j
  refine Fin.cases (by simpa using h0) (fun j1 => ?_) j
  refine Fin.cases rfl (fun j2 => ?_) j1
  have := DFunLike.congr_fun e j2.succ
  have hsucc : Fin.succAbove (1 : Fin (m + 3)) j2.succ = j2.succ.succ := by
    ext; simp [Fin.succAbove, Fin.lt_def]
  simpa [flagFace, hsucc] using this

end FlagOps

section DiagramAlgebra

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

private def flagGen (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p) :
    (flagValue G σ).X (q + (p : ℤ)) →ₗ[R] flagSum G q :=
  (flagSumIn G p q).comp (flagIn G p (q + (p : ℤ)) σ)

private theorem flagGen_apply (G : Diagram R S) (q : ℤ) (p : ℕ) (σ : BarFlag S p)
    (x : (flagValue G σ).X (q + (p : ℤ))) :
    flagGen G q p σ x = flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) := rfl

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

private theorem inclSum_gen {T : Type} [PartialOrder T] [Fintype T] (F : Diagram R S) (e : T ↪o S)
    (q : ℤ) (p : ℕ) (σ : BarFlag T p) (x : (flagValue (restrictDiagram F e) σ).X (q + (p : ℤ))) :
    inclSum F e q (flagGen (restrictDiagram F e) q p σ x) = flagGen F q p (σ.trans e) x := by
  simp only [inclSum, flagGen, flagSumIn, flagIn, LinearMap.comp_apply, DirectSum.toModule_lof]
  rfl

private theorem flagSum_linearMap_ext {G : Diagram R S} {q : ℤ} {M : Type*}
    [AddCommGroup M] [Module R M] {f g : flagSum G q →ₗ[R] M}
    (h : ∀ p σ z, f (flagGen G q p σ z) = g (flagGen G q p σ z)) : f = g := by
  refine DirectSum.linearMap_ext R fun p => ?_
  refine DirectSum.linearMap_ext R fun σ => ?_
  ext z
  exact h p σ z

/-- Exact formula for the `σ`-component of `flagD G 0 β`. -/
theorem component_flagD_zero (G : Diagram R S) (m : ℕ) (σ : BarFlag S m) (β : flagSum G 0) :
    component G (0 + 1) m σ (flagD G 0 β) =
      ((-1 : R) ^ m) • ((flagValue G σ).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ))).hom
          (component G 0 m σ β) +
      ∑ η : BarFlag S (m + 1), ∑ i : Fin (m + 2),
        if e : flagFace η i = σ then
          ((-1 : R) ^ i.val) •
            ((cofaceMap G σ η (e ▸ η.monotone (Fin.zero_le _))
              (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom
              (castX (flagValue G η) (flag_succ_eq 0 m) (component G 0 (m + 1) η β))
        else 0 := by
  let L : flagSum G 0 →ₗ[R] (flagValue G σ).X (0 + 1 + (m : ℤ)) :=
    (component G (0 + 1) m σ).comp (flagD G 0)
  let R1 : flagSum G 0 →ₗ[R] (flagValue G σ).X (0 + 1 + (m : ℤ)) :=
    ((-1 : R) ^ m) •
      (((flagValue G σ).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ))).hom.comp (component G 0 m σ))
  let R2 : flagSum G 0 →ₗ[R] (flagValue G σ).X (0 + 1 + (m : ℤ)) :=
    ∑ η : BarFlag S (m + 1), ∑ i : Fin (m + 2),
      if e : flagFace η i = σ then
        ((-1 : R) ^ i.val) •
          (((cofaceMap G σ η (e ▸ η.monotone (Fin.zero_le _))
            (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom.comp
            (((eqToHom (congrArg (flagValue G η).X (flag_succ_eq 0 m))).hom).comp
              (component G 0 (m + 1) η)))
      else 0
  have hcast : ∀ (η : BarFlag S (m + 1)) (z : (flagValue G η).X (0 + ((m + 1 : ℕ) : ℤ))),
      ((eqToHom (congrArg (flagValue G η).X (flag_succ_eq 0 m))).hom) z =
        castX (flagValue G η) (flag_succ_eq 0 m) z := by
    intro η z
    have haux : ∀ (q1 q2 : ℤ) (hq : q1 = q2) (w : (flagValue G η).X q1),
        (eqToHom (congrArg (flagValue G η).X hq)).hom w = castX (flagValue G η) hq w := by
      rintro q1 _ rfl w; rfl
    exact haux _ _ (flag_succ_eq 0 m) z
  have hR2 : ∀ x : flagSum G 0, R2 x =
      ∑ η : BarFlag S (m + 1), ∑ i : Fin (m + 2),
        if e : flagFace η i = σ then
          ((-1 : R) ^ i.val) •
            ((cofaceMap G σ η (e ▸ η.monotone (Fin.zero_le _))
              (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom
              (castX (flagValue G η) (flag_succ_eq 0 m) (component G 0 (m + 1) η x))
        else 0 := by
    intro x
    simp only [R2, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with e
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply, hcast]
    · simp only [LinearMap.zero_apply]
  have hLR : L = R1 + R2 := by
    refine flagSum_linearMap_ext (G := G) fun k τ z => ?_
    rw [LinearMap.add_apply, hR2]
    change component G (0 + 1) m σ (flagD G 0 (flagGen G 0 k τ z)) =
      ((-1 : R) ^ m) • ((flagValue G σ).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ))).hom
          (component G 0 m σ (flagGen G 0 k τ z)) +
        ∑ η : BarFlag S (m + 1), ∑ i : Fin (m + 2),
          (if e : flagFace η i = σ then
            ((-1 : R) ^ i.val) •
              ((cofaceMap G σ η (e ▸ η.monotone (Fin.zero_le _))
                (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom
                (castX (flagValue G η) (flag_succ_eq 0 m)
                  (component G 0 (m + 1) η (flagGen G 0 k τ z)))
          else 0)
    cases k with
    | zero =>
      rw [flagD_gen_zero]
      have hsum0 : ∑ η : BarFlag S (m + 1), ∑ i : Fin (m + 2),
          (if e : flagFace η i = σ then
            ((-1 : R) ^ i.val) •
              ((cofaceMap G σ η (e ▸ η.monotone (Fin.zero_le _))
                (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom
                (castX (flagValue G η) (flag_succ_eq 0 m)
                  (component G 0 (m + 1) η (flagGen G 0 0 τ z)))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun i _ => ?_
        split_ifs with e
        · rw [flagComp_gen_len η τ (Nat.zero_ne_add_one m)]
          simp [castX]
        · rfl
      rw [hsum0, add_zero]
      cases m with
      | zero =>
        by_cases hτσ : τ = σ
        · subst hτσ
          rw [flagComp_gen_self, flagComp_gen_self]
          simp
        · rw [flagComp_gen_ne σ τ hτσ, flagComp_gen_ne σ τ hτσ]
          simp
      | succ m' =>
        rw [flagComp_gen_len σ τ (Nat.zero_ne_add_one m'),
          flagComp_gen_len σ τ (Nat.zero_ne_add_one m')]
        simp
    | succ k' =>
      rw [flagD_gen_succ, map_add, map_sum, map_smul]
      rw [add_comm (∑ _ : Fin (k' + 2), _)]
      congr 1
      · by_cases hk : k' + 1 = m
        · subst hk
          by_cases hτσ : τ = σ
          · subst hτσ
            rw [flagComp_gen_self, flagComp_gen_self]
          · rw [flagComp_gen_ne σ τ hτσ, flagComp_gen_ne σ τ hτσ]
            simp
        · rw [flagComp_gen_len σ τ hk, flagComp_gen_len σ τ hk]
          simp
      · by_cases hk : k' = m
        · subst hk
          rw [Finset.sum_eq_single τ]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, flagComp_gen_self]
            split_ifs with e
            · rw [flagComp_gen_face (G := G) (q := 0 + 1) σ τ i e _ _ (flag_succ_eq 0 k') z]
            · rw [flagComp_gen_ne σ _ e, smul_zero]
          · intro η _ hη
            refine Finset.sum_eq_zero fun i _ => ?_
            split_ifs with e
            · rw [flagComp_gen_ne η τ hη.symm]
              simp [castX]
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ τ) hmem
        · have hlhs : ∑ i : Fin (k' + 2), component G (0 + 1) m σ
              (((-1 : R) ^ i.val) • flagGen G (0 + 1) k' (flagFace τ i)
                (castX (flagValue G (flagFace τ i)) (flag_succ_eq 0 k')
                  (((flagFaceMap G τ i).f _).hom z))) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [map_smul, flagComp_gen_len σ _ hk, smul_zero]
          have hrhs : ∑ η : BarFlag S (m + 1), ∑ i : Fin (m + 2),
              (if e : flagFace η i = σ then
                ((-1 : R) ^ i.val) •
                  ((cofaceMap G σ η (e ▸ η.monotone (Fin.zero_le _))
                    (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom
                    (castX (flagValue G η) (flag_succ_eq 0 m)
                      (component G 0 (m + 1) η (flagGen G 0 (k' + 1) τ z)))
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun i _ => ?_
            split_ifs with e
            · rw [flagComp_gen_len η τ (by omega)]
              simp [castX]
            · rfl
          rw [hlhs, hrhs]
  have hval := LinearMap.congr_fun hLR β
  rw [LinearMap.add_apply, hR2] at hval
  exact hval

/-- `inclSum` from `belowTop top` has zero component on any flag ending at `top`. -/
theorem component_inclSum_eq_zero (G : Diagram R S) (top : S) (q : ℤ) (m : ℕ)
    (σ : BarFlag S m) (ht : σ (Fin.last m) = top)
    (κ : flagSum (restrictDiagram G (belowTop top)) q) :
    component G q m σ (inclSum G (belowTop top) q κ) = 0 := by
  have h0 : (component G q m σ).comp (inclSum G (belowTop top) q) = 0 := by
    refine flagSum_linearMap_ext (R := R) (G := restrictDiagram G (belowTop top)) fun k τ z => ?_
    change component G q m σ (inclSum G (belowTop top) q
      (flagGen (restrictDiagram G (belowTop top)) q k τ z)) = 0
    rw [inclSum_gen]
    by_cases hk : k = m
    · subst hk
      have hne : τ.trans (belowTop top) ≠ σ := by
        intro e
        apply (τ (Fin.last k)).property
        change (τ.trans (belowTop top)) (Fin.last k) = top
        rw [e, ht]
      exact flagComp_gen_ne (G := G) σ (τ.trans (belowTop top)) hne z
    · exact flagComp_gen_len (G := G) σ (τ.trans (belowTop top)) hk z
  exact LinearMap.congr_fun h0 κ

/-- `vertexInclAux` at `top` has zero component on any flag of length `m ≥ 1`. -/
theorem component_vertexInclAux_succ (G : Diagram R S) (top : S) (q : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (σ : BarFlag S m) (a : (G.obj top top le_rfl).X q) :
    component G q m σ (vertexInclAux G top q a) = 0 := by
  change component G q m σ (flagGen G q 0 (vertexFlag top)
    (castX (flagValue G (vertexFlag top)) (by simp) a)) = 0
  exact flagComp_gen_len σ _ (by omega) _

/-- `vertexInclAux` at `top` has component `castX a` on `vertexFlag top`. -/
theorem component_vertexInclAux_zero (G : Diagram R S) (top : S) (q : ℤ)
    (a : (G.obj top top le_rfl).X q) :
    component G q 0 (vertexFlag top) (vertexInclAux G top q a) =
      castX (flagValue G (vertexFlag top)) (by simp) a := by
  change component G q 0 (vertexFlag top) (flagGen G q 0 (vertexFlag top)
    (castX (flagValue G (vertexFlag top)) (by simp) a)) = _
  exact flagComp_gen_self G q 0 (vertexFlag top) _

end DiagramAlgebra

section SaturatedStrata

variable (c : GeomContext) (t : FlowTriple c.P)

/-- A flag `σ` is saturated if consecutive strata differ in codimension by 1 and it ends at a
codimension-0 stratum. -/
def IsSaturated {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m) : Prop :=
  (σ (Fin.last m)).codim = 0 ∧
    ∀ j : Fin m, (σ j.castSucc).codim = (σ j.succ).codim + 1

theorem isSaturated_tailFlag (h : c.F.X.Supp t) {p : ℕ}
    (τ : BarFlag (c.F.X.Strata t) (p + 1)) (hτ : τ (Fin.last (p + 1)) = c.top t h)
    (hc : (τ 0).codim = p + 1) (k : ℕ) (hk : k ≤ p + 1) :
    IsSaturated c t (tailFlag τ k hk) := by
  refine ⟨?_, ?_⟩
  · rw [tailFlag_last, hτ, c.codim_top]
  · intro j
    have h1 := saturated_codim c t h τ hτ hc ⟨p + 1 - k + j.1, by omega⟩
    have h2 := saturated_codim c t h τ hτ hc ⟨p + 1 - k + (j.1 + 1), by omega⟩
    simp only [Fin.val_mk] at h1 h2
    change (τ ⟨p + 1 - k + j.1, _⟩).codim = (τ ⟨p + 1 - k + (j.1 + 1), _⟩).codim + 1
    omega

/-- Any coface of a saturated flag must delete index `0`. -/
theorem flagFace_eq_saturated_index_zero {m : ℕ} {σ : BarFlag (c.F.X.Strata t) m}
    (hsat : IsSaturated c t σ) {η : BarFlag (c.F.X.Strata t) (m + 1)}
    {i : Fin (m + 2)} (e : flagFace η i = σ) : i = 0 := by
  by_contra hi
  by_cases hlast : i = Fin.last (m + 1)
  · subst hlast
    have hprev : η (Fin.last m).castSucc = σ (Fin.last m) := by
      have := DFunLike.congr_fun e (Fin.last m)
      have hsub : Fin.succAbove (Fin.last (m + 1)) (Fin.last m) = (Fin.last m).castSucc := by
        ext; simp [Fin.succAbove, Fin.lt_def]
      simpa [flagFace, hsub] using this
    have hlt : σ (Fin.last m) < η (Fin.last (m + 1)) := by
      rw [← hprev]
      exact η.strictMono (Fin.castSucc_lt_last (Fin.last m))
    have hcod := FModule.Strata.codim_strictAnti hlt
    have h0 := hsat.1
    omega
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
    have hi_lt : i.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
      (fun h1 => hlast (Fin.ext h1))
    let j : Fin m := ⟨i.1 - 1, by omega⟩
    have hleft : η j.castSucc.castSucc = σ j.castSucc := by
      have := DFunLike.congr_fun e j.castSucc
      have hsub : Fin.succAbove i j.castSucc = j.castSucc.castSucc := by
        ext; simp only [Fin.succAbove, Fin.lt_def, j]; split_ifs <;> simp_all <;> omega
      simpa [flagFace, hsub] using this
    have hright : η j.succ.succ = σ j.succ := by
      have := DFunLike.congr_fun e j.succ
      have hsub : Fin.succAbove i j.succ = j.succ.succ := by
        ext; simp only [Fin.succAbove, Fin.lt_def, j]; split_ifs <;> simp_all <;> omega
      simpa [flagFace, hsub] using this
    have hlt1 : σ j.castSucc < η i := by
      rw [← hleft]
      exact η.strictMono (show j.castSucc.castSucc < i by simp [Fin.lt_def, j]; omega)
    have hlt2 : η i < σ j.succ := by
      rw [← hright]
      exact η.strictMono (show i < j.succ.succ by simp [Fin.lt_def, j]; omega)
    have hc1 := FModule.Strata.codim_strictAnti hlt1
    have hc2 := FModule.Strata.codim_strictAnti hlt2
    have hstep := hsat.2 j
    omega

/-- Any coface of `consFlag s σ hlt` (with `σ` saturated) must delete index `0` or `1`. -/
theorem flagFace_eq_cons_saturated_index {m : ℕ} {σ : BarFlag (c.F.X.Strata t) m}
    (hsat : IsSaturated c t σ) {s : c.F.X.Strata t} (hlt : s < σ 0)
    {η : BarFlag (c.F.X.Strata t) (m + 2)} {i : Fin (m + 3)}
    (e : flagFace η i = consFlag s σ hlt) : i = 0 ∨ i = 1 := by
  by_contra h01
  push_neg at h01
  obtain ⟨hi0, hi1⟩ := h01
  by_cases hlast : i = Fin.last (m + 2)
  · subst hlast
    have hprev : η (Fin.last (m + 1)).castSucc = σ (Fin.last m) := by
      have := DFunLike.congr_fun e (Fin.last (m + 1))
      have hsub : Fin.succAbove (Fin.last (m + 2)) (Fin.last (m + 1)) =
          (Fin.last (m + 1)).castSucc := by
        ext; simp [Fin.succAbove, Fin.lt_def]
      simpa [flagFace, hsub, consFlag_last] using this
    have hlt' : σ (Fin.last m) < η (Fin.last (m + 2)) := by
      rw [← hprev]
      exact η.strictMono (Fin.castSucc_lt_last (Fin.last (m + 1)))
    have hcod := FModule.Strata.codim_strictAnti hlt'
    have h0 := hsat.1
    omega
  · have hi_ge2 : 2 ≤ i.1 := by
      have hne0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
      have hne1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
      omega
    have hi_lt : i.1 < m + 2 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
      (fun h1 => hlast (Fin.ext h1))
    let j : Fin m := ⟨i.1 - 2, by omega⟩
    have hleft : η j.castSucc.succ.castSucc = σ j.castSucc := by
      have := DFunLike.congr_fun e j.castSucc.succ
      have hsub : Fin.succAbove i j.castSucc.succ = j.castSucc.succ.castSucc := by
        ext; simp only [Fin.succAbove, Fin.lt_def, j]; split_ifs <;> simp_all <;> omega
      simpa [flagFace, hsub] using this
    have hright : η j.succ.succ.succ = σ j.succ := by
      have := DFunLike.congr_fun e j.succ.succ
      have hsub : Fin.succAbove i j.succ.succ = j.succ.succ.succ := by
        ext; simp only [Fin.succAbove, Fin.lt_def, j]; split_ifs <;> simp_all <;> omega
      simpa [flagFace, hsub] using this
    have hlt1 : σ j.castSucc < η i := by
      rw [← hleft]
      exact η.strictMono (show j.castSucc.succ.castSucc < i by simp [Fin.lt_def, j]; omega)
    have hlt2 : η i < σ j.succ := by
      rw [← hright]
      exact η.strictMono (show i < j.succ.succ.succ by simp [Fin.lt_def, j]; omega)
    have hc1 := FModule.Strata.codim_strictAnti hlt1
    have hc2 := FModule.Strata.codim_strictAnti hlt2
    have hstep := hsat.2 j
    omega

/-- Simplified `component_flagD_zero` for a saturated flag `σ`: only `i = 0` (`s < σ 0`) survives. -/
theorem component_flagD_saturated {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m)
    (hsat : IsSaturated c t σ) (β : flagSum (bdDiag (c.coh t)) 0) :
    component (bdDiag (c.coh t)) (0 + 1) m σ (flagD (bdDiag (c.coh t)) 0 β) =
      ((-1 : c.R) ^ m) • ((flagValue (bdDiag (c.coh t)) σ).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ))).hom
          (component (bdDiag (c.coh t)) 0 m σ β) +
      ∑ s : {s : c.F.X.Strata t // s < σ 0},
        ((cofaceMap (bdDiag (c.coh t)) σ (consFlag s.1 σ s.2) s.2.le
            (by rw [consFlag_last])).f (0 + 1 + (m : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) (consFlag s.1 σ s.2)) (flag_succ_eq 0 m)
            (component (bdDiag (c.coh t)) 0 (m + 1) (consFlag s.1 σ s.2) β)) := by
  rw [component_flagD_zero]
  congr 1
  -- Reduce the inner sum over i : Fin (m + 2) to i = 0
  have hinner : ∀ η : BarFlag (c.F.X.Strata t) (m + 1),
      (∑ i : Fin (m + 2),
        if e : flagFace η i = σ then
          ((-1 : c.R) ^ i.val) •
            ((cofaceMap (bdDiag (c.coh t)) σ η (e ▸ η.monotone (Fin.zero_le _))
              (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom
              (castX (flagValue (bdDiag (c.coh t)) η) (flag_succ_eq 0 m)
                (component (bdDiag (c.coh t)) 0 (m + 1) η β))
        else 0) =
      if e : flagFace η 0 = σ then
        ((cofaceMap (bdDiag (c.coh t)) σ η (e ▸ η.monotone (Fin.zero_le _))
          (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) η) (flag_succ_eq 0 m)
            (component (bdDiag (c.coh t)) 0 (m + 1) η β))
      else 0 := by
    intro η
    rw [Finset.sum_eq_single (0 : Fin (m + 2))]
    · split_ifs <;> simp
    · intro i _ hi
      split_ifs with e
      · exact absurd (flagFace_eq_saturated_index_zero c t hsat e) hi
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  simp_rw [hinner]
  -- Reindex η with flagFace η 0 = σ by s : {s // s < σ 0}
  refine (Finset.sum_bij_ne_zero
    (fun (s : {s : c.F.X.Strata t // s < σ 0}) _ _ => consFlag s.1 σ s.2)
    (fun _ _ _ => Finset.mem_univ _)
    (fun s1 _ _ s2 _ _ heq => Subtype.ext (consFlag_injective σ s1.2 s2.2 heq))
    (fun η _ hne => ?_)
    (fun s _ _ => ?_)).symm
  · split_ifs at hne with e
    · have hlt : η 0 < σ 0 := by
        have h1 : η 1 = σ 0 := by
          have := DFunLike.congr_fun e 0
          simpa [flagFace, Fin.succAbove_zero] using this
        rw [← h1]
        exact η.strictMono (show (0 : Fin (m + 2)) < 1 by simp [Fin.lt_def])
      exact ⟨⟨η 0, hlt⟩, Finset.mem_univ _, by
        intro h0
        have haux : ∀ (η' : BarFlag (c.F.X.Strata t) (m + 1)) (e' : flagFace η' 0 = σ),
            η = η' →
            ((cofaceMap (bdDiag (c.coh t)) σ η' (e' ▸ η'.monotone (Fin.zero_le _))
              (e' ▸ η'.monotone (Fin.le_last _))).f (0 + 1 + (m : ℤ))).hom
              (castX (flagValue (bdDiag (c.coh t)) η') (flag_succ_eq 0 m)
                (component (bdDiag (c.coh t)) 0 (m + 1) η' β)) ≠ 0 := by
          rintro _ _ rfl
          exact hne
        exact haux (consFlag (η 0) σ hlt) (flagFace_consFlag_zero (η 0) σ hlt)
          (consFlag_eq_of_flagFace_zero e) h0, (consFlag_eq_of_flagFace_zero e).symm⟩
    · exact absurd rfl hne
  · rw [dif_pos (flagFace_consFlag_zero s.1 σ s.2)]

/-- Simplified `component_flagD_zero` for `σ' = consFlag s σ hlt` (with `σ` saturated):
only `i = 0` (`r < s`, sign `+1`) and `i = 1` (`s < u < σ 0`, sign `-1`, `cofaceMap = id`)
survive. -/
theorem component_flagD_cons_saturated {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m)
    (hsat : IsSaturated c t σ) (s : c.F.X.Strata t) (hlt : s < σ 0)
    (β : flagSum (bdDiag (c.coh t)) 0) :
    let σ' := consFlag s σ hlt
    component (bdDiag (c.coh t)) (0 + 1) (m + 1) σ' (flagD (bdDiag (c.coh t)) 0 β) =
      ((-1 : c.R) ^ (m + 1)) •
          ((flagValue (bdDiag (c.coh t)) σ').d (0 + ((m + 1 : ℕ) : ℤ))
            (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
            (component (bdDiag (c.coh t)) 0 (m + 1) σ' β) +
      (∑ r : {r : c.F.X.Strata t // r < s},
        ((cofaceMap (bdDiag (c.coh t)) σ' (consFlag r.1 σ' r.2) r.2.le
            (by simp [σ', consFlag_last])).f (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) (consFlag r.1 σ' r.2)) (flag_succ_eq 0 (m + 1))
            (component (bdDiag (c.coh t)) 0 (m + 2) (consFlag r.1 σ' r.2) β))) -
      (∑ u : {u : c.F.X.Strata t // s < u ∧ u < σ 0},
        ((eqToHom (show flagValue (bdDiag (c.coh t)) (consFlag s (consFlag u.1 σ u.2.2) u.2.1) =
            flagValue (bdDiag (c.coh t)) σ' by
              unfold flagValue
              simp [σ', consFlag_last])).f (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) (consFlag s (consFlag u.1 σ u.2.2) u.2.1))
            (flag_succ_eq 0 (m + 1))
            (component (bdDiag (c.coh t)) 0 (m + 2)
              (consFlag s (consFlag u.1 σ u.2.2) u.2.1) β))) := by
  intro σ'
  rw [component_flagD_zero, add_sub_assoc]
  congr 1
  -- Split inner sum over i : Fin (m + 3) into i = 0 and i = 1
  have hinner : ∀ η : BarFlag (c.F.X.Strata t) (m + 2),
      (∑ i : Fin (m + 3),
        if e : flagFace η i = σ' then
          ((-1 : c.R) ^ i.val) •
            ((cofaceMap (bdDiag (c.coh t)) σ' η (e ▸ η.monotone (Fin.zero_le _))
              (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
              (castX (flagValue (bdDiag (c.coh t)) η) (flag_succ_eq 0 (m + 1))
                (component (bdDiag (c.coh t)) 0 (m + 2) η β))
        else 0) =
      (if e : flagFace η 0 = σ' then
        ((cofaceMap (bdDiag (c.coh t)) σ' η (e ▸ η.monotone (Fin.zero_le _))
          (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) η) (flag_succ_eq 0 (m + 1))
            (component (bdDiag (c.coh t)) 0 (m + 2) η β))
      else 0) -
      (if e : flagFace η 1 = σ' then
        ((cofaceMap (bdDiag (c.coh t)) σ' η (e ▸ η.monotone (Fin.zero_le _))
          (e ▸ η.monotone (Fin.le_last _))).f (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) η) (flag_succ_eq 0 (m + 1))
            (component (bdDiag (c.coh t)) 0 (m + 2) η β))
      else 0) := by
    intro η
    have h01 : ({0, 1} : Finset (Fin (m + 3))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset h01]
    · rw [Finset.sum_pair (show (0 : Fin (m + 3)) ≠ 1 by simp [Fin.ext_iff])]
      split_ifs <;> simp [sub_eq_add_neg]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      split_ifs with e
      · rcases flagFace_eq_cons_saturated_index c t hsat hlt e with rfl | rfl
        · exact absurd rfl hi.1
        · exact absurd rfl hi.2
      · rfl
  simp_rw [hinner, Finset.sum_sub_distrib]
  congr 1
  · -- i = 0 sum reindexed by r < s
    refine (Finset.sum_bij_ne_zero
      (fun (r : {r : c.F.X.Strata t // r < s}) _ _ => consFlag r.1 σ' r.2)
      (fun _ _ _ => Finset.mem_univ _)
      (fun r1 _ _ r2 _ _ heq => Subtype.ext (consFlag_injective σ' r1.2 r2.2 heq))
      (fun η _ hne => ?_)
      (fun r _ _ => ?_)).symm
    · split_ifs at hne with e
      · have hlt' : η 0 < s := by
          have h1 : η 1 = σ' 0 := by
            have := DFunLike.congr_fun e 0
            simpa [flagFace, Fin.succAbove_zero] using this
          rw [show s = σ' 0 from rfl, ← h1]
          exact η.strictMono (show (0 : Fin (m + 3)) < 1 by simp [Fin.lt_def])
        exact ⟨⟨η 0, hlt'⟩, Finset.mem_univ _, by
          intro h0
          have haux : ∀ (η' : BarFlag (c.F.X.Strata t) (m + 2)) (e' : flagFace η' 0 = σ'),
              η = η' →
              ((cofaceMap (bdDiag (c.coh t)) σ' η' (e' ▸ η'.monotone (Fin.zero_le _))
                (e' ▸ η'.monotone (Fin.le_last _))).f (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
                (castX (flagValue (bdDiag (c.coh t)) η') (flag_succ_eq 0 (m + 1))
                  (component (bdDiag (c.coh t)) 0 (m + 2) η' β)) ≠ 0 := by
            rintro _ _ rfl
            exact hne
          exact haux (consFlag (η 0) σ' hlt') (flagFace_consFlag_zero (η 0) σ' hlt')
            (consFlag_eq_of_flagFace_zero e) h0, (consFlag_eq_of_flagFace_zero e).symm⟩
      · exact absurd rfl hne
    · rw [dif_pos (flagFace_consFlag_zero r.1 σ' r.2)]
  · -- i = 1 sum reindexed by s < u < σ 0, and cofaceMap = eqToHom (by map_id)
    have hcm_eq : ∀ (u : c.F.X.Strata t) (h1 : s < u) (h2 : u < σ 0)
        (p1 : (consFlag s (consFlag u σ h2) h1) 0 ≤ σ' 0)
        (p2 : σ' (Fin.last (m + 1)) ≤
          (consFlag s (consFlag u σ h2) h1) (Fin.last (m + 2))),
        cofaceMap (bdDiag (c.coh t)) σ' (consFlag s (consFlag u σ h2) h1) p1 p2 =
          eqToHom (by unfold flagValue; simp [σ', consFlag_last]) := by
      intro u h1 h2 p1 p2
      unfold cofaceMap
      have he1 : (consFlag s (consFlag u σ h2) h1) (Fin.last (m + 2)) =
          σ' (Fin.last (m + 1)) := by
        simp [σ', consFlag_last]
      have hmap : ∀ (b1 b2 : c.F.X.Strata t) (hb : b1 = b2) (q1 : s ≤ b1) (q2 : s ≤ b2)
          (qr : b2 ≤ b1),
          (bdDiag (c.coh t)).map q1 q2 le_rfl qr =
            eqToHom (by subst hb; rfl) := by
        rintro b1 _ rfl q1 q2 _
        exact (bdDiag (c.coh t)).map_id q1
      exact hmap _ _ he1 _ _ p2
    refine (Finset.sum_bij_ne_zero
      (fun (u : {u : c.F.X.Strata t // s < u ∧ u < σ 0}) _ _ =>
        consFlag s (consFlag u.1 σ u.2.2) u.2.1)
      (fun _ _ _ => Finset.mem_univ _)
      (fun u1 _ _ u2 _ _ heq =>
        Subtype.ext (insertFlag_injective s σ u1.2.1 u1.2.2 u2.2.1 u2.2.2 heq))
      (fun η _ hne => ?_)
      (fun u _ _ => ?_)).symm
    · split_ifs at hne with e
      · obtain ⟨h1, h2, heq⟩ := eq_insertFlag_of_flagFace_one e
        refine ⟨⟨η 1, h1, h2⟩, Finset.mem_univ _, ?_, heq.symm⟩
        intro h0
        apply hne
        generalize hu : η 1 = u at h1 h2 heq h0
        subst heq
        rw [hcm_eq u h1 h2]
        exact h0
      · exact absurd rfl hne
    · rw [dif_pos (flagFace_consFlag_one s u.1 σ u.2.1 u.2.2)]
      rw [hcm_eq u.1 u.2.1 u.2.2]

end SaturatedStrata

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

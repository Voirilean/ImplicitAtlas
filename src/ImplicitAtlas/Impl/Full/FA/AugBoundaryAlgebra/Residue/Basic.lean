import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Residue

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

section Helpers

variable {R : Type} [CommRing R]

private theorem xIsoOfEq_hom_d {C : ComplexOf R} {a1 b1 a2 b2 : ℤ}
    (h1 : a1 = b1) (h2 : a2 = b2) (x : C.X a1) :
    C.d b1 b2 (((C.XIsoOfEq h1).hom) x) = ((C.XIsoOfEq h2).hom) (C.d a1 a2 x) := by
  subst h1; subst h2; simp

private theorem xIsoOfEq_hom_f {C D : ComplexOf R} (f : C ⟶ D) {a b : ℤ}
    (h : a = b) (x : C.X a) :
    (f.f b) (((C.XIsoOfEq h).hom) x) = ((D.XIsoOfEq h).hom) (f.f a x) := by
  subst h; simp

private theorem xIsoOfEq_hom_trans {C : ComplexOf R} {a b c : ℤ}
    (h1 : a = b) (h2 : b = c) (x : C.X a) :
    ((C.XIsoOfEq h2).hom) (((C.XIsoOfEq h1).hom) x) = ((C.XIsoOfEq (h1.trans h2)).hom) x := by
  subst h1; subst h2; simp

private theorem xIsoOfEq_hom_symm {C : ComplexOf R} {a b : ℤ}
    (h : a = b) (x : C.X a) :
    ((C.XIsoOfEq h.symm).hom) (((C.XIsoOfEq h).hom) x) = x := by
  subst h; simp

private theorem castX_xIsoOfEq_hom {C : ComplexOf R} {a b : ℤ}
    (h1 : b = a) (h2 : a = b) (x : C.X a) :
    castX C h1 (((C.XIsoOfEq h2).hom) x) = x := by
  subst h2; simp [castX]

private theorem map_f_d {C D : ComplexOf R} (f : C ⟶ D) (a b : ℤ) (x : C.X a) :
    D.d a b (f.f a x) = f.f b (C.d a b x) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

private theorem succAbove_castSucc_last {n : ℕ} (j : Fin (n + 1)) :
    j.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j)),
    Fin.succ_last]

private theorem neg_one_pow_mul_succ (p : ℕ) :
    (-1 : R) ^ p * (-1 : R) ^ (p + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, ← pow_add, show p + p = 2 * p by omega, pow_mul]
  simp

private theorem flagHStep_in {S : Type} [PartialOrder S] [Fintype S]
    (F : Diagram R S) (p : ℕ) {a b : ℤ} (e : a = b)
    (σ : BarFlag S (p + 1)) (x : (flagValue F σ).X a) :
    flagHStep F p e (flagIn F (p + 1) a σ x) =
      ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) •
        flagIn F p b (flagFace σ i)
          (((flagFaceMap F σ i).f a ≫ ((flagValue F (flagFace σ i)).XIsoOfEq e).hom) x) := by
  subst e
  simp [flagHStep, flagHorizontal_in]

private theorem flagIn_eq_of_eq {S : Type} [PartialOrder S] [Fintype S]
    (F : Diagram R S) (p : ℕ) (n : ℤ) {τ τ' : BarFlag S p} (hτ : τ = τ')
    (x : (flagValue F τ).X n) (x' : (flagValue F τ').X n) (hx : HEq x x') :
    flagIn F p n τ x = flagIn F p n τ' x' := by
  subst hτ; cases hx; rfl

private theorem flagIn_map_congr {S : Type} [PartialOrder S] [Fintype S]
    (F : Diagram R S) (p : ℕ) (a : ℤ)
    {τ τ' : BarFlag S p} (hτ : τ = τ') {u v : S} (h0 : u ≤ v)
    (l : u ≤ τ 0) (r : τ (Fin.last p) ≤ v) (l' : u ≤ τ' 0) (r' : τ' (Fin.last p) ≤ v)
    (x : (F.obj u v h0).X a) :
    flagIn F p a τ ((F.map h0 (τ.monotone (Fin.zero_le _)) l r).f a x) =
      flagIn F p a τ' ((F.map h0 (τ'.monotone (Fin.zero_le _)) l' r').f a x) := by
  subst hτ; rfl

private theorem flagIn_restrict_iso_map_congr {V T : Type} [PartialOrder V] [Fintype V]
    [PartialOrder T] [Fintype T]
    (F : Diagram R V) (e : T ↪o V) (p : ℕ) {a b : ℤ} (eqab : a = b)
    {τ τ' : BarFlag T p} (hτ : τ = τ') {u v : V} (h0 : u ≤ v)
    (l : u ≤ e (τ 0)) (r : e (τ (Fin.last p)) ≤ v)
    (l' : u ≤ e (τ' 0)) (r' : e (τ' (Fin.last p)) ≤ v)
    (x : (F.obj u v h0).X a) :
    flagIn (restrictDiagram F e) p b τ
      (((F.map h0 (e.monotone (τ.monotone (Fin.zero_le _))) l r).f a ≫
        ((flagValue (restrictDiagram F e) τ).XIsoOfEq eqab).hom) x) =
    flagIn (restrictDiagram F e) p b τ'
      (((F.map h0 (e.monotone (τ'.monotone (Fin.zero_le _))) l' r').f a ≫
        ((flagValue (restrictDiagram F e) τ').XIsoOfEq eqab).hom) x) := by
  subst hτ; subst eqab; rfl

private theorem flagSum_linearMap_ext {T : Type} [PartialOrder T] [Fintype T]
    (G : Diagram R T) (q : ℤ) {M : Type} [AddCommGroup M] [Module R M]
    (f g : flagSum G q →ₗ[R] M)
    (h : ∀ (p : ℕ) (σ : BarFlag T p) (x : (flagValue G σ).X (q + (p : ℤ))),
      f (flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x)) =
      g (flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x))) :
    f = g :=
  DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
    LinearMap.ext fun x => h p σ x

private theorem toModule_lof_dec {ι : Type} (d₁ d₂ : DecidableEq ι) {M : ι → Type}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {N : Type} [AddCommMonoid N] [Module R N]
    (φ : ∀ i, M i →ₗ[R] N) (i : ι) (x : M i) :
    ((let _ : DecidableEq ι := d₁; DirectSum.toModule R ι N φ) : (⨁ j, M j) →ₗ[R] N)
      (((let _ : DecidableEq ι := d₂; DirectSum.lof R ι M i) : M i →ₗ[R] (⨁ j, M j)) x) =
      φ i x := by
  cases Subsingleton.elim d₁ d₂
  letI : DecidableEq ι := d₁
  exact DirectSum.toModule_lof R i x

private theorem inclSum_in {V T : Type} [PartialOrder V] [Fintype V] [PartialOrder T] [Fintype T]
    (F : Diagram R V) (e : T ↪o V) (q : ℤ) (p : ℕ) (σ : BarFlag T p)
    (x : (flagValue (restrictDiagram F e) σ).X (q + (p : ℤ))) :
    inclSum F e q (flagSumIn (restrictDiagram F e) p q
        (flagIn (restrictDiagram F e) p (q + (p : ℤ)) σ x)) =
      flagSumIn F p q (flagIn F p (q + (p : ℤ)) (σ.trans e) x) := by
  simp only [inclSum, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

private theorem inclSum_flagD {V T : Type} [PartialOrder V] [Fintype V] [PartialOrder T] [Fintype T]
    (F : Diagram R V) (e : T ↪o V) (q : ℤ) (x : flagSum (restrictDiagram F e) q) :
    flagD F q (inclSum F e q x) = inclSum F e (q + 1) (flagD (restrictDiagram F e) q x) := by
  have key : (flagD F q).comp (inclSum F e q) =
      (inclSum F e (q + 1)).comp (flagD (restrictDiagram F e) q) := by
    refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
      LinearMap.ext fun y => ?_
    show flagD F q (inclSum F e q (flagSumIn _ p q (flagIn _ p _ σ y))) =
      inclSum F e (q + 1) (flagD _ q (flagSumIn _ p q (flagIn _ p _ σ y)))
    cases p with
    | zero =>
      rw [inclSum_in, flagD_zero_in, flagD_zero_in, flagInternal_in, flagInternal_in, inclSum_in]
      rfl
    | succ p =>
      rw [inclSum_in, flagD_succ_in, flagD_succ_in, map_add, map_smul,
        flagInternal_in, flagInternal_in, inclSum_in,
        flagHStep_in F p (flag_succ_eq q p), flagHStep_in (restrictDiagram F e) p (flag_succ_eq q p),
        map_sum, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, inclSum_in]
      rfl
  exact LinearMap.congr_fun key x

end Helpers

/-! ## Part 1: ResidueStatement -/

section ResidueProof

variable {R : Type} [CommRing R] {V : Type} [PartialOrder V] [Fintype V]
  (F : Diagram R V) (P : V → Prop) (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a)

private def liftP {p : ℕ} (σ : BarFlag V p) (h : P (σ (Fin.last p))) :
    BarFlag {a // P a} p :=
  OrderEmbedding.ofStrictMono
    (fun i => (⟨σ i, hP (σ.monotone (Fin.le_last i)) h⟩ : {a // P a}))
    (fun _ _ hij => σ.strictMono hij)

private def liftFr {p : ℕ} (σ : BarFlag V (p + 1))
    (h : ¬ P (σ (Fin.last (p + 1))) ∧ P (σ (Fin.last p).castSucc)) :
    BarFlag {a // Frontier P a} p :=
  OrderEmbedding.ofStrictMono
    (fun i => (⟨σ i.castSucc,
      hP (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))) h.2,
      σ (Fin.last (p + 1)), h.1,
      σ.strictMono (Fin.castSucc_lt_last i)⟩ : {a // Frontier P a}))
    (fun _ _ hij => σ.strictMono (Fin.castSucc_lt_castSucc_iff.2 hij))

private theorem resInr_in (q : ℤ) (p : ℕ) (σ : BarFlag V p)
    (x : (flagValue F σ).X (q + (p : ℤ))) :
    resInr F P hP q (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ x)) =
      if h : P (σ (Fin.last p)) then
        flagSumIn (restrictDiagram F (inP P)) p q
          (flagIn (restrictDiagram F (inP P)) p (q + (p : ℤ)) (liftP P hP σ h) x)
      else 0 := by
  simp only [resInr, flagSumIn, flagIn, DirectSum.toModule_lof]
  split_ifs with h
  · simp only [liftP, flagSumIn, flagIn, LinearMap.comp_apply]
    rfl
  · simp

private theorem resInl_in_zero (q : ℤ) (σ : BarFlag V 0)
    (x : (flagValue F σ).X (q + ((0 : ℕ) : ℤ))) :
    resInl F P hP q (flagSumIn F 0 q (flagIn F 0 (q + ((0 : ℕ) : ℤ)) σ x)) = 0 := by
  simp only [resInl, flagSumIn, flagIn, DirectSum.toModule_lof]
  rfl

private theorem resInl_in_succ (q : ℤ) (p : ℕ) (σ : BarFlag V (p + 1))
    (x : (flagValue F σ).X (q + ((p + 1 : ℕ) : ℤ))) :
    resInl F P hP q (flagSumIn F (p + 1) q (flagIn F (p + 1) (q + ((p + 1 : ℕ) : ℤ)) σ x)) =
      if h : ¬ P (σ (Fin.last (p + 1))) ∧ P (σ (Fin.last p).castSucc) then
        ((-1 : R) ^ (p + 1)) •
          flagSumIn (restrictDiagram F (inFrontier P)) p (q + 1)
            (flagIn (restrictDiagram F (inFrontier P)) p (q + 1 + (p : ℤ)) (liftFr P hP σ h)
              (((F.map (σ.monotone (Fin.zero_le (Fin.last (p + 1))))
                  (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last p))))
                  (σ.monotone (Fin.zero_le (Fin.castSucc 0)))
                  (σ.monotone (Fin.le_last (Fin.last p).castSucc))).f
                    (q + ((p + 1 : ℕ) : ℤ)) ≫
                ((F.obj _ _ _).XIsoOfEq (flag_succ_eq q p)).hom) x))
      else 0 := by
  simp only [resInl, flagSumIn, flagIn, DirectSum.toModule_lof]
  split_ifs with h
  · simp only [liftFr, flagSumIn, flagIn, LinearMap.smul_apply, LinearMap.comp_apply]
    rfl
  · simp

private theorem resInr_inclSum_in (q : ℤ) (p : ℕ) (σ : BarFlag {a // P a} p)
    (y : (flagValue (restrictDiagram F (inP P)) σ).X (q + (p : ℤ))) :
    resInr F P hP q (inclSum F (inP P) q
        (flagSumIn (restrictDiagram F (inP P)) p q
          (flagIn (restrictDiagram F (inP P)) p (q + (p : ℤ)) σ y))) =
      flagSumIn (restrictDiagram F (inP P)) p q
        (flagIn (restrictDiagram F (inP P)) p (q + (p : ℤ)) σ y) := by
  rw [inclSum_in, resInr_in]
  have hlast : P ((σ.trans (inP P)) (Fin.last p)) := (σ (Fin.last p)).2
  rw [dif_pos hlast]
  have hlift : liftP P hP (σ.trans (inP P)) hlast = σ :=
    DFunLike.ext _ _ fun i => Subtype.ext rfl
  congr 1

private theorem resInr_inclSum (q : ℤ) (m : flagSum (restrictDiagram F (inP P)) q) :
    resInr F P hP q (inclSum F (inP P) q m) = m := by
  have key : (resInr F P hP q).comp (inclSum F (inP P) q) = LinearMap.id :=
    flagSum_linearMap_ext (restrictDiagram F (inP P)) q _ _ fun p σ y =>
      resInr_inclSum_in F P hP q p σ y
  exact LinearMap.congr_fun key m

set_option maxHeartbeats 400000 in
private theorem resInl_flagD_in_succ_succ (q : ℤ) (k : ℕ) (σ : BarFlag V (k + 1 + 1))
    (x : (flagValue F σ).X (q + ((k + 1 + 1 : ℕ) : ℤ))) :
    resInl F P hP (q + 1) (flagD F q (flagSumIn F (k + 1 + 1) q (flagIn F (k + 1 + 1) _ σ x))) =
      -(flagD (restrictDiagram F (inFrontier P)) (q + 1)
        (resInl F P hP q (flagSumIn F (k + 1 + 1) q (flagIn F (k + 1 + 1) _ σ x)))) := by
  rw [flagD_succ_in, map_add, map_smul, flagInternal_in,
    flagHStep_in F (k + 1) (flag_succ_eq q (k + 1)), map_sum, map_sum,
    resInl_in_succ, resInl_in_succ]
  have hcompL : ∀ (i : Fin (k + 1 + 2))
      (hi : ¬ P ((flagFace σ i) (Fin.last (k + 1))) ∧ P ((flagFace σ i) (Fin.last k).castSucc)),
      (((F.map ((flagFace σ i).monotone (Fin.zero_le (Fin.last (k + 1))))
          ((flagFace σ i).monotone
            (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last k))))
          ((flagFace σ i).monotone (Fin.zero_le (Fin.castSucc 0)))
          ((flagFace σ i).monotone (Fin.le_last (Fin.last k).castSucc))).f
            (q + 1 + ((k + 1 : ℕ) : ℤ)) ≫
        ((F.obj _ _ _).XIsoOfEq (flag_succ_eq (q + 1) k)).hom)
        (((flagFaceMap F σ i).f (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
          ((flagValue F (flagFace σ i)).XIsoOfEq (flag_succ_eq q (k + 1))).hom) x)) =
      (((F.map (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
          ((inFrontier P).monotone ((liftFr P hP (flagFace σ i) hi).monotone (Fin.zero_le _)))
          (σ.monotone (Fin.zero_le _))
          (σ.monotone (Fin.le_last _))).f (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
        ((flagValue (restrictDiagram F (inFrontier P))
          (liftFr P hP (flagFace σ i) hi)).XIsoOfEq
          ((flag_succ_eq q (k + 1)).trans (flag_succ_eq (q + 1) k))).hom) x) := by
    intro i hi
    simp only [ModuleCat.comp_apply]
    dsimp only [flagValue, restrictDiagram, inFrontier, liftFr, OrderEmbedding.coe_ofStrictMono]
    rw [xIsoOfEq_hom_f _ (flag_succ_eq q (k + 1)),
      xIsoOfEq_hom_trans (flag_succ_eq q (k + 1)) (flag_succ_eq (q + 1) k)]
    congr 1
    have hm := F.map_comp
      (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
      ((flagFace σ i).monotone (Fin.zero_le (Fin.last (k + 1))))
      ((inFrontier P).monotone ((liftFr P hP (flagFace σ i) hi).monotone (Fin.zero_le (Fin.last k))))
      (σ.monotone (Fin.zero_le (i.succAbove 0)))
      (σ.monotone (Fin.le_last (i.succAbove (Fin.last (k + 1)))))
      ((flagFace σ i).monotone (Fin.zero_le (Fin.castSucc 0)))
      ((flagFace σ i).monotone (Fin.le_last (Fin.last k).castSucc))
    exact congrArg (fun m => (m.f (q + ((k + 1 + 1 : ℕ) : ℤ))) x) hm
  by_cases hlast : P (σ (Fin.last (k + 1 + 1)))
  · -- Case 1: 0 vertices outside P
    have hno : ¬ (¬ P (σ (Fin.last (k + 1 + 1))) ∧ P (σ (Fin.last (k + 1)).castSucc)) :=
      fun hc => hc.1 hlast
    rw [dif_neg hno, dif_neg hno, smul_zero, add_zero, LinearMap.map_zero, neg_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, map_smul, resInl_in_succ]
    have hiP : P ((flagFace σ i) (Fin.last (k + 1))) :=
      hP (σ.monotone (Fin.le_last _)) hlast
    rw [dif_neg (fun hc => hc.1 hiP), smul_zero]
  · by_cases hprev : P (σ (Fin.last (k + 1)).castSucc)
    · -- Case 2: exactly 1 vertex outside P
      have hyes : ¬ P (σ (Fin.last (k + 1 + 1))) ∧ P (σ (Fin.last (k + 1)).castSucc) :=
        ⟨hlast, hprev⟩
      rw [dif_pos hyes, dif_pos hyes, map_smul, flagD_succ_in, smul_add, neg_add, flagInternal_in]
      have hvert :
          ((-1 : R) ^ (k + 1 + 1)) •
            ((-1 : R) ^ (k + 1 + 1)) •
              flagSumIn (restrictDiagram F (inFrontier P)) (k + 1) (q + 1 + 1)
                (flagIn (restrictDiagram F (inFrontier P)) (k + 1) (q + 1 + 1 + ((k + 1 : ℕ) : ℤ))
                  (liftFr P hP σ hyes)
                  (((F.map (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
                      (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last (k + 1)))))
                      (σ.monotone (Fin.zero_le (Fin.castSucc 0)))
                      (σ.monotone (Fin.le_last (Fin.last (k + 1)).castSucc))).f
                        (q + 1 + ((k + 1 + 1 : ℕ) : ℤ)) ≫
                    ((F.obj _ _ _).XIsoOfEq (flag_succ_eq (q + 1) (k + 1))).hom)
                    ((flagValue F σ).d (q + ((k + 1 + 1 : ℕ) : ℤ))
                      (q + 1 + ((k + 1 + 1 : ℕ) : ℤ)) x))) =
          -((-1 : R) ^ (k + 1 + 1) •
              ((-1 : R) ^ (k + 1) •
                flagSumIn (restrictDiagram F (inFrontier P)) (k + 1) (q + 1 + 1)
                  (flagIn (restrictDiagram F (inFrontier P)) (k + 1) (q + 1 + 1 + ((k + 1 : ℕ) : ℤ))
                    (liftFr P hP σ hyes)
                    ((flagValue (restrictDiagram F (inFrontier P)) (liftFr P hP σ hyes)).d
                      (q + 1 + ((k + 1 : ℕ) : ℤ)) (q + 1 + 1 + ((k + 1 : ℕ) : ℤ))
                      (((F.map (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
                          (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last (k + 1)))))
                          (σ.monotone (Fin.zero_le (Fin.castSucc 0)))
                          (σ.monotone (Fin.le_last (Fin.last (k + 1)).castSucc))).f
                            (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
                        ((F.obj _ _ _).XIsoOfEq (flag_succ_eq q (k + 1))).hom) x))))) := by
        rw [smul_smul, smul_smul, ← neg_smul]
        have hsign : (-1 : R) ^ (k + 1 + 1) * (-1 : R) ^ (k + 1 + 1) =
            -((-1 : R) ^ (k + 1 + 1) * (-1 : R) ^ (k + 1)) := by ring
        rw [hsign]
        congr 3
        simp only [ModuleCat.comp_apply]
        dsimp only [flagValue, restrictDiagram, inFrontier, frontierInP, inP,
          RelEmbedding.trans_apply, OrderEmbedding.subtype, RelEmbedding.coe_mk,
          Function.Embedding.coeFn_mk, Function.Embedding.subtype, liftFr,
          OrderEmbedding.coe_ofStrictMono]
        rw [xIsoOfEq_hom_d (flag_succ_eq q (k + 1)) (flag_succ_eq (q + 1) (k + 1)), map_f_d]
      rw [hvert]
      congr 1
      rw [Fin.sum_univ_castSucc]
      have hlast_zero :
          resInl F P hP (q + 1)
            (flagSumIn F (k + 1) (q + 1)
              (((-1 : R) ^ (Fin.last (k + 1 + 1)).val) •
                flagIn F (k + 1) (q + 1 + ((k + 1 : ℕ) : ℤ))
                  (flagFace σ (Fin.last (k + 1 + 1)))
                  (((flagFaceMap F σ (Fin.last (k + 1 + 1))).f (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
                    ((flagValue F (flagFace σ (Fin.last (k + 1 + 1)))).XIsoOfEq
                      (flag_succ_eq q (k + 1))).hom) x))) = 0 := by
        rw [map_smul, map_smul, resInl_in_succ]
        have hfaceP : P ((flagFace σ (Fin.last (k + 1 + 1))) (Fin.last (k + 1))) := by
          simpa [flagFace, Fin.succAbove_last] using hprev
        rw [dif_neg (fun hc => hc.1 hfaceP), smul_zero]
      rw [hlast_zero, add_zero, flagHStep_in _ k (flag_succ_eq (q + 1) k),
        map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, resInl_in_succ]
      have hj_cond : ¬ P ((flagFace σ j.castSucc) (Fin.last (k + 1))) ∧
          P ((flagFace σ j.castSucc) (Fin.last k).castSucc) := by
        refine ⟨?_, ?_⟩
        · simpa [flagFace, succAbove_castSucc_last j] using hlast
        · have hle : j.castSucc.succAbove (Fin.last k).castSucc ≤
              (Fin.last (k + 1)).castSucc := by
            rw [Fin.le_def]
            simp only [Fin.succAbove, Fin.lt_def]
            split_ifs <;> simp
          exact hP (σ.monotone hle) hprev
      rw [dif_pos hj_cond, map_smul, smul_smul, smul_smul, ← neg_smul]
      have hsign : (-1 : R) ^ j.castSucc.val * (-1 : R) ^ (k + 1) =
          -((-1 : R) ^ (k + 1 + 1) * (-1 : R) ^ j.val) := by
        change (-1 : R) ^ j.val * (-1 : R) ^ (k + 1) = -((-1 : R) ^ (k + 1 + 1) * (-1 : R) ^ j.val)
        ring
      rw [hsign]
      congr 2
      have hflag : liftFr P hP (flagFace σ j.castSucc) hj_cond =
          flagFace (liftFr P hP σ hyes) j := by
        refine DFunLike.ext _ _ fun r => Subtype.ext ?_
        show σ (j.castSucc.succAbove r.castSucc) = σ ((j.succAbove r).castSucc)
        exact congrArg σ Fin.castSucc_succAbove_castSucc
      have hcompR :
          ((flagFaceMap (restrictDiagram F (inFrontier P)) (liftFr P hP σ hyes) j).f
              (q + 1 + ((k + 1 : ℕ) : ℤ)) ≫
            ((flagValue (restrictDiagram F (inFrontier P))
              (flagFace (liftFr P hP σ hyes) j)).XIsoOfEq (flag_succ_eq (q + 1) k)).hom)
            (((F.map (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
                (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last (k + 1)))))
                (σ.monotone (Fin.zero_le (Fin.castSucc 0)))
                (σ.monotone (Fin.le_last (Fin.last (k + 1)).castSucc))).f
                  (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
              ((F.obj _ _ _).XIsoOfEq (flag_succ_eq q (k + 1))).hom) x) =
          (((F.map (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
              ((inFrontier P).monotone ((flagFace (liftFr P hP σ hyes) j).monotone (Fin.zero_le _)))
              (σ.monotone (Fin.zero_le _))
              (σ.monotone (Fin.le_last _))).f (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
            ((flagValue (restrictDiagram F (inFrontier P))
              (flagFace (liftFr P hP σ hyes) j)).XIsoOfEq
              ((flag_succ_eq q (k + 1)).trans (flag_succ_eq (q + 1) k))).hom) x) := by
        simp only [ModuleCat.comp_apply]
        dsimp only [flagValue, restrictDiagram, inFrontier, frontierInP, inP,
          RelEmbedding.trans_apply, OrderEmbedding.subtype, RelEmbedding.coe_mk,
          Function.Embedding.coeFn_mk, Function.Embedding.subtype, liftFr, flagFaceMap,
          OrderEmbedding.coe_ofStrictMono]
        rw [xIsoOfEq_hom_f _ (flag_succ_eq q (k + 1)),
          xIsoOfEq_hom_trans (flag_succ_eq q (k + 1)) (flag_succ_eq (q + 1) k)]
        congr 1
        have hm := F.map_comp
          (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
          ((inFrontier P).monotone ((liftFr P hP σ hyes).monotone (Fin.zero_le (Fin.last (k + 1)))))
          ((inFrontier P).monotone ((flagFace (liftFr P hP σ hyes) j).monotone (Fin.zero_le (Fin.last k))))
          (σ.monotone (Fin.zero_le (Fin.castSucc 0)))
          (σ.monotone (Fin.le_last (Fin.last (k + 1)).castSucc))
          ((inFrontier P).monotone ((liftFr P hP σ hyes).monotone (Fin.zero_le (j.succAbove 0))))
          ((inFrontier P).monotone ((liftFr P hP σ hyes).monotone (Fin.le_last (j.succAbove (Fin.last k)))))
        exact congrArg (fun m => (m.f (q + ((k + 1 + 1 : ℕ) : ℤ))) x) hm
      rw [hcompL j.castSucc hj_cond, hcompR]
      exact flagIn_restrict_iso_map_congr F (inFrontier P) k
        ((flag_succ_eq q (k + 1)).trans (flag_succ_eq (q + 1) k)) hflag
        (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
        (σ.monotone (Fin.zero_le _)) (σ.monotone (Fin.le_last _))
        (σ.monotone (Fin.zero_le _)) (σ.monotone (Fin.le_last _)) x
    · -- Case 3 & 4: at least 2 vertices outside P
      have hno : ¬ (¬ P (σ (Fin.last (k + 1 + 1))) ∧ P (σ (Fin.last (k + 1)).castSucc)) :=
        fun hc => hprev hc.2
      rw [dif_neg hno, dif_neg hno, smul_zero, add_zero, LinearMap.map_zero, neg_zero]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hinit :
          ∑ j : Fin (k + 1),
            resInl F P hP (q + 1)
              (flagSumIn F (k + 1) (q + 1)
                (((-1 : R) ^ j.castSucc.castSucc.val) •
                  flagIn F (k + 1) (q + 1 + ((k + 1 : ℕ) : ℤ))
                    (flagFace σ j.castSucc.castSucc)
                    (((flagFaceMap F σ j.castSucc.castSucc).f (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
                      ((flagValue F (flagFace σ j.castSucc.castSucc)).XIsoOfEq
                        (flag_succ_eq q (k + 1))).hom) x))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, map_smul, resInl_in_succ]
        have hnotP : ¬ P ((flagFace σ j.castSucc.castSucc) (Fin.last k).castSucc) := by
          have hge : (Fin.last (k + 1)).castSucc ≤
              j.castSucc.castSucc.succAbove (Fin.last k).castSucc := by
            rw [Fin.le_def]
            have hsucc : j.castSucc.castSucc.succAbove (Fin.last k).castSucc =
                (Fin.last k).castSucc.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)
            rw [hsucc]; simp
          exact fun hc => hprev (hP (σ.monotone hge) hc)
        rw [dif_neg (fun hc => hnotP hc.2), smul_zero]
      rw [hinit, zero_add]
      by_cases hprev2 : P (σ (Fin.last k).castSucc.castSucc)
      · -- Case 3: exactly 2 vertices outside P -> cancel
        rw [map_smul, map_smul, map_smul, map_smul, resInl_in_succ, resInl_in_succ]
        have hc1 : ¬ P ((flagFace σ (Fin.last (k + 1)).castSucc) (Fin.last (k + 1))) ∧
            P ((flagFace σ (Fin.last (k + 1)).castSucc) (Fin.last k).castSucc) := by
          refine ⟨?_, ?_⟩
          · change ¬ P (σ ((Fin.last (k + 1)).castSucc.succAbove (Fin.last (k + 1))))
            rw [succAbove_castSucc_last (Fin.last (k + 1))]
            exact hlast
          · change P (σ ((Fin.last (k + 1)).castSucc.succAbove (Fin.last k).castSucc))
            have heq : (Fin.last (k + 1)).castSucc.succAbove (Fin.last k).castSucc =
                (Fin.last k).castSucc.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)
            rw [heq]
            exact hprev2
        have hc2 : ¬ P ((flagFace σ (Fin.last (k + 1 + 1))) (Fin.last (k + 1))) ∧
            P ((flagFace σ (Fin.last (k + 1 + 1))) (Fin.last k).castSucc) := by
          refine ⟨?_, ?_⟩
          · simpa [flagFace, Fin.succAbove_last] using hprev
          · simpa [flagFace, Fin.succAbove_last] using hprev2
        rw [dif_pos hc1, dif_pos hc2, smul_smul, smul_smul]
        have hflag : liftFr P hP (flagFace σ (Fin.last (k + 1)).castSucc) hc1 =
            liftFr P hP (flagFace σ (Fin.last (k + 1 + 1))) hc2 := by
          refine DFunLike.ext _ _ fun r => Subtype.ext ?_
          show σ ((Fin.last (k + 1)).castSucc.succAbove r.castSucc) =
            σ ((Fin.last (k + 1 + 1)).succAbove r.castSucc)
          have h1 : (Fin.last (k + 1)).castSucc.succAbove r.castSucc = r.castSucc.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)
          rw [h1, Fin.succAbove_last]
        have heq_vec :
            flagIn (restrictDiagram F (inFrontier P)) k (q + 1 + 1 + (k : ℤ))
              (liftFr P hP (flagFace σ (Fin.last (k + 1)).castSucc) hc1)
              (((F.map ((flagFace σ (Fin.last (k + 1)).castSucc).monotone
                  (Fin.zero_le (Fin.last (k + 1))))
                  ((flagFace σ (Fin.last (k + 1)).castSucc).monotone
                    (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last k))))
                  ((flagFace σ (Fin.last (k + 1)).castSucc).monotone
                    (Fin.zero_le (Fin.castSucc 0)))
                  ((flagFace σ (Fin.last (k + 1)).castSucc).monotone
                    (Fin.le_last (Fin.last k).castSucc))).f
                    (q + 1 + ((k + 1 : ℕ) : ℤ)) ≫
                ((F.obj _ _ _).XIsoOfEq (flag_succ_eq (q + 1) k)).hom)
                (((flagFaceMap F σ (Fin.last (k + 1)).castSucc).f (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
                  ((flagValue F (flagFace σ (Fin.last (k + 1)).castSucc)).XIsoOfEq
                    (flag_succ_eq q (k + 1))).hom) x)) =
            flagIn (restrictDiagram F (inFrontier P)) k (q + 1 + 1 + (k : ℤ))
              (liftFr P hP (flagFace σ (Fin.last (k + 1 + 1))) hc2)
              (((F.map ((flagFace σ (Fin.last (k + 1 + 1))).monotone
                  (Fin.zero_le (Fin.last (k + 1))))
                  ((flagFace σ (Fin.last (k + 1 + 1))).monotone
                    (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last k))))
                  ((flagFace σ (Fin.last (k + 1 + 1))).monotone
                    (Fin.zero_le (Fin.castSucc 0)))
                  ((flagFace σ (Fin.last (k + 1 + 1))).monotone
                    (Fin.le_last (Fin.last k).castSucc))).f
                    (q + 1 + ((k + 1 : ℕ) : ℤ)) ≫
                ((F.obj _ _ _).XIsoOfEq (flag_succ_eq (q + 1) k)).hom)
                (((flagFaceMap F σ (Fin.last (k + 1 + 1))).f (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
                  ((flagValue F (flagFace σ (Fin.last (k + 1 + 1)))).XIsoOfEq
                    (flag_succ_eq q (k + 1))).hom) x)) := by
          rw [hcompL _ hc1, hcompL _ hc2]
          exact flagIn_restrict_iso_map_congr F (inFrontier P) k
            ((flag_succ_eq q (k + 1)).trans (flag_succ_eq (q + 1) k)) hflag
            (σ.monotone (Fin.zero_le (Fin.last (k + 1 + 1))))
            (σ.monotone (Fin.zero_le _)) (σ.monotone (Fin.le_last _))
            (σ.monotone (Fin.zero_le _)) (σ.monotone (Fin.le_last _)) x
        rw [heq_vec, ← add_smul]
        have hcancel :
            (-1 : R) ^ (Fin.last (k + 1)).castSucc.val * (-1 : R) ^ (k + 1) +
              (-1 : R) ^ (Fin.last (k + 1 + 1)).val * (-1 : R) ^ (k + 1) = 0 := by
          change (-1 : R) ^ (Fin.last (k + 1)).val * (-1 : R) ^ (k + 1) +
            (-1 : R) ^ (Fin.last (k + 1 + 1)).val * (-1 : R) ^ (k + 1) = 0
          simp only [Fin.val_last]; ring
        rw [hcancel, zero_smul]
      · -- Case 4: >= 3 vertices outside P -> vanish
        rw [map_smul, map_smul, map_smul, map_smul, resInl_in_succ, resInl_in_succ]
        have hn1 : ¬ P ((flagFace σ (Fin.last (k + 1)).castSucc) (Fin.last k).castSucc) := by
          have heq : (Fin.last (k + 1)).castSucc.succAbove (Fin.last k).castSucc =
              (Fin.last k).castSucc.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)
          simpa [flagFace, heq] using hprev2
        have hn2 : ¬ P ((flagFace σ (Fin.last (k + 1 + 1))) (Fin.last k).castSucc) := by
          simpa [flagFace, Fin.succAbove_last] using hprev2
        rw [dif_neg (fun hc => hn1 hc.2), dif_neg (fun hc => hn2 hc.2),
          smul_zero, smul_zero, add_zero]

private theorem resInl_flagD_eq (q : ℤ) (z : flagSum F q) :
    resInl F P hP (q + 1) (flagD F q z) =
      -(flagD (restrictDiagram F (inFrontier P)) (q + 1) (resInl F P hP q z)) := by
  have key : (resInl F P hP (q + 1)).comp (flagD F q) =
      -(flagD (restrictDiagram F (inFrontier P)) (q + 1)).comp (resInl F P hP q) := by
    refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
      LinearMap.ext fun x => ?_
    show resInl F P hP (q + 1) (flagD F q (flagSumIn F p q (flagIn F p _ σ x))) =
      -(flagD (restrictDiagram F (inFrontier P)) (q + 1)
        (resInl F P hP q (flagSumIn F p q (flagIn F p _ σ x))))
    cases p with
    | zero =>
      rw [flagD_zero_in, flagInternal_in, resInl_in_zero, resInl_in_zero,
        LinearMap.map_zero, neg_zero]
    | succ p =>
      cases p with
      | zero =>
        rw [flagD_succ_in, map_add, map_smul, flagHStep_in F 0 (flag_succ_eq q 0),
          map_sum, map_sum, Finset.sum_eq_zero (fun i _ => by
            rw [map_smul, map_smul, resInl_in_zero, smul_zero]), zero_add,
          flagInternal_in, resInl_in_succ, resInl_in_succ]
        split_ifs with h
        · rw [map_smul, flagD_zero_in, flagInternal_in, smul_smul, ← neg_smul]
          have hsign : (-1 : R) ^ (0 + 1) * (-1 : R) ^ (0 + 1) = -((-1 : R) ^ (0 + 1)) := by ring
          rw [hsign]
          congr 3
          simp only [ModuleCat.comp_apply]
          dsimp only [flagValue, restrictDiagram, inFrontier, frontierInP, inP,
            RelEmbedding.trans_apply, OrderEmbedding.subtype, RelEmbedding.coe_mk,
            Function.Embedding.coeFn_mk, Function.Embedding.subtype, liftFr,
            OrderEmbedding.coe_ofStrictMono]
          rw [xIsoOfEq_hom_d (flag_succ_eq q 0) (flag_succ_eq (q + 1) 0), map_f_d]
        · simp
      | succ k =>
        exact resInl_flagD_in_succ_succ F P hP q k σ x
  exact LinearMap.congr_fun key z

private theorem resInr_flagD_in_succ (q : ℤ) (k : ℕ) (σ : BarFlag V (k + 1))
    (x : (flagValue F σ).X (q + ((k + 1 : ℕ) : ℤ))) :
    resInr F P hP (q + 1) (flagD F q (flagSumIn F (k + 1) q (flagIn F (k + 1) _ σ x))) =
      inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)
        (resInl F P hP q (flagSumIn F (k + 1) q (flagIn F (k + 1) _ σ x))) +
      flagD (restrictDiagram F (inP P)) q
        (resInr F P hP q (flagSumIn F (k + 1) q (flagIn F (k + 1) _ σ x))) := by
  rw [flagD_succ_in, map_add, map_smul, flagInternal_in,
    flagHStep_in F k (flag_succ_eq q k), map_sum, map_sum,
    resInr_in, resInl_in_succ, resInr_in]
  by_cases hlast : P (σ (Fin.last (k + 1)))
  · -- Case 1: 0 vertices outside P
    have hno : ¬ (¬ P (σ (Fin.last (k + 1))) ∧ P (σ (Fin.last k).castSucc)) :=
      fun hc => hc.1 hlast
    rw [dif_pos hlast, dif_neg hno, dif_pos hlast, LinearMap.map_zero, zero_add,
      flagD_succ_in, flagInternal_in, flagHStep_in _ k (flag_succ_eq q k), map_sum]
    refine congrArg (· + _) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, resInr_in]
    have hiP : P ((flagFace σ i) (Fin.last k)) := hP (σ.monotone (Fin.le_last _)) hlast
    rw [dif_pos hiP, map_smul]
    congr 2
  · by_cases hprev : P (σ (Fin.last k).castSucc)
    · -- Case 2: exactly 1 vertex outside P
      have hyes : ¬ P (σ (Fin.last (k + 1))) ∧ P (σ (Fin.last k).castSucc) := ⟨hlast, hprev⟩
      rw [dif_neg hlast, dif_pos hyes, dif_neg hlast, smul_zero, LinearMap.map_zero]
      simp only [add_zero]
      rw [map_smul, Fin.sum_univ_castSucc]
      have hincl :
          inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)
            (flagSumIn (restrictDiagram F (inFrontier P)) k (q + 1)
              (flagIn (restrictDiagram F (inFrontier P)) k (q + 1 + (k : ℤ)) (liftFr P hP σ hyes)
                (((F.map (σ.monotone (Fin.zero_le (Fin.last (k + 1))))
                    (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last k))))
                    (σ.monotone (Fin.zero_le (Fin.castSucc 0)))
                    (σ.monotone (Fin.le_last (Fin.last k).castSucc))).f
                      (q + ((k + 1 : ℕ) : ℤ)) ≫
                  ((F.obj _ _ _).XIsoOfEq (flag_succ_eq q k)).hom) x))) =
          flagSumIn (restrictDiagram F (inP P)) k (q + 1)
            (flagIn (restrictDiagram F (inP P)) k (q + 1 + (k : ℤ))
              ((liftFr P hP σ hyes).trans (frontierInP P))
              (((F.map (σ.monotone (Fin.zero_le (Fin.last (k + 1))))
                  (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last k))))
                  (σ.monotone (Fin.zero_le (Fin.castSucc 0)))
                  (σ.monotone (Fin.le_last (Fin.last k).castSucc))).f
                    (q + ((k + 1 : ℕ) : ℤ)) ≫
                ((F.obj _ _ _).XIsoOfEq (flag_succ_eq q k)).hom) x)) :=
        inclSum_in (restrictDiagram F (inP P)) (frontierInP P) (q + 1) k (liftFr P hP σ hyes) _
      rw [hincl]
      have hinit :
          ∑ j : Fin (k + 1),
            resInr F P hP (q + 1)
              (flagSumIn F k (q + 1)
                (((-1 : R) ^ j.castSucc.val) •
                  flagIn F k (q + 1 + (k : ℤ)) (flagFace σ j.castSucc)
                    (((flagFaceMap F σ j.castSucc).f (q + ((k + 1 : ℕ) : ℤ)) ≫
                      ((flagValue F (flagFace σ j.castSucc)).XIsoOfEq
                        (flag_succ_eq q k)).hom) x))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, map_smul, resInr_in]
        have hnotP : ¬ P ((flagFace σ j.castSucc) (Fin.last k)) := by
          simpa [flagFace, succAbove_castSucc_last j] using hlast
        rw [dif_neg hnotP, smul_zero]
      rw [hinit, zero_add, map_smul, map_smul, resInr_in]
      have hfaceP : P ((flagFace σ (Fin.last (k + 1))) (Fin.last k)) := by
        simpa [flagFace, Fin.succAbove_last] using hprev
      rw [dif_pos hfaceP]
      simp only [Fin.val_last]
      congr 2
      have hflag : liftP P hP (flagFace σ (Fin.last (k + 1))) hfaceP =
          (liftFr P hP σ hyes).trans (frontierInP P) :=
        DFunLike.ext _ _ fun r => Subtype.ext (by simp [liftP, liftFr, flagFace, frontierInP])
      exact flagIn_restrict_iso_map_congr F (inP P) k (flag_succ_eq q k) hflag
        (σ.monotone (Fin.zero_le (Fin.last (k + 1))))
        (σ.monotone (Fin.zero_le _)) (σ.monotone (Fin.le_last _))
        (σ.monotone (Fin.zero_le _)) (σ.monotone (Fin.le_last _)) x
    · -- Case 3: >= 2 vertices outside P
      have hno : ¬ (¬ P (σ (Fin.last (k + 1))) ∧ P (σ (Fin.last k).castSucc)) :=
        fun hc => hprev hc.2
      rw [dif_neg hlast, dif_neg hno, dif_neg hlast, smul_zero,
        LinearMap.map_zero, LinearMap.map_zero]
      simp only [add_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul, resInr_in]
      have hnotP : ¬ P ((flagFace σ i) (Fin.last k)) := by
        have hge : (Fin.last k).castSucc ≤ i.succAbove (Fin.last k) := by
          rw [Fin.le_def]
          simp only [Fin.succAbove, Fin.coe_castSucc, Fin.val_last]
          split_ifs <;> simp
        exact fun hc => hprev (hP (σ.monotone hge) hc)
      rw [dif_neg hnotP, smul_zero]

private theorem resInr_flagD_eq (q : ℤ) (z : flagSum F q) :
    resInr F P hP (q + 1) (flagD F q z) =
      inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1) (resInl F P hP q z) +
        flagD (restrictDiagram F (inP P)) q (resInr F P hP q z) := by
  have key : (resInr F P hP (q + 1)).comp (flagD F q) =
      (inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)).comp (resInl F P hP q) +
        (flagD (restrictDiagram F (inP P)) q).comp (resInr F P hP q) := by
    refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
      LinearMap.ext fun x => ?_
    show resInr F P hP (q + 1) (flagD F q (flagSumIn F p q (flagIn F p _ σ x))) =
      inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)
        (resInl F P hP q (flagSumIn F p q (flagIn F p _ σ x))) +
      flagD (restrictDiagram F (inP P)) q
        (resInr F P hP q (flagSumIn F p q (flagIn F p _ σ x)))
    cases p with
    | zero =>
      rw [flagD_zero_in, flagInternal_in, resInr_in, resInl_in_zero, LinearMap.map_zero,
        zero_add (flagD _ _ _), resInr_in]
      split_ifs with h
      · rw [flagD_zero_in, flagInternal_in]
        rfl
      · rw [LinearMap.map_zero]
    | succ k =>
      exact resInr_flagD_in_succ F P hP q k σ x
  exact LinearMap.congr_fun key z

theorem residue_proved : ResidueStatement R V :=
  fun F P hP q z => ⟨resInl_flagD_eq F P hP q z, resInr_flagD_eq F P hP q z⟩

/-! ## Part 2: ResidueClassStatement -/

theorem residueClass_proved : ResidueClassStatement R V := by
  intro F P hP q z hz m m' c hz_eq hm'
  refine ⟨-resInl F P hP q z - flagD (restrictDiagram F (inFrontier P)) q c, ?_, ?_, ?_⟩
  · have hres := resInr_flagD_eq F P hP q z
    rw [hz, LinearMap.map_zero] at hres
    have hzr : resInr F P hP q z =
        m + inclSum (restrictDiagram F (inP P)) (frontierInP P) q c := by
      rw [hz_eq, map_add, resInr_inclSum, hm']
    rw [hzr, map_add, inclSum_flagD] at hres
    have hzero :
        inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1) (resInl F P hP q z) +
          (flagD (restrictDiagram F (inP P)) q m +
            inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)
              (flagD (restrictDiagram F (inFrontier P)) q c)) = 0 := hres.symm
    rw [map_sub, map_neg]
    calc flagD (restrictDiagram F (inP P)) q m
        = (inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1) (resInl F P hP q z) +
            (flagD (restrictDiagram F (inP P)) q m +
              inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)
                (flagD (restrictDiagram F (inFrontier P)) q c))) -
          inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1) (resInl F P hP q z) -
          inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)
            (flagD (restrictDiagram F (inFrontier P)) q c) := by abel
      _ = 0 - inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1) (resInl F P hP q z) -
          inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)
            (flagD (restrictDiagram F (inFrontier P)) q c) := by rw [hzero]
      _ = -inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1) (resInl F P hP q z) -
          inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1)
            (flagD (restrictDiagram F (inFrontier P)) q c) := by abel
  · abel
  · rw [hz_eq, map_add, resInr_inclSum, hm']

end ResidueProof

/-! ## Part 3: TopConeStatement -/

section TopConeProof

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
  (D : Diagram R S) (t : S) (ht : ∀ a : S, a ≤ t)

private def snocTop {p : ℕ} (σ : BarFlag {a : S // a ≠ t} p) : BarFlag S (p + 1) :=
  OrderEmbedding.ofStrictMono
    (Fin.snoc (fun i => (σ i).1) t)
    (fun a b => by
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · intro hab
        exact absurd hab (not_lt.2 (Fin.le_last b))
      · refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_ne (ht _) (σ a').2
        · intro hab
          simp only [Fin.snoc_castSucc]
          exact σ.strictMono (Fin.castSucc_lt_castSucc_iff.1 hab))

omit [Fintype S] in
private theorem snocTop_zero {p : ℕ} (σ : BarFlag {a : S // a ≠ t} p) :
    snocTop t ht σ 0 = (σ 0).1 := by
  show Fin.snoc (α := fun _ => S) (fun i => (σ i).1) t (0 : Fin (p + 1)).castSucc = (σ 0).1
  exact Fin.snoc_castSucc _ _ _

omit [Fintype S] in
private theorem snocTop_last {p : ℕ} (σ : BarFlag {a : S // a ≠ t} p) :
    snocTop t ht σ (Fin.last (p + 1)) = t := by
  show Fin.snoc (α := fun _ => S) (fun i => (σ i).1) t (Fin.last (p + 1)) = t
  exact Fin.snoc_last _ _

private def snocTopMap {p : ℕ} (σ : BarFlag {a : S // a ≠ t} p) :
    flagValue (firstDiagram (topFunctor D t ht)) σ ⟶ flagValue D (snocTop t ht σ) :=
  D.map (ht (σ 0).1) ((snocTop t ht σ).monotone (Fin.zero_le _))
    (le_of_eq (snocTop_zero t ht σ).symm) (ht _)

private def coneLiftComp (q : ℤ) (p : ℕ) (σ : BarFlag {a : S // a ≠ t} p) :
    (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + 1 + (p : ℤ)) →ₗ[R] flagSum D q :=
  ((-1 : R) ^ p) •
    (flagSumIn D (p + 1) q).comp
      ((flagIn D (p + 1) (q + ((p + 1 : ℕ) : ℤ)) (snocTop t ht σ)).comp
        (((snocTopMap D t ht σ).f (q + 1 + (p : ℤ)) ≫
          ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq q p).symm).hom)).hom)

private def coneLift (q : ℤ) :
    flagSum (firstDiagram (topFunctor D t ht)) (q + 1) →ₗ[R] flagSum D q :=
  DirectSum.toModule R ℕ (flagSum D q) fun p =>
    DirectSum.toModule R (BarFlag {a : S // a ≠ t} p) (flagSum D q) (coneLiftComp D t ht q p)

private theorem coneLift_in (q : ℤ) (p : ℕ) (σ : BarFlag {a : S // a ≠ t} p)
    (x : (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + 1 + (p : ℤ))) :
    coneLift D t ht q (flagSumIn (firstDiagram (topFunctor D t ht)) p (q + 1)
        (flagIn (firstDiagram (topFunctor D t ht)) p (q + 1 + (p : ℤ)) σ x)) =
      ((-1 : R) ^ p) •
        flagSumIn D (p + 1) q
          (flagIn D (p + 1) (q + ((p + 1 : ℕ) : ℤ)) (snocTop t ht σ)
            ((((snocTopMap D t ht σ).f (q + 1 + (p : ℤ)) ≫
              ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq q p).symm).hom)) x)) := by
  dsimp only [coneLift, flagSumIn, flagIn]
  rw [DirectSum.toModule_lof]
  exact toModule_lof_dec _ _ (coneLiftComp D t ht q p) σ x

private theorem augTop_in_zero (q : ℤ) (σ : BarFlag {a : S // a ≠ t} 0)
    (x : (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + ((0 : ℕ) : ℤ))) :
    augTop D t ht q (flagSumIn (firstDiagram (topFunctor D t ht)) 0 q
        (flagIn (firstDiagram (topFunctor D t ht)) 0 (q + ((0 : ℕ) : ℤ)) σ x)) =
      ((D.map (ht _) le_rfl (ht _) le_rfl).f (q + ((0 : ℕ) : ℤ)) ≫
        ((D.obj t t le_rfl).XIsoOfEq (by simp)).hom) x := by
  dsimp only [augTop, flagSumIn, flagIn]
  rw [DirectSum.toModule_lof]
  exact toModule_lof_dec _ _
    (fun τ : BarFlag {a : S // a ≠ t} 0 =>
      ((D.map (ht (τ 0).1) le_rfl (ht (τ 0).1) le_rfl).f (q + ((0 : ℕ) : ℤ)) ≫
        ((D.obj t t le_rfl).XIsoOfEq (by simp)).hom).hom)
    σ x

private theorem augTop_in_succ (q : ℤ) (p : ℕ) (σ : BarFlag {a : S // a ≠ t} (p + 1))
    (x : (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + ((p + 1 : ℕ) : ℤ))) :
    augTop D t ht q (flagSumIn (firstDiagram (topFunctor D t ht)) (p + 1) q
        (flagIn (firstDiagram (topFunctor D t ht)) (p + 1) (q + ((p + 1 : ℕ) : ℤ)) σ x)) = 0 := by
  dsimp only [augTop, flagSumIn, flagIn]
  erw [DirectSum.toModule_lof]
  rfl

private theorem coneLift_face_apply (q : ℤ) (p : ℕ) (σ : BarFlag {a : S // a ≠ t} p)
    (i : Fin (p + 2))
    (x : (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + 1 + (p : ℤ))) :
    ((flagFaceMap D (snocTop t ht σ) i).f (q + ((p + 1 : ℕ) : ℤ)) ≫
      ((flagValue D (flagFace (snocTop t ht σ) i)).XIsoOfEq (flag_succ_eq q p)).hom)
      (((snocTopMap D t ht σ).f (q + 1 + (p : ℤ)) ≫
        ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq q p).symm).hom) x) =
    (D.map (ht (σ 0).1) ((flagFace (snocTop t ht σ) i).monotone (Fin.zero_le (Fin.last p)))
      (le_trans (le_of_eq (snocTop_zero t ht σ).symm)
        ((snocTop t ht σ).monotone (Fin.zero_le (i.succAbove 0))))
      (ht _)).f (q + 1 + (p : ℤ)) x := by
  simp only [ModuleCat.comp_apply]
  rw [xIsoOfEq_hom_f _ (flag_succ_eq q p).symm, xIsoOfEq_hom_symm]
  have hm := D.map_comp
    (ht (σ 0).1)
    ((snocTop t ht σ).monotone (Fin.zero_le (Fin.last (p + 1))))
    ((flagFace (snocTop t ht σ) i).monotone (Fin.zero_le (Fin.last p)))
    (le_of_eq (snocTop_zero t ht σ).symm)
    (ht _)
    ((snocTop t ht σ).monotone (Fin.zero_le (i.succAbove 0)))
    ((snocTop t ht σ).monotone (Fin.le_last (i.succAbove (Fin.last p))))
  exact congrArg (fun m => (m.f (q + 1 + (p : ℤ))) x) hm

private theorem coneLift_last_term (q : ℤ) (p : ℕ) (σ : BarFlag {a : S // a ≠ t} p)
    (x : (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + 1 + (p : ℤ))) :
    ((-1 : R) ^ p) •
      flagSumIn D p (q + 1)
        (((-1 : R) ^ (Fin.last (p + 1)).val) •
          flagIn D p (q + 1 + (p : ℤ)) (flagFace (snocTop t ht σ) (Fin.last (p + 1)))
            (((flagFaceMap D (snocTop t ht σ) (Fin.last (p + 1))).f (q + ((p + 1 : ℕ) : ℤ)) ≫
              ((flagValue D (flagFace (snocTop t ht σ) (Fin.last (p + 1)))).XIsoOfEq
                (flag_succ_eq q p)).hom)
              (((snocTopMap D t ht σ).f (q + 1 + (p : ℤ)) ≫
                ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq q p).symm).hom) x))) =
    -(flagSumIn D p (q + 1)
      (flagIn D p (q + 1 + (p : ℤ)) (σ.trans (belowTop t))
        (((extHom D t ht).app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f
          (q + 1 + (p : ℤ)) x))) := by
  rw [map_smul, smul_smul]
  have hsign : (-1 : R) ^ p * (-1 : R) ^ (Fin.last (p + 1)).val = -1 := by
    simp only [Fin.val_last]
    exact neg_one_pow_mul_succ p
  rw [hsign, neg_one_smul]
  congr 2
  rw [coneLift_face_apply]
  have hflag : flagFace (snocTop t ht σ) (Fin.last (p + 1)) = σ.trans (belowTop t) :=
    DFunLike.ext _ _ fun r => by
      simp [flagFace, snocTop, belowTop, Fin.succAbove_last]
  exact flagIn_map_congr D p (q + 1 + (p : ℤ)) hflag (ht (σ 0).1)
    (le_trans (le_of_eq (snocTop_zero t ht σ).symm) ((snocTop t ht σ).monotone (Fin.zero_le _)))
    (ht _) le_rfl (ht _) x

private theorem coneLift_vert_cancel (q : ℤ) (p : ℕ) (σ : BarFlag {a : S // a ≠ t} p)
    (x : (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + 1 + (p : ℤ))) :
    ((-1 : R) ^ p) •
      (((-1 : R) ^ (p + 1)) •
        flagSumIn D (p + 1) (q + 1)
          (flagIn D (p + 1) (q + 1 + ((p + 1 : ℕ) : ℤ)) (snocTop t ht σ)
            ((flagValue D (snocTop t ht σ)).d (q + ((p + 1 : ℕ) : ℤ))
              (q + 1 + ((p + 1 : ℕ) : ℤ))
              (((snocTopMap D t ht σ).f (q + 1 + (p : ℤ)) ≫
                ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq q p).symm).hom) x)))) +
    ((-1 : R) ^ p) •
      coneLift D t ht (q + 1)
        (flagSumIn (firstDiagram (topFunctor D t ht)) p (q + 1 + 1)
          (flagIn (firstDiagram (topFunctor D t ht)) p (q + 1 + 1 + (p : ℤ)) σ
            ((flagValue (firstDiagram (topFunctor D t ht)) σ).d
              (q + 1 + (p : ℤ)) (q + 1 + 1 + (p : ℤ)) x))) = 0 := by
  rw [coneLift_in, smul_smul, smul_smul]
  have hd :
      (flagValue D (snocTop t ht σ)).d (q + ((p + 1 : ℕ) : ℤ))
        (q + 1 + ((p + 1 : ℕ) : ℤ))
        (((snocTopMap D t ht σ).f (q + 1 + (p : ℤ)) ≫
          ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq q p).symm).hom) x) =
      (((snocTopMap D t ht σ).f (q + 1 + 1 + (p : ℤ)) ≫
        ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq (q + 1) p).symm).hom))
        ((flagValue (firstDiagram (topFunctor D t ht)) σ).d
          (q + 1 + (p : ℤ)) (q + 1 + 1 + (p : ℤ)) x) := by
    simp only [ModuleCat.comp_apply]
    rw [xIsoOfEq_hom_d (flag_succ_eq q p).symm (flag_succ_eq (q + 1) p).symm, map_f_d]
  rw [hd, ← add_smul]
  have hsign : (-1 : R) ^ p * (-1 : R) ^ (p + 1) + (-1 : R) ^ p * (-1 : R) ^ p = 0 := by ring
  rw [hsign, zero_smul]

private theorem coneLift_homotopy_zero (q : ℤ) (σ : BarFlag {a : S // a ≠ t} 0)
    (x : (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + 1 + ((0 : ℕ) : ℤ))) :
    flagD D q (coneLift D t ht q (flagSumIn _ 0 (q + 1) (flagIn _ 0 _ σ x))) +
      coneLift D t ht (q + 1) (flagD _ (q + 1) (flagSumIn _ 0 (q + 1) (flagIn _ 0 _ σ x))) =
    vertexInclAux D t (q + 1) (augTop D t ht (q + 1) (flagSumIn _ 0 (q + 1) (flagIn _ 0 _ σ x))) -
      inclSum D (belowTop t) (q + 1)
        (flagSumMap (extHom D t ht) (q + 1) (flagSumIn _ 0 (q + 1) (flagIn _ 0 _ σ x))) := by
  rw [coneLift_in, map_smul, flagD_succ_in, smul_add, flagInternal_in,
    flagHStep_in D 0 (flag_succ_eq q 0), map_sum, Finset.smul_sum, Fin.sum_univ_castSucc,
    flagSumMap_in, flagColumnMap_in, inclSum_in,
    flagD_zero_in, flagInternal_in, augTop_in_zero, coneLift_last_term]
  have hv0 := coneLift_vert_cancel D t ht q 0 σ x
  simp only [pow_zero, one_smul] at hv0
  have h0_term :
      (∑ i : Fin 1,
        ((-1 : R) ^ 0) •
          flagSumIn D 0 (q + 1)
            (((-1 : R) ^ i.castSucc.val) •
              flagIn D 0 (q + 1 + ((0 : ℕ) : ℤ)) (flagFace (snocTop t ht σ) i.castSucc)
                (((flagFaceMap D (snocTop t ht σ) i.castSucc).f (q + ((0 + 1 : ℕ) : ℤ)) ≫
                  ((flagValue D (flagFace (snocTop t ht σ) i.castSucc)).XIsoOfEq
                    (flag_succ_eq q 0)).hom)
                  (((snocTopMap D t ht σ).f (q + 1 + ((0 : ℕ) : ℤ)) ≫
                    ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq q 0).symm).hom) x)))) =
      vertexInclAux D t (q + 1)
        (((D.map (ht _) le_rfl (ht _) le_rfl).f (q + 1 + ((0 : ℕ) : ℤ)) ≫
          ((D.obj t t le_rfl).XIsoOfEq (by simp)).hom) x) := by
    rw [Fin.sum_univ_one]
    simp only [pow_zero, one_smul, Fin.coe_castSucc, Fin.val_zero,
      vertexInclAux, LinearMap.comp_apply]
    congr 1
    rw [coneLift_face_apply]
    have hflag : flagFace (snocTop t ht σ) (0 : Fin 1).castSucc = vertexFlag t :=
      DFunLike.ext _ _ fun r => by
        fin_cases r
        show snocTop t ht σ (Fin.last 1) = t
        exact snocTop_last t ht σ
    simp only [ModuleCat.comp_apply]
    dsimp only [flagValue, vertexFlag, OrderEmbedding.coe_ofStrictMono]
    rw [castX_xIsoOfEq_hom]
    exact flagIn_map_congr D 0 (q + 1 + ((0 : ℕ) : ℤ)) hflag (ht (σ 0).1)
      (le_trans (le_of_eq (snocTop_zero t ht σ).symm)
        ((snocTop t ht σ).monotone (Fin.zero_le ((0 : Fin 1).castSucc.succAbove 0))))
      (ht _) (ht _) le_rfl x
  rw [h0_term]
  have rearrange :
      ∀ (A B C D_term : flagSum D (q + 1)),
        C + D_term = 0 → (A + -B) + C + D_term = A - B := by
    intro A B C D_term h
    calc (A + -B) + C + D_term = (A - B) + (C + D_term) := by abel
      _ = (A - B) + 0 := by rw [h]
      _ = A - B := by abel
  refine rearrange _ _ _ _ ?_
  simpa only [pow_zero, one_smul] using hv0

private theorem coneLift_homotopy_succ (q : ℤ) (k : ℕ) (σ : BarFlag {a : S // a ≠ t} (k + 1))
    (x : (flagValue (firstDiagram (topFunctor D t ht)) σ).X (q + 1 + ((k + 1 : ℕ) : ℤ))) :
    flagD D q (coneLift D t ht q (flagSumIn _ (k + 1) (q + 1) (flagIn _ (k + 1) _ σ x))) +
      coneLift D t ht (q + 1) (flagD _ (q + 1) (flagSumIn _ (k + 1) (q + 1) (flagIn _ (k + 1) _ σ x))) =
    vertexInclAux D t (q + 1)
        (augTop D t ht (q + 1) (flagSumIn _ (k + 1) (q + 1) (flagIn _ (k + 1) _ σ x))) -
      inclSum D (belowTop t) (q + 1)
        (flagSumMap (extHom D t ht) (q + 1) (flagSumIn _ (k + 1) (q + 1) (flagIn _ (k + 1) _ σ x))) := by
  rw [coneLift_in, map_smul, flagD_succ_in, smul_add, flagInternal_in,
    flagHStep_in D (k + 1) (flag_succ_eq q (k + 1)), map_sum, Finset.smul_sum, Fin.sum_univ_castSucc,
    coneLift_last_term, flagSumMap_in, flagColumnMap_in, inclSum_in,
    flagD_succ_in, map_add, map_smul, flagInternal_in,
    flagHStep_in _ k (flag_succ_eq (q + 1) k), map_sum, map_sum,
    augTop_in_succ, LinearMap.map_zero, zero_sub]
  have hhor_cancel :
      (∑ j : Fin (k + 2),
        ((-1 : R) ^ (k + 1)) •
          flagSumIn D (k + 1) (q + 1)
            (((-1 : R) ^ j.castSucc.val) •
              flagIn D (k + 1) (q + 1 + ((k + 1 : ℕ) : ℤ))
                (flagFace (snocTop t ht σ) j.castSucc)
                (((flagFaceMap D (snocTop t ht σ) j.castSucc).f (q + ((k + 1 + 1 : ℕ) : ℤ)) ≫
                  ((flagValue D (flagFace (snocTop t ht σ) j.castSucc)).XIsoOfEq
                    (flag_succ_eq q (k + 1))).hom)
                  (((snocTopMap D t ht σ).f (q + 1 + ((k + 1 : ℕ) : ℤ)) ≫
                    ((flagValue D (snocTop t ht σ)).XIsoOfEq (flag_succ_eq q (k + 1)).symm).hom) x)))) +
      (∑ j : Fin (k + 2),
        coneLift D t ht (q + 1)
          (flagSumIn (firstDiagram (topFunctor D t ht)) k (q + 1 + 1)
            (((-1 : R) ^ j.val) •
              flagIn (firstDiagram (topFunctor D t ht)) k (q + 1 + 1 + (k : ℤ))
                (flagFace σ j)
                (((flagFaceMap (firstDiagram (topFunctor D t ht)) σ j).f
                    (q + 1 + ((k + 1 : ℕ) : ℤ)) ≫
                  ((flagValue (firstDiagram (topFunctor D t ht)) (flagFace σ j)).XIsoOfEq
                    (flag_succ_eq (q + 1) k)).hom) x)))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, map_smul, map_smul, coneLift_in, smul_smul, smul_smul]
    have hflag : flagFace (snocTop t ht σ) j.castSucc = snocTop t ht (flagFace σ j) := by
      refine DFunLike.ext _ _ fun r => ?_
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · show snocTop t ht σ (j.castSucc.succAbove (Fin.last (k + 1))) =
          snocTop t ht (flagFace σ j) (Fin.last (k + 1))
        rw [succAbove_castSucc_last j, snocTop_last, snocTop_last]
      · show Fin.snoc (α := fun _ => S) (fun i => (σ i).1) t (j.castSucc.succAbove r'.castSucc) =
          Fin.snoc (α := fun _ => S) (fun i => (σ (j.succAbove i)).1) t r'.castSucc
        rw [Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hR :
        ((snocTopMap D t ht (flagFace σ j)).f (q + 1 + 1 + (k : ℤ)) ≫
          ((flagValue D (snocTop t ht (flagFace σ j))).XIsoOfEq
            (flag_succ_eq (q + 1) k).symm).hom)
          (((flagFaceMap (firstDiagram (topFunctor D t ht)) σ j).f
              (q + 1 + ((k + 1 : ℕ) : ℤ)) ≫
            ((flagValue (firstDiagram (topFunctor D t ht)) (flagFace σ j)).XIsoOfEq
              (flag_succ_eq (q + 1) k)).hom) x) =
        (D.map (ht (σ 0).1) ((snocTop t ht (flagFace σ j)).monotone (Fin.zero_le _))
          (le_trans (σ.monotone (Fin.zero_le _)) (le_of_eq (snocTop_zero t ht (flagFace σ j)).symm))
          (ht _)).f (q + 1 + ((k + 1 : ℕ) : ℤ)) x := by
      simp only [ModuleCat.comp_apply]
      rw [xIsoOfEq_hom_f _ (flag_succ_eq (q + 1) k), xIsoOfEq_hom_symm]
      have hm := D.map_comp
        (ht (σ 0).1)
        (ht ((flagFace σ j) 0).1)
        ((snocTop t ht (flagFace σ j)).monotone (Fin.zero_le (Fin.last (k + 1))))
        (σ.monotone (Fin.zero_le (j.succAbove 0)))
        le_rfl
        (le_of_eq (snocTop_zero t ht (flagFace σ j)).symm)
        (ht _)
      exact congrArg (fun m => (m.f (q + 1 + ((k + 1 : ℕ) : ℤ))) x) hm
    rw [coneLift_face_apply, hR]
    have hvec :
        flagIn D (k + 1) (q + 1 + ((k + 1 : ℕ) : ℤ)) (flagFace (snocTop t ht σ) j.castSucc)
          ((D.map (ht (σ 0).1) ((flagFace (snocTop t ht σ) j.castSucc).monotone (Fin.zero_le _))
            (le_trans (le_of_eq (snocTop_zero t ht σ).symm)
              ((snocTop t ht σ).monotone (Fin.zero_le _)))
            (ht _)).f (q + 1 + ((k + 1 : ℕ) : ℤ)) x) =
        flagIn D (k + 1) (q + 1 + ((k + 1 : ℕ) : ℤ)) (snocTop t ht (flagFace σ j))
          ((D.map (ht (σ 0).1) ((snocTop t ht (flagFace σ j)).monotone (Fin.zero_le _))
            (le_trans (σ.monotone (Fin.zero_le _))
              (le_of_eq (snocTop_zero t ht (flagFace σ j)).symm))
            (ht _)).f (q + 1 + ((k + 1 : ℕ) : ℤ)) x) :=
      flagIn_map_congr D (k + 1) (q + 1 + ((k + 1 : ℕ) : ℤ)) hflag (ht (σ 0).1)
        (le_trans (le_of_eq (snocTop_zero t ht σ).symm)
          ((snocTop t ht σ).monotone (Fin.zero_le _)))
        (ht _)
        (le_trans (σ.monotone (Fin.zero_le _))
          (le_of_eq (snocTop_zero t ht (flagFace σ j)).symm))
        (ht _) x
    rw [hvec, ← add_smul]
    have hsign : (-1 : R) ^ (k + 1) * (-1 : R) ^ j.castSucc.val +
        (-1 : R) ^ j.val * (-1 : R) ^ k = 0 := by
      change (-1 : R) ^ (k + 1) * (-1 : R) ^ j.val + (-1 : R) ^ j.val * (-1 : R) ^ k = 0
      ring
    rw [hsign, zero_smul]
  have hvert := coneLift_vert_cancel D t ht q (k + 1) σ x
  have rearrange :
      ∀ (A B C D_term E : flagSum D (q + 1)),
        A + D_term = 0 → C + E = 0 → (A + B) + C + (D_term + E) = B := by
    intro A B C D_term E h1 h2
    calc (A + B) + C + (D_term + E)
        = (A + D_term) + (C + E) + B := by abel
      _ = 0 + 0 + B := by rw [h1, h2]
      _ = B := by abel
  exact rearrange _ _ _ _ _ hhor_cancel hvert

private theorem coneLift_homotopy (q : ℤ)
    (y : flagSum (firstDiagram (topFunctor D t ht)) (q + 1)) :
    flagD D q (coneLift D t ht q y) +
        coneLift D t ht (q + 1) (flagD (firstDiagram (topFunctor D t ht)) (q + 1) y) =
      vertexInclAux D t (q + 1) (augTop D t ht (q + 1) y) -
        inclSum D (belowTop t) (q + 1) (flagSumMap (extHom D t ht) (q + 1) y) := by
  have key :
      (flagD D q).comp (coneLift D t ht q) +
        (coneLift D t ht (q + 1)).comp (flagD (firstDiagram (topFunctor D t ht)) (q + 1)) =
      (vertexInclAux D t (q + 1)).comp (augTop D t ht (q + 1)) -
        (inclSum D (belowTop t) (q + 1)).comp (flagSumMap (extHom D t ht) (q + 1)) :=
    flagSum_linearMap_ext (firstDiagram (topFunctor D t ht)) (q + 1) _ _ fun p σ x => by
      cases p with
      | zero => exact coneLift_homotopy_zero D t ht q σ x
      | succ k => exact coneLift_homotopy_succ D t ht q k σ x
  exact LinearMap.congr_fun key y

theorem topCone_proved : TopConeStatement R S := by
  intro D t ht q y hy
  refine ⟨coneLift D t ht q y, ?_⟩
  have h := coneLift_homotopy D t ht q y
  rw [hy, LinearMap.map_zero, add_zero] at h
  exact h

end TopConeProof

/-! ## Main Theorem -/

theorem proved :
    ∀ (R : Type) [CommRing R] (V : Type) [PartialOrder V] [Fintype V],
      ResidueStatement R V ∧ ResidueClassStatement R V ∧ TopConeStatement R V :=
  fun _ _ _ _ _ => ⟨residue_proved, residueClass_proved, topCone_proved⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Residue
end

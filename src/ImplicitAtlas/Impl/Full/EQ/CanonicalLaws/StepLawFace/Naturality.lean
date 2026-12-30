import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Lift
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ExternalNatural

/-!
Relabelling and pushforward of chains commute with the external product (Pardon §6.2).
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

open Classical
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration (pairChain_ext)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Embeddings of sums -/

section Emb

variable {A B C D : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C] [LinearOrder D]

/-- An embedding of the first summand, extended by the identity. -/
def sumEmbL (e : A ↪ C) (B : Type) : (A ⊕ₗ B) ↪ (C ⊕ₗ B) :=
  ⟨fun a => toLex (Sum.map e id (ofLex a)), fun _ _ h =>
    ofLex.injective ((Sum.map_injective.2 ⟨e.injective, fun _ _ h => h⟩) (toLex.injective h))⟩

/-- An embedding of the second summand, extended by the identity. -/
def sumEmbR (A : Type) (e : B ↪ D) : (A ⊕ₗ B) ↪ (A ⊕ₗ D) :=
  ⟨fun a => toLex (Sum.map id e (ofLex a)), fun _ _ h =>
    ofLex.injective ((Sum.map_injective.2 ⟨fun _ _ h => h, e.injective⟩) (toLex.injective h))⟩

theorem koszul_extK_left (e : A ↪ C) (k1 : A →₀ ℕ) (k2 : B →₀ ℕ) :
    koszul (sumEmbL e B) (extK k1 k2) = koszul e k1 := by
  unfold koszul invForm Finsupp.sum
  rw [sum_extK_support]
  simp only [sum_extK_support, extK_inl, extK_inr]
  have z1 : ∀ a ∈ k1.support, ∑ b ∈ k2.support,
      (if (toLex (Sum.inl a) : A ⊕ₗ B) < toLex (Sum.inr b) ∧
        sumEmbL e B (toLex (Sum.inr b)) < sumEmbL e B (toLex (Sum.inl a)) then k1 a * k2 b
        else 0) = 0 := fun a _ =>
    Finset.sum_eq_zero fun b _ => if_neg fun h => Sum.Lex.not_inr_lt_inl h.2
  have z2 : ∀ b ∈ k2.support, (∑ a ∈ k1.support,
        (if (toLex (Sum.inr b) : A ⊕ₗ B) < toLex (Sum.inl a) ∧
          sumEmbL e B (toLex (Sum.inl a)) < sumEmbL e B (toLex (Sum.inr b)) then k2 b * k1 a
          else 0)) + (∑ b' ∈ k2.support,
        (if (toLex (Sum.inr b) : A ⊕ₗ B) < toLex (Sum.inr b') ∧
          sumEmbL e B (toLex (Sum.inr b')) < sumEmbL e B (toLex (Sum.inr b)) then k2 b * k2 b'
          else 0)) = 0 := by
    intro b _
    have n2 : ∀ b' ∈ k2.support, (if (toLex (Sum.inr b) : A ⊕ₗ B) < toLex (Sum.inr b') ∧
          sumEmbL e B (toLex (Sum.inr b')) < sumEmbL e B (toLex (Sum.inr b)) then k2 b * k2 b'
          else 0) = 0 := fun b' _ => if_neg fun h =>
      lt_asymm (α := B) (Sum.Lex.inr_lt_inr_iff.1 h.1) (Sum.Lex.inr_lt_inr_iff.1 h.2)
    rw [Finset.sum_eq_zero fun a _ => if_neg fun h => Sum.Lex.not_inr_lt_inl h.1,
      Finset.sum_eq_zero n2, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_eq_zero z1, add_zero, Finset.sum_eq_zero z2, add_zero]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
    if_congr (and_congr Sum.Lex.inl_lt_inl_iff Sum.Lex.inl_lt_inl_iff) rfl rfl

theorem koszul_extK_right (e : B ↪ D) (k1 : A →₀ ℕ) (k2 : B →₀ ℕ) :
    koszul (sumEmbR A e) (extK k1 k2) = koszul e k2 := by
  unfold koszul invForm Finsupp.sum
  rw [sum_extK_support]
  simp only [sum_extK_support, extK_inl, extK_inr]
  have z1 : ∀ a ∈ k1.support, (∑ a' ∈ k1.support,
        (if (toLex (Sum.inl a) : A ⊕ₗ B) < toLex (Sum.inl a') ∧
          sumEmbR A e (toLex (Sum.inl a')) < sumEmbR A e (toLex (Sum.inl a)) then k1 a * k1 a'
          else 0)) + (∑ b ∈ k2.support,
        (if (toLex (Sum.inl a) : A ⊕ₗ B) < toLex (Sum.inr b) ∧
          sumEmbR A e (toLex (Sum.inr b)) < sumEmbR A e (toLex (Sum.inl a)) then k1 a * k2 b
          else 0)) = 0 := by
    intro a _
    have n1 : ∀ a' ∈ k1.support, (if (toLex (Sum.inl a) : A ⊕ₗ B) < toLex (Sum.inl a') ∧
          sumEmbR A e (toLex (Sum.inl a')) < sumEmbR A e (toLex (Sum.inl a)) then k1 a * k1 a'
          else 0) = 0 := fun a' _ => if_neg fun h =>
      lt_asymm (α := A) (Sum.Lex.inl_lt_inl_iff.1 h.1) (Sum.Lex.inl_lt_inl_iff.1 h.2)
    rw [Finset.sum_eq_zero n1,
      Finset.sum_eq_zero fun b _ => if_neg fun h => Sum.Lex.not_inr_lt_inl h.2, add_zero]
  have z2 : ∀ b ∈ k2.support, ∑ a ∈ k1.support,
      (if (toLex (Sum.inr b) : A ⊕ₗ B) < toLex (Sum.inl a) ∧
        sumEmbR A e (toLex (Sum.inl a)) < sumEmbR A e (toLex (Sum.inr b)) then k2 b * k1 a
        else 0) = 0 := fun b _ =>
    Finset.sum_eq_zero fun a _ => if_neg fun h => Sum.Lex.not_inr_lt_inl h.1
  rw [Finset.sum_eq_zero z1, zero_add, Finset.sum_add_distrib, Finset.sum_eq_zero z2, zero_add]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
    if_congr (and_congr Sum.Lex.inr_lt_inr_iff Sum.Lex.inr_lt_inr_iff) rfl rfl

theorem embDomain_extK_left (e : A ↪ C) (k1 : A →₀ ℕ) (k2 : B →₀ ℕ) :
    Finsupp.embDomain (sumEmbL e B) (extK k1 k2) = extK (Finsupp.embDomain e k1) k2 := by
  refine Finsupp.ext fun c => ?_
  obtain ⟨c, rfl⟩ := toLex.surjective c
  cases c with
  | inl c =>
    by_cases h : c ∈ Set.range e
    · obtain ⟨a, rfl⟩ := h
      rw [show (toLex (Sum.inl (e a)) : C ⊕ₗ B) = sumEmbL e B (toLex (Sum.inl a)) from rfl,
        Finsupp.embDomain_apply]
      exact (Finsupp.embDomain_apply e k1 a).symm
    · rw [extK_inl, Finsupp.embDomain_notin_range _ _ _ h, Finsupp.embDomain_notin_range]
      rintro ⟨d, hd⟩
      obtain ⟨d, rfl⟩ := toLex.surjective d
      cases d with
      | inl a => exact h ⟨a, Sum.inl_injective (toLex.injective hd)⟩
      | inr b => exact Sum.inr_ne_inl (toLex.injective hd)
  | inr b =>
    rw [show (toLex (Sum.inr b) : C ⊕ₗ B) = sumEmbL e B (toLex (Sum.inr b)) from rfl,
      Finsupp.embDomain_apply]
    rfl

theorem embDomain_extK_right (e : B ↪ D) (k1 : A →₀ ℕ) (k2 : B →₀ ℕ) :
    Finsupp.embDomain (sumEmbR A e) (extK k1 k2) = extK k1 (Finsupp.embDomain e k2) := by
  refine Finsupp.ext fun c => ?_
  obtain ⟨c, rfl⟩ := toLex.surjective c
  cases c with
  | inl a =>
    rw [show (toLex (Sum.inl a) : A ⊕ₗ D) = sumEmbR A e (toLex (Sum.inl a)) from rfl,
      Finsupp.embDomain_apply]
    rfl
  | inr c =>
    by_cases h : c ∈ Set.range e
    · obtain ⟨b, rfl⟩ := h
      rw [show (toLex (Sum.inr (e b)) : A ⊕ₗ D) = sumEmbR A e (toLex (Sum.inr b)) from rfl,
        Finsupp.embDomain_apply]
      exact (Finsupp.embDomain_apply e k2 b).symm
    · rw [extK_inr, Finsupp.embDomain_notin_range _ _ _ h, Finsupp.embDomain_notin_range]
      rintro ⟨d, hd⟩
      obtain ⟨d, rfl⟩ := toLex.surjective d
      cases d with
      | inl a => exact Sum.inl_ne_inr (toLex.injective hd)
      | inr b => exact h ⟨b, Sum.inr_injective (toLex.injective hd)⟩

end Emb

/-! ### Relabelling and the external product -/

section Relabel

variable {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K}
  {A B C D X1 X2 : Type} [TopologicalSpace X1] [TopologicalSpace X2]
  [LinearOrder A] [LinearOrder B] [LinearOrder C] [LinearOrder D]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem relabel_extCross_left (e : A ↪ C) (p q n : ℕ) (c : augmentedChain Y1 A X1 p)
    (c' : augmentedChain Y2 B X2 q) :
    relabel (sumEmbL e B) n (extCross μ hμ p q n c c') =
      extCross μ hμ p q n (relabel e p c) c' := by
  have key : (extCross (A := A) (B := B) (X := X1) (X' := X2) μ hμ p q n).compr₂
        (relabel (sumEmbL e B) n) =
      (extCross (A := C) (B := B) (X := X1) (X' := X2) μ hμ p q n).comp (relabel e p) := by
    refine augChain_bilinear_ext _ _ fun g1 o1 hg1 g2 o2 hg2 => ?_
    have hg1' : AugmentedGen.degree Y1 C (relG e g1) = p := (degree_relG e g1).trans hg1
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply]
    rw [extCross_augGen μ hμ p q n g1 hg1 o1 g2 hg2 o2, extGen_apply, map_smul, relabel_augGen,
      relabel_augGen, map_smul, LinearMap.smul_apply,
      extCross_augGen μ hμ p q n (relG e g1) hg1' o1 g2 hg2 o2, extGen_apply]
    rw [smul_smul, smul_smul]
    have hsign : extSign g1 g2 * koszulSign (sumEmbL e B) (extG μ hμ g1 g2).k =
        koszulSign e g1.k * extSign (relG e g1) g2 := by
      have h1 : koszulSign (sumEmbL e B) (extG μ hμ g1 g2).k = koszulSign e g1.k :=
        congrArg (fun m => (-1 : ℤ) ^ m) (koszul_extK_left e g1.k g2.k)
      have h2 : extSign (relG e g1) g2 = extSign g1 g2 := by
        unfold extSign
        refine congrArg (fun m => (-1 : ℤ) ^ (m * (Y2.toFaceIndex.obj g2.i).topDim)) ?_
        exact total_embDomain e g1.k
      rw [h1, h2, mul_comm]
    rw [hsign]
    refine congrArg (fun t => (koszulSign e g1.k * extSign (relG e g1) g2) • t) ?_
    refine augGen_congr (embDomain_extK_left e g1.k g2.k) (fun u w w' hw => ?_) _
    refine Prod.ext (congrArg (fun v => g1.f (_, v)) (funext fun a => sval_injective ?_))
      (congrArg (fun v => g2.f (_, v)) (funext fun b => sval_injective ?_))
    · exact (sval_cast _ _).trans ((hw (toLex (Sum.inl (e a)))).trans (sval_cast _ _).symm)
    · exact (sval_cast _ _).trans (hw (toLex (Sum.inr b)))
  exact LinearMap.congr_fun₂ key c c'

theorem relabel_extCross_right (e : B ↪ D) (p q n : ℕ) (c : augmentedChain Y1 A X1 p)
    (c' : augmentedChain Y2 B X2 q) :
    relabel (sumEmbR A e) n (extCross μ hμ p q n c c') =
      extCross μ hμ p q n c (relabel e q c') := by
  have key : (extCross (A := A) (B := B) (X := X1) (X' := X2) μ hμ p q n).compr₂
        (relabel (sumEmbR A e) n) =
      (extCross (A := A) (B := D) (X := X1) (X' := X2) μ hμ p q n).compl₂ (relabel e q) := by
    refine augChain_bilinear_ext _ _ fun g1 o1 hg1 g2 o2 hg2 => ?_
    have hg2' : AugmentedGen.degree Y2 D (relG e g2) = q := (degree_relG e g2).trans hg2
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply]
    rw [extCross_augGen μ hμ p q n g1 hg1 o1 g2 hg2 o2, extGen_apply, map_smul, relabel_augGen,
      relabel_augGen, map_smul,
      extCross_augGen μ hμ p q n g1 hg1 o1 (relG e g2) hg2' o2, extGen_apply]
    rw [smul_smul, smul_smul]
    have hsign : extSign g1 g2 * koszulSign (sumEmbR A e) (extG μ hμ g1 g2).k =
        koszulSign e g2.k * extSign g1 (relG e g2) := by
      have h1 : koszulSign (sumEmbR A e) (extG μ hμ g1 g2).k = koszulSign e g2.k :=
        congrArg (fun m => (-1 : ℤ) ^ m) (koszul_extK_right e g1.k g2.k)
      have h2 : extSign g1 (relG e g2) = extSign g1 g2 := rfl
      rw [h1, h2, mul_comm]
    rw [hsign]
    refine congrArg (fun t => (koszulSign e g2.k * extSign g1 (relG e g2)) • t) ?_
    refine augGen_congr (embDomain_extK_right e g1.k g2.k) (fun u w w' hw => ?_) _
    refine Prod.ext (congrArg (fun v => g1.f (_, v)) (funext fun a => sval_injective ?_))
      (congrArg (fun v => g2.f (_, v)) (funext fun b => sval_injective ?_))
    · exact (sval_cast _ _).trans (hw (toLex (Sum.inl a)))
    · exact (sval_cast _ _).trans ((hw (toLex (Sum.inr (e b)))).trans (sval_cast _ _).symm)
  exact LinearMap.congr_fun₂ key c c'

end Relabel

/-! ### The pair chains -/

section Pair

variable (R : Type) [CommRing R] {I1 I1' I2 K K' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'}
  {Y2 : MFSet I2} {Z : MFSet K} {Z' : MFSet K'} {A1 A1' A2 A2' U V X1 X2 : Type}
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X1] [TopologicalSpace X2]
  [LinearOrder A1] [LinearOrder A1'] [LinearOrder A2] [LinearOrder A2']
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem relabel_extPair_left (e : A1 ↪ A1') (T1 : Set X1) (T2 : Set X2) (p q : ℕ)
    (h : augmentedSubspaceChains Z (A1 ⊕ₗ A2) (prodSub T1 T2) (p + q) ≤
      (augmentedSubspaceChains Z (A1' ⊕ₗ A2) (prodSub T1 T2) (p + q)).comap
        (relabel (sumEmbL e A2) (p + q)))
    (h1 : augmentedSubspaceChains Y1 A1 T1 p ≤
      (augmentedSubspaceChains Y1 A1' T1 p).comap (relabel e p))
    (c1 : PairChain R Y1 A1 X1 T1 p) (c2 : PairChain R Y2 A2 X2 T2 q) :
    pairLift R (relabel (sumEmbL e A2) (p + q)) h (extPair R μ hμ T1 T2 p q c1 c2) =
      extPair R μ hμ T1 T2 p q (pairLift R (relabel e p) h1 c1) c2 := by
  have key : (extPair R μ hμ T1 T2 p q).compr₂ (pairLift R (relabel (sumEmbL e A2) (p + q)) h) =
      (extPair R μ hμ T1 T2 p q).comp (pairLift R (relabel e p) h1) := by
    refine pairChain_ext R _ _ fun a => pairChain_ext R _ _ fun b => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply]
    rw [extPair_tmul, pairLift_tmul, pairLift_tmul, extPair_tmul]
    exact congrArg (fun z => (1 * 1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk z)
      (relabel_extCross_left μ hμ e p q (p + q) a b)
  exact LinearMap.congr_fun₂ key c1 c2

theorem relabel_extPair_right (e : A2 ↪ A2') (T1 : Set X1) (T2 : Set X2) (p q : ℕ)
    (h : augmentedSubspaceChains Z (A1 ⊕ₗ A2) (prodSub T1 T2) (p + q) ≤
      (augmentedSubspaceChains Z (A1 ⊕ₗ A2') (prodSub T1 T2) (p + q)).comap
        (relabel (sumEmbR A1 e) (p + q)))
    (h1 : augmentedSubspaceChains Y2 A2 T2 q ≤
      (augmentedSubspaceChains Y2 A2' T2 q).comap (relabel e q))
    (c1 : PairChain R Y1 A1 X1 T1 p) (c2 : PairChain R Y2 A2 X2 T2 q) :
    pairLift R (relabel (sumEmbR A1 e) (p + q)) h (extPair R μ hμ T1 T2 p q c1 c2) =
      extPair R μ hμ T1 T2 p q c1 (pairLift R (relabel e q) h1 c2) := by
  have key : (extPair R μ hμ T1 T2 p q).compr₂ (pairLift R (relabel (sumEmbR A1 e) (p + q)) h) =
      (extPair R μ hμ T1 T2 p q).compl₂ (pairLift R (relabel e q) h1) := by
    refine pairChain_ext R _ _ fun a => pairChain_ext R _ _ fun b => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply]
    rw [extPair_tmul, pairLift_tmul, pairLift_tmul, extPair_tmul]
    exact congrArg (fun z => (1 * 1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk z)
      (relabel_extCross_right μ hμ e p q (p + q) a b)
  exact LinearMap.congr_fun₂ key c1 c2

/-- Changing the morphism does not change the external product. -/
theorem extCross_congr {ν ν' : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex}
    (hν : ν.Valid) (hν' : ν'.Valid) (e : ν = ν') (p q n : ℕ) (c : augmentedChain Y1 A1 X1 p)
    (c' : augmentedChain Y2 A2 X2 q) :
    extCross ν hν p q n c c' = extCross ν' hν' p q n c c' := by
  subst e
  rfl

/-- A pushforward after crossings composes the maps of spaces. -/
theorem push_pushSpace {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A W1 W2 W3 : Type}
    [TopologicalSpace W1] [TopologicalSpace W2] [TopologicalSpace W3]
    (ψ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hψ : ψ.Valid) {S1 : Set W1} {S2 : Set W2} {S3 : Set W3}
    (θ : C(W1, W2)) (hθ : MapsTo θ S1 S2) (e : C(W2, W3)) (g : C(W1, W3)) (hg : ∀ w, e (θ w) = g w)
    (n : ℕ)
    (h2 : augmentedSubspaceChains Y A S2 n ≤
      (augmentedSubspaceChains Y' A S3 n).comap (augmentedPush Y Y' A W2 W3 ψ e n))
    (h3 : augmentedSubspaceChains Y A S1 n ≤
      (augmentedSubspaceChains Y' A S3 n).comap (augmentedPush Y Y' A W1 W3 ψ g n))
    (z : PairChain R Y A W1 S1 n) :
    pairLift R (augmentedPush Y Y' A W2 W3 ψ e n) h2 (pushSpace R θ hθ n z) =
      pairLift R (augmentedPush Y Y' A W1 W3 ψ g n) h3 z := by
  have key : (pairLift R (augmentedPush Y Y' A W2 W3 ψ e n) h2).comp (pushSpace R θ hθ n) =
      pairLift R (augmentedPush Y Y' A W1 W3 ψ g n) h3 := by
    refine pairChain_ext R _ _ fun m => ?_
    refine congrArg (fun z => (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk z) ?_
    have eg : e.comp θ = g := ContinuousMap.ext hg
    have hc : augmentedPush Y Y' A W1 W3 ψ (e.comp θ) n =
        (augmentedPush Y Y' A W2 W3 ψ e n).comp
          (augmentedPush Y Y A W1 W2 (FaceIndex.Hom.id Y.toFaceIndex) θ n) :=
      augmentedPush_comp (A := A) (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) ψ hψ θ e n
    rw [eg] at hc
    exact (LinearMap.congr_fun hc m).symm
  exact LinearMap.congr_fun key z

variable (μ' : (Y1'.toFaceIndex.prod Y2.toFaceIndex).Hom Z'.toFaceIndex) (hμ' : μ'.Valid)

theorem augmentedPush_extCross_left (φ : Y1.toFaceIndex.Hom Y1'.toFaceIndex) (hφ : φ.Valid)
    (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)
    (hc : ψ.comp μ = μ'.comp (prodHom φ (FaceIndex.Hom.id Y2.toFaceIndex))) (Φ : C(U, V))
    (p q n : ℕ) (c : augmentedChain Y1 A1 U p) (c' : augmentedChain Y2 A2 X2 q) :
    augmentedPush Z Z' (A1 ⊕ₗ A2) (U × X2) (V × X2) ψ (Φ.prodMap (ContinuousMap.id X2)) n
        (extCross μ hμ p q n c c') =
      extCross μ' hμ' p q n (augmentedPush Y1 Y1' A1 U V φ Φ p c) c' := by
  have e1 : augmentedPush Z Z' (A1 ⊕ₗ A2) (U × X2) (V × X2) ψ
        (Φ.prodMap (ContinuousMap.id X2)) n =
      (augmentedPush Z' Z' (A1 ⊕ₗ A2) (U × X2) (V × X2) (FaceIndex.Hom.id Z'.toFaceIndex)
          (Φ.prodMap (ContinuousMap.id X2)) n).comp
        (augmentedPush Z Z' (A1 ⊕ₗ A2) (U × X2) (U × X2) ψ (ContinuousMap.id (U × X2)) n) :=
    augmentedPush_comp (A := A1 ⊕ₗ A2) ψ hψ (FaceIndex.Hom.id Z'.toFaceIndex) (valid_id Z')
      (ContinuousMap.id (U × X2)) (Φ.prodMap (ContinuousMap.id X2)) n
  have e2 : augmentedPush Z Z' (A1 ⊕ₗ A2) (U × X2) (U × X2) ψ (ContinuousMap.id (U × X2)) n
        (extCross μ hμ p q n c c') =
      extCross (ψ.comp μ) (valid_comp hψ hμ) p q n c c' :=
    augmentedPush_extCross μ hμ ψ hψ p q n c c'
  have e3 : augmentedPush Y2 Y2 A2 X2 X2 (FaceIndex.Hom.id Y2.toFaceIndex)
      (ContinuousMap.id X2) q c' = c' :=
    LinearMap.congr_fun (augmentedPush_id (Y := Y2) (A := A2) (X := X2) q) c'
  have e4 := extCross_augmentedPush μ' hμ' φ hφ (FaceIndex.Hom.id Y2.toFaceIndex) (valid_id Y2) Φ
    (ContinuousMap.id X2) p q n c c'
  rw [e3] at e4
  rw [e1, LinearMap.comp_apply, e2, e4]
  exact congrArg _ (extCross_congr _ _ hc p q n c c')

variable (μ'' : (Y1.toFaceIndex.prod Y1'.toFaceIndex).Hom Z'.toFaceIndex) (hμ'' : μ''.Valid)

theorem augmentedPush_extCross_right (φ : Y2.toFaceIndex.Hom Y1'.toFaceIndex) (hφ : φ.Valid)
    (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)
    (hc : ψ.comp μ = μ''.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) φ)) (Φ : C(U, V))
    (p q n : ℕ) (c : augmentedChain Y1 A1 X1 p) (c' : augmentedChain Y2 A2 U q) :
    augmentedPush Z Z' (A1 ⊕ₗ A2) (X1 × U) (X1 × V) ψ ((ContinuousMap.id X1).prodMap Φ) n
        (extCross μ hμ p q n c c') =
      extCross μ'' hμ'' p q n c (augmentedPush Y2 Y1' A2 U V φ Φ q c') := by
  have e1 : augmentedPush Z Z' (A1 ⊕ₗ A2) (X1 × U) (X1 × V) ψ
        ((ContinuousMap.id X1).prodMap Φ) n =
      (augmentedPush Z' Z' (A1 ⊕ₗ A2) (X1 × U) (X1 × V) (FaceIndex.Hom.id Z'.toFaceIndex)
          ((ContinuousMap.id X1).prodMap Φ) n).comp
        (augmentedPush Z Z' (A1 ⊕ₗ A2) (X1 × U) (X1 × U) ψ (ContinuousMap.id (X1 × U)) n) :=
    augmentedPush_comp (A := A1 ⊕ₗ A2) ψ hψ (FaceIndex.Hom.id Z'.toFaceIndex) (valid_id Z')
      (ContinuousMap.id (X1 × U)) ((ContinuousMap.id X1).prodMap Φ) n
  have e2 : augmentedPush Z Z' (A1 ⊕ₗ A2) (X1 × U) (X1 × U) ψ (ContinuousMap.id (X1 × U)) n
        (extCross μ hμ p q n c c') =
      extCross (ψ.comp μ) (valid_comp hψ hμ) p q n c c' :=
    augmentedPush_extCross μ hμ ψ hψ p q n c c'
  have e3 : augmentedPush Y1 Y1 A1 X1 X1 (FaceIndex.Hom.id Y1.toFaceIndex)
      (ContinuousMap.id X1) p c = c :=
    LinearMap.congr_fun (augmentedPush_id (Y := Y1) (A := A1) (X := X1) p) c
  have e4 := extCross_augmentedPush μ'' hμ'' (FaceIndex.Hom.id Y1.toFaceIndex) (valid_id Y1) φ hφ
    (ContinuousMap.id X1) Φ p q n c c'
  rw [e3] at e4
  rw [e1, LinearMap.comp_apply, e2, e4]
  exact congrArg _ (extCross_congr _ _ hc p q n c c')

end Pair

section PushPair

variable (R : Type) [CommRing R] {I1 I1' I2 K K' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'}
  {Y2 : MFSet I2} {Z : MFSet K} {Z' : MFSet K'} {A1 A2 U V X1 X2 : Type}
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X1] [TopologicalSpace X2]
  [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
  (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)

include hψ

theorem push_extPair_left (μ' : (Y1'.toFaceIndex.prod Y2.toFaceIndex).Hom Z'.toFaceIndex)
    (hμ' : μ'.Valid) (φ : Y1.toFaceIndex.Hom Y1'.toFaceIndex) (hφ : φ.Valid)
    (hc : ψ.comp μ = μ'.comp (prodHom φ (FaceIndex.Hom.id Y2.toFaceIndex))) (Φ : C(U, V))
    {S1 : Set U} {S1' : Set V} {T2 : Set X2} (p q : ℕ)
    (h : augmentedSubspaceChains Z (A1 ⊕ₗ A2) (prodSub S1 T2) (p + q) ≤
      (augmentedSubspaceChains Z' (A1 ⊕ₗ A2) (prodSub S1' T2) (p + q)).comap
        (augmentedPush Z Z' (A1 ⊕ₗ A2) (U × X2) (V × X2) ψ
          (Φ.prodMap (ContinuousMap.id X2)) (p + q)))
    (h1 : augmentedSubspaceChains Y1 A1 S1 p ≤
      (augmentedSubspaceChains Y1' A1 S1' p).comap (augmentedPush Y1 Y1' A1 U V φ Φ p))
    (c1 : PairChain R Y1 A1 U S1 p) (c2 : PairChain R Y2 A2 X2 T2 q) :
    pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) (U × X2) (V × X2) ψ
          (Φ.prodMap (ContinuousMap.id X2)) (p + q)) h (extPair R μ hμ S1 T2 p q c1 c2) =
      extPair R μ' hμ' S1' T2 p q (pairLift R (augmentedPush Y1 Y1' A1 U V φ Φ p) h1 c1) c2 := by
  have key : (extPair R μ hμ S1 T2 p q).compr₂
        (pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) (U × X2) (V × X2) ψ
          (Φ.prodMap (ContinuousMap.id X2)) (p + q)) h) =
      (extPair R μ' hμ' S1' T2 p q).comp
        (pairLift R (augmentedPush Y1 Y1' A1 U V φ Φ p) h1) := by
    refine pairChain_ext R _ _ fun a => pairChain_ext R _ _ fun b => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply]
    rw [extPair_tmul, pairLift_tmul, pairLift_tmul, extPair_tmul]
    exact congrArg (fun z => (1 * 1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk z)
      (augmentedPush_extCross_left μ hμ μ' hμ' φ hφ ψ hψ hc Φ p q (p + q) a b)
  exact LinearMap.congr_fun₂ key c1 c2

theorem push_extPair_right (μ' : (Y1.toFaceIndex.prod Y1'.toFaceIndex).Hom Z'.toFaceIndex)
    (hμ' : μ'.Valid) (φ : Y2.toFaceIndex.Hom Y1'.toFaceIndex) (hφ : φ.Valid)
    (hc : ψ.comp μ = μ'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) φ)) (Φ : C(U, V))
    {T1 : Set X1} {S2 : Set U} {S2' : Set V} (p q : ℕ)
    (h : augmentedSubspaceChains Z (A1 ⊕ₗ A2) (prodSub T1 S2) (p + q) ≤
      (augmentedSubspaceChains Z' (A1 ⊕ₗ A2) (prodSub T1 S2') (p + q)).comap
        (augmentedPush Z Z' (A1 ⊕ₗ A2) (X1 × U) (X1 × V) ψ
          ((ContinuousMap.id X1).prodMap Φ) (p + q)))
    (h1 : augmentedSubspaceChains Y2 A2 S2 q ≤
      (augmentedSubspaceChains Y1' A2 S2' q).comap (augmentedPush Y2 Y1' A2 U V φ Φ q))
    (c1 : PairChain R Y1 A1 X1 T1 p) (c2 : PairChain R Y2 A2 U S2 q) :
    pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) (X1 × U) (X1 × V) ψ
          ((ContinuousMap.id X1).prodMap Φ) (p + q)) h (extPair R μ hμ T1 S2 p q c1 c2) =
      extPair R μ' hμ' T1 S2' p q c1 (pairLift R (augmentedPush Y2 Y1' A2 U V φ Φ q) h1 c2) := by
  have key : (extPair R μ hμ T1 S2 p q).compr₂
        (pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) (X1 × U) (X1 × V) ψ
          ((ContinuousMap.id X1).prodMap Φ) (p + q)) h) =
      (extPair R μ' hμ' T1 S2' p q).compl₂
        (pairLift R (augmentedPush Y2 Y1' A2 U V φ Φ q) h1) := by
    refine pairChain_ext R _ _ fun a => pairChain_ext R _ _ fun b => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply]
    rw [extPair_tmul, pairLift_tmul, pairLift_tmul, extPair_tmul]
    exact congrArg (fun z => (1 * 1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk z)
      (augmentedPush_extCross_right μ hμ μ' hμ' φ hφ ψ hψ hc Φ p q (p + q) a b)
  exact LinearMap.congr_fun₂ key c1 c2

end PushPair

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

end

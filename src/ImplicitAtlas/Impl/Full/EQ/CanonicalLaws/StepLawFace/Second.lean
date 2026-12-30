import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Exchange

/-!
Exchanging one crossing on the second factor with the external product (Pardon §6.2, §7.3):
`c₁ × c₂` crossed with a seed at an index of the second factor is the product of `c₁` with the
crossed `c₂`, without any sign.
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

open Classical
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularPairProj singularChain)
open ImplicitAtlas.Full.HA.SmallChains (Pt single)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration (xfer xfer_tmul pairChain_ext
  pushSpace_comp crossRel_natural crossChain_single mapsTo_prod_id assocE lineCast_eq
  lineDeg_prodDual dualTr_refl')
open ImplicitAtlas.Full.FA.CycleProduct (dualTr prodDual_tr prodDual_assoc)
open ImplicitAtlas.Full.VA.ExteriorDual (prodDual)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- `(x, (y, e)) ↦ ((x, y), e)`. -/
def assocMap (X Y E : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] :
    C(X × (Y × E), (X × Y) × E) :=
  ⟨fun p => ((p.1, p.2.1), p.2.2),
    (continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).prod_mk
      (continuous_snd.comp continuous_snd)⟩

/-! ### Generators -/

section Gen

variable {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K}
  {A1 A2 X1 X2 E : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace E]
  [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem plugK_extK_inr (k1 : A1 →₀ ℕ) (k2 : A2 →₀ ℕ) (b : A2) (N : ℕ) :
    plugK (extK k1 k2) (toLex (Sum.inr b)) N = extK k1 (plugK k2 b N) := by
  refine Finsupp.ext fun c => ?_
  obtain ⟨c, rfl⟩ := toLex.surjective c
  cases c with
  | inl a => rw [plugK_ne _ _ _ (toLex.injective.ne Sum.inl_ne_inr), extK_inl, extK_inl]
  | inr b' =>
    by_cases h : b' = b
    · subst h
      rw [plugK_same, extK_inr, plugK_same]
    · rw [plugK_ne _ _ _ (toLex.injective.ne (Sum.inr_injective.ne h)), extK_inr, extK_inr,
        plugK_ne _ _ _ h]

theorem atLeast_extK_inr (k1 : A1 →₀ ℕ) (k2 : A2 →₀ ℕ) (b : A2) :
    atLeast (extK k1 k2) (toLex (Sum.inr b)) = atLeast k2 b := by
  unfold atLeast
  rw [Finset.sum_filter, sum_extK_support, Finset.sum_filter]
  have h1 : ∑ a ∈ k1.support, (if (toLex (Sum.inr b) : A1 ⊕ₗ A2) ≤ toLex (Sum.inl a) then
      extK k1 k2 (toLex (Sum.inl a)) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => if_neg Sum.Lex.not_inr_le_inl
  rw [h1, Nat.zero_add]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp only [Sum.Lex.inr_le_inr_iff, extK_inr]

/-- Substitution into the second factor of a generator, then product, on generators. -/
theorem push_extCross_plug_right (g1 : AugmentedGen Y1 A1 X1) (g2 : AugmentedGen Y2 A2 X2)
    (b : A2) {p q m N : ℕ} (hg1 : AugmentedGen.degree Y1 A1 g1 = p)
    (hg2 : AugmentedGen.degree Y2 A2 g2 = q)
    (c : singularChain ℤ (Pt (g2.k b) × E) (g2.k b + m))
    (o1 : AugmentedOr Y1 A1 X1 g1) (o2 : AugmentedOr Y2 A2 X2 g2) :
    augmentedPush Z Z (A1 ⊕ₗ A2) (X1 × (X2 × E)) ((X1 × X2) × E)
        (FaceIndex.Hom.id Z.toFaceIndex) (assocMap X1 X2 E) N
        (extCross μ hμ p (q + m) N (augGen p g1 o1) (plug b (q + m) g2 (p := g2.k b) rfl c o2)) =
      (-1 : ℤ) ^ ((g1.k.sum (fun _ n => n)) * (Y2.toFaceIndex.obj g2.i).topDim) •
        plug (toLex (Sum.inr b)) N (extG μ hμ g1 g2) (p := g2.k b) rfl c
          (extOr μ hμ g1.i g2.i (o1 ⊗ₜ[ℤ] o2)) := by
  suffices h : augmentedPush Z Z (A1 ⊕ₗ A2) (X1 × (X2 × E)) ((X1 × X2) × E)
        (FaceIndex.Hom.id Z.toFaceIndex) (assocMap X1 X2 E) N ∘ₗ
      extCross μ hμ p (q + m) N (augGen p g1 o1) ∘ₗ
      (plug (E := E) (N := g2.k b + m) b (q + m) g2 (p := g2.k b) rfl).flip o2 =
    (-1 : ℤ) ^ ((g1.k.sum (fun _ n => n)) * (Y2.toFaceIndex.obj g2.i).topDim) •
      (plug (E := E) (N := g2.k b + m) (toLex (Sum.inr b)) N (extG μ hμ g1 g2) (p := g2.k b)
        rfl).flip (extOr μ hμ g1.i g2.i (o1 ⊗ₜ[ℤ] o2)) from LinearMap.congr_fun h c
  refine chain_hom_ext _ _ fun ρ => ?_
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, plug_single]
  have hd : AugmentedGen.degree Y2 A2 (plugGen b g2 (p := g2.k b) rfl ρ) = q + m := by
    have h := degree_plugGen b g2 (p := g2.k b) (N := g2.k b + m) rfl ρ
    omega
  rw [extCross_augGen μ hμ p (q + m) N g1 hg1 o1 _ hd o2, extGen_apply, map_smul,
    augmentedPush_augGen (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z), pushOr_id]
  have hsgn : extSign g1 (plugGen b g2 (p := g2.k b) rfl ρ) =
      (-1 : ℤ) ^ ((g1.k.sum (fun _ n => n)) * (Y2.toFaceIndex.obj g2.i).topDim) := rfl
  rw [hsgn]
  refine congrArg (fun t => (-1 : ℤ) ^ ((g1.k.sum (fun _ n => n)) *
    (Y2.toFaceIndex.obj g2.i).topDim) • t) ?_
  refine augGen_congr (plugK_extK_inr g1.k g2.k b (g2.k b + m)).symm (fun u w w' hw => ?_) _
  have e3 : mfSimplexCast (plugK_same g2.k b (g2.k b + m))
        (w (toLex (Sum.inr b)) : mfSimplex (plugK g2.k b (g2.k b + m) b)) =
      mfSimplexCast (plugK_same (extK g1.k g2.k) (toLex (Sum.inr b)) (g2.k b + m))
        (w' (toLex (Sum.inr b))) := by
    apply sval_injective
    rw [sval_cast, sval_cast]
    exact hw _
  have e2 : plugOld g2.k b (p := g2.k b) rfl (ContinuousMap.fst.comp ρ)
        (fun b' => (w (toLex (Sum.inr b')) : mfSimplex (plugK g2.k b (g2.k b + m) b'))) =
      fun b' => (plugOld (extK g1.k g2.k) (toLex (Sum.inr b)) (p := g2.k b) rfl
        (ContinuousMap.fst.comp ρ) w' (toLex (Sum.inr b')) : mfSimplex (g2.k b')) := by
    funext b'
    apply sval_injective
    by_cases h : b' = b
    · subst h
      erw [sval_plugOld_same, sval_plugOld_same, e3]
    · erw [sval_plugOld_ne _ _ _ _ _ h,
        sval_plugOld_ne _ _ _ _ _ (toLex.injective.ne (Sum.inr_injective.ne h))]
      exact hw _
  have e1 : (fun a => (w (toLex (Sum.inl a)) : mfSimplex (g1.k a))) =
      fun a => (plugOld (extK g1.k g2.k) (toLex (Sum.inr b)) (p := g2.k b) rfl
        (ContinuousMap.fst.comp ρ) w' (toLex (Sum.inl a)) : mfSimplex (g1.k a)) := by
    funext a
    apply sval_injective
    erw [sval_plugOld_ne _ _ _ _ _ (toLex.injective.ne Sum.inl_ne_inr)]
    exact hw _
  show (((g1.f (((μ.cellMap (g1.i, g2.i)).symm u).1,
            fun a => (w (toLex (Sum.inl a)) : mfSimplex (g1.k a))),
          g2.f (((μ.cellMap (g1.i, g2.i)).symm u).2,
            plugOld g2.k b (p := g2.k b) rfl (ContinuousMap.fst.comp ρ)
              (fun b' => (w (toLex (Sum.inr b')) : mfSimplex (plugK g2.k b (g2.k b + m) b'))))),
        (ρ (toPt (g2.k b + m) (mfSimplexCast (plugK_same g2.k b (g2.k b + m))
          (w (toLex (Sum.inr b)) : mfSimplex (plugK g2.k b (g2.k b + m) b))))).2) :
          (X1 × X2) × E) =
      ((g1.f (((μ.cellMap (g1.i, g2.i)).symm u).1,
            fun a => (plugOld (extK g1.k g2.k) (toLex (Sum.inr b)) (p := g2.k b) rfl
              (ContinuousMap.fst.comp ρ) w' (toLex (Sum.inl a)) : mfSimplex (g1.k a))),
          g2.f (((μ.cellMap (g1.i, g2.i)).symm u).2,
            fun b' => (plugOld (extK g1.k g2.k) (toLex (Sum.inr b)) (p := g2.k b) rfl
              (ContinuousMap.fst.comp ρ) w' (toLex (Sum.inr b')) : mfSimplex (g2.k b')))),
        (ρ (toPt (g2.k b + m)
          (mfSimplexCast (plugK_same (extK g1.k g2.k) (toLex (Sum.inr b)) (g2.k b + m))
            (w' (toLex (Sum.inr b)))))).2)
  rw [e1, e2, e3]

/-- **The exchange on augmented chains, second factor.** -/
theorem augmentedCross_extCross_right (b : A2) (p q N : ℕ) {m : ℕ} (τ : singularChain ℤ E m)
    (x : augmentedChain Y1 A1 X1 p) (y : augmentedChain Y2 A2 X2 q) :
    augmentedCross (Y := Z) (toLex (Sum.inr b)) (p + q) N τ (extCross μ hμ p q (p + q) x y) =
      augmentedPush Z Z (A1 ⊕ₗ A2) (X1 × (X2 × E)) ((X1 × X2) × E)
        (FaceIndex.Hom.id Z.toFaceIndex) (assocMap X1 X2 E) N
        (extCross μ hμ p (q + m) N x (augmentedCross (Y := Y2) b q (q + m) τ y)) := by
  have key : (extCross μ hμ p q (p + q)).compr₂
        (augmentedCross (Y := Z) (toLex (Sum.inr b)) (p + q) N τ) =
      ((extCross μ hμ p (q + m) N).compl₂
        (augmentedCross (Y := Y2) b q (q + m) τ)).compr₂
        (augmentedPush Z Z (A1 ⊕ₗ A2) (X1 × (X2 × E)) ((X1 × X2) × E)
          (FaceIndex.Hom.id Z.toFaceIndex) (assocMap X1 X2 E) N) := by
    refine augChain_bilinear_ext _ _ fun g1 o1 hg1 g2 o2 hg2 => ?_
    have hdeg : AugmentedGen.degree Z (A1 ⊕ₗ A2) (extG μ hμ g1 g2) = p + q := by
      rw [degree_extG, hg1, hg2]
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply]
    rw [extCross_augGen μ hμ _ _ _ g1 hg1 o1 g2 hg2 o2, extGen_apply, map_smul,
      augmentedCross_augGen _ _ _ τ (extG μ hμ g1 g2) hdeg,
      augmentedCross_augGen b q (q + m) τ g2 hg2,
      crossGen_eq (toLex (Sum.inr b)) N (extG μ hμ g1 g2) (p := g2.k b) rfl τ,
      crossGen_eq b (q + m) g2 (p := g2.k b) rfl τ]
    simp only [LinearMap.smul_apply, map_smul]
    rw [push_extCross_plug_right μ hμ g1 g2 b hg1 hg2 (ezChain (g2.k b) m τ) o1 o2]
    simp only [smul_smul]
    congr 1
    unfold extSign crossSign
    rw [show (extG μ hμ g1 g2).k = extK g1.k g2.k from rfl, atLeast_extK_inr]
    exact mul_comm _ _
  exact LinearMap.congr_fun₂ key x y

end Gen

/-! ### Pair chains and orientation lines -/

section Pair

variable (R : Type) [CommRing R] {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K}
  {A1 A2 X1 X2 : Type} [TopologicalSpace X1] [TopologicalSpace X2]
  [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem mapsTo_assocMap (T1 : Set X1) (T2 : Set X2) (E : ObsSpace) :
    MapsTo (assocMap X1 X2 E.V) (prodSub T1 (crossSub T2 E)) (crossSub (prodSub T1 T2) E) := by
  intro p hp
  have h : p.1 ∈ T1 ∨ (p.2.1 ∈ T2 ∨ p.2.2 ≠ 0) := by
    simpa [prodSub, crossSub] using hp
  have : (p.1 ∈ T1 ∨ p.2.1 ∈ T2) ∨ p.2.2 ≠ 0 := by tauto
  simpa [prodSub, crossSub, assocMap] using this

theorem crossSimplex_extPair_right (b : A2) (E : ObsSpace) (T1 : Set X1) (T2 : Set X2) (p q : ℕ)
    (h : p + (q + E.dim) = p + q + E.dim) (σ : C(Pt E.dim, E.V))
    (c1 : PairChain R Y1 A1 X1 T1 p) (c2 : PairChain R Y2 A2 X2 T2 q) :
    crossSimplex R (Y := Z) (toLex (Sum.inr b) : A1 ⊕ₗ A2) E (prodSub T1 T2) (p + q) σ
        (extPair R μ hμ T1 T2 p q c1 c2) =
      pushSpace R (assocMap X1 X2 E.V) (mapsTo_assocMap T1 T2 E) (p + q + E.dim)
        (pairCast R h (extPair R μ hμ T1 (crossSub T2 E) p (q + E.dim) c1
          (crossSimplex R (Y := Y2) b E T2 q σ c2))) := by
  have key : (extPair R μ hμ T1 T2 p q).compr₂
        (crossSimplex R (Y := Z) (toLex (Sum.inr b) : A1 ⊕ₗ A2) E (prodSub T1 T2) (p + q) σ) =
      ((extPair R μ hμ T1 (crossSub T2 E) p (q + E.dim)).compl₂
        (crossSimplex R (Y := Y2) b E T2 q σ)).compr₂
        (pushSpace R (assocMap X1 X2 E.V) (mapsTo_assocMap T1 T2 E) (p + q + E.dim) ∘ₗ
          (pairCast R h).toLinearMap) := by
    refine pairChain_ext R _ _ fun m1 => pairChain_ext R _ _ fun m2 => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [extPair_tmul]
    change ((1 * 1 : R)) ⊗ₜ[ℤ] Submodule.Quotient.mk
          (augmentedCross (Y := Z) (toLex (Sum.inr b)) (p + q) (p + q + E.dim)
            (single ℤ σ 1) (extCross μ hμ p q (p + q) m1 m2)) =
          pushSpace R (assocMap X1 X2 E.V) (mapsTo_assocMap T1 T2 E) (p + q + E.dim)
            (pairCast R h (extPair R μ hμ T1 (crossSub T2 E) p (q + E.dim)
              ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk m1)
              ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
                (augmentedCross (Y := Y2) b q (q + E.dim) (single ℤ σ 1) m2))))
    rw [pairCast_extPair_mk]
    change _ = ((1 * 1 : R)) ⊗ₜ[ℤ] Submodule.Quotient.mk
      (augmentedPush Z Z (A1 ⊕ₗ A2) (X1 × (X2 × E.V)) ((X1 × X2) × E.V)
        (FaceIndex.Hom.id Z.toFaceIndex) (assocMap X1 X2 E.V) (p + q + E.dim)
        (extCross μ hμ p (q + E.dim) (p + q + E.dim) m1
          (augmentedCross (Y := Y2) b q (q + E.dim) (single ℤ σ 1) m2)))
    rw [augmentedCross_extCross_right μ hμ b p q (p + q + E.dim) (single ℤ σ 1) m1 m2]
  exact LinearMap.congr_fun₂ key c1 c2

theorem crossRel_extPair_right (b : A2) (E : ObsSpace) (T1 : Set X1) (T2 : Set X2) (p q : ℕ)
    (h : p + (q + E.dim) = p + q + E.dim)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X E.dim)
    (c1 : PairChain R Y1 A1 X1 T1 p) (c2 : PairChain R Y2 A2 X2 T2 q) :
    crossRel R (Y := Z) (toLex (Sum.inr b) : A1 ⊕ₗ A2) E (prodSub T1 T2) (p + q) z
        (extPair R μ hμ T1 T2 p q c1 c2) =
      pushSpace R (assocMap X1 X2 E.V) (mapsTo_assocMap T1 T2 E) (p + q + E.dim)
        (pairCast R h (extPair R μ hμ T1 (crossSub T2 E) p (q + E.dim) c1
          (crossRel R (Y := Y2) b E T2 q z c2))) := by
  obtain ⟨τ, rfl⟩ : ∃ τ, (((singularPairProj R ({0}ᶜ : Set E.V)).f E.dim).hom) τ = z :=
    ImplicitAtlas.Full.HA.singularPairProj_surjective R ({0}ᶜ : Set E.V) E.dim z
  rw [crossRel_proj, crossRel_proj]
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R E.dim
    (P := fun τ => crossChain R (Y := Z) (toLex (Sum.inr b) : A1 ⊕ₗ A2) E (prodSub T1 T2) (p + q) τ
        (extPair R μ hμ T1 T2 p q c1 c2) =
        pushSpace R (assocMap X1 X2 E.V) (mapsTo_assocMap T1 T2 E) (p + q + E.dim)
          (pairCast R h (extPair R μ hμ T1 (crossSub T2 E) p (q + E.dim) c1
            (crossChain R (Y := Y2) b E T2 q τ c2)))) ?_ ?_ ?_ τ
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  · intro σ r
    rw [crossChain_single, crossChain_single, crossSimplex_extPair_right R μ hμ b E T1 T2 p q h]
    simp only [map_smul, LinearMap.smul_apply]

/-- `(x, (y, e)) ↦ (θ (x, y), e)`. -/
def liftMapR {W : Type} [TopologicalSpace W] (θ : C(X1 × X2, W)) (E : ObsSpace) :
    C(X1 × (X2 × E.V), W × E.V) :=
  (θ.prodMap (ContinuousMap.id E.V)).comp (assocMap X1 X2 E.V)

theorem mapsTo_liftMapR (T1 : Set X1) (T2 : Set X2) {W : Type} [TopologicalSpace W] (T : Set W)
    (θ : C(X1 × X2, W)) (hθ : MapsTo θ (prodSub T1 T2) T) (E : ObsSpace) :
    MapsTo (liftMapR θ E) (prodSub T1 (crossSub T2 E)) (crossSub T E) :=
  (mapsTo_prod_id θ hθ E).comp (mapsTo_assocMap T1 T2 E)

/-- **Associativity of the product of lines.** -/
theorem lineMul_assoc (F1 F2 E : ObsSpace)
    (ω : (F1.prod (F2.prod E)).V ≃L[ℝ] ((F1.prod F2).prod E).V)
    (hω : ∀ x a b, ω (x, (a, b)) = ((x, a), b)) (l1 : Line R F1) (l2 : Line R F2)
    (u : Line R E) :
    lineCast R (F1.prod (F2.prod E)) ((F1.prod F2).prod E) ω
        (lineMul R F1 (F2.prod E) l1 (lineMul R F2 E l2 u)) =
      lineMul R (F1.prod F2) E (lineMul R F1 F2 l1 l2) u := by
  have hn : F1.dim + (F2.dim + E.dim) = F1.dim + F2.dim + E.dim := by omega
  have ht : Module.finrank ℝ (F2.V × E.V) = F2.dim + E.dim := (F2.prod E).finrank_eq
  set w := prodDual R (ContinuousLinearEquiv.refl ℝ (F2.V × E.V)) F2.dim E.dim
    (F2.dim + E.dim) rfl F2.finrank_eq E.finrank_eq l2 u with hw
  have hL : lineCast R (F1.prod (F2.prod E)) ((F1.prod F2).prod E) ω
        (lineMul R F1 (F2.prod E) l1 (lineMul R F2 E l2 u)) =
      dualTr R ω (F1.dim + F2.dim + E.dim)
        (prodDual R (ContinuousLinearEquiv.refl ℝ (F1.V × (F2.V × E.V))) F1.dim
          (F2.dim + E.dim) (F1.dim + F2.dim + E.dim) hn F1.finrank_eq ht l1 w) := by
    rw [lineCast_eq]
    refine congrArg (dualTr R ω (F1.dim + F2.dim + E.dim)) ?_
    exact lineDeg_prodDual R (F1.prod (F2.prod E))
      (ContinuousLinearEquiv.refl ℝ (F1.V × (F2.V × E.V))) F1.dim (F2.dim + E.dim)
      (F1.dim + (F2.dim + E.dim)) (F1.dim + F2.dim + E.dim) rfl hn F1.finrank_eq ht l1 w
  have hR : lineMul R (F1.prod F2) E (lineMul R F1 F2 l1 l2) u =
      prodDual R (assocE F1.V F2.V E.V) F1.dim (F2.dim + E.dim) (F1.dim + F2.dim + E.dim) hn
        F1.finrank_eq ht l1 w :=
    prodDual_assoc R (ContinuousLinearEquiv.refl ℝ (F1.V × F2.V))
      (ContinuousLinearEquiv.refl ℝ ((F1.V × F2.V) × E.V))
      (ContinuousLinearEquiv.refl ℝ (F2.V × E.V)) (assocE F1.V F2.V E.V) (fun _ _ _ => rfl)
      F1.dim F2.dim E.dim (F1.dim + F2.dim) (F2.dim + E.dim) (F1.dim + F2.dim + E.dim) rfl rfl
      rfl hn F1.finrank_eq F2.finrank_eq E.finrank_eq (F1.prod F2).finrank_eq ht l1 l2 u
  have htr := prodDual_tr R (ContinuousLinearEquiv.refl ℝ (F1.V × (F2.V × E.V)))
    (assocE F1.V F2.V E.V) (ContinuousLinearEquiv.refl ℝ F1.V)
    (ContinuousLinearEquiv.refl ℝ (F2.V × E.V)) ω (fun x p => hω x p.1 p.2) F1.dim
    (F2.dim + E.dim) (F1.dim + F2.dim + E.dim) hn F1.finrank_eq ht F1.finrank_eq ht l1 w
  rw [dualTr_refl', dualTr_refl'] at htr
  rw [hL, hR]
  exact htr.symm

/-- **The exchange for one crossing on the second factor, with its orientation lines.** -/
theorem step_xfer_prodPre_right (b : A2) (E : ObsSpace) (T1 : Set X1) (T2 : Set X2) {W : Type}
    [TopologicalSpace W] (T : Set W) (θ : C(X1 × X2, W)) (hθ : MapsTo θ (prodSub T1 T2) T)
    (F1 F2 G : ObsSpace) (ρ : (F1.prod F2).V ≃L[ℝ] G.V) (p q n : ℕ) (h : p + q = n)
    (h' : p + (q + E.dim) = n + E.dim)
    (s : ImplicitAtlas.Full.FA.CycleProduct.Top R E.V E.dim)
    (x1 : PairChain R Y1 A1 X1 T1 p ⊗[R] Line R F1)
    (x2 : PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2) :
    step R (Y := Z) (toLex (Sum.inr b) : A1 ⊕ₗ A2) E T n G s
        (xfer R h θ hθ ρ (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2))) =
      xfer R (F := F1.prod (F2.prod E)) (F' := G.prod E) h' (liftMapR θ E)
        (mapsTo_liftMapR T1 T2 T θ hθ E)
        ((assocE F1.V F2.V E.V).trans (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V)))
        (prodPre R μ hμ T1 (crossSub T2 E) p (q + E.dim) F1 (F2.prod E)
          (x1 ⊗ₜ[R] step R (Y := Y2) b E T2 q F2 s x2)) := by
  subst h
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hs, ht]
  | tmul z u =>
    induction x1 using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul c1 l1 =>
      induction x2 using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul c2 l2 =>
        rw [step_tmul, prodPre_tmul, xfer_tmul, step_tmul, prodPre_tmul, xfer_tmul, pairCast_rfl,
          LinearEquiv.refl_apply]
        have hchain : crossRel R (Y := Z) (toLex (Sum.inr b) : A1 ⊕ₗ A2) E T (p + q) z
              (pushSpace R θ hθ (p + q) (extPair R μ hμ T1 T2 p q c1 c2)) =
            pushSpace R (liftMapR θ E) (mapsTo_liftMapR T1 T2 T θ hθ E) (p + q + E.dim)
              (pairCast R h' (extPair R μ hμ T1 (crossSub T2 E) p (q + E.dim) c1
                (crossRel R (Y := Y2) b E T2 q z c2))) := by
          rw [← crossRel_natural R (toLex (Sum.inr b) : A1 ⊕ₗ A2) E θ hθ (p + q) z,
            crossRel_extPair_right R μ hμ b E T1 T2 p q h' z c1 c2, pushSpace_comp]
          rfl
        have hline : lineCast R (F1.prod (F2.prod E)) (G.prod E)
              ((assocE F1.V F2.V E.V).trans (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V)))
              (lineMul R F1 (F2.prod E) l1 (lineMul R F2 E l2 u)) =
            lineMul R G E (lineCast R (F1.prod F2) G ρ (lineMul R F1 F2 l1 l2)) u := by
          rw [ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.lineCast_trans R
              (F1.prod (F2.prod E)) ((F1.prod F2).prod E) (G.prod E)
              (assocE F1.V F2.V E.V) (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V)),
            lineMul_assoc R F1 F2 E (assocE F1.V F2.V E.V) (fun _ _ _ => rfl) l1 l2 u,
            ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.lineCast_lineMul R
              (F1.prod F2) E G E ρ (ContinuousLinearEquiv.refl ℝ E.V),
            lineCast_refl, LinearMap.id_apply]
        rw [hchain, hline]

end Pair

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

end

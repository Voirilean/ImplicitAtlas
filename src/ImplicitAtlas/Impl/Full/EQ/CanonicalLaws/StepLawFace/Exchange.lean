import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ExternalNatural
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.Basic

/-!
Exchanging one crossing on the first factor with the external product (Pardon §6.2, §7.3):
`c₁ × c₂` crossed with a seed at an index of the first factor is, up to the sign
`(-1)^(d·(q + dim F₂))`, the product of the crossed `c₁` with `c₂`.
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
  pushSpace_comp crossRel_natural lineMul_exchange crossChain_single mapsTo_prod_id)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- `((x, e), y) ↦ ((x, y), e)`. -/
def swapMap (X E Y : Type) [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y] :
    C((X × E) × Y, (X × Y) × E) :=
  ⟨fun p => ((p.1.1, p.2), p.1.2),
    ((continuous_fst.comp continuous_fst).prod_mk continuous_snd).prod_mk
      (continuous_snd.comp continuous_fst)⟩

/-- `((u, v), w) ↦ ((u, w), v)`. -/
def swapRight (U V W : Type) [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module ℝ U]
    [Module ℝ V] [Module ℝ W] [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W] :
    ((U × V) × W) ≃L[ℝ] (U × W) × V where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_fst).prod_mk continuous_snd).prod_mk
    (continuous_snd.comp continuous_fst)
  continuous_invFun := ((continuous_fst.comp continuous_fst).prod_mk continuous_snd).prod_mk
    (continuous_snd.comp continuous_fst)

/-! ### Generators -/

section Gen

variable {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K}
  {A1 A2 X1 X2 E : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace E]
  [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem plugK_extK_inl (k1 : A1 →₀ ℕ) (k2 : A2 →₀ ℕ) (a : A1) (N : ℕ) :
    plugK (extK k1 k2) (toLex (Sum.inl a)) N = extK (plugK k1 a N) k2 := by
  refine Finsupp.ext fun c => ?_
  obtain ⟨c, rfl⟩ := toLex.surjective c
  cases c with
  | inl a' =>
    by_cases h : a' = a
    · subst h
      rw [plugK_same, extK_inl, plugK_same]
    · rw [plugK_ne _ _ _ (toLex.injective.ne (Sum.inl_injective.ne h)), extK_inl, extK_inl,
        plugK_ne _ _ _ h]
  | inr b => rw [plugK_ne _ _ _ (toLex.injective.ne Sum.inr_ne_inl), extK_inr, extK_inr]

theorem atLeast_extK_inl (k1 : A1 →₀ ℕ) (k2 : A2 →₀ ℕ) (a : A1) :
    atLeast (extK k1 k2) (toLex (Sum.inl a)) = atLeast k1 a + k2.sum (fun _ n => n) := by
  unfold atLeast
  rw [Finset.sum_filter, sum_extK_support, Finset.sum_filter]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a' _ => ?_)
    (Finset.sum_congr rfl fun b _ => ?_)
  · simp only [Sum.Lex.inl_le_inl_iff, extK_inl]
  · rw [if_pos (Sum.Lex.inl_le_inr a b), extK_inr]

/-- Substitution into a factor of the first generator, then product, on generators. -/
theorem push_extCross_plug (g1 : AugmentedGen Y1 A1 X1) (g2 : AugmentedGen Y2 A2 X2) (a : A1)
    {p q m N : ℕ} (hg1 : AugmentedGen.degree Y1 A1 g1 = p)
    (hg2 : AugmentedGen.degree Y2 A2 g2 = q)
    (c : singularChain ℤ (Pt (g1.k a) × E) (g1.k a + m))
    (o1 : AugmentedOr Y1 A1 X1 g1) (o2 : AugmentedOr Y2 A2 X2 g2) :
    augmentedPush Z Z (A1 ⊕ₗ A2) ((X1 × E) × X2) ((X1 × X2) × E)
        (FaceIndex.Hom.id Z.toFaceIndex) (swapMap X1 E X2) N
        (extCross μ hμ (p + m) q N (plug a (p + m) g1 (p := g1.k a) rfl c o1) (augGen q g2 o2)) =
      (-1 : ℤ) ^ ((g1.k.sum (fun _ n => n) + m) * (Y2.toFaceIndex.obj g2.i).topDim) •
        plug (toLex (Sum.inl a)) N (extG μ hμ g1 g2) (p := g1.k a) rfl c
          (extOr μ hμ g1.i g2.i (o1 ⊗ₜ[ℤ] o2)) := by
  suffices h : augmentedPush Z Z (A1 ⊕ₗ A2) ((X1 × E) × X2) ((X1 × X2) × E)
        (FaceIndex.Hom.id Z.toFaceIndex) (swapMap X1 E X2) N ∘ₗ
      (extCross μ hμ (p + m) q N).flip (augGen q g2 o2) ∘ₗ
      (plug (E := E) (N := g1.k a + m) a (p + m) g1 (p := g1.k a) rfl).flip o1 =
    (-1 : ℤ) ^ ((g1.k.sum (fun _ n => n) + m) * (Y2.toFaceIndex.obj g2.i).topDim) •
      (plug (E := E) (N := g1.k a + m) (toLex (Sum.inl a)) N (extG μ hμ g1 g2) (p := g1.k a)
        rfl).flip (extOr μ hμ g1.i g2.i (o1 ⊗ₜ[ℤ] o2)) from LinearMap.congr_fun h c
  refine chain_hom_ext _ _ fun ρ => ?_
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, plug_single]
  have hd : AugmentedGen.degree Y1 A1 (plugGen a g1 (p := g1.k a) rfl ρ) = p + m := by
    have h := degree_plugGen a g1 (p := g1.k a) (N := g1.k a + m) rfl ρ
    omega
  rw [extCross_augGen μ hμ (p + m) q N _ hd o1 g2 hg2 o2, extGen_apply, map_smul,
    augmentedPush_augGen (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z), pushOr_id]
  have hs : (plugK g1.k a (g1.k a + m)).sum (fun _ n => n) = g1.k.sum (fun _ n => n) + m := by
    have h := sum_plugK g1.k a (g1.k a + m)
    omega
  have hsgn : extSign (plugGen a g1 (p := g1.k a) rfl ρ) g2 =
      (-1 : ℤ) ^ ((g1.k.sum (fun _ n => n) + m) * (Y2.toFaceIndex.obj g2.i).topDim) := by
    unfold extSign
    show (-1 : ℤ) ^ ((plugK g1.k a (g1.k a + m)).sum (fun _ n => n) *
      (Y2.toFaceIndex.obj g2.i).topDim) = _
    rw [hs]
  rw [hsgn]
  refine congrArg (fun t => (-1 : ℤ) ^ ((g1.k.sum (fun _ n => n) + m) *
    (Y2.toFaceIndex.obj g2.i).topDim) • t) ?_
  refine augGen_congr (plugK_extK_inl g1.k g2.k a (g1.k a + m)).symm (fun u w w' hw => ?_) _
  have e3 : mfSimplexCast (plugK_same g1.k a (g1.k a + m))
        (w (toLex (Sum.inl a)) : mfSimplex (plugK g1.k a (g1.k a + m) a)) =
      mfSimplexCast (plugK_same (extK g1.k g2.k) (toLex (Sum.inl a)) (g1.k a + m))
        (w' (toLex (Sum.inl a))) := by
    apply sval_injective
    rw [sval_cast, sval_cast]
    exact hw _
  have e1 : plugOld g1.k a (p := g1.k a) rfl (ContinuousMap.fst.comp ρ)
        (fun a' => (w (toLex (Sum.inl a')) : mfSimplex (plugK g1.k a (g1.k a + m) a'))) =
      fun a' => (plugOld (extK g1.k g2.k) (toLex (Sum.inl a)) (p := g1.k a) rfl
        (ContinuousMap.fst.comp ρ) w' (toLex (Sum.inl a')) : mfSimplex (g1.k a')) := by
    funext a'
    apply sval_injective
    by_cases h : a' = a
    · subst h
      erw [sval_plugOld_same, sval_plugOld_same, e3]
    · erw [sval_plugOld_ne _ _ _ _ _ h,
        sval_plugOld_ne _ _ _ _ _ (toLex.injective.ne (Sum.inl_injective.ne h))]
      exact hw _
  have e2 : (fun b => (w (toLex (Sum.inr b)) : mfSimplex (g2.k b))) =
      fun b => (plugOld (extK g1.k g2.k) (toLex (Sum.inl a)) (p := g1.k a) rfl
        (ContinuousMap.fst.comp ρ) w' (toLex (Sum.inr b)) : mfSimplex (g2.k b)) := by
    funext b
    apply sval_injective
    erw [sval_plugOld_ne _ _ _ _ _ (toLex.injective.ne Sum.inr_ne_inl)]
    exact hw _
  show (((g1.f (((μ.cellMap (g1.i, g2.i)).symm u).1,
            plugOld g1.k a (p := g1.k a) rfl (ContinuousMap.fst.comp ρ)
              (fun a' => (w (toLex (Sum.inl a')) : mfSimplex (plugK g1.k a (g1.k a + m) a')))),
          g2.f (((μ.cellMap (g1.i, g2.i)).symm u).2,
            fun b => (w (toLex (Sum.inr b)) : mfSimplex (g2.k b)))),
        (ρ (toPt (g1.k a + m) (mfSimplexCast (plugK_same g1.k a (g1.k a + m))
          (w (toLex (Sum.inl a)) : mfSimplex (plugK g1.k a (g1.k a + m) a))))).2) :
          (X1 × X2) × E) =
      ((g1.f (((μ.cellMap (g1.i, g2.i)).symm u).1,
            fun a' => (plugOld (extK g1.k g2.k) (toLex (Sum.inl a)) (p := g1.k a) rfl
              (ContinuousMap.fst.comp ρ) w' (toLex (Sum.inl a')) : mfSimplex (g1.k a'))),
          g2.f (((μ.cellMap (g1.i, g2.i)).symm u).2,
            fun b => (plugOld (extK g1.k g2.k) (toLex (Sum.inl a)) (p := g1.k a) rfl
              (ContinuousMap.fst.comp ρ) w' (toLex (Sum.inr b)) : mfSimplex (g2.k b)))),
        (ρ (toPt (g1.k a + m)
          (mfSimplexCast (plugK_same (extK g1.k g2.k) (toLex (Sum.inl a)) (g1.k a + m))
            (w' (toLex (Sum.inl a)))))).2)
  rw [e1, e2, e3]

/-- **The exchange on augmented chains.** -/
theorem augmentedCross_extCross (a : A1) (p q N : ℕ) {m : ℕ} (τ : singularChain ℤ E m)
    (x : augmentedChain Y1 A1 X1 p) (y : augmentedChain Y2 A2 X2 q) :
    augmentedCross (Y := Z) (toLex (Sum.inl a)) (p + q) N τ (extCross μ hμ p q (p + q) x y) =
      (-1 : ℤ) ^ (m * q) • augmentedPush Z Z (A1 ⊕ₗ A2) ((X1 × E) × X2) ((X1 × X2) × E)
        (FaceIndex.Hom.id Z.toFaceIndex) (swapMap X1 E X2) N
        (extCross μ hμ (p + m) q N (augmentedCross (Y := Y1) a p (p + m) τ x) y) := by
  have key : (extCross μ hμ p q (p + q)).compr₂
        (augmentedCross (Y := Z) (toLex (Sum.inl a)) (p + q) N τ) =
      (-1 : ℤ) ^ (m * q) • ((extCross μ hμ (p + m) q N).comp
        (augmentedCross (Y := Y1) a p (p + m) τ)).compr₂
        (augmentedPush Z Z (A1 ⊕ₗ A2) ((X1 × E) × X2) ((X1 × X2) × E)
          (FaceIndex.Hom.id Z.toFaceIndex) (swapMap X1 E X2) N) := by
    refine augChain_bilinear_ext _ _ fun g1 o1 hg1 g2 o2 hg2 => ?_
    have hdeg : AugmentedGen.degree Z (A1 ⊕ₗ A2) (extG μ hμ g1 g2) = p + q := by
      rw [degree_extG, hg1, hg2]
    simp only [LinearMap.compr₂_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [extCross_augGen μ hμ _ _ _ g1 hg1 o1 g2 hg2 o2, extGen_apply, map_smul,
      augmentedCross_augGen _ _ _ τ (extG μ hμ g1 g2) hdeg,
      augmentedCross_augGen a p (p + m) τ g1 hg1,
      crossGen_eq (toLex (Sum.inl a)) N (extG μ hμ g1 g2) (p := g1.k a) rfl τ,
      crossGen_eq a (p + m) g1 (p := g1.k a) rfl τ]
    simp only [LinearMap.smul_apply, map_smul]
    rw [push_extCross_plug μ hμ g1 g2 a hg1 hg2 (ezChain (g1.k a) m τ) o1 o2]
    simp only [smul_smul]
    congr 1
    unfold extSign crossSign
    rw [show (extG μ hμ g1 g2).k = extK g1.k g2.k from rfl, atLeast_extK_inl]
    simp only [← pow_add]
    refine (pow_even_shift (z := m * (Y2.toFaceIndex.obj g2.i).topDim) ?_).symm
    have hq : q = (Y2.toFaceIndex.obj g2.i).topDim + g2.k.sum (fun _ n => n) := by
      rw [← hg2]
      rfl
    rw [hq]
    ring
  exact LinearMap.congr_fun₂ key x y

end Gen

/-! ### Pair chains and orientation lines -/

section Pair

variable (R : Type) [CommRing R] {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K}
  {A1 A2 X1 X2 : Type} [TopologicalSpace X1] [TopologicalSpace X2]
  [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem mapsTo_swapMap (T1 : Set X1) (T2 : Set X2) (E : ObsSpace) :
    MapsTo (swapMap X1 E.V X2) (prodSub (crossSub T1 E) T2) (crossSub (prodSub T1 T2) E) := by
  intro p hp
  have h : (p.1.1 ∈ T1 ∨ p.1.2 ≠ 0) ∨ p.2 ∈ T2 := by
    simpa [prodSub, crossSub] using hp
  have : (p.1.1 ∈ T1 ∨ p.2 ∈ T2) ∨ p.1.2 ≠ 0 := by tauto
  simpa [prodSub, crossSub, swapMap] using this

theorem pairCast_extPair_mk (T1 : Set X1) (T2 : Set X2) {p q n : ℕ} (h : p + q = n) (r s : R)
    (a : augmentedChain Y1 A1 X1 p) (b : augmentedChain Y2 A2 X2 q) :
    pairCast R h (extPair R μ hμ T1 T2 p q (r ⊗ₜ[ℤ] Submodule.Quotient.mk a)
        (s ⊗ₜ[ℤ] Submodule.Quotient.mk b)) =
      (r * s) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross μ hμ p q n a b) := by
  subst h
  rw [pairCast_rfl, LinearEquiv.refl_apply, extPair_tmul]

theorem crossSimplex_extPair (a : A1) (E : ObsSpace) (T1 : Set X1) (T2 : Set X2) (p q : ℕ)
    (h : p + E.dim + q = p + q + E.dim) (σ : C(Pt E.dim, E.V))
    (c1 : PairChain R Y1 A1 X1 T1 p) (c2 : PairChain R Y2 A2 X2 T2 q) :
    crossSimplex R (Y := Z) (toLex (Sum.inl a) : A1 ⊕ₗ A2) E (prodSub T1 T2) (p + q) σ
        (extPair R μ hμ T1 T2 p q c1 c2) =
      (-1 : R) ^ (E.dim * q) •
        pushSpace R (swapMap X1 E.V X2) (mapsTo_swapMap T1 T2 E) (p + q + E.dim)
          (pairCast R h (extPair R μ hμ (crossSub T1 E) T2 (p + E.dim) q
            (crossSimplex R (Y := Y1) a E T1 p σ c1) c2)) := by
  have key : (extPair R μ hμ T1 T2 p q).compr₂
        (crossSimplex R (Y := Z) (toLex (Sum.inl a) : A1 ⊕ₗ A2) E (prodSub T1 T2) (p + q) σ) =
      (-1 : R) ^ (E.dim * q) • ((extPair R μ hμ (crossSub T1 E) T2 (p + E.dim) q).comp
        (crossSimplex R (Y := Y1) a E T1 p σ)).compr₂
        (pushSpace R (swapMap X1 E.V X2) (mapsTo_swapMap T1 T2 E) (p + q + E.dim) ∘ₗ
          (pairCast R h).toLinearMap) := by
    refine pairChain_ext R _ _ fun m1 => pairChain_ext R _ _ fun m2 => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [extPair_tmul]
    change ((1 * 1 : R)) ⊗ₜ[ℤ] Submodule.Quotient.mk
          (augmentedCross (Y := Z) (toLex (Sum.inl a)) (p + q) (p + q + E.dim)
            (single ℤ σ 1) (extCross μ hμ p q (p + q) m1 m2)) =
        (-1 : R) ^ (E.dim * q) •
          pushSpace R (swapMap X1 E.V X2) (mapsTo_swapMap T1 T2 E) (p + q + E.dim)
            (pairCast R h (extPair R μ hμ (crossSub T1 E) T2 (p + E.dim) q
              ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
                (augmentedCross (Y := Y1) a p (p + E.dim) (single ℤ σ 1) m1))
              ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk m2)))
    rw [pairCast_extPair_mk]
    change _ = (-1 : R) ^ (E.dim * q) • (((1 * 1 : R)) ⊗ₜ[ℤ] Submodule.Quotient.mk
      (augmentedPush Z Z (A1 ⊕ₗ A2) ((X1 × E.V) × X2) ((X1 × X2) × E.V)
        (FaceIndex.Hom.id Z.toFaceIndex) (swapMap X1 E.V X2) (p + q + E.dim)
        (extCross μ hμ (p + E.dim) q (p + q + E.dim)
          (augmentedCross (Y := Y1) a p (p + E.dim) (single ℤ σ 1) m1) m2)))
    rw [augmentedCross_extCross μ hμ a p q (p + q + E.dim) (single ℤ σ 1) m1 m2,
      Submodule.Quotient.mk_smul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul R,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact LinearMap.congr_fun₂ key c1 c2

theorem crossRel_extPair (a : A1) (E : ObsSpace) (T1 : Set X1) (T2 : Set X2) (p q : ℕ)
    (h : p + E.dim + q = p + q + E.dim)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X E.dim)
    (c1 : PairChain R Y1 A1 X1 T1 p) (c2 : PairChain R Y2 A2 X2 T2 q) :
    crossRel R (Y := Z) (toLex (Sum.inl a) : A1 ⊕ₗ A2) E (prodSub T1 T2) (p + q) z
        (extPair R μ hμ T1 T2 p q c1 c2) =
      (-1 : R) ^ (E.dim * q) •
        pushSpace R (swapMap X1 E.V X2) (mapsTo_swapMap T1 T2 E) (p + q + E.dim)
          (pairCast R h (extPair R μ hμ (crossSub T1 E) T2 (p + E.dim) q
            (crossRel R (Y := Y1) a E T1 p z c1) c2)) := by
  obtain ⟨τ, rfl⟩ : ∃ τ, (((singularPairProj R ({0}ᶜ : Set E.V)).f E.dim).hom) τ = z :=
    ImplicitAtlas.Full.HA.singularPairProj_surjective R ({0}ᶜ : Set E.V) E.dim z
  rw [crossRel_proj, crossRel_proj]
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R E.dim
    (P := fun τ => crossChain R (Y := Z) (toLex (Sum.inl a) : A1 ⊕ₗ A2) E (prodSub T1 T2) (p + q) τ
        (extPair R μ hμ T1 T2 p q c1 c2) =
      (-1 : R) ^ (E.dim * q) •
        pushSpace R (swapMap X1 E.V X2) (mapsTo_swapMap T1 T2 E) (p + q + E.dim)
          (pairCast R h (extPair R μ hμ (crossSub T1 E) T2 (p + E.dim) q
            (crossChain R (Y := Y1) a E T1 p τ c1) c2))) ?_ ?_ ?_ τ
  · simp only [map_zero, LinearMap.zero_apply, smul_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]
  · intro σ r
    rw [crossChain_single, crossChain_single, crossSimplex_extPair R μ hμ a E T1 T2 p q h]
    simp only [map_smul, LinearMap.smul_apply]
    exact smul_comm _ _ _

/-- `((x, e), y) ↦ (θ (x, y), e)`. -/
def liftMap {W : Type} [TopologicalSpace W] (θ : C(X1 × X2, W)) (E : ObsSpace) :
    C((X1 × E.V) × X2, W × E.V) :=
  (θ.prodMap (ContinuousMap.id E.V)).comp (swapMap X1 E.V X2)

theorem mapsTo_liftMap (T1 : Set X1) (T2 : Set X2) {W : Type} [TopologicalSpace W] (T : Set W)
    (θ : C(X1 × X2, W)) (hθ : MapsTo θ (prodSub T1 T2) T) (E : ObsSpace) :
    MapsTo (liftMap θ E) (prodSub (crossSub T1 E) T2) (crossSub T E) :=
  (mapsTo_prod_id θ hθ E).comp (mapsTo_swapMap T1 T2 E)

/-- **The exchange for one crossing with its orientation lines.** -/
theorem step_xfer_prodPre (a : A1) (E : ObsSpace) (T1 : Set X1) (T2 : Set X2) {W : Type}
    [TopologicalSpace W] (T : Set W) (θ : C(X1 × X2, W)) (hθ : MapsTo θ (prodSub T1 T2) T)
    (F1 F2 G : ObsSpace) (ρ : (F1.prod F2).V ≃L[ℝ] G.V) (p q n : ℕ) (h : p + q = n)
    (h' : p + E.dim + q = n + E.dim)
    (s : ImplicitAtlas.Full.FA.CycleProduct.Top R E.V E.dim)
    (x1 : PairChain R Y1 A1 X1 T1 p ⊗[R] Line R F1)
    (x2 : PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2) :
    step R (Y := Z) (toLex (Sum.inl a) : A1 ⊕ₗ A2) E T n G s
        (xfer R h θ hθ ρ (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2))) =
      (-1 : R) ^ (E.dim * (q + F2.dim)) •
        xfer R (F := (F1.prod E).prod F2) (F' := G.prod E) h' (liftMap θ E)
          (mapsTo_liftMap T1 T2 T θ hθ E)
          ((swapRight F1.V E.V F2.V).trans (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V)))
          (prodPre R μ hμ (crossSub T1 E) T2 (p + E.dim) q (F1.prod E) F2
            (step R (Y := Y1) a E T1 p F1 s x1 ⊗ₜ[R] x2)) := by
  subst h
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero]
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hs, ht, smul_add]
  | tmul z u =>
    induction x1 using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
    | tmul c1 l1 =>
      induction x2 using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, smul_add]
      | tmul c2 l2 =>
        rw [step_tmul, prodPre_tmul, xfer_tmul, step_tmul, prodPre_tmul, xfer_tmul, pairCast_rfl,
          LinearEquiv.refl_apply]
        have hchain : crossRel R (Y := Z) (toLex (Sum.inl a) : A1 ⊕ₗ A2) E T (p + q) z
              (pushSpace R θ hθ (p + q) (extPair R μ hμ T1 T2 p q c1 c2)) =
            (-1 : R) ^ (E.dim * q) •
              pushSpace R (liftMap θ E) (mapsTo_liftMap T1 T2 T θ hθ E) (p + q + E.dim)
                (pairCast R h' (extPair R μ hμ (crossSub T1 E) T2 (p + E.dim) q
                  (crossRel R (Y := Y1) a E T1 p z c1) c2)) := by
          rw [← crossRel_natural R (toLex (Sum.inl a) : A1 ⊕ₗ A2) E θ hθ (p + q) z,
            crossRel_extPair R μ hμ a E T1 T2 p q h' z c1 c2, map_smul, pushSpace_comp]
          rfl
        have hline : lineCast R ((F1.prod E).prod F2) (G.prod E)
              ((swapRight F1.V E.V F2.V).trans (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V)))
              (lineMul R (F1.prod E) F2 (lineMul R F1 E l1 u) l2) =
            (-1 : R) ^ (E.dim * F2.dim) •
              lineMul R G E (lineCast R (F1.prod F2) G ρ (lineMul R F1 F2 l1 l2)) u := by
          rw [ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.lineCast_trans R
              ((F1.prod E).prod F2) ((F1.prod F2).prod E) (G.prod E)
              (swapRight F1.V E.V F2.V) (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V)),
            lineMul_exchange R F1 E F2 (swapRight F1.V E.V F2.V) (fun _ _ _ => rfl) l1 u l2,
            map_smul,
            ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.lineCast_lineMul R
              (F1.prod F2) E G E ρ (ContinuousLinearEquiv.refl ℝ E.V),
            lineCast_refl, LinearMap.id_apply]
        have hsign : (-1 : R) ^ (E.dim * (q + F2.dim)) * (-1) ^ (E.dim * F2.dim) =
            (-1) ^ (E.dim * q) := by
          rw [← pow_add, show E.dim * (q + F2.dim) + E.dim * F2.dim =
            E.dim * q + 2 * (E.dim * F2.dim) by ring, pow_add, pow_mul (-1 : R) 2, neg_one_sq,
            one_pow, mul_one]
        rw [hchain, hline, TensorProduct.tmul_smul, smul_smul, hsign, TensorProduct.smul_tmul']

end Pair

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

end

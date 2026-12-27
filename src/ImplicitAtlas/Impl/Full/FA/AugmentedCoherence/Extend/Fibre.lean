import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Obs.Main

/-!
The exterior product of chains of an arbitrary relative pair `(Y, Z)` with chains of further
obstruction coordinates, pushed along a map `g : Y × F → Y'` of pairs.  Its associativity, unit
and naturality, also for the twisted version with the dual orientation lines.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.HA.SmallChains (push)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy (assocMap castChain push_assoc_shuffle)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (shuffleChain_push)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

section Chains

variable {Y Y' Y'' Y₀ : Type} [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Y''] [TopologicalSpace Y₀]
  {Z : Set Y} {Z' : Set Y'} {Z'' : Set Y''} {Z₀ : Set Y₀}
  {F H G U : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- The product of chains of `(Y, Z)` and of `(F, F \ 0)`, pushed along `g`. -/
def gprod (g : C(Y × F, Y')) (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set F)) Z')
    (p q n : ℕ) (h : p + q = n) :
    (singularPair R Z).X p →ₗ[R] (singularPair R ({0}ᶜ : Set F)).X q →ₗ[R]
      (singularPair R Z').X n :=
  (relativeShuffle R Z ({0}ᶜ : Set F) p q).compr₂
    ((relCast R (congrArg (singularPair R Z').X h)).comp ((pairMap R _ _ g hg).f (p + q)).hom')

theorem gprod_apply (g : C(Y × F, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set F)) Z') (p q n : ℕ) (h : p + q = n)
    (a : (singularPair R Z).X p) (b : (singularPair R ({0}ᶜ : Set F)).X q) :
    gprod R g hg p q n h a b = relCast R (congrArg (singularPair R Z').X h)
      (((pairMap R _ _ g hg).f (p + q)).hom' (relativeShuffle R Z ({0}ᶜ : Set F) p q a b)) := rfl

theorem gprod_proj (g : C(Y × F, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set F)) Z') (p q n : ℕ) (h : p + q = n)
    (a : singularChain R Y p) (b : singularChain R F q) :
    gprod R g hg p q n h (((singularPairProj R Z).f p).hom' a)
        (((singularPairProj R ({0}ᶜ : Set F)).f q).hom' b) =
      (-1 : R) ^ (p * q) • ((singularPairProj R Z').f n).hom'
        (castChain R Y' h (push R (p + q) g (shuffleChain R p q a b))) := by
  subst h
  change ((pairMap R _ _ g hg).f (p + q)).hom'
    (relativeShuffle R Z ({0}ᶜ : Set F) p q _ _) = _
  rw [sh_proj, map_smul, pairMap_apply_proj]
  rfl

/-- Naturality in the first pair. -/
theorem gprod_pre (k : C(Y₀, Y)) (hk : Set.MapsTo k Z₀ Z) (g : C(Y × F, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set F)) Z') (g' : C(Y₀ × F, Y'))
    (hg' : Set.MapsTo g' (relativeShuffleSet Z₀ ({0}ᶜ : Set F)) Z')
    (hgk : ∀ y f, g (k y, f) = g' (y, f)) (p q n : ℕ) (h : p + q = n)
    (a : (singularPair R Z₀).X p) (b : (singularPair R ({0}ᶜ : Set F)).X q) :
    gprod R g hg p q n h (((pairMap R Z₀ Z k hk).f p).hom' a) b = gprod R g' hg' p q n h a b := by
  obtain ⟨a', rfl⟩ := singularPairProj_surjective R Z₀ p a
  obtain ⟨b', rfl⟩ := singularPairProj_surjective R ({0}ᶜ : Set F) q b
  rw [pairMap_apply_proj, gprod_proj, gprod_proj]
  have e : shuffleChain R p q (push R p k a') b' =
      push R (p + q) (k.prodMap (ContinuousMap.id F)) (shuffleChain R p q a' b') := by
    rw [shuffleChain_push, push_id_apply]
  have m : g.comp (k.prodMap (ContinuousMap.id F)) = g' :=
    ContinuousMap.ext fun w => hgk w.1 w.2
  rw [e, ← ImplicitAtlas.Full.HA.SmallChains.push_comp, m]

/-- **Associativity** at chain level. -/
theorem gprod_assoc (g₁ : C(Y × F, Y'))
    (h₁ : Set.MapsTo g₁ (relativeShuffleSet Z ({0}ᶜ : Set F)) Z') (g₂ : C(Y' × H, Y''))
    (h₂ : Set.MapsTo g₂ (relativeShuffleSet Z' ({0}ᶜ : Set H)) Z'') (g₃ : C(Y × G, Y''))
    (h₃ : Set.MapsTo g₃ (relativeShuffleSet Z ({0}ᶜ : Set G)) Z'') (Ψ : (F × H) ≃L[ℝ] G)
    (hgg : ∀ y f h, g₂ (g₁ (y, f), h) = g₃ (y, Ψ (f, h)))
    (p q r s t n : ℕ) (e₁ : p + q = s) (e₂ : s + r = n) (e₃ : q + r = t) (e₄ : p + t = n)
    (a : (singularPair R Z).X p) (b : (singularPair R ({0}ᶜ : Set F)).X q)
    (c : (singularPair R ({0}ᶜ : Set H)).X r) :
    gprod R g₂ h₂ s r n e₂ (gprod R g₁ h₁ p q s e₁ a b) c =
      gprod R g₃ h₃ p t n e₄ a (prodChain R Ψ q r t e₃ b c) := by
  subst e₁ e₃ e₂
  obtain ⟨a', rfl⟩ := singularPairProj_surjective R Z p a
  obtain ⟨b', rfl⟩ := singularPairProj_surjective R ({0}ᶜ : Set F) q b
  obtain ⟨c', rfl⟩ := singularPairProj_surjective R ({0}ᶜ : Set H) r c
  rw [gprod_proj R g₁, prodChain_proj R Ψ]
  simp only [map_smul, LinearMap.smul_apply]
  rw [gprod_proj R g₂, gprod_proj R g₃]
  change (-1 : R) ^ (p * q) • (-1 : R) ^ ((p + q) * r) •
      ((singularPairProj R Z'').f (p + q + r)).hom'
        (push R (p + q + r) g₂
          (shuffleChain R (p + q) r (push R (p + q) g₁ (shuffleChain R p q a' b')) c')) =
    (-1 : R) ^ (q * r) • (-1 : R) ^ (p * (q + r)) •
      ((singularPairProj R Z'').f (p + q + r)).hom'
        (castChain R Y'' e₄ (push R (p + (q + r)) g₃
          (shuffleChain R p (q + r) a' (push R (q + r) (prodMapC Ψ) (shuffleChain R q r b' c')))))
  have hL : shuffleChain R (p + q) r (push R (p + q) g₁ (shuffleChain R p q a' b')) c' =
      push R (p + q + r) (g₁.prodMap (ContinuousMap.id H))
        (shuffleChain R (p + q) r (shuffleChain R p q a' b') c') := by
    rw [shuffleChain_push, push_id_apply]
  have hR : shuffleChain R p (q + r) a' (push R (q + r) (prodMapC Ψ) (shuffleChain R q r b' c'))
      = push R (p + (q + r)) ((ContinuousMap.id Y).prodMap (prodMapC Ψ))
        (shuffleChain R p (q + r) a' (shuffleChain R q r b' c')) := by
    rw [shuffleChain_push, push_id_apply]
  rw [hL, hR, ← ImplicitAtlas.Full.HA.SmallChains.push_comp,
    ← ImplicitAtlas.Full.HA.SmallChains.push_comp, push_castChain]
  have hA : castChain R (Y × (F × H)) e₄
        (shuffleChain R p (q + r) a' (shuffleChain R q r b' c')) =
      push R (p + q + r) (assocMap Y F H)
        (shuffleChain R (p + q) r (shuffleChain R p q a' b') c') :=
    (push_assoc_shuffle R p q r a' b' c').symm
  rw [hA, ← ImplicitAtlas.Full.HA.SmallChains.push_comp]
  have hmap : (g₃.comp ((ContinuousMap.id Y).prodMap (prodMapC Ψ))).comp (assocMap Y F H) =
      g₂.comp (g₁.prodMap (ContinuousMap.id H)) :=
    ContinuousMap.ext fun w => (hgg w.1.1 w.1.2 w.2).symm
  rw [hmap, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 2
  ring

/-! ### The unit -/

theorem leftUnit (e : C(U × Y, Y')) (C : Set Y')
    (he : Set.MapsTo e (relativeShuffleSet ({0}ᶜ : Set U) Z) C) (i : C(Y, Y'))
    (hi : ∀ y, e (0, y) = i y) (hiZ : Set.MapsTo i Z C) (p : ℕ) (a : (singularPair R Z).X p) :
    ((pairMap R _ _ e he).f p).hom' (relCast R (congrArg
        (singularPair R (relativeShuffleSet ({0}ᶜ : Set U) Z)).X (Nat.zero_add p))
      (relativeShuffle R ({0}ᶜ : Set U) Z 0 p
        (((singularPairProj R ({0}ᶜ : Set U)).f 0).hom'
          (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : U)) (1 : R))) a)) =
      ((pairMap R Z C i hiZ).f p).hom' a := by
  refine ImplicitAtlas.Full.VA.ExteriorDual.chain_induction R Z p
    (P := fun a => ((pairMap R _ _ e he).f p).hom' (relCast R (congrArg
        (singularPair R (relativeShuffleSet ({0}ᶜ : Set U) Z)).X (Nat.zero_add p))
      (relativeShuffle R ({0}ᶜ : Set U) Z 0 p
        (((singularPairProj R ({0}ᶜ : Set U)).f 0).hom'
          (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : U)) (1 : R))) a)) =
      ((pairMap R Z C i hiZ).f p).hom' a) a ?_ ?_ ?_
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  intro τ s
  rw [relativeShuffle_apply_single,
    Fintype.sum_eq_single (ImplicitAtlas.Full.HA.GenericShuffle.upRightPath 0 p)
      (fun π hπ => absurd (path_zero_unique π _) hπ)]
  rw [relCast_proj_single R _ (Nat.zero_add p) _
    ((⟨fun y => ((0 : U), y), by fun_prop⟩ : C(Y, U × Y)).comp τ)]
  · rw [invCount_zero, ImplicitAtlas.Full.VA.ExteriorDual.map_generator,
      ImplicitAtlas.Full.VA.ExteriorDual.map_generator]
    have m : e.comp ((⟨fun y => ((0 : U), y), by fun_prop⟩ : C(Y, U × Y)).comp τ) = i.comp τ :=
      ContinuousMap.ext fun u => hi (τ u)
    rw [m]
    simp
  · intro u
    change ((0 : U), τ (pathSimplex (ImplicitAtlas.Full.HA.GenericShuffle.upRightPath 0 p) u).2)
      = ((0 : U), τ (cast (congrArg HA.stdSimplex (Nat.zero_add p)) u))
    rw [pathSimplex_zero_snd _ (Nat.zero_add p)]

theorem gprod_unit (h0 : Module.finrank ℝ U = 0) (g : C(Y × U, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set U)) Z') (i : C(Y, Y'))
    (hi : ∀ y, g (y, 0) = i y) (hiZ : Set.MapsTo i Z Z') (p : ℕ) (a : (singularPair R Z).X p) :
    gprod R g hg p 0 p (Nat.add_zero p) a
        (((singularPair R ({0}ᶜ : Set U)).iCycles 0).hom (ptZ R h0)) =
      ((pairMap R Z Z' i hiZ).f p).hom' a := by
  rw [ptZ_rep, gprod_apply]
  set pt := ((singularPairProj R ({0}ᶜ : Set U)).f 0).hom'
    (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : U)) (1 : R)) with hpt
  have hsw := sh_swap R Z ({0}ᶜ : Set U) p 0 p (Nat.add_zero p) (Nat.zero_add p) a pt
  rw [Nat.mul_zero, pow_zero, one_smul] at hsw
  have hm : Set.MapsTo (g.comp (swapC U Y))
      (relativeShuffleSet ({0}ᶜ : Set U) Z) Z' :=
    hg.comp (relativeShuffleSet_swap ({0}ᶜ : Set U) Z)
  have hpm : pairMap R _ _ g hg =
      pairMap R _ _ (swapC Y U) (relativeShuffleSet_swap Z ({0}ᶜ : Set U)) ≫
        pairMap R _ _ (g.comp (swapC U Y)) hm := by
    rw [pairMap_comp]
    exact pairMap_congr R _ _ (ContinuousMap.ext fun w => rfl) _ _
  rw [← chainMap_relCast R (pairMap R _ _ g hg) (Nat.add_zero p), hpm]
  change ((pairMap R _ _ (g.comp (swapC U Y)) hm).f p).hom'
    (((pairMap R _ _ (swapC Y U) (relativeShuffleSet_swap Z ({0}ᶜ : Set U))).f p).hom'
      (relCast R (congrArg (singularPair R (relativeShuffleSet Z ({0}ᶜ : Set U))).X
        (Nat.add_zero p)) (relativeShuffle R Z ({0}ᶜ : Set U) p 0 a pt))) = _
  rw [hsw, hpt]
  exact leftUnit R (g.comp (swapC U Y)) Z' hm i (fun y => hi y) hiZ p a

end Chains

/-! ### The twisted product -/

section Twisted

variable {Y Y' Y'' Y₀ : Type} [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Y''] [TopologicalSpace Y₀]
  {Z : Set Y} {Z' : Set Y'} {Z'' : Set Y''} {Z₀ : Set Y₀}
  {F H G U : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {E E₁ E₂ E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- Chains of `(Y, Z)` of degree `p` twisted by the dual of the orientation line of `E`. -/
abbrev Gw (Z : Set Y) (E : Type) [NormedAddCommGroup E] (p e : ℕ) : Type :=
  (singularPair R Z).X p ⊗[R] Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology e)

/-- The twisted product along `g` and along `Φ` on the orientation lines. -/
def gten (g : C(Y × F, Y')) (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set F)) Z')
    (Φ : (E × F) ≃L[ℝ] E₁) {p q n e f m : ℕ} (h : p + q = n) (k : e + f = m)
    (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f) :
    Gw R Z E p e →ₗ[R] Tw R F q f →ₗ[R] Gw R Z' E₁ n m :=
  TwistedShuffle.tensorPair (gprod R g hg p q n h) (prodDual R Φ e f m k he hf)

theorem gten_tmul (g : C(Y × F, Y')) (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set F)) Z')
    (Φ : (E × F) ≃L[ℝ] E₁) {p q n e f m : ℕ} (h : p + q = n) (k : e + f = m)
    (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f)
    (a : (singularPair R Z).X p)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology e))
    (b : (singularPair R ({0}ᶜ : Set F)).X q)
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology f)) :
    gten R g hg Φ h k he hf (a ⊗ₜ[R] u) (b ⊗ₜ[R] v) =
      gprod R g hg p q n h a b ⊗ₜ[R] prodDual R Φ e f m k he hf u v :=
  TwistedShuffle.tensorPair_tmul _ _ a u b v

theorem gten_assoc (g₁ : C(Y × F, Y'))
    (h₁ : Set.MapsTo g₁ (relativeShuffleSet Z ({0}ᶜ : Set F)) Z') (g₂ : C(Y' × H, Y''))
    (h₂ : Set.MapsTo g₂ (relativeShuffleSet Z' ({0}ᶜ : Set H)) Z'') (g₃ : C(Y × G, Y''))
    (h₃ : Set.MapsTo g₃ (relativeShuffleSet Z ({0}ᶜ : Set G)) Z'') (Ψ : (F × H) ≃L[ℝ] G)
    (hgg : ∀ y f h, g₂ (g₁ (y, f), h) = g₃ (y, Ψ (f, h)))
    (Φ₁ : (E × F) ≃L[ℝ] E₁) (Φ₂ : (E₁ × H) ≃L[ℝ] E₂) (Φ₃ : (E × G) ≃L[ℝ] E₂)
    (hΦ : ∀ e f h, Φ₂ (Φ₁ (e, f), h) = Φ₃ (e, Ψ (f, h)))
    {p q r s t n e f k es ft en : ℕ} (e₁ : p + q = s) (e₂ : s + r = n) (e₃ : q + r = t)
    (e₄ : p + t = n) (k₁ : e + f = es) (k₂ : es + k = en) (k₃ : f + k = ft) (k₄ : e + ft = en)
    (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f) (hk : Module.finrank ℝ H = k)
    (hs : Module.finrank ℝ E₁ = es) (ht : Module.finrank ℝ G = ft)
    (x : Gw R Z E p e) (y : Tw R F q f) (z : Tw R H r k) :
    gten R g₂ h₂ Φ₂ e₂ k₂ hs hk (gten R g₁ h₁ Φ₁ e₁ k₁ he hf x y) z =
      gten R g₃ h₃ Φ₃ e₄ k₄ he ht x (tprod R Ψ e₃ k₃ hf hk y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul b v =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul c w =>
        rw [gten_tmul, gten_tmul, tprod_tmul, gten_tmul,
          gprod_assoc R g₁ h₁ g₂ h₂ g₃ h₃ Ψ hgg p q r s t n e₁ e₂ e₃ e₄,
          prodDual_assoc R Φ₁ Φ₂ Ψ Φ₃ hΦ e f k es ft en k₁ k₂ k₃ k₄ he hf hk hs ht]

theorem dualTr_id (α : E ≃L[ℝ] E) (h : ∀ x, α x = x) (p : ℕ) :
    dualTr R α p = LinearMap.id := by
  have h' : ∀ y, α.symm y = y := fun y => by
    apply α.injective
    rw [α.apply_symm_apply, h]
  unfold dualTr
  rw [pm_refl R α.symm h', HomologicalComplex.homologyMap_id]
  rfl

theorem gten_transport (α : E ≃L[ℝ] E') {d d' : ℕ} (hdd : d = d') (k : C(Y₀, Y))
    (hk : Set.MapsTo k Z₀ Z) (g : C(Y × F, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set F)) Z') (g' : C(Y₀ × F, Y'))
    (hg' : Set.MapsTo g' (relativeShuffleSet Z₀ ({0}ᶜ : Set F)) Z')
    (hgk : ∀ y f, g (k y, f) = g' (y, f)) (Φ : (E' × F) ≃L[ℝ] E₁) (Φ' : (E × F) ≃L[ℝ] E₁)
    (hΦ : ∀ e f, Φ' (e, f) = Φ (α e, f)) {p q n f m : ℕ} (h : p + q = n) (c : d' + f = m)
    (c₀ : d + f = m) (he : Module.finrank ℝ E = d) (he' : Module.finrank ℝ E' = d')
    (hf : Module.finrank ℝ F = f) (x : Gw R Z₀ E p d) (y : Tw R F q f) :
    gten R g hg Φ h c he' hf
        (TensorProduct.map ((pairMap R Z₀ Z k hk).f p).hom' (dualCast R α hdd) x) y =
      gten R g' hg' Φ' h c₀ he hf x y := by
  subst hdd
  have hc : dualCast R α (rfl : d = d) = dualTr R α d := by
    refine LinearMap.ext fun u => LinearMap.ext fun t => ?_
    unfold dualCast dualTr
    simp
  rw [hc]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b v =>
      rw [TensorProduct.map_tmul, gten_tmul, gten_tmul,
        gprod_pre R k hk g hg g' hg' hgk p q n h]
      have key := prodDual_tr R Φ' Φ α (ContinuousLinearEquiv.refl ℝ F)
        (ContinuousLinearEquiv.refl ℝ E₁) (fun e f => hΦ e f) d f m c₀ he hf he' hf u v
      rw [dualTr_id R (ContinuousLinearEquiv.refl ℝ F) (fun _ => rfl),
        dualTr_id R (ContinuousLinearEquiv.refl ℝ E₁) (fun _ => rfl)] at key
      exact congrArg _ key

theorem gten_unit (h0 : Module.finrank ℝ U = 0) (g : C(Y × U, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set U)) Z') (i : C(Y, Y'))
    (hi : ∀ y, g (y, 0) = i y) (hiZ : Set.MapsTo i Z Z') (Φ : (E × U) ≃L[ℝ] E₁)
    (α : E ≃L[ℝ] E₁) (hα : ∀ e, Φ (e, 0) = α e) {p e : ℕ} (he : Module.finrank ℝ E = e)
    (x : Gw R Z E p e) :
    gten R g hg Φ (Nat.add_zero p) (Nat.add_zero e) he h0 x (unitTop R h0) =
      TensorProduct.map ((pairMap R Z Z' i hiZ).f p).hom' (dualTr R α e) x := by
  set Φ' : (U × E) ≃L[ℝ] E₁ :=
    ((LinearEquiv.prodComm ℝ U E).toContinuousLinearEquiv).trans Φ with hΦ'
  have hsw : ∀ (e : E) (f : U), Φ' (f, e) = Φ (e, f) := fun _ _ => rfl
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a u =>
    unfold unitTop
    rw [gten_tmul, TensorProduct.map_tmul, gprod_unit R h0 g hg i hi hiZ]
    have hd : prodDual R Φ e 0 e (Nat.add_zero e) he h0 u (coord R _ (ptZ_bij R h0)) =
        dualTr R α e u := by
      have h2 := prodDual_comm R Φ Φ' hsw e 0 e (Nat.add_zero e) (Nat.zero_add e) he h0 u
        (coord R _ (ptZ_bij R h0))
      rw [Nat.mul_zero, pow_zero, one_smul] at h2
      rw [← h2]
      exact prodDual_point_left R h0 Φ' α (fun f => hα f) he u
    rw [hd]

end Twisted

end ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge

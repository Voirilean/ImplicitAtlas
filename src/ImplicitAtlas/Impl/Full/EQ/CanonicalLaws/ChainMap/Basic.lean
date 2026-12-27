import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Natural
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.RawBoundary

/-!
Pardon, arXiv:1309.2370v6, §7.3: the canonical chain-level formula is natural in the deformation
spaces and the obstruction spaces, and it commutes with the total differential when the seeds are
relative cycles.

The formula is `rename ; cross with the seeds one after the other ; push forward`.  Each of the
three parts is treated separately.  The crossing is first written for a chain of the obstruction
space of arbitrary degree, so that the Leibniz rule has its boundary term available.
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap

open Classical
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularPairProj singularChain pairMap)
open ImplicitAtlas.Full.HA.SmallChains (Pt)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (supportedOn single_mem_supportedOn)
open ImplicitAtlas.Full.FA.CycleProduct (toC toC_mapsTo pm dualTr pm_comp prodDual_tr
  pairMap_apply_proj)

variable (R : Type) [CommRing R]

theorem proj_surj (E : ObsSpace) (q : ℕ) (w : (singularPair R ({0}ᶜ : Set E.V)).X q) :
    ∃ τ : singularChain R E.V q, ((singularPairProj R ({0}ᶜ : Set E.V)).f q).hom τ = w :=
  ImplicitAtlas.Full.HA.singularPairProj_surjective R _ q w

theorem proj_bd (E : ObsSpace) (q : ℕ) (τ : singularChain R E.V (q + 1)) :
    ((singularPair R ({0}ᶜ : Set E.V)).d (q + 1) q).hom
        (((singularPairProj R ({0}ᶜ : Set E.V)).f (q + 1)).hom τ) =
      ((singularPairProj R ({0}ᶜ : Set E.V)).f q).hom (ImplicitAtlas.Full.HA.SmallChains.bd R q τ) :=
  ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd R _ q τ

/-! ### Maps of pair chains -/

section Maps
variable {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'} {Y'' : MFSet I''} {A C X X' X'' : Type}
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {T : Set X} {T' : Set X'}
  {T'' : Set X''}

theorem pair_ext {n : ℕ} {P : Type} [AddCommGroup P] [Module R P]
    {f g : PairChain R Y A X T n →ₗ[R] P}
    (h : ∀ c : augmentedChain Y A X n,
      f ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk c) = g ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk c)) :
    f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r q =>
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have e : (r ⊗ₜ[ℤ] Submodule.Quotient.mk (p := augmentedSubspaceChains Y A T n) c) =
        r • ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (p := augmentedSubspaceChains Y A T n) c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]

theorem one_tmul_zsmul {M : Type} [AddCommGroup M] (z : ℤ) (m : M) :
    (1 : R) ⊗ₜ[ℤ] (z • m) = (z : R) • ((1 : R) ⊗ₜ[ℤ] m) := by
  rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

/-- Pushforward of pair chains along a morphism of MF-sets and a map of pairs. -/
def pushAug (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (τ : C(X, X')) (h : MapsTo τ T T') (m : ℕ) :
    PairChain R Y A X T m →ₗ[R] PairChain R Y' A X' T' m :=
  pairLift R (augmentedPush Y Y' A X X' φ τ m)
    (fun c hc => augmentedPush_mem_subspace φ _ h _ c hc)

theorem pairCast_pairCast {a b c : ℕ} (e : a = b) (e' : b = c) (x : PairChain R Y A X T a) :
    pairCast R e' (pairCast R e x) = pairCast R (e.trans e') x := by
  subst e
  subst e'
  rfl

theorem pushAug_cast (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (τ : C(X, X')) (h : MapsTo τ T T')
    {m m' : ℕ} (e : m = m') (x : PairChain R Y A X T m) :
    pushAug R (Y := Y) (Y' := Y') (A := A) φ τ h m' (pairCast R e x) =
      pairCast R e (pushAug R φ τ h m x) := by
  subst e
  rfl

theorem pushAug_diff [LinearOrder A] (hF : FaceOrientationWellPosed)
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (τ : C(X, X')) (h : MapsTo τ T T')
    (m : ℕ) (x : PairChain R Y A X T (m + 1)) :
    pairDiff R T' m (pushAug R (Y := Y) (Y' := Y') (A := A) φ τ h (m + 1) x) =
      pushAug R φ τ h m (pairDiff R T m x) := by
  have key : (pairDiff R T' m) ∘ₗ pushAug R (Y := Y) (Y' := Y') (A := A) φ τ h (m + 1) =
      pushAug R φ τ h m ∘ₗ pairDiff R T m := by
    refine pair_ext R fun c => ?_
    have e1 := LinearMap.congr_fun (augmentedPush_diff (A := A) hF φ hφ τ m) c
    have e2 := LinearMap.congr_fun (augmentedPush_horizDiff (A := A) φ hφ τ m) c
    simp only [LinearMap.comp_apply] at e1 e2
    show (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
        ((augmentedDiff Y' A X' m + augmentedHorizDiff Y' A X' m)
          (augmentedPush Y Y' A X X' φ τ (m + 1) c)) =
      (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
        (augmentedPush Y Y' A X X' φ τ m
          ((augmentedDiff Y A X m + augmentedHorizDiff Y A X m) c))
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, e1, e2]
  exact LinearMap.congr_fun key x

theorem relabel_diff_pair [LinearOrder A] [LinearOrder C] (e : A ↪ C) (n : ℕ)
    (x : PairChain R Y A X T (n + 1)) :
    pairDiff R T n (pairLift R (relabel e (n + 1))
        (fun c hc => relabel_mem_subspace e (n + 1) c hc) x) =
      pairLift R (relabel e n) (fun c hc => relabel_mem_subspace e n c hc)
        (pairDiff R T n x) := by
  have key : (pairDiff R T n) ∘ₗ pairLift R (relabel (Y := Y) (X := X) e (n + 1))
        (fun c hc => relabel_mem_subspace (T := T) e (n + 1) c hc) =
      pairLift R (relabel e n) (fun c hc => relabel_mem_subspace e n c hc) ∘ₗ
        pairDiff R T n := by
    refine pair_ext R fun c => ?_
    have e1 := LinearMap.congr_fun (relabel_diff (Y := Y) (X := X) e n) c
    have e2 := LinearMap.congr_fun (relabel_horizDiff (Y := Y) (X := X) e n) c
    simp only [LinearMap.comp_apply] at e1 e2
    show (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
        ((augmentedDiff Y C X n + augmentedHorizDiff Y C X n) (relabel e (n + 1) c)) =
      (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
        (relabel e n ((augmentedDiff Y A X n + augmentedHorizDiff Y A X n) c))
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, e1, e2]
  exact LinearMap.congr_fun key x

end Maps

/-! ### Crossing with a chain of arbitrary degree -/

section Cross
variable {I : Type} {Y : MFSet I} {A X : Type} [LinearOrder A] [TopologicalSpace X] (a : A)
  (E : ObsSpace) (T : Set X)

theorem cX_le (n N : ℕ) {q : ℕ} (σ : C(Pt q, E.V)) :
    augmentedSubspaceChains Y A T n ≤
      (augmentedSubspaceChains Y A (crossSub T E) N).comap
        (augmentedCross a n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1)) := by
  intro c hc
  exact subspace_mono Set.subset_union_left _
    (augmentedCross_mem_subspace a n N
      (single_mem_supportedOn ℤ σ (W := Set.univ) (fun _ => Set.mem_univ _) 1) hc)

/-- Crossing pair chains with one simplex of `E`, with values in the degree `N`. -/
def cX (n N : ℕ) {q : ℕ} (σ : C(Pt q, E.V)) :
    PairChain R Y A X T n →ₗ[R] PairChain R Y A (X × E.V) (crossSub T E) N :=
  pairLift R (augmentedCross a n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1)) (cX_le a E T n N σ)

theorem cX_zero (n N : ℕ) {q : ℕ} (σ : C(Pt q, E.V)) (hσ : Set.range σ ⊆ ({0}ᶜ : Set E.V)) :
    cX R (Y := Y) a E T n N σ = 0 := by
  refine pair_ext R fun c => ?_
  have h : Submodule.Quotient.mk (p := augmentedSubspaceChains Y A (crossSub T E) N)
      (augmentedCross a n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      (subspace_mono Set.subset_union_right _
        (augmentedCross_mem_subspace a n N
          (single_mem_supportedOn ℤ σ (W := ({0}ᶜ : Set E.V)) (fun u => hσ ⟨u, rfl⟩) 1)
          (mem_subspace_univ n c)))
  show (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (p := augmentedSubspaceChains Y A (crossSub T E) N)
    (augmentedCross a n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c) = 0
  rw [h, TensorProduct.tmul_zero]

def cXc (n N q : ℕ) : singularChain R E.V q →ₗ[R]
    (PairChain R Y A X T n →ₗ[R] PairChain R Y A (X × E.V) (crossSub T E) N) :=
  (Finsupp.linearCombination R fun σ : C(Pt q, E.V) => cX R (Y := Y) a E T n N σ :
    (C(Pt q, E.V) →₀ R) →ₗ[R] _)

theorem cXc_single (n N q : ℕ) (σ : C(Pt q, E.V)) (r : R) :
    cXc R (Y := Y) a E T n N q (ImplicitAtlas.Full.HA.SmallChains.single R σ r) = r • cX R a E T n N σ := by
  show Finsupp.linearCombination R (fun σ : C(Pt q, E.V) => cX R (Y := Y) a E T n N σ)
    (Finsupp.single σ r) = _
  rw [Finsupp.linearCombination_single]

theorem cXc_supp (n N q : ℕ) (τ : singularChain R E.V q)
    (hτ : τ ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R ({0}ᶜ : Set E.V) q) :
    cXc R (Y := Y) a E T n N q τ = 0 := by
  change Finsupp.linearCombination R
    (fun σ : C(Pt q, E.V) => cX R (Y := Y) a E T n N σ)
    (show C(Pt q, E.V) →₀ R from τ) = 0
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  dsimp only
  rw [cX_zero R a E T n N σ ((Finsupp.mem_supported R _).1 hτ hσ), smul_zero]

/-- Crossing with a relative chain of `(E, E ∖ 0)` of degree `q`. -/
def cXr (n N q : ℕ) : (singularPair R ({0}ᶜ : Set E.V)).X q →ₗ[R]
    (PairChain R Y A X T n →ₗ[R] PairChain R Y A (X × E.V) (crossSub T E) N) :=
  descend R ((singularPairProj R ({0}ᶜ : Set E.V)).f q).hom
    (ImplicitAtlas.Full.HA.singularPairProj_surjective R _ q) (cXc R (Y := Y) a E T n N q)
    (fun τ hτ => cXc_supp R a E T n N q τ
      ((ImplicitAtlas.Full.HA.Impl.LocalExcision.proj_eq_zero R ({0}ᶜ : Set E.V) q τ).1 hτ))

theorem cXr_proj (n N q : ℕ) (τ : singularChain R E.V q) :
    cXr R (Y := Y) a E T n N q (((singularPairProj R ({0}ᶜ : Set E.V)).f q).hom τ) =
      cXc R (Y := Y) a E T n N q τ :=
  descend_apply R _ _ _ _ τ

theorem crossRel_eq (n : ℕ) :
    crossRel R (Y := Y) a E T n = cXr R a E T n (n + E.dim) E.dim := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨τ, rfl⟩ := proj_surj R E E.dim z
  exact (crossRel_proj R a E T n τ).trans (cXr_proj R a E T n (n + E.dim) E.dim τ).symm

/-! #### The Leibniz rule -/

theorem cX_diff_succ (n N q : ℕ) (σ : C(Pt (q + 1), E.V)) :
    pairDiff R (crossSub T E) N ∘ₗ cX R (Y := Y) a E T (n + 1) (N + 1) σ =
      cX R a E T n N σ ∘ₗ pairDiff R T n +
        (-1 : R) ^ (n + 1) • ∑ j : Fin (q + 2),
          (-1 : R) ^ (j : ℕ) • cX R a E T (n + 1) N (σ.comp (ImplicitAtlas.Full.HA.SmallChains.coface q j)) := by
  refine pair_ext R fun c => ?_
  have e : (augmentedDiff Y A (X × E.V) N + augmentedHorizDiff Y A (X × E.V) N)
        (augmentedCross a (n + 1) (N + 1) (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c) =
      augmentedCross a n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1)
          ((augmentedDiff Y A X n + augmentedHorizDiff Y A X n) c) +
        (-1 : ℤ) ^ (n + 1) • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
          augmentedCross a (n + 1) N
            (ImplicitAtlas.Full.HA.SmallChains.single ℤ (σ.comp (ImplicitAtlas.Full.HA.SmallChains.coface q j)) 1) c := by
    rw [LinearMap.add_apply, augmentedDiff_cross, augmentedHorizDiff_cross, LinearMap.add_apply,
      map_add, add_assoc]
    congr 3
    rw [ImplicitAtlas.Full.HA.SmallChains.bd_single, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.coeFn_sum, Finset.sum_apply]
  show (1 : R) ⊗ₜ[ℤ] (augmentedSubspaceChains Y A (crossSub T E) N).mkQ
      ((augmentedDiff Y A (X × E.V) N + augmentedHorizDiff Y A (X × E.V) N)
        (augmentedCross a (n + 1) (N + 1) (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c)) =
    (1 : R) ⊗ₜ[ℤ] (augmentedSubspaceChains Y A (crossSub T E) N).mkQ
        (augmentedCross a n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1)
          ((augmentedDiff Y A X n + augmentedHorizDiff Y A X n) c)) +
      (-1 : R) ^ (n + 1) • ∑ j : Fin (q + 2), (-1 : R) ^ (j : ℕ) •
        ((1 : R) ⊗ₜ[ℤ] (augmentedSubspaceChains Y A (crossSub T E) N).mkQ
          (augmentedCross a (n + 1) N
            (ImplicitAtlas.Full.HA.SmallChains.single ℤ (σ.comp (ImplicitAtlas.Full.HA.SmallChains.coface q j)) 1) c))
  rw [e, map_add, map_smul, map_sum, TensorProduct.tmul_add, one_tmul_zsmul,
    TensorProduct.tmul_sum]
  push_cast
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, one_tmul_zsmul]
  push_cast
  rfl

theorem cX_diff_zeroDeg (n N : ℕ) (σ : C(Pt 0, E.V)) :
    pairDiff R (crossSub T E) N ∘ₗ cX R (Y := Y) a E T (n + 1) (N + 1) σ =
      cX R a E T n N σ ∘ₗ pairDiff R T n := by
  refine pair_ext R fun c => ?_
  show (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
      ((augmentedDiff Y A (X × E.V) N + augmentedHorizDiff Y A (X × E.V) N)
        (augmentedCross a (n + 1) (N + 1) (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c)) =
    (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
      (augmentedCross a n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1)
        ((augmentedDiff Y A X n + augmentedHorizDiff Y A X n) c))
  rw [LinearMap.add_apply, LinearMap.add_apply, augmentedDiff_cross,
    augmentedHorizDiff_cross_of_degree_zero, map_add]

theorem cX_diff_zero_succ (N q : ℕ) (σ : C(Pt (q + 1), E.V)) :
    pairDiff R (crossSub T E) N ∘ₗ cX R (Y := Y) a E T 0 (N + 1) σ =
      ∑ j : Fin (q + 2),
        (-1 : R) ^ (j : ℕ) • cX R a E T 0 N (σ.comp (ImplicitAtlas.Full.HA.SmallChains.coface q j)) := by
  refine pair_ext R fun c => ?_
  have e : (augmentedDiff Y A (X × E.V) N + augmentedHorizDiff Y A (X × E.V) N)
        (augmentedCross a 0 (N + 1) (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        augmentedCross a 0 N
          (ImplicitAtlas.Full.HA.SmallChains.single ℤ (σ.comp (ImplicitAtlas.Full.HA.SmallChains.coface q j)) 1) c := by
    rw [LinearMap.add_apply, augmentedDiff_cross_zero, zero_add, augmentedHorizDiff_cross_zero,
      ImplicitAtlas.Full.HA.SmallChains.bd_single, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.coeFn_sum, Finset.sum_apply]
  show (1 : R) ⊗ₜ[ℤ] (augmentedSubspaceChains Y A (crossSub T E) N).mkQ
      ((augmentedDiff Y A (X × E.V) N + augmentedHorizDiff Y A (X × E.V) N)
        (augmentedCross a 0 (N + 1) (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c)) =
    ∑ j : Fin (q + 2), (-1 : R) ^ (j : ℕ) •
      ((1 : R) ⊗ₜ[ℤ] (augmentedSubspaceChains Y A (crossSub T E) N).mkQ
        (augmentedCross a 0 N
          (ImplicitAtlas.Full.HA.SmallChains.single ℤ (σ.comp (ImplicitAtlas.Full.HA.SmallChains.coface q j)) 1) c))
  rw [e, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, one_tmul_zsmul]
  push_cast
  rfl

theorem cX_diff_zero_zero (N : ℕ) (σ : C(Pt 0, E.V)) :
    pairDiff R (crossSub T E) N ∘ₗ cX R (Y := Y) a E T 0 (N + 1) σ = 0 := by
  refine pair_ext R fun c => ?_
  show (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (p := augmentedSubspaceChains Y A (crossSub T E) N)
      ((augmentedDiff Y A (X × E.V) N + augmentedHorizDiff Y A (X × E.V) N)
        (augmentedCross a 0 (N + 1) (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c)) = 0
  rw [LinearMap.add_apply, augmentedDiff_cross_zero, augmentedHorizDiff_cross_zero_zero,
    add_zero, Submodule.Quotient.mk_zero, TensorProduct.tmul_zero]

theorem cXr_diff_succ (n N q : ℕ) (w : (singularPair R ({0}ᶜ : Set E.V)).X (q + 1)) :
    pairDiff R (crossSub T E) N ∘ₗ cXr R (Y := Y) a E T (n + 1) (N + 1) (q + 1) w =
      cXr R a E T n N (q + 1) w ∘ₗ pairDiff R T n +
        (-1 : R) ^ (n + 1) •
          cXr R a E T (n + 1) N q (((singularPair R ({0}ᶜ : Set E.V)).d (q + 1) q).hom w) := by
  obtain ⟨τ, rfl⟩ := proj_surj R E (q + 1) w
  rw [proj_bd, cXr_proj, cXr_proj, cXr_proj]
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R (q + 1)
    (P := fun τ => pairDiff R (crossSub T E) N ∘ₗ cXc R (Y := Y) a E T (n + 1) (N + 1) (q + 1) τ =
      cXc R a E T n N (q + 1) τ ∘ₗ pairDiff R T n +
        (-1 : R) ^ (n + 1) • cXc R a E T (n + 1) N q (ImplicitAtlas.Full.HA.SmallChains.bd R q τ)) ?_ ?_ ?_ τ
  · simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy, smul_add]
    abel
  intro σ r
  rw [cXc_single, cXc_single, ImplicitAtlas.Full.HA.SmallChains.bd_single', map_sum]
  simp only [map_smul, cXc_single, one_smul]
  rw [LinearMap.comp_smul, cX_diff_succ, LinearMap.smul_comp, smul_add]
  congr 1
  rw [smul_comm, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_smul, mul_comm]

theorem cXr_diff_zeroDeg (n N : ℕ) (w : (singularPair R ({0}ᶜ : Set E.V)).X 0) :
    pairDiff R (crossSub T E) N ∘ₗ cXr R (Y := Y) a E T (n + 1) (N + 1) 0 w =
      cXr R a E T n N 0 w ∘ₗ pairDiff R T n := by
  obtain ⟨τ, rfl⟩ := proj_surj R E 0 w
  rw [cXr_proj, cXr_proj]
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R 0
    (P := fun τ => pairDiff R (crossSub T E) N ∘ₗ cXc R (Y := Y) a E T (n + 1) (N + 1) 0 τ =
      cXc R a E T n N 0 τ ∘ₗ pairDiff R T n) ?_ ?_ ?_ τ
  · simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  · intro x y hx hy
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  intro σ r
  rw [cXc_single, cXc_single, LinearMap.comp_smul, cX_diff_zeroDeg, LinearMap.smul_comp]

theorem cXr_diff_zero_succ (N q : ℕ) (w : (singularPair R ({0}ᶜ : Set E.V)).X (q + 1)) :
    pairDiff R (crossSub T E) N ∘ₗ cXr R (Y := Y) a E T 0 (N + 1) (q + 1) w =
      cXr R a E T 0 N q (((singularPair R ({0}ᶜ : Set E.V)).d (q + 1) q).hom w) := by
  obtain ⟨τ, rfl⟩ := proj_surj R E (q + 1) w
  rw [proj_bd, cXr_proj, cXr_proj]
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R (q + 1)
    (P := fun τ => pairDiff R (crossSub T E) N ∘ₗ cXc R (Y := Y) a E T 0 (N + 1) (q + 1) τ =
      cXc R a E T 0 N q (ImplicitAtlas.Full.HA.SmallChains.bd R q τ)) ?_ ?_ ?_ τ
  · simp only [map_zero, LinearMap.comp_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.comp_add, hx, hy]
  intro σ r
  rw [cXc_single, ImplicitAtlas.Full.HA.SmallChains.bd_single', map_sum]
  simp only [map_smul, cXc_single, one_smul]
  rw [LinearMap.comp_smul, cX_diff_zero_succ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm]

theorem cXr_diff_zero_zero (N : ℕ) (w : (singularPair R ({0}ᶜ : Set E.V)).X 0) :
    pairDiff R (crossSub T E) N ∘ₗ cXr R (Y := Y) a E T 0 (N + 1) 0 w = 0 := by
  obtain ⟨τ, rfl⟩ := proj_surj R E 0 w
  rw [cXr_proj]
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R 0
    (P := fun τ => pairDiff R (crossSub T E) N ∘ₗ cXc R (Y := Y) a E T 0 (N + 1) 0 τ = 0)
    ?_ ?_ ?_ τ
  · simp only [map_zero, LinearMap.comp_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.comp_add, hx, hy, add_zero]
  intro σ r
  rw [cXc_single, LinearMap.comp_smul, cX_diff_zero_zero, smul_zero]

/-! #### One step with the orientation lines -/

def stepq (F : ObsSpace) (n N q : ℕ) :
    ((singularPair R ({0}ᶜ : Set E.V)).X q ⊗[R] Line R E) →ₗ[R]
      (PairChain R Y A X T n ⊗[R] Line R F →ₗ[R]
        PairChain R Y A (X × E.V) (crossSub T E) N ⊗[R] Line R (F.prod E)) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun (z : (singularPair R ({0}ᶜ : Set E.V)).X q) (u : Line R E) =>
      TensorProduct.map (cXr R (Y := Y) a E T n N q z) ((lineMul R F E).flip u))
    (fun z z' u => by simp only [map_add, TensorProduct.map_add_left])
    (fun r z u => by simp only [map_smul, TensorProduct.map_smul_left])
    (fun z u u' => by simp only [map_add, TensorProduct.map_add_right])
    (fun r z u => by simp only [map_smul, TensorProduct.map_smul_right]))

theorem stepq_tmul (F : ObsSpace) (n N q : ℕ) (z : (singularPair R ({0}ᶜ : Set E.V)).X q)
    (u : Line R E) :
    stepq R (Y := Y) a E T F n N q (z ⊗ₜ[R] u) =
      TensorProduct.map (cXr R (Y := Y) a E T n N q z) ((lineMul R F E).flip u) :=
  rfl

theorem step_eq (F : ObsSpace) (n : ℕ) :
    step R (Y := Y) a E T n F = stepq R a E T F n (n + E.dim) E.dim := by
  refine TensorProduct.ext' fun z u => ?_
  show TensorProduct.map (crossRel R (Y := Y) a E T n z) ((lineMul R F E).flip u) =
    TensorProduct.map (cXr R (Y := Y) a E T n (n + E.dim) E.dim z) ((lineMul R F E).flip u)
  rw [crossRel_eq]

theorem stepq_cast (F : ObsSpace) (n : ℕ) {N N' : ℕ} (h : N = N') (q : ℕ)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X q ⊗[R] Line R E) :
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        stepq R (Y := Y) a E T F n N q z = stepq R a E T F n N' q z := by
  subst h
  rw [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_comp]

theorem stepq_diff_succ (F : ObsSpace) (n N q : ℕ)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X (q + 1) ⊗[R] Line R E) :
    TensorProduct.map (pairDiff R (crossSub T E) N) LinearMap.id ∘ₗ
        stepq R (Y := Y) a E T F (n + 1) (N + 1) (q + 1) z =
      stepq R a E T F n N (q + 1) z ∘ₗ TensorProduct.map (pairDiff R T n) LinearMap.id +
        (-1 : R) ^ (n + 1) • stepq R a E T F (n + 1) N q
          (TensorProduct.map (((singularPair R ({0}ᶜ : Set E.V)).d (q + 1) q).hom)
            LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
  | add x y hx hy =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy, smul_add]
    abel
  | tmul w u =>
    refine TensorProduct.ext' fun c l => ?_
    have h := LinearMap.congr_fun (cXr_diff_succ R (Y := Y) a E T n N q w) c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
    show pairDiff R (crossSub T E) N (cXr R (Y := Y) a E T (n + 1) (N + 1) (q + 1) w c) ⊗ₜ[R]
          lineMul R F E l u =
      cXr R (Y := Y) a E T n N (q + 1) w (pairDiff R T n c) ⊗ₜ[R] lineMul R F E l u +
        (-1 : R) ^ (n + 1) •
          (cXr R (Y := Y) a E T (n + 1) N q
              (((singularPair R ({0}ᶜ : Set E.V)).d (q + 1) q).hom w) c ⊗ₜ[R]
            lineMul R F E l u)
    rw [h, TensorProduct.add_tmul, TensorProduct.smul_tmul']

theorem stepq_diff_zeroDeg (F : ObsSpace) (n N : ℕ)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X 0 ⊗[R] Line R E) :
    TensorProduct.map (pairDiff R (crossSub T E) N) LinearMap.id ∘ₗ
        stepq R (Y := Y) a E T F (n + 1) (N + 1) 0 z =
      stepq R a E T F n N 0 z ∘ₗ TensorProduct.map (pairDiff R T n) LinearMap.id := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul w u =>
    refine TensorProduct.ext' fun c l => ?_
    have h := LinearMap.congr_fun (cXr_diff_zeroDeg R (Y := Y) a E T n N w) c
    simp only [LinearMap.comp_apply] at h
    show pairDiff R (crossSub T E) N (cXr R (Y := Y) a E T (n + 1) (N + 1) 0 w c) ⊗ₜ[R]
          lineMul R F E l u =
      cXr R (Y := Y) a E T n N 0 w (pairDiff R T n c) ⊗ₜ[R] lineMul R F E l u
    rw [h]

theorem stepq_diff (F : ObsSpace) (n N q : ℕ)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X q ⊗[R] Line R E)
    (hz : TensorProduct.map (((singularPair R ({0}ᶜ : Set E.V)).d q (q - 1)).hom)
      LinearMap.id z = 0) :
    TensorProduct.map (pairDiff R (crossSub T E) N) LinearMap.id ∘ₗ
        stepq R (Y := Y) a E T F (n + 1) (N + 1) q z =
      stepq R a E T F n N q z ∘ₗ TensorProduct.map (pairDiff R T n) LinearMap.id := by
  cases q with
  | zero => exact stepq_diff_zeroDeg R a E T F n N z
  | succ p =>
    have hz' : TensorProduct.map (((singularPair R ({0}ᶜ : Set E.V)).d (p + 1) p).hom)
        LinearMap.id z = 0 := hz
    rw [stepq_diff_succ, hz', map_zero, smul_zero, add_zero]

theorem stepq_diff_zero (F : ObsSpace) (N q : ℕ)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X q ⊗[R] Line R E)
    (hz : TensorProduct.map (((singularPair R ({0}ᶜ : Set E.V)).d q (q - 1)).hom)
      LinearMap.id z = 0) :
    TensorProduct.map (pairDiff R (crossSub T E) N) LinearMap.id ∘ₗ
        stepq R (Y := Y) a E T F 0 (N + 1) q z = 0 := by
  cases q with
  | zero =>
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero]
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy, add_zero]
    | tmul w u =>
      refine TensorProduct.ext' fun c l => ?_
      have h := LinearMap.congr_fun (cXr_diff_zero_zero R (Y := Y) a E T N w) c
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
      show pairDiff R (crossSub T E) N (cXr R (Y := Y) a E T 0 (N + 1) 0 w c) ⊗ₜ[R]
            lineMul R F E l u = 0
      rw [h, TensorProduct.zero_tmul]
  | succ p =>
    have hz' : TensorProduct.map (((singularPair R ({0}ᶜ : Set E.V)).d (p + 1) p).hom)
        LinearMap.id z = 0 := hz
    have key : ∀ y : (singularPair R ({0}ᶜ : Set E.V)).X (p + 1) ⊗[R] Line R E,
        TensorProduct.map (pairDiff R (crossSub T E) N) LinearMap.id ∘ₗ
            stepq R (Y := Y) a E T F 0 (N + 1) (p + 1) y =
          stepq R a E T F 0 N p
            (TensorProduct.map (((singularPair R ({0}ᶜ : Set E.V)).d (p + 1) p).hom)
              LinearMap.id y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero]
      | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]
      | tmul w u =>
        refine TensorProduct.ext' fun c l => ?_
        have h := LinearMap.congr_fun (cXr_diff_zero_succ R (Y := Y) a E T N p w) c
        simp only [LinearMap.comp_apply] at h
        show pairDiff R (crossSub T E) N (cXr R (Y := Y) a E T 0 (N + 1) (p + 1) w c) ⊗ₜ[R]
              lineMul R F E l u =
          cXr R (Y := Y) a E T 0 N p
              (((singularPair R ({0}ᶜ : Set E.V)).d (p + 1) p).hom w) c ⊗ₜ[R]
            lineMul R F E l u
        rw [h]
    rw [key, hz', map_zero]

theorem map_comp_id {M N P Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (f : N →ₗ[R] P) (g : M →ₗ[R] N) :
    TensorProduct.map (f ∘ₗ g) (LinearMap.id : Q →ₗ[R] Q) =
      TensorProduct.map f LinearMap.id ∘ₗ TensorProduct.map g LinearMap.id := by
  rw [← TensorProduct.map_comp, LinearMap.id_comp]

theorem step_diff (F : ObsSpace) (z : ImplicitAtlas.Full.FA.CycleProduct.Top R E.V E.dim)
    (hz : TensorProduct.map (((singularPair R ({0}ᶜ : Set E.V)).d E.dim (E.dim - 1)).hom)
      LinearMap.id z = 0)
    (n n1 : ℕ) (hn : n1 = n + 1) (h : n1 + E.dim = n + E.dim + 1) :
    TensorProduct.map (pairDiff R (crossSub T E) (n + E.dim) ∘ₗ (pairCast R h).toLinearMap)
        LinearMap.id ∘ₗ step R (Y := Y) a E T n1 F z =
      step R a E T n F z ∘ₗ
        TensorProduct.map (pairDiff R T n ∘ₗ (pairCast R hn).toLinearMap) LinearMap.id := by
  subst hn
  rw [map_comp_id, LinearMap.comp_assoc, step_eq, step_eq, stepq_cast,
    stepq_diff R a E T F n (n + E.dim) E.dim z hz]
  rfl

theorem step_diff_zero (F : ObsSpace) (z : ImplicitAtlas.Full.FA.CycleProduct.Top R E.V E.dim)
    (hz : TensorProduct.map (((singularPair R ({0}ᶜ : Set E.V)).d E.dim (E.dim - 1)).hom)
      LinearMap.id z = 0)
    (m : ℕ) (h : 0 + E.dim = m + 1) :
    TensorProduct.map (pairDiff R (crossSub T E) m ∘ₗ (pairCast R h).toLinearMap)
        LinearMap.id ∘ₗ step R (Y := Y) a E T 0 F z = 0 := by
  rw [map_comp_id, LinearMap.comp_assoc, step_eq, stepq_cast,
    stepq_diff_zero R a E T F m E.dim z hz]

end Cross

/-! ### Iterated crossings and the differential -/

section Iterate
variable {I : Type} {Y : MFSet I} {A : Type} [LinearOrder A]

theorem crossAll_diff_succ : ∀ (k : ℕ) (s : Fin k → Seed R A)
    (_ : ∀ i, TensorProduct.map
      (((singularPair R ({0}ᶜ : Set (s i).obs.V)).d (s i).obs.dim ((s i).obs.dim - 1)).hom)
      LinearMap.id (s i).val = 0)
    (W : TopCat.{0}) (T : Set W) (F : ObsSpace) (n n1 : ℕ) (hn : n1 = n + 1)
    (h : degAll R k s n1 = degAll R k s n + 1),
    TensorProduct.map (pairDiff R (subAll R k s W T) (degAll R k s n) ∘ₗ
        (pairCast R h).toLinearMap) LinearMap.id ∘ₗ crossAll R Y k s W T F n1 =
      crossAll R Y k s W T F n ∘ₗ
        TensorProduct.map (pairDiff R T n ∘ₗ (pairCast R hn).toLinearMap) LinearMap.id
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, s, hs, W, T, F, n, n1, hn, h => by
    have e1 : n1 + (s 0).obs.dim = n + (s 0).obs.dim + 1 := by omega
    have IH := crossAll_diff_succ k (Fin.tail s) (fun i => hs i.succ)
      (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs) (F.prod (s 0).obs)
      (n + (s 0).obs.dim) (n1 + (s 0).obs.dim) e1 h
    have ST := step_diff R (Y := Y) (s 0).idx (s 0).obs T F (s 0).val (hs 0) n n1 hn e1
    exact (congrArg (fun f => f ∘ₗ step R (Y := Y) (s 0).idx (s 0).obs T n1 F (s 0).val) IH).trans
      (congrArg (fun f => crossAll R Y k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))
        (crossSub T (s 0).obs) (F.prod (s 0).obs) (n + (s 0).obs.dim) ∘ₗ f) ST)

theorem crossAll_diff_zero : ∀ (k : ℕ) (s : Fin k → Seed R A)
    (_ : ∀ i, TensorProduct.map
      (((singularPair R ({0}ᶜ : Set (s i).obs.V)).d (s i).obs.dim ((s i).obs.dim - 1)).hom)
      LinearMap.id (s i).val = 0)
    (W : TopCat.{0}) (T : Set W) (F : ObsSpace) (n : ℕ) (_ : n = 0) (m : ℕ)
    (h : degAll R k s n = m + 1),
    TensorProduct.map (pairDiff R (subAll R k s W T) m ∘ₗ (pairCast R h).toLinearMap)
        LinearMap.id ∘ₗ crossAll R Y k s W T F n = 0
  | 0, s, _, W, T, F, n, hn, m, h => by
    have : n = m + 1 := h
    omega
  | k + 1, s, hs, W, T, F, n, hn, m, h => by
    subst hn
    change (TensorProduct.map (pairDiff R (subAll R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))
          (crossSub T (s 0).obs)) m ∘ₗ (pairCast R h).toLinearMap) LinearMap.id ∘ₗ
        crossAll R Y k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs)
          (F.prod (s 0).obs) (0 + (s 0).obs.dim)) ∘ₗ
        step R (Y := Y) (s 0).idx (s 0).obs T 0 F (s 0).val = 0
    rcases Nat.eq_zero_or_pos (s 0).obs.dim with hd | hd
    · rw [crossAll_diff_zero k (Fin.tail s) (fun i => hs i.succ) _ _ _ (0 + (s 0).obs.dim)
        (by omega) m h, LinearMap.zero_comp]
    · obtain ⟨p, hp⟩ : ∃ p, (s 0).obs.dim = p + 1 := ⟨(s 0).obs.dim - 1, by omega⟩
      have e1 : 0 + (s 0).obs.dim = 0 + p + 1 := by omega
      have h' : degAll R k (Fin.tail s) (0 + (s 0).obs.dim) =
          degAll R k (Fin.tail s) (0 + p) + 1 := by
        rw [degAll_eq, degAll_eq]
        omega
      have em : degAll R k (Fin.tail s) (0 + p) = m := by
        have h0 : degAll R k (Fin.tail s) (0 + (s 0).obs.dim) = m + 1 := h
        omega
      subst em
      have CA := crossAll_diff_succ R (Y := Y) k (Fin.tail s) (fun i => hs i.succ)
        (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs) (F.prod (s 0).obs) (0 + p)
        (0 + (s 0).obs.dim) e1 h'
      have ST := step_diff_zero R (Y := Y) (s 0).idx (s 0).obs T F (s 0).val (hs 0) (0 + p) e1
      refine (congrArg (fun f => f ∘ₗ
        step R (Y := Y) (s 0).idx (s 0).obs T 0 F (s 0).val) CA).trans ?_
      exact (congrArg (fun f => crossAll R Y k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))
        (crossSub T (s 0).obs) (F.prod (s 0).obs) (0 + p) ∘ₗ f) ST).trans (LinearMap.comp_zero _)

end Iterate

/-! ### Naturality -/

theorem lineCast_comp (F G H : ObsSpace) (Ψ₁ : F.V ≃L[ℝ] G.V) (Ψ₂ : G.V ≃L[ℝ] H.V) :
    lineCast R G H Ψ₂ ∘ₗ lineCast R F G Ψ₁ = lineCast R F H (Ψ₁.trans Ψ₂) := by
  have h1 := obsDim_eq Ψ₁
  have h2 := obsDim_eq Ψ₂
  cases F with
  | @mk V i1 i2 i3 d hd =>
    cases G with
    | @mk V' j1 j2 j3 d' hd' =>
      cases H with
      | @mk V'' l1 l2 l3 d'' hd'' =>
        change d = d' at h1
        change d' = d'' at h2
        subst h1
        subst h2
        refine LinearMap.ext fun u => LinearMap.ext fun x => ?_
        show u ((HomologicalComplex.homologyMap (pm R Ψ₁.symm) d).hom
            ((HomologicalComplex.homologyMap (pm R Ψ₂.symm) d).hom x)) =
          u ((HomologicalComplex.homologyMap (pm R (Ψ₁.trans Ψ₂).symm) d).hom x)
        have h : pm R Ψ₂.symm ≫ pm R Ψ₁.symm = pm R (Ψ₁.trans Ψ₂).symm :=
          pm_comp R Ψ₂.symm Ψ₁.symm
        rw [← h, HomologicalComplex.homologyMap_comp]
        rfl

theorem lineMul_natural (F E F₂ E₂ : ObsSpace) (ρF : F.V ≃L[ℝ] F₂.V) (ρ : E.V ≃L[ℝ] E₂.V)
    (l : Line R F) (u : Line R E) :
    lineCast R (F.prod E) (F₂.prod E₂) (ρF.prod ρ) (lineMul R F E l u) =
      lineMul R F₂ E₂ (lineCast R F F₂ ρF l) (lineCast R E E₂ ρ u) := by
  have h1 := obsDim_eq ρF
  have h2 := obsDim_eq ρ
  cases F with
  | @mk V i1 i2 i3 d hd =>
    cases F₂ with
    | @mk V' j1 j2 j3 d' hd' =>
      cases E with
      | @mk W k1 k2 k3 e he =>
        cases E₂ with
        | @mk W' l1 l2 l3 e' he' =>
          change d = d' at h1
          change e = e' at h2
          subst h1
          subst h2
          exact (prodDual_tr R (ContinuousLinearEquiv.refl ℝ (V × W))
            (ContinuousLinearEquiv.refl ℝ (V' × W')) ρF ρ (ρF.prod ρ) (fun _ _ => rfl)
            d e (d + e) rfl hd he hd' he' l u).symm

section Natural
variable {A : Type} [LinearOrder A]

/-- The map of the iterated product spaces. -/
def mapAll : (k : ℕ) → (s s₂ : Fin k → Seed R A) →
    (∀ i, (s i).obs.V ≃L[ℝ] (s₂ i).obs.V) → (W W₂ : TopCat.{0}) → C(W, W₂) →
    C(spaceAll R k s W, spaceAll R k s₂ W₂)
  | 0, _, _, _, _, _, f => f
  | k + 1, s, s₂, ρ, W, W₂, f =>
    mapAll k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ) (TopCat.of (W × (s 0).obs.V))
      (TopCat.of (W₂ × (s₂ 0).obs.V)) (f.prodMap (toC (ρ 0)))

/-- The identification of the iterated obstruction spaces. -/
def obsMapAll : (k : ℕ) → (s s₂ : Fin k → Seed R A) →
    (∀ i, (s i).obs.V ≃L[ℝ] (s₂ i).obs.V) → (F F₂ : ObsSpace) → (F.V ≃L[ℝ] F₂.V) →
    (obsAll R k s F).V ≃L[ℝ] (obsAll R k s₂ F₂).V
  | 0, _, _, _, _, _, ρF => ρF
  | k + 1, s, s₂, ρ, F, F₂, ρF =>
    obsMapAll k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ) (F.prod (s 0).obs)
      (F₂.prod (s₂ 0).obs) (ρF.prod (ρ 0))

theorem crossSub_mapsTo {X X₂ : Type} {T : Set X} {T₂ : Set X₂} (E E₂ : ObsSpace)
    (ρ : E.V ≃L[ℝ] E₂.V) (f : X → X₂) (hf : MapsTo f T T₂) :
    MapsTo (fun p : X × E.V => (f p.1, ρ p.2)) (crossSub T E) (crossSub T₂ E₂) := by
  intro p hp
  rcases (mem_crossSub T E p).1 hp with h | h
  · exact (mem_crossSub T₂ E₂ _).2 (Or.inl (hf h))
  · exact (mem_crossSub T₂ E₂ _).2 (Or.inr fun h0 => h (ρ.map_eq_zero_iff.1 h0))

theorem mapAll_mapsTo : ∀ (k : ℕ) (s s₂ : Fin k → Seed R A)
    (ρ : ∀ i, (s i).obs.V ≃L[ℝ] (s₂ i).obs.V) (W W₂ : TopCat.{0}) (f : C(W, W₂)) (T : Set W)
    (T₂ : Set W₂), MapsTo f T T₂ →
    MapsTo (mapAll R k s s₂ ρ W W₂ f) (subAll R k s W T) (subAll R k s₂ W₂ T₂)
  | 0, _, _, _, _, _, _, _, _, hf => hf
  | k + 1, s, s₂, ρ, W, W₂, f, T, T₂, hf =>
    mapAll_mapsTo k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ)
      (TopCat.of (W × (s 0).obs.V)) (TopCat.of (W₂ × (s₂ 0).obs.V)) (f.prodMap (toC (ρ 0)))
      (crossSub T (s 0).obs) (crossSub T₂ (s₂ 0).obs)
      (crossSub_mapsTo (s 0).obs (s₂ 0).obs (ρ 0) f hf)

theorem collect_natural : ∀ (k : ℕ) (s s₂ : Fin k → Seed R A)
    (ρ : ∀ i, (s i).obs.V ≃L[ℝ] (s₂ i).obs.V) (W W₂ : TopCat.{0}) (f : C(W, W₂))
    (p : spaceAll R k s W),
    collect R k s₂ W₂ (mapAll R k s s₂ ρ W W₂ f p) =
      (f (collect R k s W p).1, fun i => ρ i ((collect R k s W p).2 i))
  | 0, _, _, _, _, _, _, _ => Prod.ext rfl (funext fun i => i.elim0)
  | k + 1, s, s₂, ρ, W, W₂, f, p => by
    have IH := collect_natural k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ)
      (TopCat.of (W × (s 0).obs.V)) (TopCat.of (W₂ × (s₂ 0).obs.V)) (f.prodMap (toC (ρ 0))) p
    generalize hq : collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p = q at IH
    have e : collect R (k + 1) s W p =
        (q.1.1, Fin.cons (α := fun i => (s i).obs.V) q.1.2 q.2) := by
      rw [← hq]
      rfl
    have e2 : collect R (k + 1) s₂ W₂ (mapAll R (k + 1) s s₂ ρ W W₂ f p) =
        (f q.1.1, Fin.cons (α := fun i => (s₂ i).obs.V) (ρ 0 q.1.2)
          (fun i => ρ i.succ (q.2 i))) := by
      show ((collect R k (Fin.tail s₂) (TopCat.of (W₂ × (s₂ 0).obs.V))
          (mapAll R k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ) _ _
            (f.prodMap (toC (ρ 0))) p)).1.1,
        Fin.cons (α := fun i => (s₂ i).obs.V)
          (collect R k (Fin.tail s₂) (TopCat.of (W₂ × (s₂ 0).obs.V))
            (mapAll R k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ) _ _
              (f.prodMap (toC (ρ 0))) p)).1.2
          (collect R k (Fin.tail s₂) (TopCat.of (W₂ × (s₂ 0).obs.V))
            (mapAll R k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ) _ _
              (f.prodMap (toC (ρ 0))) p)).2) = _
      rw [IH]
      rfl
    rw [e2, e]
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem obsCollect_natural : ∀ (k : ℕ) (s s₂ : Fin k → Seed R A)
    (ρ : ∀ i, (s i).obs.V ≃L[ℝ] (s₂ i).obs.V) (F F₂ : ObsSpace) (ρF : F.V ≃L[ℝ] F₂.V)
    (x : (obsAll R k s F).V),
    obsCollect R k s₂ F₂ (obsMapAll R k s s₂ ρ F F₂ ρF x) =
      (ρF (obsCollect R k s F x).1, fun i => ρ i ((obsCollect R k s F x).2 i))
  | 0, _, _, _, _, _, _, _ => Prod.ext rfl (funext fun i => i.elim0)
  | k + 1, s, s₂, ρ, F, F₂, ρF, x => by
    have IH := obsCollect_natural k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ)
      (F.prod (s 0).obs) (F₂.prod (s₂ 0).obs) (ρF.prod (ρ 0)) x
    generalize hq : obsCollect R k (Fin.tail s) (F.prod (s 0).obs) x = q at IH
    have e : obsCollect R (k + 1) s F x = consEquiv R s F q := by
      rw [← hq]
      rfl
    have e2 : obsCollect R (k + 1) s₂ F₂ (obsMapAll R (k + 1) s s₂ ρ F F₂ ρF x) =
        consEquiv R s₂ F₂ (obsCollect R k (Fin.tail s₂) (F₂.prod (s₂ 0).obs)
          (obsMapAll R k (Fin.tail s) (Fin.tail s₂) (fun i => ρ i.succ) (F.prod (s 0).obs)
            (F₂.prod (s₂ 0).obs) (ρF.prod (ρ 0)) x)) := rfl
    rw [e2, IH, e]
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem step_natural {I : Type} {Y : MFSet I} (a a₂ : A) (ha : a₂ = a) (E E₂ : ObsSpace)
    (ρ : E.V ≃L[ℝ] E₂.V) (z : ImplicitAtlas.Full.FA.CycleProduct.Top R E.V E.dim)
    (z₂ : ImplicitAtlas.Full.FA.CycleProduct.Top R E₂.V E₂.dim) (hz : topCast R E E₂ ρ z = z₂)
    {X X₂ : Type} [TopologicalSpace X] [TopologicalSpace X₂] (T : Set X) (T₂ : Set X₂)
    (f : C(X, X₂)) (hf : MapsTo f T T₂) (F F₂ : ObsSpace) (ρF : F.V ≃L[ℝ] F₂.V) (n n₂ : ℕ)
    (hn : n = n₂) (h : n + E.dim = n₂ + E₂.dim) :
    TensorProduct.map ((pairCast R h).toLinearMap ∘ₗ
          pushSpace R (Y := Y) (A := A) (f.prodMap (toC ρ))
            (crossSub_mapsTo E E₂ ρ f hf) (n + E.dim))
        (lineCast R (F.prod E) (F₂.prod E₂) (ρF.prod ρ)) ∘ₗ step R (Y := Y) a E T n F z =
      step R a₂ E₂ T₂ n₂ F₂ z₂ ∘ₗ
        TensorProduct.map ((pairCast R hn).toLinearMap ∘ₗ pushSpace R f hf n)
          (lineCast R F F₂ ρF) := by
  subst ha
  subst hz
  subst hn
  have hcross : ∀ (N q : ℕ) (w : (singularPair R ({0}ᶜ : Set E.V)).X q),
      pushSpace R (Y := Y) (A := A) (f.prodMap (toC ρ)) (crossSub_mapsTo E E₂ ρ f hf) N ∘ₗ
          cXr R (Y := Y) a₂ E T n N q w =
        cXr R a₂ E₂ T₂ n N q (((pm R ρ).f q).hom' w) ∘ₗ pushSpace R f hf n := by
    intro N q w
    obtain ⟨τ, rfl⟩ := proj_surj R E q w
    have e : ((pm R ρ).f q).hom' (((singularPairProj R ({0}ᶜ : Set E.V)).f q).hom τ) =
        ((singularPairProj R ({0}ᶜ : Set E₂.V)).f q).hom
          (ImplicitAtlas.Full.HA.SmallChains.push R q (toC ρ) τ) :=
      pairMap_apply_proj R _ _ (toC ρ) (toC_mapsTo ρ) q τ
    rw [cXr_proj, e, cXr_proj]
    refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R q
      (P := fun τ => pushSpace R (Y := Y) (A := A) (f.prodMap (toC ρ))
          (crossSub_mapsTo E E₂ ρ f hf) N ∘ₗ cXc R (Y := Y) a₂ E T n N q τ =
        cXc R a₂ E₂ T₂ n N q (ImplicitAtlas.Full.HA.SmallChains.push R q (toC ρ) τ) ∘ₗ pushSpace R f hf n)
      ?_ ?_ ?_ τ
    · simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    · intro x y hx hy
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    intro σ r
    rw [cXc_single, ImplicitAtlas.Full.HA.SmallChains.push_single, cXc_single, LinearMap.comp_smul,
      LinearMap.smul_comp]
    refine congrArg _ (pair_ext R fun c => ?_)
    have key := augmentedPush_cross (A := A) (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) f
      (toC ρ) a₂ n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c
    rw [ImplicitAtlas.Full.HA.SmallChains.push_single] at key
    show (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
        (augmentedPush Y Y A (X × E.V) (X₂ × E₂.V) (FaceIndex.Hom.id Y.toFaceIndex)
          (f.prodMap (toC ρ)) N (augmentedCross a₂ n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c)) =
      (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
        (augmentedCross a₂ n N (ImplicitAtlas.Full.HA.SmallChains.single ℤ ((toC ρ).comp σ) 1)
          (augmentedPush Y Y A X X₂ (FaceIndex.Hom.id Y.toFaceIndex) f n c))
    rw [key]
  have hline := lineMul_natural R F E F₂ E₂ ρF ρ
  have htop : ∀ (w : (singularPair R ({0}ᶜ : Set E.V)).X E.dim) (u : Line R E)
      (c : PairChain R Y A X T n) (l : Line R F),
      TensorProduct.map (pushSpace R (Y := Y) (A := A) (f.prodMap (toC ρ))
            (crossSub_mapsTo E E₂ ρ f hf) (n + E.dim))
          (lineCast R (F.prod E) (F₂.prod E₂) (ρF.prod ρ))
          (cXr R (Y := Y) a₂ E T n (n + E.dim) E.dim w c ⊗ₜ[R] lineMul R F E l u) =
        cXr R a₂ E₂ T₂ n (n + E.dim) E.dim (((pm R ρ).f E.dim).hom' w)
            (pushSpace R f hf n c) ⊗ₜ[R]
          lineMul R F₂ E₂ (lineCast R F F₂ ρF l) (lineCast R E E₂ ρ u) := by
    intro w u c l
    have hc := LinearMap.congr_fun (hcross (n + E.dim) E.dim w) c
    simp only [LinearMap.comp_apply] at hc
    rw [TensorProduct.map_tmul, hc, hline]
  have hdim := obsDim_eq ρ
  revert z h htop
  cases E with
  | @mk V i1 i2 i3 d hd =>
    cases E₂ with
    | @mk V' j1 j2 j3 d' hd' =>
      change d = d' at hdim
      subst hdim
      intro z h htop
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
      | tmul w u =>
        rw [step_eq, step_eq]
        refine TensorProduct.ext' fun c l => ?_
        exact htop w u c l

theorem crossAll_natural {I : Type} {Y : MFSet I} : ∀ (k : ℕ) (s s₂ : Fin k → Seed R A)
    (_ : ∀ i, (s₂ i).idx = (s i).idx) (ρ : ∀ i, (s i).obs.V ≃L[ℝ] (s₂ i).obs.V)
    (_ : ∀ i, topCast R _ _ (ρ i) (s i).val = (s₂ i).val) (W W₂ : TopCat.{0}) (T : Set W)
    (T₂ : Set W₂) (f : C(W, W₂)) (hf : MapsTo f T T₂) (F F₂ : ObsSpace) (ρF : F.V ≃L[ℝ] F₂.V)
    (n n₂ : ℕ) (hn : n = n₂) (h : degAll R k s n = degAll R k s₂ n₂),
    TensorProduct.map ((pairCast R h).toLinearMap ∘ₗ
          pushSpace R (Y := Y) (A := A) (mapAll R k s s₂ ρ W W₂ f)
            (mapAll_mapsTo R k s s₂ ρ W W₂ f T T₂ hf) (degAll R k s n))
        (lineCast R (obsAll R k s F) (obsAll R k s₂ F₂) (obsMapAll R k s s₂ ρ F F₂ ρF)) ∘ₗ
        crossAll R Y k s W T F n =
      crossAll R Y k s₂ W₂ T₂ F₂ n₂ ∘ₗ
        TensorProduct.map ((pairCast R hn).toLinearMap ∘ₗ pushSpace R f hf n)
          (lineCast R F F₂ ρF)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, s, s₂, hidx, ρ, hval, W, W₂, T, T₂, f, hf, F, F₂, ρF, n, n₂, hn, h => by
    have hd : (s 0).obs.dim = (s₂ 0).obs.dim := obsDim_eq (ρ 0)
    have hn' : n + (s 0).obs.dim = n₂ + (s₂ 0).obs.dim := by omega
    have IH := crossAll_natural (Y := Y) k (Fin.tail s) (Fin.tail s₂) (fun i => hidx i.succ)
      (fun i => ρ i.succ) (fun i => hval i.succ) (TopCat.of (W × (s 0).obs.V))
      (TopCat.of (W₂ × (s₂ 0).obs.V)) (crossSub T (s 0).obs) (crossSub T₂ (s₂ 0).obs)
      (f.prodMap (toC (ρ 0))) (crossSub_mapsTo (s 0).obs (s₂ 0).obs (ρ 0) f hf)
      (F.prod (s 0).obs) (F₂.prod (s₂ 0).obs) (ρF.prod (ρ 0)) _ _ hn' h
    have ST := step_natural R (Y := Y) (s 0).idx (s₂ 0).idx (hidx 0) (s 0).obs (s₂ 0).obs (ρ 0)
      (s 0).val (s₂ 0).val (hval 0) T T₂ f hf F F₂ ρF n n₂ hn hn'
    exact (congrArg (fun g => g ∘ₗ step R (Y := Y) (s 0).idx (s 0).obs T n F (s 0).val)
      IH).trans (congrArg (fun g => crossAll R Y k (Fin.tail s₂) (TopCat.of (W₂ × (s₂ 0).obs.V))
        (crossSub T₂ (s₂ 0).obs) (F₂.prod (s₂ 0).obs) (n₂ + (s₂ 0).obs.dim) ∘ₗ g) ST)

end Natural

/-! ### The two laws -/

/-- **L6 and L7** for the canonical formula. -/
theorem proved :
    (∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I')
    (A A' X X' X₂ X₂' : Type) [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X₂]
    [TopologicalSpace X₂'] [LinearOrder A] [LinearOrder A']
    (T : Set X) (T' : Set X') (T₂ : Set X₂) (T₂' : Set X₂') (F F' F₂ F₂' : ObsSpace)
    (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (κ₂ : StepData R Y Y' A A' X₂ X₂' T₂ T₂' F₂ F₂' New)
    (_ : κ₂.φ = κ.φ) (_ : κ₂.e = κ.e) (_ : ∀ c, (κ₂.seed c).idx = (κ.seed c).idx)
    (ρ : ∀ c, (κ.seed c).obs.V ≃L[ℝ] (κ₂.seed c).obs.V)
    (_ : ∀ c, topCast R _ _ (ρ c) (κ.seed c).val = (κ₂.seed c).val)
    (f : C(X, X₂)) (hf : MapsTo f T T₂) (f' : C(X', X₂')) (hf' : MapsTo f' T' T₂')
    (ρF : F.V ≃L[ℝ] F₂.V) (ρF' : F'.V ≃L[ℝ] F₂'.V)
    (_ : ∀ x v, κ₂.g (f x, fun c => ρ c (v c)) = f' (κ.g (x, v)))
    (_ : ∀ u v, κ₂.obsEquiv (ρF u, fun c => ρ c (v c)) = ρF' (κ.obsEquiv (u, v)))
    (k : ℕ) (en : Fin k ≃ New) (n : ℕ) (h : n + κ.degree = n + κ₂.degree),
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map (pushSpace R f' hf' (n + κ.degree)) (lineCast R F' F₂' ρF') ∘ₗ
        κ.canonical en n =
      κ₂.canonical en n ∘ₗ TensorProduct.map (pushSpace R f hf n) (lineCast R F F₂ ρF)) ∧
    (FaceOrientationWellPosed →
  ∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A A' X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']
    (T : Set X) (T' : Set X') (F F' : ObsSpace) (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (_ : ∀ c, TensorProduct.map
      (((singularPair R ({0}ᶜ : Set (κ.seed c).obs.V)).d (κ.seed c).obs.dim
        ((κ.seed c).obs.dim - 1)).hom) LinearMap.id (κ.seed c).val = 0)
    (k : ℕ) (en : Fin k ≃ New),
    (∀ (n : ℕ) (h : n + 1 + κ.degree = n + κ.degree + 1),
      TensorProduct.map (pairDiff R T' (n + κ.degree)) LinearMap.id ∘ₗ
          TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en (n + 1) =
        κ.canonical en n ∘ₗ TensorProduct.map (pairDiff R T n) LinearMap.id) ∧
    (∀ (m : ℕ) (h : 0 + κ.degree = m + 1),
      TensorProduct.map (pairDiff R T' m) LinearMap.id ∘ₗ
          TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en 0 = 0)) := by
  constructor
  · intro R _ I I' Y Y' A A' X X' X₂ X₂' _ _ _ _ _ _ T T' T₂ T₂' F F' F₂ F₂' New _ κ κ₂ hφ he
      hidx ρ hval f hf f' hf' ρF ρF' hg hobs k en n h
    have hD : degAll R k (κ.seeds en) n = degAll R k (κ₂.seeds en) n := by
      rw [degAll_eq, degAll_eq]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => obsDim_eq (ρ (en i)))
    have C := crossAll_natural R (Y := Y) (A := A') k (κ.seeds en) (κ₂.seeds en)
      (fun i => hidx (en i)) (fun i => ρ (en i)) (fun i => hval (en i)) (TopCat.of X)
      (TopCat.of X₂) T T₂ f hf F F₂ ρF n n rfl hD
    set M := mapAll R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) (TopCat.of X)
      (TopCat.of X₂) f with hM
    have hMT := mapAll_mapsTo R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) (TopCat.of X)
      (TopCat.of X₂) f T T₂ hf
    -- the deformation spaces
    have hpi : ∀ v : (i : Fin k) → (κ.seeds en i).obs.V,
        κ₂.piEnum en (fun i => ρ (en i) (v i)) = fun c => ρ c (κ.piEnum en v c) := by
      intro v
      funext c
      obtain ⟨i, rfl⟩ := en.surjective c
      have e1 : κ₂.piEnum en (fun i => ρ (en i) (v i)) (en i) = ρ (en i) (v i) :=
        Equiv.piCongrLeft_apply_apply (fun c => (κ₂.seed c).obs.V) en
          (fun i => ρ (en i) (v i)) i
      have e2 : κ.piEnum en v (en i) = v i :=
        Equiv.piCongrLeft_apply_apply (fun c => (κ.seed c).obs.V) en v i
      rw [e1, e2]
    have hmap : ∀ p, f' (κ.enumMap en p) = κ₂.enumMap en (M p) := by
      intro p
      have hc := collect_natural R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) (TopCat.of X)
        (TopCat.of X₂) f p
      rw [← hM] at hc
      show f' (κ.g ((collect R k (κ.seeds en) (TopCat.of X) p).1,
          κ.piEnum en (collect R k (κ.seeds en) (TopCat.of X) p).2)) =
        κ₂.g ((collect R k (κ₂.seeds en) (TopCat.of X₂) (M p)).1,
          κ₂.piEnum en (collect R k (κ₂.seeds en) (TopCat.of X₂) (M p)).2)
      rw [hc]
      show _ = κ₂.g (f _, κ₂.piEnum en (fun i => ρ (en i) _))
      rw [hpi]
      exact (hg _ _).symm
    have hchain : ∀ (m : ℕ) (x : PairChain R Y A' (spaceAll R k (κ.seeds en) (TopCat.of X))
          (subAll R k (κ.seeds en) (TopCat.of X) T) m),
        pushSpace R f' hf' m (pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) m x) =
          pushAug R κ₂.φ (κ₂.enumMap en) (κ₂.enumMap_mapsTo en) m
            (pushSpace R M hMT m x) := by
      intro m x
      have key : pushSpace R (Y := Y') (A := A') f' hf' m ∘ₗ
            pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) m =
          pushAug R κ₂.φ (κ₂.enumMap en) (κ₂.enumMap_mapsTo en) m ∘ₗ pushSpace R M hMT m := by
        refine pair_ext R fun c => ?_
        have c1 := LinearMap.congr_fun (augmentedPush_comp (A := A') κ.φ κ.valid
          (FaceIndex.Hom.id Y'.toFaceIndex) (valid_id Y') (κ.enumMap en) f' m) c
        have c2 := LinearMap.congr_fun (augmentedPush_comp (A := A')
          (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) κ₂.φ κ₂.valid M (κ₂.enumMap en) m) c
        simp only [LinearMap.comp_apply] at c1 c2
        show (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
            (augmentedPush Y' Y' A' X' X₂' (FaceIndex.Hom.id Y'.toFaceIndex) f' m
              (augmentedPush Y Y' A' _ X' κ.φ (κ.enumMap en) m c)) =
          (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
            (augmentedPush Y Y' A' _ X₂' κ₂.φ (κ₂.enumMap en) m
              (augmentedPush Y Y A' _ _ (FaceIndex.Hom.id Y.toFaceIndex) M m c))
        rw [← c1, ← c2]
        have em : (f'.comp (κ.enumMap en)) = (κ₂.enumMap en).comp M := ContinuousMap.ext hmap
        rw [em, hφ]
        rfl
      exact LinearMap.congr_fun key x
    have hchain' : ∀ x : PairChain R Y A' (spaceAll R k (κ.seeds en) (TopCat.of X))
          (subAll R k (κ.seeds en) (TopCat.of X) T) (degAll R k (κ.seeds en) n),
        pairCast R h (pushSpace R f' hf' (n + κ.degree)
            (pairCast R (κ.degAll_seeds en n)
              (pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) _ x))) =
          pairCast R (κ₂.degAll_seeds en n)
            (pushAug R κ₂.φ (κ₂.enumMap en) (κ₂.enumMap_mapsTo en) _
              (pairCast R hD (pushSpace R M hMT _ x))) := by
      intro x
      have s1 : pushSpace R (Y := Y') (A := A') f' hf' (n + κ.degree)
            (pairCast R (κ.degAll_seeds en n)
              (pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) _ x)) =
          pairCast R (κ.degAll_seeds en n) (pushSpace R f' hf' _
            (pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) _ x)) :=
        pushAug_cast R (FaceIndex.Hom.id Y'.toFaceIndex) f' hf' (κ.degAll_seeds en n) _
      rw [s1, hchain, pushAug_cast, pairCast_pairCast, pairCast_pairCast]
    -- the obstruction spaces
    have hobsE : (κ.obsEnum en).trans ρF' =
        (obsMapAll R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) F F₂ ρF).trans
          (κ₂.obsEnum en) := by
      refine ContinuousLinearEquiv.ext (funext fun x => ?_)
      have hc := obsCollect_natural R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) F F₂ ρF x
      show ρF' (κ.obsEquiv ((obsCollect R k (κ.seeds en) F x).1,
          κ.piEnum en (obsCollect R k (κ.seeds en) F x).2)) =
        κ₂.obsEquiv ((obsCollect R k (κ₂.seeds en) F₂
            (obsMapAll R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) F F₂ ρF x)).1,
          κ₂.piEnum en (obsCollect R k (κ₂.seeds en) F₂
            (obsMapAll R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) F F₂ ρF x)).2)
      rw [hc]
      show _ = κ₂.obsEquiv (ρF _, κ₂.piEnum en (fun i => ρ (en i) _))
      rw [hpi]
      exact (hobs _ _).symm
    have hlineE : lineCast R F' F₂' ρF' ∘ₗ
          lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en) =
        lineCast R (obsAll R k (κ₂.seeds en) F₂) F₂' (κ₂.obsEnum en) ∘ₗ
          lineCast R (obsAll R k (κ.seeds en) F) (obsAll R k (κ₂.seeds en) F₂)
            (obsMapAll R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) F F₂ ρF) := by
      rw [lineCast_comp, lineCast_comp, hobsE]
    have hrel : ∀ x, TensorProduct.map (κ₂.relabelPair n) LinearMap.id
          (TensorProduct.map (pushSpace R f hf n) (lineCast R F F₂ ρF) x) =
        TensorProduct.map ((pairCast R (rfl : n = n)).toLinearMap ∘ₗ pushSpace R f hf n)
          (lineCast R F F₂ ρF) (TensorProduct.map (κ.relabelPair n) LinearMap.id x) := by
      have hr : κ₂.relabelPair n ∘ₗ pushSpace R (Y := Y) (A := A) f hf n =
          pushSpace R (Y := Y) (A := A') f hf n ∘ₗ κ.relabelPair n := by
        refine pair_ext R fun c => ?_
        have c1 := LinearMap.congr_fun (relabel_push κ.e (FaceIndex.Hom.id Y.toFaceIndex)
          (valid_id Y) f n) c
        simp only [LinearMap.comp_apply] at c1
        show (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (relabel κ₂.e n
              (augmentedPush Y Y A X X₂ (FaceIndex.Hom.id Y.toFaceIndex) f n c)) =
          (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
              (augmentedPush Y Y A' X X₂ (FaceIndex.Hom.id Y.toFaceIndex) f n (relabel κ.e n c))
        rw [he, c1]
      intro x
      have e : TensorProduct.map (κ₂.relabelPair n) LinearMap.id ∘ₗ
            TensorProduct.map (pushSpace R f hf n) (lineCast R F F₂ ρF) =
          TensorProduct.map ((pairCast R (rfl : n = n)).toLinearMap ∘ₗ pushSpace R f hf n)
              (lineCast R F F₂ ρF) ∘ₗ TensorProduct.map (κ.relabelPair n) LinearMap.id := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
          LinearMap.comp_id, hr]
        rfl
      exact LinearMap.congr_fun e x
    have hfinal : TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
          TensorProduct.map (pushSpace R f' hf' (n + κ.degree)) (lineCast R F' F₂' ρF') ∘ₗ
          TensorProduct.map ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ.pushPair en n)
            (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) =
        TensorProduct.map ((pairCast R (κ₂.degAll_seeds en n)).toLinearMap ∘ₗ κ₂.pushPair en n)
            (lineCast R (obsAll R k (κ₂.seeds en) F₂) F₂' (κ₂.obsEnum en)) ∘ₗ
          TensorProduct.map ((pairCast R hD).toLinearMap ∘ₗ
              pushSpace R M hMT (degAll R k (κ.seeds en) n))
            (lineCast R (obsAll R k (κ.seeds en) F) (obsAll R k (κ₂.seeds en) F₂)
              (obsMapAll R k (κ.seeds en) (κ₂.seeds en) (fun i => ρ (en i)) F F₂ ρF)) := by
      refine TensorProduct.ext' fun c l => ?_
      have hl := LinearMap.congr_fun hlineE l
      simp only [LinearMap.comp_apply] at hl
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe]
      rw [hl]
      exact congrArg (fun y => y ⊗ₜ[R] _) (hchain' c)
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun hfinal
      (crossAll R Y k (κ.seeds en) (TopCat.of X) T F n
        (TensorProduct.map (κ.relabelPair n) LinearMap.id x))
    have h2 := LinearMap.congr_fun C (TensorProduct.map (κ.relabelPair n) LinearMap.id x)
    simp only [LinearMap.comp_apply] at h1 h2
    unfold StepData.canonical
    simp only [LinearMap.comp_apply]
    rw [hrel, h1, h2]
  · intro hF R _ I I' Y Y' A A' X X' _ _ _ _ T T' F F' New _ κ hcyc k en
    have hs : ∀ i, TensorProduct.map
        (((singularPair R ({0}ᶜ : Set (κ.seeds en i).obs.V)).d (κ.seeds en i).obs.dim
          ((κ.seeds en i).obs.dim - 1)).hom) LinearMap.id (κ.seeds en i).val = 0 :=
      fun i => hcyc (en i)
    constructor
    · intro n h
      have h2 : degAll R k (κ.seeds en) (n + 1) = degAll R k (κ.seeds en) n + 1 := by
        rw [degAll_eq, degAll_eq]
        omega
      have CA := crossAll_diff_succ R (Y := Y) k (κ.seeds en) hs (TopCat.of X) T F n (n + 1) rfl h2
      have hchain : ∀ (m m' : ℕ) (e : m = m') (b : ℕ) (h3 : b = m' + 1) (h4 : b = m + 1)
          (x : PairChain R Y A' (spaceAll R k (κ.seeds en) (TopCat.of X))
            (subAll R k (κ.seeds en) (TopCat.of X) T) b),
          pairDiff R T' m' (pairCast R h3
              (pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) b x)) =
            pairCast R e (pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) m
              (pairDiff R (subAll R k (κ.seeds en) (TopCat.of X) T) m (pairCast R h4 x))) := by
        intro m m' e b h3 h4 x
        subst e
        subst h4
        exact pushAug_diff R hF κ.φ κ.valid (κ.enumMap en) (κ.enumMap_mapsTo en) m x
      have hfinal : TensorProduct.map (pairDiff R T' (n + κ.degree)) LinearMap.id ∘ₗ
            TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
            TensorProduct.map ((pairCast R (κ.degAll_seeds en (n + 1))).toLinearMap ∘ₗ
                κ.pushPair en (n + 1))
              (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) =
          TensorProduct.map ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ.pushPair en n)
              (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) ∘ₗ
            TensorProduct.map (pairDiff R (subAll R k (κ.seeds en) (TopCat.of X) T)
                (degAll R k (κ.seeds en) n) ∘ₗ (pairCast R h2).toLinearMap) LinearMap.id := by
        refine TensorProduct.ext' fun c l => ?_
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe]
        refine congrArg (fun y => y ⊗ₜ[R] _) ?_
        rw [pairCast_pairCast]
        exact hchain (degAll R k (κ.seeds en) n) (n + κ.degree) (κ.degAll_seeds en n)
          (degAll R k (κ.seeds en) (n + 1)) _ h2 c
      have hrel : ∀ x : PairChain R Y A X T (n + 1) ⊗[R] Line R F,
          TensorProduct.map (κ.relabelPair n) LinearMap.id
            (TensorProduct.map (pairDiff R T n) LinearMap.id x) =
          TensorProduct.map (pairDiff R T n ∘ₗ (pairCast R (rfl : n + 1 = n + 1)).toLinearMap)
            LinearMap.id (TensorProduct.map (κ.relabelPair (n + 1)) LinearMap.id x) := by
        intro x
        have e : TensorProduct.map (κ.relabelPair n) LinearMap.id ∘ₗ
              TensorProduct.map (pairDiff R T n) (LinearMap.id : Line R F →ₗ[R] Line R F) =
            TensorProduct.map (pairDiff R T n ∘ₗ (pairCast R (rfl : n + 1 = n + 1)).toLinearMap)
                LinearMap.id ∘ₗ TensorProduct.map (κ.relabelPair (n + 1)) LinearMap.id := by
          refine TensorProduct.ext' fun c l => ?_
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearEquiv.coe_coe]
          refine congrArg (fun y => y ⊗ₜ[R] _) ?_
          exact (relabel_diff_pair R κ.e n c).symm
        exact LinearMap.congr_fun e x
      refine LinearMap.ext fun x => ?_
      have h1 := LinearMap.congr_fun hfinal
        (crossAll R Y k (κ.seeds en) (TopCat.of X) T F (n + 1)
          (TensorProduct.map (κ.relabelPair (n + 1)) LinearMap.id x))
      have h3 := LinearMap.congr_fun CA
        (TensorProduct.map (κ.relabelPair (n + 1)) LinearMap.id x)
      simp only [LinearMap.comp_apply] at h1 h3
      unfold StepData.canonical
      simp only [LinearMap.comp_apply]
      rw [hrel, ← h3]
      exact h1
    · intro m h
      have h2 : degAll R k (κ.seeds en) 0 = m + 1 := (κ.degAll_seeds en 0).trans h
      have CA := crossAll_diff_zero R (Y := Y) k (κ.seeds en) hs (TopCat.of X) T F 0 rfl m h2
      have hchain : ∀ (b : ℕ) (h3 : b = m + 1)
          (x : PairChain R Y A' (spaceAll R k (κ.seeds en) (TopCat.of X))
            (subAll R k (κ.seeds en) (TopCat.of X) T) b),
          pairDiff R T' m (pairCast R h3
              (pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) b x)) =
            pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) m
              (pairDiff R (subAll R k (κ.seeds en) (TopCat.of X) T) m (pairCast R h3 x)) := by
        intro b h3 x
        subst h3
        exact pushAug_diff R hF κ.φ κ.valid (κ.enumMap en) (κ.enumMap_mapsTo en) m x
      have hfinal : TensorProduct.map (pairDiff R T' m) LinearMap.id ∘ₗ
            TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
            TensorProduct.map ((pairCast R (κ.degAll_seeds en 0)).toLinearMap ∘ₗ κ.pushPair en 0)
              (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) =
          TensorProduct.map (pushAug R κ.φ (κ.enumMap en) (κ.enumMap_mapsTo en) m)
              (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) ∘ₗ
            TensorProduct.map (pairDiff R (subAll R k (κ.seeds en) (TopCat.of X) T) m ∘ₗ
              (pairCast R h2).toLinearMap) LinearMap.id := by
        refine TensorProduct.ext' fun c l => ?_
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe]
        refine congrArg (fun y => y ⊗ₜ[R] _) ?_
        rw [pairCast_pairCast]
        exact hchain _ h2 c
      refine LinearMap.ext fun x => ?_
      have h1 := LinearMap.congr_fun hfinal
        (crossAll R Y k (κ.seeds en) (TopCat.of X) T F 0
          (TensorProduct.map (κ.relabelPair 0) LinearMap.id x))
      have h3 := LinearMap.congr_fun CA (TensorProduct.map (κ.relabelPair 0) LinearMap.id x)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h3
      unfold StepData.canonical
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [h1, h3, map_zero]

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap

end

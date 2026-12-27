import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Natural

/-!
# Composite laws for the canonical product

L4: relabelling the index set commutes with the product with a simplex.
L2: two canonical product steps compose to the step of the composed data.
-/

open Set
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite

open Classical CategoryTheory
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularChain)
open ImplicitAtlas.Full.HA.SmallChains (Pt)

section Relabel

variable {I : Type} {Y : MFSet I} {A C X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  [LinearOrder A] [LinearOrder C] (e : A ↪ C)

theorem embDomain_plugK (k : A →₀ ℕ) (a : A) (N : ℕ) :
    Finsupp.embDomain e (plugK k a N) = plugK (Finsupp.embDomain e k) (e a) N := by
  ext c
  by_cases hc : ∃ b, e b = c
  · obtain ⟨b, rfl⟩ := hc
    rw [Finsupp.embDomain_apply]
    by_cases h : b = a
    · subst h
      rw [plugK_same, plugK_same]
    · rw [plugK_ne _ _ _ h, plugK_ne _ _ _ (e.injective.ne h), Finsupp.embDomain_apply]
  · have h1 : c ∉ Set.range e := hc
    have h2 : c ≠ e a := fun h => hc ⟨a, h.symm⟩
    rw [plugK_ne _ _ _ h2, Finsupp.embDomain_notin_range _ _ _ h1,
      Finsupp.embDomain_notin_range _ _ _ h1]

/-- Every index is counted an even number of times. -/
theorem atLeast_embDomain_parity (k : A →₀ ℕ) (a : A) :
    atLeast (Finsupp.embDomain e k) (e a) + atLeast k a + invForm e (Finsupp.single a 1) k
      + invForm e k (Finsupp.single a 1)
      = 2 * k.sum (fun b m => if a ≤ b ∨ e a ≤ e b then m else 0) := by
  rw [atLeast_eq, atLeast_eq, Finsupp.sum_embDomain, invForm_single_left, invForm_single_right,
    two_mul, ← Finsupp.sum_add, ← Finsupp.sum_add, ← Finsupp.sum_add, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun b _ => ?_
  by_cases hb : b = a
  · subst hb
    simp
  have he : e b ≠ e a := e.injective.ne hb
  rcases lt_or_gt_of_ne hb with h4 | h4 <;> rcases lt_or_gt_of_ne he with h5 | h5 <;>
    simp [h4, h5, le_of_lt h4, le_of_lt h5, lt_asymm h4, lt_asymm h5, not_le_of_gt h4,
      not_le_of_gt h5]

theorem koszul_plugK_add (k : A →₀ ℕ) (a : A) (m : ℕ) :
    koszul e (plugK k a (k a + m)) = koszul e k +
      (m * invForm e (Finsupp.single a 1) k + m * invForm e k (Finsupp.single a 1)) := by
  have hk : plugK k a (k a + m) = k + Finsupp.single a m := by
    rw [plugK, Finsupp.single_add, ← add_assoc, Finsupp.erase_add_single]
  have hl : ∀ g : A →₀ ℕ,
      invForm e (Finsupp.single a m) g = m * invForm e (Finsupp.single a 1) g := by
    intro g
    rw [invForm_single_left]
    unfold invForm
    rw [Finsupp.sum_single_index, Finsupp.mul_sum]
    · refine Finsupp.sum_congr fun b _ => ?_
      rw [mul_ite, mul_zero]
    · exact Finset.sum_eq_zero fun b _ => by simp only [zero_mul, ite_self]
  have hr : ∀ f : A →₀ ℕ,
      invForm e f (Finsupp.single a m) = m * invForm e f (Finsupp.single a 1) := by
    intro f
    rw [invForm_single_right]
    unfold invForm
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [Finsupp.sum_single_index]
    · rw [mul_ite, mul_zero, mul_comm]
    · simp only [mul_zero, ite_self]
  have h0 : invForm e (Finsupp.single a 1) (Finsupp.single a 1) = 0 := by
    rw [invForm_single_left, Finsupp.sum_single_index]
    · exact if_neg fun h => lt_irrefl a h.1
    · exact ite_self 0
  unfold koszul
  rw [hk, invForm_add_left, invForm_add_right, invForm_add_right, hr k, hl k,
    hl (Finsupp.single a m), hr (Finsupp.single a 1), h0]
  simp only [mul_zero, add_zero]
  omega

theorem sign_relabel (k : A →₀ ℕ) (a : A) (m : ℕ) :
    crossSign k a m * koszulSign e (plugK k a (k a + m)) =
      koszulSign e k * crossSign (Finsupp.embDomain e k) (e a) m := by
  unfold crossSign koszulSign
  rw [← pow_add, ← pow_add, koszul_plugK_add]
  set X := invForm e (Finsupp.single a 1) k with hX
  set Z := invForm e k (Finsupp.single a 1) with hZ
  set L := atLeast k a with hL
  set L' := atLeast (Finsupp.embDomain e k) (e a) with hL'
  set T := k.sum (fun b m => if a ≤ b ∨ e a ≤ e b then m else 0) with hT
  have hid : L' + L + X + Z = 2 * T := atLeast_embDomain_parity e k a
  have hm : m * L' + m * L + m * X + m * Z = 2 * (m * T) := by
    rw [← mul_add, ← mul_add, ← mul_add, hid]
    ring
  have h1 : (-1 : ℤ) ^ (m * L + (koszul e k + (m * X + m * Z)) + 2 * (m * L')) =
      (-1) ^ (m * L + (koszul e k + (m * X + m * Z))) := pow_even_shift rfl
  have h2 : (-1 : ℤ) ^ (m * L + (koszul e k + (m * X + m * Z)) + 2 * (m * L')) =
      (-1) ^ (koszul e k + m * L') := pow_even_shift (z := m * T) (by omega)
  exact h1.symm.trans h2

variable (n : ℕ) (a : A) (g : AugmentedGen Y A X)

theorem augGen_relG_plugGen {p N : ℕ} (hp : g.k a = p) (hp' : (relG e g).k (e a) = p)
    (ρ : C(Pt N, Pt p × E)) (x : AugmentedOr Y A X g) :
    augGen n (relG e (plugGen a g hp ρ)) x = augGen n (plugGen (e a) (relG e g) hp' ρ) x := by
  refine augGen_congr (embDomain_plugK e g.k a N) (fun u w w' hw => ?_) _
  have h1 : mfSimplexCast (plugK_same g.k a N)
      (mfSimplexCast (Finsupp.embDomain_apply e (plugK g.k a N) a) (w (e a))) =
      mfSimplexCast (plugK_same (Finsupp.embDomain e g.k) (e a) N) (w' (e a)) := by
    apply sval_injective
    rw [sval_cast, sval_cast, sval_cast]
    exact hw _
  have h2 : plugOld g.k a hp (ContinuousMap.fst.comp ρ)
        (fun b => mfSimplexCast (Finsupp.embDomain_apply e (plugK g.k a N) b) (w (e b))) =
      fun b => mfSimplexCast (Finsupp.embDomain_apply e g.k b)
        (plugOld (Finsupp.embDomain e g.k) (e a) hp' (ContinuousMap.fst.comp ρ) w' (e b)) := by
    funext b
    apply sval_injective
    rw [sval_cast]
    by_cases h : b = a
    · subst h
      rw [sval_plugOld_same, sval_plugOld_same, h1]
    · rw [sval_plugOld_ne _ _ _ _ _ h, sval_plugOld_ne _ _ _ _ _ (e.injective.ne h), sval_cast]
      exact hw _
  exact Prod.ext (congrArg (fun v => g.f (u, v)) h2)
    (congrArg (fun s => (ρ (toPt N s)).2) h1)

theorem relabel_plug {p N : ℕ} (hp : g.k a = p) (hp' : (relG e g).k (e a) = p)
    (c : singularChain ℤ (Pt p × E) N) (x : AugmentedOr Y A X g) :
    relabel e n (plug a n g hp c x) =
      koszulSign e (plugK g.k a N) • plug (e a) n (relG e g) hp' c x := by
  have key : (relabel e n).comp (LinearMap.flip (plug (E := E) (N := N) a n g hp) x) =
      koszulSign e (plugK g.k a N) •
        LinearMap.flip (plug (E := E) (N := N) (e a) n (relG e g) hp') x := by
    refine chain_hom_ext _ _ fun ρ => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      plug_single, plug_single, relabel_augGen, augGen_relG_plugGen e n a g hp hp']
    rfl
  exact LinearMap.congr_fun key c

/-- **L4**: relabelling commutes with the product with a simplex. -/
theorem relabel_cross (N m : ℕ) (τ : singularChain ℤ E m) :
    (relabel (Y := Y) (X := X × E) e N).comp (augmentedCross a n N τ) =
      (augmentedCross (e a) n N τ).comp (relabel e n) := by
  refine augChain_hom_ext _ _ fun g x hg => ?_
  have hg' : AugmentedGen.degree Y C (relG e g) = n := by
    rw [degree_relG]
    exact hg
  have hp' : (relG e g).k (e a) = g.k a := Finsupp.embDomain_apply e g.k a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, augmentedCross_augGen a n N τ g hg x,
    relabel_augGen, map_smul, augmentedCross_augGen (e a) n N τ (relG e g) hg' x,
    crossGen_eq a N g (p := g.k a) rfl, crossGen_eq (e a) N (relG e g) hp']
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  rw [relabel_plug e N a g rfl hp', smul_smul, smul_smul]
  congr 1
  exact sign_relabel e g.k a m

end Relabel

/-! ### Relabelling twice -/

section Trans

variable {A B C : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C] (e : A ↪ B) (e' : B ↪ C)

theorem koszul_trans_parity (k : A →₀ ℕ) :
    koszul e k + koszul e' (Finsupp.embDomain e k) = koszul (e.trans e') k +
      2 * ∑ a ∈ k.support, ∑ b ∈ k.support,
        if a < b ∧ e b < e a ∧ e' (e a) < e' (e b) then k a * k b else 0 := by
  set F : A → A → ℕ := fun a b => (if a < b ∧ e b < e a then k a * k b else 0) +
    (if e a < e b ∧ e' (e b) < e' (e a) then k a * k b else 0) with hF
  set G : A → A → ℕ := fun a b => (if a < b ∧ e' (e b) < e' (e a) then k a * k b else 0) +
    2 * (if a < b ∧ e b < e a ∧ e' (e a) < e' (e b) then k a * k b else 0) with hG
  have hL : koszul e k + koszul e' (Finsupp.embDomain e k) =
      ∑ a ∈ k.support, ∑ b ∈ k.support, F a b := by
    have h2 : koszul e' (Finsupp.embDomain e k) = ∑ a ∈ k.support, ∑ b ∈ k.support,
        if e a < e b ∧ e' (e b) < e' (e a) then k a * k b else 0 := by
      unfold koszul invForm
      rw [Finsupp.sum_embDomain]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finsupp.sum_embDomain
    rw [h2]
    simp only [hF, Finset.sum_add_distrib]
    rfl
  have hR : koszul (e.trans e') k +
      2 * ∑ a ∈ k.support, ∑ b ∈ k.support,
        (if a < b ∧ e b < e a ∧ e' (e a) < e' (e b) then k a * k b else 0) =
      ∑ a ∈ k.support, ∑ b ∈ k.support, G a b := by
    simp only [hG, Finset.sum_add_distrib, Finset.mul_sum]
    rfl
  have hsym : ∀ a b, F a b + F b a = G a b + G b a := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · have he : e a ≠ e b := e.injective.ne (ne_of_lt h)
      have he' : e' (e a) ≠ e' (e b) := e'.injective.ne he
      rcases lt_or_gt_of_ne he with h1 | h1 <;> rcases lt_or_gt_of_ne he' with h2 | h2 <;>
        simp [hF, hG, h, h1, h2, lt_asymm h, lt_asymm h1, lt_asymm h2, mul_comm (k b)] <;> omega
    · subst h
      simp [hF, hG]
    · have he : e b ≠ e a := e.injective.ne (ne_of_lt h)
      have he' : e' (e b) ≠ e' (e a) := e'.injective.ne he
      rcases lt_or_gt_of_ne he with h1 | h1 <;> rcases lt_or_gt_of_ne he' with h2 | h2 <;>
        simp [hF, hG, h, h1, h2, lt_asymm h, lt_asymm h1, lt_asymm h2, mul_comm (k b)] <;> omega
  have hsum : (∑ a ∈ k.support, ∑ b ∈ k.support, F a b) +
        (∑ a ∈ k.support, ∑ b ∈ k.support, F a b) =
      (∑ a ∈ k.support, ∑ b ∈ k.support, G a b) +
        (∑ a ∈ k.support, ∑ b ∈ k.support, G a b) := by
    have swap : ∀ H : A → A → ℕ, (∑ a ∈ k.support, ∑ b ∈ k.support, H a b) =
        ∑ a ∈ k.support, ∑ b ∈ k.support, H b a := fun H => Finset.sum_comm
    conv_lhs => arg 2; rw [swap F]
    conv_rhs => arg 2; rw [swap G]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsym a b
  rw [hL, hR]
  omega

theorem koszulSign_trans (k : A →₀ ℕ) :
    koszulSign e k * koszulSign e' (Finsupp.embDomain e k) = koszulSign (e.trans e') k := by
  unfold koszulSign
  rw [← pow_add]
  exact pow_even_shift (koszul_trans_parity e e' k)

variable {I : Type} {Y : MFSet I} {X : Type} [TopologicalSpace X]

theorem relabel_relabel (n : ℕ) :
    (relabel (Y := Y) (X := X) e' n).comp (relabel e n) = relabel (e.trans e') n := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, relabel_augGen, map_smul, relabel_augGen, relabel_augGen, smul_smul]
  have hk : Finsupp.embDomain e' (Finsupp.embDomain e g.k) =
      Finsupp.embDomain (e.trans e') g.k := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
      Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    rfl
  have h2 : augGen n (relG e' (relG e g)) x = augGen n (relG (e.trans e') g) x := by
    refine augGen_congr hk (fun u w w' hw => ?_) x
    refine congrArg (fun v => g.f (u, v)) (funext fun a => sval_injective ?_)
    simp only [sval_cast]
    exact (sval_cast _ _).trans (hw _)
  rw [h2]
  exact congrArg (· • augGen n (relG (e.trans e') g) x) (koszulSign_trans e e' g.k)

end Trans

/-! ### Maps of pair chains -/

section PairMaps

variable (R : Type) [CommRing R]

theorem pairLift_comp {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'} {Y'' : MFSet I''}
    {A A' A'' X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
    {T : Set X} {T' : Set X'} {T'' : Set X''} {n n' n'' : ℕ}
    (f : augmentedChain Y' A' X' n' →ₗ[ℤ] augmentedChain Y'' A'' X'' n'')
    (hf : augmentedSubspaceChains Y' A' T' n' ≤ (augmentedSubspaceChains Y'' A'' T'' n'').comap f)
    (g : augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y' A' X' n')
    (hg : augmentedSubspaceChains Y A T n ≤ (augmentedSubspaceChains Y' A' T' n').comap g) :
    pairLift R f hf ∘ₗ pairLift R g hg =
      pairLift R (f ∘ₗ g) (fun _ hc => hf (hg hc)) := by
  unfold pairLift
  rw [← LinearMap.baseChange_comp]
  congr 1
  exact Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem pairLift_congr {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X X' : Type}
    [TopologicalSpace X] [TopologicalSpace X'] {T : Set X} {T' : Set X'} {n n' : ℕ}
    {f g : augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y' A' X' n'} (h : f = g)
    (hf : augmentedSubspaceChains Y A T n ≤ (augmentedSubspaceChains Y' A' T' n').comap f)
    (hg : augmentedSubspaceChains Y A T n ≤ (augmentedSubspaceChains Y' A' T' n').comap g) :
    pairLift R f hf = pairLift R g hg := by
  subst h
  rfl

/-- The pushforward of pair chains. -/
def pp {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (g : C(X, X')) {T : Set X}
    {T' : Set X'} (hg : Set.MapsTo g T T') (n : ℕ) :
    PairChain R Y A X T n →ₗ[R] PairChain R Y' A X' T' n :=
  pairLift R (augmentedPush Y Y' A X X' φ g n)
    (fun c hc => augmentedPush_mem_subspace φ g (fun _ hx => hg hx) n c hc)

/-- The renaming of chain indices on pair chains. -/
def rl {I : Type} {Y : MFSet I} {A C X : Type} [TopologicalSpace X] [LinearOrder A]
    [LinearOrder C] (e : A ↪ C) (T : Set X) (n : ℕ) :
    PairChain R Y A X T n →ₗ[R] PairChain R Y C X T n :=
  pairLift R (relabel e n) (fun c hc => relabel_mem_subspace e n c hc)

theorem pp_pp {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'} {Y'' : MFSet I''}
    {A X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid)
    (ψ : Y'.toFaceIndex.Hom Y''.toFaceIndex) (hψ : ψ.Valid) (g : C(X, X')) (g' : C(X', X''))
    {T : Set X} {T' : Set X'} {T'' : Set X''} (hg : Set.MapsTo g T T')
    (hg' : Set.MapsTo g' T' T'') (n : ℕ) :
    pp R (A := A) ψ g' hg' n ∘ₗ pp R φ g hg n =
      pp R (ψ.comp φ) (g'.comp g) (hg'.comp hg) n := by
  unfold pp
  rw [pairLift_comp]
  exact pairLift_congr R (augmentedPush_comp φ hφ ψ hψ g g' n).symm _ _

theorem rl_rl {I : Type} {Y : MFSet I} {A B C X : Type} [TopologicalSpace X] [LinearOrder A]
    [LinearOrder B] [LinearOrder C] (e : A ↪ B) (e' : B ↪ C) (T : Set X) (n : ℕ) :
    rl R (Y := Y) e' T n ∘ₗ rl R e T n = rl R (e.trans e') T n := by
  unfold rl
  rw [pairLift_comp]
  exact pairLift_congr R (relabel_relabel e e' n) _ _

theorem rl_pp {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A C X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [LinearOrder A] [LinearOrder C] (e : A ↪ C)
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (g : C(X, X')) {T : Set X}
    {T' : Set X'} (hg : Set.MapsTo g T T') (n : ℕ) :
    rl R e T' n ∘ₗ pp R φ g hg n = pp R φ g hg n ∘ₗ rl R e T n := by
  unfold rl pp
  rw [pairLift_comp, pairLift_comp]
  exact pairLift_congr R (relabel_push e φ hφ g n) _ _

/-! ### Orientation lines -/

theorem lineCast_trans (F G H : ObsSpace) (Ψ : F.V ≃L[ℝ] G.V) (Ψ' : G.V ≃L[ℝ] H.V) :
    lineCast R G H Ψ' ∘ₗ lineCast R F G Ψ = lineCast R F H (Ψ.trans Ψ') := by
  cases F with | mk V1 d1 h1 => ?_
  cases G with | mk V2 d2 h2 => ?_
  cases H with | mk V3 d3 h3 => ?_
  obtain rfl : d1 = d2 := obsDim_eq Ψ
  obtain rfl : d1 = d3 := obsDim_eq Ψ'
  change ImplicitAtlas.Full.FA.CycleProduct.dualTr R Ψ' d1 ∘ₗ ImplicitAtlas.Full.FA.CycleProduct.dualTr R Ψ d1 =
    ImplicitAtlas.Full.FA.CycleProduct.dualTr R (Ψ.trans Ψ') d1
  have h : ImplicitAtlas.Full.FA.CycleProduct.pm R Ψ'.symm ≫ ImplicitAtlas.Full.FA.CycleProduct.pm R Ψ.symm =
      ImplicitAtlas.Full.FA.CycleProduct.pm R (Ψ.trans Ψ').symm := ImplicitAtlas.Full.FA.CycleProduct.pm_comp R Ψ'.symm Ψ.symm
  have h' := congrArg (fun k : singularPair R ({0}ᶜ : Set V3) ⟶ singularPair R ({0}ᶜ : Set V1) =>
    HomologicalComplex.homologyMap k d1) h
  simp only [HomologicalComplex.homologyMap_comp] at h'
  unfold ImplicitAtlas.Full.FA.CycleProduct.dualTr
  refine LinearMap.ext fun u => LinearMap.ext fun t => ?_
  exact congrArg u (CategoryTheory.congr_fun h' t)

theorem lineMul_lineCast (F G E : ObsSpace) (Ψ : F.V ≃L[ℝ] G.V) (l : Line R F) (u : Line R E) :
    lineMul R G E (lineCast R F G Ψ l) u =
      lineCast R (F.prod E) (G.prod E) (Ψ.prod (ContinuousLinearEquiv.refl ℝ E.V))
        (lineMul R F E l u) := by
  cases F with | mk V1 d1 h1 => ?_
  cases G with | mk V2 d2 h2 => ?_
  cases E with | mk V3 d3 h3 => ?_
  obtain rfl : d1 = d2 := obsDim_eq Ψ
  have hu : ImplicitAtlas.Full.FA.CycleProduct.dualTr R (ContinuousLinearEquiv.refl ℝ V3) d3 u = u := by
    unfold ImplicitAtlas.Full.FA.CycleProduct.dualTr
    rw [ImplicitAtlas.Full.FA.CycleProduct.pm_refl R (ContinuousLinearEquiv.refl ℝ V3).symm (fun _ => rfl),
      HomologicalComplex.homologyMap_id]
    rfl
  have key := ImplicitAtlas.Full.FA.CycleProduct.prodDual_tr R (ContinuousLinearEquiv.refl ℝ (V1 × V3))
    (ContinuousLinearEquiv.refl ℝ (V2 × V3)) Ψ (ContinuousLinearEquiv.refl ℝ V3)
    (Ψ.prod (ContinuousLinearEquiv.refl ℝ V3)) (fun _ _ => rfl) d1 d3 (d1 + d3) rfl
    h1 h3 h2 h3 l u
  rw [hu] at key
  exact key

end PairMaps

/-! ### One crossing -/

section Crossing

variable (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X X' : Type}
  [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']

theorem crossRel_comm (a : A) (a' : A') (E : ObsSpace) (T : Set X) (T' : Set X') (n : ℕ)
    (L1 : PairChain R Y A X T n →ₗ[R] PairChain R Y' A' X' T' n)
    (L2 : PairChain R Y A (X × E.V) (crossSub T E) (n + E.dim) →ₗ[R]
      PairChain R Y' A' (X' × E.V) (crossSub T' E) (n + E.dim))
    (h : ∀ σ : C(Pt E.dim, E.V), L2 ∘ₗ crossSimplex R a E T n σ =
      crossSimplex R a' E T' n σ ∘ₗ L1)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X E.dim) :
    L2 ∘ₗ crossRel R a E T n z = crossRel R a' E T' n z ∘ₗ L1 := by
  obtain ⟨τ, rfl⟩ := ImplicitAtlas.Full.HA.singularPairProj_surjective R ({0}ᶜ : Set E.V) E.dim z
  erw [crossRel_proj, crossRel_proj]
  change L2 ∘ₗ Finsupp.linearCombination R
      (fun σ : C(Pt E.dim, E.V) => crossSimplex R (Y := Y) a E T n σ)
      (show C(Pt E.dim, E.V) →₀ R from τ) =
    Finsupp.linearCombination R
      (fun σ : C(Pt E.dim, E.V) => crossSimplex R (Y := Y') a' E T' n σ)
      (show C(Pt E.dim, E.V) →₀ R from τ) ∘ₗ L1
  generalize (show C(Pt E.dim, E.V) →₀ R from τ) = t
  induction t using Finsupp.induction_linear with
  | h0 => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | hadd f g hf hg => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hf, hg]
  | hsingle σ r =>
    simp only [Finsupp.linearCombination_single, LinearMap.comp_smul, LinearMap.smul_comp, h]

theorem step_comm (a : A) (a' : A') (E : ObsSpace) (T : Set X) (T' : Set X') (n : ℕ)
    (F G : ObsSpace) (Ψ : F.V ≃L[ℝ] G.V)
    (L1 : PairChain R Y A X T n →ₗ[R] PairChain R Y' A' X' T' n)
    (L2 : PairChain R Y A (X × E.V) (crossSub T E) (n + E.dim) →ₗ[R]
      PairChain R Y' A' (X' × E.V) (crossSub T' E) (n + E.dim))
    (h : ∀ σ : C(Pt E.dim, E.V), L2 ∘ₗ crossSimplex R a E T n σ =
      crossSimplex R a' E T' n σ ∘ₗ L1)
    (s : ImplicitAtlas.Full.FA.CycleProduct.Top R E.V E.dim) :
    TensorProduct.map L2 (lineCast R (F.prod E) (G.prod E)
        (Ψ.prod (ContinuousLinearEquiv.refl ℝ E.V))) ∘ₗ step R (Y := Y) a E T n F s =
      step R (Y := Y') a' E T' n G s ∘ₗ TensorProduct.map L1 (lineCast R F G Ψ) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul z u =>
    refine TensorProduct.ext' fun c l => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, step_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, step_tmul, lineMul_lineCast]
    exact congrArg (· ⊗ₜ[R] _)
      (LinearMap.congr_fun (crossRel_comm R a a' E T T' n L1 L2 h z) c)

end Crossing

/-! ### Iterated crossings -/

section Iterate

variable (R : Type) [CommRing R] {A : Type}

/-- The induced map of iterated product spaces. -/
def liftMap : (k : ℕ) → (s : Fin k → Seed R A) → (W W' : TopCat.{0}) → C(W, W') →
    C(spaceAll R k s W, spaceAll R k s W')
  | 0, _, _, _, g => g
  | k + 1, s, W, W', g =>
    liftMap k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) (TopCat.of (W' × (s 0).obs.V))
      (ContinuousMap.prodMap g (ContinuousMap.id _))

theorem liftMap_mapsTo : ∀ (k : ℕ) (s : Fin k → Seed R A) (W W' : TopCat.{0}) (g : C(W, W'))
    (T : Set W) (T' : Set W'), Set.MapsTo g T T' →
    Set.MapsTo (liftMap R k s W W' g) (subAll R k s W T) (subAll R k s W' T')
  | 0, _, _, _, _, _, _, hg => hg
  | k + 1, s, W, W', g, T, T', hg => by
    refine liftMap_mapsTo k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))
      (TopCat.of (W' × (s 0).obs.V)) (ContinuousMap.prodMap g (ContinuousMap.id _))
      (crossSub T (s 0).obs) (crossSub T' (s 0).obs) (fun p hp => ?_)
    exact (mem_crossSub T' (s 0).obs _).2
      (((mem_crossSub T (s 0).obs p).1 hp).imp (fun h => hg h) id)

/-- The induced identification of iterated obstruction spaces. -/
def liftObs : (k : ℕ) → (s : Fin k → Seed R A) → (F G : ObsSpace) → (F.V ≃L[ℝ] G.V) →
    ((obsAll R k s F).V ≃L[ℝ] (obsAll R k s G).V)
  | 0, _, _, _, Ψ => Ψ
  | k + 1, s, F, G, Ψ =>
    liftObs k (Fin.tail s) (F.prod (s 0).obs) (G.prod (s 0).obs)
      (Ψ.prod (ContinuousLinearEquiv.refl ℝ _))

/-- The inverse of the coordinates of the iterated product space. -/
def uncollect : (k : ℕ) → (s : Fin k → Seed R A) → (W : TopCat.{0}) →
    W × ((i : Fin k) → (s i).obs.V) → spaceAll R k s W
  | 0, _, _, x => x.1
  | k + 1, s, W, x =>
    uncollect k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))
      ((x.1, x.2 0), fun i : Fin k => x.2 i.succ)

theorem collect_succ (k : ℕ) (s : Fin (k + 1) → Seed R A) (W : TopCat.{0})
    (p : spaceAll R (k + 1) s W) :
    collect R (k + 1) s W p =
      ((collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p).1.1,
        Fin.cons (α := fun i => (s i).obs.V)
          (collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p).1.2
          (collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p).2) := rfl

theorem uncollect_collect : ∀ (k : ℕ) (s : Fin k → Seed R A) (W : TopCat.{0})
    (p : spaceAll R k s W), uncollect R k s W (collect R k s W p) = p
  | 0, _, _, _ => rfl
  | k + 1, s, W, p => by
    rw [collect_succ]
    exact uncollect_collect k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p

theorem collect_uncollect : ∀ (k : ℕ) (s : Fin k → Seed R A) (W : TopCat.{0})
    (x : W × ((i : Fin k) → (s i).obs.V)), collect R k s W (uncollect R k s W x) = x
  | 0, _, _, x => Prod.ext rfl (funext fun i => i.elim0)
  | k + 1, s, W, x => by
    rw [collect_succ]
    have h : collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))
        (uncollect R (k + 1) s W x) = ((x.1, x.2 0), fun i : Fin k => x.2 i.succ) :=
      collect_uncollect k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) _
    rw [h]
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem collect_liftMap : ∀ (k : ℕ) (s : Fin k → Seed R A) (W W' : TopCat.{0}) (g : C(W, W'))
    (p : spaceAll R k s W), collect R k s W' (liftMap R k s W W' g p) =
      (g (collect R k s W p).1, (collect R k s W p).2)
  | 0, _, _, _, _, _ => rfl
  | k + 1, s, W, W', g, p => by
    rw [collect_succ, collect_succ]
    have h := collect_liftMap k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))
      (TopCat.of (W' × (s 0).obs.V)) (ContinuousMap.prodMap g (ContinuousMap.id _)) p
    change collect R k (Fin.tail s) (TopCat.of (W' × (s 0).obs.V))
      (liftMap R (k + 1) s W W' g p) = _ at h
    rw [h]
    rfl

theorem crossAll_naturality [LinearOrder A] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) :
    ∀ (k : ℕ) (s : Fin k → Seed R A) (W W' : TopCat.{0}) (g : C(W, W')) (T : Set W)
      (T' : Set W') (hg : Set.MapsTo g T T') (F G : ObsSpace) (Ψ : F.V ≃L[ℝ] G.V) (n : ℕ),
      crossAll R Y' k s W' T' G n ∘ₗ
          TensorProduct.map (pp R φ g hg n) (lineCast R F G Ψ) =
        TensorProduct.map
            (pp R φ (liftMap R k s W W' g) (liftMap_mapsTo R k s W W' g T T' hg)
              (degAll R k s n))
            (lineCast R (obsAll R k s F) (obsAll R k s G) (liftObs R k s F G Ψ)) ∘ₗ
          crossAll R Y k s W T F n
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, s, W, W', g, T, T', hg, F, G, Ψ, n => by
    have hg2 : Set.MapsTo (ContinuousMap.prodMap g (ContinuousMap.id (s 0).obs.V))
        (crossSub T (s 0).obs) (crossSub T' (s 0).obs) := fun p hp =>
      (mem_crossSub T' (s 0).obs _).2
        (((mem_crossSub T (s 0).obs p).1 hp).imp (fun h => hg h) id)
    have hstep : TensorProduct.map
          (pp R φ (ContinuousMap.prodMap g (ContinuousMap.id (s 0).obs.V)) hg2
            (n + (s 0).obs.dim))
          (lineCast R (F.prod (s 0).obs) (G.prod (s 0).obs)
            (Ψ.prod (ContinuousLinearEquiv.refl ℝ _))) ∘ₗ
          step R (Y := Y) (s 0).idx (s 0).obs T n F (s 0).val =
        step R (Y := Y') (s 0).idx (s 0).obs T' n G (s 0).val ∘ₗ
          TensorProduct.map (pp R φ g hg n) (lineCast R F G Ψ) := by
      refine step_comm R _ _ _ _ _ n F G Ψ _ _ (fun σ => ?_) _
      unfold crossSimplex pp
      rw [pairLift_comp, pairLift_comp]
      refine pairLift_congr R (LinearMap.ext fun c => ?_) _ _
      have := augmentedPush_cross φ hφ g (ContinuousMap.id (s 0).obs.V) (s 0).idx n
        (n + (s 0).obs.dim) (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1) c
      rw [push_id] at this
      exact this
    have ih := crossAll_naturality φ hφ k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))
      (TopCat.of (W' × (s 0).obs.V)) (ContinuousMap.prodMap g (ContinuousMap.id _))
      (crossSub T (s 0).obs) (crossSub T' (s 0).obs) hg2 (F.prod (s 0).obs) (G.prod (s 0).obs)
      (Ψ.prod (ContinuousLinearEquiv.refl ℝ _)) (n + (s 0).obs.dim)
    calc _ = crossAll R Y' k (Fin.tail s) (TopCat.of (W' × (s 0).obs.V))
            (crossSub T' (s 0).obs) (G.prod (s 0).obs) (n + (s 0).obs.dim) ∘ₗ
          (step R (Y := Y') (s 0).idx (s 0).obs T' n G (s 0).val ∘ₗ
            TensorProduct.map (pp R φ g hg n) (lineCast R F G Ψ)) := rfl
      _ = (crossAll R Y' k (Fin.tail s) (TopCat.of (W' × (s 0).obs.V))
            (crossSub T' (s 0).obs) (G.prod (s 0).obs) (n + (s 0).obs.dim) ∘ₗ
          TensorProduct.map
            (pp R φ (ContinuousMap.prodMap g (ContinuousMap.id (s 0).obs.V)) hg2
              (n + (s 0).obs.dim))
            (lineCast R (F.prod (s 0).obs) (G.prod (s 0).obs)
              (Ψ.prod (ContinuousLinearEquiv.refl ℝ _)))) ∘ₗ
          step R (Y := Y) (s 0).idx (s 0).obs T n F (s 0).val := by
        rw [← hstep]
        rfl
      _ = _ := by
        rw [ih]
        rfl

end Iterate

/-! ### The seeds of a composite, second step listed after the first -/

section Append

variable (R : Type) [CommRing R]

/-- The seeds with their chain indices renamed. -/
def renameSeeds {A C : Type} (e : A ↪ C) {k : ℕ} (s : Fin k → Seed R A) : Fin k → Seed R C :=
  fun i => ⟨e (s i).idx, (s i).obs, (s i).val⟩

variable {C : Type} {k' : ℕ} (s' : Fin k' → Seed R C)

/-- The seeds `t` followed by the seeds `s'`, built one seed of `t` at a time. -/
def app : (k : ℕ) → (Fin k → Seed R C) → Fin (k' + k) → Seed R C
  | 0, _ => s'
  | k + 1, t => Fin.cons (α := fun _ => Seed R C) (t 0) (app k (Fin.tail t))

/-- The coordinates belonging to the first seeds. -/
def fstPart : (k : ℕ) → (t : Fin k → Seed R C) →
    ((i : Fin (k' + k)) → (app R s' k t i).obs.V) → ((i : Fin k) → (t i).obs.V)
  | 0, _, _ => fun i => i.elim0
  | k + 1, t, w =>
    Fin.cons (α := fun i => (t i).obs.V) (w (0 : Fin ((k' + k) + 1)))
      (fstPart k (Fin.tail t) (fun i => w (Fin.succ i)))

/-- The coordinates belonging to the last seeds. -/
def sndPart : (k : ℕ) → (t : Fin k → Seed R C) →
    ((i : Fin (k' + k)) → (app R s' k t i).obs.V) → ((j : Fin k') → (s' j).obs.V)
  | 0, _, w => w
  | k + 1, t, w => sndPart k (Fin.tail t) (fun i => w (Fin.succ i))

theorem app_fst : ∀ (k : ℕ) (t : Fin k → Seed R C) (i : Fin k) (idx : Fin (k' + k)),
    idx.val = i.val → app R s' k t idx = t i
  | 0, _, i, _, _ => i.elim0
  | k + 1, t, ⟨0, _⟩, idx, h => by
    have e : idx = (0 : Fin ((k' + k) + 1)) := Fin.ext h
    subst e
    rfl
  | k + 1, t, ⟨i + 1, hi⟩, idx, h => by
    have e : idx = (Fin.succ (⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ hi) (Nat.le_add_left k k')⟩ :
        Fin (k' + k)) : Fin ((k' + k) + 1)) := Fin.ext h
    subst e
    exact app_fst k (Fin.tail t) ⟨i, by omega⟩ ⟨i, by omega⟩ rfl

theorem app_snd : ∀ (k : ℕ) (t : Fin k → Seed R C) (j : Fin k') (idx : Fin (k' + k)),
    idx.val = k + j.val → app R s' k t idx = s' j
  | 0, _, j, idx, h => by
    have e : idx = j := Fin.ext (h.trans (Nat.zero_add _))
    subst e
    rfl
  | k + 1, t, j, idx, h => by
    have e : idx = (Fin.succ (⟨k + j.val, by
        rw [Nat.add_comm k' k]; exact Nat.add_lt_add_left j.isLt k⟩ : Fin (k' + k)) :
          Fin ((k' + k) + 1)) :=
      Fin.ext (h.trans (by show k + 1 + j.val = k + j.val + 1; omega))
    subst e
    exact app_snd k (Fin.tail t) j _ rfl

theorem fstPart_heq : ∀ (k : ℕ) (t : Fin k → Seed R C)
    (w : (i : Fin (k' + k)) → (app R s' k t i).obs.V) (i : Fin k) (idx : Fin (k' + k)),
    idx.val = i.val → HEq (fstPart R s' k t w i) (w idx)
  | 0, _, _, i, _, _ => i.elim0
  | k + 1, t, w, ⟨0, _⟩, idx, h => by
    have e : idx = (0 : Fin ((k' + k) + 1)) := Fin.ext h
    subst e
    exact HEq.rfl
  | k + 1, t, w, ⟨i + 1, hi⟩, idx, h => by
    have e : idx = (Fin.succ (⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ hi) (Nat.le_add_left k k')⟩ :
        Fin (k' + k)) : Fin ((k' + k) + 1)) := Fin.ext h
    subst e
    exact fstPart_heq k (Fin.tail t) (fun i => w (Fin.succ i)) ⟨i, by omega⟩ ⟨i, by omega⟩ rfl

theorem sndPart_heq : ∀ (k : ℕ) (t : Fin k → Seed R C)
    (w : (i : Fin (k' + k)) → (app R s' k t i).obs.V) (j : Fin k') (idx : Fin (k' + k)),
    idx.val = k + j.val → HEq (sndPart R s' k t w j) (w idx)
  | 0, _, _, j, idx, h => by
    have e : idx = j := Fin.ext (h.trans (Nat.zero_add _))
    subst e
    exact HEq.rfl
  | k + 1, t, w, j, idx, h => by
    have e : idx = (Fin.succ (⟨k + j.val, by
        rw [Nat.add_comm k' k]; exact Nat.add_lt_add_left j.isLt k⟩ : Fin (k' + k)) :
          Fin ((k' + k) + 1)) :=
      Fin.ext (h.trans (by show k + 1 + j.val = k + j.val + 1; omega))
    subst e
    exact sndPart_heq k (Fin.tail t) (fun i => w (Fin.succ i)) j _ rfl

theorem obsCollect_liftObs {A : Type} : ∀ (k : ℕ) (s : Fin k → Seed R A) (F G : ObsSpace)
    (Ψ : F.V ≃L[ℝ] G.V) (x : (obsAll R k s F).V),
    obsCollect R k s G (liftObs R k s F G Ψ x) =
      (Ψ (obsCollect R k s F x).1, (obsCollect R k s F x).2)
  | 0, _, _, _, _, _ => rfl
  | k + 1, s, F, G, Ψ, x => by
    have h := obsCollect_liftObs k (Fin.tail s) (F.prod (s 0).obs) (G.prod (s 0).obs)
      (Ψ.prod (ContinuousLinearEquiv.refl ℝ _)) x
    change consEquiv R s G (obsCollect R k (Fin.tail s) (G.prod (s 0).obs)
      (liftObs R k (Fin.tail s) (F.prod (s 0).obs) (G.prod (s 0).obs)
        (Ψ.prod (ContinuousLinearEquiv.refl ℝ _)) x)) = _
    rw [h]
    rfl

end Append

/-! ### The composite of two iterated crossings -/

section Compose

variable (R : Type) [CommRing R]

/-- Iterated crossing followed by the pushforward and the identification of lines. -/
def phi {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {B X' : Type} [LinearOrder B]
    [TopologicalSpace X'] {T' : Set X'} {F' : ObsSpace} (φ : Y.toFaceIndex.Hom Y'.toFaceIndex)
    {k : ℕ} {s : Fin k → Seed R B} {W : TopCat.{0}} {T : Set W} {F : ObsSpace}
    (g : C(spaceAll R k s W, X')) (hg : Set.MapsTo g (subAll R k s W T) T')
    (Ψ : (obsAll R k s F).V ≃L[ℝ] F'.V) (n : ℕ) :
    PairChain R Y B W T n ⊗[R] Line R F →ₗ[R]
      PairChain R Y' B X' T' (degAll R k s n) ⊗[R] Line R F' :=
  TensorProduct.map (pp R φ g hg (degAll R k s n)) (lineCast R (obsAll R k s F) F' Ψ) ∘ₗ
    crossAll R Y k s W T F n

theorem step_rl {I : Type} {Y : MFSet I} {A C X : Type} [TopologicalSpace X] [LinearOrder A]
    [LinearOrder C] (e : A ↪ C) (a : A) (E : ObsSpace) (T : Set X) (n : ℕ) (F : ObsSpace)
    (z : ImplicitAtlas.Full.FA.CycleProduct.Top R E.V E.dim) :
    TensorProduct.map (rl R (Y := Y) e (crossSub T E) (n + E.dim)) LinearMap.id ∘ₗ
        step R (Y := Y) a E T n F z =
      step R (Y := Y) (e a) E T n F z ∘ₗ TensorProduct.map (rl R e T n) LinearMap.id := by
  have h := step_comm R (Y := Y) (Y' := Y) a (e a) E T T n F F
    (ContinuousLinearEquiv.refl ℝ F.V) (rl R e T n) (rl R e (crossSub T E) (n + E.dim))
    (fun σ => by
      unfold crossSimplex rl
      rw [pairLift_comp, pairLift_comp]
      exact pairLift_congr R (relabel_cross e n a (n + E.dim) E.dim
        (ImplicitAtlas.Full.HA.SmallChains.single ℤ σ 1)) _ _) z
  have h1 : (ContinuousLinearEquiv.refl ℝ F.V).prod (ContinuousLinearEquiv.refl ℝ E.V) =
      ContinuousLinearEquiv.refl ℝ (F.prod E).V :=
    ContinuousLinearEquiv.ext (funext fun _ => rfl)
  rw [h1, lineCast_refl R (F.prod E), lineCast_refl R F] at h
  exact h

variable {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'} {Y'' : MFSet I''} {A' A'' X' X'' : Type}
  [TopologicalSpace X'] [TopologicalSpace X''] [LinearOrder A'] [LinearOrder A'']
  (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid)
  (φ' : Y'.toFaceIndex.Hom Y''.toFaceIndex) (hφ' : φ'.Valid) (e' : A' ↪ A'')
  {T' : Set X'} {T'' : Set X''} {F' F'' : ObsSpace} {k' : ℕ} (s' : Fin k' → Seed R A'')
  (g' : C(spaceAll R k' s' (TopCat.of X'), X''))
  (hg' : Set.MapsTo g' (subAll R k' s' (TopCat.of X') T') T'')
  (Ψ' : (obsAll R k' s' F').V ≃L[ℝ] F''.V)

/-- The map of the composite. -/
def compG : (k : ℕ) → (s : Fin k → Seed R A') → (W : TopCat.{0}) → C(spaceAll R k s W, X') →
    C(spaceAll R (k' + k) (app R s' k (renameSeeds R e' s)) W, X'')
  | 0, _, W, g => g'.comp (liftMap R k' s' W (TopCat.of X') g)
  | k + 1, s, W, g => compG k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) g

include hg' in
theorem compG_mapsTo : ∀ (k : ℕ) (s : Fin k → Seed R A') (W : TopCat.{0})
    (g : C(spaceAll R k s W, X')) (T : Set W), Set.MapsTo g (subAll R k s W T) T' →
    Set.MapsTo (compG R e' s' g' k s W g)
      (subAll R (k' + k) (app R s' k (renameSeeds R e' s)) W T) T''
  | 0, _, W, g, T, hg => hg'.comp (liftMap_mapsTo R k' s' W (TopCat.of X') g T T' hg)
  | k + 1, s, W, g, T, hg =>
    compG_mapsTo k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) g (crossSub T (s 0).obs) hg

/-- The identification of obstruction spaces of the composite. -/
def compPsi : (k : ℕ) → (s : Fin k → Seed R A') → (F : ObsSpace) →
    ((obsAll R k s F).V ≃L[ℝ] F'.V) →
    ((obsAll R (k' + k) (app R s' k (renameSeeds R e' s)) F).V ≃L[ℝ] F''.V)
  | 0, _, F, Ψ => (liftObs R k' s' F F' Ψ).trans Ψ'
  | k + 1, s, F, Ψ => compPsi k (Fin.tail s) (F.prod (s 0).obs) Ψ

theorem degAll_app : ∀ (k : ℕ) (s : Fin k → Seed R A') (n : ℕ),
    degAll R (k' + k) (app R s' k (renameSeeds R e' s)) n = degAll R k' s' (degAll R k s n)
  | 0, _, _ => rfl
  | k + 1, s, n => degAll_app k (Fin.tail s) (n + (s 0).obs.dim)

theorem compG_apply : ∀ (k : ℕ) (s : Fin k → Seed R A') (W : TopCat.{0})
    (g : C(spaceAll R k s W, X')) (p : spaceAll R (k' + k) (app R s' k (renameSeeds R e' s)) W),
    compG R e' s' g' k s W g p =
      g' (uncollect R k' s' (TopCat.of X')
        (g (uncollect R k s W
            ((collect R (k' + k) (app R s' k (renameSeeds R e' s)) W p).1,
              fstPart R s' k (renameSeeds R e' s)
                (collect R (k' + k) (app R s' k (renameSeeds R e' s)) W p).2)),
          sndPart R s' k (renameSeeds R e' s)
            (collect R (k' + k) (app R s' k (renameSeeds R e' s)) W p).2))
  | 0, s, W, g, p => by
    have h : liftMap R k' s' W (TopCat.of X') g p =
        uncollect R k' s' (TopCat.of X')
          (g (collect R k' s' W p).1, (collect R k' s' W p).2) := by
      conv_lhs => rw [← uncollect_collect R k' s' (TopCat.of X')
        (liftMap R k' s' W (TopCat.of X') g p)]
      rw [collect_liftMap]
      rfl
    exact congrArg g' h
  | k + 1, s, W, g, p =>
    compG_apply k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) g p

theorem compPsi_apply : ∀ (k : ℕ) (s : Fin k → Seed R A') (F : ObsSpace)
    (Ψ : (obsAll R k s F).V ≃L[ℝ] F'.V)
    (x : (obsAll R (k' + k) (app R s' k (renameSeeds R e' s)) F).V),
    compPsi R e' s' Ψ' k s F Ψ x =
      Ψ' ((obsCollect R k' s' F').symm
        (Ψ ((obsCollect R k s F).symm
            ((obsCollect R (k' + k) (app R s' k (renameSeeds R e' s)) F x).1,
              fstPart R s' k (renameSeeds R e' s)
                (obsCollect R (k' + k) (app R s' k (renameSeeds R e' s)) F x).2)),
          sndPart R s' k (renameSeeds R e' s)
            (obsCollect R (k' + k) (app R s' k (renameSeeds R e' s)) F x).2))
  | 0, s, F, Ψ, x => by
    have h : liftObs R k' s' F F' Ψ x =
        (obsCollect R k' s' F').symm
          (Ψ (obsCollect R k' s' F x).1, (obsCollect R k' s' F x).2) := by
      exact ((obsCollect R k' s' F').symm_apply_apply _).symm.trans
        (congrArg (obsCollect R k' s' F').symm (obsCollect_liftObs R k' s' F F' Ψ x))
    exact congrArg Ψ' h
  | k + 1, s, F, Ψ, x =>
    compPsi_apply k (Fin.tail s) (F.prod (s 0).obs) Ψ x

include hφ hφ' in
/-- Two iterated crossings compose to one. -/
theorem compose : ∀ (k : ℕ) (s : Fin k → Seed R A') (W : TopCat.{0}) (T : Set W) (F : ObsSpace)
    (g : C(spaceAll R k s W, X')) (hg : Set.MapsTo g (subAll R k s W T) T')
    (Ψ : (obsAll R k s F).V ≃L[ℝ] F'.V) (n : ℕ),
    phi R φ' g' hg' Ψ' (degAll R k s n) ∘ₗ
        TensorProduct.map (rl R e' T' (degAll R k s n)) LinearMap.id ∘ₗ phi R φ g hg Ψ n =
      TensorProduct.map (pairCast R (degAll_app R e' s' k s n)).toLinearMap LinearMap.id ∘ₗ
        phi R (φ'.comp φ) (compG R e' s' g' k s W g)
          (compG_mapsTo R e' s' g' hg' k s W g T hg) (compPsi R e' s' Ψ' k s F Ψ) n ∘ₗ
          TensorProduct.map (rl R (Y := Y) e' T n) LinearMap.id
  | 0, s, W, T, F, g, hg, Ψ, n => by
    have h1 : TensorProduct.map (rl R e' T' n) LinearMap.id ∘ₗ
          TensorProduct.map (pp R (A := A') φ g hg n) (lineCast R F F' Ψ) =
        TensorProduct.map (pp R φ g hg n) (lineCast R F F' Ψ) ∘ₗ
          TensorProduct.map (rl R e' T n) LinearMap.id := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
        LinearMap.comp_id, rl_pp R e' φ hφ g hg n]
      rfl
    have h2 := crossAll_naturality R φ hφ k' s' W (TopCat.of X') g T T' hg F F' Ψ n
    have h3 : TensorProduct.map (pp R (A := A'') φ' g' hg' (degAll R k' s' n))
            (lineCast R (obsAll R k' s' F') F'' Ψ') ∘ₗ
          TensorProduct.map
            (pp R (A := A'') φ (liftMap R k' s' W (TopCat.of X') g)
              (liftMap_mapsTo R k' s' W (TopCat.of X') g T T' hg) (degAll R k' s' n))
            (lineCast R (obsAll R k' s' F) (obsAll R k' s' F')
              (liftObs R k' s' F F' Ψ)) =
        TensorProduct.map
          (pp R (A := A'') (φ'.comp φ) (g'.comp (liftMap R k' s' W (TopCat.of X') g))
            (hg'.comp (liftMap_mapsTo R k' s' W (TopCat.of X') g T T' hg)) (degAll R k' s' n))
          (lineCast R (obsAll R k' s' F) F'' ((liftObs R k' s' F F' Ψ).trans Ψ')) := by
      rw [← TensorProduct.map_comp, pp_pp R φ hφ φ' hφ', lineCast_trans]
    have h4 : TensorProduct.map (pairCast R (Y := Y'') (A := A'') (T := T'')
          (degAll_app R e' s' 0 s n)).toLinearMap
          (LinearMap.id : Line R F'' →ₗ[R] Line R F'') = LinearMap.id :=
      TensorProduct.map_id
    rw [h4]
    refine LinearMap.ext fun x => ?_
    have e1 := LinearMap.congr_fun h1 x
    have e2 := LinearMap.congr_fun h2 (TensorProduct.map (rl R (Y := Y) e' T n) LinearMap.id x)
    have e3 := LinearMap.congr_fun h3 (crossAll R Y k' s' W T F n
      (TensorProduct.map (rl R (Y := Y) e' T n) LinearMap.id x))
    exact (congrArg (fun y => TensorProduct.map (pp R φ' g' hg' (degAll R k' s' n))
        (lineCast R (obsAll R k' s' F') F'' Ψ')
        (crossAll R Y' k' s' (TopCat.of X') T' F' n y)) e1).trans
      ((congrArg (TensorProduct.map (pp R φ' g' hg' (degAll R k' s' n))
        (lineCast R (obsAll R k' s' F') F'' Ψ')) e2).trans e3)
  | k + 1, s, W, T, F, g, hg, Ψ, n => by
    have ih := compose k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs)
      (F.prod (s 0).obs) g hg Ψ (n + (s 0).obs.dim)
    have h := step_rl R (Y := Y) e' (s 0).idx (s 0).obs T n F (s 0).val
    refine LinearMap.ext fun x => ?_
    have e1 := LinearMap.congr_fun ih (step R (Y := Y) (s 0).idx (s 0).obs T n F (s 0).val x)
    have e2 := LinearMap.congr_fun h x
    refine e1.trans ?_
    exact congrArg (fun y => (TensorProduct.map (pairCast R
        (degAll_app R e' s' k (Fin.tail s) (n + (s 0).obs.dim))).toLinearMap LinearMap.id)
      (phi R (φ'.comp φ) (compG R e' s' g' k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) g)
        (compG_mapsTo R e' s' g' hg' k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) g
          (crossSub T (s 0).obs) hg)
        (compPsi R e' s' Ψ' k (Fin.tail s) (F.prod (s 0).obs) Ψ) (n + (s 0).obs.dim) y)) e2

end Compose

/-! ### The canonical formula of a composite step -/

section Assembly

variable {R : Type} [CommRing R]

theorem cast_cast {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X] {T : Set X}
    {V : Type} [AddCommGroup V] [Module R V] {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (y : PairChain R Y A X T a ⊗[R] V) :
    TensorProduct.map (pairCast R h2).toLinearMap LinearMap.id
        (TensorProduct.map (pairCast R h1).toLinearMap LinearMap.id y) =
      TensorProduct.map (pairCast R (h1.trans h2)).toLinearMap LinearMap.id y := by
  subst h1 h2
  have h : TensorProduct.map (pairCast R (Y := Y) (A := A) (T := T) (rfl : a = a)).toLinearMap
      (LinearMap.id : V →ₗ[R] V) = LinearMap.id := TensorProduct.map_id
  rw [h]
  rfl

variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X X' : Type} [TopologicalSpace X]
  [TopologicalSpace X'] [LinearOrder A] [LinearOrder A'] {T : Set X} {T' : Set X'}
  {F F' : ObsSpace} {New : Type} [Fintype New] (κ : StepData R Y Y' A A' X X' T T' F F' New)

theorem canonical_reindex {m m' : ℕ} (h : m' = m) (E : Fin m ≃ New) (n : ℕ) :
    κ.canonical E n = κ.canonical ((finCongr h).trans E) n := by
  subst h
  rw [finCongr_refl, Equiv.refl_trans]

theorem canonical_eq_phi {k : ℕ} (en : Fin k ≃ New) (n : ℕ) :
    κ.canonical en n =
      TensorProduct.map (pairCast R (κ.degAll_seeds en n)).toLinearMap LinearMap.id ∘ₗ
        phi R (s := κ.seeds en) (W := TopCat.of X) (T := T) (F := F) κ.φ (κ.enumMap en)
          (κ.enumMap_mapsTo en) (κ.obsEnum en) n ∘ₗ
          TensorProduct.map (rl R κ.e T n) LinearMap.id := by
  unfold StepData.canonical phi
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (TensorProduct.map
      (pairCast R (κ.degAll_seeds en n)).toLinearMap LinearMap.id),
    ← TensorProduct.map_comp, LinearMap.id_comp]
  rfl

theorem canonical_of_seeds {m : ℕ} (E : Fin m ≃ New) (u : Fin m → Seed R A')
    (hu : κ.seeds E = u) (g : C(spaceAll R m u (TopCat.of X), X'))
    (hg : Set.MapsTo g (subAll R m u (TopCat.of X) T) T')
    (Ψ : (obsAll R m u F).V ≃L[ℝ] F'.V)
    (hgeq : ∀ (p : spaceAll R m u (TopCat.of X)) (v : (c : New) → (κ.seed c).obs.V),
      (∀ i, HEq ((collect R m u (TopCat.of X) p).2 i) (v (E i))) →
        g p = κ.g ((collect R m u (TopCat.of X) p).1, v))
    (hΨ : ∀ (x : (obsAll R m u F).V) (v : (c : New) → (κ.seed c).obs.V),
      (∀ i, HEq ((obsCollect R m u F x).2 i) (v (E i))) →
        Ψ x = κ.obsEquiv ((obsCollect R m u F x).1, v))
    (n : ℕ) (d : degAll R m u n = n + κ.degree) :
    κ.canonical E n =
      TensorProduct.map (pairCast R d).toLinearMap LinearMap.id ∘ₗ
        phi R (s := u) (W := TopCat.of X) (T := T) (F := F) κ.φ g hg Ψ n ∘ₗ
          TensorProduct.map (rl R κ.e T n) LinearMap.id := by
  subst hu
  have h1 : g = κ.enumMap E := by
    refine ContinuousMap.ext fun p => ?_
    refine hgeq p (κ.piEnum E (collect R m (κ.seeds E) (TopCat.of X) p).2) (fun i => ?_)
    exact heq_of_eq (Equiv.piCongrLeft_apply_apply (fun c => (κ.seed c).obs.V) E _ i).symm
  have h2 : Ψ = κ.obsEnum E := by
    refine ContinuousLinearEquiv.ext (funext fun x => ?_)
    refine hΨ x (κ.piEnum E (obsCollect R m (κ.seeds E) F x).2) (fun i => ?_)
    exact heq_of_eq (Equiv.piCongrLeft_apply_apply (fun c => (κ.seed c).obs.V) E _ i).symm
  subst h1 h2
  exact canonical_eq_phi κ E n

theorem canonical_comp {I'' : Type} {Y'' : MFSet I''} {A'' X'' : Type} [TopologicalSpace X'']
    [LinearOrder A''] {T'' : Set X''} {F'' : ObsSpace} {New' : Type} [Fintype New']
    (κ' : StepData R Y' Y'' A' A'' X' X'' T' T'' F' F'' New') {k k' : ℕ} (en : Fin k ≃ New)
    (en' : Fin k' ≃ New') (n : ℕ)
    (h : n + κ.degree + κ'.degree = n + (κ.comp κ').degree) :
    (κ.comp κ').canonical (finSumFinEquiv.symm.trans (Equiv.sumCongr en en')) n =
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        κ'.canonical en' (n + κ.degree) ∘ₗ κ.canonical en n := by
  obtain ⟨E, hE⟩ : ∃ E : Fin (k' + k) ≃ New ⊕ New',
      E = (finCongr (Nat.add_comm k' k)).trans
        (finSumFinEquiv.symm.trans (Equiv.sumCongr en en')) := ⟨_, rfl⟩
  have hl : ∀ (i : Fin k) (idx : Fin (k' + k)), idx.val = i.val → E idx = Sum.inl (en i) := by
    intro i idx hi
    have e : finCongr (Nat.add_comm k' k) idx = Fin.castAdd k' i := Fin.ext hi
    rw [hE]
    show Equiv.sumCongr en en' (finSumFinEquiv.symm (finCongr (Nat.add_comm k' k) idx)) = _
    rw [e, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have hr : ∀ (j : Fin k') (idx : Fin (k' + k)), idx.val = k + j.val →
      E idx = Sum.inr (en' j) := by
    intro j idx hj
    have e : finCongr (Nat.add_comm k' k) idx = Fin.natAdd k j := Fin.ext hj
    rw [hE]
    show Equiv.sumCongr en en' (finSumFinEquiv.symm (finCongr (Nat.add_comm k' k) idx)) = _
    rw [e, finSumFinEquiv_symm_apply_natAdd]
    rfl
  have hu : (κ.comp κ').seeds E =
      app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)) := by
    funext idx
    by_cases hi : idx.val < k
    · have e1 : app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)) idx =
          renameSeeds R κ'.e (κ.seeds en) ⟨idx.val, hi⟩ :=
        app_fst R (κ'.seeds en') k _ ⟨idx.val, hi⟩ idx rfl
      rw [e1]
      show (κ.comp κ').seed (E idx) = _
      rw [hl ⟨idx.val, hi⟩ idx rfl]
      rfl
    · have hj : idx.val - k < k' := by
        have := idx.isLt
        omega
      have hv : idx.val = k + (⟨idx.val - k, hj⟩ : Fin k').val := by
        show idx.val = k + (idx.val - k)
        omega
      have e1 : app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)) idx =
          κ'.seeds en' ⟨idx.val - k, hj⟩ := app_snd R (κ'.seeds en') k _ _ idx hv
      rw [e1]
      show (κ.comp κ').seed (E idx) = _
      rw [hr _ idx hv]
      rfl
  have hinl : ∀ (v : (c : New ⊕ New') → ((κ.comp κ').seed c).obs.V) (idx : Fin (k' + k))
      (a b : New ⊕ New'), a = b → HEq (v a) (v b) := fun v _ a b hab => by
    subst hab
    rfl
  have d : degAll R (k' + k) (app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en))) n =
      n + (κ.comp κ').degree := by
    rw [← hu]
    exact (κ.comp κ').degAll_seeds E n
  have hg1 : Set.MapsTo (κ.enumMap en) (subAll R k (κ.seeds en) (TopCat.of X) T) T' :=
    κ.enumMap_mapsTo en
  have hg2 : Set.MapsTo (κ'.enumMap en') (subAll R k' (κ'.seeds en') (TopCat.of X') T') T'' :=
    κ'.enumMap_mapsTo en'
  have hL := canonical_of_seeds (κ.comp κ') E
    (app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en))) hu
    (compG R κ'.e (κ'.seeds en') (κ'.enumMap en') k (κ.seeds en) (TopCat.of X) (κ.enumMap en))
    (compG_mapsTo R κ'.e (κ'.seeds en') (κ'.enumMap en') hg2 k (κ.seeds en) (TopCat.of X)
      (κ.enumMap en) T hg1)
    (compPsi R κ'.e (κ'.seeds en') (κ'.obsEnum en') k (κ.seeds en) F (κ.obsEnum en))
    (fun p v hv => by
      rw [compG_apply]
      have e1 : ∀ (y : X) r, κ.enumMap en
          (uncollect R k (κ.seeds en) (TopCat.of X) (y, r)) = κ.g (y, κ.piEnum en r) := by
        intro y r
        show κ.g ((collect R k (κ.seeds en) (TopCat.of X) _).1,
          κ.piEnum en (collect R k (κ.seeds en) (TopCat.of X) _).2) = _
        rw [collect_uncollect]
      have e2 : ∀ (y : X') r, κ'.enumMap en'
          (uncollect R k' (κ'.seeds en') (TopCat.of X') (y, r)) =
            κ'.g (y, κ'.piEnum en' r) := by
        intro y r
        show κ'.g ((collect R k' (κ'.seeds en') (TopCat.of X') _).1,
          κ'.piEnum en' (collect R k' (κ'.seeds en') (TopCat.of X') _).2) = _
        rw [collect_uncollect]
      erw [e1, e2]
      have p1 : κ.piEnum en (fstPart R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en))
          (collect R (k' + k) (app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)))
            (TopCat.of X) p).2) = fun c => v (Sum.inl c) := by
        funext c
        obtain ⟨i, rfl⟩ := en.surjective c
        refine (Equiv.piCongrLeft_apply_apply (fun c => (κ.seed c).obs.V) en _ i).trans
          (eq_of_heq ?_)
        have hidx : i.val < k' + k := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left k k')
        exact (fstPart_heq R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)) _ i
          ⟨i.val, hidx⟩ rfl).trans ((hv ⟨i.val, hidx⟩).trans
            (hinl v ⟨i.val, hidx⟩ _ _ (hl i ⟨i.val, hidx⟩ rfl)))
      have p2 : κ'.piEnum en' (sndPart R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en))
          (collect R (k' + k) (app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)))
            (TopCat.of X) p).2) = fun c => v (Sum.inr c) := by
        funext c
        obtain ⟨j, rfl⟩ := en'.surjective c
        refine (Equiv.piCongrLeft_apply_apply (fun c => (κ'.seed c).obs.V) en' _ j).trans
          (eq_of_heq ?_)
        have hidx : k + j.val < k' + k := by
          rw [Nat.add_comm k' k]
          exact Nat.add_lt_add_left j.isLt k
        exact (sndPart_heq R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)) _ j
          ⟨k + j.val, hidx⟩ rfl).trans ((hv ⟨k + j.val, hidx⟩).trans
            (hinl v ⟨k + j.val, hidx⟩ _ _ (hr j ⟨k + j.val, hidx⟩ rfl)))
      rw [p1, p2]
      rfl)
    (fun x v hv => by
      rw [compPsi_apply]
      have e1 : ∀ (f : F.V) r, κ.obsEnum en
          ((obsCollect R k (κ.seeds en) F).symm (f, r)) = κ.obsEquiv (f, κ.piEnum en r) := by
        intro f r
        show κ.obsEquiv (((ContinuousLinearEquiv.refl ℝ F.V).prod (κ.piEnum en))
          (obsCollect R k (κ.seeds en) F ((obsCollect R k (κ.seeds en) F).symm (f, r)))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rfl
      have e2 : ∀ (f : F'.V) r, κ'.obsEnum en'
          ((obsCollect R k' (κ'.seeds en') F').symm (f, r)) =
            κ'.obsEquiv (f, κ'.piEnum en' r) := by
        intro f r
        show κ'.obsEquiv (((ContinuousLinearEquiv.refl ℝ F'.V).prod (κ'.piEnum en'))
          (obsCollect R k' (κ'.seeds en') F'
            ((obsCollect R k' (κ'.seeds en') F').symm (f, r)))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rfl
      erw [e1, e2]
      have p1 : κ.piEnum en (fstPart R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en))
          (obsCollect R (k' + k) (app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)))
            F x).2) = fun c => v (Sum.inl c) := by
        funext c
        obtain ⟨i, rfl⟩ := en.surjective c
        refine (Equiv.piCongrLeft_apply_apply (fun c => (κ.seed c).obs.V) en _ i).trans
          (eq_of_heq ?_)
        have hidx : i.val < k' + k := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left k k')
        exact (fstPart_heq R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)) _ i
          ⟨i.val, hidx⟩ rfl).trans ((hv ⟨i.val, hidx⟩).trans
            (hinl v ⟨i.val, hidx⟩ _ _ (hl i ⟨i.val, hidx⟩ rfl)))
      have p2 : κ'.piEnum en' (sndPart R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en))
          (obsCollect R (k' + k) (app R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)))
            F x).2) = fun c => v (Sum.inr c) := by
        funext c
        obtain ⟨j, rfl⟩ := en'.surjective c
        refine (Equiv.piCongrLeft_apply_apply (fun c => (κ'.seed c).obs.V) en' _ j).trans
          (eq_of_heq ?_)
        have hidx : k + j.val < k' + k := by
          rw [Nat.add_comm k' k]
          exact Nat.add_lt_add_left j.isLt k
        exact (sndPart_heq R (κ'.seeds en') k (renameSeeds R κ'.e (κ.seeds en)) _ j
          ⟨k + j.val, hidx⟩ rfl).trans ((hv ⟨k + j.val, hidx⟩).trans
            (hinl v ⟨k + j.val, hidx⟩ _ _ (hr j ⟨k + j.val, hidx⟩ rfl)))
      rw [p1, p2]
      rfl)
    n d
  have mv : ∀ (m m' : ℕ) (hm : m = m')
      (y : PairChain R Y' A' X' T' m ⊗[R] Line R F'),
      phi R (s := κ'.seeds en') (W := TopCat.of X') (T := T') (F := F') κ'.φ (κ'.enumMap en') hg2
          (κ'.obsEnum en') m'
          (TensorProduct.map (rl R κ'.e T' m') LinearMap.id
            (TensorProduct.map (pairCast R hm).toLinearMap LinearMap.id y)) =
        TensorProduct.map (pairCast R (congrArg (degAll R k' (κ'.seeds en')) hm)).toLinearMap
          LinearMap.id
          (phi R (s := κ'.seeds en') (W := TopCat.of X') (T := T') (F := F') κ'.φ (κ'.enumMap en')
            hg2 (κ'.obsEnum en') m (TensorProduct.map (rl R κ'.e T' m) LinearMap.id y)) := by
    intro m m' hm y
    subst hm
    have h1 : TensorProduct.map (pairCast R (Y := Y') (A := A') (T := T')
        (rfl : m = m)).toLinearMap (LinearMap.id : Line R F' →ₗ[R] Line R F') = LinearMap.id :=
      TensorProduct.map_id
    have h2 : TensorProduct.map (pairCast R (Y := Y'') (A := A'') (T := T'')
        (rfl : degAll R k' (κ'.seeds en') m = degAll R k' (κ'.seeds en') m)).toLinearMap
        (LinearMap.id : Line R F'' →ₗ[R] Line R F'') = LinearMap.id := TensorProduct.map_id
    rw [h1, h2]
    rfl
  have hc := compose R κ.φ κ.valid κ'.φ κ'.valid κ'.e (κ'.seeds en') (κ'.enumMap en') hg2
    (κ'.obsEnum en') k (κ.seeds en) (TopCat.of X) T F (κ.enumMap en) hg1 (κ.obsEnum en) n
  rw [canonical_reindex (κ.comp κ') (Nat.add_comm k' k), ← hE, hL, canonical_eq_phi κ en n,
    canonical_eq_phi κ' en' (n + κ.degree)]
  refine LinearMap.ext fun x => Eq.symm ?_
  have hrl : TensorProduct.map (rl R κ'.e T n) LinearMap.id
        (TensorProduct.map (rl R κ.e T n) LinearMap.id x) =
      TensorProduct.map (rl R (κ.comp κ').e T n) (LinearMap.id : Line R F →ₗ[R] Line R F) x := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, rl_rl]
    rfl
  have hc' := LinearMap.congr_fun hc (TensorProduct.map (rl R κ.e T n) LinearMap.id x)
  simp only [LinearMap.comp_apply] at hc' ⊢
  rw [mv _ _ (κ.degAll_seeds en n), hc', cast_cast, cast_cast, cast_cast, hrl]
  rfl

end Assembly

/-- **L2 and L4.** -/
theorem proved :
    (∀ (R : Type) [CommRing R] {I I' I'' : Type} (Y : MFSet I) (Y' : MFSet I') (Y'' : MFSet I'')
    (A A' A'' X X' X'' : Type) [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
    [LinearOrder A] [LinearOrder A'] [LinearOrder A'']
    (T : Set X) (T' : Set X') (T'' : Set X'') (F F' F'' : ObsSpace)
    (New New' : Type) [Fintype New] [Fintype New']
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (κ' : StepData R Y' Y'' A' A'' X' X'' T' T'' F' F'' New')
    (k k' : ℕ) (en : Fin k ≃ New) (en' : Fin k' ≃ New') (n : ℕ)
    (h : n + κ.degree + κ'.degree = n + (κ.comp κ').degree),
    (κ.comp κ').canonical (finSumFinEquiv.symm.trans (Equiv.sumCongr en en')) n =
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        κ'.canonical en' (n + κ.degree) ∘ₗ κ.canonical en n) ∧
    (∀ {I : Type} (Y : MFSet I) (A C X E : Type) [TopologicalSpace X] [TopologicalSpace E]
    [LinearOrder A] [LinearOrder C] (e : A ↪ C) (a : A) (n N m : ℕ)
    (τ : singularChain ℤ E m),
    (relabel (Y := Y) (X := X × E) e N).comp (augmentedCross a n N τ) =
      (augmentedCross (e a) n N τ).comp (relabel e n)) := by
  constructor
  · intro R _ I I' I'' Y Y' Y'' A A' A'' X X' X'' _ _ _ _ _ _ T T' T'' F F' F'' New New' _ _ κ κ'
      k k' en en' n h
    exact canonical_comp κ κ' en en' n h
  · intro I Y A C X E _ _ _ _ e a n N m τ
    exact relabel_cross e n a N m τ

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite

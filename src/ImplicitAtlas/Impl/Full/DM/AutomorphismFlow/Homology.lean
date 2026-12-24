import VirtualFundamentalClass.Impl.Homology.TwoOpenSmallChains
import VirtualFundamentalClass.Impl.Homology.HomotopicCycleBoundary
import VirtualFundamentalClass.Impl.Homology.RelativeMVGlue
import Mathlib.Analysis.Convex.Contractible

/-!
# Vanishing of first homology for a two-disc cover

If a space is covered by two contractible open sets with path connected
intersection then its rational first singular homology vanishes.
-/

noncomputable section
open CategoryTheory TopCat AlgebraicTopology VFC VFC.BarySubdiv Set

namespace ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma onChains_comp' (k : ℕ) (f : C(X,Y)) (g : C(Y,Z)) (z : (CQ X).X k) :
    onChains k g (onChains k f z) = onChains k (g.comp f) z :=
  (congrArg (fun φ => φ.f k z) (chainsQ.map_comp (X := TopCat.of X) (Y := TopCat.of Y)
    (Z := TopCat.of Z) f g)).symm

lemma onChains_id' (k : ℕ) (z : (CQ X).X k) : onChains k (ContinuousMap.id X) z = z :=
  congrArg (fun φ => φ.f k z) (chainsQ.map_id (TopCat.of X))

lemma onChains_add' (k : ℕ) (f : C(X,Y)) (a b : (CQ X).X k) :
    onChains k f (a + b) = onChains k f a + onChains k f b := by
  unfold onChains
  exact map_add _ _ _

lemma onChains_zero' (k : ℕ) (f : C(X,Y)) : onChains k f (0 : (CQ X).X k) = 0 := by
  unfold onChains
  exact map_zero _

lemma chain_induction {k : ℕ} (P : (CQ X).X k → Prop) (z : (CQ X).X k) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hs : ∀ σ a, P (simplexChain σ a)) : P z :=
  Finsupp.induction_linear (p := fun t : C(DeltaQ k, X) →₀ ℚ => P t) z h0 hadd hs

/-- Pushing chains forward is `mapDomain` on the singular simplices. -/
lemma onChains_eq_mapDomain (k : ℕ) (f : C(X,Y)) (z : (CQ X).X k) :
    (onChains k f z : C(DeltaQ k, Y) →₀ ℚ) =
      Finsupp.mapDomain (fun σ => f.comp σ) (z : C(DeltaQ k, X) →₀ ℚ) := by
  refine chain_induction (P := fun z => (onChains k f z : C(DeltaQ k, Y) →₀ ℚ) =
      Finsupp.mapDomain (fun σ => f.comp σ) (z : C(DeltaQ k, X) →₀ ℚ)) z ?_ ?_ ?_
  · dsimp only
    rw [onChains_zero']
    exact (Finsupp.mapDomain_zero (f := fun σ : C(DeltaQ k, X) => f.comp σ)).symm
  · intro a b ha hb
    dsimp only at ha hb ⊢
    rw [onChains_add']
    change (onChains k f a : C(DeltaQ k, Y) →₀ ℚ) + (onChains k f b : C(DeltaQ k, Y) →₀ ℚ) =
      Finsupp.mapDomain _ ((a : C(DeltaQ k, X) →₀ ℚ) + (b : C(DeltaQ k, X) →₀ ℚ))
    rw [ha, hb, Finsupp.mapDomain_add]
  · intro σ a
    dsimp only
    rw [onChains_single]
    exact (Finsupp.mapDomain_single (f := fun σ : C(DeltaQ k, X) => f.comp σ)).symm

lemma onChains_val_injective (k : ℕ) (U : Set X) {a b : (CQ U).X k}
    (h : onChains k (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a =
      onChains k (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) b) : a = b := by
  have hinj : Function.Injective (fun σ : C(DeltaQ k, U) =>
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp σ) := by
    intro σ τ e
    refine ContinuousMap.ext fun t => Subtype.ext ?_
    exact DFunLike.congr_fun e t
  have e1 := onChains_eq_mapDomain k (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a
  have e2 := onChains_eq_mapDomain k (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) b
  exact Finsupp.mapDomain_injective hinj (e1.symm.trans (h.trans e2))

lemma exists_of_mem_support_onChains (k : ℕ) (f : C(X,Y)) (z : (CQ X).X k)
    (σ : C(DeltaQ k, Y)) (hσ : σ ∈ (onChains k f z : C(DeltaQ k, Y) →₀ ℚ).support) :
    ∃ τ : C(DeltaQ k, X), f.comp τ = σ := by
  classical
  rw [onChains_eq_mapDomain] at hσ
  obtain ⟨τ, -, h⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  exact ⟨τ, h⟩

lemma chainIn_zero' (k : ℕ) (U : Set X) : chainIn U (0 : (CQ X).X k) :=
  ⟨0, (onChains_zero' _ _).symm⟩

lemma chainIn_smul' {k : ℕ} (U : Set X) (c : ℚ) {a : (CQ X).X k} (ha : chainIn U a) :
    chainIn U (c • a) := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨c • u, ?_⟩
  unfold onChains
  exact (map_smul _ _ _).symm

lemma chainIn_sum' {k : ℕ} (U : Set X) {ι : Type} (s : Finset ι) (f : ι → (CQ X).X k)
    (h : ∀ i ∈ s, chainIn U (f i)) : chainIn U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using chainIn_zero' k U
  | insert hi ih =>
    rw [Finset.sum_insert hi]
    exact chainIn_add U (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma chainIn_simplex {k : ℕ} (U : Set X) (σ : C(DeltaQ k, X)) (h : ∀ t, σ t ∈ U) (a : ℚ) :
    chainIn U (simplexChain σ a) := by
  refine ⟨simplexChain (⟨fun t => ⟨σ t, h t⟩, σ.continuous.subtype_mk h⟩ : C(DeltaQ k, U)) a, ?_⟩
  rw [onChains_single]
  rfl

/-- The constant 1-simplex bounds the constant 2-simplex. -/
lemma d_const_two (y : Y) :
    (CQ Y).d 2 1 (simplexChain (ContinuousMap.const (DeltaQ 2) y) 1) =
      simplexChain (ContinuousMap.const (DeltaQ 1) y) 1 := by
  rw [d_simplex 1]
  change ∑ i : Fin 3, ((-1 : ℚ)^(i : ℕ)) •
    simplexChain ((ContinuousMap.const (DeltaQ 2) y).comp (cofaceTop 1 i)) 1 = _
  have h : ∀ i : Fin 3, (ContinuousMap.const (DeltaQ 2) y).comp (cofaceTop 1 i) =
      ContinuousMap.const (DeltaQ 1) y := fun i => ContinuousMap.ext fun _ => rfl
  simp only [h, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    neg_one_sq, one_smul, neg_one_smul]
  abel

lemma onChains_const (y : Y) (k : ℕ) (z : (CQ X).X k) :
    ∃ a : ℚ, onChains k (ContinuousMap.const X y) z =
      a • simplexChain (ContinuousMap.const (DeltaQ k) y) 1 := by
  refine chain_induction (P := fun z => ∃ a : ℚ, onChains k (ContinuousMap.const X y) z =
      a • simplexChain (ContinuousMap.const (DeltaQ k) y) 1) z ?_ ?_ ?_
  · exact ⟨0, by rw [onChains_zero', zero_smul]⟩
  · rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [onChains_add', ha, hb, add_smul]⟩
  · intro σ a
    refine ⟨a, ?_⟩
    rw [onChains_single]
    change Finsupp.single (ContinuousMap.const (DeltaQ k) y) a =
      a • Finsupp.single (ContinuousMap.const (DeltaQ k) y) (1:ℚ)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every 1-cycle of a contractible space bounds. -/
lemma boundary_of_contractible [ContractibleSpace Y] (z : (CQ Y).X 1)
    (hz : (CQ Y).d 1 0 z = 0) : ∃ b : (CQ Y).X 2, (CQ Y).d 2 1 b = z := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  obtain ⟨b, hb⟩ := homotopic_cycle_boundary (ContinuousMap.const Y y) (ContinuousMap.id Y)
    hy.symm 1 z (fun k hk => by
      obtain rfl : k = 0 := by omega
      exact hz)
  obtain ⟨a, ha⟩ := onChains_const (X := Y) y 1 z
  refine ⟨a • simplexChain (ContinuousMap.const (DeltaQ 2) y) 1 + b, ?_⟩
  rw [onChains_id', ha] at hb
  rw [map_add, map_smul, d_const_two]
  exact hb.symm

/-- The sum of the coefficients of a 0-chain. -/
def aug : (C(DeltaQ 0, X) →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => (1:ℚ))

lemma aug_d (c : (CQ X).X 1) : aug (X := X) ((CQ X).d 1 0 c) = 0 := by
  refine chain_induction (P := fun c => aug (X := X) ((CQ X).d 1 0 c) = 0) c ?_ ?_ ?_
  · dsimp only
    rw [map_zero]
    exact map_zero (aug (X := X))
  · intro a b ha hb
    dsimp only at ha hb ⊢
    rw [map_add]
    change aug (X := X) (((CQ X).d 1 0 a : C(DeltaQ 0, X) →₀ ℚ) +
      ((CQ X).d 1 0 b : C(DeltaQ 0, X) →₀ ℚ)) = 0
    rw [map_add, ha, hb, add_zero]
  · intro σ a
    dsimp only
    rw [d_simplex' 0, Fin.sum_univ_two]
    change aug (X := X) (((-1 : ℚ)^((0 : Fin 2) : ℕ) * a) •
        Finsupp.single (σ.comp (cofaceTop 0 0)) (1:ℚ) +
      ((-1 : ℚ)^((1 : Fin 2) : ℕ) * a) • Finsupp.single (σ.comp (cofaceTop 0 1)) (1:ℚ)) = 0
    simp [aug, Finsupp.linearCombination_single]

lemma simplex_zero_val (w : DeltaQ 0) : w.val (0 : Fin 1) = 1 := by
  have h := w.property
  change ∑ i : Fin 1, w.val i = 1 at h
  rw [Fin.sum_univ_one] at h
  exact h

/-- The coordinate of the 1-simplex in the unit interval. -/
def toI : C(DeltaQ 1, unitInterval) where
  toFun w := ⟨(w.val (1 : Fin 2) : ℝ), by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    have h := w.property
    change ∑ i : Fin 2, w.val i = 1 at h
    rw [Fin.sum_univ_two] at h
    have : w.val (1 : Fin 2) ≤ 1 := h ▸ le_add_self
    exact_mod_cast this⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (NNReal.continuous_coe.comp ?_) _
    exact (continuous_apply (1 : Fin 2)).comp continuous_subtype_val

lemma toI_coface_zero (w : DeltaQ 0) : toI (cofaceTop 0 0 w) = 1 := by
  apply Subtype.ext
  change (((cofaceTop 0 0 w).val (1 : Fin 2) : NNReal) : ℝ) = 1
  have h : (cofaceTop 0 0 w).val (1 : Fin 2) = w.val (0 : Fin 1) := by
    have e : (cofaceTop 0 0 w).val (1 : Fin 2) = ∑ j ∈ Finset.univ.filter
        (fun j : Fin 1 => Fin.succAbove (0 : Fin 2) j = (1 : Fin 2)), w.val j := by
      change (SimplexCategory.toTopMap (SimplexCategory.δ 0) w).1 (1 : Fin 2) = _
      unfold SimplexCategory.toTopMap
      dsimp only
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [e, Finset.sum_filter, Fin.sum_univ_one, if_pos (by decide)]
  rw [h, simplex_zero_val]
  rfl

lemma toI_coface_one (w : DeltaQ 0) : toI (cofaceTop 0 1 w) = 0 := by
  apply Subtype.ext
  change (((cofaceTop 0 1 w).val (1 : Fin 2) : NNReal) : ℝ) = 0
  have h : (cofaceTop 0 1 w).val (1 : Fin 2) = 0 := by
    have e : (cofaceTop 0 1 w).val (1 : Fin 2) = ∑ j ∈ Finset.univ.filter
        (fun j : Fin 1 => Fin.succAbove (1 : Fin 2) j = (1 : Fin 2)), w.val j := by
      change (SimplexCategory.toTopMap (SimplexCategory.δ 1) w).1 (1 : Fin 2) = _
      unfold SimplexCategory.toTopMap
      dsimp only
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [e, Finset.sum_filter, Fin.sum_univ_one, if_neg (by decide)]
  rw [h]
  rfl

/-- A path gives a 1-simplex whose boundary is the difference of its ends. -/
lemma d_path {p x : X} (γ : Path p x) :
    (CQ X).d 1 0 (simplexChain (γ.toContinuousMap.comp toI) 1) =
      simplexChain (ContinuousMap.const (DeltaQ 0) x) 1 -
        simplexChain (ContinuousMap.const (DeltaQ 0) p) 1 := by
  rw [d_simplex 0, Fin.sum_univ_two]
  have h0 : (γ.toContinuousMap.comp toI).comp (cofaceTop 0 0) =
      ContinuousMap.const (DeltaQ 0) x := by
    refine ContinuousMap.ext fun w => ?_
    change γ (toI (cofaceTop 0 0 w)) = x
    rw [toI_coface_zero, γ.target]
  have h1 : (γ.toContinuousMap.comp toI).comp (cofaceTop 0 1) =
      ContinuousMap.const (DeltaQ 0) p := by
    refine ContinuousMap.ext fun w => ?_
    change γ (toI (cofaceTop 0 1 w)) = p
    rw [toI_coface_one, γ.source]
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
  exact (sub_eq_add_neg _ _).symm

lemma eq_const_zero (σ : C(DeltaQ 0, X)) (w0 : DeltaQ 0) : σ = ContinuousMap.const _ (σ w0) := by
  refine ContinuousMap.ext fun w => ?_
  have : w = w0 := by
    apply Subtype.ext
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    rw [simplex_zero_val w, simplex_zero_val w0]
  rw [this]
  rfl

/-- Mayer–Vietoris in degree one for two contractible open sets. -/
theorem cycle_boundary_of_cover (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [ContractibleSpace U] [ContractibleSpace V] (hpc : IsPathConnected (U ∩ V))
    (z : (CQ X).X 1) (hz : (CQ X).d 1 0 z = 0) : ∃ b : (CQ X).X 2, (CQ X).d 2 1 b = z := by
  classical
  have hzin : chainIn (U ∪ V) z := by
    have hm : ∀ x : X, x ∈ U ∪ V := fun x => hUV ▸ mem_univ x
    refine ⟨onChains 1 (⟨fun x => ⟨x, hm x⟩, continuous_id.subtype_mk hm⟩ : C(X, ↥(U ∪ V))) z, ?_⟩
    rw [onChains_comp']
    exact (onChains_id' 1 z).symm
  obtain ⟨b, -, u, v, ⟨u', hu⟩, ⟨v', hv⟩, huv⟩ :=
    smallForPair_mod_boundary U V hU hV z hzin (fun k hk => by
      obtain rfl : k = 0 := by omega
      rw [hz]
      exact ⟨0, 0, chainIn_zero' _ _, chainIn_zero' _ _, (add_zero _).symm⟩)
  obtain ⟨iU, hiU⟩ : ∃ i : C(U, X), i = ⟨Subtype.val, continuous_subtype_val⟩ := ⟨_, rfl⟩
  obtain ⟨iV, hiV⟩ : ∃ i : C(V, X), i = ⟨Subtype.val, continuous_subtype_val⟩ := ⟨_, rfl⟩
  have huU : u = onChains 1 iU u' := by rw [hiU]; exact hu
  have hvV : v = onChains 1 iV v' := by rw [hiV]; exact hv
  obtain ⟨w, hw⟩ : ∃ w : (CQ X).X 0, w = (CQ X).d 1 0 u := ⟨_, rfl⟩
  have hdv : (CQ X).d 1 0 v = -w := by
    have h0 : (CQ X).d 1 0 (u + v) = 0 := by
      rw [← huv, map_sub, hz, RelMVGlue.d_d, sub_zero]
    rw [map_add, ← hw] at h0
    exact eq_neg_of_add_eq_zero_right h0
  obtain ⟨wf, hwf⟩ : ∃ wf : C(DeltaQ 0, X) →₀ ℚ, wf = w := ⟨w, rfl⟩
  have w0 : DeltaQ 0 := ⟨fun _ => 1, by
    change ∑ i : Fin 1, (1 : NNReal) = 1
    simp⟩
  have hmem : ∀ σ ∈ wf.support, σ w0 ∈ U ∩ V := by
    intro σ hσ
    constructor
    · have h1 : (w : C(DeltaQ 0, X) →₀ ℚ) = onChains 0 iU ((CQ U).d 1 0 u') := by
        rw [hw, huU, RelMVGlue.d_onChains]
      rw [hwf, h1] at hσ
      obtain ⟨τ, hτ⟩ := exists_of_mem_support_onChains 0 _ _ σ hσ
      rw [← hτ, hiU]
      exact (τ w0).property
    · have h1 : (w : C(DeltaQ 0, X) →₀ ℚ) = -(onChains 0 iV ((CQ V).d 1 0 v')) := by
        have h2 : -w = onChains 0 iV ((CQ V).d 1 0 v') := by
          rw [← hdv, hvV, RelMVGlue.d_onChains]
        rw [← h2, neg_neg]
      rw [hwf, h1] at hσ
      change σ ∈ (-(onChains 0 iV ((CQ V).d 1 0 v') : C(DeltaQ 0, X) →₀ ℚ)).support at hσ
      rw [Finsupp.support_neg] at hσ
      obtain ⟨τ, hτ⟩ := exists_of_mem_support_onChains 0 _ _ σ hσ
      rw [← hτ, hiV]
      exact (τ w0).property
  obtain ⟨p, hp, -⟩ := id hpc
  have hjoin : ∀ σ ∈ wf.support, JoinedIn (U ∩ V) p (σ w0) := fun σ hσ =>
    hpc.joinedIn p hp _ (hmem σ hσ)
  let α : C(DeltaQ 0, X) → C(DeltaQ 1, X) := fun σ =>
    if h : σ ∈ wf.support then (hjoin σ h).somePath.toContinuousMap.comp toI
    else ContinuousMap.const _ p
  have hα : ∀ σ ∈ wf.support, ∀ t, α σ t ∈ U ∩ V := by
    intro σ hσ t
    simp only [α, dif_pos hσ]
    exact (hjoin σ hσ).somePath_mem (toI t)
  have hdα : ∀ σ ∈ wf.support, (CQ X).d 1 0 (simplexChain (α σ) 1) =
      simplexChain σ 1 - simplexChain (ContinuousMap.const (DeltaQ 0) p) 1 := by
    intro σ hσ
    simp only [α, dif_pos hσ]
    rw [d_path, ← eq_const_zero σ w0]
  obtain ⟨e, he⟩ : ∃ e : (CQ X).X 1, e = ∑ σ ∈ wf.support, wf σ • simplexChain (α σ) 1 :=
    ⟨_, rfl⟩
  have hde : (CQ X).d 1 0 e = w := by
    have h1 : (CQ X).d 1 0 e = ∑ σ ∈ wf.support,
        (wf σ • (simplexChain σ 1 : (CQ X).X 0) -
          wf σ • (simplexChain (ContinuousMap.const (DeltaQ 0) p) 1 : (CQ X).X 0)) := by
      rw [he, map_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [map_smul, hdα σ hσ, smul_sub]
    have h2 : (∑ σ ∈ wf.support, wf σ • (simplexChain σ 1 : (CQ X).X 0)) = w := by
      change (∑ σ ∈ wf.support, wf σ • Finsupp.single σ (1:ℚ)) = (w : C(DeltaQ 0, X) →₀ ℚ)
      rw [← hwf]
      conv_rhs => rw [← Finsupp.sum_single wf]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h3 : (∑ σ ∈ wf.support, wf σ) = 0 := by
      have h4 : aug (X := X) wf = 0 := by
        rw [hwf, hw]
        exact aug_d u
      rw [aug, Finsupp.linearCombination_apply] at h4
      simpa [Finsupp.sum] using h4
    rw [h1, Finset.sum_sub_distrib, h2, ← Finset.sum_smul, h3, zero_smul, sub_zero]
  have key : ∀ (W : Set X) [ContractibleSpace W] (i : C(W, X)),
      i = ⟨Subtype.val, continuous_subtype_val⟩ → ∀ c : (CQ X).X 1, chainIn W c →
      (CQ X).d 1 0 c = 0 → ∃ b : (CQ X).X 2, (CQ X).d 2 1 b = c := by
    intro W _ i hi c ⟨c', hc'⟩ hdc
    have hc : c = onChains 1 i c' := by rw [hi]; exact hc'
    have h1 : onChains 0 i ((CQ W).d 1 0 c') = onChains 0 i (0 : (CQ W).X 0) := by
      rw [onChains_zero', ← RelMVGlue.d_onChains, ← hc, hdc]
    rw [hi] at h1
    obtain ⟨b1, hb1⟩ := boundary_of_contractible c' (onChains_val_injective 0 W h1)
    refine ⟨onChains 2 i b1, ?_⟩
    rw [RelMVGlue.d_onChains, hb1, hc]
  have heU : chainIn U e := by
    rw [he]
    exact chainIn_sum' _ _ _ fun σ hσ =>
      chainIn_smul' _ _ (chainIn_simplex _ _ (fun t => (hα σ hσ t).1) _)
  have heV : chainIn V e := by
    rw [he]
    exact chainIn_sum' _ _ _ fun σ hσ =>
      chainIn_smul' _ _ (chainIn_simplex _ _ (fun t => (hα σ hσ t).2) _)
  obtain ⟨b1, hb1⟩ := key U iU hiU (u - e) (RelMVGlue.chainIn_sub U ⟨u', hu⟩ heU)
    (by rw [map_sub, hde, ← hw, sub_self])
  obtain ⟨b2, hb2⟩ := key V iV hiV (v + e) (chainIn_add V ⟨v', hv⟩ heV)
    (by rw [map_add, hdv, hde, neg_add_cancel])
  refine ⟨b + b1 + b2, ?_⟩
  rw [map_add, map_add, hb1, hb2]
  have : z = (CQ X).d 2 1 b + (u + v) := by rw [← huv]; abel
  rw [this]
  abel

theorem finrank_HQ_one_of_cover (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) [ContractibleSpace U] [ContractibleSpace V]
    (hpc : IsPathConnected (U ∩ V)) : Module.finrank ℚ (VFC.HQ 1 X) = 0 := by
  have h : (CQ X).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    exact fun z hz => cycle_boundary_of_cover U V hU hV hUV hpc z hz
  have h2 := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp h
  have h3 := h2.eq_of_src (𝟙 _) 0
  have h4 : ∀ a : VFC.HQ 1 X, a = 0 := fun a => by
    simpa using ConcreteCategory.congr_hom h3 a
  have : Subsingleton (VFC.HQ 1 X) := ⟨fun a b => (h4 a).trans (h4 b).symm⟩
  exact Module.finrank_zero_of_subsingleton

end ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

import ImplicitAtlas.Specs.Full.SA.DerivedLimit

/-!
# Weak chains of a directed preorder

Free modules on the weak chains, the alternating face boundary, and fillings of cycles by
appending an upper bound.  These are the chain-level ingredients of Pardon, A.9.7.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality

open CategoryTheory
open ImplicitAtlas.Full.SA

variable {R I J K : Type} [CommRing R] [Preorder I] [Preorder J] [Preorder K]

/-- Weak `q`-chains. -/
abbrev Chain (K : Type) [Preorder K] (q : ℕ) := Fin (q+1) →o K

/-- Finite formal combinations of weak `q`-chains. -/
abbrev Comb (R K : Type) [CommRing R] [Preorder K] (q : ℕ) := Chain K q →₀ R

/-- The alternating sum of the faces. -/
def bd (q : ℕ) : Comb R K (q+1) →ₗ[R] Comb R K q :=
  Finsupp.linearCombination R (fun σ : Chain K (q+1) =>
    ∑ k : Fin (q+2), (-1 : R)^k.val • Finsupp.single (faceChain σ k) 1)

theorem bd_single (q : ℕ) (σ : Chain K (q+1)) :
    bd (R := R) q (Finsupp.single σ 1) =
      ∑ k : Fin (q+2), (-1 : R)^k.val • Finsupp.single (faceChain σ k) 1 := by
  rw [bd, Finsupp.linearCombination_single, one_smul]

/-- The augmentation in degree zero. -/
def aug : Comb R K 0 →ₗ[R] R := Finsupp.linearCombination R (fun _ => (1 : R))

theorem aug_single (σ : Chain K 0) (r : R) : aug (Finsupp.single σ r) = r := by
  rw [aug, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem aug_bd_single (σ : Chain K 1) : aug (bd (R := R) 0 (Finsupp.single σ 1)) = 0 := by
  rw [bd_single, map_sum, Fin.sum_univ_two, map_smul, map_smul, aug_single, aug_single]
  simp

/-- Two linear maps agreeing on the support of `c` agree on `c`. -/
theorem eq_on_support {α M : Type*} [AddCommGroup M] [Module R M] (c : α →₀ R)
    (f g : (α →₀ R) →ₗ[R] M)
    (h : ∀ a ∈ c.support, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f c = g c := by
  conv_lhs => rw [← Finsupp.sum_single c]
  conv_rhs => rw [← Finsupp.sum_single c]
  rw [map_finsupp_sum, map_finsupp_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  show f (Finsupp.single a (c a)) = g (Finsupp.single a (c a))
  rw [← Finsupp.smul_single_one, map_smul, map_smul, h a ha]

theorem support_lin {α β : Type*} (f : α → β →₀ R) (c : α →₀ R) (b : β)
    (hb : b ∈ (Finsupp.linearCombination R f c).support) :
    ∃ a ∈ c.support, b ∈ (f a).support := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hb
  obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hb)
  exact ⟨a, ha, Finsupp.support_smul h⟩

theorem support_bd_single (q : ℕ) (σ : Chain K (q+1)) (ρ : Chain K q)
    (h : ρ ∈ (bd (R := R) q (Finsupp.single σ 1)).support) : σ 0 ≤ ρ 0 := by
  classical
  rw [bd_single] at h
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum h)
  have h' := Finsupp.support_single_subset (Finsupp.support_smul hk)
  rw [Finset.mem_singleton] at h'
  rw [h']
  exact first_le_face σ k

/-- A constant system with zero differential, used to import `∂² = 0`. -/
def constSys (M : Type) [AddCommGroup M] [Module R M] : InverseComplex R K where
  obj _ :=
    { X := fun _ => ModuleCat.of R M
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => by simp }
  step _ := 𝟙 _
  step_id _ := rfl
  step_comp _ _ := Category.comp_id _

theorem bd_bd (q : ℕ) (c : Comb R K (q+2)) : bd (R := R) q (bd (q+1) c) = 0 := by
  have key : ∀ σ : Chain K (q+2), bd (R := R) q (bd (q+1) (Finsupp.single σ 1)) = 0 := by
    intro σ
    have h := (constSys (R := R) (K := K) (Comb R K q)).horizontal_sq q 0
      (fun τ => Finsupp.single τ 1)
    have h' := congrFun h σ
    rw [bd_single, map_sum]
    simp only [map_smul, bd_single]
    exact h'
  have := eq_on_support c (bd q ∘ₗ bd (q+1)) 0 (fun σ _ => key σ)
  simpa using this

/-- Append an upper bound of the last vertex. -/
def snocChain {q : ℕ} (τ : Chain K q) (k : K) (h : τ (Fin.last q) ≤ k) : Chain K (q+1) :=
  ⟨Fin.snoc (α := fun _ => K) τ k, by
    intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_rfl
      | cast a =>
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact (τ.mono (Fin.le_last a)).trans h
    | cast b =>
      induction a using Fin.lastCases with
      | last =>
        have h1 : (Fin.last (q+1)).val ≤ (Fin.castSucc b).val := hab
        rw [Fin.val_last, Fin.coe_castSucc] at h1
        exact absurd b.isLt (by omega)
      | cast a =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact τ.mono (Fin.castSucc_le_castSucc_iff.mp hab)⟩

theorem snocChain_zero {q : ℕ} (τ : Chain K q) (k : K) (h : τ (Fin.last q) ≤ k) :
    snocChain τ k h 0 = τ 0 := by
  show Fin.snoc (α := fun _ => K) τ k (Fin.castSucc 0) = τ 0
  rw [Fin.snoc_castSucc]

theorem face_snoc_last {q : ℕ} (τ : Chain K q) (k : K) (h : τ (Fin.last q) ≤ k) :
    faceChain (snocChain τ k h) (Fin.last (q+1)) = τ := by
  refine DFunLike.ext _ _ fun j => ?_
  show Fin.snoc (α := fun _ => K) τ k ((Fin.last (q+1)).succAbove j) = τ j
  rw [Fin.succAbove_last, Fin.snoc_castSucc]

theorem face_snoc_castSucc {q : ℕ} (τ : Chain K (q+1)) (k : K) (h : τ (Fin.last (q+1)) ≤ k)
    (i : Fin (q+2)) (h' : faceChain τ i (Fin.last q) ≤ k) :
    faceChain (snocChain τ k h) (Fin.castSucc i) = snocChain (faceChain τ i) k h' := by
  refine DFunLike.ext _ _ fun j => ?_
  show Fin.snoc (α := fun _ => K) τ k ((Fin.castSucc i).succAbove j) =
    Fin.snoc (α := fun _ => K) (faceChain τ i) k j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i).ne, Fin.snoc_last, Fin.snoc_last]
  | cast j =>
    rw [Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

theorem face_last_le {q : ℕ} (τ : Chain K (q+1)) (i : Fin (q+2)) :
    faceChain τ i (Fin.last q) ≤ τ (Fin.last (q+1)) :=
  τ.mono (Fin.le_last _)

/-- The cone operator with apex `k`. -/
def cone (k : K) (q : ℕ) : Comb R K q →ₗ[R] Comb R K (q+1) := by
  classical
  exact Finsupp.linearCombination R (fun τ : Chain K q =>
    if h : τ (Fin.last q) ≤ k then Finsupp.single (snocChain τ k h) 1 else 0)

theorem cone_single (k : K) (q : ℕ) (τ : Chain K q) (h : τ (Fin.last q) ≤ k) :
    cone (R := R) k q (Finsupp.single τ 1) = Finsupp.single (snocChain τ k h) 1 := by
  classical
  unfold cone
  rw [Finsupp.linearCombination_single, one_smul, dif_pos h]

/-- The constant zero-chain at `k`. -/
def pt (k : K) : Chain K 0 := ⟨fun _ => k, monotone_const⟩

theorem bd_cone_zero_single (k : K) (τ : Chain K 0) (h : τ (Fin.last 0) ≤ k) :
    bd (R := R) 0 (cone k 0 (Finsupp.single τ 1)) =
      Finsupp.single (pt k) 1 - Finsupp.single τ 1 := by
  rw [cone_single k 0 τ h, bd_single, Fin.sum_univ_two]
  have h1 : faceChain (snocChain τ k h) 1 = τ := face_snoc_last τ k h
  have h0 : faceChain (snocChain τ k h) 0 = pt k := by
    refine DFunLike.ext _ _ fun j => ?_
    show Fin.snoc (α := fun _ => K) τ k ((0 : Fin 2).succAbove j) = k
    have : (0 : Fin 2).succAbove j = Fin.last 1 := by
      have hj : j = (0 : Fin 1) := Fin.eq_zero j
      rw [hj]
      rfl
    rw [this, Fin.snoc_last]
  rw [h0, h1]
  simp [sub_eq_add_neg]

theorem bd_cone_succ_single (k : K) (q : ℕ) (τ : Chain K (q+1)) (h : τ (Fin.last (q+1)) ≤ k) :
    bd (R := R) (q+1) (cone k (q+1) (Finsupp.single τ 1)) =
      cone k q (bd q (Finsupp.single τ 1)) + (-1 : R)^(q+2) • Finsupp.single τ 1 := by
  rw [cone_single k (q+1) τ h, bd_single, Fin.sum_univ_castSucc, bd_single, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h' : faceChain τ i (Fin.last q) ≤ k := (face_last_le τ i).trans h
    rw [face_snoc_castSucc τ k h i h', map_smul, cone_single k q _ h', Fin.coe_castSucc]
  · rw [face_snoc_last, Fin.val_last]

theorem exists_bound (hK : DirectedIndices K) (s : Finset K) : ∃ k, ∀ a ∈ s, a ≤ k := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨k⟩ := hK.1
    exact ⟨k, fun a ha => absurd ha (Finset.not_mem_empty a)⟩
  | @insert b s _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, h1, h2⟩ := hK.2 b k
    refine ⟨l, fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h1
    · exact (hk a ha).trans h2

theorem exists_apex (hK : DirectedIndices K) {q : ℕ} (z : Comb R K q) :
    ∃ k, ∀ τ ∈ z.support, τ (Fin.last q) ≤ k := by
  classical
  obtain ⟨k, hk⟩ := exists_bound hK (z.support.image fun τ => τ (Fin.last q))
  exact ⟨k, fun τ hτ => hk _ (Finset.mem_image_of_mem _ hτ)⟩

theorem support_cone (k : K) (q : ℕ) (z : Comb R K q) (ρ : Chain K (q+1))
    (hρ : ρ ∈ (cone k q z).support) : ∃ τ ∈ z.support, ρ 0 = τ 0 := by
  classical
  unfold cone at hρ
  obtain ⟨τ, hτ, h⟩ := support_lin _ _ _ hρ
  refine ⟨τ, hτ, ?_⟩
  by_cases hc : τ (Fin.last q) ≤ k
  · rw [dif_pos hc] at h
    have h' := Finsupp.support_single_subset h
    rw [Finset.mem_singleton] at h'
    rw [h', snocChain_zero]
  · rw [dif_neg hc] at h
    simp at h

/-- `w` is a filling of `z` which does not move first vertices. -/
def IsFill {q : ℕ} (z : Comb R K q) (w : Comb R K (q+1)) : Prop :=
  bd q w = z ∧ ∀ ρ ∈ w.support, ∃ τ ∈ z.support, ρ 0 = τ 0

theorem fill_zero (hK : DirectedIndices K) (z : Comb R K 0) (hz : aug z = 0) :
    ∃ w, IsFill z w := by
  obtain ⟨k, hk⟩ := exists_apex hK z
  refine ⟨-(cone k 0 z), ?_, fun ρ hρ => ?_⟩
  · have h := eq_on_support z (bd 0 ∘ₗ cone k 0)
      ((aug : Comb R K 0 →ₗ[R] R).smulRight (Finsupp.single (pt k) (1 : R)) - LinearMap.id)
      (fun τ hτ => by
        rw [LinearMap.comp_apply, bd_cone_zero_single k τ (hk τ hτ), LinearMap.sub_apply,
          LinearMap.smulRight_apply, aug_single, one_smul, LinearMap.id_apply])
    rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smulRight_apply, hz, zero_smul,
      LinearMap.id_apply, zero_sub] at h
    rw [map_neg, h, neg_neg]
  · rw [Finsupp.support_neg] at hρ
    exact support_cone k 0 z ρ hρ

theorem fill_succ (hK : DirectedIndices K) {q : ℕ} (z : Comb R K (q+1)) (hz : bd q z = 0) :
    ∃ w, IsFill z w := by
  obtain ⟨k, hk⟩ := exists_apex hK z
  refine ⟨(-1 : R)^(q+2) • cone k (q+1) z, ?_, fun ρ hρ => ?_⟩
  · have h := eq_on_support z (bd (q+1) ∘ₗ cone k (q+1))
      (cone k q ∘ₗ bd q + (-1 : R)^(q+2) • LinearMap.id)
      (fun τ hτ => by
        rw [LinearMap.comp_apply, bd_cone_succ_single k q τ (hk τ hτ), LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply])
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, zero_add,
      LinearMap.smul_apply, LinearMap.id_apply] at h
    rw [map_smul, h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  · exact support_cone k (q+1) z ρ (Finsupp.support_smul hρ)

/-- A chosen filling (zero when there is none). -/
def pick {q : ℕ} (z : Comb R K q) : Comb R K (q+1) := by
  classical
  exact if h : ∃ w, IsFill z w then h.choose else 0

theorem pick_spec {q : ℕ} (z : Comb R K q) (h : ∃ w, IsFill z w) : IsFill z (pick z) := by
  classical
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec

/-! ## The comparison chain map `C(I) → C(J)` -/

variable (u : J →o I) (hu : CofinalIndices u)

/-- The value of the comparison on a chain of `I`. -/
def phi : (q : ℕ) → Chain I q → Comb R J q
  | 0, σ => Finsupp.single (pt (hu (σ 0)).choose) 1
  | q+1, σ => pick (Finsupp.linearCombination R (phi q) (bd q (Finsupp.single σ 1)))

/-- The linear extension of `phi`. -/
def Phi (q : ℕ) : Comb R I q →ₗ[R] Comb R J q :=
  Finsupp.linearCombination R (phi (R := R) u hu q)

theorem Phi_single (q : ℕ) (σ : Chain I q) :
    Phi (R := R) u hu q (Finsupp.single σ 1) = phi u hu q σ := by
  rw [Phi, Finsupp.linearCombination_single, one_smul]

theorem aug_Phi (c : Comb R I 0) : aug (Phi u hu 0 c) = aug c := by
  have h := eq_on_support c (aug ∘ₗ Phi u hu 0) aug (fun σ _ => by
    rw [LinearMap.comp_apply, Phi_single]
    simp only [phi]
    rw [aug_single, aug_single])
  exact h

theorem phi_zero_support (σ : Chain I 0) (τ : Chain J 0)
    (h : τ ∈ (phi (R := R) u hu 0 σ).support) : σ 0 ≤ u (τ 0) := by
  simp only [phi] at h
  have h' := Finsupp.support_single_subset h
  rw [Finset.mem_singleton] at h'
  rw [h']
  exact (hu (σ 0)).choose_spec

theorem Phi_bd_support {q : ℕ} (hq : ∀ σ : Chain I q, ∀ τ ∈ (phi (R := R) u hu q σ).support,
    σ 0 ≤ u (τ 0)) (σ : Chain I (q+1)) (τ : Chain J q)
    (h : τ ∈ (Phi u hu q (bd q (Finsupp.single σ (1 : R)))).support) : σ 0 ≤ u (τ 0) := by
  obtain ⟨ρ, hρ, hτ⟩ := support_lin _ _ _ h
  exact (support_bd_single q σ ρ hρ).trans (hq ρ τ hτ)

theorem phi_spec (hJ : DirectedIndices J) (q : ℕ) :
    (∀ σ : Chain I q, ∀ τ ∈ (phi (R := R) u hu q σ).support, σ 0 ≤ u (τ 0)) ∧
    (∀ σ : Chain I (q+1), bd q (phi (R := R) u hu (q+1) σ) =
        Phi u hu q (bd q (Finsupp.single σ 1)) ∧
      ∀ τ ∈ (phi (R := R) u hu (q+1) σ).support, σ 0 ≤ u (τ 0)) := by
  have step : ∀ q : ℕ, (∀ σ : Chain I q, ∀ τ ∈ (phi (R := R) u hu q σ).support, σ 0 ≤ u (τ 0)) →
      ∀ σ : Chain I (q+1),
        (∃ w, IsFill (Phi u hu q (bd q (Finsupp.single σ (1 : R)))) w) →
        bd q (phi (R := R) u hu (q+1) σ) = Phi u hu q (bd q (Finsupp.single σ 1)) ∧
        ∀ τ ∈ (phi (R := R) u hu (q+1) σ).support, σ 0 ≤ u (τ 0) := by
    intro q hq σ hex
    have hdef : phi (R := R) u hu (q+1) σ =
        pick (Phi u hu q (bd q (Finsupp.single σ 1))) := rfl
    have hsp := pick_spec _ hex
    rw [hdef]
    refine ⟨hsp.1, fun τ hτ => ?_⟩
    obtain ⟨ρ, hρ, e⟩ := hsp.2 τ hτ
    rw [e]
    exact Phi_bd_support u hu hq σ ρ hρ
  induction q with
  | zero =>
    refine ⟨phi_zero_support u hu, fun σ => step 0 (phi_zero_support u hu) σ ?_⟩
    refine fill_zero hJ _ ?_
    rw [aug_Phi, aug_bd_single]
  | succ q ih =>
    have h1 : ∀ σ : Chain I (q+1), ∀ τ ∈ (phi (R := R) u hu (q+1) σ).support, σ 0 ≤ u (τ 0) :=
      fun σ => (ih.2 σ).2
    refine ⟨h1, fun σ => step (q+1) h1 σ ?_⟩
    refine fill_succ hJ _ ?_
    have hcm : ∀ c : Comb R I (q+1), bd q (Phi u hu (q+1) c) = Phi u hu q (bd q c) := by
      intro c
      exact eq_on_support c (bd q ∘ₗ Phi u hu (q+1)) (Phi u hu q ∘ₗ bd q) (fun ρ _ => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Phi_single]
        exact (ih.2 ρ).1)
    rw [hcm, bd_bd, map_zero]

theorem bd_Phi (hJ : DirectedIndices J) (q : ℕ) (c : Comb R I (q+1)) :
    bd q (Phi u hu (q+1) c) = Phi u hu q (bd q c) :=
  eq_on_support c (bd q ∘ₗ Phi u hu (q+1)) (Phi u hu q ∘ₗ bd q) (fun ρ _ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Phi_single]
    exact ((phi_spec u hu hJ q).2 ρ).1)

/-- Push chains forward along a monotone map. -/
def push (q : ℕ) : Comb R J q →ₗ[R] Comb R I q :=
  Finsupp.lmapDomain R R (fun τ : Chain J q => u.comp τ)

theorem push_single (q : ℕ) (τ : Chain J q) (r : R) :
    push u q (Finsupp.single τ r) = Finsupp.single (u.comp τ) r := by
  simp only [push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem support_push (q : ℕ) (c : Comb R J q) (ρ : Chain I q)
    (h : ρ ∈ (push u q c).support) : ∃ τ ∈ c.support, ρ = u.comp τ := by
  classical
  simp only [push, Finsupp.lmapDomain_apply] at h
  obtain ⟨τ, hτ, e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  exact ⟨τ, hτ, e.symm⟩

theorem bd_push (q : ℕ) (c : Comb R J (q+1)) : bd q (push u (q+1) c) = push u q (bd q c) :=
  eq_on_support c (bd q ∘ₗ push u (q+1)) (push u q ∘ₗ bd q) (fun τ _ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_single, bd_single, bd_single, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, push_single]
    rfl)

theorem aug_push (c : Comb R J 0) : aug (push u 0 c) = aug c :=
  eq_on_support c (aug ∘ₗ push u 0) aug (fun τ _ => by
    rw [LinearMap.comp_apply, push_single, aug_single, aug_single])

/-! ## Homotopies from a chain endomorphism to the identity -/

/-- A chain endomorphism of the weak chains of `K`, compatible with a weight `w : K →o I`. -/
structure Endo (R : Type) [CommRing R] (w : K →o I) where
  map : (q : ℕ) → Comb R K q →ₗ[R] Comb R K q
  map_bd : ∀ (q : ℕ) (c : Comb R K (q+1)), bd q (map (q+1) c) = map q (bd q c)
  map_aug : ∀ c : Comb R K 0, aug (map 0 c) = aug c
  map_supp : ∀ (q : ℕ) (σ : Chain K q), ∀ ρ ∈ (map q (Finsupp.single σ 1)).support,
    w (σ 0) ≤ w (ρ 0)

variable {w : K →o I} (A : Endo (K := K) R w)

/-- The chain homotopy from `A` to the identity. -/
def psi : (q : ℕ) → Chain K q → Comb R K (q+1)
  | 0, σ => pick (A.map 0 (Finsupp.single σ 1) - Finsupp.single σ 1)
  | q+1, σ => pick (A.map (q+1) (Finsupp.single σ 1) - Finsupp.single σ 1 -
      Finsupp.linearCombination R (psi q) (bd q (Finsupp.single σ 1)))

/-- The linear extension of `psi`. -/
def Psi (q : ℕ) : Comb R K q →ₗ[R] Comb R K (q+1) :=
  Finsupp.linearCombination R (psi A q)

theorem Psi_single (q : ℕ) (σ : Chain K q) :
    Psi A q (Finsupp.single σ 1) = psi A q σ := by
  rw [Psi, Finsupp.linearCombination_single, one_smul]

/-- The support condition on `psi` in degree `q`. -/
def PsiSupp (q : ℕ) : Prop := ∀ σ : Chain K q, ∀ ρ ∈ (psi A q σ).support, w (σ 0) ≤ w (ρ 0)

theorem psi_zero_spec (hK : DirectedIndices K) :
    PsiSupp A 0 ∧ ∀ c : Comb R K 0, bd 0 (Psi A 0 c) = A.map 0 c - c := by
  classical
  have key : ∀ σ : Chain K 0,
      IsFill (A.map 0 (Finsupp.single σ 1) - Finsupp.single σ 1) (psi A 0 σ) := by
    intro σ
    refine pick_spec _ (fill_zero hK _ ?_)
    rw [map_sub, A.map_aug, sub_self]
  refine ⟨fun σ ρ hρ => ?_, fun c => ?_⟩
  · obtain ⟨τ, hτ, e⟩ := (key σ).2 ρ hρ
    rw [e]
    rcases Finset.mem_union.mp (Finsupp.support_sub hτ) with h | h
    · exact A.map_supp 0 σ τ h
    · have h' := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at h'
      rw [h']
  · exact eq_on_support c (bd 0 ∘ₗ Psi A 0) (A.map 0 - LinearMap.id) (fun σ _ => by
      rw [LinearMap.comp_apply, Psi_single, (key σ).1, LinearMap.sub_apply, LinearMap.id_apply])

theorem psi_succ_spec (hK : DirectedIndices K) (q : ℕ) (hq : PsiSupp A q)
    (hz : ∀ σ : Chain K (q+1), bd q (A.map (q+1) (Finsupp.single σ 1) - Finsupp.single σ 1 -
      Psi A q (bd q (Finsupp.single σ 1))) = 0) :
    PsiSupp A (q+1) ∧ ∀ c : Comb R K (q+1),
      bd (q+1) (Psi A (q+1) c) = A.map (q+1) c - c - Psi A q (bd q c) := by
  classical
  have key : ∀ σ : Chain K (q+1),
      IsFill (A.map (q+1) (Finsupp.single σ 1) - Finsupp.single σ 1 -
        Psi A q (bd q (Finsupp.single σ 1))) (psi A (q+1) σ) := by
    intro σ
    have hdef : psi A (q+1) σ = pick (A.map (q+1) (Finsupp.single σ 1) - Finsupp.single σ 1 -
        Psi A q (bd q (Finsupp.single σ 1))) := rfl
    rw [hdef]
    exact pick_spec _ (fill_succ hK _ (hz σ))
  refine ⟨fun σ ρ hρ => ?_, fun c => ?_⟩
  · obtain ⟨τ, hτ, e⟩ := (key σ).2 ρ hρ
    rw [e]
    rcases Finset.mem_union.mp (Finsupp.support_sub hτ) with h | h
    · rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
      · exact A.map_supp (q+1) σ τ h
      · have h' := Finsupp.support_single_subset h
        rw [Finset.mem_singleton] at h'
        rw [h']
    · obtain ⟨ρ', hρ', hτ'⟩ := support_lin _ _ _ h
      exact (w.mono (support_bd_single q σ ρ' hρ')).trans (hq ρ' τ hτ')
  · exact eq_on_support c (bd (q+1) ∘ₗ Psi A (q+1))
      (A.map (q+1) - LinearMap.id - Psi A q ∘ₗ bd q) (fun σ _ => by
      rw [LinearMap.comp_apply, Psi_single, (key σ).1, LinearMap.sub_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply])

theorem psi_spec (hK : DirectedIndices K) (q : ℕ) :
    (PsiSupp A q ∧ PsiSupp A (q+1)) ∧ ∀ c : Comb R K (q+1),
      bd (q+1) (Psi A (q+1) c) = A.map (q+1) c - c - Psi A q (bd q c) := by
  induction q with
  | zero =>
    have h0 := psi_zero_spec A hK
    have h1 := psi_succ_spec A hK 0 h0.1 (fun σ => by
      rw [map_sub, map_sub, A.map_bd, h0.2, sub_self])
    exact ⟨⟨h0.1, h1.1⟩, h1.2⟩
  | succ q ih =>
    have h1 := psi_succ_spec A hK (q+1) ih.1.2 (fun σ => by
      rw [map_sub, map_sub, A.map_bd, ih.2, bd_bd, map_zero, sub_zero, sub_self])
    exact ⟨⟨ih.1.2, h1.1⟩, h1.2⟩

theorem psi_supp (hK : DirectedIndices K) (q : ℕ) : PsiSupp A q := (psi_spec A hK q).1.1

/-- The two round trips. -/
def endoI (hJ : DirectedIndices J) : Endo (K := I) R (OrderHom.id : I →o I) where
  map q := push u q ∘ₗ Phi u hu q
  map_bd q c := by rw [LinearMap.comp_apply, bd_push, bd_Phi u hu hJ, LinearMap.comp_apply]
  map_aug c := by rw [LinearMap.comp_apply, aug_push, aug_Phi]
  map_supp q σ ρ h := by
    rw [LinearMap.comp_apply, Phi_single] at h
    obtain ⟨τ, hτ, e⟩ := support_push u q _ ρ h
    rw [e]
    exact (phi_spec u hu hJ q).1 σ τ hτ

def endoJ (hJ : DirectedIndices J) : Endo (K := J) R u where
  map q := Phi u hu q ∘ₗ push u q
  map_bd q c := by rw [LinearMap.comp_apply, bd_Phi u hu hJ, bd_push, LinearMap.comp_apply]
  map_aug c := by rw [LinearMap.comp_apply, aug_Phi, aug_push]
  map_supp q σ ρ h := by
    rw [LinearMap.comp_apply, push_single, Phi_single] at h
    exact (phi_spec u hu hJ q).1 (u.comp σ) ρ h

end ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality

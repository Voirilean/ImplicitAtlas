import ImplicitAtlas.Impl.Full.HA.SmallChains.Main

/-! # Supported chains, affine singular simplices and the cone operator

Singular chains of a real normed space `E`; a subspace `Y ⊆ E` is described by the
submodule of chains all of whose simplices have image in `Y`.  On a set which is
star-shaped about `p` the cone operator with apex `p` contracts the chain complex.
-/
open CategoryTheory TopCat AlgebraicTopology
open scoped NNReal
noncomputable section
namespace ImplicitAtlas.Full.HA.PointHomology

open ImplicitAtlas.Full.HA.SmallChains

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Chains supported in a subset -/

/-- Chains all of whose simplices have image in `Y`. -/
def InSet (Y : Set E) (q : ℕ) : Submodule R (singularChain R E q) :=
  (Finsupp.supported R R {σ : C(Pt q, E) | Set.range σ ⊆ Y} :
    Submodule R (C(Pt q, E) →₀ R))

/-- Chains all of whose simplices lie in `A` or lie in `B`. -/
def Small (A B : Set E) (q : ℕ) : Submodule R (singularChain R E q) :=
  (Finsupp.supported R R {σ : C(Pt q, E) | Set.range σ ⊆ A ∨ Set.range σ ⊆ B} :
    Submodule R (C(Pt q, E) →₀ R))

theorem single_mem {Y : Set E} {q : ℕ} (σ : C(Pt q, E)) (h : Set.range σ ⊆ Y) (a : R) :
    single R σ a ∈ InSet R Y q :=
  Finsupp.single_mem_supported R a (s := {σ : C(Pt q, E) | Set.range σ ⊆ Y}) h

theorem mem_InSet {Y : Set E} {q : ℕ} (c : singularChain R E q) :
    c ∈ InSet R Y q ↔
      ∀ σ ∈ (show C(Pt q, E) →₀ R from c).support, Set.range σ ⊆ Y := Iff.rfl

theorem InSet_inter {A B : Set E} {q : ℕ} {c : singularChain R E q} (hA : c ∈ InSet R A q)
    (hB : c ∈ InSet R B q) : c ∈ InSet R (A ∩ B) q := by
  rw [mem_InSet] at hA hB ⊢
  exact fun σ hσ => Set.subset_inter (hA σ hσ) (hB σ hσ)

theorem InSet_mono {Y Z : Set E} (h : Y ⊆ Z) {q : ℕ} {c : singularChain R E q}
    (hc : c ∈ InSet R Y q) : c ∈ InSet R Z q := by
  rw [mem_InSet] at hc ⊢
  exact fun σ hσ => (hc σ hσ).trans h

theorem InSet_le {Y : Set E} {q : ℕ} {N : Submodule R (singularChain R E q)}
    (h : ∀ σ : C(Pt q, E), Set.range σ ⊆ Y → single R σ 1 ∈ N) : InSet R Y q ≤ N := by
  have : (Finsupp.supported R R {σ : C(Pt q, E) | Set.range σ ⊆ Y} :
      Submodule R (C(Pt q, E) →₀ R)) ≤ (N : Submodule R (C(Pt q, E) →₀ R)) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro x ⟨σ, hσ, rfl⟩
    exact h σ hσ
  exact this

theorem split_small {A B : Set E} {q : ℕ} {c : singularChain R E q} (hc : c ∈ Small R A B q) :
    ∃ a ∈ InSet R A q, ∃ b ∈ InSet R B q, a + b = c := by
  have h : Small R A B q = InSet R A q ⊔ InSet R B q :=
    Finsupp.supported_union (M := R) (R := R)
      {σ : C(Pt q, E) | Set.range σ ⊆ A} {σ : C(Pt q, E) | Set.range σ ⊆ B}
  rw [h] at hc
  exact Submodule.mem_sup.mp hc

theorem mem_Small_left {A B : Set E} {q : ℕ} {c : singularChain R E q} (hc : c ∈ InSet R A q) :
    c ∈ Small R A B q :=
  Finsupp.supported_mono (M := R) (R := R) (fun _ h => Or.inl h) hc

theorem mem_Small_right {A B : Set E} {q : ℕ} {c : singularChain R E q} (hc : c ∈ InSet R B q) :
    c ∈ Small R A B q :=
  Finsupp.supported_mono (M := R) (R := R) (fun _ h => Or.inr h) hc

theorem bd_mem {Y : Set E} {q : ℕ} {c : singularChain R E (q+1)} (hc : c ∈ InSet R Y (q+1)) :
    bd R q c ∈ InSet R Y q := by
  refine InSet_le R (N := (InSet R Y q).comap (bd R q)) (fun σ hσ => ?_) hc
  rw [Submodule.mem_comap, bd_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem R _ ?_ 1)
  exact (Set.range_comp_subset_range (coface q i) σ).trans hσ

/-! ## Augmentation -/

def aug : singularChain R E 0 →ₗ[R] R :=
  (Finsupp.linearCombination R (fun _ : C(Pt 0, E) => (1 : R)) : (C(Pt 0, E) →₀ R) →ₗ[R] R)

theorem aug_single (σ : C(Pt 0, E)) (a : R) : aug R (single R σ a) = a := by
  show Finsupp.linearCombination R (fun _ : C(Pt 0, E) => (1 : R)) (Finsupp.single σ a) = a
  rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem aug_bd (c : singularChain R E 1) : aug R (bd R 0 c) = 0 := by
  refine chain_induction R 1 (P := fun c => aug R (bd R 0 c) = 0) ?_ ?_ ?_ c
  · simp only [map_zero]
  · intro x y hx hy; simp only [map_add, hx, hy, add_zero]
  · intro σ a
    rw [bd_single', Fin.sum_univ_two]
    simp only [map_add, map_smul, aug_single, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      smul_eq_mul, mul_one, one_mul, neg_one_mul, add_neg_cancel]

/-! ## Affine singular simplices -/

/-- The affine singular simplex with the given vertices. -/
def affE {q : ℕ} (p : Fin (q+1) → E) : C(Pt q, E) where
  toFun u := ∑ j : Fin (q+1), ((u.val j : ℝ≥0) : ℝ) • p j
  continuous_toFun := by
    refine continuous_finset_sum _ fun j _ => Continuous.smul ?_ continuous_const
    exact NNReal.continuous_coe.comp ((continuous_apply j).comp continuous_subtype_val)

theorem affE_apply {q : ℕ} (p : Fin (q+1) → E) (u : Pt q) :
    affE p u = ∑ j : Fin (q+1), ((u.val j : ℝ≥0) : ℝ) • p j := rfl

theorem affE_comp_coface {q : ℕ} (p : Fin (q+2) → E) (i : Fin (q+2)) :
    (affE p).comp (coface q i) = affE (fun j => p (i.succAbove j)) := by
  refine ContinuousMap.ext fun u => ?_
  show affE p (coface q i u) = affE (fun j => p (i.succAbove j)) u
  simp only [affE_apply, coface_val, NNReal.coe_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (i.succAbove l)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem affE_range_subset {q : ℕ} (p : Fin (q+1) → E) {C : Set E} (hC : Convex ℝ C)
    (hp : ∀ j, p j ∈ C) : Set.range (affE p) ⊆ C := by
  rintro x ⟨u, rfl⟩
  rw [affE_apply]
  refine hC.sum_mem (fun j _ => NNReal.coe_nonneg _) ?_ (fun j _ => hp j)
  rw [← NNReal.coe_sum]
  have h : ∑ j : Fin (q+1), u.val j = 1 := u.property
  rw [h, NNReal.coe_one]

theorem affE_zero (p : Fin 1 → E) : affE p = ContinuousMap.const (Pt 0) (p 0) := by
  refine ContinuousMap.ext fun u => ?_
  have h : ∑ j : Fin 1, u.val j = 1 := u.property
  rw [Fin.sum_univ_one] at h
  rw [affE_apply, Fin.sum_univ_one, h, NNReal.coe_one, one_smul, ContinuousMap.const_apply]

/-! ## The cone operator -/

private theorem compactPt (q : ℕ) : CompactSpace (Pt q) := by
  have key : CompactSpace {u : Fin (q+1) → ℝ≥0 // ∑ i, u i = 1} := by
    apply isCompact_iff_compactSpace.mp
    refine (isCompact_Icc (a := (0 : Fin (q+1) → ℝ≥0)) (b := 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro u hu
    change ∑ i, u i = 1 at hu
    refine ⟨fun i => zero_le _, fun i => ?_⟩
    change u i ≤ 1
    exact (Finset.single_le_sum (f := u) (fun j _ => zero_le _) (Finset.mem_univ i)).trans_eq hu
  exact key

/-- The join coordinates `(s, u) ↦ (s, (1 - s) u)`. -/
def joinPt (q : ℕ) (x : Set.Icc (0 : ℝ≥0) 1 × Pt q) : Pt (q+1) :=
  ⟨(Fin.cons x.1.1 (fun i => (1 - x.1.1) * x.2.val i) : Fin (q+2) → ℝ≥0), by
    change ∑ i : Fin (q+2),
      (Fin.cons x.1.1 (fun i => (1 - x.1.1) * x.2.val i) : Fin (q+2) → ℝ≥0) i = 1
    have h : ∑ j : Fin (q+1), x.2.val j = 1 := x.2.property
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, h, mul_one]
    exact add_tsub_cancel_of_le x.1.2.2⟩

theorem joinPt_zero (q : ℕ) (x : Set.Icc (0 : ℝ≥0) 1 × Pt q) :
    (joinPt q x).val (0 : Fin (q+2)) = x.1.1 := rfl

theorem joinPt_succ (q : ℕ) (x : Set.Icc (0 : ℝ≥0) 1 × Pt q) (i : Fin (q+1)) :
    (joinPt q x).val i.succ = (1 - x.1.1) * x.2.val i := rfl

theorem continuous_joinPt (q : ℕ) : Continuous (joinPt q) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h1 : Continuous fun x : Set.Icc (0 : ℝ≥0) 1 × Pt q => x.1.1 :=
    continuous_subtype_val.comp continuous_fst
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa only [Fin.cons_zero] using h1
  · simp only [Fin.cons_succ]
    exact (continuous_const.sub h1).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

theorem joinPt_surjective (q : ℕ) : Function.Surjective (joinPt q) := by
  intro v
  have hv : v.val (0 : Fin (q+2)) + ∑ i : Fin (q+1), v.val i.succ = 1 := by
    have h : ∑ i : Fin (q+2), v.val i = 1 := v.property
    rwa [Fin.sum_univ_succ] at h
  have hs : v.val (0 : Fin (q+2)) ≤ 1 := hv ▸ le_self_add
  have hsum : ∑ i : Fin (q+1), v.val i.succ = 1 - v.val (0 : Fin (q+2)) :=
    (tsub_eq_of_eq_add_rev hv.symm).symm
  by_cases h1 : v.val (0 : Fin (q+2)) = 1
  · refine ⟨(⟨1, zero_le _, le_rfl⟩, vertexPt 0), Subtype.ext (funext fun (i : Fin (q+2)) => ?_)⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h1.symm
    · show (1 - (1 : ℝ≥0)) * _ = v.val i.succ
      rw [tsub_self, zero_mul]
      rw [h1, tsub_self] at hsum
      exact ((Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)).symm
  · have hne : 1 - v.val (0 : Fin (q+2)) ≠ 0 :=
      (tsub_pos_of_lt (lt_of_le_of_ne hs h1)).ne'
    let u : Pt q := ⟨(fun i : Fin (q+1) => v.val i.succ / (1 - v.val (0 : Fin (q+2)))), by
      change ∑ i : Fin (q+1), v.val i.succ / (1 - v.val (0 : Fin (q+2))) = 1
      rw [← Finset.sum_div, hsum, div_self hne]⟩
    refine ⟨(⟨v.val (0 : Fin (q+2)), zero_le _, hs⟩, u),
      Subtype.ext (funext fun (i : Fin (q+2)) => ?_)⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · show (1 - v.val (0 : Fin (q+2))) * (v.val i.succ / (1 - v.val (0 : Fin (q+2)))) = _
      exact mul_div_cancel₀ _ hne

/-- The formula of the cone in join coordinates. -/
def coneRaw {q : ℕ} (p : E) (σ : C(Pt q, E)) (x : Set.Icc (0 : ℝ≥0) 1 × Pt q) : E :=
  ((x.1.1 : ℝ≥0) : ℝ) • p + (1 - ((x.1.1 : ℝ≥0) : ℝ)) • σ x.2

theorem continuous_coneRaw {q : ℕ} (p : E) (σ : C(Pt q, E)) : Continuous (coneRaw p σ) := by
  have h1 : Continuous fun x : Set.Icc (0 : ℝ≥0) 1 × Pt q => ((x.1.1 : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_fst)
  exact (h1.smul continuous_const).add
    ((continuous_const.sub h1).smul (σ.continuous.comp continuous_snd))

theorem coneRaw_factors {q : ℕ} (p : E) (σ : C(Pt q, E))
    (x y : Set.Icc (0 : ℝ≥0) 1 × Pt q) (h : joinPt q x = joinPt q y) :
    coneRaw p σ x = coneRaw p σ y := by
  have h0 : x.1.1 = y.1.1 := by
    rw [← joinPt_zero q x, ← joinPt_zero q y, h]
  unfold coneRaw
  by_cases h1 : x.1.1 = 1
  · rw [← h0, h1, NNReal.coe_one, sub_self, zero_smul, zero_smul]
  · have hne : 1 - x.1.1 ≠ 0 := (tsub_pos_of_lt (lt_of_le_of_ne x.1.2.2 h1)).ne'
    have hu : x.2 = y.2 := by
      refine Subtype.ext (funext fun (i : Fin (q+1)) => ?_)
      have := congrArg (fun w : Pt (q+1) => w.val i.succ) h
      change (joinPt q x).val i.succ = (joinPt q y).val i.succ at this
      rw [joinPt_succ, joinPt_succ, ← h0] at this
      exact mul_left_cancel₀ hne this
    rw [h0, hu]

/-- The cone on a singular simplex with apex `p`. -/
def coneSimp {q : ℕ} (p : E) (σ : C(Pt q, E)) : C(Pt (q+1), E) where
  toFun v := coneRaw p σ (Function.surjInv (joinPt_surjective q) v)
  continuous_toFun := by
    haveI := compactPt q
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have e : (fun v => coneRaw p σ (Function.surjInv (joinPt_surjective q) v)) ⁻¹' C =
        joinPt q '' (coneRaw p σ ⁻¹' C) := by
      ext v
      constructor
      · intro hv
        exact ⟨_, hv, Function.surjInv_eq (joinPt_surjective q) v⟩
      · rintro ⟨x, hx, rfl⟩
        show coneRaw p σ (Function.surjInv (joinPt_surjective q) (joinPt q x)) ∈ C
        rw [coneRaw_factors p σ _ x (Function.surjInv_eq (joinPt_surjective q) _)]
        exact hx
    rw [e]
    have hT : T2Space (Pt (q+1)) :=
      inferInstanceAs (T2Space {u : Fin (q+1+1) → ℝ≥0 // ∑ i, u i = 1})
    exact ((hC.preimage (continuous_coneRaw p σ)).isCompact.image (continuous_joinPt q)).isClosed

theorem coneSimp_joinPt {q : ℕ} (p : E) (σ : C(Pt q, E)) (x : Set.Icc (0 : ℝ≥0) 1 × Pt q) :
    coneSimp p σ (joinPt q x) = coneRaw p σ x :=
  coneRaw_factors p σ _ x (Function.surjInv_eq (joinPt_surjective q) _)

theorem coneSimp_range {q : ℕ} (p : E) (σ : C(Pt q, E)) {Y : Set E} (hY : StarConvex ℝ p Y)
    (hσ : Set.range σ ⊆ Y) : Set.range (coneSimp p σ) ⊆ Y := by
  rintro y ⟨v, rfl⟩
  obtain ⟨x, rfl⟩ := joinPt_surjective q v
  rw [coneSimp_joinPt]
  have h1 : ((x.1.1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast x.1.2.2
  exact hY (hσ ⟨x.2, rfl⟩) (NNReal.coe_nonneg _) (sub_nonneg.mpr h1) (by ring)

theorem coneSimp_face_zero {q : ℕ} (p : E) (σ : C(Pt q, E)) :
    (coneSimp p σ).comp (coface q 0) = σ := by
  refine ContinuousMap.ext fun u => ?_
  have h : coface q 0 u = joinPt q (⟨0, le_rfl, zero_le _⟩, u) := by
    refine Subtype.ext (funext fun (m : Fin (q+2)) => ?_)
    rw [coface_val]
    refine Fin.cases ?_ (fun m => ?_) m
    · show _ = (0 : ℝ≥0)
      simp [Fin.succ_ne_zero]
    · show _ = (1 - (0 : ℝ≥0)) * u.val m
      simp [Fin.succ_inj]
  show coneSimp p σ (coface q 0 u) = σ u
  rw [h, coneSimp_joinPt]
  simp [coneRaw]

theorem coneSimp_face_succ {q : ℕ} (p : E) (σ : C(Pt (q+1), E)) (i : Fin (q+2)) :
    (coneSimp p σ).comp (coface (q+1) i.succ) = coneSimp p (σ.comp (coface q i)) := by
  refine ContinuousMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := joinPt_surjective q v
  have h : coface (q+1) i.succ (joinPt q x) = joinPt (q+1) (x.1, coface q i x.2) := by
    refine Subtype.ext (funext fun (m : Fin (q+3)) => ?_)
    rw [coface_val]
    refine Fin.cases ?_ (fun m => ?_) m
    · show _ = x.1.1
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.succ_ne_zero, joinPt_zero]
    · show _ = (1 - x.1.1) * (coface q i x.2).val m
      rw [Fin.sum_univ_succ, coface_val]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, (Fin.succ_ne_zero m).symm,
        if_false, zero_add, Fin.succ_inj, joinPt_succ, Finset.mul_sum, mul_ite, mul_zero]
  show coneSimp p σ (coface (q+1) i.succ (joinPt q x)) = coneSimp p (σ.comp (coface q i))
    (joinPt q x)
  rw [h, coneSimp_joinPt, coneSimp_joinPt]
  rfl

theorem coneSimp_face_one (p : E) (σ : C(Pt 0, E)) :
    (coneSimp p σ).comp (coface 0 1) = ContinuousMap.const (Pt 0) p := by
  refine ContinuousMap.ext fun u => ?_
  have hu : u.val (0 : Fin 1) = 1 := by
    have h : ∑ j : Fin 1, u.val j = 1 := u.property
    rwa [Fin.sum_univ_one] at h
  have h : coface 0 1 u = joinPt 0 (⟨1, zero_le _, le_rfl⟩, u) := by
    refine Subtype.ext (funext fun (m : Fin 2) => ?_)
    rw [coface_val, Fin.sum_univ_one]
    have e : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
    rw [e]
    refine Fin.cases ?_ (fun m => ?_) m
    · show _ = (1 : ℝ≥0)
      rw [if_pos rfl, hu]
    · show _ = (1 - (1 : ℝ≥0)) * u.val m
      rw [if_neg (Fin.succ_ne_zero m).symm, tsub_self, zero_mul]
  show coneSimp p σ (coface 0 1 u) = p
  rw [h, coneSimp_joinPt]
  simp [coneRaw]

/-- The cone operator with apex `p`. -/
def cone (p : E) (q : ℕ) : singularChain R E q →ₗ[R] singularChain R E (q+1) :=
  (Finsupp.lmapDomain R R (coneSimp p) : (C(Pt q, E) →₀ R) →ₗ[R] (C(Pt (q+1), E) →₀ R))

theorem cone_single (p : E) {q : ℕ} (σ : C(Pt q, E)) (a : R) :
    cone R p q (single R σ a) = single R (coneSimp p σ) a := by
  show Finsupp.lmapDomain R R (coneSimp p) (Finsupp.single σ a) = Finsupp.single _ a
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem cone_mem {p : E} {Y : Set E} (hY : StarConvex ℝ p Y) {q : ℕ} {c : singularChain R E q}
    (hc : c ∈ InSet R Y q) : cone R p q c ∈ InSet R Y (q+1) := by
  refine InSet_le R (N := (InSet R Y (q+1)).comap (cone R p q)) (fun σ hσ => ?_) hc
  rw [Submodule.mem_comap, cone_single]
  exact single_mem R _ (coneSimp_range p σ hY hσ) 1

theorem bd_cone (p : E) (q : ℕ) (c : singularChain R E (q+1)) :
    bd R (q+1) (cone R p (q+1) c) = c - cone R p q (bd R q c) := by
  refine chain_induction R (q+1)
    (P := fun c => bd R (q+1) (cone R p (q+1) c) = c - cone R p q (bd R q c)) ?_ ?_ ?_ c
  · simp only [map_zero, sub_zero]
  · intro x y hx hy; simp only [map_add, hx, hy]; abel
  · intro σ a
    rw [cone_single, bd_single', bd_single', map_sum, Fin.sum_univ_succ]
    simp only [coneSimp_face_zero, coneSimp_face_succ, map_smul, cone_single, Fin.val_zero,
      pow_zero, one_mul, Fin.val_succ]
    rw [← single_eq_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_smul, pow_succ]
    congr 1
    ring

theorem bd_cone_zero (p : E) (c : singularChain R E 0) :
    bd R 0 (cone R p 0 c) = c - aug R c • single R (ContinuousMap.const (Pt 0) p) 1 := by
  refine chain_induction R 0
    (P := fun c => bd R 0 (cone R p 0 c) =
      c - aug R c • single R (ContinuousMap.const (Pt 0) p) 1) ?_ ?_ ?_ c
  · simp only [map_zero, zero_smul, sub_zero]
  · intro x y hx hy; simp only [map_add, hx, hy, add_smul]; abel
  · intro σ a
    rw [cone_single, bd_single', Fin.sum_univ_two, aug_single]
    simp only [coneSimp_face_zero, coneSimp_face_one, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, one_mul, neg_one_mul, neg_smul]
    rw [← single_eq_smul, sub_eq_add_neg]

/-- A positive-degree cycle of a star-shaped set bounds inside it. -/
theorem acyclic_succ {p : E} {Y : Set E} (hY : StarConvex ℝ p Y) {q : ℕ}
    {c : singularChain R E (q+1)} (hc : c ∈ InSet R Y (q+1)) (h : bd R q c = 0) :
    ∃ t ∈ InSet R Y (q+2), bd R (q+1) t = c :=
  ⟨cone R p (q+1) c, cone_mem R hY hc, by rw [bd_cone, h, map_zero, sub_zero]⟩

/-- A `0`-chain of a star-shaped set with vanishing augmentation bounds inside it. -/
theorem acyclic_zero {p : E} {Y : Set E} (hY : StarConvex ℝ p Y) {c : singularChain R E 0}
    (hc : c ∈ InSet R Y 0) (h : aug R c = 0) : ∃ t ∈ InSet R Y 1, bd R 0 t = c :=
  ⟨cone R p 0 c, cone_mem R hY hc, by rw [bd_cone_zero, h, zero_smul, sub_zero]⟩

end ImplicitAtlas.Full.HA.PointHomology
end

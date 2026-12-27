import VirtualFundamentalClass.Impl.Homology.SubdivisionChainMap
import VirtualFundamentalClass.Impl.Homology.SubdivisionChainHomotopy
import VirtualFundamentalClass.Impl.Homology.BarycentricMesh
import VirtualFundamentalClass.Impl.Homology.HomotopicCycleBoundary
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Carrier

/-!
# Singular chains: supports, small chains, filling in small balls
-/

open CategoryTheory TopCat AlgebraicTopology VFC
open scoped NNReal

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW

/-! ### Local contractibility -/

/-- `V ⊆ U` with null-homotopic inclusion. -/
def Nullhom {X : Type} [TopologicalSpace X] (V U : Set X) : Prop :=
  ∃ h : V ⊆ U, ∃ u : U, ContinuousMap.Homotopic
    (⟨Set.inclusion h, continuous_inclusion h⟩ : C(V, U)) (ContinuousMap.const V u)

/-- Weak local contractibility. -/
def LC (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Nullhom V U

theorem Nullhom.mono {X : Type} [TopologicalSpace X] {V V' U U' : Set X} (h : Nullhom V U)
    (hV : V' ⊆ V) (hU : U ⊆ U') : Nullhom V' U' := by
  obtain ⟨hVU, u, hu⟩ := h
  refine ⟨hV.trans (hVU.trans hU), ⟨u.1, hU u.2⟩, ?_⟩
  let i : C(V', V) := ⟨Set.inclusion hV, continuous_inclusion hV⟩
  let j : C(U, U') := ⟨Set.inclusion hU, continuous_inclusion hU⟩
  exact ((ContinuousMap.Homotopic.refl i).hcomp hu).hcomp (ContinuousMap.Homotopic.refl j)

theorem exists_uniform_nullhom (X : Type) [MetricSpace X] [CompactSpace X] (hX : LC X)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ x : X, Nullhom (Metric.ball x δ) (Metric.ball x ε) := by
  have h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Nullhom V (Metric.ball x (ε/2)) := fun x =>
    hX x _ Metric.isOpen_ball (Metric.mem_ball_self (by linarith))
  choose V hVo hxV hVn using h
  obtain ⟨δ, hδ, hb⟩ := lebesgue_number_lemma_of_metric (c := V) isCompact_univ hVo
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hb y (Set.mem_univ y)
  have hy : y ∈ V x := hx (Metric.mem_ball_self hδ)
  have hyx : dist y x < ε/2 := (hVn x).1 hy
  refine (hVn x).mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hx) ?_
  refine Metric.ball_subset_ball' ?_
  rw [dist_comm]
  linarith

/-! ### Chains supported on a family of sets -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Chains built from simplices whose image satisfies `A`. -/
def Sp (A : Set X → Prop) (p : ℕ) : Submodule ℚ ((CQ X).X p) :=
  Submodule.span ℚ {c | ∃ σ : C(DeltaQ p, X), A (Set.range σ) ∧ c = simplexChain σ 1}

theorem mem_Sp {A : Set X → Prop} {p : ℕ} (σ : C(DeltaQ p, X)) (h : A (Set.range σ)) :
    simplexChain σ 1 ∈ Sp A p :=
  Submodule.subset_span ⟨σ, h, rfl⟩

theorem Sp_mono {A B : Set X → Prop} (h : ∀ s, A s → B s) (p : ℕ) : Sp (X := X) A p ≤ Sp B p :=
  Submodule.span_mono fun _ ⟨σ, hσ, e⟩ => ⟨σ, h _ hσ, e⟩

/-- A downward closed family of sets. -/
def Down (A : Set X → Prop) : Prop := ∀ s t, s ⊆ t → A t → A s

theorem down_sub (B : Set X) : Down (fun s : Set X => s ⊆ B) := fun _ _ h h' => h.trans h'

theorem simplexChain_smul {p : ℕ} (σ : C(DeltaQ p, X)) (a : ℚ) :
    (simplexChain σ a : (CQ X).X p) = a • (simplexChain σ 1 : (CQ X).X p) := by
  change Finsupp.single σ a = a • Finsupp.single σ (1 : ℚ)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem chains_induction (p : ℕ) {P : (CQ X).X p → Prop} (W : Submodule ℚ ((CQ X).X p))
    (h : ∀ σ : C(DeltaQ p, X), (simplexChain σ 1 : (CQ X).X p) ∈ W) (hP : ∀ z ∈ W, P z)
    (z : (CQ X).X p) : P z := by
  refine hP z ?_
  refine VFC.BarySubdiv.chain_induction (X := X) p (P := fun z => z ∈ W) W.zero_mem
    (fun x y hx hy => W.add_mem hx hy) (fun σ a => ?_) z
  rw [simplexChain_smul]
  exact W.smul_mem _ (h σ)

theorem onChains_simplex (p : ℕ) (f : C(X,Y)) (σ : C(DeltaQ p, X)) :
    onChains p f (simplexChain σ 1) = simplexChain (f.comp σ) 1 :=
  VFC.BarySubdiv.onChains_single p f σ 1

/-- `onChains` as a linear map. -/
abbrev oc (p : ℕ) (f : C(X,Y)) : (CQ X).X p →ₗ[ℚ] (CQ Y).X p :=
  ((chainsQ.map (X := TopCat.of X) (Y := TopCat.of Y) f).f p).hom

theorem oc_apply (p : ℕ) (f : C(X,Y)) (z : (CQ X).X p) : oc p f z = onChains p f z := rfl

/-- The boundary of singular chains as a linear map. -/
abbrev sd (X : Type) [TopologicalSpace X] (p : ℕ) : (CQ X).X (p+1) →ₗ[ℚ] (CQ X).X p :=
  ((CQ X).d (p+1) p).hom

theorem sd_sd (p : ℕ) (z : (CQ X).X (p+2)) : sd X p (sd X (p+1) z) = 0 :=
  ConcreteCategory.congr_hom ((CQ X).d_comp_d (p+2) (p+1) p) z

theorem sd_onChains (p : ℕ) (f : C(X,Y)) (z : (CQ X).X (p+1)) :
    sd Y p (onChains (p+1) f z) = onChains p f (sd X p z) :=
  (VFC.BarySubdiv.onChains_d f p z).symm

theorem sd_simplex (p : ℕ) (σ : C(DeltaQ (p+1), X)) :
    sd X p (simplexChain σ 1) = ∑ i : Fin (p+2),
      ((-1 : ℚ)^(i : ℕ)) • (simplexChain (σ.comp (VFC.BarySubdiv.cofaceTop p i)) 1 :
        (CQ X).X p) :=
  VFC.BarySubdiv.d_simplex p σ

theorem Sp_d {A : Set X → Prop} (hA : Down A) {p : ℕ} {z : (CQ X).X (p+1)}
    (hz : z ∈ Sp A (p+1)) : sd X p z ∈ Sp A p := by
  have h : Sp A (p+1) ≤ (Sp (X := X) A p).comap (sd X p) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, sd_simplex]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_Sp _ ?_)
    exact hA _ _ (Set.range_comp_subset_range (VFC.BarySubdiv.cofaceTop p i) σ) hσ
  exact h hz

theorem onChains_mem_Sp {A : Set Y → Prop} (hA : Down A) (p : ℕ) (f : C(X,Y))
    (hf : A (Set.range f)) (z : (CQ X).X p) : onChains p f z ∈ Sp A p := by
  refine chains_induction p (P := fun z => onChains p f z ∈ Sp A p)
    ((Sp (X := Y) A p).comap (oc p f)) (fun σ => ?_) (fun z hz => hz) z
  rw [Submodule.mem_comap, oc_apply, onChains_simplex]
  exact mem_Sp _ (hA _ _ (Set.range_comp_subset_range σ f) hf)

theorem onChains_eq_mapDomain (p : ℕ) (f : C(X,Y)) (z : (CQ X).X p) :
    (onChains p f z : C(DeltaQ p, Y) →₀ ℚ) =
      Finsupp.mapDomain (fun σ : C(DeltaQ p, X) => f.comp σ) z := by
  have h : ∀ z : C(DeltaQ p, X) →₀ ℚ, (oc p f z : C(DeltaQ p, Y) →₀ ℚ) =
      Finsupp.mapDomain (fun σ : C(DeltaQ p, X) => f.comp σ) z := by
    intro z
    induction z using Finsupp.induction_linear with
    | h0 => rw [Finsupp.mapDomain_zero]; exact map_zero (oc p f)
    | hadd a b ha hb =>
      rw [Finsupp.mapDomain_add, ← ha, ← hb]
      exact map_add (oc p f) a b
    | hsingle σ a =>
      rw [Finsupp.mapDomain_single]
      exact VFC.BarySubdiv.onChains_single p f σ a
  exact h z

theorem onChains_injective (p : ℕ) (f : C(X,Y)) (hf : Function.Injective f) :
    Function.Injective (onChains p f) := by
  intro a b h
  have h' := congrArg (fun z : (CQ Y).X p => (z : C(DeltaQ p, Y) →₀ ℚ)) h
  simp only [onChains_eq_mapDomain] at h'
  refine Finsupp.mapDomain_injective (M := ℚ) ?_ h'
  intro (σ : C(DeltaQ p, X)) (τ : C(DeltaQ p, X)) e
  exact ContinuousMap.ext fun u => hf (DFunLike.congr_fun e u)

/-- The augmentation of singular zero-chains. -/
def sAug (X : Type) [TopologicalSpace X] : (CQ X).X 0 →ₗ[ℚ] ℚ :=
  show (C(DeltaQ 0, X) →₀ ℚ) →ₗ[ℚ] ℚ from Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem sAug_simplex (σ : C(DeltaQ 0, X)) (a : ℚ) : sAug X (simplexChain σ a) = a := by
  change Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) (Finsupp.single σ a) = a
  rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem sAug_onChains (f : C(X,Y)) (z : (CQ X).X 0) : sAug Y (onChains 0 f z) = sAug X z := by
  refine chains_induction 0 (P := fun z => sAug Y (onChains 0 f z) = sAug X z)
    (LinearMap.eqLocus ((sAug Y).comp (oc 0 f)) (sAug X)) (fun σ => ?_) (fun z hz => hz) z
  change sAug Y (onChains 0 f (simplexChain σ 1)) = sAug X (simplexChain σ 1)
  rw [onChains_simplex, sAug_simplex, sAug_simplex]

theorem sAug_d (z : (CQ X).X 1) : sAug X (sd X 0 z) = 0 := by
  refine chains_induction 1 (P := fun z => sAug X (sd X 0 z) = 0)
    (LinearMap.ker ((sAug X).comp (sd X 0))) (fun σ => ?_) (fun z hz => hz) z
  rw [LinearMap.mem_ker, LinearMap.comp_apply, sd_simplex, map_sum]
  simp only [map_smul, sAug_simplex, smul_eq_mul, mul_one]
  change ∑ i : Fin 2, (-1 : ℚ)^(i : ℕ) = 0
  norm_num [Fin.sum_univ_two]

/-- The augmented complex of singular chains. -/
def singAug (X : Type) [TopologicalSpace X] : Aug where
  C p := (CQ X).X p
  d p := sd X p
  aug := sAug X
  dd p x := sd_sd p x
  ad x := sAug_d x

/-! ### The point, and filling in small balls -/

theorem point_fill (p : ℕ) (z : (CQ PUnit.{1}).X p) (hz : (singAug PUnit.{1}).Red p z) :
    ∃ w : (CQ PUnit.{1}).X (p+1), sd PUnit.{1} p w = z := by
  let τ : ∀ q : ℕ, C(DeltaQ q, PUnit.{1}) := fun q => ContinuousMap.const _ PUnit.unit
  have hτ : ∀ (q : ℕ) (σ : C(DeltaQ q, PUnit.{1})), σ = τ q := fun q σ => by
    ext u
  have hd : ∀ q : ℕ, sd PUnit.{1} q (simplexChain (τ (q+1)) 1) =
      (if Even (q+2) then (0 : ℚ) else 1) • (simplexChain (τ q) 1 : (CQ PUnit.{1}).X q) := by
    intro q
    rw [sd_simplex]
    have e : ∀ i : Fin (q+2), (τ (q+1)).comp (VFC.BarySubdiv.cofaceTop q i) = τ q :=
      fun i => hτ q _
    simp only [e]
    rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℚ)^i), neg_one_geom_sum]
  have hz' : ∀ z : (CQ PUnit.{1}).X p, ∃ c : ℚ, z = c • (simplexChain (τ p) 1 :
      (CQ PUnit.{1}).X p) := by
    intro z
    refine chains_induction p (P := fun z => ∃ c : ℚ, z = c • (simplexChain (τ p) 1 :
      (CQ PUnit.{1}).X p)) (Submodule.span ℚ {(simplexChain (τ p) 1 : (CQ PUnit.{1}).X p)})
      (fun σ => ?_) (fun z hz => ?_) z
    · rw [hτ p σ]
      exact Submodule.mem_span_singleton_self _
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨c, hc.symm⟩
  obtain ⟨c, rfl⟩ := hz' z
  rcases Nat.even_or_odd p with he | ho
  · -- an even degree cycle vanishes
    have hc : c = 0 := by
      cases p with
      | zero =>
        have h : sAug PUnit.{1} (c • simplexChain (τ 0) 1) = 0 := hz
        rw [map_smul, sAug_simplex, smul_eq_mul, mul_one] at h
        exact h
      | succ q =>
        have h : sd PUnit.{1} q (c • simplexChain (τ (q+1)) 1) = 0 := hz
        have hodd : ¬ Even (q+2) := by
          rw [Nat.even_add_one]
          exact not_not.2 he
        rw [map_smul, hd q, if_neg hodd, one_smul] at h
        have h2 : (c • Finsupp.single (τ q) (1 : ℚ)) = 0 := h
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_zero] at h2
        exact h2
    exact ⟨0, by rw [map_zero, hc, zero_smul]⟩
  · have heven : ¬ Even (p+2) := by
      rw [Nat.even_add]
      simp [Nat.not_even_iff_odd.2 ho]
    refine ⟨c • simplexChain (τ (p+1)) 1, ?_⟩
    rw [map_smul, hd p, if_neg heven, one_smul]

theorem exists_lift_of_mem_Sp {V : Set X} {p : ℕ} {z : (CQ X).X p}
    (hz : z ∈ Sp (fun s => s ⊆ V) p) :
    ∃ z' : (CQ ↥V).X p, onChains p (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)) z' = z := by
  have h : Sp (fun s => s ⊆ V) p ≤
      LinearMap.range (oc p (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    let σ' : C(DeltaQ p, ↥V) :=
      ⟨fun u => ⟨σ u, hσ (Set.mem_range_self u)⟩, σ.continuous.subtype_mk _⟩
    refine ⟨simplexChain σ' 1, ?_⟩
    rw [oc_apply, onChains_simplex]
    rfl
  exact h hz

theorem onChains_onChains {Z : Type} [TopologicalSpace Z] (p : ℕ) (f : C(X,Y)) (g : C(Y,Z))
    (z : (CQ X).X p) : onChains p g (onChains p f z) = onChains p (g.comp f) z :=
  (VFC.BarySubdiv.onChains_comp p f g z).symm

/-- Reduced cycles supported in `V` bound in `U` when `V → U` is null-homotopic. -/
theorem fill_of_nullhom {V U : Set X} (h : Nullhom V U) (p : ℕ) (z : (CQ X).X p)
    (hz : z ∈ Sp (fun s => s ⊆ V) p) (hr : (singAug X).Red p z) :
    ∃ w ∈ Sp (X := X) (fun s => s ⊆ U) (p+1), sd X p w = z := by
  obtain ⟨hVU, u, hu⟩ := h
  obtain ⟨z', hz'⟩ := exists_lift_of_mem_Sp hz
  let iV : C(↥V, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let iU : C(↥U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(↥V, ↥U) := ⟨Set.inclusion hVU, continuous_inclusion hVU⟩
  let t : C(↥V, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  let c : C(PUnit.{1}, ↥U) := ContinuousMap.const _ u
  have hinj : Function.Injective iV := Subtype.val_injective
  have hcyc : ∀ k : ℕ, p = k+1 → (CQ ↥V).d p k z' = 0 := by
    intro k hk
    subst hk
    refine onChains_injective k iV hinj ?_
    have h1 : sd X k (onChains (k+1) iV z') = 0 := by
      rw [hz']
      exact hr
    rw [sd_onChains] at h1
    rw [show onChains k iV (0 : (CQ ↥V).X k) = 0 from map_zero (oc k iV)]
    exact h1
  have hred : (singAug PUnit.{1}).Red p (onChains p t z') := by
    cases p with
    | zero =>
      change sAug PUnit.{1} (onChains 0 t z') = 0
      rw [sAug_onChains, ← sAug_onChains iV, hz']
      exact hr
    | succ k =>
      change sd PUnit.{1} k (onChains (k+1) t z') = 0
      rw [sd_onChains]
      have h2 : sd ↥V k z' = 0 := hcyc k rfl
      rw [h2]
      exact map_zero (oc k t)
  obtain ⟨wpt, hw⟩ := point_fill p _ hred
  obtain ⟨b, hb⟩ := VFC.homotopic_cycle_boundary _ _ hu.symm p z' hcyc
  have hc : ContinuousMap.const (↥V) u = c.comp t := by
    ext x
    rfl
  rw [hc, ← onChains_onChains, ← hw] at hb
  refine ⟨onChains (p+1) iU (onChains (p+1) c wpt + b), ?_, ?_⟩
  · exact onChains_mem_Sp (down_sub U) (p+1) iU (by rintro _ ⟨x, rfl⟩; exact x.2) _
  · rw [sd_onChains]
    have hb' : onChains p j z' = sd ↥U p (onChains (p+1) c wpt + b) := by
      rw [map_add, sd_onChains]
      exact hb
    rw [← hb', onChains_onChains]
    exact hz'

/-! ### Subdivision -/

/-- A chosen barycentric subdivision. -/
def Sb : SubdivOp := VFC.exists_barySubdiv.choose

theorem Sb_spec : isBarySubdiv Sb := VFC.exists_barySubdiv.choose_spec

/-- A chosen subdivision homotopy. -/
def Tb : SubdivHom := (VFC.exists_subdivHom Sb Sb_spec).choose

theorem Tb_spec : isSubdivHom Sb Tb := (VFC.exists_subdivHom Sb Sb_spec).choose_spec

theorem Sb_mem {A : Set X → Prop} (hA : Down A) {p : ℕ} {z : (CQ X).X p} (hz : z ∈ Sp A p) :
    Sb X p z ∈ Sp A p := by
  have h : Sp A p ≤ (Sp (X := X) A p).comap (Sb X p) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    have e : (simplexChain σ 1 : (CQ X).X p) =
        onChains p σ (simplexChain (ContinuousMap.id (DeltaQ p)) 1) := by
      rw [onChains_simplex, ContinuousMap.comp_id]
    rw [SetLike.mem_coe, Submodule.mem_comap, e, Sb_spec.1]
    exact onChains_mem_Sp hA p σ hσ _
  exact h hz

theorem Tb_mem {A : Set X → Prop} (hA : Down A) {p : ℕ} {z : (CQ X).X p} (hz : z ∈ Sp A p) :
    Tb X p z ∈ Sp A (p+1) := by
  have h : Sp A p ≤ (Sp (X := X) A (p+1)).comap (Tb X p) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    have e : (simplexChain σ 1 : (CQ X).X p) =
        onChains p σ (simplexChain (ContinuousMap.id (DeltaQ p)) 1) := by
      rw [onChains_simplex, ContinuousMap.comp_id]
    rw [SetLike.mem_coe, Submodule.mem_comap, e, Tb_spec.1]
    exact onChains_mem_Sp hA (p+1) σ hσ _
  exact h hz

theorem Sb_iterate_mem {A : Set X → Prop} (hA : Down A) {p : ℕ} {z : (CQ X).X p} (hz : z ∈ Sp A p)
    (n : ℕ) : (Sb X p)^[n] z ∈ Sp A p := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Sb_mem hA ih

theorem sd_Sb_iterate (p : ℕ) (w : (CQ X).X (p+1)) (n : ℕ) :
    sd X p ((Sb X (p+1))^[n] w) = (Sb X p)^[n] (sd X p w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h : sd X p (Sb X (p+1) ((Sb X (p+1))^[n] w)) =
        Sb X p (sd X p ((Sb X (p+1))^[n] w)) := Sb_spec.2.2.1 X p _
    rw [h, ih]

/-- Subdivision of a cycle changes it by a boundary supported on the same sets. -/
theorem Sb_iterate_cycle {A : Set X → Prop} (hA : Down A) (p : ℕ) (z : (CQ X).X p)
    (hz : z ∈ Sp A p) (hc : (singAug X).Cyc p z) (n : ℕ) :
    ∃ w ∈ Sp (X := X) A (p+1), (Sb X p)^[n] z = z + sd X p w := by
  cases p with
  | zero =>
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, add_zero]
    exact Function.iterate_fixed (Sb_spec.2.1 X z) n
  | succ p =>
    have hc' : sd X p z = 0 := hc
    have h1 : Sb X (p+1) z = z + sd X (p+1) (Tb X (p+1) z) := by
      have h := Tb_spec.2.2 X p z
      have h' : sd X (p+1) (Tb X (p+1) z) + Tb X p (sd X p z) = Sb X (p+1) z - z := h
      rw [hc', map_zero, add_zero] at h'
      rw [h']
      abel
    induction n with
    | zero =>
      refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, add_zero]
      rfl
    | succ n ih =>
      obtain ⟨w, hw, e⟩ := ih
      refine ⟨Tb X (p+1) z + Sb X (p+2) w, add_mem (Tb_mem hA hz) (Sb_mem hA hw), ?_⟩
      have h2 : Sb X (p+1) (sd X (p+1) w) = sd X (p+1) (Sb X (p+2) w) :=
        (Sb_spec.2.2.1 X (p+1) w).symm
      rw [Function.iterate_succ_apply', e, map_add, h1, h2, map_add, add_assoc]

/-! ### Small chains -/

/-- Sets of diameter less than `δ`, pointwise. -/
def Small {X : Type} [MetricSpace X] (δ : ℝ) (s : Set X) : Prop := ∀ a ∈ s, ∀ b ∈ s, dist a b < δ

theorem down_small {X : Type} [MetricSpace X] (δ : ℝ) : Down (Small (X := X) δ) :=
  fun _ _ h h' a ha b hb => h' a (h ha) b (h hb)

private abbrev Parameter (q : ℕ) := {u : Fin (q+1) → ℝ≥0 // ∑ i, u i = 1}

private theorem compact_parameter (q : ℕ) : CompactSpace (Parameter q) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_Icc (a := (0 : Fin (q+1) → ℝ≥0)) (b := 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro u hu
  change ∑ i, u i = 1 at hu
  refine ⟨fun i => zero_le _, fun i => ?_⟩
  change u i ≤ 1
  exact (Finset.single_le_sum (f := u) (fun j _ => zero_le _) (Finset.mem_univ i)).trans_eq hu

private def bounded {q : ℕ} (φ : C(DeltaQ q, DeltaQ q)) (r : ℝ) : Prop :=
  ∀ i : Fin (q+1), ∃ a : Fin (q+1) → ℝ,
    (∀ u : DeltaQ q, ((φ u).val i : ℝ) = ∑ j, a j * (u.val j : ℝ)) ∧
    ∀ j k, |a j - a k| ≤ r

private theorem bounded_id (q : ℕ) : bounded (ContinuousMap.id (DeltaQ q)) 1 := by
  intro i
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · intro u
    simp [ite_mul]
  · intro j k
    change |(if i = j then (1 : ℝ) else 0) - (if i = k then 1 else 0)| ≤ 1
    split_ifs <;> norm_num

private theorem bounded_dist {q : ℕ} {φ : C(DeltaQ q, DeltaQ q)} {r δ : ℝ}
    (hφ : bounded φ r) (hδ : 0 < δ) (hr : 2 * r < δ) (u v : DeltaQ q) :
    dist (α := Parameter q) (φ u) (φ v) < δ := by
  change dist (α := Fin (q+1) → ℝ≥0) (φ u).val (φ v).val < δ
  rw [dist_pi_lt_iff hδ]
  intro i
  obtain ⟨a, ha, hd⟩ := hφ i
  have hsum : ∀ u : DeltaQ q, (∑ j : Fin (q+1), (u.val j : ℝ)) = 1 := fun u => by
    rw [← NNReal.coe_sum]
    exact_mod_cast (show ∑ j : Fin (q+1), u.val j = 1 from u.property)
  have key : ∀ u : DeltaQ q, |((φ u).val i : ℝ) - a 0| ≤ r := by
    intro u
    calc
      _ = |∑ j : Fin (q+1), (a j - a 0) * (u.val j : ℝ)| := by
        rw [ha u]
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum u, mul_one]
      _ ≤ ∑ j : Fin (q+1), |(a j - a 0) * (u.val j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (q+1), r * (u.val j : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hd j 0) (NNReal.coe_nonneg _)
      _ = r := by rw [← Finset.mul_sum, hsum u, mul_one]
  rw [NNReal.dist_eq]
  have h1 := key u
  have h2 := key v
  rw [abs_sub_comm] at h2
  calc |((φ u).val i : ℝ) - ((φ v).val i : ℝ)|
      ≤ |((φ u).val i : ℝ) - a 0| + |a 0 - ((φ v).val i : ℝ)| := abs_sub_le _ _ _
    _ ≤ r + r := add_le_add h1 h2
    _ < δ := by linarith

theorem eventually_small_simplex {X : Type} [MetricSpace X] (p : ℕ) (σ : C(DeltaQ p, X))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (Sb X p)^[n] (simplexChain σ 1) ∈ Sp (Small δ) p := by
  letI : CompactSpace (Parameter p) := compact_parameter p
  let σ' : C(Parameter p, X) := σ
  obtain ⟨η, hη, hσ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous σ'.continuous) δ hδ
  let k := (p : ℝ) / ((p : ℝ) + 1)
  have hk : 0 ≤ k := by unfold k; positivity
  have hk' : k < 1 := by
    unfold k
    rw [div_lt_iff₀ (by positivity : 0 < (p : ℝ) + 1)]
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hk hk'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hpow.eventually (gt_mem_nhds (show (0 : ℝ) < η/2 by linarith)))
  refine ⟨N, fun n hn => ?_⟩
  have step : ∀ (m : ℕ) (φ : C(DeltaQ p, DeltaQ p)) (r : ℝ),
      0 ≤ r → bounded φ r → k ^ m * r < η/2 →
      (Sb X p)^[m] (simplexChain (σ.comp φ) 1) ∈ Sp (Small δ) p := by
    intro m
    induction m with
    | zero =>
      intro φ r _ hφ hr
      rw [pow_zero, one_mul] at hr
      refine mem_Sp _ ?_
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      exact hσ (bounded_dist hφ hη (by linarith) u v)
    | succ m ih =>
      intro φ r hr hφ hsmall
      rw [Function.iterate_succ_apply, ← LinearMap.pow_apply, ← Submodule.mem_comap]
      refine (Submodule.span_le.mpr ?_) (Sb_spec.2.2.2 X p (σ.comp φ))
      rintro _ ⟨τ, hτ, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.pow_apply, ContinuousMap.comp_assoc]
      refine ih (φ.comp τ) (k * r) (mul_nonneg hk hr) ?_ ?_
      · intro i
        obtain ⟨a, ha, hd⟩ := hφ i
        obtain ⟨b, hb, hbd⟩ := VFC.flagPiece_oscillation τ hτ a r hr hd
        exact ⟨b, fun u => (ha (τ u)).trans (hb u), hbd⟩
      · rwa [pow_succ, mul_assoc] at hsmall
  have h := step n (ContinuousMap.id _) 1 zero_le_one (bounded_id p) (by simpa using hN n hn)
  rwa [ContinuousMap.comp_id] at h

theorem eventually_small {X : Type} [MetricSpace X] (p : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : (CQ X).X p) : ∃ N : ℕ, ∀ n ≥ N, (Sb X p)^[n] z ∈ Sp (Small δ) p := by
  refine VFC.BarySubdiv.chain_induction (X := X) p
    (P := fun z => ∃ N : ℕ, ∀ n ≥ N, (Sb X p)^[n] z ∈ Sp (Small δ) p) ?_ ?_ ?_ z
  · refine ⟨0, fun n _ => ?_⟩
    rw [← LinearMap.pow_apply, map_zero]
    exact zero_mem _
  · rintro x y ⟨N, hx⟩ ⟨M, hy⟩
    refine ⟨max N M, fun n hn => ?_⟩
    rw [← LinearMap.pow_apply, map_add, LinearMap.pow_apply, LinearMap.pow_apply]
    exact add_mem (hx n ((le_max_left _ _).trans hn)) (hy n ((le_max_right _ _).trans hn))
  · intro σ a
    obtain ⟨N, hN⟩ := eventually_small_simplex p σ δ hδ
    refine ⟨N, fun n hn => ?_⟩
    rw [simplexChain_smul, ← LinearMap.pow_apply, map_smul, LinearMap.pow_apply]
    exact Submodule.smul_mem _ _ (hN n hn)

/-- Every singular cycle is homologous to a small one. -/
theorem exists_small_rep {X : Type} [MetricSpace X] (p : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : (CQ X).X p) (hz : (singAug X).Cyc p z) :
    ∃ z' ∈ Sp (X := X) (Small δ) p, (singAug X).Cyc p z' ∧
      ∃ w : (CQ X).X (p+1), z' = z + sd X p w := by
  obtain ⟨N, hN⟩ := eventually_small p δ hδ z
  have hz1 : z ∈ Sp (fun _ : Set X => True) p :=
    chains_induction p (P := fun z => z ∈ Sp (fun _ : Set X => True) p) _
      (fun σ => mem_Sp σ True.intro) (fun _ h => h) z
  obtain ⟨w, -, e⟩ := Sb_iterate_cycle (A := fun _ => True) (fun _ _ _ _ => True.intro) p z hz1 hz N
  refine ⟨_, hN N le_rfl, ?_, w, e⟩
  rw [e]
  cases p with
  | zero => trivial
  | succ p =>
    change sd X p (z + sd X (p+1) w) = 0
    rw [map_add, sd_sd, add_zero]
    exact hz

/-- A small cycle which bounds, bounds a small chain. -/
theorem exists_small_bound {X : Type} [MetricSpace X] (p : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : (CQ X).X p) (hz : z ∈ Sp (Small δ) p) (hc : (singAug X).Cyc p z)
    (w : (CQ X).X (p+1)) (hw : sd X p w = z) :
    ∃ w' ∈ Sp (X := X) (Small δ) (p+1), sd X p w' = z := by
  obtain ⟨N, hN⟩ := eventually_small (p+1) δ hδ w
  obtain ⟨t, ht, e⟩ := Sb_iterate_cycle (down_small δ) p z hz hc N
  refine ⟨_, sub_mem (hN N le_rfl) ht, ?_⟩
  rw [map_sub, sd_Sb_iterate, hw, e, add_sub_cancel_right]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW
end

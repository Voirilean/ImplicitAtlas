import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison.Interior
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior.Vanishing

/-!
# The folded half space

Local model at a point of `N°`: the map `x ↦ (max(x₀ - ρ, 0), x')` folds a slab onto the boundary
hyperplane.  A generator of local homology at a point above the fold restricts, on the slab, to a
generator of the relative homology of the boundary hyperplane.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open CategoryTheory Set Metric Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.ReliefConvention
open scoped unitInterval RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

variable (R : Type) [CommRing R]

set_option quotPrecheck false
local notation "PRel" => ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel

/-! ## Boundaries inside contractible sets -/

def kap (Y : Type) [TopologicalSpace Y] (a : Y) (n : ℕ) : singularChain R Y n :=
  single R (ContinuousMap.const (Pt n) a) 1

theorem kap_smul_eq_zero {Y : Type} [TopologicalSpace Y] (a : Y) (n : ℕ) (s : R)
    (h : s • kap R Y a n = 0) : s = 0 := by
  have h' : single R (ContinuousMap.const (Pt n) a) s = 0 := by
    rw [single_eq_smul]
    exact h
  exact Finsupp.single_eq_zero.mp h'

theorem push_const {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (a : Z) (n : ℕ)
    (c : singularChain R Y n) :
    ∃ s : R, push R n (ContinuousMap.const Y a) c = s • kap R Z a n := by
  refine chain_induction R n
    (P := fun c => ∃ s : R, push R n (ContinuousMap.const Y a) c = s • kap R Z a n)
    ⟨0, by rw [map_zero, zero_smul]⟩ ?_ ?_ c
  · rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t, by rw [map_add, hs, ht, add_smul]⟩
  · intro τ r
    refine ⟨r, ?_⟩
    rw [push_single, single_eq_smul]
    rfl

theorem bd_kap {Y : Type} [TopologicalSpace Y] (a : Y) (n : ℕ) :
    bd R n (kap R Y a (n+1)) = if Even n then 0 else kap R Y a n := by
  unfold kap
  rw [bd_single]
  have e : ∀ i : Fin (n+2), (ContinuousMap.const (Pt (n+1)) a).comp (coface n i) =
      ContinuousMap.const (Pt n) a := fun i => rfl
  simp only [e]
  rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun i => (-1 : R)^i), neg_one_geom_sum]
  by_cases h : Even n
  · rw [if_pos h, if_pos (h.add even_two), zero_smul]
  · have h' : ¬ Even (n+2) := by
      rw [Nat.even_add]
      simpa using h
    rw [if_neg h, if_neg h', one_smul]

section Acyc

variable {E : Type} [TopologicalSpace E] (S : Set E) (a0 : S)
  (hS : (ContinuousMap.id S).Homotopic (ContinuousMap.const S a0))

include hS

theorem bnd_core (k : ℕ) (z' : singularChain R S k) (hcyc : PRel R (∅ : Set S) k z')
    (h0 : k = 0 → ∃ v : singularChain R E (k+1), push R k (incl S) z' = bd R k v) :
    ∃ u : singularChain R S (k+1), z' = bd R k u := by
  obtain ⟨H⟩ := hS
  let H' : C(S × unitInterval, S) := H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩
  obtain ⟨w, hw⟩ := chain_homotopy R H' (ContinuousMap.id S) (ContinuousMap.const S a0)
    (fun y => (H.apply_zero y).symm) (fun y => (H.apply_one y).symm) k z' hcyc
  rw [push_id] at hw
  obtain ⟨s, hs⟩ := push_const R a0 k z'
  rw [hs] at hw
  have key : ∃ u : singularChain R S (k+1), s • kap R S a0 k = bd R k u := by
    cases k with
    | zero =>
      have hs0 : s = 0 := by
        obtain ⟨v, hv⟩ := h0 rfl
        have h2 : push R 0 (ContinuousMap.const E (a0 : E)) (push R 0 (incl S) z') = 0 := by
          obtain ⟨t, ht⟩ := push_const R (a0 : E) 1 v
          rw [hv, ← push_bd, ht, map_smul, bd_kap, if_pos Even.zero, smul_zero]
        have e3 : (ContinuousMap.const E (a0 : E)).comp (incl S) =
            (incl S).comp (ContinuousMap.const S a0) := ContinuousMap.ext fun _ => rfl
        rw [← push_comp, e3, push_comp, hs, map_smul] at h2
        have e4 : push R 0 (incl S) (kap R S a0 0) = kap R E (a0 : E) 0 := by
          unfold kap
          rw [push_single]
          rfl
        rw [e4] at h2
        exact kap_smul_eq_zero R _ _ _ h2
      exact ⟨0, by rw [hs0, zero_smul, map_zero]⟩
    | succ m =>
      rcases Nat.even_or_odd (m+1) with hk | hk
      · have hm : ¬ Even m := by rwa [Nat.even_add_one] at hk
        have hz0 : bd R m z' = 0 := by
          rw [rel_succ] at hcyc
          exact eq_zero_of_supp_empty R m _ hcyc
        have h1 : bd R m (s • kap R S a0 (m+1)) = 0 := by
          have e := congrArg (bd R m) hw
          rw [bd_bd, map_sub, hz0, sub_zero] at e
          exact e.symm
        rw [map_smul, bd_kap, if_neg hm] at h1
        have hs0 : s = 0 := kap_smul_eq_zero R _ _ _ h1
        exact ⟨0, by rw [hs0, zero_smul, map_zero]⟩
      · have hk' : ¬ Even (m+1) := Nat.not_even_iff_odd.mpr hk
        exact ⟨s • kap R S a0 (m+2), by rw [map_smul, bd_kap, if_neg hk']⟩
  obtain ⟨u, hu⟩ := key
  refine ⟨u - w, ?_⟩
  rw [map_sub, hw, ← hu]
  abel

theorem bnd_in (k : ℕ) (z : singularChain R E k) (hz : z ∈ supp R S k)
    (hv : ∃ v : singularChain R E (k+1), z = bd R k v) :
    ∃ w ∈ supp R S (k+1), z = bd R k w := by
  obtain ⟨z', rfl⟩ := supp_le_range R S k hz
  have hcyc : PRel R (∅ : Set S) k z' := by
    cases k with
    | zero => exact rel_zero _ _
    | succ m =>
      rw [rel_succ]
      have h : bd R m z' = 0 := by
        apply push_inj (incl S) Subtype.val_injective m
        obtain ⟨v, hv⟩ := hv
        rw [← push_bd, map_zero, hv, bd_bd]
      rw [h]
      exact zero_mem _
  obtain ⟨u, hu⟩ := bnd_core R S a0 hS k z' hcyc (fun _ => hv)
  refine ⟨push R (k+1) (incl S) u, push_mem_supp R S _ _, ?_⟩
  rw [push_bd, ← hu]

theorem cyc_in (m : ℕ) (z : singularChain R E (m+1)) (hz : z ∈ supp R S (m+1))
    (h : bd R m z = 0) : ∃ w ∈ supp R S (m+2), z = bd R (m+1) w := by
  obtain ⟨z', rfl⟩ := supp_le_range R S (m+1) hz
  have hcyc : PRel R (∅ : Set S) (m+1) z' := by
    rw [rel_succ]
    have h' : bd R m z' = 0 := by
      apply push_inj (incl S) Subtype.val_injective m
      rw [← push_bd, map_zero, h]
    rw [h']
    exact zero_mem _
  obtain ⟨u, hu⟩ := bnd_core R S a0 hS (m+1) z' hcyc (fun e => (Nat.succ_ne_zero m e).elim)
  refine ⟨push R (m+2) (incl S) u, push_mem_supp R S _ _, ?_⟩
  rw [push_bd, ← hu]

end Acyc

/-! ## Splitting cycles along an open cover -/

theorem pt_zero_eq (a b : Pt 0) : a = b := by
  have h : ∀ f g : Pt 0, f = g := by
    intro f g
    apply Subtype.ext
    funext i
    have hi : ∀ h : Pt 0, h.1 i = 1 := by
      intro h
      have h2 := h.2
      change ∑ j, h.1 j = 1 at h2
      haveI : Subsingleton (Fin 1) := inferInstance
      rw [Finset.sum_eq_single i (fun j _ hj => absurd (Subsingleton.elim (α := Fin 1) j i) hj)
        (fun hn => absurd (Finset.mem_univ i) hn)] at h2
      exact h2
    rw [hi f, hi g]
  exact h a b

theorem split_zero {Y : Type} [TopologicalSpace Y] (P Q : Set Y) (h : ∀ y, y ∈ P ∨ y ∈ Q)
    (c : singularChain R Y 0) : ∃ a ∈ supp R P 0, ∃ b ∈ supp R Q 0, c = a + b := by
  refine chain_induction R 0
    (P := fun c => ∃ a ∈ supp R P 0, ∃ b ∈ supp R Q 0, c = a + b)
    ⟨0, zero_mem _, 0, zero_mem _, (add_zero _).symm⟩ ?_ ?_ c
  · rintro x y ⟨a, ha, b, hb, hx⟩ ⟨a', ha', b', hb', hy⟩
    refine ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', ?_⟩
    rw [hx, hy]
    abel
  · intro τ r
    by_cases h' : range τ ⊆ P
    · exact ⟨single R τ r, single_mem_supp R h' r, 0, zero_mem _, (add_zero _).symm⟩
    · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Set.not_subset.mp h'
      have hQ' : range τ ⊆ Q := by
        rintro _ ⟨t', rfl⟩
        rw [pt_zero_eq t' t]
        exact (h (τ t)).resolve_left ht
      exact ⟨0, zero_mem _, single R τ r, single_mem_supp R hQ' r, (zero_add _).symm⟩

theorem split_cyc {X : Type} [TopologicalSpace X] (P Q : Set X) (hP : IsOpen P) (hQ : IsOpen Q)
    (k : ℕ) (s : singularChain R X k) (hs : s ∈ supp R (P ∪ Q) k)
    (hc : PRel R (∅ : Set X) k s) :
    ∃ sP ∈ supp R P k, ∃ sQ ∈ supp R Q k, ∃ t ∈ supp R (P ∪ Q) (k+1),
      s = sP + sQ + bd R k t := by
  obtain ⟨s', rfl⟩ := supp_le_range R (P ∪ Q) k hs
  let P' : Set ↥(P ∪ Q) := Subtype.val ⁻¹' P
  let Q' : Set ↥(P ∪ Q) := Subtype.val ⁻¹' Q
  have hcov : ∀ y : ↥(P ∪ Q), y ∈ P' ∨ y ∈ Q' := fun y => y.2
  have hP' : Set.MapsTo (incl (P ∪ Q)) P' P := fun _ hy => hy
  have hQ' : Set.MapsTo (incl (P ∪ Q)) Q' Q := fun _ hy => hy
  cases k with
  | zero =>
    obtain ⟨a, ha, b, hb, e⟩ := split_zero R P' Q' hcov s'
    refine ⟨_, push_supp (incl (P ∪ Q)) hP' ha, _, push_supp (incl (P ∪ Q)) hQ' hb,
      0, zero_mem _, ?_⟩
    rw [e, map_add, map_zero, add_zero]
  | succ m =>
    have h0 : bd R m s' = 0 := by
      apply push_inj (incl (P ∪ Q)) Subtype.val_injective m
      rw [← push_bd, map_zero]
      rw [rel_succ] at hc
      exact eq_zero_of_supp_empty R m _ hc
    have hu : s' ∈ supp R (P' ∪ Q') (m+1) := by
      have e : P' ∪ Q' = Set.univ := Set.eq_univ_of_forall hcov
      rw [e]
      exact mem_supp_univ R _ _
    obtain ⟨a, ha, b, hb, t, e⟩ := split_two P' Q' (hP.preimage continuous_subtype_val)
      (hQ.preimage continuous_subtype_val) m s' hu 0 0 (zero_mem _) (zero_mem _)
      (by rw [h0, add_zero])
    refine ⟨_, push_supp (incl (P ∪ Q)) hP' ha, _, push_supp (incl (P ∪ Q)) hQ' hb,
      push R (m+2) (incl (P ∪ Q)) t, push_mem_supp R _ _ _, ?_⟩
    rw [e, map_add, map_add, push_bd]

/-! ## The model -/

section Model

abbrev Eu (p : ℕ) : Type := EuclideanSpace ℝ (Fin (p+1))

variable (p : ℕ)

def e0 : Eu p := EuclideanSpace.single 0 1

theorem e0_zero : e0 p 0 = 1 := by simp [e0]

theorem e0_ne (i : Fin (p+1)) (h : i ≠ 0) : e0 p i = 0 := by simp [e0, h]

theorem norm_e0 : ‖e0 p‖ = 1 := by simp [e0]

theorem cont_zero_coord : Continuous (fun x : Eu p => x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (p+1))).continuous

variable (c : Eu p) (ρ : ℝ)

/-- `x ↦ (max(x₀ - ρ, 0), x')`. -/
def fold (x : Eu p) : Eu p := x - (min (x 0) ρ) • e0 p

theorem add_smul_e0_zero (x : Eu p) (s : ℝ) : (x + s • e0 p) 0 = x 0 + s := by
  rw [PiLp.add_apply, PiLp.smul_apply, e0_zero, smul_eq_mul, mul_one]

theorem fold_zero (x : Eu p) : fold p ρ x 0 = max (x 0 - ρ) 0 := by
  unfold fold
  rw [PiLp.sub_apply, PiLp.smul_apply, e0_zero, smul_eq_mul, mul_one]
  rcases le_total (x 0) ρ with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

theorem fold_ne (x : Eu p) (i : Fin (p+1)) (h : i ≠ 0) : fold p ρ x i = x i := by
  unfold fold
  rw [PiLp.sub_apply, PiLp.smul_apply, e0_ne p i h, smul_zero, sub_zero]

theorem continuous_fold : Continuous (fold p ρ) :=
  continuous_id.sub (((cont_zero_coord p).min continuous_const).smul continuous_const)

theorem fold_ge (x : Eu p) (h : ρ ≤ x 0) : fold p ρ x = x - ρ • e0 p := by
  unfold fold
  rw [min_eq_right h]

theorem fold_sub (x : Eu p) (h : ρ ≤ x 0) : fold p ρ x - c = x - (c + ρ • e0 p) := by
  rw [fold_ge p ρ x h]
  abel

theorem fold_shift (x : Eu p) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ ρ - min (x 0) ρ) :
    fold p ρ (x + s • e0 p) = fold p ρ x := by
  rcases le_total ρ (x 0) with h | h
  · rw [min_eq_right h, sub_self] at hs'
    have : s = 0 := le_antisymm hs' hs
    rw [this, zero_smul, add_zero]
  · rw [min_eq_left h] at hs'
    unfold fold
    rw [add_smul_e0_zero, min_eq_left (by linarith : x 0 + s ≤ ρ), min_eq_left h, add_smul]
    abel

theorem norm_le_abs (u v : Eu p) (h : ∀ i, |u i| ≤ |v i|) : ‖u‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

def Wset : Set (Eu p) := {x | ‖fold p ρ x - c‖ < 3 * ρ}

def V1set : Set (Eu p) := Wset p c ρ ∩ {x | x 0 < ρ}

def V2set : Set (Eu p) := {x | 2 * ρ < ‖fold p ρ x - c‖ ∧ ‖fold p ρ x - c‖ < 3 * ρ}

def Bset : Set (Eu p) := {x | ρ ≤ x 0} ∩ closedBall (c + ρ • e0 p) (2 * ρ)

def qq : Eu p := c + (3 * ρ / 2) • e0 p

theorem cont_nf : Continuous (fun x : Eu p => ‖fold p ρ x - c‖) :=
  ((continuous_fold p ρ).sub continuous_const).norm

theorem isOpen_Wset : IsOpen (Wset p c ρ) := isOpen_lt (cont_nf p c ρ) continuous_const

theorem isOpen_V1set : IsOpen (V1set p c ρ) :=
  (isOpen_Wset p c ρ).inter (isOpen_lt (cont_zero_coord p) continuous_const)

theorem isOpen_V2set : IsOpen (V2set p c ρ) :=
  (isOpen_lt continuous_const (cont_nf p c ρ)).inter
    (isOpen_lt (cont_nf p c ρ) continuous_const)

variable (hc : c 0 = 0) (hρ : 0 < ρ)

include hρ in
theorem B_sub_W : Bset p c ρ ⊆ Wset p c ρ := by
  rintro x ⟨h1, h2⟩
  rw [mem_closedBall, dist_eq_norm, ← fold_sub p c ρ x h1] at h2
  show ‖fold p ρ x - c‖ < 3 * ρ
  linarith

include hρ in
theorem union_eq : V1set p c ρ ∪ V2set p c ρ = Wset p c ρ ∩ (Bset p c ρ)ᶜ := by
  ext x
  constructor
  · rintro (⟨hW, hx⟩ | ⟨h2, h3⟩)
    · exact ⟨hW, fun h => absurd (show ρ ≤ x 0 from h.1) (not_le.mpr hx)⟩
    · refine ⟨h3, fun h => ?_⟩
      have h' := h.2
      rw [mem_closedBall, dist_eq_norm, ← fold_sub p c ρ x h.1] at h'
      linarith
  · rintro ⟨hW, hB⟩
    rcases lt_or_le (x 0) ρ with h | h
    · exact Or.inl ⟨hW, h⟩
    · refine Or.inr ⟨?_, hW⟩
      by_contra h2
      push_neg at h2
      exact hB ⟨h, by
        rw [mem_closedBall, dist_eq_norm, ← fold_sub p c ρ x h]
        exact h2⟩

include hc hρ in
theorem convex_Wset : Convex ℝ (Wset p c ρ) := by
  intro x hx y hy a b ha hb hab
  have key : ‖fold p ρ (a • x + b • y) - c‖ ≤
      ‖a • (fold p ρ x - c) + b • (fold p ρ y - c)‖ := by
    refine norm_le_abs p _ _ fun i => ?_
    by_cases hi : i = 0
    · subst hi
      have e1 : (fold p ρ (a • x + b • y) - c) 0 = max ((a * x 0 + b * y 0) - ρ) 0 := by
        rw [PiLp.sub_apply, fold_zero, hc, sub_zero]
        rfl
      have e2 : (a • (fold p ρ x - c) + b • (fold p ρ y - c)) 0 =
          a * max (x 0 - ρ) 0 + b * max (y 0 - ρ) 0 := by
        show a * ((fold p ρ x) 0 - c 0) + b * ((fold p ρ y) 0 - c 0) = _
        rw [fold_zero, fold_zero, hc, sub_zero, sub_zero]
      have hn : 0 ≤ a * max (x 0 - ρ) 0 + b * max (y 0 - ρ) 0 :=
        add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
      rw [e1, e2, abs_of_nonneg (le_max_right _ _), abs_of_nonneg hn]
      refine max_le ?_ hn
      have h1 : a * (x 0 - ρ) + b * (y 0 - ρ) = a * x 0 + b * y 0 - ρ := by
        linear_combination (-ρ) * hab
      rw [← h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · have e : (fold p ρ (a • x + b • y) - c) i =
          (a • (fold p ρ x - c) + b • (fold p ρ y - c)) i := by
        show (fold p ρ (a • x + b • y)) i - c i =
          a * ((fold p ρ x) i - c i) + b * ((fold p ρ y) i - c i)
        rw [fold_ne _ _ _ i hi, fold_ne _ _ _ i hi, fold_ne _ _ _ i hi]
        show a * x i + b * y i - c i = _
        linear_combination (c i) * hab
      rw [e]
  have h := convex_ball (0 : Eu p) (3 * ρ) (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy)
    ha hb hab
  rw [mem_ball_zero_iff] at h
  exact key.trans_lt h

include hc hρ in
theorem convex_V1set : Convex ℝ (V1set p c ρ) :=
  (convex_Wset p c ρ hc hρ).inter
    (convex_halfSpace_lt (f := fun x : Eu p => x 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ρ)

theorem convex_Bset : Convex ℝ (Bset p c ρ) :=
  (convex_halfSpace_ge (f := fun x : Eu p => x 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ρ).inter
    (convex_closedBall _ _)

theorem isCompact_Bset : IsCompact (Bset p c ρ) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const (cont_zero_coord p))

include hc hρ in
theorem c_mem_V1 : c ∈ V1set p c ρ := by
  have h : fold p ρ c = c := by
    unfold fold
    rw [hc, min_eq_left hρ.le, zero_smul, sub_zero]
  refine ⟨?_, ?_⟩
  · show ‖fold p ρ c - c‖ < 3 * ρ
    rw [h, sub_self, norm_zero]
    linarith
  · show c 0 < ρ
    rw [hc]
    exact hρ

theorem homotopic_of_segment {X : Type} [TopologicalSpace X] {S : Set (Eu p)} (f g : C(X, S))
    (h : ∀ x (t : ℝ), 0 ≤ t → t ≤ 1 → (1 - t) • (f x : Eu p) + t • (g x : Eu p) ∈ S) :
    f.Homotopic g := by
  have hcont : Continuous fun q : unitInterval × X =>
      (1 - (q.1 : ℝ)) • (f q.2 : Eu p) + (q.1 : ℝ) • (g q.2 : Eu p) := by
    have h1 : Continuous fun q : unitInterval × X => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun q : unitInterval × X => (f q.2 : Eu p) :=
      continuous_subtype_val.comp (f.continuous.comp continuous_snd)
    have h3 : Continuous fun q : unitInterval × X => (g q.2 : Eu p) :=
      continuous_subtype_val.comp (g.continuous.comp continuous_snd)
    exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)
  refine ⟨{ toFun := fun q => ⟨_, h q.2 q.1 q.1.2.1 q.1.2.2⟩,
            continuous_toFun := hcont.subtype_mk _,
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    show (1 - (0:ℝ)) • (f x : Eu p) + (0:ℝ) • (g x : Eu p) = f x
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · intro x
    apply Subtype.ext
    show (1 - (1:ℝ)) • (f x : Eu p) + (1:ℝ) • (g x : Eu p) = g x
    rw [sub_self, zero_smul, one_smul, zero_add]

theorem convex_contract (S : Set (Eu p)) (hS : Convex ℝ S) (a : S) :
    (ContinuousMap.id S).Homotopic (ContinuousMap.const S a) :=
  homotopic_of_segment p _ _ fun x _ h0 h1 => hS x.2 a.2 (by linarith) h0 (by ring)

include hρ in
theorem fold_up (u : Eu p) (hu : 0 ≤ u 0) (hc0 : c 0 = 0) (s : ℝ) (hs : 0 ≤ s) :
    fold p ρ (c + ρ • e0 p + s • u) - c = s • u := by
  have h : ρ ≤ (c + ρ • e0 p + s • u) 0 := by
    have e : (c + ρ • e0 p + s • u) 0 = c 0 + ρ + s * u 0 := by
      rw [PiLp.add_apply, add_smul_e0_zero, PiLp.smul_apply, smul_eq_mul]
    rw [e, hc0]
    have := mul_nonneg hs hu
    linarith
  rw [fold_sub p c ρ _ h]
  abel

include hc hρ in
theorem V2_contract : ∃ a : V2set p c ρ,
    (ContinuousMap.id (V2set p c ρ)).Homotopic (ContinuousMap.const (V2set p c ρ) a) := by
  set t0 : ℝ := 29 * ρ / 10 with ht0
  have ht0p : 0 < t0 := by rw [ht0]; linarith
  have ht2 : 2 * ρ < t0 := by rw [ht0]; linarith
  have ht3 : t0 < 3 * ρ := by rw [ht0]; linarith
  have hu0 : ∀ x : Eu p, 0 ≤ (fold p ρ x - c) 0 := by
    intro x
    rw [PiLp.sub_apply, fold_zero, hc, sub_zero]
    exact le_max_right _ _
  have hf1 : ∀ x : Eu p, fold p ρ (fold p ρ x + ρ • e0 p) = fold p ρ x := by
    intro x
    have h : ρ ≤ (fold p ρ x + ρ • e0 p) 0 := by
      rw [add_smul_e0_zero, fold_zero]
      have := le_max_right (x 0 - ρ) 0
      linarith
    rw [fold_ge p ρ _ h]
    abel
  have mem1 : ∀ x : V2set p c ρ, fold p ρ x.1 + ρ • e0 p ∈ V2set p c ρ := by
    intro x
    show 2 * ρ < ‖fold p ρ (fold p ρ x.1 + ρ • e0 p) - c‖ ∧
      ‖fold p ρ (fold p ρ x.1 + ρ • e0 p) - c‖ < 3 * ρ
    rw [hf1]
    exact x.2
  have hne : ∀ x : V2set p c ρ, ‖fold p ρ x.1 - c‖ ≠ 0 := fun x => by
    have := x.2.1
    exact (by linarith : (0:ℝ) < ‖fold p ρ x.1 - c‖).ne'
  have hnorm : ∀ x : V2set p c ρ,
      ‖(t0 / ‖fold p ρ x.1 - c‖) • (fold p ρ x.1 - c)‖ = t0 := by
    intro x
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht0p.le (norm_nonneg _)),
      div_mul_cancel₀ _ (hne x)]
  have mem2 : ∀ x : V2set p c ρ, c + ρ • e0 p +
      (t0 / ‖fold p ρ x.1 - c‖) • (fold p ρ x.1 - c) ∈ V2set p c ρ := by
    intro x
    have e := fold_up p c ρ hρ _ (hu0 x.1) hc (t0 / ‖fold p ρ x.1 - c‖)
      (div_nonneg ht0p.le (norm_nonneg _))
    show 2 * ρ < ‖fold p ρ _ - c‖ ∧ ‖fold p ρ _ - c‖ < 3 * ρ
    rw [e, hnorm]
    exact ⟨ht2, ht3⟩
  have mem3 : c + ρ • e0 p + t0 • e0 p ∈ V2set p c ρ := by
    have e := fold_up p c ρ hρ (e0 p) (by rw [e0_zero]; exact zero_le_one) hc t0 ht0p.le
    show 2 * ρ < ‖fold p ρ _ - c‖ ∧ ‖fold p ρ _ - c‖ < 3 * ρ
    rw [e, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg ht0p.le]
    exact ⟨ht2, ht3⟩
  have hcf : Continuous fun x : V2set p c ρ => fold p ρ x.1 :=
    (continuous_fold p ρ).comp continuous_subtype_val
  let f1 : C(V2set p c ρ, V2set p c ρ) :=
    ⟨fun x => ⟨_, mem1 x⟩, (hcf.add continuous_const).subtype_mk _⟩
  let f2 : C(V2set p c ρ, V2set p c ρ) :=
    ⟨fun x => ⟨_, mem2 x⟩, (continuous_const.add
      ((continuous_const.div (hcf.sub continuous_const).norm hne).smul
        (hcf.sub continuous_const))).subtype_mk _⟩
  refine ⟨⟨_, mem3⟩, ?_⟩
  have s1 : (ContinuousMap.id (V2set p c ρ)).Homotopic f1 := by
    refine homotopic_of_segment p _ _ fun x t h0 h1 => ?_
    show (1 - t) • x.1 + t • (fold p ρ x.1 + ρ • e0 p) ∈ V2set p c ρ
    have hm : 0 ≤ ρ - min (x.1 0) ρ := sub_nonneg.mpr (min_le_right _ _)
    have e : (1 - t) • x.1 + t • (fold p ρ x.1 + ρ • e0 p) =
        x.1 + (t * (ρ - min (x.1 0) ρ)) • e0 p := by
      unfold fold
      module
    have e2 := fold_shift p ρ x.1 (t * (ρ - min (x.1 0) ρ)) (mul_nonneg h0 hm)
      (mul_le_of_le_one_left hm h1)
    rw [e]
    show 2 * ρ < ‖fold p ρ _ - c‖ ∧ ‖fold p ρ _ - c‖ < 3 * ρ
    rw [e2]
    exact x.2
  have s2 : f1.Homotopic f2 := by
    refine homotopic_of_segment p _ _ fun x t h0 h1 => ?_
    show (1 - t) • (fold p ρ x.1 + ρ • e0 p) + t • (c + ρ • e0 p +
      (t0 / ‖fold p ρ x.1 - c‖) • (fold p ρ x.1 - c)) ∈ V2set p c ρ
    set k := t0 / ‖fold p ρ x.1 - c‖ with hk
    have hk0 : 0 ≤ k := div_nonneg ht0p.le (norm_nonneg _)
    have hs : 0 ≤ (1 - t) + t * k := add_nonneg (by linarith) (mul_nonneg h0 hk0)
    have e : (1 - t) • (fold p ρ x.1 + ρ • e0 p) + t • (c + ρ • e0 p +
        k • (fold p ρ x.1 - c)) =
        c + ρ • e0 p + ((1 - t) + t * k) • (fold p ρ x.1 - c) := by module
    have e2 := fold_up p c ρ hρ _ (hu0 x.1) hc _ hs
    have e3 : ‖((1 - t) + t * k) • (fold p ρ x.1 - c)‖ =
        (1 - t) • ‖fold p ρ x.1 - c‖ + t • t0 := by
      rw [norm_smul, Real.norm_of_nonneg hs, add_mul, mul_assoc, hk, div_mul_cancel₀ _ (hne x),
        smul_eq_mul, smul_eq_mul]
    have h4 := convex_Ioo (2 * ρ) (3 * ρ) (show ‖fold p ρ x.1 - c‖ ∈ Ioo (2 * ρ) (3 * ρ) from x.2)
      (show t0 ∈ Ioo (2 * ρ) (3 * ρ) from ⟨ht2, ht3⟩) (show 0 ≤ 1 - t by linarith) h0
      (by ring)
    rw [e]
    show 2 * ρ < ‖fold p ρ _ - c‖ ∧ ‖fold p ρ _ - c‖ < 3 * ρ
    rw [e2, e3]
    exact h4
  have s3 : f2.Homotopic (ContinuousMap.const _ ⟨_, mem3⟩) := by
    refine homotopic_of_segment p _ _ fun x t h0 h1 => ?_
    show (1 - t) • (c + ρ • e0 p + (t0 / ‖fold p ρ x.1 - c‖) • (fold p ρ x.1 - c)) +
      t • (c + ρ • e0 p + t0 • e0 p) ∈ V2set p c ρ
    set v := ‖fold p ρ x.1 - c‖⁻¹ • (fold p ρ x.1 - c) with hv
    have hv1 : ‖v‖ = 1 := by
      rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x)]
    have hv0 : 0 ≤ v 0 := by
      rw [hv, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hu0 x.1)
    set w := (1 - t) • v + t • e0 p with hw
    have hw0 : 0 ≤ w 0 := by
      have e : w 0 = (1 - t) * v 0 + t := by
        rw [hw, add_smul_e0_zero, PiLp.smul_apply, smul_eq_mul]
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith) hv0) h0
    have e : (1 - t) • (c + ρ • e0 p + (t0 / ‖fold p ρ x.1 - c‖) • (fold p ρ x.1 - c)) +
        t • (c + ρ • e0 p + t0 • e0 p) = c + ρ • e0 p + t0 • w := by
      rw [hw, hv, div_eq_mul_inv]
      module
    have e2 := fold_up p c ρ hρ w hw0 hc t0 ht0p.le
    have hup : ‖w‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul (1 - t) v, norm_smul t (e0 p), hv1, norm_e0,
        Real.norm_of_nonneg (show 0 ≤ 1 - t by linarith), Real.norm_of_nonneg h0]
      linarith
    have hlow : 1 / 2 ≤ ‖w‖ ^ 2 := by
      have hi : ⟪v, e0 p⟫ = v 0 := by
        unfold e0
        rw [EuclideanSpace.inner_single_right]
        simp
      rw [hw, norm_add_sq_real, norm_smul (1 - t) v, norm_smul t (e0 p), hv1, norm_e0,
        real_inner_smul_left, real_inner_smul_right, hi,
        Real.norm_of_nonneg (show 0 ≤ 1 - t by linarith), Real.norm_of_nonneg h0]
      have h5 : 0 ≤ (1 - t) * (t * v 0) := mul_nonneg (by linarith) (mul_nonneg h0 hv0)
      nlinarith [sq_nonneg (1 - 2 * t)]
    have h6 : 2 * ρ < ‖t0 • w‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0p.le]
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ht0p.le (norm_nonneg _)) ?_
      have h7 : t0 ^ 2 * (1 / 2) ≤ t0 ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
      have h8 : (2 * ρ) ^ 2 < t0 ^ 2 * (1 / 2) := by
        rw [ht0]
        nlinarith [mul_pos hρ hρ]
      rw [mul_pow]
      linarith
    have h9 : ‖t0 • w‖ < 3 * ρ := by
      rw [norm_smul, Real.norm_of_nonneg ht0p.le]
      have := mul_le_of_le_one_right ht0p.le hup
      linarith
    rw [e]
    show 2 * ρ < ‖fold p ρ _ - c‖ ∧ ‖fold p ρ _ - c‖ < 3 * ρ
    rw [e2]
    exact ⟨h6, h9⟩
  exact s1.trans (s2.trans s3)

include hc hρ in
theorem qq_mem : qq p c ρ ∈ Bset p c ρ := by
  refine ⟨?_, ?_⟩
  · show ρ ≤ (qq p c ρ) 0
    unfold qq
    rw [add_smul_e0_zero, hc]
    linarith
  · rw [mem_closedBall, dist_eq_norm]
    have e : qq p c ρ - (c + ρ • e0 p) = (ρ / 2) • e0 p := by unfold qq; module
    rw [e, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

include hρ in
theorem B_near (x : Eu p) (hx : x ∈ Bset p c ρ) : ‖x - qq p c ρ‖ < 4 * ρ := by
  have h1 := hx.2
  rw [mem_closedBall, dist_eq_norm] at h1
  have e : x - qq p c ρ = (x - (c + ρ • e0 p)) - (ρ / 2) • e0 p := by unfold qq; module
  have h2 := norm_sub_le (x - (c + ρ • e0 p)) ((ρ / 2) • e0 p)
  rw [← e, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ ρ / 2)] at h2
  linarith

include hc hρ in
/-- Injectivity of the restriction `H(E, E ∖ B) → H(E, E ∖ q)`, on boundaries. -/
theorem inj_B (k : ℕ) (u0 : singularChain R (Eu p) (k+1))
    (hu0 : u0 ∈ supp R ({qq p c ρ}ᶜ : Set (Eu p)) (k+1))
    (hz : bd R k u0 ∈ supp R (Bset p c ρ)ᶜ k) :
    ∃ u1 ∈ supp R (Bset p c ρ)ᶜ (k+1), bd R k u1 = bd R k u0 := by
  have hqB : qq p c ρ ∈ Bset p c ρ := qq_mem p c ρ hc hρ
  have hBq : (Bset p c ρ)ᶜ ⊆ ({qq p c ρ}ᶜ : Set (Eu p)) := fun x hx h => by
    rw [mem_singleton_iff] at h
    exact hx (h ▸ hqB)
  let lam : Eu p → ℝ := fun x => max 1 (4 * ρ / ‖x - qq p c ρ‖)
  let gf : Eu p → Eu p := fun x => qq p c ρ + lam x • (x - qq p c ρ)
  have hlam : ∀ x, 1 ≤ lam x := fun x => le_max_left _ _
  have hne : ∀ x : ({qq p c ρ}ᶜ : Set (Eu p)), ‖x.1 - qq p c ρ‖ ≠ 0 := fun x h => by
    rw [norm_eq_zero, sub_eq_zero] at h
    exact x.2 h
  have gmem : ∀ x : ({qq p c ρ}ᶜ : Set (Eu p)), gf x.1 ∈ (Bset p c ρ)ᶜ := by
    intro x h
    have h1 := B_near p c ρ hρ _ h
    have e : gf x.1 - qq p c ρ = lam x.1 • (x.1 - qq p c ρ) := by
      show qq p c ρ + lam x.1 • (x.1 - qq p c ρ) - qq p c ρ = _
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (hlam _))] at h1
    have h2 : 4 * ρ / ‖x.1 - qq p c ρ‖ * ‖x.1 - qq p c ρ‖ ≤ lam x.1 * ‖x.1 - qq p c ρ‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    rw [div_mul_cancel₀ _ (hne x)] at h2
    linarith
  have hgc : Continuous fun x : ({qq p c ρ}ᶜ : Set (Eu p)) => gf x.1 := by
    have h1 : Continuous fun x : ({qq p c ρ}ᶜ : Set (Eu p)) => x.1 - qq p c ρ :=
      continuous_subtype_val.sub continuous_const
    exact continuous_const.add
      ((continuous_const.max (continuous_const.div h1.norm hne)).smul h1)
  let g : C(({qq p c ρ}ᶜ : Set (Eu p)), ((Bset p c ρ)ᶜ : Set (Eu p))) :=
    ⟨fun x => ⟨_, gmem x⟩, hgc.subtype_mk _⟩
  let ι : C(((Bset p c ρ)ᶜ : Set (Eu p)), ({qq p c ρ}ᶜ : Set (Eu p))) :=
    ⟨fun x => ⟨x.1, hBq x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hh : (ContinuousMap.id ((Bset p c ρ)ᶜ : Set (Eu p))).Homotopic (g.comp ι) := by
    refine homotopic_of_segment p _ _ fun x t h0 h1 => ?_
    show (1 - t) • x.1 + t • gf x.1 ∈ (Bset p c ρ)ᶜ
    intro hy
    set μ := (1 - t) + t * lam x.1 with hμ
    have hμ1 : 1 ≤ μ := by
      have h2 := mul_le_mul_of_nonneg_left (hlam x.1) h0
      rw [hμ]
      linarith
    have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ1
    have e : (1 - t) • x.1 + t • gf x.1 = qq p c ρ + μ • (x.1 - qq p c ρ) := by
      show (1 - t) • x.1 + t • (qq p c ρ + lam x.1 • (x.1 - qq p c ρ)) = _
      rw [hμ]
      module
    rw [e] at hy
    have h3 := convex_Bset p c ρ hqB hy (show 0 ≤ 1 - μ⁻¹ from sub_nonneg.mpr
      (inv_le_one_of_one_le₀ hμ1)) (inv_nonneg.mpr hμ0.le) (by ring)
    have e2 : (1 - μ⁻¹) • qq p c ρ + μ⁻¹ • (qq p c ρ + μ • (x.1 - qq p c ρ)) = x.1 := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hμ0.ne', one_smul]
      module
    rw [e2] at h3
    exact x.2 h3
  obtain ⟨z'', hz''⟩ := supp_le_range R _ k hz
  obtain ⟨u0', hu0'⟩ := supp_le_range R _ (k+1) hu0
  have hbu : bd R k u0' = push R k ι z'' := by
    apply push_inj (incl ({qq p c ρ}ᶜ : Set (Eu p))) Subtype.val_injective k
    rw [← push_bd, hu0', ← push_comp]
    exact hz''.symm
  have hcyc : PRel R (∅ : Set ((Bset p c ρ)ᶜ : Set (Eu p))) k z'' := by
    cases k with
    | zero => exact rel_zero _ _
    | succ m =>
      rw [rel_succ]
      have h : bd R m z'' = 0 := by
        apply push_inj (incl (Bset p c ρ)ᶜ) Subtype.val_injective m
        rw [← push_bd, hz'', bd_bd, map_zero]
      rw [h]
      exact zero_mem _
  obtain ⟨H⟩ := hh
  let H' : C(((Bset p c ρ)ᶜ : Set (Eu p)) × unitInterval, ((Bset p c ρ)ᶜ : Set (Eu p))) :=
    H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩
  obtain ⟨w, hw⟩ := chain_homotopy R H' (ContinuousMap.id _) (g.comp ι)
    (fun y => (H.apply_zero y).symm) (fun y => (H.apply_one y).symm) k z'' hcyc
  rw [push_id] at hw
  have hb : bd R k (push R (k+1) g u0' - w) = z'' := by
    rw [map_sub, push_bd, hbu, ← push_comp, hw]
    abel
  refine ⟨push R (k+1) (incl (Bset p c ρ)ᶜ) (push R (k+1) g u0' - w), push_mem_supp R _ _ _, ?_⟩
  rw [push_bd, hb]
  exact hz''

/-- Existence of a generator of `H(E, E ∖ q)` whose boundary lies in `W ∖ B`. -/
theorem exists_beta (hc : c 0 = 0) (hρ : 0 < ρ) :
    ∃ β ∈ supp R (Wset p c ρ) (p+1), bd R p β ∈ supp R (V1set p c ρ ∪ V2set p c ρ) p ∧
      IsGen R (cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β) ∧
      PRel R (Bset p c ρ)ᶜ (p+1) β := by
  have hqB : qq p c ρ ∈ Bset p c ρ := qq_mem p c ρ hc hρ
  have hBq : (Bset p c ρ)ᶜ ⊆ ({qq p c ρ}ᶜ : Set (Eu p)) := fun x hx h => by
    rw [mem_singleton_iff] at h
    exact hx (h ▸ hqB)
  obtain ⟨iso⟩ := ((ImplicitAtlas.Full.XP.local_models_proved R (p+1)).1 (qq p c ρ)).1
  have hgen : IsGen R (iso.toLinearEquiv.symm 1) := by
    have h : (fun r : R => r • iso.toLinearEquiv.symm 1) = iso.toLinearEquiv.symm := by
      funext r
      rw [← map_smul, smul_eq_mul, mul_one]
    unfold IsGen
    rw [h]
    exact iso.toLinearEquiv.symm.bijective
  obtain ⟨γ, hγ, eγ⟩ := cl_surj ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) (iso.toLinearEquiv.symm 1)
  rw [← eγ] at hgen
  obtain ⟨C0, hC0, hC0c, hγ0⟩ := compact_rel hγ
  have hεex : ∃ ε > 0, ∀ z ∈ C0, ε ≤ ‖z - qq p c ρ‖ := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hC0c.isClosed.isOpen_compl (qq p c ρ)
      (fun h => hC0 h rfl)
    refine ⟨ε, hε, fun z hz => le_of_not_lt fun h => ?_⟩
    exact hb (mem_ball_iff_norm.mpr h) hz
  obtain ⟨ε, hε, hεC⟩ := hεex
  set lam : ℝ := 4 * ρ / ε + 1 with hlam
  have hlam0 : 0 < lam := by
    have := div_pos (show 0 < 4 * ρ by linarith) hε
    rw [hlam]
    linarith
  let ψ : Eu p ≃ₜ Eu p := (Homeomorph.addRight (-(qq p c ρ))).trans
    ((Homeomorph.smulOfNeZero lam hlam0.ne').trans (Homeomorph.addRight (qq p c ρ)))
  have hψ : ∀ x, ψ x = lam • (x - qq p c ρ) + qq p c ρ := fun x => by
    show lam • (x + -(qq p c ρ)) + qq p c ρ = _
    rw [← sub_eq_add_neg]
  have hψq : ∀ x, x ∈ ({qq p c ρ}ᶜ : Set (Eu p)) ↔ ψ x ∈ ({qq p c ρ}ᶜ : Set (Eu p)) := by
    intro x
    simp only [mem_compl_iff, mem_singleton_iff, hψ]
    refine not_congr ⟨fun h => by rw [h, sub_self, smul_zero, zero_add], fun h => ?_⟩
    have h' : lam • (x - qq p c ρ) = 0 := by
      have := congrArg (fun y => y - qq p c ρ) h
      simpa using this
    rcases smul_eq_zero.mp h' with h1 | h1
    · exact absurd h1 hlam0.ne'
    · exact sub_eq_zero.mp h1
  have hψm : Set.MapsTo (⟨ψ, ψ.continuous⟩ : C(Eu p, Eu p)) {qq p c ρ}ᶜ {qq p c ρ}ᶜ :=
    fun x hx => (hψq x).mp hx
  have hb := homeo_bij (R := R) ψ _ _ hψq hψm (p+1)
  have h1 := pm_cl (R := R) (⟨ψ, ψ.continuous⟩ : C(Eu p, Eu p)) hψm hγ
  set β0 := push R (p+1) (⟨ψ, ψ.continuous⟩ : C(Eu p, Eu p)) γ with hβ0
  have hgen0 : IsGen R (cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β0) := by
    rw [← h1.2]
    exact (isGen_map R _ hb _).mpr hgen
  have hβ0B : bd R p β0 ∈ supp R (Bset p c ρ)ᶜ p := by
    rw [hβ0, push_bd]
    refine push_supp _ (A := C0) (B := (Bset p c ρ)ᶜ) (fun z hz h => ?_)
      ((rel_succ _ _ _).mp hγ0)
    have h2 := B_near p c ρ hρ _ h
    change ‖ψ z - qq p c ρ‖ < 4 * ρ at h2
    rw [hψ, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hlam0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left (hεC z hz) hlam0.le
    have h4 : lam * ε = 4 * ρ + ε := by
      rw [hlam, add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    linarith
  have hrel0 : PRel R (Bset p c ρ)ᶜ (p+1) β0 := (rel_succ _ _ _).mpr hβ0B
  let A : Set (Wset p c ρ) := incl (Wset p c ρ) ⁻¹' (Bset p c ρ)ᶜ
  have hA : Set.MapsTo (incl (Wset p c ρ)) A (Bset p c ρ)ᶜ := fun _ h => h
  have hex := emb_bij (R := R) (incl (Wset p c ρ))
    (isOpen_Wset p c ρ).isOpenEmbedding_subtypeVal (Bset p c ρ) (isCompact_Bset p c ρ).isClosed
    (fun x hx => ⟨⟨x, B_sub_W p c ρ hρ hx⟩, rfl⟩) A rfl hA (p+1)
  obtain ⟨v, hv⟩ := hex.surjective (cl R (Bset p c ρ)ᶜ (p+1) β0)
  obtain ⟨β1, hβ1, rfl⟩ := cl_surj A (p+1) v
  have h5 := pm_cl (R := R) (incl (Wset p c ρ)) hA hβ1
  set β := push R (p+1) (incl (Wset p c ρ)) β1 with hβ
  have hcl : cl R (Bset p c ρ)ᶜ (p+1) β = cl R (Bset p c ρ)ᶜ (p+1) β0 := h5.2.symm.trans hv
  refine ⟨β, push_mem_supp R _ _ _, ?_, ?_, h5.1⟩
  · rw [union_eq p c ρ hρ]
    refine supp_inter ?_ ((rel_succ _ _ _).mp h5.1)
    rw [hβ, push_bd]
    exact push_mem_supp R _ _ _
  · have e1 := rs_cl (R := R) hBq h5.1
    have e2 := rs_cl (R := R) hBq hrel0
    rw [← e1, hcl, e2]
    exact hgen0

/-- The fold lemma. -/
theorem fold_gen (hc : c 0 = 0) (hρ : 0 < ρ) :
    ∃ β ∈ supp R (Wset p c ρ) (p+1), ∃ z1 ∈ supp R (V1set p c ρ) p,
      ∃ z2 ∈ supp R (V2set p c ρ) p, bd R p β = z1 + z2 ∧
      IsGen R (cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β) ∧
      ∀ y ∈ supp R (V1set p c ρ) p, PRel R (V2set p c ρ) p y →
        ∃ t : R, ∃ s ∈ supp R (V1set p c ρ) (p+1),
          ∃ d ∈ supp R (V1set p c ρ ∩ V2set p c ρ) p, y = t • z1 + bd R p s + d := by
  have hqB : qq p c ρ ∈ Bset p c ρ := qq_mem p c ρ hc hρ
  have hBq : (Bset p c ρ)ᶜ ⊆ ({qq p c ρ}ᶜ : Set (Eu p)) := fun x hx h => by
    rw [mem_singleton_iff] at h
    exact hx (h ▸ hqB)
  have hV1 := isOpen_V1set p c ρ
  have hV2 := isOpen_V2set p c ρ
  have hV1W : V1set p c ρ ⊆ Wset p c ρ := inter_subset_left
  have hV2W : V2set p c ρ ⊆ Wset p c ρ := fun x hx => hx.2
  have hVB : V1set p c ρ ∪ V2set p c ρ ⊆ (Bset p c ρ)ᶜ := by
    rw [union_eq p c ρ hρ]
    exact inter_subset_right
  obtain ⟨β0, hβ0W, hβ0V, hgen0, hrel0⟩ := exists_beta R p c ρ hc hρ
  have hcyc : PRel R (∅ : Set (Eu p)) p (bd R p β0) := by
    cases p with
    | zero => exact rel_zero _ _
    | succ m =>
      rw [rel_succ, bd_bd]
      exact zero_mem _
  obtain ⟨z1, hz1, z2, hz2, t, ht, e⟩ := split_cyc R _ _ hV1 hV2 p _ hβ0V hcyc
  set β := β0 - t with hβ
  have htB : t ∈ supp R (Bset p c ρ)ᶜ (p+1) := supp_mono hVB _ ht
  have htW : t ∈ supp R (Wset p c ρ) (p+1) := supp_mono (union_subset hV1W hV2W) _ ht
  have hβW : β ∈ supp R (Wset p c ρ) (p+1) := sub_mem hβ0W htW
  have hbdβ : bd R p β = z1 + z2 := by
    rw [hβ, map_sub, e]
    abel
  have htq : PRel R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) t := by
    rw [rel_succ]
    exact bd_mem_supp R (supp_mono hBq _ htB)
  have hβ0q : PRel R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β0 := rel_mono hBq hrel0
  have hβq : PRel R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β := by
    rw [rel_succ, hbdβ]
    exact supp_mono (hVB.trans hBq) _ (add_mem (supp_mono subset_union_left _ hz1)
      (supp_mono subset_union_right _ hz2))
  have hclβ : cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β =
      cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β0 := by
    refine cl_eq_cl hβq hβ0q 0 ?_
    have e1 : β - β0 - bd R (p+1) 0 = -t := by rw [hβ, map_zero]; abel
    rw [e1]
    exact neg_mem (supp_mono hBq _ htB)
  have hgen : IsGen R (cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β) := by
    rw [hclβ]
    exact hgen0
  refine ⟨β, hβW, z1, hz1, z2, hz2, hbdβ, hgen, fun y hy hrel => ?_⟩
  obtain ⟨aW, haW⟩ : ∃ a : Eu p, a ∈ Wset p c ρ := ⟨c, hV1W (c_mem_V1 p c ρ hc hρ)⟩
  have hWc := convex_contract p _ (convex_Wset p c ρ hc hρ) ⟨aW, haW⟩
  obtain ⟨a2, h2c⟩ := V2_contract p c ρ hc hρ
  have huc := convex_contract p (Set.univ : Set (Eu p)) convex_univ ⟨0, mem_univ _⟩
  -- a chain of `V₂` cobounding `y` inside `W`
  obtain ⟨y2, hy2, v, hvW, hv⟩ : ∃ y2 ∈ supp R (V2set p c ρ) p,
      ∃ v ∈ supp R (Wset p c ρ) (p+1), bd R p v = y - y2 := by
    cases p with
    | zero =>
      set y2 := push R 0 (ContinuousMap.const (Eu 0) (a2 : Eu 0)) y with hy2
      have hy2V : y2 ∈ supp R (V2set 0 c ρ) 0 := by
        obtain ⟨s, hs⟩ := push_const R (a2 : Eu 0) 0 y
        rw [hy2, hs]
        refine Submodule.smul_mem _ _ (single_mem_supp R ?_ 1)
        rintro _ ⟨_, rfl⟩
        exact a2.2
      let H : C(Eu 0 × unitInterval, Eu 0) :=
        ⟨fun q => (1 - (q.2 : ℝ)) • q.1 + (q.2 : ℝ) • (a2 : Eu 0),
          ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
            continuous_fst).add ((continuous_subtype_val.comp continuous_snd).smul
            continuous_const)⟩
      obtain ⟨w, hw⟩ := chain_homotopy R H (ContinuousMap.id _)
        (ContinuousMap.const (Eu 0) (a2 : Eu 0))
        (fun z => by
          show z = (1 - (0:ℝ)) • z + (0:ℝ) • (a2 : Eu 0)
          rw [sub_zero, one_smul, zero_smul, add_zero])
        (fun z => by
          show (a2 : Eu 0) = (1 - (1:ℝ)) • z + (1:ℝ) • (a2 : Eu 0)
          rw [sub_self, zero_smul, one_smul, zero_add]) 0 y (rel_zero _ _)
      rw [push_id, ← hy2] at hw
      have hmem : y - y2 ∈ supp R (Wset 0 c ρ) 0 :=
        sub_mem (supp_mono hV1W _ hy) (supp_mono hV2W _ hy2V)
      obtain ⟨v, hv, e⟩ := bnd_in R _ ⟨aW, haW⟩ hWc 0 _ hmem
        ⟨-w, by rw [map_neg, hw]; abel⟩
      exact ⟨y2, hy2V, v, hv, e.symm⟩
    | succ m =>
      have hby : bd R m y ∈ supp R (V2set (m+1) c ρ) m := (rel_succ _ _ _).mp hrel
      obtain ⟨y2, hy2, e2⟩ := bnd_in R _ a2 h2c m _ hby ⟨y, rfl⟩
      have hmem : y - y2 ∈ supp R (Wset (m+1) c ρ) (m+1) :=
        sub_mem (supp_mono hV1W _ hy) (supp_mono hV2W _ hy2)
      obtain ⟨v, hv, e⟩ := cyc_in R _ ⟨aW, haW⟩ hWc m _ hmem
        (by rw [map_sub, ← e2, sub_self])
      exact ⟨y2, hy2, v, hv, e.symm⟩
  have hbvB : bd R p v ∈ supp R (Bset p c ρ)ᶜ p := by
    rw [hv]
    exact supp_mono hVB _ (sub_mem (supp_mono subset_union_left _ hy)
      (supp_mono subset_union_right _ hy2))
  have hvq : PRel R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) v :=
    (rel_succ _ _ _).mpr (supp_mono hBq _ hbvB)
  obtain ⟨r, hr⟩ := hgen.surjective (cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) v)
  change r • cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β = cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) v
    at hr
  set η := v - r • β with hη
  have hηW : η ∈ supp R (Wset p c ρ) (p+1) := sub_mem hvW (Submodule.smul_mem _ _ hβW)
  have hηB : bd R p η ∈ supp R (Bset p c ρ)ᶜ p := by
    rw [hη, map_sub, map_smul, hbdβ]
    exact sub_mem hbvB (Submodule.smul_mem _ _ (supp_mono hVB _
      (add_mem (supp_mono subset_union_left _ hz1) (supp_mono subset_union_right _ hz2))))
  have hηq : PRel R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) η :=
    (rel_succ _ _ _).mpr (supp_mono hBq _ hηB)
  have hη0 : cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) η = 0 := by
    have hrβ : PRel R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) (r • β) := by
      rw [rel_succ, map_smul]
      exact Submodule.smul_mem _ _ ((rel_succ _ _ _).mp hβq)
    have hsm : cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) (r • β) =
        r • cl R ({qq p c ρ}ᶜ : Set (Eu p)) (p+1) β := cl_smul r hβq
    have h := cl_add hηq hrβ
    have e1 : η + r • β = v := by rw [hη]; abel
    rw [e1, hsm, hr] at h
    exact add_left_eq_self.mp h.symm
  obtain ⟨θ0, hθ0⟩ := (cl_eq_zero_iff hηq).mp hη0
  have hu0z : bd R p (η - bd R (p+1) θ0) = bd R p η := by rw [map_sub, bd_bd, sub_zero]
  obtain ⟨u1, hu1, e1⟩ := inj_B R p c ρ hc hρ p _ hθ0 (by rw [hu0z]; exact hηB)
  rw [hu0z] at e1
  obtain ⟨θ1, _, hθ1⟩ := cyc_in R (Set.univ : Set (Eu p)) ⟨0, mem_univ _⟩ huc p (η - u1)
    (mem_supp_univ R _ _) (by rw [map_sub, e1, sub_self])
  -- excision back into `W`
  have hηu : ∃ θ ∈ supp R (Wset p c ρ) (p+2),
      η - bd R (p+1) θ ∈ supp R (Wset p c ρ ∩ (Bset p c ρ)ᶜ) (p+1) := by
    obtain ⟨η', hη'⟩ := supp_le_range R _ (p+1) hηW
    let A : Set (Wset p c ρ) := incl (Wset p c ρ) ⁻¹' (Bset p c ρ)ᶜ
    have hA : Set.MapsTo (incl (Wset p c ρ)) A (Bset p c ρ)ᶜ := fun _ h => h
    have hex := emb_bij (R := R) (incl (Wset p c ρ))
      (isOpen_Wset p c ρ).isOpenEmbedding_subtypeVal (Bset p c ρ) (isCompact_Bset p c ρ).isClosed
      (fun x hx => ⟨⟨x, B_sub_W p c ρ hρ hx⟩, rfl⟩) A rfl hA (p+1)
    have hrel' : PRel R A (p+1) η' := by
      rw [rel_succ]
      refine supp_reflect R (Wset p c ρ) (Bset p c ρ)ᶜ p _ ?_
      rw [← push_bd, hη']
      exact hηB
    have h1 := pm_cl (R := R) (incl (Wset p c ρ)) hA hrel'
    rw [hη'] at h1
    have h2 : cl R (Bset p c ρ)ᶜ (p+1) η = 0 := by
      refine (cl_eq_zero_iff ((rel_succ _ _ _).mpr hηB)).mpr ⟨θ1, ?_⟩
      have e2 : η - bd R (p+1) θ1 = u1 := by rw [← hθ1]; abel
      rw [e2]
      exact hu1
    have h3 : cl R A (p+1) η' = 0 := hex.injective (by rw [map_zero, h1.2, h2])
    obtain ⟨θ', hθ'⟩ := (cl_eq_zero_iff hrel').mp h3
    refine ⟨push R (p+2) (incl (Wset p c ρ)) θ', push_mem_supp R _ _ _, ?_⟩
    have e3 : η - bd R (p+1) (push R (p+2) (incl (Wset p c ρ)) θ') =
        push R (p+1) (incl (Wset p c ρ)) (η' - bd R (p+1) θ') := by
      rw [map_sub, hη', push_bd]
    rw [e3]
    refine supp_inter (push_mem_supp R _ _ _) (push_supp _ hA hθ')
  obtain ⟨θ, _, hθu⟩ := hηu
  set u := η - bd R (p+1) θ with hu
  rw [← union_eq p c ρ hρ] at hθu
  have hbu : bd R p u = (y - r • z1) + (-y2 - r • z2) := by
    rw [hu, map_sub, bd_bd, sub_zero, hη, map_sub, map_smul, hv, hbdβ, smul_add]
    abel
  have hx : y - r • z1 ∈ supp R (V1set p c ρ) p := sub_mem hy (Submodule.smul_mem _ _ hz1)
  have hyy : -y2 - r • z2 ∈ supp R (V2set p c ρ) p :=
    sub_mem (neg_mem hy2) (Submodule.smul_mem _ _ hz2)
  obtain ⟨sP, hsP, sQ, hsQ, τ, hτ⟩ := split_two _ _ hV1 hV2 p u hθu _ _ hx hyy hbu
  have h4 : bd R p sP + bd R p sQ = (y - r • z1) + (-y2 - r • z2) := by
    rw [← hbu, hτ, map_add, map_add, bd_bd, add_zero]
  set d := y - r • z1 - bd R p sP with hd
  have hd2 : d = bd R p sQ - (-y2 - r • z2) := by
    rw [hd, sub_eq_sub_iff_add_eq_add, ← h4]
    abel
  refine ⟨r, sP, hsP, d, supp_inter ?_ ?_, ?_⟩
  · exact sub_mem hx (bd_mem_supp R hsP)
  · rw [hd2]
    exact sub_mem (bd_mem_supp R hsQ) hyy
  · rw [hd]
    abel

end Model

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

end

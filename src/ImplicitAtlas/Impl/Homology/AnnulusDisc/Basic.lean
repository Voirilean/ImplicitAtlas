import Mathlib
import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic
import VirtualFundamentalClass.Impl.Homology.HomotopicCycleBoundary

/-!
# Rational homology of the model annulus and disc

`H₁` of an open annulus is one dimensional and `H₂` vanishes; `H₁` and `H₂` of an open disc
vanish (Hatcher, §2.2).  The annulus is cut into the complements of the two real rays; both
pieces and the two half annuli in their intersection contract along straight lines in
logarithmic coordinates, and the Mayer–Vietoris sequence does the rest.
-/

open CategoryTheory TopCat AlgebraicTopology Complex
open scoped Topology Real

noncomputable section

namespace ImplicitAtlas.Impl.Homology.AnnulusDisc

open VFC MayerVietoris

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Push-forward as a linear map. -/
def pushL (n : ℕ) (f : C(X,Y)) : HQ n X →ₗ[ℚ] HQ n Y :=
  ((rationalH n).map (X := TopCat.of X) (Y := TopCat.of Y) f).hom

theorem pushL_apply (n : ℕ) (f : C(X,Y)) (a : HQ n X) : pushL n f a = push n f a := rfl

theorem push_zero' (n : ℕ) (f : C(X,Y)) : push n f 0 = 0 := map_zero (pushL n f)

theorem push_homotopic {f g : C(X,Y)} (h : f.Homotopic g) (n : ℕ) (a : HQ n X) :
    push n f a = push n g a := by
  obtain ⟨z, hz, rfl⟩ := cls_surj a
  obtain ⟨b, hb⟩ := VFC.homotopic_cycle_boundary f g h n z (fun k hk => by
    subst hk
    exact hz)
  rw [push_cls, push_cls]
  have h0 : cls (onChains n g z - onChains n f z)
      (isCyc_sub (isCyc_map g hz) (isCyc_map f hz)) = 0 :=
    (cls_eq_zero_iff _ _).2 ⟨b, by rw [hb, add_sub_cancel_left]⟩
  rw [cls_sub _ _ (isCyc_map g hz) (isCyc_map f hz), sub_eq_zero] at h0
  exact h0.symm

/-! ### The point -/

theorem d_point (k : ℕ) (σ : C(DeltaQ (k+1), Unit)) (τ : C(DeltaQ k, Unit)) (c : ℚ) :
    (CQ Unit).d (k+1) k (simplexChain σ c) =
      (∑ j : Fin (k+2), (-1 : ℤ) ^ (j : ℕ)) • simplexChain τ c := by
  unfold simplexChain
  rw [VFC.d_single, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : σ.comp (faceMap k j) = τ := by
    ext u
  rw [h]

theorem point_chain (k : ℕ) (σ : C(DeltaQ k, Unit)) (z : (CQ Unit).X k) :
    z = simplexChain σ ((show C(DeltaQ k, Unit) →₀ ℚ from z) σ) := by
  have : Unique (C(DeltaQ k, Unit)) := ⟨⟨σ⟩, fun τ => by ext u⟩
  have h : (default : C(DeltaQ k, Unit)) = σ := rfl
  change (show C(DeltaQ k, Unit) →₀ ℚ from z) =
    Finsupp.single σ ((show C(DeltaQ k, Unit) →₀ ℚ from z) σ)
  rw [← h]
  exact Finsupp.unique_single _

theorem point_eq_zero (n : ℕ) (hn : n = 1 ∨ n = 2) (a : HQ n Unit) : a = 0 := by
  obtain ⟨z, hz, rfl⟩ := cls_surj a
  rw [cls_eq_zero_iff]
  let σ : ∀ k, C(DeltaQ k, Unit) := fun k => ContinuousMap.const _ ()
  have h3 : (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ)) = 1 := by decide
  rcases hn with rfl | rfl
  · obtain ⟨c, hc⟩ : ∃ c, z = simplexChain (σ 1) c := ⟨_, point_chain 1 (σ 1) z⟩
    refine ⟨simplexChain (σ 2) c, ?_⟩
    rw [d_point 1 (σ 2) (σ 1), h3, one_smul, hc]
  · obtain ⟨c, hc⟩ : ∃ c, z = simplexChain (σ 2) c := ⟨_, point_chain 2 (σ 2) z⟩
    have hd : (CQ Unit).d 2 1 z = 0 := hz
    rw [hc, d_point 1 (σ 2) (σ 1), h3, one_smul] at hd
    have hc0 : c = 0 := Finsupp.single_eq_zero.1 hd
    refine ⟨0, ?_⟩
    rw [map_zero, hc, hc0]
    exact (Finsupp.single_zero _).symm

/-! ### Contractible spaces -/

theorem eq_zero_of_contractible (y₀ : Y)
    (h : (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y y₀))
    (n : ℕ) (hn : n = 1 ∨ n = 2) (a : HQ n Y) : a = 0 := by
  let p : C(Y, Unit) := ContinuousMap.const Y ()
  let q : C(Unit, Y) := ContinuousMap.const Unit y₀
  have hqp : q.comp p = ContinuousMap.const Y y₀ := by
    ext y
    rfl
  have e := push_homotopic h n a
  rw [← hqp] at e
  have e2 : push n (q.comp p) a = push n q (push n p a) := push_comp n p q a
  have e3 : push n (ContinuousMap.id Y) a = a := push_id n a
  rw [e3, e2, point_eq_zero n hn (push n p a), push_zero'] at e
  exact e

theorem pathConnected_of_contractible (y₀ : Y)
    (h : (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y y₀)) : PathConnectedSpace Y := by
  obtain ⟨H⟩ := h
  have key : ∀ y : Y, Joined y y₀ := fun y =>
    ⟨{ toFun := fun t => H (t, y)
       continuous_toFun := H.continuous.comp (continuous_id.prod_mk continuous_const)
       source' := H.apply_zero y
       target' := H.apply_one y }⟩
  exact { nonempty := ⟨y₀⟩, joined := fun x y => (key x).trans (key y).symm }

theorem contractible_retract {S : Type} [TopologicalSpace S] (f : C(Y, S)) (g : C(S, Y))
    (hgf : ∀ y, g (f y) = y) (s₀ : S)
    (h : (ContinuousMap.id S).Homotopic (ContinuousMap.const S s₀)) :
    (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y (g s₀)) := by
  have e1 : g.comp ((ContinuousMap.id S).comp f) = ContinuousMap.id Y := by
    ext y
    exact hgf y
  have e2 : g.comp ((ContinuousMap.const S s₀).comp f) = ContinuousMap.const Y (g s₀) := by
    ext y
    rfl
  rw [← e1, ← e2]
  exact ContinuousMap.Homotopic.hcomp
    (ContinuousMap.Homotopic.hcomp (ContinuousMap.Homotopic.refl f) h) (ContinuousMap.Homotopic.refl g)

/-! ### Sectors of the annulus -/

/-- The part of the annulus where the argument of `x / c` lies in `J`. -/
def sector (a b : ℝ) (c : ℂ) (J : Set ℝ) : Set ℂ :=
  {x | a < ‖x‖ ∧ ‖x‖ < b ∧ x / c ∈ slitPlane ∧ arg (x / c) ∈ J}

theorem sector_contractible (a b : ℝ) (ha : 0 < a) (c : ℂ) (hc : ‖c‖ = 1) (J : Set ℝ)
    (hJ : Convex ℝ J) (hJπ : J ⊆ Set.Ioo (-π) π) (s₀ : sector a b c J) :
    (ContinuousMap.id (sector a b c J)).Homotopic
      (ContinuousMap.const (sector a b c J) s₀) := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    exact zero_ne_one hc
  let w : unitInterval × sector a b c J → ℂ := fun p =>
    (((1 - (p.1 : ℝ)) : ℝ) : ℂ) * Complex.log ((p.2 : ℂ) / c) +
      (((p.1 : ℝ)) : ℂ) * Complex.log ((s₀ : ℂ) / c)
  have hslit : ∀ x : sector a b c J, (x : ℂ) / c ∈ slitPlane := fun x => x.2.2.2.1
  have hne : ∀ x : sector a b c J, (x : ℂ) / c ≠ 0 := fun x => slitPlane_ne_zero (hslit x)
  have hnorm : ∀ x : sector a b c J, ‖(x : ℂ) / c‖ = ‖(x : ℂ)‖ := by
    intro x
    rw [norm_div, hc, div_one]
  have hre : ∀ x : sector a b c J,
      (Complex.log ((x : ℂ) / c)).re ∈ Set.Ioo (Real.log a) (Real.log b) := by
    intro x
    rw [Complex.log_re, ← Complex.norm_eq_abs, hnorm]
    exact ⟨Real.log_lt_log ha x.2.1, Real.log_lt_log (ha.trans x.2.1) x.2.2.1⟩
  have him : ∀ x : sector a b c J, (Complex.log ((x : ℂ) / c)).im ∈ J := by
    intro x
    rw [Complex.log_im]
    exact x.2.2.2.2
  have hwre : ∀ p, (w p).re ∈ Set.Ioo (Real.log a) (Real.log b) := by
    intro p
    have h := (convex_Ioo (Real.log a) (Real.log b)) (hre p.2) (hre s₀)
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))
    simpa only [w, Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul] using h
  have hwim : ∀ p, (w p).im ∈ J := by
    intro p
    have h := hJ (him p.2) (him s₀)
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))
    simpa only [w, Complex.add_im, Complex.im_ofReal_mul, smul_eq_mul] using h
  have hdiv : ∀ p, c * Complex.exp (w p) / c = Complex.exp (w p) := fun p => by
    rw [mul_div_cancel_left₀ _ hc0]
  have hb : 0 < b := by
    have h1 := s₀.2.1
    have h2 := s₀.2.2.1
    linarith
  have hmem : ∀ p, c * Complex.exp (w p) ∈ sector a b c J := by
    intro p
    have hn : ‖c * Complex.exp (w p)‖ = Real.exp (w p).re := by
      rw [norm_mul, hc, one_mul, Complex.norm_eq_abs, Complex.abs_exp]
    have hπ := hJπ (hwim p)
    have harg : arg (Complex.exp (w p)) = (w p).im := by
      rw [← Complex.log_im, Complex.log_exp hπ.1 hπ.2.le]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hn]
      exact (Real.log_lt_iff_lt_exp ha).1 (hwre p).1
    · rw [hn]
      exact (Real.lt_log_iff_exp_lt hb).1 (hwre p).2
    · rw [hdiv, Complex.mem_slitPlane_iff_arg, harg]
      exact ⟨hπ.2.ne, Complex.exp_ne_zero _⟩
    · rw [hdiv, harg]
      exact hwim p
  have hcont : Continuous w := by
    have h1 : Continuous (fun p : unitInterval × sector a b c J =>
        Complex.log ((p.2 : ℂ) / c)) :=
      ((continuous_subtype_val.comp continuous_snd).div_const c).clog (fun p => hslit p.2)
    have h2 : Continuous (fun p : unitInterval × sector a b c J => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub h2)).mul h1).add
      ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  refine ⟨{ toFun := fun p => ⟨c * Complex.exp (w p), hmem p⟩
            continuous_toFun :=
              (continuous_const.mul (Complex.continuous_exp.comp hcont)).subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    have h : w (0, x) = Complex.log ((x : ℂ) / c) := by
      simp [w]
    change c * Complex.exp (w (0, x)) = (x : ℂ)
    rw [h, Complex.exp_log (hne x), mul_div_cancel₀ _ hc0]
  · intro x
    apply Subtype.ext
    have h : w (1, x) = Complex.log ((s₀ : ℂ) / c) := by
      simp [w]
    change c * Complex.exp (w (1, x)) = (s₀ : ℂ)
    rw [h, Complex.exp_log (hne s₀), mul_div_cancel₀ _ hc0]

/-! ### The annulus -/

set_option maxHeartbeats 3200000 in
theorem annulus (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    FiniteDimensional ℚ (HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
    Module.finrank ℚ (HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 1 ∧
    Subsingleton (HQ 2 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) := by
  let A : Set ℂ := {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}
  change FiniteDimensional ℚ (HQ 1 A) ∧ Module.finrank ℚ (HQ 1 A) = 1 ∧ Subsingleton (HQ 2 A)
  let U : Set A := {x | (x : ℂ) ∈ slitPlane}
  let V : Set A := {x | -(x : ℂ) ∈ slitPlane}
  have hU : IsOpen U := isOpen_slitPlane.preimage continuous_subtype_val
  have hV : IsOpen V := isOpen_slitPlane.preimage continuous_subtype_val.neg
  have hne : ∀ x : A, (x : ℂ) ≠ 0 := by
    intro x h
    have h1 := x.2.1
    rw [h, norm_zero] at h1
    exact lt_asymm ha h1
  have hUV : U ∪ V = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases h : (x : ℂ) ∈ slitPlane
    · exact Or.inl h
    · refine Or.inr ?_
      change -(x : ℂ) ∈ slitPlane
      rw [mem_slitPlane_iff] at h ⊢
      push_neg at h
      refine Or.inl ?_
      rw [neg_re]
      rcases lt_or_eq_of_le h.1 with h1 | h1
      · linarith
      · exact absurd (Complex.ext h1 h.2 : (x : ℂ) = 0) (hne x)
  have hIoo : ∀ z : ℂ, z ∈ slitPlane → arg z ∈ Set.Ioo (-π) π := fun z hz =>
    ⟨neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) (mem_slitPlane_iff_arg.1 hz).1⟩
  -- a base point radius
  set ρ : ℝ := (a + b) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρa : a < ρ := by rw [hρ]; linarith
  have hρb : ρ < b := by rw [hρ]; linarith
  have hnρ : ‖(ρ : ℂ)‖ = ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hIρ : ‖(ρ : ℂ) * I‖ = ρ := by
    rw [norm_mul, hnρ, Complex.norm_eq_abs I, Complex.abs_I, mul_one]
  have hnIρ : ‖-((ρ : ℂ) * I)‖ = ρ := by rw [norm_neg, hIρ]
  -- contractibility of the two pieces
  have hcU : ∃ u₀ : U, (ContinuousMap.id U).Homotopic (ContinuousMap.const U u₀) := by
    have s₀mem : (ρ : ℂ) ∈ sector a b 1 (Set.Ioo (-π) π) := by
      have h1 : (ρ : ℂ) / 1 ∈ slitPlane := by
        rw [div_one]
        exact mem_slitPlane_iff.2 (Or.inl (by simpa using hρ0))
      exact ⟨by rwa [hnρ], by rwa [hnρ], h1, hIoo _ h1⟩
    let f : C(U, sector a b 1 (Set.Ioo (-π) π)) :=
      ⟨fun y => ⟨(y.1 : ℂ), y.1.2.1, y.1.2.2, by
          rw [div_one]
          exact y.2, by
          rw [div_one]
          exact hIoo _ y.2⟩,
        by fun_prop⟩
    let g : C(sector a b 1 (Set.Ioo (-π) π), U) :=
      ⟨fun x => ⟨⟨(x : ℂ), x.2.1, x.2.2.1⟩, by
          change (x : ℂ) ∈ slitPlane
          simpa using x.2.2.2.1⟩, by fun_prop⟩
    exact ⟨_, contractible_retract f g (fun _ => rfl) ⟨_, s₀mem⟩
      (sector_contractible a b ha 1 norm_one _ (convex_Ioo _ _) subset_rfl _)⟩
  have hcV : ∃ v₀ : V, (ContinuousMap.id V).Homotopic (ContinuousMap.const V v₀) := by
    have s₀mem : -(ρ : ℂ) ∈ sector a b (-1) (Set.Ioo (-π) π) := by
      have h1 : -(ρ : ℂ) / (-1) ∈ slitPlane := by
        rw [neg_div_neg_eq, div_one]
        exact mem_slitPlane_iff.2 (Or.inl (by simpa using hρ0))
      exact ⟨by rwa [norm_neg, hnρ], by rwa [norm_neg, hnρ], h1, hIoo _ h1⟩
    have e : ∀ z : ℂ, z / (-1) = -z := fun z => by rw [div_neg, div_one]
    let f : C(V, sector a b (-1) (Set.Ioo (-π) π)) :=
      ⟨fun y => ⟨(y.1 : ℂ), y.1.2.1, y.1.2.2, by
          rw [e]
          exact y.2, by
          rw [e]
          exact hIoo _ y.2⟩,
        by fun_prop⟩
    let g : C(sector a b (-1) (Set.Ioo (-π) π), V) :=
      ⟨fun x => ⟨⟨(x : ℂ), x.2.1, x.2.2.1⟩, by
          change -(x : ℂ) ∈ slitPlane
          have h := x.2.2.2.1
          rwa [e] at h⟩, by fun_prop⟩
    exact ⟨_, contractible_retract f g (fun _ => rfl) ⟨_, s₀mem⟩
      (sector_contractible a b ha (-1) (by rw [norm_neg, norm_one]) _ (convex_Ioo _ _)
        subset_rfl _)⟩
  -- the two halves of the intersection
  let W : Bool → Set ↥(U ∩ V) := fun s =>
    cond s {y | 0 < (y.1 : ℂ).im} {y | (y.1 : ℂ).im < 0}
  have hcim : Continuous (fun y : ↥(U ∩ V) => (y.1 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hW : ∀ s, IsOpen (W s) := by
    intro s
    cases s
    · exact isOpen_lt hcim continuous_const
    · exact isOpen_lt continuous_const hcim
  have hWd : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hi hj
    cases i <;> cases j <;> first
      | exact hij rfl
      | exact lt_asymm (show (y.1 : ℂ).im < 0 from hi) (show 0 < (y.1 : ℂ).im from hj)
      | exact lt_asymm (show 0 < (y.1 : ℂ).im from hi) (show (y.1 : ℂ).im < 0 from hj)
  have hWc : (⋃ s, W s) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ?_
    rcases lt_trichotomy (y.1 : ℂ).im 0 with h | h | h
    · exact ⟨false, h⟩
    · exfalso
      have h1 : (y.1 : ℂ) ∈ slitPlane := y.2.1
      have h2 : -(y.1 : ℂ) ∈ slitPlane := y.2.2
      rw [mem_slitPlane_iff] at h1 h2
      rw [neg_re, neg_im, h, neg_zero] at h2
      have h3 : 0 < (y.1 : ℂ).re := h1.resolve_right (by rw [h]; exact fun h => h rfl)
      have h4 : 0 < -(y.1 : ℂ).re := h2.resolve_right (fun h => h rfl)
      linarith
    · exact ⟨true, h⟩
  have hcW : ∀ s, ∃ w₀ : W s, (ContinuousMap.id (W s)).Homotopic
      (ContinuousMap.const (W s) w₀) := by
    intro s
    -- the argument interval and the base point of the half
    have key : ∀ (J : Set ℝ) (hJ : Convex ℝ J) (hJπ : J ⊆ Set.Ioo (-π) π) (z₀ : ℂ)
        (hz₀ : z₀ ∈ sector a b 1 J)
        (hJim : ∀ z : ℂ, z ∈ slitPlane → arg z ∈ J → z ∈ slitPlane ∧ -z ∈ slitPlane)
        (hf : ∀ y : W s, ((y.1.1 : A) : ℂ) ∈ sector a b 1 J)
        (hg : ∀ (x : sector a b 1 J) (h : (⟨(x : ℂ), x.2.1, x.2.2.1⟩ : A) ∈ U ∩ V),
          (⟨⟨(x : ℂ), x.2.1, x.2.2.1⟩, h⟩ : ↥(U ∩ V)) ∈ W s),
        ∃ w₀ : W s, (ContinuousMap.id (W s)).Homotopic (ContinuousMap.const (W s) w₀) := by
      intro J hJ hJπ z₀ hz₀ hJim hf hg
      have hUVx : ∀ x : sector a b 1 J, (⟨(x : ℂ), x.2.1, x.2.2.1⟩ : A) ∈ U ∩ V := by
        intro x
        have h1 := x.2.2.2.1
        have h2 := x.2.2.2.2
        rw [div_one] at h1 h2
        exact hJim _ h1 h2
      let f : C(W s, sector a b 1 J) :=
        ⟨fun y => ⟨_, hf y⟩, by fun_prop⟩
      let g : C(sector a b 1 J, W s) :=
        ⟨fun x => ⟨⟨⟨(x : ℂ), x.2.1, x.2.2.1⟩, hUVx x⟩, hg x (hUVx x)⟩,
          by fun_prop⟩
      exact ⟨_, contractible_retract f g (fun _ => rfl) ⟨z₀, hz₀⟩
        (sector_contractible a b ha 1 norm_one J hJ hJπ _)⟩
    have harg_pos : ∀ z : ℂ, 0 < z.im → arg z ∈ Set.Ioo 0 π := by
      intro z hz
      refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hz.le) ?_,
        lt_of_le_of_ne (arg_le_pi z) ?_⟩
      · intro h
        exact hz.ne' (arg_eq_zero_iff.1 h.symm).2
      · intro h
        exact hz.ne' (arg_eq_pi_iff.1 h).2
    have harg_neg : ∀ z : ℂ, z.im < 0 → arg z ∈ Set.Ioo (-π) 0 := fun z hz =>
      ⟨neg_pi_lt_arg z, arg_neg_iff.2 hz⟩
    have him_ne : ∀ z : ℂ, z.im ≠ 0 → z ∈ slitPlane ∧ -z ∈ slitPlane := by
      intro z hz
      exact ⟨mem_slitPlane_iff.2 (Or.inr hz),
        mem_slitPlane_iff.2 (Or.inr (by rwa [neg_im, neg_ne_zero]))⟩
    have hsub1 : Set.Ioo 0 π ⊆ Set.Ioo (-π) π :=
      Set.Ioo_subset_Ioo_left (neg_nonpos.2 Real.pi_pos.le)
    have hsub2 : Set.Ioo (-π) 0 ⊆ Set.Ioo (-π) π := Set.Ioo_subset_Ioo_right Real.pi_pos.le
    cases s
    · have hIim : (-((ρ : ℂ) * I)).im < 0 := by simpa using hρ0
      have hz₀ : -((ρ : ℂ) * I) ∈ sector a b 1 (Set.Ioo (-π) 0) := by
        refine ⟨by rwa [hnIρ], by rwa [hnIρ], ?_, ?_⟩
        · rw [div_one]
          exact (him_ne _ hIim.ne).1
        · rw [div_one]
          exact harg_neg _ hIim
      refine key _ (convex_Ioo _ _) hsub2 _ hz₀ (fun z _ h => him_ne z ?_) (fun y => ?_)
        (fun x h => ?_)
      · exact (arg_neg_iff.1 h.2).ne
      · have hy : ((y.1.1 : A) : ℂ).im < 0 := y.2
        refine ⟨y.1.1.2.1, y.1.1.2.2, ?_, ?_⟩
        · rw [div_one]
          exact (him_ne _ hy.ne).1
        · rw [div_one]
          exact harg_neg _ hy
      · have h2 := x.2.2.2.2
        rw [div_one] at h2
        exact arg_neg_iff.1 h2.2
    · have hIim : 0 < ((ρ : ℂ) * I).im := by simpa using hρ0
      have hz₀ : (ρ : ℂ) * I ∈ sector a b 1 (Set.Ioo 0 π) := by
        refine ⟨by rwa [hIρ], by rwa [hIρ], ?_, ?_⟩
        · rw [div_one]
          exact (him_ne _ hIim.ne').1
        · rw [div_one]
          exact harg_pos _ hIim
      have hpos : ∀ z : ℂ, z ∈ slitPlane → arg z ∈ Set.Ioo 0 π → 0 < z.im := by
        intro z _ h
        have h0 : 0 ≤ z.im := arg_nonneg_iff.1 h.1.le
        refine lt_of_le_of_ne h0 fun e => ?_
        rcases le_or_lt 0 z.re with hr | hr
        · exact h.1.ne' (arg_eq_zero_iff.2 ⟨hr, e.symm⟩)
        · exact h.2.ne (arg_eq_pi_iff.2 ⟨hr, e.symm⟩)
      refine key _ (convex_Ioo _ _) hsub1 _ hz₀ (fun z hz h => him_ne z (hpos z hz h).ne')
        (fun y => ?_) (fun x h => ?_)
      · have hy : 0 < ((y.1.1 : A) : ℂ).im := y.2
        refine ⟨y.1.1.2.1, y.1.1.2.2, ?_, ?_⟩
        · rw [div_one]
          exact (him_ne _ hy.ne').1
        · rw [div_one]
          exact harg_pos _ hy
      · have h1 := x.2.2.2.1
        have h2 := x.2.2.2.2
        rw [div_one] at h1 h2
        exact hpos _ h1 h2
  -- homology of the pieces
  obtain ⟨u₀, hu⟩ := hcU
  obtain ⟨v₀, hv⟩ := hcV
  have hU0 : ∀ n, (n = 1 ∨ n = 2) → ∀ x : HQ n U, x = 0 := fun n hn x =>
    eq_zero_of_contractible u₀ hu n hn x
  have hV0 : ∀ n, (n = 1 ∨ n = 2) → ∀ x : HQ n V, x = 0 := fun n hn x =>
    eq_zero_of_contractible v₀ hv n hn x
  have hbeta : ∀ n, (n + 1 = 1 ∨ n + 1 = 2) → ∀ x : HQ (n+1) A,
      MayerVietoris.δ hU hV hUV n x = 0 → x = 0 := by
    intro n hn x hx
    obtain ⟨p, hp⟩ := (exact_beta_δ hU hV hUV n x).1 hx
    rw [← hp]
    change push (n+1) (MayerVietoris.incl U) p.1 - push (n+1) (MayerVietoris.incl V) p.2 = 0
    rw [hU0 _ hn p.1, hV0 _ hn p.2, push_zero', push_zero', sub_zero]
  -- the intersection
  have hinter : ∀ n, Function.Bijective (fun c : ∀ s, HQ n (W s) =>
      ∑ s, push n (MayerVietoris.incl (W s)) (c s)) := fun n => disjoint_bijective W hW hWd hWc n
  have h1inter : ∀ x : HQ 1 ↥(U ∩ V), x = 0 := by
    intro x
    obtain ⟨c, rfl⟩ := (hinter 1).2 x
    refine Finset.sum_eq_zero fun s _ => ?_
    obtain ⟨w₀, hw⟩ := hcW s
    rw [eq_zero_of_contractible w₀ hw 1 (Or.inl rfl) (c s), push_zero']
  have h2A : Subsingleton (HQ 2 A) := by
    refine ⟨fun x y => ?_⟩
    have h : ∀ x : HQ 2 A, x = 0 := fun x => hbeta 1 (Or.inr rfl) x (h1inter _)
    rw [h x, h y]
  -- degree zero
  have hW0 : ∀ s, FiniteDimensional ℚ (HQ 0 (W s)) ∧ Module.finrank ℚ (HQ 0 (W s)) = 1 := by
    intro s
    obtain ⟨w₀, hw⟩ := hcW s
    have := pathConnected_of_contractible w₀ hw
    exact pathConnected_H0
  have hUfr : FiniteDimensional ℚ (HQ 0 U) ∧ Module.finrank ℚ (HQ 0 U) = 1 := by
    have := pathConnected_of_contractible u₀ hu
    exact pathConnected_H0
  have hVfr : FiniteDimensional ℚ (HQ 0 V) ∧ Module.finrank ℚ (HQ 0 V) = 1 := by
    have := pathConnected_of_contractible v₀ hv
    exact pathConnected_H0
  have hAfr : FiniteDimensional ℚ (HQ 0 A) ∧ Module.finrank ℚ (HQ 0 A) = 1 := by
    have hA : IsPathConnected A := by
      let S : Set ℂ := Complex.reLm ⁻¹' Set.Ioo (Real.log a) (Real.log b)
      have hS : Convex ℝ S := (convex_Ioo _ _).linear_preimage Complex.reLm
      have hSne : S.Nonempty := by
        refine ⟨(Real.log ρ : ℂ), ?_⟩
        change (Real.log ρ : ℂ).re ∈ Set.Ioo (Real.log a) (Real.log b)
        rw [Complex.ofReal_re]
        exact ⟨Real.log_lt_log ha hρa, Real.log_lt_log hρ0 hρb⟩
      have himg : Complex.exp '' S = A := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' : w.re ∈ Set.Ioo (Real.log a) (Real.log b) := hw
          have hn : ‖Complex.exp w‖ = Real.exp w.re := by
            rw [Complex.norm_eq_abs, Complex.abs_exp]
          refine ⟨?_, ?_⟩
          · rw [hn]
            exact (Real.log_lt_iff_lt_exp ha).1 hw'.1
          · rw [hn]
            exact (Real.lt_log_iff_exp_lt (ha.trans hab)).1 hw'.2
        · intro hz
          have hz0 : z ≠ 0 := hne ⟨z, hz⟩
          refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
          change (Complex.log z).re ∈ Set.Ioo (Real.log a) (Real.log b)
          rw [Complex.log_re, ← Complex.norm_eq_abs]
          exact ⟨Real.log_lt_log ha hz.1, Real.log_lt_log (ha.trans hz.1) hz.2⟩
      rw [← himg]
      exact (hS.isPathConnected hSne).image Complex.continuous_exp
    have := isPathConnected_iff_pathConnectedSpace.1 hA
    exact pathConnected_H0
  have hIfin : FiniteDimensional ℚ (HQ 0 ↥(U ∩ V)) ∧
      Module.finrank ℚ (HQ 0 ↥(U ∩ V)) = 2 := by
    let Φ : (∀ s, HQ 0 (W s)) →ₗ[ℚ] HQ 0 ↥(U ∩ V) :=
      ∑ s, (pushL 0 (MayerVietoris.incl (W s))).comp (LinearMap.proj s)
    have hΦ : ∀ c, Φ c = ∑ s, push 0 (MayerVietoris.incl (W s)) (c s) := by
      intro c
      simp only [Φ, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, pushL_apply]
    have hbij : Function.Bijective Φ := by
      have h : (Φ : (∀ s, HQ 0 (W s)) → HQ 0 ↥(U ∩ V)) =
          fun c => ∑ s, push 0 (MayerVietoris.incl (W s)) (c s) := funext hΦ
      rw [h]
      exact hinter 0
    let E := LinearEquiv.ofBijective Φ hbij
    have hfin : ∀ s, FiniteDimensional ℚ (HQ 0 (W s)) := fun s => (hW0 s).1
    refine ⟨LinearEquiv.finiteDimensional E, ?_⟩
    rw [← E.finrank_eq, Module.finrank_pi_fintype]
    simp [(hW0 _).2]
  have := hUfr.1
  have := hVfr.1
  have := hAfr.1
  have := hIfin.1
  -- the maps in degree zero
  let α : HQ 0 ↥(U ∩ V) →ₗ[ℚ] HQ 0 U × HQ 0 V :=
    (pushL 0 (jl U V)).prod (pushL 0 (jr U V))
  let β : HQ 0 U × HQ 0 V →ₗ[ℚ] HQ 0 A :=
    (pushL 0 (MayerVietoris.incl U)).comp (LinearMap.fst ℚ _ _) - (pushL 0 (MayerVietoris.incl V)).comp (LinearMap.snd ℚ _ _)
  have hβsurj : LinearMap.range β = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact surj_zero hU hV hUV
  have hex1 : LinearMap.ker β = LinearMap.range α := by
    ext p
    exact exact_alpha_beta hU hV hUV 0 p
  have hex2 : LinearMap.ker α = LinearMap.range (MayerVietoris.δ hU hV hUV 0) := by
    ext p
    exact exact_δ_alpha hU hV hUV 0 p
  have hδinj : Function.Injective (MayerVietoris.δ hU hV hUV 0) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun x hx => hbeta 0 (Or.inl rfl) x hx
  have h1 := LinearMap.finrank_range_add_finrank_ker β
  have h2 := LinearMap.finrank_range_add_finrank_ker α
  rw [hβsurj, finrank_top, hex1, Module.finrank_prod, hUfr.2, hVfr.2, hAfr.2] at h1
  rw [hex2, LinearMap.finrank_range_of_inj hδinj, hIfin.2] at h2
  have h3 : Module.finrank ℚ (HQ (0+1) A) = 1 := by
    have h4 : Module.finrank ℚ (LinearMap.range α) = 1 := by omega
    rw [h4] at h2
    exact Nat.add_left_cancel h2
  exact ⟨FiniteDimensional.of_injective _ hδinj, h3, h2A⟩

/-! ### The disc -/

theorem disc (r : ℝ) (hr : 0 < r) :
    Subsingleton (HQ 1 (Metric.ball (0:ℂ) r)) ∧ Subsingleton (HQ 2 (Metric.ball (0:ℂ) r)) := by
  let c₀ : Metric.ball (0:ℂ) r := ⟨0, Metric.mem_ball_self hr⟩
  have hmem : ∀ p : unitInterval × Metric.ball (0:ℂ) r,
      (1 - (p.1 : ℝ)) • (p.2 : ℂ) ∈ Metric.ball (0:ℂ) r := by
    intro p
    have h := (convex_ball (0:ℂ) r) p.2.2 (Metric.mem_ball_self hr)
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))
    simpa using h
  have hc : (ContinuousMap.id (Metric.ball (0:ℂ) r)).Homotopic
      (ContinuousMap.const _ c₀) := by
    refine ⟨{ toFun := fun p => ⟨_, hmem p⟩
              continuous_toFun := ((continuous_const.sub
                (continuous_subtype_val.comp continuous_fst)).smul
                  (continuous_subtype_val.comp continuous_snd)).subtype_mk _
              map_zero_left := fun x => Subtype.ext (by simp)
              map_one_left := fun x => Subtype.ext (by simp [c₀]) }⟩
  have h : ∀ n, (n = 1 ∨ n = 2) → Subsingleton (HQ n (Metric.ball (0:ℂ) r)) := fun n hn =>
    ⟨fun x y => by
      rw [eq_zero_of_contractible c₀ hc n hn x, eq_zero_of_contractible c₀ hc n hn y]⟩
  exact ⟨h 1 (Or.inl rfl), h 2 (Or.inr rfl)⟩

theorem annulus_disc :
  (∀ a b : ℝ, 0 < a → a < b →
    FiniteDimensional ℚ (VFC.HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
    Module.finrank ℚ (VFC.HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 1 ∧
    Subsingleton (VFC.HQ 2 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b})) ∧
  (∀ r : ℝ, 0 < r →
    Subsingleton (VFC.HQ 1 (Metric.ball (0:ℂ) r)) ∧
    Subsingleton (VFC.HQ 2 (Metric.ball (0:ℂ) r))) :=
  ⟨annulus, disc⟩

end ImplicitAtlas.Impl.Homology.AnnulusDisc

end

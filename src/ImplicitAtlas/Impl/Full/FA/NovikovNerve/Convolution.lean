/-
FA07 (proofs) · Pardon Def. 7.7.2 (p. 69): finiteness of the convolution, i.e. the closure of
`R[[H]]` under convolution, of `R[[P]]` under the `R[[H]]`-action, and the grading of the product.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.FA.NovikovNerve

noncomputable section
namespace ImplicitAtlas.Full.FA

section

variable {H : Type*} [Group H] {R : Type*} [Semiring R] {P : Type*} [MulAction H P]

/-- A nonzero coefficient of `c · x` comes from a nonzero term `c_g x_{g⁻¹ p}`. -/
theorem exists_of_novikovAct_ne_zero {c : H → R} {x : P → R} {p : P}
    (h : novikovAct c x p ≠ 0) : ∃ g : H, c g ≠ 0 ∧ x (g⁻¹ • p) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply h
  unfold novikovAct
  apply finsum_eq_zero_of_forall_eq_zero
  intro g
  by_cases hc : c g = 0
  · simp [hc]
  · simp [hcon g hc]

/-- `R[[P]]` is stable under the action of `R[[H]]`: the two finiteness conditions of
Def. 7.7.2 hold for `c · x` (condition (ii) uses the lower bound on the support of `c` and `x`). -/
theorem novikovActClosed {Γ : GradedActionGroup H} (Q : GradedActionSet Γ P) :
    NovikovActClosed R Q := by
  intro c hc x hx
  obtain ⟨mc, hmc⟩ := exists_lowerBound hc.2
  obtain ⟨mx, hmx⟩ := exists_lowerBound hx.2
  refine ⟨?_, fun M => ?_⟩
  · refine (Set.Finite.image2 (· + ·) hc.1 hx.1).subset ?_
    rintro n ⟨p, hp, rfl⟩
    obtain ⟨g, hg1, hg2⟩ := exists_of_novikovAct_ne_zero hp
    refine ⟨Γ.gr g, ⟨g, hg1, rfl⟩, Q.gr (g⁻¹ • p), ⟨_, hg2, rfl⟩, ?_⟩
    show Γ.gr g + Q.gr (g⁻¹ • p) = Q.gr p
    rw [← Q.gr_smul, smul_inv_smul]
  · refine (Set.Finite.image2 (· • ·) (hc.2 (M - mx)) (hx.2 (M - mc))).subset ?_
    rintro p ⟨hp, hpM⟩
    obtain ⟨g, hg1, hg2⟩ := exists_of_novikovAct_ne_zero hp
    have hap : Q.a p = Γ.a g + Q.a (g⁻¹ • p) := by
      rw [← Q.a_smul, smul_inv_smul]
    have h1 := hmc g hg1
    have h2 := hmx _ hg2
    refine ⟨g, ⟨hg1, ?_⟩, g⁻¹ • p, ⟨hg2, ?_⟩, smul_inv_smul g p⟩
    · linarith
    · linarith

/-- `H` acts on itself by left multiplication, freely, compatibly with `gr` and `a`. -/
def GradedActionGroup.selfSet (Γ : GradedActionGroup H) : GradedActionSet Γ H where
  gr := Γ.gr
  a := Γ.a
  gr_smul := Γ.gr_mul
  a_smul := Γ.a_mul
  free h p hp := by
    have := congrArg (· * p⁻¹) (show h * p = p from hp)
    simpa using this

/-- `R[[H]]` is closed under convolution (Pardon p. 69: "`R[[T]]` is a graded ring"). -/
theorem novikovConvClosed (Γ : GradedActionGroup H) : NovikovConvClosed R Γ :=
  fun c hc d hd => novikovActClosed (R := R) Γ.selfSet c hc d hd

/-- Degrees add under convolution. -/
theorem novikovConvGraded (Γ : GradedActionGroup H) : NovikovConvGraded R Γ := by
  intro m n c d hc hcm hd hdn t ht
  by_contra hne
  obtain ⟨g, hg1, hg2⟩ := exists_of_novikovAct_ne_zero (P := H) hne
  have h1 : Γ.gr g = m := by
    by_contra h
    exact hg1 (hcm g h)
  have h2 : Γ.gr (g⁻¹ * t) = n := by
    by_contra h
    exact hg2 (hdn _ h)
  apply ht
  have : t = g * (g⁻¹ * t) := by group
  rw [this, Γ.gr_mul, h1, h2]


/-! ### Ring and module axioms -/

variable {Γ : GradedActionGroup H}

/-- The single term `g ↦ c_g x_{g⁻¹ p}` has finite support. -/
theorem finite_support_act_term (Q : GradedActionSet Γ P) {c : H → R} {x : P → R}
    (hc : c ∈ novikovSeries (R := R) Γ.gr Γ.a) (hx : x ∈ novikovSeries (R := R) Q.gr Q.a)
    (p : P) : (Function.support fun g : H => c g * x (g⁻¹ • p)).Finite := by
  obtain ⟨mx, hmx⟩ := exists_lowerBound hx.2
  refine (hc.2 (Q.a p - mx + 1)).subset ?_
  intro g hg
  have hg1 : c g ≠ 0 := left_ne_zero_of_mul hg
  have hg2 : x (g⁻¹ • p) ≠ 0 := right_ne_zero_of_mul hg
  have hap : Q.a p = Γ.a g + Q.a (g⁻¹ • p) := by rw [← Q.a_smul, smul_inv_smul]
  have := hmx _ hg2
  exact ⟨hg1, by linarith⟩

/-- The pair terms `(h, k) ↦ c_h d_k x_{(hk)⁻¹ p}` have finite support. -/
theorem finite_support_pair (Q : GradedActionSet Γ P) {c d : H → R} {x : P → R}
    (hc : c ∈ novikovSeries (R := R) Γ.gr Γ.a) (hd : d ∈ novikovSeries (R := R) Γ.gr Γ.a)
    (hx : x ∈ novikovSeries (R := R) Q.gr Q.a) (p : P) :
    (Function.support fun hk : H × H => c hk.1 * d hk.2 * x ((hk.1 * hk.2)⁻¹ • p)).Finite := by
  obtain ⟨mc, hmc⟩ := exists_lowerBound hc.2
  obtain ⟨md, hmd⟩ := exists_lowerBound hd.2
  obtain ⟨mx, hmx⟩ := exists_lowerBound hx.2
  refine ((hc.2 (Q.a p - md - mx + 1)).prod (hd.2 (Q.a p - mc - mx + 1))).subset ?_
  rintro ⟨h, k⟩ hk
  have h12 : c h * d k ≠ 0 := left_ne_zero_of_mul hk
  have h1 : c h ≠ 0 := left_ne_zero_of_mul h12
  have h2 : d k ≠ 0 := right_ne_zero_of_mul h12
  have h3 : x ((h * k)⁻¹ • p) ≠ 0 := right_ne_zero_of_mul hk
  have hap : Q.a p = Γ.a h + Γ.a k + Q.a ((h * k)⁻¹ • p) := by
    rw [← Γ.a_mul, ← Q.a_smul, smul_inv_smul]
  have e1 := hmc h h1
  have e2 := hmd k h2
  have e3 := hmx _ h3
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

/-- Associativity of the action `(c * d) · x = c · (d · x)` on `R[[P]]`. -/
theorem novikovAct_assoc (Q : GradedActionSet Γ P) {c d : H → R} {x : P → R}
    (hc : c ∈ novikovSeries (R := R) Γ.gr Γ.a) (hd : d ∈ novikovSeries (R := R) Γ.gr Γ.a)
    (hx : x ∈ novikovSeries (R := R) Q.gr Q.a) :
    novikovAct (novikovConv c d) x = novikovAct c (novikovAct d x) := by
  funext p
  obtain ⟨T, hTdef⟩ : ∃ T : H × H → R,
      T = fun hk => c hk.1 * d hk.2 * x ((hk.1 * hk.2)⁻¹ • p) := ⟨_, rfl⟩
  have hT : (Function.support T).Finite := by
    rw [hTdef]; exact finite_support_pair Q hc hd hx p
  have hR : novikovAct c (novikovAct d x) p = ∑ᶠ hk : H × H, T hk := by
    rw [finsum_curry T hT]
    unfold novikovAct
    refine finsum_congr fun h => ?_
    rw [mul_finsum _ _ (finite_support_act_term Q hd hx (h⁻¹ • p))]
    refine finsum_congr fun k => ?_
    simp only [hTdef, mul_assoc, mul_inv_rev, mul_smul]
  have hL : novikovAct (novikovConv c d) x p = ∑ᶠ hk : H × H, T hk := by
    let e : H × H ≃ H × H :=
      { toFun := fun gh => (gh.2, gh.2⁻¹ * gh.1)
        invFun := fun hk => (hk.1 * hk.2, hk.1)
        left_inv := fun gh => by simp
        right_inv := fun hk => by simp }
    have hTe : ∀ gh : H × H, T (e gh) = c gh.2 * d (gh.2⁻¹ * gh.1) * x (gh.1⁻¹ • p) := by
      rintro ⟨g, h⟩
      simp [hTdef, e]
    have hsupp : (Function.support fun gh : H × H => T (e gh)).Finite := by
      have : (Function.support fun gh : H × H => T (e gh)) = e ⁻¹' Function.support T := by
        ext; simp [Function.mem_support]
      rw [this]
      exact hT.preimage e.injective.injOn
    rw [← finsum_comp_equiv e (f := T), finsum_curry (fun gh => T (e gh)) hsupp]
    unfold novikovAct novikovConv
    refine finsum_congr fun g => ?_
    have hs : (Function.support fun h : H => c h * d (h⁻¹ * g)).Finite :=
      finite_support_act_term (P := H) Γ.selfSet hc hd g
    rw [finsum_mul _ _ hs]
    refine finsum_congr fun h => ?_
    exact (hTe (g, h)).symm
  exact hL.trans hR.symm

/-- `1 · x = x`. -/
theorem novikovAct_one (x : P → R) : novikovAct (novikovOne : H → R) x = x := by
  funext p
  unfold novikovAct novikovOne
  rw [finsum_eq_single _ (1 : H)]
  · simp
  · intro h hh
    simp [hh]

/-- `c · 1 = c` for the convolution. -/
theorem novikovConv_one (c : H → R) : novikovConv c (novikovOne : H → R) = c := by
  funext t
  unfold novikovConv novikovOne
  rw [finsum_eq_single _ t]
  · simp
  · intro g hg
    have : g⁻¹ * t ≠ 1 := fun h => hg (inv_mul_eq_one.mp h)
    simp [this]


/-- Additivity in `x`. -/
theorem novikovAct_add_right (Q : GradedActionSet Γ P) {c : H → R} {x y : P → R}
    (hc : c ∈ novikovSeries (R := R) Γ.gr Γ.a) (hx : x ∈ novikovSeries (R := R) Q.gr Q.a)
    (hy : y ∈ novikovSeries (R := R) Q.gr Q.a) :
    novikovAct c (x + y) = novikovAct c x + novikovAct c y := by
  funext p
  simp only [novikovAct, Pi.add_apply, mul_add]
  exact finsum_add_distrib (finite_support_act_term Q hc hx p) (finite_support_act_term Q hc hy p)

/-- Additivity in `c`. -/
theorem novikovAct_add_left (Q : GradedActionSet Γ P) {c d : H → R} {x : P → R}
    (hc : c ∈ novikovSeries (R := R) Γ.gr Γ.a) (hd : d ∈ novikovSeries (R := R) Γ.gr Γ.a)
    (hx : x ∈ novikovSeries (R := R) Q.gr Q.a) :
    novikovAct (c + d) x = novikovAct c x + novikovAct d x := by
  funext p
  simp only [novikovAct, Pi.add_apply, add_mul]
  exact finsum_add_distrib (finite_support_act_term Q hc hx p) (finite_support_act_term Q hd hx p)

/-- `R[[P]]` is a left `R[[H]]`-module for the convolution action. -/
theorem novikovModuleAxioms (Q : GradedActionSet Γ P) : NovikovModuleAxioms R Q :=
  ⟨fun _ hc _ hd _ hx => novikovAct_assoc Q hc hd hx,
   fun x _ => novikovAct_one x,
   fun _ hc _ hx _ hy => novikovAct_add_right Q hc hx hy,
   fun _ hc _ hd _ hx => novikovAct_add_left Q hc hd hx⟩

/-- The convolution on `R[[H]]` is associative, unital and distributive. -/
theorem novikovConvRingAxioms (Γ : GradedActionGroup H) : NovikovConvRingAxioms R Γ :=
  ⟨fun _ hc _ hd _ he => novikovAct_assoc (P := H) Γ.selfSet hc hd he,
   fun c _ => ⟨novikovAct_one (P := H) c, novikovConv_one c⟩,
   fun _ hc _ hd _ he => ⟨novikovAct_add_right (P := H) Γ.selfSet hc hd he,
     novikovAct_add_left (P := H) Γ.selfSet hc hd he⟩⟩

/-- The unit `δ₁` lies in `R[[H]]` (its support is `{1}`). -/
theorem novikovOne_mem (Γ : GradedActionGroup H) :
    (novikovOne : H → R) ∈ novikovSeries (R := R) Γ.gr Γ.a := by
  classical
  refine ⟨(Set.finite_singleton (Γ.gr 1)).subset ?_, fun M => (Set.finite_singleton (1 : H)).subset ?_⟩
  · rintro n ⟨t, ht, rfl⟩
    have : t = 1 := by
      by_contra h
      exact ht (by simp [novikovOne, h])
    simp [this]
  · rintro t ⟨ht, -⟩
    by_contra h
    exact ht (by simp [novikovOne, show t ≠ 1 from h])

end

/-! ### The convolution ring `R[[H]]` -/

/-- The Novikov (graded completion) group ring `R[[H]]` of Def. 7.7.2: the `R`-submodule of
formal sums satisfying the two finiteness conditions, with convolution as product. -/
abbrev NovikovRing (R : Type*) [Semiring R] {H : Type*} [Group H] (Γ : GradedActionGroup H) :=
  ↥(novikovSubmodule R Γ.gr Γ.a)

namespace NovikovRing

variable {H : Type*} [Group H] {R : Type*} [Semiring R] (Γ : GradedActionGroup H)

instance : Mul (NovikovRing R Γ) :=
  ⟨fun c d => ⟨novikovConv (c : H → R) d, novikovConvClosed Γ _ c.2 _ d.2⟩⟩

instance : One (NovikovRing R Γ) := ⟨⟨novikovOne, novikovOne_mem Γ⟩⟩

theorem coe_mul (c d : NovikovRing R Γ) :
    ((c * d : NovikovRing R Γ) : H → R) = novikovConv (c : H → R) d := rfl

theorem coe_one : (((1 : NovikovRing R Γ)) : H → R) = novikovOne := rfl

/-- `R[[H]]` is a semiring under convolution (Pardon p. 69). -/
instance instSemiring : Semiring (NovikovRing R Γ) :=
  { (inferInstance : AddCommMonoid (NovikovRing R Γ)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun a b c => Subtype.ext
      (novikovAct_assoc (P := H) Γ.selfSet a.2 b.2 c.2)
    one_mul := fun a => Subtype.ext (novikovAct_one (P := H) (a : H → R))
    mul_one := fun a => Subtype.ext (novikovConv_one (a : H → R))
    left_distrib := fun a b c => Subtype.ext
      (novikovAct_add_right (P := H) Γ.selfSet a.2 b.2 c.2)
    right_distrib := fun a b c => Subtype.ext
      (novikovAct_add_left (P := H) Γ.selfSet a.2 b.2 c.2)
    zero_mul := fun a => Subtype.ext (by
      funext t; simp [coe_mul, novikovConv, novikovAct])
    mul_zero := fun a => Subtype.ext (by
      funext t; simp [coe_mul, novikovConv]) }

end NovikovRing

section RingInstance

variable {H : Type*} [Group H] {R : Type*} [Ring R] (Γ : GradedActionGroup H)

/-- Over a ring `R`, `R[[H]]` is a ring under convolution. -/
instance NovikovRing.instRing : Ring (NovikovRing R Γ) :=
  { NovikovRing.instSemiring Γ, (inferInstance : AddCommGroup (NovikovRing R Γ)) with }

end RingInstance

section ModuleDef

variable {H : Type*} [Group H] {R : Type*} [Semiring R] {Γ : GradedActionGroup H}
  {P : Type*} [MulAction H P]

theorem novikovAct_zero_right (c : H → R) : novikovAct c (0 : P → R) = 0 := by
  funext p; simp [novikovAct]

theorem novikovAct_zero_left (x : P → R) : novikovAct (0 : H → R) x = 0 := by
  funext p; simp [novikovAct]

/-- `R[[P]]` as a left module over the ring `R[[H]]` (Def. 7.7.3: "clearly a graded
`R[[H]]`-module"), for a free graded `H`-set `P`. -/
def NovikovRing.moduleOfSet (Q : GradedActionSet Γ P) :
    Module (NovikovRing R Γ) ↥(novikovSubmodule R Q.gr Q.a) where
  smul c x := ⟨novikovAct (c : H → R) (x : P → R),
    novikovActClosed (R := R) Q _ c.2 _ x.2⟩
  one_smul x := Subtype.ext (novikovAct_one (x : P → R))
  mul_smul c d x := Subtype.ext (novikovAct_assoc Q c.2 d.2 x.2)
  smul_zero c := Subtype.ext (novikovAct_zero_right (c : H → R))
  smul_add c x y := Subtype.ext (novikovAct_add_right Q c.2 x.2 y.2)
  add_smul c d x := Subtype.ext (novikovAct_add_left Q c.2 d.2 x.2)
  zero_smul x := Subtype.ext (novikovAct_zero_left (x : P → R))

end ModuleDef

end ImplicitAtlas.Full.FA
end

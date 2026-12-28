import ImplicitAtlas.Specs.Full.FA.AugCornerChart
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.GermGlue

/-!
The two induction steps of the product coherence: the product relation on a pair of strata
implies the product relation after passing to a codimension one face of one of the two strata.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped DirectSum Classical TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega
open ImplicitAtlas.Full.FA.AugBoundaryCorner.CoherenceFace (core core_pinned)

/-! ## Signs and finite sets -/

theorem paritySign_mul_add (a b : ℤ) : paritySign a * paritySign b = paritySign (a + b) := by
  unfold paritySign
  split_ifs <;> omega

theorem sign_B (N m : ℕ) (cA cB0 cB1 : ℤ) (hN : (N : ℤ) = cA + m) (hB : cB1 = cB0 + 1) :
    (-1 : ℤ) ^ N * paritySign ((m : ℤ) * cB1) * ((cA.negOnePow : ℤˣ) : ℤ) =
      paritySign ((m : ℤ) * cB0) := by
  have h1 : (-1 : ℤ) ^ N = paritySign (N : ℤ) := by
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Even.neg_one_pow ⟨k, hk⟩]
      unfold paritySign
      rw [if_pos (by omega)]
    · rw [Odd.neg_one_pow ⟨k, hk⟩]
      unfold paritySign
      rw [if_neg (by omega)]
  have h2 : ((cA.negOnePow : ℤˣ) : ℤ) = paritySign cA := by
    rcases Int.even_or_odd cA with h | h
    · rw [Int.negOnePow_even _ h]
      unfold paritySign
      rw [if_pos (Int.even_iff.1 h)]
      rfl
    · rw [Int.negOnePow_odd _ h]
      unfold paritySign
      rw [if_neg (by rw [Int.odd_iff] at h; omega)]
      rfl
  have h3 : (N : ℤ) + (m : ℤ) * cB1 + cA = (m : ℤ) * cB0 + 2 * (cA + m) := by
    rw [hN, hB]
    ring
  rw [h1, h2, paritySign_mul_add, paritySign_mul_add, h3]
  unfold paritySign
  rw [Int.add_mul_emod_self_left]

theorem image_prod_left {κ₁ κ₁' κ₂ μ μ' : Type} [DecidableEq κ₁] [DecidableEq κ₁']
    [DecidableEq κ₂] [DecidableEq μ] [DecidableEq μ'] (I : Finset κ₁) (J : Finset κ₂)
    (r : κ₁ → κ₁') (p0 : κ₁' ⊕ κ₂ → μ') (p1 : κ₁ ⊕ κ₂ → μ) (rT : μ → μ')
    (hl : ∀ a, rT (p1 (Sum.inl a)) = p0 (Sum.inl (r a)))
    (hr : ∀ b, rT (p1 (Sum.inr b)) = p0 (Sum.inr b)) :
    ((I.image r).disjSum J).image p0 = ((I.disjSum J).image p1).image rT := by
  rw [Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_disjSum, Function.comp]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨a1, ha1, rfl⟩ := ha
      exact ⟨Sum.inl a1, Or.inl ⟨a1, ha1, rfl⟩, hl a1⟩
    · exact ⟨Sum.inr b, Or.inr ⟨b, hb, rfl⟩, hr b⟩
  · rintro ⟨s, hs, rfl⟩
    rcases hs with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨Sum.inl (r a), Or.inl ⟨_, ⟨a, ha, rfl⟩, rfl⟩, (hl a).symm⟩
    · exact ⟨Sum.inr b, Or.inr ⟨b, hb, rfl⟩, (hr b).symm⟩

theorem image_prod_right {κ₁ κ₂ κ₂' μ μ' : Type} [DecidableEq κ₁] [DecidableEq κ₂]
    [DecidableEq κ₂'] [DecidableEq μ] [DecidableEq μ'] (I : Finset κ₁) (J : Finset κ₂)
    (r : κ₂ → κ₂') (p0 : κ₁ ⊕ κ₂' → μ') (p1 : κ₁ ⊕ κ₂ → μ) (rT : μ → μ')
    (hl : ∀ a, rT (p1 (Sum.inl a)) = p0 (Sum.inl a))
    (hr : ∀ b, rT (p1 (Sum.inr b)) = p0 (Sum.inr (r b))) :
    (I.disjSum (J.image r)).image p0 = ((I.disjSum J).image p1).image rT := by
  rw [Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_disjSum, Function.comp]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, hl a⟩
    · obtain ⟨b1, hb1, rfl⟩ := hb
      exact ⟨Sum.inr b1, Or.inr ⟨b1, hb1, rfl⟩, hr b1⟩
  · rintro ⟨s, hs, rfl⟩
    rcases hs with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, (hl a).symm⟩
    · exact ⟨Sum.inr (r b), Or.inr ⟨_, ⟨b, hb, rfl⟩, rfl⟩, (hr b).symm⟩

/-! ## Product charts and germ relations -/

theorem exists_regHomeoProd {X₁ X₂ Y κ₁ κ₂ μ : Type} [TopologicalSpace X₁] [CompactSpace X₁]
    [T2Space X₁] [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq μ]
    {d₁ d₂ d₃ : ℤ} (A₁ : GA.Atlas X₁ κ₁ d₁) (A₂ : GA.Atlas X₂ κ₂ d₂) (B : GA.Atlas Y μ d₃)
    {r : κ₁ ⊕ κ₂ → μ} {R : X₁ × X₂ → Y → Prop}
    {h : ∀ (I : Finset κ₁) (J : Finset κ₂),
      A₁.charts.space I × A₂.charts.space J ≃ₜ B.charts.space ((I.disjSum J).image r)}
    (hr : IsRestrictionOfProd A₁.toPre A₂.toPre B.toPre r R h) (I : Finset κ₁)
    (J : Finset κ₂) :
    ∃ f : A₁.Regular I × A₂.Regular J ≃ₜ B.Regular ((I.disjSum J).image r),
      (∀ p, (f p).val = h I J (p.1.val, p.2.val)) ∧
      (∀ p, (f p).val ∈ B.charts.bd ((I.disjSum J).image r) ↔
        p.1.val ∈ A₁.charts.bd I ∨ p.2.val ∈ A₂.charts.bd J) := by
  have hreg := hr.2.2.2.2.2.2.2.1 I J
  have hbd := hr.2.2.2.2.2.2.2.2.1 I J
  have back : ∀ z : B.Regular ((I.disjSum J).image r),
      ((h I J).symm z.val).1 ∈ A₁.charts.reg I ∧ ((h I J).symm z.val).2 ∈ A₂.charts.reg J := by
    intro z
    refine (hreg ((h I J).symm z.val)).2 ?_
    show h I J ((h I J).symm z.val) ∈ B.charts.reg ((I.disjSum J).image r)
    rw [(h I J).apply_symm_apply]
    exact z.property
  refine ⟨{
    toFun := fun p => ⟨h I J (p.1.val, p.2.val),
      (hreg (p.1.val, p.2.val)).1 ⟨p.1.property, p.2.property⟩⟩
    invFun := fun z => (⟨((h I J).symm z.val).1, (back z).1⟩, ⟨((h I J).symm z.val).2, (back z).2⟩)
    left_inv := fun p => by
      have e : (h I J).symm (h I J (p.1.val, p.2.val)) = (p.1.val, p.2.val) :=
        (h I J).symm_apply_apply _
      exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
    right_inv := fun z => Subtype.ext ((h I J).apply_symm_apply z.val)
    continuous_toFun := ((h I J).continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prod_mk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    continuous_invFun := by
      have c : Continuous (fun z : B.Regular ((I.disjSum J).image r) => (h I J).symm z.val) :=
        (h I J).symm.continuous.comp continuous_subtype_val
      exact ((continuous_fst.comp c).subtype_mk _).prod_mk ((continuous_snd.comp c).subtype_mk _)
  }, fun p => rfl, fun p => (hbd (p.1.val, p.2.val)).symm⟩

section Sign

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃}

theorem germProd_sign (l : RelativeShuffleLeibniz ℤ)
    (f : A₁.Regular I₁ × A₂.Regular I₂ ≃ₜ A₃.Regular I₃) (s c : ℤ) (hc : c * c = 1)
    (y : A₁.Regular I₁) (y' : A₂.Regular I₂) (v₁ : GA.chartLine A₁ I₁ y ℤ)
    (v₂ : GA.chartLine A₂ I₂ y' ℤ) (v₃ : GA.chartLine A₃ I₃ (f (y, y')) ℤ)
    (H : GermProd l (cmap f) y y' s v₁ v₂ v₃) :
    GermProd l (cmap f) y y' (s * c) v₁ v₂ (c • v₃) := by
  obtain ⟨U₁, hU₁, a₁, e₁⟩ := exists_sec y v₁
  obtain ⟨U₂, hU₂, a₂, e₂⟩ := exists_sec y' v₂
  obtain ⟨U₃, hU₃, a₃, e₃⟩ := exists_sec (f (y, y')) v₃
  obtain ⟨W, hWo, hyW, HW⟩ := prodOn_of_germProd (l := l) (f := f) s y y' H a₁ a₂ a₃
    hU₁ hU₂ hU₃ e₁ e₂ e₃
  refine germProd_of_prodOn (l := l) (f := f) (s * c) y y' a₁ a₂ (c • a₃) hU₁ hU₂ hU₃ e₁ e₂
    (by rw [secVal_smul, e₃]) ?_
  filter_upwards [hWo.mem_nhds hyW] with p hp q₁ q₂ q₃ b₁ b₂ b₃
  have h := HW p hp q₁ q₂ q₃ b₁ b₂ b₃
  have e : (s * c) • FA.intPart (f p) b₃ (secVal (c • a₃) (f p) q₃) =
      s • FA.intPart (f p) b₃ (secVal a₃ (f p) q₃) := by
    rw [secVal_smul, intPart_zsmul, smul_smul, mul_assoc, hc, mul_one]
  rw [e]
  exact h

end Sign

/-! ## Charts -/

section Charts

variable (c : GeomContext) (t : FlowTriple c.P)

/-- The identification of a stratum with itself does not move the chart points. -/
theorem restr_self' (u : c.F.X.Strata t)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t u))
    (y : (c.Atl.atlas t u).atlas.charts.space I)
    (hy : (c.Atl.atlas t u).chartLevel I y ≤ ⟨u, le_refl u⟩) :
    HEq (c.Atl.identification.restr t u u (le_refl u) I ⟨y, hy⟩) y := by
  have eI : I.image (restrIdx c.Atl.index (le_refl u)) = I := by
    have e : (restrIdx c.Atl.index (le_refl u) :
        cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t u →
          cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t u) = id := funext fun _ => rfl
    rw [e, Finset.image_id]
  have hz : (c.Atl.atlas t u).chartLevel _
      (c.Atl.identification.restr t u u (le_refl u) I ⟨y, hy⟩) ≤ ⟨u, le_refl u⟩ :=
    Subtype.coe_le_coe.1 (((c.Atl.atlas t u).chartLevel _ _).2)
  have key := c.Atl.identification.restr_trans t u u u (le_refl u) (le_refl u) I y hy hy hz
  have inj : ∀ (K : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t u)) (_ : K = I)
      (z : (c.Atl.atlas t u).atlas.charts.space K)
      (hz : (c.Atl.atlas t u).chartLevel K z ≤ ⟨u, le_refl u⟩),
      HEq (c.Atl.identification.restr t u u (le_refl u) I ⟨y, hy⟩)
        (c.Atl.identification.restr t u u (le_refl u) K ⟨z, hz⟩) → HEq y z := by
    intro K hK z hz hh
    subst hK
    have := (c.Atl.identification.restr t u u (le_refl u) K).injective (eq_of_heq hh)
    exact heq_of_eq (congrArg Subtype.val this)
  exact (inj _ eI _ hz key).symm

/-- A chart of the higher stratum and its restriction, both with a zero over a point of the face. -/
theorem exists_chartPair (hS : c.F.X.Supp t) (s0 s1 : c.F.X.Strata t)
    (h : CornerAtlas.FaceIncidence t s0 s1)
    (x0 : CornerSpace c.F.toFlowCategoryDiagram t s0)
    (hx1 : (c.F.toFlowCategoryDiagram.stratification t).level x0.val ≤ s1) :
    ∃ (I1 : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s1))
      (y1 : (c.Atl.atlas t s1).atlas.Regular I1)
      (y0 : (c.Atl.atlas t s0).atlas.Regular (I1.image (restrIdx c.Atl.index h.1))),
      GA.Foot (c.Atl.atlas t s1).atlas.transitions ∅ I1 y1.val
        ((c.Atl.atlas t s1).atlas.base ⟨x0.val, hx1⟩) ∧
      GA.Foot (c.Atl.atlas t s0).atlas.transitions ∅ (I1.image (restrIdx c.Atl.index h.1)) y0.val
        ((c.Atl.atlas t s0).atlas.base x0) ∧
      ((c.Atl.identification.restr t s0 s1 h.1 I1).symm y0.val).val = y1.val := by
  have htop := FModule.Strata.le_top c.F.X t hS s1
  have hx0 : (c.F.toFlowCategoryDiagram.stratification t).level x0.val ≤
      FModule.Strata.top c.F.X t hS := hx1.trans htop
  obtain ⟨J, y, hy, hf⟩ := (c.Atl.atlas t (FModule.Strata.top c.F.X t hS)).atlas.covering
    ⟨x0.val, hx0⟩
  have hlev : (c.Atl.atlas t (FModule.Strata.top c.F.X t hS)).chartLevel J y ≤ ⟨s1, htop⟩ := by
    rw [(c.Atl.atlas t (FModule.Strata.top c.F.X t hS)).agree.2.2 ∅ J y _ hf,
      (c.Atl.atlas t (FModule.Strata.top c.F.X t hS)).agree.2.1, c.Atl.baseStrata_eq]
    exact hx1
  have hr := c.Atl.identification.restr_isRestriction t s1 (FModule.Strata.top c.F.X t hS) htop
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = c.Atl.identification.restr t s1
      (FModule.Strata.top c.F.X t hS) htop J ⟨y, hlev⟩ := ⟨_, rfl⟩
  have hy1reg : y1 ∈ (c.Atl.atlas t s1).atlas.charts.reg
      (J.image (restrIdx c.Atl.index htop)) := by
    rw [hy1]
    exact (hr.2.2.2.2.2.1 J ⟨y, hlev⟩).1 hy
  have hx0' : (c.Atl.atlas t (FModule.Strata.top c.F.X t hS)).baseStrata.level
      ⟨x0.val, hx0⟩ ≤ ⟨s1, htop⟩ := by
    rw [c.Atl.baseStrata_eq]
    exact hx1
  have foot1 : GA.Foot (c.Atl.atlas t s1).atlas.transitions ∅
      (J.image (restrIdx c.Atl.index htop)) y1 ((c.Atl.atlas t s1).atlas.base ⟨x0.val, hx1⟩) := by
    rw [hy1]
    exact ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.foot_restrict hr J ⟨y, hlev⟩
      ⟨⟨x0.val, hx0⟩, hx0'⟩ ⟨x0.val, hx1⟩ rfl
      (ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.foot_closed (A := c.Atl.toCornerAtlas) t
        (FModule.Strata.top c.F.X t hS) s1 htop ∅ J ⟨y, hlev⟩ _ hf)
  have hlev1 : (c.Atl.atlas t s1).chartLevel (J.image (restrIdx c.Atl.index htop)) y1 ≤
      ⟨s0, h.1⟩ := by
    rw [(c.Atl.atlas t s1).agree.2.2 ∅ _ y1 _ foot1, (c.Atl.atlas t s1).agree.2.1,
      c.Atl.baseStrata_eq]
    exact x0.property
  have hr' := c.Atl.identification.restr_isRestriction t s0 s1 h.1
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = c.Atl.identification.restr t s0 s1 h.1
      (J.image (restrIdx c.Atl.index htop)) ⟨y1, hlev1⟩ := ⟨_, rfl⟩
  have hy0reg : y0 ∈ (c.Atl.atlas t s0).atlas.charts.reg
      ((J.image (restrIdx c.Atl.index htop)).image (restrIdx c.Atl.index h.1)) := by
    rw [hy0]
    exact (hr'.2.2.2.2.2.1 _ ⟨y1, hlev1⟩).1 hy1reg
  have hx1' : (c.Atl.atlas t s1).baseStrata.level ⟨x0.val, hx1⟩ ≤ ⟨s0, h.1⟩ := by
    rw [c.Atl.baseStrata_eq]
    exact x0.property
  have foot0 : GA.Foot (c.Atl.atlas t s0).atlas.transitions ∅
      ((J.image (restrIdx c.Atl.index htop)).image (restrIdx c.Atl.index h.1)) y0
      ((c.Atl.atlas t s0).atlas.base x0) := by
    rw [hy0]
    exact ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.foot_restrict hr' _ ⟨y1, hlev1⟩
      ⟨⟨x0.val, hx1⟩, hx1'⟩ x0 rfl
      (ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.foot_closed (A := c.Atl.toCornerAtlas) t
        s1 s0 h.1 ∅ _ ⟨y1, hlev1⟩ _ foot1)
  refine ⟨_, ⟨y1, hy1reg⟩, ⟨y0, hy0reg⟩, foot1, foot0, ?_⟩
  show ((c.Atl.identification.restr t s0 s1 h.1 _).symm y0).val = y1
  rw [hy0, Homeomorph.symm_apply_apply]

/-- A nonzero germ on the face is the boundary of a nonzero germ. -/
theorem exists_germ_ne {R V V' L0 L1 C0 C1 : Type*} [CommRing R] [AddCommGroup V]
    [AddCommGroup V'] [AddCommGroup L0] [AddCommGroup L1] [AddCommGroup C0] [AddCommGroup C1]
    {_ : Module R V} {_ : Module R V'} {_ : Module R L0} {_ : Module R L1} {_ : Module R C0}
    {_ : Module R C1} (iso0 : V' ≃ₗ[R] (L0 →ₗ[R] C0)) (iso1 : V ≃ₗ[R] (L1 →ₗ[R] C1))
    (bd : V ≃+ V') (ψ : L1 ≃+ L0) (hψ : ∀ (n : R) (m : L1), ψ (n • m) = n • ψ m)
    (cO : R ≃ₗ[R] L0) (P : C0 → C1 → Prop)
    (hG : ∀ v w, P (iso0 (bd v) (ψ w)) (iso1 v w)) (u : C0) (hu : u ≠ 0) :
    ∃ u3, u3 ≠ 0 ∧ P u u3 := by
  obtain ⟨v', hv'⟩ : ∃ v', iso0 v' (cO 1) = u := by
    refine ⟨iso0.symm ((LinearMap.toSpanSingleton R C0 u).comp cO.symm.toLinearMap), ?_⟩
    rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
    have e1 : cO.symm.toLinearMap (cO 1) = 1 := cO.symm_apply_apply 1
    rw [e1, LinearMap.toSpanSingleton_apply, one_smul]
  obtain ⟨v, hv⟩ : ∃ v, bd v = v' := ⟨bd.symm v', bd.apply_symm_apply _⟩
  obtain ⟨w, hw⟩ : ∃ w, ψ w = cO 1 := ⟨ψ.symm (cO 1), ψ.apply_symm_apply _⟩
  have hG1 := hG v w
  rw [hv, hw, hv'] at hG1
  refine ⟨_, fun h0 => hu ?_, hG1⟩
  have v0 : iso1 v = 0 := by
    refine LinearMap.ext fun m => ?_
    obtain ⟨n, hn⟩ : ∃ n : R, ψ m = cO n := ⟨cO.symm (ψ m), (cO.apply_symm_apply _).symm⟩
    have e1 : m = n • w := by
      apply ψ.injective
      rw [hψ]
      have e2 : cO n = n • cO 1 := by
        conv_lhs => rw [show n = n • (1 : R) from (by rw [smul_eq_mul, mul_one])]
        rw [map_smul]
      rw [hn, e2, hw]
    rw [e1, map_smul, h0, smul_zero, LinearMap.zero_apply]
  have v00 : v = 0 := iso1.injective (by rw [v0, map_zero])
  have v'0 : v' = 0 := by rw [← hv, v00, map_zero]
  rw [← hv', v'0, map_zero, LinearMap.zero_apply]

/-- The boundary embedding of the face chart of a chart, with its obstruction spaces and the
boundary relation of the orientations. -/
theorem faceChart (s s' : c.F.X.Strata t) (h : CornerAtlas.FaceIncidence t s' s)
    (I1 : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s))
    (I0 : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s'))
    (hI : I0 = I1.image (restrIdx c.Atl.index h.1)) :
    ∃ (j : C((c.Atl.atlas t s').atlas.Regular I0,
        GA.BoundaryRegular (c.Atl.atlas t s).atlas I1))
      (φ : GA.E (c.Atl.atlas t s).atlas.lab I1 ≃ₜ GA.E (c.Atl.atlas t s').atlas.lab I0)
      (ψ : GA.ObsLine (c.Atl.atlas t s).atlas.lab I1 ℤ ≃+
        GA.ObsLine (c.Atl.atlas t s').atlas.lab I0 ℤ),
      Function.Injective j ∧
      (∀ (y0 : (c.Atl.atlas t s').atlas.Regular I0)
        (z : (c.Atl.atlas t s').atlas.charts.space (I1.image (restrIdx c.Atl.index h.1))),
        HEq z y0.val → (j y0).val.val = ((c.Atl.identification.restr t s' s h.1 I1).symm z).val) ∧
      φ 0 = 0 ∧
      GA.dimE (c.Atl.atlas t s').atlas.lab I0 = GA.dimE (c.Atl.atlas t s).atlas.lab I1 ∧
      (∀ (e : GA.E (c.Atl.atlas t s).atlas.lab I1) (a : ↥I1) (b : ↥I0),
        b.1 = restrIdx c.Atl.index h.1 a.1 → HEq (φ e b) (e a)) ∧
      (∀ w, PushesTo (⟨φ, φ.continuous⟩ : C(_, _)) 0 0
        (n := GA.dimE (c.Atl.atlas t s).atlas.lab I1)
        (m := GA.dimE (c.Atl.atlas t s').atlas.lab I0) w (ψ w)) ∧
      (∀ (x : c.F.X.obj t) (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ s')
        (y0 : (c.Atl.atlas t s').atlas.Regular I0)
        (foot0 : GA.Foot (c.Atl.atlas t s').atlas.transitions ∅ I0 y0.val
          ((c.Atl.atlas t s').atlas.base ⟨x, hx⟩))
        (foot1 : GA.Foot (c.Atl.atlas t s).atlas.transitions ∅ I1 (j y0).val.val
          ((c.Atl.atlas t s).atlas.base ⟨x, hx.trans h.1⟩))
        (v : ((core c).O t s).fiber ⟨x, hx.trans h.1⟩)
        (w : GA.ObsLine (c.Atl.atlas t s).atlas.lab I1 ℤ),
        GermBoundary j y0
          ((core c).isOrientation t s' I0 ⟨x, hx⟩ y0 foot0
            ((core c).boundaryIso t s s' h x hx v) (ψ w))
          ((core c).isOrientation t s I1 ⟨x, hx.trans h.1⟩ (j y0).val foot1 v w)) ∧
      (∀ (x : c.F.X.obj t) (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ s')
        (y0 : (c.Atl.atlas t s').atlas.Regular I0)
        (_ : GA.Foot (c.Atl.atlas t s').atlas.transitions ∅ I0 y0.val
          ((c.Atl.atlas t s').atlas.base ⟨x, hx⟩))
        (_ : GA.Foot (c.Atl.atlas t s).atlas.transitions ∅ I1 (j y0).val.val
          ((c.Atl.atlas t s).atlas.base ⟨x, hx.trans h.1⟩))
        (u : GA.chartLine (c.Atl.atlas t s').atlas I0 y0 ℤ), u ≠ 0 →
        ∃ u₃ : GA.chartLine (c.Atl.atlas t s).atlas I1 (j y0).val ℤ, u₃ ≠ 0 ∧
          GermBoundary j y0 u u₃) ∧
      ((c.Atl.atlas t s').atlas.Regular I0 →
        GA.regDim (c.Atl.atlas t s').atlas I0 = GA.regDim (c.Atl.atlas t s).atlas I1 - 1) := by
  subst hI
  obtain ⟨j, jinj, hj⟩ := exists_faceBd c.Atl.identification t s s' h I1
  have hr := c.Atl.identification.restr_isRestriction t s' s h.1
  obtain ⟨φ, hφ0, hdim, hφ⟩ := exists_obsIso (c.Atl.atlas t s).atlas.lab
    (c.Atl.atlas t s').atlas.lab (restrIdx c.Atl.index h.1) hr.1 hr.2.1 I1
  obtain ⟨ψ, hψ⟩ := exists_obsLine _ _ I1 (I1.image (restrIdx c.Atl.index h.1)) φ hφ0 hdim
  have hG : ∀ (x : c.F.X.obj t) (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ s')
      (y0 : (c.Atl.atlas t s').atlas.Regular (I1.image (restrIdx c.Atl.index h.1)))
      (foot0 : GA.Foot (c.Atl.atlas t s').atlas.transitions ∅
        (I1.image (restrIdx c.Atl.index h.1)) y0.val ((c.Atl.atlas t s').atlas.base ⟨x, hx⟩))
      (foot1 : GA.Foot (c.Atl.atlas t s).atlas.transitions ∅ I1 (j y0).val.val
        ((c.Atl.atlas t s).atlas.base ⟨x, hx.trans h.1⟩))
      (v : ((core c).O t s).fiber ⟨x, hx.trans h.1⟩)
      (w : GA.ObsLine (c.Atl.atlas t s).atlas.lab I1 ℤ),
      GermBoundary j y0
        ((core c).isOrientation t s' _ ⟨x, hx⟩ y0 foot0
          ((core c).boundaryIso t s s' h x hx v) (ψ w))
        ((core c).isOrientation t s I1 ⟨x, hx.trans h.1⟩ (j y0).val foot1 v w) :=
    fun x hx y0 foot0 foot1 v w =>
      (core_pinned c).boundary_value t s s' h x hx I1 y0 foot0 j jinj hj foot1
        ⟨φ, φ.continuous⟩
        ⟨φ.injective, hφ0, fun e a => hφ e a ⟨_, Finset.mem_image_of_mem _ a.2⟩ rfl⟩ v w (ψ w)
        (hψ w)
  refine ⟨j, φ, ψ, jinj, fun y0 z hz => ?_, hφ0, hdim, hφ, hψ, hG,
    fun x hx y0 foot0 foot1 u hu => ?_, fun y0 => ?_⟩
  · rw [hj y0, eq_of_heq hz]
  · obtain ⟨cO⟩ := (GA.Impl.LineRank.lineRanks _ _ _ (c.Atl.atlas t s').atlas ℤ).1
      (I1.image (restrIdx c.Atl.index h.1))
    exact exists_germ_ne ((core c).isOrientation t s' _ ⟨x, hx⟩ y0 foot0)
      ((core c).isOrientation t s I1 ⟨x, hx.trans h.1⟩ (j y0).val foot1)
      ((core c).boundaryIso t s s' h x hx).toAddEquiv ψ
      (fun n m => (congrArg ψ (int_smul_eq_zsmul _ n m)).trans
        ((map_zsmul ψ n m).trans (int_smul_eq_zsmul _ n (ψ m)).symm)) cO
      (fun a b => GermBoundary j y0 a b) (fun v w => hG x hx y0 foot0 foot1 v w) u hu
  · have r1 := ImplicitAtlas.Full.FA.ResolutionPullback.Orient.regDim_int
      (c.Atl.atlas t s').atlas _ y0
    have r2 := ImplicitAtlas.Full.FA.ResolutionPullback.Orient.regDim_int
      (c.Atl.atlas t s).atlas I1 (j y0).val
    have hcod : s'.codim = s.codim + 1 := h.2.2
    have r3 : cornerDim c.F.toFlowCategoryDiagram t s' =
        cornerDim c.F.toFlowCategoryDiagram t s - 1 := by
      unfold cornerDim
      rw [hcod]
      push_cast
      ring
    omega

end Charts

/-! ## The two steps -/

theorem push_obs (l : RelativeShuffleLeibniz ℤ) {E F K E' F' K' : Type} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace K] [TopologicalSpace E'] [TopologicalSpace F']
    [TopologicalSpace K'] [T2Space E] [T2Space F] [T2Space K] [T2Space E'] [T2Space F']
    [T2Space K'] (a : E) (b : F) (k : K) (a' : E') (b' : F') (k' : K')
    (φA : E ≃ₜ E') (φB : F ≃ₜ F') (φT : K ≃ₜ K') (φ1 : E × F → K) (φ0 : E' × F' → K')
    (c1 : Continuous φ1) (c0 : Continuous φ0) (inj1 : Function.Injective φ1)
    (inj0 : Function.Injective φ0) (ha : φA a = a') (hb : φB b = b') (hk : φT k = k')
    (h1 : φ1 (a, b) = k) (h0 : φ0 (a', b') = k') (comm : ∀ p, φT (φ1 p) = φ0 (φA p.1, φB p.2))
    {p q p' q' m m' : ℕ} (hp : p = p') (hq : q = q') (hm : p + q = m)
    (w : HA.pointH ℤ a p) (w' : HA.pointH ℤ a' p') (v : HA.pointH ℤ b q) (v' : HA.pointH ℤ b' q')
    (W : HA.pointH ℤ k m) (W' : HA.pointH ℤ k' m')
    (PA : PushesTo (⟨φA, φA.continuous⟩ : C(_, _)) a a' w w')
    (PB : PushesTo (⟨φB, φB.continuous⟩ : C(_, _)) b b' v v')
    (P0 : PushesTo (⟨φ0, c0⟩ : C(_, _)) (a', b') k'
      (HA.pointCrossBilinear ℤ l a' b' p' q' w' v') W')
    (PT : PushesTo (⟨φT, φT.continuous⟩ : C(_, _)) k k' W W') :
    PushesTo (⟨φ1, c1⟩ : C(_, _)) (a, b) k (HA.pointCrossBilinear ℤ l a b p q w v) W := by
  intro hF
  have hA : Set.MapsTo (⟨φA, φA.continuous⟩ : C(_, _)) {a}ᶜ {a'}ᶜ := fun x hx h =>
    hx (φA.injective (h.trans ha.symm))
  have hB : Set.MapsTo (⟨φB, φB.continuous⟩ : C(_, _)) {b}ᶜ {b'}ᶜ := fun x hx h =>
    hx (φB.injective (h.trans hb.symm))
  have hAB : Set.MapsTo (ContinuousMap.prodMap (⟨φA, φA.continuous⟩ : C(_, _))
      (⟨φB, φB.continuous⟩ : C(_, _))) {(a, b)}ᶜ {(a', b')}ᶜ := by
    intro x hx h
    refine hx (Prod.ext (φA.injective ?_) (φB.injective ?_))
    · exact (Prod.mk.inj h).1.trans ha.symm
    · exact (Prod.mk.inj h).2.trans hb.symm
  have h0m : Set.MapsTo (⟨φ0, c0⟩ : C(_, _)) {(a', b')}ᶜ {k'}ᶜ := fun x hx h =>
    hx (inj0 (h.trans h0.symm))
  have hT : Set.MapsTo (⟨φT, φT.continuous⟩ : C(_, _)) {k}ᶜ {k'}ᶜ := fun x hx h =>
    hx (φT.injective (h.trans hk.symm))
  set C1 := HA.pointCrossBilinear ℤ l a b p q w v with hC1
  have s1 := pointMap_comp (a, b) k k' (⟨φ1, c1⟩ : C(_, _)) (⟨φT, φT.continuous⟩ : C(_, _))
    hF hT (p + q) C1
  have s2 := pointMap_congr (a, b) k' k' rfl
    ((⟨φT, φT.continuous⟩ : C(_, _)).comp (⟨φ1, c1⟩ : C(_, _)))
    ((⟨φ0, c0⟩ : C(_, _)).comp (ContinuousMap.prodMap (⟨φA, φA.continuous⟩ : C(_, _))
      (⟨φB, φB.continuous⟩ : C(_, _))))
    (ContinuousMap.ext comm) (hT.comp hF) (h0m.comp hAB) (p + q) C1
  have s3 := pointMap_comp (a, b) (a', b') k'
    (ContinuousMap.prodMap (⟨φA, φA.continuous⟩ : C(_, _)) (⟨φB, φB.continuous⟩ : C(_, _)))
    (⟨φ0, c0⟩ : C(_, _)) hAB h0m (p + q) C1
  have s4 := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural ℤ l a b a' b'
    (⟨φA, φA.continuous⟩ : C(_, _)) (⟨φB, φB.continuous⟩ : C(_, _)) hA hB hAB p q w v
  have s5 := cross_heq l (⟨φ0, c0⟩ : C(_, _)) a' b' k' h0m hp hq
    (HA.pointMap ℤ a a' p (⟨φA, φA.continuous⟩ : C(_, _)) hA w) w' (PA hA)
    (HA.pointMap ℤ b b' q (⟨φB, φB.continuous⟩ : C(_, _)) hB v) v' (PB hB)
  have key : HEq (HA.pointMap ℤ k k' (p + q) (⟨φT, φT.continuous⟩ : C(_, _)) hT
      (HA.pointMap ℤ (a, b) k (p + q) (⟨φ1, c1⟩ : C(_, _)) hF C1))
      (HA.pointMap ℤ k k' m (⟨φT, φT.continuous⟩ : C(_, _)) hT W) := by
    refine (heq_of_eq s1).trans (s2.trans ((heq_of_eq (s3.symm.trans
      (congrArg _ s4))).trans (s5.trans ((P0 h0m).trans (PT hT).symm))))
  refine heq_of_pointMap_heq hm _ _ ?_ key
  exact (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℤ
    (⟨φT, φT.continuous⟩ : C(_, _)) φT.isOpenEmbedding k k' hk m hT).1

section Prod

variable (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)

theorem foot_prod (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (x : CornerSpace c.F.toFlowCategoryDiagram A sA)
    (x' : CornerSpace c.F.toFlowCategoryDiagram B sB)
    (z : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB))
    (hz : z.val = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.val, x'.val)))
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index A sA))
    (J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index B sB))
    (f : (c.Atl.atlas A sA).atlas.Regular I × (c.Atl.atlas B sB).atlas.Regular J ≃ₜ
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.Regular
        ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)))
    (hfv : ∀ p, (f p).val = c.Atl.identification.prod d sA sB I J (p.1.val, p.2.val))
    (u : (c.Atl.atlas A sA).atlas.Regular I) (u' : (c.Atl.atlas B sB).atlas.Regular J)
    (hf : GA.Foot (c.Atl.atlas A sA).atlas.transitions ∅ I u.val
      ((c.Atl.atlas A sA).atlas.base x))
    (hf' : GA.Foot (c.Atl.atlas B sB).atlas.transitions ∅ J u'.val
      ((c.Atl.atlas B sB).atlas.base x')) :
    GA.Foot (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.transitions ∅
      ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) (f (u, u')).val
      ((c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.base z) := by
  have hrP := c.Atl.identification.prod_isRestrictionOfProd d sA sB
  rw [hfv]
  exact ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.foot_empty _ _ _
    ((Finset.disjSum ∅ ∅).image (prodIdx c.Atl.index d sA sB)) (by simp) _ _
    (hrP.2.2.2.2.2.2.2.2.2.2.2.2 (x, x') z hz)
    ((hrP.2.2.2.2.2.2.2.2.2.1 ∅ I ∅ J (u.val, u'.val)
      ((c.Atl.atlas A sA).atlas.base x, (c.Atl.atlas B sB).atlas.base x')).1 ⟨hf, hf'⟩)

theorem regDim_prod (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index A sA))
    (J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index B sB))
    (u : (c.Atl.atlas A sA).atlas.Regular I) (u' : (c.Atl.atlas B sB).atlas.Regular J)
    (w : (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.Regular
      ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)))
    (hdim : GA.dimE (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab
        ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) =
      GA.dimE (c.Atl.atlas A sA).atlas.lab I + GA.dimE (c.Atl.atlas B sB).atlas.lab J) :
    GA.regDim (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas
        ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) =
      GA.regDim (c.Atl.atlas A sA).atlas I + GA.regDim (c.Atl.atlas B sB).atlas J := by
  have r1 := ImplicitAtlas.Full.FA.ResolutionPullback.Orient.regDim_int
    (c.Atl.atlas A sA).atlas I u
  have r2 := ImplicitAtlas.Full.FA.ResolutionPullback.Orient.regDim_int
    (c.Atl.atlas B sB).atlas J u'
  have r3 := ImplicitAtlas.Full.FA.ResolutionPullback.Orient.regDim_int
    (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas
    ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) w
  have r4 : cornerDim c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB) =
      cornerDim c.F.toFlowCategoryDiagram A sA + cornerDim c.F.toFlowCategoryDiagram B sB := by
    have hc : (prodStratum c.F.X d sA sB).codim = sA.codim + sB.codim + 1 :=
      codim_prod' (D := c.F.toFlowCategoryDiagram) d sA sB
    unfold cornerDim
    rw [vdim_prod' d, hc]
    push_cast
    ring
  omega

end Prod

/-- The step which passes to a face of the first factor. -/
theorem step_A (hC : ProdChartIndependenceStatement) (c : GeomContext) {T A B : FlowTriple c.P}
    (d : ProdDatum T A B) (hA : c.F.X.Supp A)
    (sA0 sA1 : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (h : CornerAtlas.FaceIncidence A sA0 sA1)
    (hR : CornerAtlas.FaceIncidence T (prodStratum c.F.X d sA0 sB) (prodStratum c.F.X d sA1 sB))
    (xA0 : CornerSpace c.F.toFlowCategoryDiagram A sA0)
    (hx1 : (c.F.toFlowCategoryDiagram.stratification A).level xA0.val ≤ sA1)
    (xB : CornerSpace c.F.toFlowCategoryDiagram B sB)
    (z0 : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA0 sB))
    (hz1 : (c.F.toFlowCategoryDiagram.stratification T).level z0.val ≤
      prodStratum c.F.X d sA1 sB)
    (hz0 : z0.val = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (xA0.val, xB.val)))
    (vA1 : ((core c).O A sA1).fiber ⟨xA0.val, hx1⟩) (vB : ((core c).O B sB).fiber xB)
    (V1 : ((core c).O T (prodStratum c.F.X d sA1 sB)).fiber ⟨z0.val, hz1⟩)
    (H : IsProdValue c d sA1 sB ⟨xA0.val, hx1⟩ xB ⟨z0.val, hz1⟩ vA1 vB V1) :
    IsProdValue c d sA0 sB xA0 xB z0
      ((core c).boundaryIso A sA1 sA0 h xA0.val xA0.property vA1) vB
      ((core c).boundaryIso T (prodStratum c.F.X d sA1 sB) (prodStratum c.F.X d sA0 sB) hR
        z0.val z0.property V1) := by
  refine hC c d sA0 sB xA0 xB z0 _ _ _ (fun l => ?_)
  obtain ⟨I1, y1, y0, foot1, foot0, hy01⟩ := exists_chartPair c A hA sA0 sA1 h xA0 hx1
  obtain ⟨jA, φA, ψA, jAinj, hjA, hφA0, hdimA, hφA, hψA, hGA, -, hdegA⟩ :=
    faceChart c A sA1 sA0 h I1 (I1.image (restrIdx c.Atl.index h.1)) rfl
  have hjy : (jA y0).val = y1 := Subtype.ext ((hjA y0 y0.val HEq.rfl).trans hy01)
  obtain ⟨J, u', hu', foot'⟩ := (c.Atl.atlas B sB).atlas.covering xB
  obtain ⟨y', rfl⟩ : ∃ y' : (c.Atl.atlas B sB).atlas.Regular J, y'.val = u' :=
    ⟨⟨u', hu'⟩, rfl⟩
  have hrP1 := c.Atl.identification.prod_isRestrictionOfProd d sA1 sB
  have hrP0 := c.Atl.identification.prod_isRestrictionOfProd d sA0 sB
  obtain ⟨f1, hf1v, hf1bd⟩ := exists_regHomeoProd _ _ _ hrP1 I1 J
  obtain ⟨f0, hf0v, -⟩ := exists_regHomeoProd _ _ _ hrP0 (I1.image (restrIdx c.Atl.index h.1)) J
  obtain ⟨φ1, hφ10, hdim1, hφ1L, hφ1R⟩ := exists_obsProd (c.Atl.atlas A sA1).atlas.lab
    (c.Atl.atlas B sB).atlas.lab (c.Atl.atlas T (prodStratum c.F.X d sA1 sB)).atlas.lab
    (prodIdx c.Atl.index d sA1 sB) hrP1.1 hrP1.2.1 hrP1.2.2.1 I1 J
  obtain ⟨φ0, hφ00, hdim0, hφ0L, hφ0R⟩ := exists_obsProd (c.Atl.atlas A sA0).atlas.lab
    (c.Atl.atlas B sB).atlas.lab (c.Atl.atlas T (prodStratum c.F.X d sA0 sB)).atlas.lab
    (prodIdx c.Atl.index d sA0 sB) hrP0.1 hrP0.2.1 hrP0.2.2.1
    (I1.image (restrIdx c.Atl.index h.1)) J
  have hK : ((I1.image (restrIdx c.Atl.index h.1)).disjSum J).image
        (prodIdx c.Atl.index d sA0 sB) =
      ((I1.disjSum J).image (prodIdx c.Atl.index d sA1 sB)).image
        (restrIdx c.Atl.index hR.1) :=
    image_prod_left I1 J _ _ _ _ (fun a => rfl) (fun b => rfl)
  obtain ⟨jT, φT, ψT, jTinj, hjT, hφT0, hdimT, hφT, hψT, hGT, hgenT, hdegT⟩ :=
    faceChart c T (prodStratum c.F.X d sA1 sB) (prodStratum c.F.X d sA0 sB) hR
      ((I1.disjSum J).image (prodIdx c.Atl.index d sA1 sB))
      (((I1.image (restrIdx c.Atl.index h.1)).disjSum J).image (prodIdx c.Atl.index d sA0 sB)) hK
  have compat : ∀ p, (jT (f0 p)).val = f1 ((jA p.1).val, p.2) := by
    intro p
    apply Subtype.ext
    rw [hf1v]
    have hA1 := hjA p.1 p.1.val HEq.rfl
    obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (c.Atl.identification.restr A sA0 sA1 h.1 I1).symm p.1.val :=
      ⟨_, rfl⟩
    rw [← hr1] at hA1
    have h1 : (c.Atl.atlas A sA1).chartLevel I1 (jA p.1).val.val ≤ ⟨sA0, h.1⟩ :=
      hA1 ▸ r1.property
    have e1 : c.Atl.identification.restr A sA0 sA1 h.1 I1 ⟨(jA p.1).val.val, h1⟩ = p.1.val := by
      have : (⟨(jA p.1).val.val, h1⟩ :
          {y // (c.Atl.atlas A sA1).chartLevel I1 y ≤ ⟨sA0, h.1⟩}) = r1 := Subtype.ext hA1
      rw [this, hr1]
      exact (c.Atl.identification.restr A sA0 sA1 h.1 I1).apply_symm_apply _
    have h2 : (c.Atl.atlas B sB).chartLevel J p.2.val ≤ ⟨sB, le_refl sB⟩ :=
      Subtype.coe_le_coe.1 (((c.Atl.atlas B sB).chartLevel _ _).2)
    have e2 := restr_self' c B sB J p.2.val h2
    have hz : (c.Atl.atlas T (prodStratum c.F.X d sA1 sB)).chartLevel _
        (c.Atl.identification.prod d sA1 sB I1 J ((jA p.1).val.val, p.2.val)) ≤
        ⟨prodStratum c.F.X d sA0 sB, prodStratum_mono c.F.X d h.1 (le_refl sB)⟩ := by
      show ((c.Atl.atlas T (prodStratum c.F.X d sA1 sB)).chartLevel _
        (c.Atl.identification.prod d sA1 sB I1 J ((jA p.1).val.val, p.2.val))).1 ≤
          prodStratum c.F.X d sA0 sB
      rw [c.Atl.identification.prod_level]
      exact prodStratum_mono c.F.X d h1 (((c.Atl.atlas B sB).chartLevel _ _).2)
    have key := c.Atl.identification.prod_restr d sA0 sA1 sB sB h.1 (le_refl sB) I1 J
      ((jA p.1).val.val, p.2.val) h1 h2 hz
    rw [e1] at key
    have eJ : J.image (restrIdx c.Atl.index (le_refl sB)) = J := by
      have e : (restrIdx c.Atl.index (le_refl sB) :
          cornerIndex c.F.toFlowCategoryDiagram c.Atl.index B sB →
            cornerIndex c.F.toFlowCategoryDiagram c.Atl.index B sB) = id := funext fun _ => rfl
      rw [e, Finset.image_id]
    have gen : ∀ (J' : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index B sB))
        (_ : J' = J) (w : (c.Atl.atlas B sB).atlas.charts.space J'), HEq w p.2.val →
        HEq (c.Atl.identification.prod d sA0 sB (I1.image (restrIdx c.Atl.index h.1)) J'
            (p.1.val, w))
          (c.Atl.identification.prod d sA0 sB (I1.image (restrIdx c.Atl.index h.1)) J
            (p.1.val, p.2.val)) := by
      intro J' hJ w hw
      subst hJ
      rw [eq_of_heq hw]
    have k2 := (gen _ eJ _ e2).symm.trans key
    refine (hjT (f0 p) _ (k2.symm.trans (heq_of_eq (hf0v p).symm))).trans ?_
    rw [Homeomorph.symm_apply_apply]
  have foot1' : GA.Foot (c.Atl.atlas A sA1).atlas.transitions ∅ I1 (jA y0).val.val
      ((c.Atl.atlas A sA1).atlas.base ⟨xA0.val, hx1⟩) := by
    rw [hjy]
    exact foot1
  have foot31 := foot_prod c d sA1 sB ⟨xA0.val, hx1⟩ xB ⟨z0.val, hz1⟩ hz0 I1 J f1 hf1v
    (jA y0).val y' foot1' foot'
  have foot30 := foot_prod c d sA0 sB xA0 xB z0 hz0 _ J f0 hf0v y0 y' foot0 foot'
  have footb : GA.Foot (c.Atl.atlas T (prodStratum c.F.X d sA1 sB)).atlas.transitions ∅
      ((I1.disjSum J).image (prodIdx c.Atl.index d sA1 sB)) (jT (f0 (y0, y'))).val.val
      ((c.Atl.atlas T (prodStratum c.F.X d sA1 sB)).atlas.base ⟨z0.val, hz1⟩) := by
    rw [compat (y0, y')]
    exact foot31
  refine ⟨_, J, y0, y', foot0, foot', cmap f0, f0.injective, hf0v, foot30,
    ⟨φ0, φ0.continuous⟩,
    ⟨φ0.injective, hφ00, fun p a => hφ0L p a ⟨_, Finset.mem_image_of_mem _
      (Finset.inl_mem_disjSum.2 a.2)⟩ rfl, fun p b => hφ0R p b ⟨_, Finset.mem_image_of_mem _
      (Finset.inr_mem_disjSum.2 b.2)⟩ rfl⟩, fun w w' W hpush => ?_⟩
  obtain ⟨w1, hw1⟩ : ∃ w1, ψA w1 = w := ⟨ψA.symm w, ψA.apply_symm_apply _⟩
  obtain ⟨W1, hW1⟩ : ∃ W1, ψT W1 = W := ⟨ψT.symm W, ψT.apply_symm_apply _⟩
  have comm : ∀ p, φT (φ1 p) = φ0 (φA p.1, p.2) := by
    intro p
    funext b
    obtain ⟨sx, hs, hsb⟩ := Finset.mem_image.1 b.2
    rcases sx with a0 | b0
    · obtain ⟨a1, ha1, haa⟩ := Finset.mem_image.1 (Finset.inl_mem_disjSum.1 hs)
      have hbK : prodIdx c.Atl.index d sA1 sB (Sum.inl a1) ∈
          (I1.disjSum J).image (prodIdx c.Atl.index d sA1 sB) :=
        Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.2 ha1)
      have e1 : HEq (φT (φ1 p) b) (p.1 ⟨a1, ha1⟩) :=
        (hφT (φ1 p) ⟨_, hbK⟩ b (by rw [← hsb, ← haa]; rfl)).trans
          (hφ1L p ⟨a1, ha1⟩ ⟨_, hbK⟩ rfl)
      have haI0 : restrIdx c.Atl.index h.1 a1 ∈ I1.image (restrIdx c.Atl.index h.1) :=
        Finset.mem_image_of_mem _ ha1
      have e2 : HEq (φ0 (φA p.1, p.2) b) (p.1 ⟨a1, ha1⟩) :=
        (hφ0L (φA p.1, p.2) ⟨_, haI0⟩ b (by rw [← hsb, ← haa])).trans
          (hφA p.1 ⟨a1, ha1⟩ ⟨_, haI0⟩ rfl)
      exact eq_of_heq (e1.trans e2.symm)
    · have hb0 := Finset.inr_mem_disjSum.1 hs
      have hbK : prodIdx c.Atl.index d sA1 sB (Sum.inr b0) ∈
          (I1.disjSum J).image (prodIdx c.Atl.index d sA1 sB) :=
        Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.2 hb0)
      have e1 : HEq (φT (φ1 p) b) (p.2 ⟨b0, hb0⟩) :=
        (hφT (φ1 p) ⟨_, hbK⟩ b (by rw [← hsb]; rfl)).trans (hφ1R p ⟨b0, hb0⟩ ⟨_, hbK⟩ rfl)
      have e2 : HEq (φ0 (φA p.1, p.2) b) (p.2 ⟨b0, hb0⟩) :=
        hφ0R (φA p.1, p.2) ⟨b0, hb0⟩ b (by rw [← hsb])
      exact eq_of_heq (e1.trans e2.symm)
  have hdim1' := regDim_prod c d sA1 sB I1 J (jA y0).val y' (f1 ((jA y0).val, y')) hdim1
  have hdim0' := regDim_prod c d sA0 sB _ J y0 y' (f0 (y0, y')) hdim0
  have push1 : PushesTo (⟨φ1, φ1.continuous⟩ : C(_, _)) (0, 0) 0
      (HA.pointCrossBilinear ℤ l (0 : GA.E (c.Atl.atlas A sA1).atlas.lab I1)
        (0 : GA.E (c.Atl.atlas B sB).atlas.lab J) (GA.dimE (c.Atl.atlas A sA1).atlas.lab I1)
        (GA.dimE (c.Atl.atlas B sB).atlas.lab J) w1 w')
      (m := GA.dimE (c.Atl.atlas T (prodStratum c.F.X d sA1 sB)).atlas.lab
        ((I1.disjSum J).image (prodIdx c.Atl.index d sA1 sB))) W1 := by
    refine push_obs l 0 0 0 0 0 0 φA (Homeomorph.refl _) φT φ1 φ0 φ1.continuous φ0.continuous
      φ1.injective φ0.injective hφA0 rfl hφT0 hφ10 hφ00 comm (p' := GA.dimE
        (c.Atl.atlas A sA0).atlas.lab (I1.image (restrIdx c.Atl.index h.1)))
      (q' := GA.dimE (c.Atl.atlas B sB).atlas.lab J) hdimA.symm rfl hdim1.symm w1 w w' w' W1 W
      (hw1 ▸ hψA w1) (fun hh => ?_) hpush (hW1 ▸ hψT W1)
    exact heq_of_eq (pointMap_idc _ hh _ _)
  have G := H l I1 J (jA y0).val y' foot1' foot' (cmap f1) f1.injective hf1v foot31
    ⟨φ1, φ1.continuous⟩
    ⟨φ1.injective, hφ10, fun p a => hφ1L p a ⟨_, Finset.mem_image_of_mem _
      (Finset.inl_mem_disjSum.2 a.2)⟩ rfl, fun p b => hφ1R p b ⟨_, Finset.mem_image_of_mem _
      (Finset.inr_mem_disjSum.2 b.2)⟩ rfl⟩ w1 w' W1 push1
  have B1 := hGA xA0.val xA0.property y0 foot0 foot1' vA1 w1
  rw [hw1] at B1
  have B3 := hGT z0.val z0.property (f0 (y0, y')) foot30 footb V1 W1
  rw [hW1] at B3
  have h3b := isOr_heq (core c) T (prodStratum c.F.X d sA1 sB) _ ⟨z0.val, hz1⟩ _ _
    (compat (y0, y')) footb foot31 V1 W1
  have res := germProd_faceL l f1 hf1bd hdim1' f0 hdim0' (hdegA y0) jA jAinj jT jTinj compat
    _ y0 y' h3b G B1 B3 (hgenT z0.val z0.property (f0 (y0, y')) foot30 footb)
  rw [hdimA]
  exact res

/-- The step which passes to a face of the second factor. -/
theorem step_B (hC : ProdChartIndependenceStatement) (c : GeomContext) {T A B : FlowTriple c.P}
    (d : ProdDatum T A B) (hB : c.F.X.Supp B)
    (sA : c.F.X.Strata A) (sB0 sB1 : c.F.X.Strata B)
    (h : CornerAtlas.FaceIncidence B sB0 sB1)
    (hR : CornerAtlas.FaceIncidence T (prodStratum c.F.X d sA sB0) (prodStratum c.F.X d sA sB1))
    (xA : CornerSpace c.F.toFlowCategoryDiagram A sA)
    (xB0 : CornerSpace c.F.toFlowCategoryDiagram B sB0)
    (hx1 : (c.F.toFlowCategoryDiagram.stratification B).level xB0.val ≤ sB1)
    (z0 : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB0))
    (hz1 : (c.F.toFlowCategoryDiagram.stratification T).level z0.val ≤
      prodStratum c.F.X d sA sB1)
    (hz0 : z0.val = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (xA.val, xB0.val)))
    (vA : ((core c).O A sA).fiber xA) (vB1 : ((core c).O B sB1).fiber ⟨xB0.val, hx1⟩)
    (V1 : ((core c).O T (prodStratum c.F.X d sA sB1)).fiber ⟨z0.val, hz1⟩)
    (H : IsProdValue c d sA sB1 xA ⟨xB0.val, hx1⟩ ⟨z0.val, hz1⟩ vA vB1 V1) :
    IsProdValue c d sA sB0 xA xB0 z0 vA
      ((core c).boundaryIso B sB1 sB0 h xB0.val xB0.property vB1)
      (((((cornerDim c.F.toFlowCategoryDiagram A sA).negOnePow : ℤˣ)) : ℤ) •
        (core c).boundaryIso T (prodStratum c.F.X d sA sB1) (prodStratum c.F.X d sA sB0) hR
          z0.val z0.property V1) := by
  refine hC c d sA sB0 xA xB0 z0 _ _ _ (fun l => ?_)
  obtain ⟨J1, y1, y0, foot1, foot0, hy01⟩ := exists_chartPair c B hB sB0 sB1 h xB0 hx1
  obtain ⟨jB, φB, ψB, jBinj, hjB, hφB0, hdimB, hφB, hψB, hGB, -, hdegB⟩ :=
    faceChart c B sB1 sB0 h J1 (J1.image (restrIdx c.Atl.index h.1)) rfl
  have hjy : (jB y0).val = y1 := Subtype.ext ((hjB y0 y0.val HEq.rfl).trans hy01)
  obtain ⟨I, u', hu', foot'⟩ := (c.Atl.atlas A sA).atlas.covering xA
  obtain ⟨y, rfl⟩ : ∃ y : (c.Atl.atlas A sA).atlas.Regular I, y.val = u' := ⟨⟨u', hu'⟩, rfl⟩
  have hrP1 := c.Atl.identification.prod_isRestrictionOfProd d sA sB1
  have hrP0 := c.Atl.identification.prod_isRestrictionOfProd d sA sB0
  obtain ⟨f1, hf1v, hf1bd⟩ := exists_regHomeoProd _ _ _ hrP1 I J1
  obtain ⟨f0, hf0v, -⟩ := exists_regHomeoProd _ _ _ hrP0 I (J1.image (restrIdx c.Atl.index h.1))
  obtain ⟨φ1, hφ10, hdim1, hφ1L, hφ1R⟩ := exists_obsProd (c.Atl.atlas A sA).atlas.lab
    (c.Atl.atlas B sB1).atlas.lab (c.Atl.atlas T (prodStratum c.F.X d sA sB1)).atlas.lab
    (prodIdx c.Atl.index d sA sB1) hrP1.1 hrP1.2.1 hrP1.2.2.1 I J1
  obtain ⟨φ0, hφ00, hdim0, hφ0L, hφ0R⟩ := exists_obsProd (c.Atl.atlas A sA).atlas.lab
    (c.Atl.atlas B sB0).atlas.lab (c.Atl.atlas T (prodStratum c.F.X d sA sB0)).atlas.lab
    (prodIdx c.Atl.index d sA sB0) hrP0.1 hrP0.2.1 hrP0.2.2.1 I
    (J1.image (restrIdx c.Atl.index h.1))
  have hK : (I.disjSum (J1.image (restrIdx c.Atl.index h.1))).image
        (prodIdx c.Atl.index d sA sB0) =
      ((I.disjSum J1).image (prodIdx c.Atl.index d sA sB1)).image
        (restrIdx c.Atl.index hR.1) :=
    image_prod_right I J1 _ _ _ _ (fun a => rfl) (fun b => rfl)
  obtain ⟨jT, φT, ψT, jTinj, hjT, hφT0, hdimT, hφT, hψT, hGT, hgenT, hdegT⟩ :=
    faceChart c T (prodStratum c.F.X d sA sB1) (prodStratum c.F.X d sA sB0) hR
      ((I.disjSum J1).image (prodIdx c.Atl.index d sA sB1))
      ((I.disjSum (J1.image (restrIdx c.Atl.index h.1))).image (prodIdx c.Atl.index d sA sB0)) hK
  have compat : ∀ p, (jT (f0 p)).val = f1 (p.1, (jB p.2).val) := by
    intro p
    apply Subtype.ext
    rw [hf1v]
    have hB1 := hjB p.2 p.2.val HEq.rfl
    obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (c.Atl.identification.restr B sB0 sB1 h.1 J1).symm p.2.val :=
      ⟨_, rfl⟩
    rw [← hr1] at hB1
    have h2 : (c.Atl.atlas B sB1).chartLevel J1 (jB p.2).val.val ≤ ⟨sB0, h.1⟩ :=
      hB1 ▸ r1.property
    have e2 : c.Atl.identification.restr B sB0 sB1 h.1 J1 ⟨(jB p.2).val.val, h2⟩ = p.2.val := by
      have : (⟨(jB p.2).val.val, h2⟩ :
          {y // (c.Atl.atlas B sB1).chartLevel J1 y ≤ ⟨sB0, h.1⟩}) = r1 := Subtype.ext hB1
      rw [this, hr1]
      exact (c.Atl.identification.restr B sB0 sB1 h.1 J1).apply_symm_apply _
    have h1 : (c.Atl.atlas A sA).chartLevel I p.1.val ≤ ⟨sA, le_refl sA⟩ :=
      Subtype.coe_le_coe.1 (((c.Atl.atlas A sA).chartLevel _ _).2)
    have e1 := restr_self' c A sA I p.1.val h1
    have hz : (c.Atl.atlas T (prodStratum c.F.X d sA sB1)).chartLevel _
        (c.Atl.identification.prod d sA sB1 I J1 (p.1.val, (jB p.2).val.val)) ≤
        ⟨prodStratum c.F.X d sA sB0, prodStratum_mono c.F.X d (le_refl sA) h.1⟩ := by
      show ((c.Atl.atlas T (prodStratum c.F.X d sA sB1)).chartLevel _
        (c.Atl.identification.prod d sA sB1 I J1 (p.1.val, (jB p.2).val.val))).1 ≤
          prodStratum c.F.X d sA sB0
      rw [c.Atl.identification.prod_level]
      exact prodStratum_mono c.F.X d (((c.Atl.atlas A sA).chartLevel _ _).2) h2
    have key := c.Atl.identification.prod_restr d sA sA sB0 sB1 (le_refl sA) h.1 I J1
      (p.1.val, (jB p.2).val.val) h1 h2 hz
    rw [e2] at key
    have eI : I.image (restrIdx c.Atl.index (le_refl sA)) = I := by
      have e : (restrIdx c.Atl.index (le_refl sA) :
          cornerIndex c.F.toFlowCategoryDiagram c.Atl.index A sA →
            cornerIndex c.F.toFlowCategoryDiagram c.Atl.index A sA) = id := funext fun _ => rfl
      rw [e, Finset.image_id]
    have gen : ∀ (I' : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index A sA))
        (_ : I' = I) (w : (c.Atl.atlas A sA).atlas.charts.space I'), HEq w p.1.val →
        HEq (c.Atl.identification.prod d sA sB0 I' (J1.image (restrIdx c.Atl.index h.1))
            (w, p.2.val))
          (c.Atl.identification.prod d sA sB0 I (J1.image (restrIdx c.Atl.index h.1))
            (p.1.val, p.2.val)) := by
      intro I' hI w hw
      subst hI
      rw [eq_of_heq hw]
    have k2 := (gen _ eI _ e1).symm.trans key
    refine (hjT (f0 p) _ (k2.symm.trans (heq_of_eq (hf0v p).symm))).trans ?_
    rw [Homeomorph.symm_apply_apply]
  have foot1' : GA.Foot (c.Atl.atlas B sB1).atlas.transitions ∅ J1 (jB y0).val.val
      ((c.Atl.atlas B sB1).atlas.base ⟨xB0.val, hx1⟩) := by
    rw [hjy]
    exact foot1
  have foot31 := foot_prod c d sA sB1 xA ⟨xB0.val, hx1⟩ ⟨z0.val, hz1⟩ hz0 I J1 f1 hf1v
    y (jB y0).val foot' foot1'
  have foot30 := foot_prod c d sA sB0 xA xB0 z0 hz0 I _ f0 hf0v y y0 foot' foot0
  have footb : GA.Foot (c.Atl.atlas T (prodStratum c.F.X d sA sB1)).atlas.transitions ∅
      ((I.disjSum J1).image (prodIdx c.Atl.index d sA sB1)) (jT (f0 (y, y0))).val.val
      ((c.Atl.atlas T (prodStratum c.F.X d sA sB1)).atlas.base ⟨z0.val, hz1⟩) := by
    rw [compat (y, y0)]
    exact foot31
  refine ⟨I, _, y, y0, foot', foot0, cmap f0, f0.injective, hf0v, foot30,
    ⟨φ0, φ0.continuous⟩,
    ⟨φ0.injective, hφ00, fun p a => hφ0L p a ⟨_, Finset.mem_image_of_mem _
      (Finset.inl_mem_disjSum.2 a.2)⟩ rfl, fun p b => hφ0R p b ⟨_, Finset.mem_image_of_mem _
      (Finset.inr_mem_disjSum.2 b.2)⟩ rfl⟩, fun w w' W hpush => ?_⟩
  obtain ⟨w1, hw1⟩ : ∃ w1, ψB w1 = w' := ⟨ψB.symm w', ψB.apply_symm_apply _⟩
  obtain ⟨W1, hW1⟩ : ∃ W1, ψT W1 = W := ⟨ψT.symm W, ψT.apply_symm_apply _⟩
  have comm : ∀ p, φT (φ1 p) = φ0 (p.1, φB p.2) := by
    intro p
    funext b
    obtain ⟨sx, hs, hsb⟩ := Finset.mem_image.1 b.2
    rcases sx with a0 | b0
    · have ha0 := Finset.inl_mem_disjSum.1 hs
      have hbK : prodIdx c.Atl.index d sA sB1 (Sum.inl a0) ∈
          (I.disjSum J1).image (prodIdx c.Atl.index d sA sB1) :=
        Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.2 ha0)
      have e1 : HEq (φT (φ1 p) b) (p.1 ⟨a0, ha0⟩) :=
        (hφT (φ1 p) ⟨_, hbK⟩ b (by rw [← hsb]; rfl)).trans (hφ1L p ⟨a0, ha0⟩ ⟨_, hbK⟩ rfl)
      have e2 : HEq (φ0 (p.1, φB p.2) b) (p.1 ⟨a0, ha0⟩) :=
        hφ0L (p.1, φB p.2) ⟨a0, ha0⟩ b (by rw [← hsb])
      exact eq_of_heq (e1.trans e2.symm)
    · obtain ⟨b1, hb1, hbb⟩ := Finset.mem_image.1 (Finset.inr_mem_disjSum.1 hs)
      have hbK : prodIdx c.Atl.index d sA sB1 (Sum.inr b1) ∈
          (I.disjSum J1).image (prodIdx c.Atl.index d sA sB1) :=
        Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.2 hb1)
      have e1 : HEq (φT (φ1 p) b) (p.2 ⟨b1, hb1⟩) :=
        (hφT (φ1 p) ⟨_, hbK⟩ b (by rw [← hsb, ← hbb]; rfl)).trans
          (hφ1R p ⟨b1, hb1⟩ ⟨_, hbK⟩ rfl)
      have hbJ0 : restrIdx c.Atl.index h.1 b1 ∈ J1.image (restrIdx c.Atl.index h.1) :=
        Finset.mem_image_of_mem _ hb1
      have e2 : HEq (φ0 (p.1, φB p.2) b) (p.2 ⟨b1, hb1⟩) :=
        (hφ0R (p.1, φB p.2) ⟨_, hbJ0⟩ b (by rw [← hsb, ← hbb])).trans
          (hφB p.2 ⟨b1, hb1⟩ ⟨_, hbJ0⟩ rfl)
      exact eq_of_heq (e1.trans e2.symm)
  have hdim1' := regDim_prod c d sA sB1 I J1 y (jB y0).val (f1 (y, (jB y0).val)) hdim1
  have hdim0' := regDim_prod c d sA sB0 I _ y y0 (f0 (y, y0)) hdim0
  have push1 : PushesTo (⟨φ1, φ1.continuous⟩ : C(_, _)) (0, 0) 0
      (HA.pointCrossBilinear ℤ l (0 : GA.E (c.Atl.atlas A sA).atlas.lab I)
        (0 : GA.E (c.Atl.atlas B sB1).atlas.lab J1) (GA.dimE (c.Atl.atlas A sA).atlas.lab I)
        (GA.dimE (c.Atl.atlas B sB1).atlas.lab J1) w w1)
      (m := GA.dimE (c.Atl.atlas T (prodStratum c.F.X d sA sB1)).atlas.lab
        ((I.disjSum J1).image (prodIdx c.Atl.index d sA sB1))) W1 := by
    refine push_obs l 0 0 0 0 0 0 (Homeomorph.refl _) φB φT φ1 φ0 φ1.continuous φ0.continuous
      φ1.injective φ0.injective rfl hφB0 hφT0 hφ10 hφ00 comm (p' := GA.dimE
        (c.Atl.atlas A sA).atlas.lab I)
      (q' := GA.dimE (c.Atl.atlas B sB0).atlas.lab (J1.image (restrIdx c.Atl.index h.1)))
      rfl hdimB.symm hdim1.symm w w w1 w' W1 W (fun hh => ?_) (hw1 ▸ hψB w1) hpush
      (hW1 ▸ hψT W1)
    exact heq_of_eq (pointMap_idc _ hh _ _)
  have G := H l I J1 y (jB y0).val foot' foot1' (cmap f1) f1.injective hf1v foot31
    ⟨φ1, φ1.continuous⟩
    ⟨φ1.injective, hφ10, fun p a => hφ1L p a ⟨_, Finset.mem_image_of_mem _
      (Finset.inl_mem_disjSum.2 a.2)⟩ rfl, fun p b => hφ1R p b ⟨_, Finset.mem_image_of_mem _
      (Finset.inr_mem_disjSum.2 b.2)⟩ rfl⟩ w w1 W1 push1
  have B2 := hGB xB0.val xB0.property y0 foot0 foot1' vB1 w1
  rw [hw1] at B2
  have B3 := hGT z0.val z0.property (f0 (y, y0)) foot30 footb V1 W1
  rw [hW1] at B3
  have h3b := isOr_heq (core c) T (prodStratum c.F.X d sA sB1) _ ⟨z0.val, hz1⟩ _ _
    (compat (y, y0)) footb foot31 V1 W1
  have res := germProd_faceR l f1 hf1bd hdim1' f0 hdim0' (hdegB y0) jB jBinj jT jTinj compat
    _ y y0 h3b G B2 B3 (hgenT z0.val z0.property (f0 (y, y0)) foot30 footb)
  have hcc : (((((cornerDim c.F.toFlowCategoryDiagram A sA).negOnePow : ℤˣ)) : ℤ)) *
      (((((cornerDim c.F.toFlowCategoryDiagram A sA).negOnePow : ℤˣ)) : ℤ)) = 1 := by
    rcases Int.units_eq_one_or (cornerDim c.F.toFlowCategoryDiagram A sA).negOnePow with e | e <;>
      rw [e] <;> rfl
  have res2 := germProd_sign l f0 _ _ hcc y y0 _ _ _ res
  have hN := ImplicitAtlas.Full.FA.ResolutionPullback.Orient.regDim_int
    (c.Atl.atlas A sA).atlas I y
  have hcB : cornerDim c.F.toFlowCategoryDiagram B sB1 =
      cornerDim c.F.toFlowCategoryDiagram B sB0 + 1 := by
    have hcod : sB0.codim = sB1.codim + 1 := h.2.2
    unfold cornerDim
    rw [hcod]
    push_cast
    ring
  rw [sign_B _ _ _ _ _ hN hcB] at res2
  have e3 : (core c).isOrientation T (prodStratum c.F.X d sA sB0) _ z0 (f0 (y, y0)) foot30
      (((((cornerDim c.F.toFlowCategoryDiagram A sA).negOnePow : ℤˣ)) : ℤ) •
        (core c).boundaryIso T (prodStratum c.F.X d sA sB1) (prodStratum c.F.X d sA sB0) hR
          z0.val z0.property V1) W =
      (((((cornerDim c.F.toFlowCategoryDiagram A sA).negOnePow : ℤˣ)) : ℤ)) •
        (core c).isOrientation T (prodStratum c.F.X d sA sB0) _ z0 (f0 (y, y0)) foot30
          ((core c).boundaryIso T (prodStratum c.F.X d sA sB1) (prodStratum c.F.X d sA sB0) hR
            z0.val z0.property V1) W := by
    exact map_intCast_smul (AddMonoidHom.mk' (fun v => (core c).isOrientation T
      (prodStratum c.F.X d sA sB0) _ z0 (f0 (y, y0)) foot30 v W)
      (fun a b => by simp only [map_add, LinearMap.add_apply])) ℤ ℤ _ _
  show GermProd l (cmap f0) y y0
    (paritySign ((GA.dimE (c.Atl.atlas A sA).atlas.lab I : ℤ) *
      cornerDim c.F.toFlowCategoryDiagram B sB0)) _ _
    ((core c).isOrientation T (prodStratum c.F.X d sA sB0) _ z0 (f0 (y, y0)) foot30 _ W)
  rw [e3]
  exact res2

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

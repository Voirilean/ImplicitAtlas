/-
FIX_XP_PERTURBATION_LIFT_NORM 的回归测试。

XT3_PERTURBATIONS 的反例（`docs/shared/notes/XT3_PERTURBATIONS-refutation/`）利用了
`SA.SectionModelComparison` 没有归一化：把 `κ`、`κrel` 同乘 2 仍是合法比较。这里证明加入
`XP.IsNormalisedComparison` 之后这一步走不通，并在单点模型上检查该条件没有变成空条件。

* `normalised_kappa_unique`：同一组数据的两个归一化比较，`κ` 处处相等；
* `two_smul_not_normalised`：`κ` 非零的归一化比较乘 2 后不再归一化；
* `point_two_smul_not_normalised`：单点模型上任何归一化比较乘 2 都被排除；
* `point_exists_normalised`：单点模型上任何比较乘一个非零有理数后归一化。
-/
import ImplicitAtlas.Specs.Full.XP.PerturbationBridge
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.ChainMap
import VirtualFundamentalClass.Impl.VirtualFundamentalClass

open Bundle CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false
noncomputable section

namespace ImplicitAtlas.Full.XP.LiftNormRegression

open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.XP

/-! ## 秩一性：定向类与定向生成元 -/

section Orientation

theorem orientationMap_cancel (r : ℕ) {V W : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W) :
    orientationMap ℚ r L ≫ orientationMap ℚ r L.symm = 𝟙 _ := by
  have key : ∀ (g : C(V, V)) (hg : Set.MapsTo g ({0} : Set V)ᶜ ({0} : Set V)ᶜ),
      g = ContinuousMap.id V →
        HA.pairMap ℚ ({0} : Set V)ᶜ ({0} : Set V)ᶜ g hg = 𝟙 _ := by
    intro g hg e
    subst e
    exact HA.pairMap_id ℚ _ _
  unfold vectorOrientation orientationMap
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans ?_
  rw [HA.pairMap_comp, key _ _ (by
    ext v
    exact L.symm_apply_apply v), HomologicalComplex.homologyMap_id]
  rfl

theorem orientationMap_left_inverse (r : ℕ) {V W : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W)
    (y : vectorOrientation ℚ r V) :
    orientationMap ℚ r L.symm (orientationMap ℚ r L y) = y := by
  have h := ConcreteCategory.congr_hom (orientationMap_cancel r L) y
  exact h

theorem orientationMap_injective (r : ℕ) {V W : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W) :
    Function.Injective (orientationMap ℚ r L) :=
  Function.LeftInverse.injective (orientationMap_left_inverse r L)

theorem orientationMap_surjective (r : ℕ) {V W : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W) :
    Function.Surjective (orientationMap ℚ r L) := by
  intro w
  refine ⟨orientationMap ℚ r L.symm w, ?_⟩
  have h := orientationMap_left_inverse r L.symm w
  exact h

/-- 模型纤维的定向类生成整个定向线。 -/
theorem orientationClass_spans (m : ℕ) (o : Orientation ℝ (VFC.Rn m) (Fin m))
    (y : vectorOrientation ℚ m (VFC.Rn m)) : ∃ a : ℚ, y = a • orientationClass ℚ m o := by
  classical
  obtain ⟨a, ha⟩ := (standardGenerator_bijective ℚ m).2 y
  have hsq : ∀ b : ℚ, (b = 1 ∨ b = -1) → b * b = 1 := by
    rintro b (rfl | rfl) <;> norm_num
  refine ⟨a * (if VFC.frameSign (EuclideanSpace.basisFun (Fin m) ℝ).toBasis o = 1 then (1 : ℚ)
    else -1), ?_⟩
  unfold orientationClass
  rw [smul_smul, mul_assoc, hsq _ (by split_ifs <;> simp), mul_one]
  exact ha.symm

theorem orientationClass_ne_zero (m : ℕ) (o : Orientation ℝ (VFC.Rn m) (Fin m)) :
    orientationClass ℚ m o ≠ 0 := by
  classical
  intro h
  unfold orientationClass at h
  have h0 := (standardGenerator_bijective ℚ m).1 (a₁ := if VFC.frameSign
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis o = 1 then (1 : ℚ) else -1) (a₂ := 0)
    (by simpa using h)
  split_ifs at h0 <;> norm_num at h0

/-- `L` 之下对应定向类的元素生成 `o_V`。 -/
theorem spans_of_orientationMap {m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (L : V ≃L[ℝ] VFC.Rn m) (o : Orientation ℝ (VFC.Rn m) (Fin m))
    (ε : vectorOrientation ℚ m V) (hε : orientationMap ℚ m L ε = orientationClass ℚ m o)
    (y : vectorOrientation ℚ m V) : ∃ a : ℚ, y = a • ε := by
  obtain ⟨a, ha⟩ := orientationClass_spans m o (orientationMap ℚ m L y)
  refine ⟨a, orientationMap_injective m L ?_⟩
  rw [map_smul, hε]
  exact ha

theorem ne_zero_of_orientationMap {m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (L : V ≃L[ℝ] VFC.Rn m) (o : Orientation ℝ (VFC.Rn m) (Fin m))
    (ε : vectorOrientation ℚ m V) (hε : orientationMap ℚ m L ε = orientationClass ℚ m o) :
    ε ≠ 0 := by
  intro h
  rw [h, map_zero] at hε
  exact orientationClass_ne_zero m o hε.symm

end Orientation

/-! ## 紧茎与定向层茎的同构 -/

section Stalk

variable {X : Type} [TopologicalSpace X] (O : GA.OrientationSystem X ℚ)

/-- 在空集上消失是空条件。 -/
def fromTop : O.openModule.Hom (VA.vanishingOpen O (∅ : Set X)) where
  app U := ModuleCat.ofHom
    (LinearMap.codRestrict (VA.vanishingSubmodule O (∅ : Set X) U.unop) LinearMap.id
      (fun _ _ _ hB => hB.elim))
  naturality _ _ _ := rfl

theorem fromTop_incl : fromTop O ≫ VA.vanishingIncl O ∅ = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  rfl

theorem incl_fromTop : VA.vanishingIncl O ∅ ≫ fromTop O = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  rfl

/-- `valueAt` 在单点上的值。 -/
theorem valueAt_point (x : X) (w : HA.compactStalk (VA.orientationSections O ∅) x) :
    VA.valueAt O ∅ ⟨{x}, isCompact_singleton⟩ x (Set.mem_singleton x) w =
      HA.aroundStalkMap (VA.vanishingIncl O ∅) {x} w := by
  have h : (VA.orientationSections O ∅).res ⟨{x}, isCompact_singleton⟩
      ⟨{x}, isCompact_singleton⟩ (Set.singleton_subset_iff.mpr (Set.mem_singleton x)) = 𝟙 _ :=
    (VA.orientationSections O ∅).res_id _
  unfold VA.valueAt
  rw [h]
  rfl

theorem stalk_up_down (x : X) (w : HA.compactStalk (VA.orientationSections O ∅) x) :
    HA.aroundStalkMap (fromTop O) {x} (HA.aroundStalkMap (VA.vanishingIncl O ∅) {x} w) = w := by
  have h : HA.aroundStalkMap (VA.vanishingIncl O ∅) {x} ≫ HA.aroundStalkMap (fromTop O) {x}
      = 𝟙 _ := by
    rw [← HA.aroundStalkMap_comp, incl_fromTop, HA.aroundStalkMap_id]
  exact ConcreteCategory.congr_hom h w

theorem stalk_down_up (x : X) (u : O.fiber x) :
    HA.aroundStalkMap (VA.vanishingIncl O ∅) {x} (HA.aroundStalkMap (fromTop O) {x} u) = u := by
  have h : HA.aroundStalkMap (fromTop O) {x} ≫ HA.aroundStalkMap (VA.vanishingIncl O ∅) {x}
      = 𝟙 _ := by
    rw [← HA.aroundStalkMap_comp, fromTop_incl, HA.aroundStalkMap_id]
  exact ConcreteCategory.congr_hom h u

theorem valueAt_injective (x : X) (w w' : HA.compactStalk (VA.orientationSections O ∅) x)
    (h : VA.valueAt O ∅ ⟨{x}, isCompact_singleton⟩ x (Set.mem_singleton x) w =
      VA.valueAt O ∅ ⟨{x}, isCompact_singleton⟩ x (Set.mem_singleton x) w') : w = w' := by
  rw [valueAt_point, valueAt_point] at h
  have := congrArg (HA.aroundStalkMap (fromTop O) {x}) h
  rwa [stalk_up_down, stalk_up_down] at this

end Stalk

/-! ## 归一化比较的唯一性 -/

/-- 两个常系数模型映射由生成元公式确定，故相等。 -/
theorem constantModelMap_unique {X : Type} [TopologicalSpace X] {F : HA.CompactModule ℚ X}
    (S : DualSetup F (ModuleCat.of ℚ ℚ)) (t : ∀ x : X, HA.compactStalk F x)
    {e₁ e₂ : InverseComplex.Hom ((localNerveSystem ℚ S.B).reindex (fineInclusion S t))
      ((nerveSystem ℚ X).reindex (fineForget S t))}
    (h₁ : IsConstantModelMap S t e₁) (h₂ : IsConstantModelMap S t e₂) : e₁ = e₂ := by
  apply InverseComplex.Hom.ext
  funext T
  have key : ∀ p : ℕ, ((e₁.app T).f (-(p : ℤ))).hom ∘ₗ localChain S.B T.val p =
      ((e₂.app T).f (-(p : ℤ))).hom ∘ₗ localChain S.B T.val p := by
    intro p
    apply DirectSum.linearMap_ext
    intro σ
    apply LinearMap.ext
    intro m
    obtain ⟨x, hx⟩ := σ.2.2
    apply (nerveCoordinates ℚ T.val.val p).injective
    exact (h₁ T p σ m x (hx _ (transportMin_mem σ))).trans
      (h₂ T p σ m x (hx _ (transportMin_mem σ))).symm
  apply HomologicalComplex.hom_ext
  intro n
  match n with
  | .ofNat 0 =>
    apply ModuleCat.hom_ext
    exact key 0
  | .ofNat (k + 1) =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    haveI : Subsingleton ((((localNerveSystem ℚ S.B).reindex (fineInclusion S t)).obj T).X
        (Int.ofNat (k + 1))) := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    rw [Subsingleton.elim w 0, map_zero, map_zero]
  | .negSucc p =>
    apply ModuleCat.hom_ext
    exact key (p + 1)

section Unique

variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (s : VFC.Sec n r E)
  [CompactSpace ↥(VFC.zeros s)] {O : GA.OrientationSystem ↥(VFC.zeros s) ℚ}
  (θ : FibreComparison ℚ s O)

/-- 定向生成元张成定向层的茎。 -/
theorem orientedGenerator_spans {x : ↥(VFC.zeros s)} {u : O.fiber x}
    (hu : IsOrientedGenerator oB oE s O θ x u) (w : O.fiber x) : ∃ a : ℚ, w = a • u := by
  obtain ⟨ε, η, hε, hη, hθ⟩ := hu
  obtain ⟨a, ha⟩ := spans_of_orientationMap _ _ η hη (θ x w ε)
  refine ⟨a, (θ x).injective ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨b, hb⟩ := spans_of_orientationMap _ _ ε hε y
  rw [hb, map_smul, map_smul, map_smul, LinearMap.smul_apply, hθ, ha]

theorem orientedGenerator_ne_zero {x : ↥(VFC.zeros s)} {u : O.fiber x}
    (hu : IsOrientedGenerator oB oE s O θ x u) : u ≠ 0 := by
  obtain ⟨ε, η, hε, hη, hθ⟩ := hu
  intro h
  rw [h, map_zero, LinearMap.zero_apply] at hθ
  exact ne_zero_of_orientationMap _ _ η hη hθ.symm

theorem orientedGenerator_unique {x : ↥(VFC.zeros s)} {u u' : O.fiber x}
    (hu : IsOrientedGenerator oB oE s O θ x u) (hu' : IsOrientedGenerator oB oE s O θ x u') :
    u = u' := by
  obtain ⟨ε, η, hε, hη, hθ⟩ := hu
  obtain ⟨ε', η', hε', hη', hθ'⟩ := hu'
  have e1 : ε' = ε := orientationMap_injective r _ (hε'.trans hε.symm)
  have e2 : η' = η := orientationMap_injective n _ (hη'.trans hη.symm)
  rw [e1, e2] at hθ'
  apply (θ x).injective
  apply LinearMap.ext
  intro y
  obtain ⟨b, hb⟩ := spans_of_orientationMap _ _ ε hε y
  rw [hb, map_smul, map_smul, hθ, hθ']

variable {m : ℕ} (A : SectionDataAtlas s (Fin m)) [CompactSpace ↥A.toGA.boundary]
  {h : GA.UnitsAt A.toGA.lab ℚ} {I : VirtualInput A.toGA ℚ h O} {W : VirtualResolution I}

/-- 同一组数据的两个归一化比较有相同的 `κ`。 -/
theorem normalised_kappa_unique {C₁ C₂ : SectionModelComparison s A h O I W}
    (h₁ : IsNormalisedComparison oB oE s A θ C₁) (h₂ : IsNormalisedComparison oB oE s A θ C₂)
    (k : ℤ) : C₁.κ k = C₂.κ k := by
  obtain ⟨t₁, ht₁, hmono, e₁, he₁, hκ₁⟩ := h₁
  obtain ⟨t₂, ht₂, -, e₂, he₂, hκ₂⟩ := h₂
  have ht : t₁ = t₂ := by
    funext x
    exact valueAt_injective O x _ _ (orientedGenerator_unique oB oE s θ (ht₁ x) (ht₂ x))
  subst ht
  have he : e₁ = e₂ := constantModelMap_unique W.S t₁ he₁ he₂
  subst he
  haveI := hmono k
  exact (cancel_mono (HomologicalComplex.homologyMap
    (limitRestriction (nerveSystem ℚ ↥(VFC.zeros s)) (fineForget W.S t₁)) (-k))).mp
    ((hκ₁ k).trans (hκ₂ k).symm)

/-- 把比较映射整体乘一个非零有理数；它仍满足 `SectionModelComparison` 的全部字段。 -/
def scaleComparison (c : ℚ) (hc : c ≠ 0) (C : SectionModelComparison s A h O I W) :
    SectionModelComparison s A h O I W where
  κ k := c • C.κ k
  κrel k := c • C.κrel k
  iso k := by
    haveI : IsIso (C.κ k) := C.iso k
    refine ⟨⟨c⁻¹ • inv (C.κ k), ?_, ?_⟩⟩
    · rw [Linear.smul_comp, Linear.comp_smul, IsIso.hom_inv_id, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    · rw [Linear.smul_comp, Linear.comp_smul, IsIso.inv_hom_id, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
  toRelative k := by
    rw [Linear.smul_comp, Linear.comp_smul, C.toRelative k]

/-- 反例用到的步骤被排除：`κ` 非零的归一化比较乘 2 后不再归一化。 -/
theorem two_smul_not_normalised {C : SectionModelComparison s A h O I W}
    (hC : IsNormalisedComparison oB oE s A θ C) {k : ℤ} (hk : C.κ k ≠ 0) :
    ¬ IsNormalisedComparison oB oE s A θ
      (scaleComparison s A 2 two_ne_zero C) := by
  intro h2
  have e : C.κ k = (2 : ℚ) • C.κ k :=
    normalised_kappa_unique oB oE s θ A hC h2 k
  rw [two_smul] at e
  exact hk (self_eq_add_right.mp e)

end Unique

/-! ## 两两可比的索引上的导出极限

单点上的划分两两可比，系统只在零次非零。此时导出极限就是索引集上的余链复形，带锥同伦。 -/

section Indiscrete

variable {J : Type} [Preorder J] (F : InverseComplex ℚ J) (φ : ∀ i : J, (F.obj i).X 0 ≃ₗ[ℚ] ℚ)

/-- 把任意次数的链读成有理数（非零次读成 `0`）。 -/
def valueMap (i : J) (m : ℤ) : (F.obj i).X m →ₗ[ℚ] ℚ :=
  if h : m = 0 then (φ i).toLinearMap ∘ₗ (eqToHom (congrArg (F.obj i).X h)).hom else 0

/-- `valueMap` 的右逆。 -/
def ofValue (i : J) (m : ℤ) (c : ℚ) : (F.obj i).X m :=
  if h : m = 0 then (eqToHom (congrArg (F.obj i).X h.symm)).hom ((φ i).symm c) else 0

theorem valueMap_of_ne (i : J) {m : ℤ} (hm : m ≠ 0) (x : (F.obj i).X m) :
    valueMap F φ i m x = 0 := by
  simp [valueMap, hm]

theorem valueMap_zero (i : J) (x : (F.obj i).X 0) : valueMap F φ i 0 x = φ i x := by
  simp [valueMap]

theorem valueMap_ofValue (i : J) (m : ℤ) (c : ℚ) :
    valueMap F φ i m (ofValue F φ i m c) = if m = 0 then c else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [valueMap, ofValue]
  · rw [valueMap_of_ne F φ i hm, if_neg hm]

theorem valueMap_cast (i : J) {a b : ℤ} (h : a = b) (x : (F.obj i).X a) :
    valueMap F φ i b (cast (congrArg (fun k => ((F.obj i).X k : Type)) h) x) =
      valueMap F φ i a x := by
  subst h
  rfl

/-- 全复形链在位置 `(q, σ)` 上的数值。 -/
def totalValue (n : ℤ) (x : (derivedLimit F).X n) (q : ℕ) (σ : Fin (q+1) →o J) : ℚ :=
  valueMap F φ (σ 0) (n - (q : ℤ)) (x q σ)

theorem totalValue_of_ne {n : ℤ} {q : ℕ} (h : n - (q : ℤ) ≠ 0) (x : (derivedLimit F).X n)
    (σ : Fin (q+1) →o J) : totalValue F φ n x q σ = 0 :=
  valueMap_of_ne F φ _ h _

variable (hsub : ∀ (i : J) (m : ℤ), m ≠ 0 → Subsingleton ((F.obj i).X m))

include hsub

theorem total_ext (n : ℤ) (x y : (derivedLimit F).X n)
    (h : ∀ q σ, totalValue F φ n x q σ = totalValue F φ n y q σ) : x = y := by
  funext q σ
  have h' := h q σ
  unfold totalValue at h'
  by_cases hm : n - (q : ℤ) = 0
  · revert h'
    generalize x q σ = a
    generalize y q σ = b
    revert a b
    rw [hm]
    intro a b h'
    rw [valueMap_zero, valueMap_zero] at h'
    exact (φ (σ 0)).injective h'
  · exact (hsub (σ 0) _ hm).elim _ _

theorem internal_zero (i : J) (m : ℤ) (x : (F.obj i).X m) : (F.obj i).d m (m+1) x = 0 := by
  by_cases hm : m = 0
  · exact (hsub i (m+1) (by omega)).elim _ _
  · rw [(hsub i m hm).elim x 0, map_zero]

variable (hstep : ∀ (i j : J) (h : i ≤ j) (x : (F.obj j).X 0), φ i ((F.step h).f 0 x) = φ j x)

include hstep

theorem valueMap_step {i j : J} (h : i ≤ j) (m : ℤ) (x : (F.obj j).X m) :
    valueMap F φ i m ((F.step h).f m x) = valueMap F φ j m x := by
  by_cases hm : m = 0
  · subst hm
    rw [valueMap_zero, valueMap_zero]
    exact hstep i j h x
  · rw [valueMap_of_ne F φ i hm, valueMap_of_ne F φ j hm]

theorem totalValue_d_zero (n : ℤ) (x : (derivedLimit F).X n) (σ : Fin 1 →o J) :
    totalValue F φ (n+1) ((derivedLimit F).d n (n+1) x) 0 σ = 0 := by
  unfold totalValue
  rw [derivedLimit_d_zero, valueMap_cast, internal_zero F hsub, smul_zero, map_zero]
  all_goals (push_cast; omega)

theorem totalValue_d_succ (n : ℤ) (x : (derivedLimit F).X n) (q : ℕ) (σ : Fin (q+2) →o J) :
    totalValue F φ (n+1) ((derivedLimit F).d n (n+1) x) (q+1) σ =
      ∑ k : Fin (q+2), (-1 : ℚ) ^ (k : ℕ) * totalValue F φ n x q (faceChain σ k) := by
  unfold totalValue
  rw [derivedLimit_d_succ, valueMap_cast, map_add, map_smul, internal_zero F hsub, map_zero,
    smul_zero, zero_add, valueMap_cast, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, valueMap_step F φ hsub hstep, smul_eq_mul]
  rfl
  all_goals (push_cast; omega)

omit hsub hstep

/-- 在 `σ` 前面添一个顶点。 -/
def coneChain (hJ : ∀ i j : J, i ≤ j) (i₀ : J) {q : ℕ} (σ : Fin (q+1) →o J) : Fin (q+2) →o J :=
  ⟨Fin.cons i₀ σ, fun _ _ _ => hJ _ _⟩

theorem faceChain_cone_zero (hJ : ∀ i j : J, i ≤ j) (i₀ : J) {q : ℕ} (σ : Fin (q+1) →o J) :
    faceChain (coneChain hJ i₀ σ) 0 = σ := by
  refine DFunLike.ext _ _ fun k => ?_
  change Fin.cons (α := fun _ => J) i₀ σ ((0 : Fin (q+2)).succAbove k) = σ k
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem faceChain_cone_succ (hJ : ∀ i j : J, i ≤ j) (i₀ : J) {q : ℕ} (σ : Fin (q+2) →o J)
    (j : Fin (q+2)) :
    faceChain (coneChain hJ i₀ σ) j.succ = coneChain hJ i₀ (faceChain σ j) := by
  refine DFunLike.ext _ _ fun k => ?_
  change Fin.cons (α := fun _ => J) i₀ σ (j.succ.succAbove k) =
    Fin.cons (α := fun _ => J) i₀ (faceChain σ j) k
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
    rfl

include hsub hstep

/-- 正次数正合。 -/
theorem exact_pos (hJ : ∀ i j : J, i ≤ j) (i₀ : J) (m : ℤ) (hm : 0 ≤ m)
    (z : (derivedLimit F).X (m+1)) (hz : (derivedLimit F).d (m+1) (m+1+1) z = 0) :
    ∃ y : (derivedLimit F).X m, (derivedLimit F).d m (m+1) y = z := by
  let y : (derivedLimit F).X m := fun q σ =>
    ofValue F φ (σ 0) (m - (q : ℤ)) (totalValue F φ (m+1) z (q+1) (coneChain hJ i₀ σ))
  have hy : ∀ (q : ℕ) (σ : Fin (q+1) →o J), totalValue F φ m y q σ =
      totalValue F φ (m+1) z (q+1) (coneChain hJ i₀ σ) := by
    intro q σ
    have h1 : totalValue F φ m y q σ = if m - (q : ℤ) = 0 then
        totalValue F φ (m+1) z (q+1) (coneChain hJ i₀ σ) else 0 :=
      valueMap_ofValue F φ (σ 0) (m - (q : ℤ)) _
    rw [h1]
    split_ifs with h
    · rfl
    · exact (totalValue_of_ne F φ (by push_cast; omega) z _).symm
  refine ⟨y, total_ext F φ hsub _ _ _ fun q σ => ?_⟩
  cases q with
  | zero =>
    rw [totalValue_d_zero F φ hsub hstep, totalValue_of_ne F φ (by push_cast; omega)]
  | succ q =>
    have h0 : totalValue F φ (m+1+1) ((derivedLimit F).d (m+1) (m+1+1) z) (q+2)
        (coneChain hJ i₀ σ) = 0 := by
      rw [hz]
      exact map_zero (valueMap F φ _ _)
    rw [totalValue_d_succ F φ hsub hstep, Fin.sum_univ_succ, faceChain_cone_zero] at h0
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, faceChain_cone_succ,
      mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib] at h0
    rw [totalValue_d_succ F φ hsub hstep]
    simp only [hy]
    linarith

theorem homology_isZero (hJ : ∀ i j : J, i ≤ j) (i₀ : J) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((derivedLimit F).homology n) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rcases lt_or_gt_of_ne hn with h | h
  · rw [HomologicalComplex.exactAt_iff' _ (n-1) n (n+1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    refine ⟨0, ?_⟩
    have hx : Subsingleton ((derivedLimit F).X n) :=
      ⟨fun a b => total_ext F φ hsub n a b fun q σ => by
        rw [totalValue_of_ne F φ (by omega), totalValue_of_ne F φ (by omega)]⟩
    exact hx.elim _ _
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by ring⟩
    rw [HomologicalComplex.exactAt_iff' _ m (m+1) (m+1+1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact exact_pos F φ hsub hstep hJ i₀ m (by omega) x hx

/-- 零次上同调至多一维。 -/
theorem homology_zero_spanned (hJ : ∀ i j : J, i ≤ j) (i₀ : J)
    (h₁ h₂ : (derivedLimit F).homology 0) (h : h₁ ≠ 0) : ∃ c : ℚ, h₂ = c • h₁ := by
  have surj : Function.Surjective ((derivedLimit F).homologyπ 0) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have inj : Function.Injective ((derivedLimit F).iCycles 0) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨z₁, rfl⟩ := surj h₁
  obtain ⟨z₂, rfl⟩ := surj h₂
  have hd : ∀ z, (derivedLimit F).d 0 (0+1) ((derivedLimit F).iCycles 0 z) = 0 := fun z =>
    ConcreteCategory.congr_hom ((derivedLimit F).iCycles_d 0 (0+1)) z
  let pt : Fin 1 →o J := ⟨fun _ => i₀, fun _ _ _ => le_rfl⟩
  have zero_of : ∀ x : (derivedLimit F).X 0, (derivedLimit F).d 0 (0+1) x = 0 →
      totalValue F φ 0 x 0 pt = 0 → x = 0 := by
    intro x hx h0
    refine total_ext F φ hsub 0 _ _ fun q σ => ?_
    have hz0 : totalValue F φ 0 (0 : (derivedLimit F).X 0) q σ = 0 := map_zero (valueMap F φ _ _)
    rw [hz0]
    cases q with
    | succ q => exact totalValue_of_ne F φ (by push_cast; omega) _ _
    | zero =>
      let τ : Fin 2 →o J := ⟨![σ 0, i₀], fun _ _ _ => hJ _ _⟩
      have h1 : totalValue F φ (0+1) ((derivedLimit F).d 0 (0+1) x) 1 τ = 0 := by
        rw [hx]
        exact map_zero (valueMap F φ _ _)
      rw [totalValue_d_succ F φ hsub hstep, Fin.sum_univ_two] at h1
      have f0 : faceChain τ 0 = pt := by
        refine DFunLike.ext _ _ fun k => ?_
        rw [Fin.fin_one_eq_zero k]
        rfl
      have f1 : faceChain τ 1 = σ := by
        refine DFunLike.ext _ _ fun k => ?_
        rw [Fin.fin_one_eq_zero k]
        rfl
      rw [f0, f1] at h1
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul] at h1
      linarith
  have hne : totalValue F φ 0 ((derivedLimit F).iCycles 0 z₁) 0 pt ≠ 0 := by
    intro h0
    apply h
    have hz : z₁ = 0 := inj ((zero_of _ (hd z₁) h0).trans (map_zero _).symm)
    rw [hz, map_zero]
  refine ⟨totalValue F φ 0 ((derivedLimit F).iCycles 0 z₂) 0 pt /
    totalValue F φ 0 ((derivedLimit F).iCycles 0 z₁) 0 pt, ?_⟩
  set c := totalValue F φ 0 ((derivedLimit F).iCycles 0 z₂) 0 pt /
    totalValue F φ 0 ((derivedLimit F).iCycles 0 z₁) 0 pt with hc
  have hz : z₂ = c • z₁ := by
    apply inj
    rw [map_smul]
    apply sub_eq_zero.mp
    refine zero_of _ (by rw [map_sub, map_smul, hd, hd, smul_zero, sub_zero]) ?_
    have hlin : ∀ a b : (derivedLimit F).X 0, totalValue F φ 0 (a - c • b) 0 pt =
        totalValue F φ 0 a 0 pt - c * totalValue F φ 0 b 0 pt := by
      intro a b
      unfold totalValue
      change valueMap F φ (pt 0) _ (a 0 pt - c • b 0 pt) = _
      rw [map_sub, map_smul, smul_eq_mul]
    rw [hlin, hc, div_mul_cancel₀ _ hne, sub_self]
  rw [hz, map_smul]

/-- 零次上同调非零：常值余圈。 -/
theorem homology_zero_nontrivial (i₀ : J) :
    ∃ h : (derivedLimit F).homology 0, h ≠ 0 := by
  let z : (derivedLimit F).X 0 := fun q σ =>
    ofValue F φ (σ 0) (0 - (q : ℤ)) (if q = 0 then 1 else 0)
  have hz : ∀ (q : ℕ) (σ : Fin (q+1) →o J), totalValue F φ 0 z q σ = if q = 0 then 1 else 0 := by
    intro q σ
    have h1 : totalValue F φ 0 z q σ = if (0 : ℤ) - (q : ℤ) = 0 then
        (if q = 0 then (1 : ℚ) else 0) else 0 :=
      valueMap_ofValue F φ (σ 0) (0 - (q : ℤ)) _
    rw [h1]
    by_cases hq : q = 0
    · subst hq
      simp
    · rw [if_neg hq, ite_self]
  have hdz : (derivedLimit F).d 0 (0+1) z = 0 := by
    refine total_ext F φ hsub _ _ _ fun q σ => ?_
    have h0 : totalValue F φ (0+1) (0 : (derivedLimit F).X (0+1)) q σ = 0 :=
      map_zero (valueMap F φ _ _)
    rw [h0]
    cases q with
    | zero => exact totalValue_d_zero F φ hsub hstep _ _ _
    | succ q =>
      rw [totalValue_d_succ F φ hsub hstep]
      simp only [hz]
      cases q with
      | zero => simp [Fin.sum_univ_two]
      | succ q => simp
  let κ : ModuleCat.of ℚ ℚ ⟶ (derivedLimit F).X 0 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z)
  have hκ : κ ≫ (derivedLimit F).d 0 (0+1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (derivedLimit F).d 0 (0+1) (a • z) = 0
    rw [map_smul, hdz, smul_zero]
  let w := (derivedLimit F).liftCycles κ (0+1) (by simp) hκ (1 : ℚ)
  have hw : (derivedLimit F).iCycles 0 w = z := by
    have h := ConcreteCategory.congr_hom
      ((derivedLimit F).liftCycles_i κ (0+1) (by simp) hκ) (1 : ℚ)
    change (derivedLimit F).iCycles 0 w = (1 : ℚ) • z at h
    rwa [one_smul] at h
  have hX : ∀ x : (derivedLimit F).X (-1), x = 0 := fun x =>
    total_ext F φ hsub _ _ _ fun q σ => by
      rw [totalValue_of_ne F φ (by omega), totalValue_of_ne F φ (by omega)]
  have hd0 : (derivedLimit F).d (-1) 0 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [hX x, map_zero, map_zero]
  haveI := (derivedLimit F).isIso_homologyπ (-1) 0 (by simp) hd0
  refine ⟨(derivedLimit F).homologyπ 0 w, fun h => ?_⟩
  have hw0 : w = 0 :=
    (ConcreteCategory.bijective_of_isIso ((derivedLimit F).homologyπ 0)).1
      (h.trans (map_zero _).symm)
  have hz0 : z = 0 := by rw [← hw, hw0, map_zero]
  have h1 := hz 0 ⟨fun _ => i₀, fun _ _ _ => le_rfl⟩
  have h2 : totalValue F φ 0 z 0 ⟨fun _ => i₀, fun _ _ _ => le_rfl⟩ = 0 := by
    rw [hz0]
    exact map_zero (valueMap F φ _ _)
  rw [h2, if_pos rfl] at h1
  exact zero_ne_one h1

end Indiscrete

/-! ## 单点上的划分、神经与局部系统 -/

section PointNerve

variable {X : Type} [TopologicalSpace X] [Subsingleton X] [Nonempty X]

theorem pieces_le (P Q : Pieces X) : P ≤ Q := by
  intro F _
  obtain ⟨E, hE, hx⟩ := P.covers (Classical.arbitrary X)
  refine ⟨E, hE, fun y _ => ?_⟩
  rw [Subsingleton.elim y (Classical.arbitrary X)]
  exact hx

theorem piece_unique (P : Pieces X) {E F : ↥P.parts} (hE : E.val.Nonempty) (hF : F.val.Nonempty) :
    E = F := by
  obtain ⟨x, hx⟩ := hE
  obtain ⟨y, hy⟩ := hF
  apply Subtype.ext
  by_contra h
  exact Set.disjoint_left.mp (P.pairwiseDisjoint E.2 F.2 h) hx (Subsingleton.elim y x ▸ hy)

theorem faces_empty (P : Pieces X) (p : ℕ) : IsEmpty (nerveFaces P (p+1)) := by
  refine ⟨fun S => ?_⟩
  have hc := S.2.1
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.val.card by omega)
  exact hab (piece_unique P (NerveArrow.actual_vertex S a ha) (NerveArrow.actual_vertex S b hb))

/-- 单点的神经只有一个顶点。 -/
instance facesUnique (P : Pieces X) : Unique (nerveFaces P 0) := by
  have h : Nonempty (nerveFaces P 0) := by
    obtain ⟨E, hE, hx⟩ := P.covers (Classical.arbitrary X)
    refine ⟨⟨{⟨E, hE⟩}, Finset.card_singleton _, Classical.arbitrary X, fun v hv => ?_⟩⟩
    rw [Finset.mem_singleton.mp hv]
    exact subset_closure hx
  refine @uniqueOfSubsingleton _ ⟨fun S T => ?_⟩ h.some
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp S.2.1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp T.2.1
  have e : a = b := piece_unique P
    (NerveArrow.actual_vertex S a (by rw [ha]; exact Finset.mem_singleton_self _))
    (NerveArrow.actual_vertex T b (by rw [hb]; exact Finset.mem_singleton_self _))
  apply Subtype.ext
  rw [ha, hb, e]

theorem pullSign_of_card_le_one {I K : Type} [LinearOrder I] [LinearOrder K] (g : I → K)
    (S : Finset I) (hS : S.card ≤ 1) : pullSign g S = 1 := by
  unfold pullSign inversions
  rw [Finset.card_eq_zero.mpr, pow_zero]
  apply Finset.filter_eq_empty_iff.mpr
  intro ab hab h
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
  have e := Finset.card_le_one.mp hS _ h1 _ h2
  rw [e] at h
  exact lt_irrefl _ h.1

theorem vertex_injOn {Y : Type} [TopologicalSpace Y] {P : Pieces X} {Q : Pieces Y}
    (a : NerveArrow P Q) (σ : nerveFaces P 0) : Set.InjOn a.vertex σ.val := by
  intro u hu v hv _
  exact Finset.card_le_one.mp σ.2.1.le u hu v hv

theorem nerveMap_vertex {P Q : Pieces X} (a : NerveArrow P Q) (σ : nerveFaces P 0) (c : ℚ) :
    SA.nerveMap ℚ a 0 (Finsupp.single σ c) =
      Finsupp.single (a.imageFace σ (vertex_injOn a σ)) c := by
  classical
  letI := nerveOrder P
  letI := nerveOrder Q
  unfold SA.nerveMap
  rw [Finsupp.linearCombination_single, dif_pos (vertex_injOn a σ),
    pullSign_of_card_le_one _ _ σ.2.1.le, Int.cast_one, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem nerve_subsingleton (P : Pieces X) (m : ℤ) (hm : m ≠ 0) :
    Subsingleton ((nerveComplex ℚ P).X m) := by
  match m, hm with
  | .ofNat 0, hm => exact (hm rfl).elim
  | .ofNat (_+1), _ => exact inferInstanceAs (Subsingleton (Fin 0 → ℚ))
  | .negSucc p, _ =>
    haveI := faces_empty P p
    exact inferInstanceAs (Subsingleton (nerveFaces P (p+1) →₀ ℚ))

/-- 单点神经的零次链就是 `ℚ`。 -/
def nerveAug (P : Pieces X) : (nerveComplex ℚ P).X 0 ≃ₗ[ℚ] ℚ :=
  (show (nerveComplex ℚ P).X 0 ≃ₗ[ℚ] (nerveFaces P 0 →₀ ℚ) from nerveCoordinates ℚ P 0).trans
    { Finsupp.lapply (R := ℚ) (M := ℚ) (default : nerveFaces P 0) with
      invFun := Finsupp.single (default : nerveFaces P 0)
      left_inv := fun f => (Finsupp.unique_single f).symm
      right_inv := fun _ => Finsupp.single_eq_same }

theorem nerveAug_step (P Q : Pieces X) (h : P ≤ Q) (x : (nerveComplex ℚ Q).X 0) :
    nerveAug P (((nerveSystem ℚ X).step h).f 0 x) = nerveAug Q x := by
  have e : nerveCoordinates ℚ P 0 ((nerveChainMap ℚ (NerveArrow.refine h)).f 0 x) =
      SA.nerveMap ℚ (NerveArrow.refine h) 0 (nerveCoordinates ℚ Q 0 x) :=
    nerveChainMap_apply ℚ (NerveArrow.refine h) 0 x
  change (nerveCoordinates ℚ P 0 ((nerveChainMap ℚ (NerveArrow.refine h)).f 0 x))
    (default : nerveFaces P 0) = (nerveCoordinates ℚ Q 0 x) (default : nerveFaces Q 0)
  rw [e]
  generalize nerveCoordinates ℚ Q 0 x = y
  conv_lhs => rw [Finsupp.unique_single y]
  rw [nerveMap_vertex, Subsingleton.elim
    ((NerveArrow.refine h).imageFace default (vertex_injOn _ _)) (default : nerveFaces P 0),
    Finsupp.single_eq_same]

theorem transport_subsingleton (A : AdaptedPartition ℚ X) (T : A.Refines) (m : ℤ) (hm : m ≠ 0) :
    Subsingleton ((transportComplex ℚ (A.transport T)).X m) := by
  match m, hm with
  | .ofNat 0, hm => exact (hm rfl).elim
  | .ofNat (_+1), _ => exact inferInstanceAs (Subsingleton (Fin 0 → ℚ))
  | .negSucc p, _ =>
    haveI := faces_empty T.val p
    refine ⟨fun a b => ?_⟩
    change (show transportGroup ℚ (A.transport T) (p+1) from a) = b
    exact DFinsupp.ext fun σ => isEmptyElim σ

end PointNerve

/-- 只在零次非零的链映射。 -/
def homOfZero {L N : CochainComplex (ModuleCat.{0} ℚ) ℤ} (g : L.X 0 ⟶ N.X 0)
    (hL : Subsingleton (L.X (-1))) (hN : Subsingleton (N.X 1)) : L ⟶ N where
  f m := if h : m = 0 then eqToHom (congrArg L.X h) ≫ g ≫ eqToHom (congrArg N.X h.symm) else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hj : j = 0
    · obtain rfl : i = -1 := by omega
      subst hj
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rw [hL.elim x 0, map_zero, map_zero]
    · dsimp only
      rw [dif_neg hj, comp_zero]
      by_cases hi : i = 0
      · subst hi
        obtain rfl : j = 1 := by omega
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact hN.elim _ _
      · rw [dif_neg hi, zero_comp]

theorem homOfZero_f {L N : CochainComplex (ModuleCat.{0} ℚ) ℤ} (g : L.X 0 ⟶ N.X 0)
    (hL : Subsingleton (L.X (-1))) (hN : Subsingleton (N.X 1)) : (homOfZero g hL hN).f 0 = g := by
  simp [homOfZero]

/-! ## 单点上的常系数模型映射 -/

section PointModelMap

variable {X : Type} [TopologicalSpace X] [Subsingleton X] [Nonempty X]
  {F : HA.CompactModule ℚ X} (S : DualSetup F (ModuleCat.of ℚ ℚ))
  (t : ∀ x : X, HA.compactStalk F x)

theorem isFineFor_point (T : S.B.Refines) : IsFineFor S t T := by
  intro v x y hx hy
  obtain rfl := Subsingleton.elim x y
  rfl

theorem point_mem_closure {P : Pieces X} {p : ℕ} (σ : nerveFaces P p) :
    Classical.arbitrary X ∈ closure (transportMin σ).val := by
  obtain ⟨y, hy⟩ := σ.2.2
  rw [Subsingleton.elim (Classical.arbitrary X) y]
  exact hy _ (transportMin_mem σ)

/-- 零次分量 `(σ, m) ↦ ⟨m, t⟩ • σ`。 -/
def pointZero (T : FineRefines S t) :
    transportGroup ℚ (S.B.transport T.val) 0 →ₗ[ℚ] NerveGroup ℚ T.val.val 0 :=
  DirectSum.toModule ℚ (nerveFaces T.val.val 0) _ fun σ =>
    LinearMap.smulRight
      (modelCoordinate S t T.val (transportMin σ) (Classical.arbitrary X) (point_mem_closure σ))
      (Finsupp.single σ (1 : ℚ))

theorem pointZero_lof (T : FineRefines S t) (σ : nerveFaces T.val.val 0)
    (m : (S.B.transport T.val).fiber (transportMin σ)) :
    pointZero S t T (DirectSum.lof ℚ _ _ σ m) =
      modelCoordinate S t T.val (transportMin σ) (Classical.arbitrary X) (point_mem_closure σ) m
        • Finsupp.single σ (1 : ℚ) := by
  unfold pointZero
  rw [DirectSum.toModule_lof]
  rfl

theorem coordinate_eqToHom (b b' : ↥S.B.base.parts) (e : b = b') (x : X) (hx : x ∈ closure b.val)
    (hx' : x ∈ closure b'.val) (z : S.B.model b) :
    germPair F (ModuleCat.of ℚ ℚ) S.B S.θ S.ev b' x hx'
        ((eqToHom (congrArg S.B.model e)).hom z) (t x) =
      germPair F (ModuleCat.of ℚ ℚ) S.B S.θ S.ev b x hx z (t x) := by
  subst e
  rfl

theorem coordinate_edge (T : S.B.Refines) (w₁ w₂ : ↥T.val.parts) (e : w₁ = w₂)
    (h : (closure w₁.val ∩ closure w₂.val).Nonempty) (x : X) (hx₁ : x ∈ closure w₁.val)
    (hx₂ : x ∈ closure w₂.val) (z : (S.B.transport T).fiber w₁) :
    modelCoordinate S t T w₂ x hx₂ (transportEdge ℚ (S.B.transport T) w₁ w₂ h z) =
      modelCoordinate S t T w₁ x hx₁ z := by
  subst e
  rw [transportEdge_refl]

theorem pointZero_natural (T T' : FineRefines S t) (h : T ≤ T') :
    ((localNerveSystem ℚ S.B).step ((fineInclusion S t).monotone h)).f 0 ≫
        ModuleCat.ofHom (pointZero S t T) =
      (ModuleCat.ofHom (pointZero S t T') :
          ((localNerveSystem ℚ S.B).obj T'.val).X 0 ⟶ (nerveComplex ℚ T'.val.val).X 0) ≫
        ((nerveSystem ℚ X).step ((fineForget S t).monotone h)).f 0 := by
  have h' : T.val ≤ T'.val := (fineInclusion S t).monotone h
  have hstep : ((localNerveSystem ℚ S.B).step h').f 0 =
      ModuleCat.ofHom (transportPush ℚ (S.B.step h') 0) :=
    transportChainMap_degree ℚ (S.B.step h') 0
  change ((localNerveSystem ℚ S.B).step h').f 0 ≫ ModuleCat.ofHom (pointZero S t T) = _
  rw [hstep]
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro σ
  apply LinearMap.ext
  intro m
  set a := NerveArrow.refine (show T.val.val ≤ T'.val.val from h') with ha
  have hinj : Set.InjOn a.vertex σ.val := vertex_injOn a σ
  change pointZero S t T (transportPush ℚ (S.B.step h') 0 (DirectSum.lof ℚ _ _ σ m)) =
    ((nerveChainMap ℚ a).f 0 (show (nerveComplex ℚ T'.val.val).X 0 from
      pointZero S t T' (DirectSum.lof ℚ _ _ σ m)))
  rw [transportPush_lof (R := ℚ) (S.B.step h') 0 σ m hinj, pointZero_lof]
  letI := nerveOrder T.val.val
  letI := nerveOrder T'.val.val
  have hsign : pullSign a.vertex σ.val = 1 := pullSign_of_card_le_one _ _ σ.2.1.le
  have hR : (nerveChainMap ℚ a).f 0 (show (nerveComplex ℚ T'.val.val).X 0 from
        modelCoordinate S t T'.val (transportMin σ) (Classical.arbitrary X)
          (point_mem_closure σ) m • Finsupp.single σ (1 : ℚ)) =
      modelCoordinate S t T'.val (transportMin σ) (Classical.arbitrary X)
          (point_mem_closure σ) m • (show (nerveComplex ℚ T.val.val).X 0 from
            Finsupp.single (a.imageFace σ hinj) (1 : ℚ)) := by
    have h1 : (nerveChainMap ℚ a).f 0 (show (nerveComplex ℚ T'.val.val).X 0 from
        Finsupp.single σ (1 : ℚ)) = (show (nerveComplex ℚ T.val.val).X 0 from
        Finsupp.single (a.imageFace σ hinj) (1 : ℚ)) :=
      nerveMap_vertex a σ 1
    rw [← h1]
    exact map_smul ((nerveChainMap ℚ a).f 0).hom _ _
  rw [hR]
  have hmin : a.vertex (transportMin σ) = transportMin (a.imageFace σ hinj) := by
    letI := nerveOrder T.val.val
    have hm : transportMin (a.imageFace σ hinj) ∈ σ.val.image a.vertex :=
      transportMin_mem (a.imageFace σ hinj)
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hm
    rw [← e, Finset.card_le_one.mp σ.2.1.le y hy _ (transportMin_mem σ)]
  have hne : (transportMin σ).val.Nonempty :=
    NerveArrow.actual_vertex σ _ (transportMin_mem σ)
  have hv : Classical.arbitrary X ∈ closure (a.vertex (transportMin σ)).val :=
    hmin ▸ point_mem_closure (a.imageFace σ hinj)
  have hc : modelCoordinate S t T.val (transportMin (a.imageFace σ hinj)) (Classical.arbitrary X)
        (point_mem_closure (a.imageFace σ hinj))
        (transportPushCoefficient ℚ (S.B.step h') σ hinj m) =
      modelCoordinate S t T'.val (transportMin σ) (Classical.arbitrary X)
        (point_mem_closure σ) m := by
    unfold transportPushCoefficient
    rw [LinearMap.comp_apply, coordinate_edge S t T.val _ _ hmin _ _ hv, S.B.step_app h' _ hne]
    exact coordinate_eqToHom S t _ _ (S.B.key_refine h' _ hne) _ _ _ _
  rw [hsign, Int.cast_one, one_smul, pointZero_lof, hc]

/-- 单点上的常系数模型映射。 -/
def pointModelMap :
    InverseComplex.Hom ((localNerveSystem ℚ S.B).reindex (fineInclusion S t))
      ((nerveSystem ℚ X).reindex (fineForget S t)) where
  app T := homOfZero
    (L := (localNerveSystem ℚ S.B).obj T.val) (N := nerveComplex ℚ T.val.val)
    (ModuleCat.ofHom (pointZero S t T))
    (transport_subsingleton S.B T.val (-1) (by omega))
    (nerve_subsingleton T.val.val 1 one_ne_zero)
  comm {T T'} h := by
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, homOfZero_f, homOfZero_f]
      exact pointZero_natural S t T T' h
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (nerve_subsingleton T.val.val n hn).elim _ _

theorem pointModelMap_f0 (T : FineRefines S t) :
    ((pointModelMap S t).app T).f 0 = ModuleCat.ofHom (pointZero S t T) :=
  homOfZero_f (L := (localNerveSystem ℚ S.B).obj T.val) (N := nerveComplex ℚ T.val.val)
    (ModuleCat.ofHom (pointZero S t T))
    (transport_subsingleton S.B T.val (-1) (by omega))
    (nerve_subsingleton T.val.val 1 one_ne_zero)

theorem pointModelMap_isConstant : IsConstantModelMap S t (pointModelMap S t) := by
  intro T p σ m x hx
  obtain rfl := Subsingleton.elim x (Classical.arbitrary X)
  cases p with
  | zero =>
    have h0 := pointModelMap_f0 S t T
    change nerveCoordinates ℚ T.val.val 0 ((((pointModelMap S t).app T).f 0)
      (localChain S.B T.val 0 (DirectSum.lof ℚ _ _ σ m))) = _
    rw [h0]
    exact pointZero_lof S t T σ m
  | succ p => exact ((faces_empty T.val.val p).false σ).elim

variable (hspan : ∀ (x : X) (v : HA.compactStalk F x), ∃ a : ℚ, v = a • t x)
  (hne : ∀ x : X, t x ≠ 0)

include hspan hne

theorem modelCoordinate_bijective (T : S.B.Refines) (v : ↥T.val.parts) (x : X)
    (hx : x ∈ closure v.val) : Function.Bijective (modelCoordinate S t T v x hx) := by
  have hg : Function.Bijective (germPair F (ModuleCat.of ℚ ℚ) S.B S.θ S.ev (S.B.key T v) x
      (S.B.incl T v hx)) := by
    have h1 : IsIso (HA.aroundStalkMap S.θ.hom {x}) := by
      refine ⟨⟨HA.aroundStalkMap S.θ.inv {x}, ?_, ?_⟩⟩
      · rw [← HA.aroundStalkMap_comp, Iso.hom_inv_id, HA.aroundStalkMap_id]
      · rw [← HA.aroundStalkMap_comp, Iso.inv_hom_id, HA.aroundStalkMap_id]
    exact (S.ev x).bijective.comp ((ConcreteCategory.bijective_of_isIso
      (HA.aroundStalkMap S.θ.hom {x})).comp
      (ConcreteCategory.bijective_of_isIso
        ((S.B.chart (S.B.key T v)).coord x (S.B.incl T v hx)).inv))
  have happ : Function.Bijective (LinearMap.applyₗ (R := ℚ) (M₂ := ℚ) (t x)) := by
    constructor
    · intro f g h
      apply LinearMap.ext
      intro w
      obtain ⟨a, ha⟩ := hspan x w
      have h' : f (t x) = g (t x) := h
      rw [ha, map_smul, map_smul, h']
    · intro r
      let L := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ (HA.compactStalk F x) (t x))
        ⟨smul_left_injective ℚ (hne x), fun w => (hspan x w).imp fun a h => h.symm⟩
      refine ⟨r • L.symm.toLinearMap, ?_⟩
      have h1 : L.symm (t x) = 1 := L.symm_apply_eq.mpr (one_smul ℚ (t x)).symm
      change r • L.symm (t x) = r
      rw [h1, smul_eq_mul, mul_one]
  exact happ.comp hg

theorem pointZero_bijective (T : FineRefines S t) : Function.Bijective (pointZero S t T) := by
  let σ : nerveFaces T.val.val 0 := default
  have hz : ∀ z : transportGroup ℚ (S.B.transport T.val) 0,
      ∃ w, z = DirectSum.lof ℚ _ _ σ w := by
    intro z
    refine ⟨z σ, DirectSum.ext_component ℚ fun i => ?_⟩
    obtain rfl := Subsingleton.elim i σ
    exact (DirectSum.component.lof_self ℚ
      (M := fun τ : nerveFaces T.val.val 0 => ↥((S.B.transport T.val).fiber (transportMin τ)))
      _ _).symm
  have hc := modelCoordinate_bijective S t hspan hne T.val (transportMin σ)
    (Classical.arbitrary X) (point_mem_closure σ)
  constructor
  · rw [← LinearMap.ker_eq_bot]
    refine LinearMap.ker_eq_bot'.mpr fun z h => ?_
    obtain ⟨w, rfl⟩ := hz z
    rw [pointZero_lof, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_zero] at h
    rw [hc.1 (h.trans (map_zero _).symm), map_zero]
  · intro y
    obtain ⟨w, hw⟩ := hc.2 (y σ)
    refine ⟨DirectSum.lof ℚ _ _ σ w, ?_⟩
    rw [pointZero_lof, hw, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.unique_single y).symm

theorem pointModelMap_app_isIso (T : FineRefines S t) : IsIso ((pointModelMap S t).app T) := by
  have h : ∀ n : ℤ, IsIso (((pointModelMap S t).app T).f n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    by_cases hn : n = 0
    · subst hn
      rw [pointModelMap_f0]
      exact pointZero_bijective S t hspan hne T
    · have h1 := transport_subsingleton S.B T.val n hn
      have h2 := nerve_subsingleton T.val.val n hn
      exact ⟨fun a b _ => h1.elim a b, fun b => ⟨0, h2.elim _ _⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

theorem derivedLimitMap_point_isIso : IsIso (derivedLimitMap (pointModelMap S t)) := by
  have hi := pointModelMap_app_isIso S t hspan hne
  let e' : InverseComplex.Hom ((nerveSystem ℚ X).reindex (fineForget S t))
      ((localNerveSystem ℚ S.B).reindex (fineInclusion S t)) :=
    { app := fun T => by
        haveI := hi T
        exact inv ((pointModelMap S t).app T)
      comm := fun {T T'} h => by
        haveI := hi T
        haveI := hi T'
        show _ ≫ inv ((pointModelMap S t).app T) = inv ((pointModelMap S t).app T') ≫ _
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact ((pointModelMap S t).comm h).symm }
  have h1 : (pointModelMap S t).comp e' = InverseComplex.Hom.id _ := by
    apply InverseComplex.Hom.ext
    funext T
    haveI := hi T
    exact IsIso.hom_inv_id ((pointModelMap S t).app T)
  have h2 : e'.comp (pointModelMap S t) = InverseComplex.Hom.id _ := by
    apply InverseComplex.Hom.ext
    funext T
    haveI := hi T
    exact IsIso.inv_hom_id ((pointModelMap S t).app T)
  refine ⟨⟨derivedLimitMap e', ?_, ?_⟩⟩
  · rw [← derivedLimitMap_comp, h1, derivedLimitMap_id]
  · rw [← derivedLimitMap_comp, h2, derivedLimitMap_id]

end PointModelMap

/-! ## 单点模型上的回归 -/

section PointModel

variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (s : VFC.Sec n r E)
  [CompactSpace ↥(VFC.zeros s)] [Subsingleton ↥(VFC.zeros s)] [Nonempty ↥(VFC.zeros s)]
  {O : GA.OrientationSystem ↥(VFC.zeros s) ℚ} (θ : FibreComparison ℚ s O)
  {m : ℕ} (A : SectionDataAtlas s (Fin m)) [CompactSpace ↥A.toGA.boundary]
  {h : GA.UnitsAt A.toGA.lab ℚ} {I : VirtualInput A.toGA ℚ h O} {W : VirtualResolution I}

/-- 定向生成元总是存在。 -/
theorem exists_orientedGenerator (x : ↥(VFC.zeros s)) :
    ∃ u : O.fiber x, IsOrientedGenerator oB oE s O θ x u := by
  obtain ⟨ε, hε⟩ := orientationMap_surjective r
    ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val
      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val))
    (orientationClass ℚ r (VFC.fibreOrientation oE x.val))
  obtain ⟨η, hη⟩ := orientationMap_surjective n
    ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ x.val
      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
    (orientationClass ℚ n (oB x.val))
  let L := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ (vectorOrientation ℚ r (E x.val)) ε)
    ⟨smul_left_injective ℚ (ne_zero_of_orientationMap _ _ ε hε),
      fun y => (spans_of_orientationMap _ _ ε hε y).imp fun a h => h.symm⟩
  let f : vectorOrientation ℚ r (E x.val) →ₗ[ℚ] vectorOrientation ℚ n (TangentFibre n B x.val) :=
    LinearMap.toSpanSingleton ℚ _ η ∘ₗ L.symm.toLinearMap
  refine ⟨(θ x).symm f, ε, η, hε, hη, ?_⟩
  have h1 : L.symm ε = 1 := L.symm_apply_eq.mpr (one_smul ℚ ε).symm
  rw [(θ x).apply_symm_apply]
  change L.symm ε • η = η
  rw [h1, one_smul]

/-- 单点模型上任何比较的零次分量都非零。 -/
theorem point_kappa_ne_zero (C : SectionModelComparison s A h O I W) : C.κ 0 ≠ 0 := by
  intro h0
  obtain ⟨z, hz⟩ := homology_zero_nontrivial (nerveSystem ℚ ↥(VFC.zeros s))
    (fun P => nerveAug P) (fun P m hm => nerve_subsingleton P m hm)
    (fun P Q hPQ x => nerveAug_step P Q hPQ x) W.S.B.base
  haveI : IsIso (C.κ 0) := C.iso 0
  apply hz
  have e : (C.κ 0) ((inv (C.κ 0)) (show SteenrodH ℚ ↥(VFC.zeros s) 0 from z)) = z :=
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (C.κ 0)) _
  exact e.symm.trans (ConcreteCategory.congr_hom h0 _)

/-- 回归：单点模型上，归一化比较乘 2 后不再归一化。 -/
theorem point_two_smul_not_normalised {C : SectionModelComparison s A h O I W}
    (hC : IsNormalisedComparison oB oE s A θ C) :
    ¬ IsNormalisedComparison oB oE s A θ (scaleComparison s A 2 two_ne_zero C) :=
  two_smul_not_normalised oB oE s θ A hC (point_kappa_ne_zero s A C)

set_option maxHeartbeats 2000000 in
/-- 非空性：单点模型上，任何比较乘一个非零有理数后归一化。 -/
theorem point_exists_normalised (C : SectionModelComparison s A h O I W) :
    ∃ (c : ℚ) (hc : c ≠ 0),
      IsNormalisedComparison oB oE s A θ (scaleComparison s A c hc C) := by
  choose u hu using fun x => exists_orientedGenerator oB oE s θ x
  let t : ∀ x : ↥(VFC.zeros s), HA.compactStalk (VA.orientationSections O ∅) x :=
    fun x => HA.aroundStalkMap (fromTop O) {x} (u x)
  have hval : ∀ x, VA.valueAt O ∅ ⟨{x}, isCompact_singleton⟩ x (Set.mem_singleton x) (t x)
      = u x := by
    intro x
    rw [valueAt_point]
    exact stalk_down_up O x (u x)
  have hspan : ∀ (x : ↥(VFC.zeros s)) (v : HA.compactStalk (VA.orientationSections O ∅) x),
      ∃ a : ℚ, v = a • t x := by
    intro x v
    obtain ⟨a, ha⟩ := orientedGenerator_spans oB oE s θ (hu x)
      (HA.aroundStalkMap (VA.vanishingIncl O ∅) {x} v)
    refine ⟨a, ?_⟩
    have h1 := congrArg (HA.aroundStalkMap (fromTop O) {x}) ha
    rw [stalk_up_down, map_smul] at h1
    exact h1
  have hne : ∀ x, t x ≠ 0 := by
    intro x h0
    apply orientedGenerator_ne_zero oB oE s θ (hu x)
    rw [← stalk_down_up O x (u x)]
    change HA.aroundStalkMap (VA.vanishingIncl O ∅) {x} (t x) = 0
    rw [h0, map_zero]
  -- 所有加细都是细的；限制映射与 `lim e` 都是同构
  let toFine : W.S.B.Refines →o FineRefines W.S t :=
    ⟨fun P => ⟨P, isFineFor_point W.S t P⟩, fun _ _ h => h⟩
  let ofPieces : Pieces ↥(VFC.zeros s) →o FineRefines W.S t :=
    ⟨fun P => toFine ⟨P, pieces_le _ P⟩, fun _ _ h => h⟩
  have isoN : IsIso (limitRestriction (nerveSystem ℚ ↥(VFC.zeros s)) (fineForget W.S t)) := by
    refine ⟨⟨limitRestriction ((nerveSystem ℚ ↥(VFC.zeros s)).reindex (fineForget W.S t))
      ofPieces, ?_, ?_⟩⟩
    · apply HomologicalComplex.hom_ext
      intro k
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    · apply HomologicalComplex.hom_ext
      intro k
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
  have isoL : IsIso (limitRestriction (localNerveSystem ℚ W.S.B) (fineInclusion W.S t)) := by
    refine ⟨⟨limitRestriction ((localNerveSystem ℚ W.S.B).reindex (fineInclusion W.S t))
      toFine, ?_, ?_⟩⟩
    · apply HomologicalComplex.hom_ext
      intro k
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    · apply HomologicalComplex.hom_ext
      intro k
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
  have isoE := derivedLimitMap_point_isIso W.S t hspan hne
  let res := fun k : ℤ => HomologicalComplex.homologyMap
    (limitRestriction (nerveSystem ℚ ↥(VFC.zeros s)) (fineForget W.S t)) (-k)
  let α := fun k : ℤ => HomologicalComplex.homologyMap
    (limitRestriction (localNerveSystem ℚ W.S.B) (fineInclusion W.S t) ≫
      derivedLimitMap (pointModelMap W.S t)) (-k)
  have hres : ∀ k, IsIso (res k) := fun k => by
    haveI := isoN
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ (-k)))
  have hα : ∀ k, IsIso (α k) := fun k => by
    haveI := isoL
    haveI := isoE
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ (-k)))
  have key : ∃ c : ℚ, c ≠ 0 ∧ ∀ k, c • (C.κ k ≫ res k) = α k := by
    have hzero : ∀ k : ℤ, k ≠ 0 → IsZero ((derivedLimit
        ((nerveSystem ℚ ↥(VFC.zeros s)).reindex (fineForget W.S t))).homology (-k)) := by
      intro k hk
      exact homology_isZero ((nerveSystem ℚ ↥(VFC.zeros s)).reindex (fineForget W.S t))
        (fun T => nerveAug _) (fun T m hm => nerve_subsingleton _ m hm)
        (fun T T' _ x => nerveAug_step _ _ (pieces_le _ _) x)
        (fun _ _ => pieces_le _ _) (ofPieces W.S.B.base) (-k) (neg_ne_zero.mpr hk)
    have main : ∃ c : ℚ, c ≠ 0 ∧ c • (C.κ 0 ≫ res 0) = α 0 := by
      haveI : IsIso (C.κ 0) := C.iso 0
      haveI := hres 0
      haveI := hα 0
      let β := C.κ 0 ≫ res 0
      have hβ : Function.Bijective β :=
        ConcreteCategory.bijective_of_isIso (C.κ 0 ≫ res 0)
      have hαb : Function.Bijective (α 0) := ConcreteCategory.bijective_of_isIso (α 0)
      by_cases hM : ∀ y : (localSteenrod ℚ W.S.B).homology (-(0 : ℤ)), y = 0
      · refine ⟨1, one_ne_zero, ?_⟩
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        rw [hM y, map_zero, map_zero]
      · obtain ⟨y, hy⟩ := not_forall.mp hM
        have hβy : β y ≠ 0 := fun h0 => hy (hβ.1 (h0.trans (map_zero _).symm))
        have spanned := fun w => homology_zero_spanned
          ((nerveSystem ℚ ↥(VFC.zeros s)).reindex (fineForget W.S t))
          (fun T => nerveAug _) (fun T m hm => nerve_subsingleton _ m hm)
          (fun T T' _ x => nerveAug_step _ _ (pieces_le _ _) x)
          (fun _ _ => pieces_le _ _) (ofPieces W.S.B.base) (β y) w hβy
        obtain ⟨c, hc⟩ := spanned (α 0 y)
        have hc0 : c ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at hc
          exact hy (hαb.1 (hc.trans (map_zero _).symm))
        refine ⟨c, hc0, ?_⟩
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y'
        obtain ⟨d, hd⟩ := spanned (β y')
        have e : y' = d • y := hβ.1 (hd.trans (map_smul β.hom d y).symm)
        change c • β y' = α 0 y'
        rw [e, map_smul β.hom, show α 0 (d • y) = d • α 0 y from map_smul (α 0).hom d y, hc,
          smul_comm]
    obtain ⟨c, hc0, hc⟩ := main
    refine ⟨c, hc0, fun k => ?_⟩
    by_cases hk : k = 0
    · subst hk
      exact hc
    · exact (hzero k hk).eq_of_tgt _ _
  obtain ⟨c, hc0, hc⟩ := key
  refine ⟨c, hc0, t, fun x => ?_, fun k => ?_, pointModelMap W.S t,
    pointModelMap_isConstant W.S t, fun k => ?_⟩
  · rw [hval]
    exact hu x
  · haveI := hres k
    exact inferInstanceAs (Mono (res k))
  · exact (Linear.smul_comp _ _ _ _ _ _).trans (hc k)

end PointModel

/-! ## 反例所用的单点模型 `B = ℝ⁰, r = 0, s = 0` -/

section RefutationModel

abbrev Pt := VFC.Rn 0
abbrev TrivE : Pt → Type := Bundle.Trivial Pt (VFC.Rn 0)

/-- 零秩丛的零截面。 -/
def s₀ : VFC.Sec 0 0 TrivE := VFC.linSec 0 0 0

instance : Subsingleton ↥(VFC.zeros s₀) := by
  unfold s₀
  infer_instance

instance : Nonempty ↥(VFC.zeros s₀) := by
  refine ⟨⟨0, ?_⟩⟩
  unfold s₀
  rw [VFC.zeros_linSec]
  simp

instance : CompactSpace ↥(VFC.zeros s₀) := Finite.compactSpace

variable (oB : ∀ x : Pt, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn 0) x) (Fin 0))
  (oE : ∀ x : Pt, Orientation ℝ (TrivE x) (Fin 0))
  {O : GA.OrientationSystem ↥(VFC.zeros s₀) ℚ} (θ : FibreComparison ℚ s₀ O)
  {m : ℕ} (A : SectionDataAtlas s₀ (Fin m)) [CompactSpace ↥A.toGA.boundary]
  {h : GA.UnitsAt A.toGA.lab ℚ} {I : VirtualInput A.toGA ℚ h O} {W : VirtualResolution I}

/-- 反例模型上：归一化比较乘 2 被排除。 -/
theorem refutation_model_two_smul {C : SectionModelComparison s₀ A h O I W}
    (hC : IsNormalisedComparison oB oE s₀ A θ C) :
    ¬ IsNormalisedComparison oB oE s₀ A θ (scaleComparison s₀ A 2 two_ne_zero C) :=
  point_two_smul_not_normalised oB oE s₀ θ A hC

/-- 反例模型上：归一化条件可以满足。 -/
theorem refutation_model_exists (C : SectionModelComparison s₀ A h O I W) :
    ∃ (c : ℚ) (hc : c ≠ 0),
      IsNormalisedComparison oB oE s₀ A θ (scaleComparison s₀ A c hc C) :=
  point_exists_normalised oB oE s₀ θ A C

end RefutationModel

end ImplicitAtlas.Full.XP.LiftNormRegression

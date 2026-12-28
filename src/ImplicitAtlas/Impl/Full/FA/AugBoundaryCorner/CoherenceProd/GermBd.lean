import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.GermPoint
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.Basic

/-!
Product germ relations in terms of sections of the orientation sheaves, their boundary values, and
the two gluing lemmas: the product relation of two charts induces the product relation of a face of
one factor with the other factor.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega

theorem sign_solve {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) (s : R)
    (X Y : M) (h : s • Y = (-1 : R) ^ k • X) : X = ((-1 : R) ^ k * s) • Y := by
  rw [mul_smul, h, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-! ## Section values -/

section Sections

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  (A : GA.Atlas X ι d) (I : Finset ι)

/-- The stalk identification of the chart. -/
def relPhi : ∀ x : A.Regular I,
    HA.openStalk (GA.regularOrientation A I ℤ) x ≅ GA.chartLine A I x ℤ :=
  Classical.choose (stalkByRelief ι X d A ℤ I)

theorem relPhi_spec :
    GA.ReliefCyclesComputeSections A I ℤ (fun x => (relPhi A I x).hom) :=
  Classical.choose_spec (stalkByRelief ι X d A ℤ I)

variable {A I}

/-- The value of a section of the orientation sheaf at a point. -/
def secVal {U : Opens (A.Regular I)} (a : (GA.regularOrientation A I ℤ).obj U) (y : A.Regular I)
    (hy : y ∈ U) : GA.chartLine A I y ℤ :=
  (relPhi A I y).hom (HA.openGerm (GA.regularOrientation A I ℤ) U y hy a)

theorem secVal_res {U V : Opens (A.Regular I)} (h : V ≤ U)
    (a : (GA.regularOrientation A I ℤ).obj U) (y : A.Regular I) (hy : y ∈ V) :
    secVal ((GA.regularOrientation A I ℤ).res U V h a) y hy = secVal a y (h hy) := by
  unfold secVal
  rw [HA.openGerm_res]

theorem secVal_smul {U : Opens (A.Regular I)} (s : ℤ) (a : (GA.regularOrientation A I ℤ).obj U)
    (y : A.Regular I) (hy : y ∈ U) : secVal (s • a) y hy = s • secVal a y hy := by
  unfold secVal
  simp only [int_smul_eq_zsmul, map_zsmul]

theorem exists_sec (y : A.Regular I) (v : GA.chartLine A I y ℤ) :
    ∃ (U : Opens (A.Regular I)) (hy : y ∈ U) (a : (GA.regularOrientation A I ℤ).obj U),
      secVal a y hy = v := by
  obtain ⟨U, hy, a, ha⟩ := germ_surj (GA.regularOrientation A I ℤ) y ((relPhi A I y).inv v)
  refine ⟨U, hy, a, ?_⟩
  unfold secVal
  rw [ha]
  exact (relPhi A I y).inv_hom_id_apply v

theorem sec_cycle {U : Opens (A.Regular I)} (a : (GA.regularOrientation A I ℤ).obj U)
    (y : A.Regular I) (hy : y ∈ U) :
    ∃ K : KSet (A.Regular I), y ∈ interior K.1 ∧ ∃ hKU : K.1 ⊆ U.1,
      ∃ c : GA.ReliefCycle A I ℤ K, ∀ (z : A.Regular I) (hz : z ∈ K.1),
        c.Represents z hz (secVal a z (hKU hz)) :=
  (relPhi_spec A I).1 U a y hy

theorem cycle_sec (K : KSet (A.Regular I)) (c : GA.ReliefCycle A I ℤ K) :
    ∃ (U : Opens (A.Regular I)) (hKU : K.1 ⊆ U.1) (a : (GA.regularOrientation A I ℤ).obj U),
      ∀ (z : A.Regular I) (hz : z ∈ K.1), c.Represents z hz (secVal a z (hKU hz)) :=
  (relPhi_spec A I).2 K c

theorem rep_unique {K : KSet (A.Regular I)} (c : GA.ReliefCycle A I ℤ K) (z : A.Regular I)
    (hz : z ∈ K.1) (v w : GA.chartLine A I z ℤ) (hv : c.Represents z hz v)
    (hw : c.Represents z hz w) : v = w := by
  by_cases h : z.val ∈ A.charts.bd I
  · rw [rep_bd c z hz h] at hv hw
    exact bdPart_inj A I z h _ _ (isClassOf_unique hv hw)
  · rw [rep_int c z hz h] at hv hw
    exact intPart_inj A I z h _ _ (isClassOf_unique hv hw)

/-- Sections with the same value at a point have the same values nearby. -/
theorem secVal_eventually {U V : Opens (A.Regular I)} (a : (GA.regularOrientation A I ℤ).obj U)
    (b : (GA.regularOrientation A I ℤ).obj V) (y : A.Regular I) (hU : y ∈ U) (hV : y ∈ V)
    (h : secVal a y hU = secVal b y hV) :
    ∀ᶠ y₁ in nhds y, ∀ (h₁ : y₁ ∈ U) (h₂ : y₁ ∈ V), secVal a y₁ h₁ = secVal b y₁ h₂ := by
  have hg : HA.openGerm (GA.regularOrientation A I ℤ) U y hU a =
      HA.openGerm (GA.regularOrientation A I ℤ) V y hV b :=
    (relPhi A I y).toLinearEquiv.injective h
  obtain ⟨W, hyW, hWU, hWV, e⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_res_eq_of_germ_eq
      ℤ (GA.regularOrientation A I ℤ) U V y hU hV a b hg
  filter_upwards [W.2.mem_nhds hyW] with y₁ hy₁ h₁ h₂
  have := secVal_res hWU a y₁ hy₁
  rw [e, secVal_res hWV b y₁ hy₁] at this
  exact this.symm

/-- A cycle with the value of a section at a point has its values nearby. -/
theorem rep_sec {K : KSet (A.Regular I)} (c : GA.ReliefCycle A I ℤ K) (y : A.Regular I)
    (hy : y ∈ interior K.1) {U : Opens (A.Regular I)} (a : (GA.regularOrientation A I ℤ).obj U)
    (hU : y ∈ U) (h : c.Represents y (interior_subset hy) (secVal a y hU)) :
    ∀ᶠ y₁ in nhds y, ∀ (m : y₁ ∈ K.1) (h₁ : y₁ ∈ U), c.Represents y₁ m (secVal a y₁ h₁) := by
  obtain ⟨V, hKV, b, hb⟩ := cycle_sec K c
  have hV : y ∈ V := hKV (interior_subset hy)
  have e : secVal a y hU = secVal b y hV :=
    rep_unique c y (interior_subset hy) _ _ h (hb y (interior_subset hy))
  filter_upwards [secVal_eventually a b y hU hV e] with y₁ hy₁ m h₁
  rw [hy₁ h₁ (hKV m)]
  exact hb y₁ m

theorem chartLine_generator (y : A.Regular I) :
    ∃ g : GA.chartLine A I y ℤ, (∀ x, ∃ r : ℤ, x = r • g) ∧ ∀ r : ℤ, r • g = 0 → r = 0 := by
  obtain ⟨e⟩ := (GA.Impl.LineRank.lineRanks ι X d A ℤ).2.1 I y
  refine ⟨e 1, fun x => ⟨e.symm x, ?_⟩, fun r hr => ?_⟩
  · have h1 : e (e.symm x • (1 : ℤ)) = e.symm x • e 1 := by
      simp only [int_smul_eq_zsmul, map_zsmul]
    rw [smul_eq_mul, mul_one, e.apply_symm_apply] at h1
    exact h1
  · have h1 : e (r • (1 : ℤ)) = r • e 1 := by
      simp only [int_smul_eq_zsmul, map_zsmul]
    rw [smul_eq_mul, mul_one, hr, ← map_zero e] at h1
    exact e.injective h1

end Sections

/-! ## The product relation on sections -/

section Product

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃}
  (l : RelativeShuffleLeibniz ℤ) (f : A₁.Regular I₁ × A₂.Regular I₂ ≃ₜ A₃.Regular I₃)
  (hbd : ∀ p, (f p).val ∈ A₃.charts.bd I₃ ↔ p.1.val ∈ A₁.charts.bd I₁ ∨ p.2.val ∈ A₂.charts.bd I₂)

/-- The product relation of three sections at the interior points of `W`. -/
def ProdOn (s : ℤ) {U₁ : Opens (A₁.Regular I₁)} {U₂ : Opens (A₂.Regular I₂)}
    {U₃ : Opens (A₃.Regular I₃)} (a₁ : (GA.regularOrientation A₁ I₁ ℤ).obj U₁)
    (a₂ : (GA.regularOrientation A₂ I₂ ℤ).obj U₂) (a₃ : (GA.regularOrientation A₃ I₃ ℤ).obj U₃)
    (W : Set (A₁.Regular I₁ × A₂.Regular I₂)) : Prop :=
  ∀ p ∈ W, ∀ (h₁ : p.1 ∈ U₁) (h₂ : p.2 ∈ U₂) (h₃ : f p ∈ U₃)
    (b₁ : p.1.val ∉ A₁.charts.bd I₁) (b₂ : p.2.val ∉ A₂.charts.bd I₂)
    (b₃ : (f p).val ∉ A₃.charts.bd I₃),
    PushesTo (cmap f) p (f p)
      (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I₁) (GA.regDim A₂ I₂)
        (FA.intPart p.1 b₁ (secVal a₁ p.1 h₁)) (FA.intPart p.2 b₂ (secVal a₂ p.2 h₂)))
      (s • FA.intPart (f p) b₃ (secVal a₃ (f p) h₃))

variable {l f}

theorem prodOn_of_germProd (s : ℤ) (y : A₁.Regular I₁) (y' : A₂.Regular I₂)
    {v₁ : GA.chartLine A₁ I₁ y ℤ} {v₂ : GA.chartLine A₂ I₂ y' ℤ}
    {v₃ : GA.chartLine A₃ I₃ (f (y, y')) ℤ} (H : GermProd l (cmap f) y y' s v₁ v₂ v₃)
    {U₁ : Opens (A₁.Regular I₁)} {U₂ : Opens (A₂.Regular I₂)} {U₃ : Opens (A₃.Regular I₃)}
    (a₁ : (GA.regularOrientation A₁ I₁ ℤ).obj U₁) (a₂ : (GA.regularOrientation A₂ I₂ ℤ).obj U₂)
    (a₃ : (GA.regularOrientation A₃ I₃ ℤ).obj U₃) (h₁ : y ∈ U₁) (h₂ : y' ∈ U₂)
    (h₃ : f (y, y') ∈ U₃) (e₁ : secVal a₁ y h₁ = v₁) (e₂ : secVal a₂ y' h₂ = v₂)
    (e₃ : secVal a₃ (f (y, y')) h₃ = v₃) :
    ∃ W : Set (A₁.Regular I₁ × A₂.Regular I₂), IsOpen W ∧ (y, y') ∈ W ∧
      ProdOn l f s a₁ a₂ a₃ W := by
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ := sec_cycle a₁ y h₁
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ := sec_cycle a₂ y' h₂
  obtain ⟨K₃, hK₃, hKU₃, c₃, hc₃⟩ := sec_cycle a₃ (f (y, y')) h₃
  have r₁ : c₁.Represents y (interior_subset hK₁) v₁ := e₁ ▸ hc₁ y (interior_subset hK₁)
  have r₂ : c₂.Represents y' (interior_subset hK₂) v₂ := e₂ ▸ hc₂ y' (interior_subset hK₂)
  have r₃ : c₃.Represents (f (y, y')) (interior_subset hK₃) v₃ :=
    e₃ ▸ hc₃ (f (y, y')) (interior_subset hK₃)
  have HA1 := H K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂ K₃ hK₃ c₃ r₃
  have m1 : ∀ᶠ p in nhds (y, y'), p.1 ∈ K₁.1 :=
    continuous_fst.continuousAt (mem_interior_iff_mem_nhds.1 hK₁)
  have m2 : ∀ᶠ p in nhds (y, y'), p.2 ∈ K₂.1 :=
    continuous_snd.continuousAt (mem_interior_iff_mem_nhds.1 hK₂)
  have m3 : ∀ᶠ p in nhds (y, y'), f p ∈ K₃.1 :=
    f.continuous.continuousAt (mem_interior_iff_mem_nhds.1 hK₃)
  obtain ⟨W, hW, hWo, hyW⟩ := _root_.eventually_nhds_iff.1 (HA1.and (m1.and (m2.and m3)))
  refine ⟨W, hWo, hyW, fun p hp q₁ q₂ q₃ b₁ b₂ b₃ => ?_⟩
  obtain ⟨H1, n1, n2, n3⟩ := hW p hp
  exact H1 n1 n2 n3 b₁ b₂ b₃ _ _ _ (hc₁ _ n1) (hc₂ _ n2) (hc₃ _ n3)

theorem germProd_of_prodOn (s : ℤ) (y : A₁.Regular I₁) (y' : A₂.Regular I₂)
    {v₁ : GA.chartLine A₁ I₁ y ℤ} {v₂ : GA.chartLine A₂ I₂ y' ℤ}
    {v₃ : GA.chartLine A₃ I₃ (f (y, y')) ℤ}
    {U₁ : Opens (A₁.Regular I₁)} {U₂ : Opens (A₂.Regular I₂)} {U₃ : Opens (A₃.Regular I₃)}
    (a₁ : (GA.regularOrientation A₁ I₁ ℤ).obj U₁) (a₂ : (GA.regularOrientation A₂ I₂ ℤ).obj U₂)
    (a₃ : (GA.regularOrientation A₃ I₃ ℤ).obj U₃) (h₁ : y ∈ U₁) (h₂ : y' ∈ U₂)
    (h₃ : f (y, y') ∈ U₃) (e₁ : secVal a₁ y h₁ = v₁) (e₂ : secVal a₂ y' h₂ = v₂)
    (e₃ : secVal a₃ (f (y, y')) h₃ = v₃)
    (hW : ∀ᶠ p in nhds (y, y'), ∀ (q₁ : p.1 ∈ U₁) (q₂ : p.2 ∈ U₂) (q₃ : f p ∈ U₃)
      (b₁ : p.1.val ∉ A₁.charts.bd I₁) (b₂ : p.2.val ∉ A₂.charts.bd I₂)
      (b₃ : (f p).val ∉ A₃.charts.bd I₃),
      PushesTo (cmap f) p (f p)
        (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I₁) (GA.regDim A₂ I₂)
          (FA.intPart p.1 b₁ (secVal a₁ p.1 q₁)) (FA.intPart p.2 b₂ (secVal a₂ p.2 q₂)))
        (s • FA.intPart (f p) b₃ (secVal a₃ (f p) q₃))) :
    GermProd l (cmap f) y y' s v₁ v₂ v₃ := by
  intro K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂ K₃ hK₃ c₃ r₃
  have s₁ := rep_sec c₁ y hK₁ a₁ h₁ (e₁.symm ▸ r₁)
  have s₂ := rep_sec c₂ y' hK₂ a₂ h₂ (e₂.symm ▸ r₂)
  have s₃ := rep_sec c₃ (f (y, y')) hK₃ a₃ h₃ (e₃.symm ▸ r₃)
  have n₁ : ∀ᶠ x in nhds y, x ∈ U₁ := U₁.2.mem_nhds h₁
  have n₂ : ∀ᶠ x in nhds y', x ∈ U₂ := U₂.2.mem_nhds h₂
  have n₃ : ∀ᶠ x in nhds (f (y, y')), x ∈ U₃ := U₃.2.mem_nhds h₃
  have t₁ := (continuous_fst.tendsto (y, y')).eventually (n₁.and s₁)
  have t₂ := (continuous_snd.tendsto (y, y')).eventually (n₂.and s₂)
  have t₃ := (f.continuous.tendsto (y, y')).eventually (n₃.and s₃)
  filter_upwards [hW, t₁, t₂, t₃] with p H T₁ T₂ T₃ m₁ m₂ m₃ b₁ b₂ b₃ x₁ x₂ x₃ w₁ w₂ w₃
  have k₁ : x₁ = secVal a₁ p.1 T₁.1 := rep_unique c₁ _ m₁ _ _ w₁ (T₁.2 m₁ T₁.1)
  have k₂ : x₂ = secVal a₂ p.2 T₂.1 := rep_unique c₂ _ m₂ _ _ w₂ (T₂.2 m₂ T₂.1)
  have k₃ : x₃ = secVal a₃ (f p) T₃.1 := rep_unique c₃ _ m₃ _ _ w₃ (T₃.2 m₃ T₃.1)
  rw [k₁, k₂, k₃]
  exact H T₁.1 T₂.1 T₃.1 b₁ b₂ b₃

/-- Opens with a product neighbourhood inside `W`, away from the boundary of one factor. -/
theorem prod_nbhd (W : Set (A₁.Regular I₁ × A₂.Regular I₂)) (hW : IsOpen W) (y : A₁.Regular I₁)
    (y' : A₂.Regular I₂) (h : (y, y') ∈ W) :
    ∃ (V₁ : Opens (A₁.Regular I₁)) (V₂ : Opens (A₂.Regular I₂)), y ∈ V₁ ∧ y' ∈ V₂ ∧
      ∀ x₁ ∈ V₁, ∀ x₂ ∈ V₂, (x₁, x₂) ∈ W := by
  obtain ⟨u, v, hu, hv, hy, hy', huv⟩ := isOpen_prod_iff.1 hW y y' h
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hy, hy', fun x₁ h₁ x₂ h₂ => huv ⟨h₁, h₂⟩⟩

/-- The interior part of a chart is open. -/
def intOpen {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
    (A : GA.Atlas X ι d) (I : Finset ι) : Opens (A.Regular I) :=
  ⟨{z | z.val ∉ A.charts.bd I},
    (A.charts.bd_closed I).isOpen_compl.preimage continuous_subtype_val⟩

/-- Boundary value of the product relation, boundary in the first factor. -/
theorem prodOn_bdL (hdim : GA.regDim A₃ I₃ = GA.regDim A₁ I₁ + GA.regDim A₂ I₂) (s : ℤ)
    {U₁ : Opens (A₁.Regular I₁)} {U₂ : Opens (A₂.Regular I₂)} {U₃ : Opens (A₃.Regular I₃)}
    (a₁ : (GA.regularOrientation A₁ I₁ ℤ).obj U₁) (a₂ : (GA.regularOrientation A₂ I₂ ℤ).obj U₂)
    (a₃ : (GA.regularOrientation A₃ I₃ ℤ).obj U₃) (W : Set (A₁.Regular I₁ × A₂.Regular I₂))
    (hWo : IsOpen W) (HW : ProdOn l f s a₁ a₂ a₃ W) (y : A₁.Regular I₁) (y' : A₂.Regular I₂)
    (hyW : (y, y') ∈ W) (h₁ : y ∈ U₁) (h₂ : y' ∈ U₂) (h₃ : f (y, y') ∈ U₃)
    (hy : y.val ∈ A₁.charts.bd I₁) (hy' : y'.val ∉ A₂.charts.bd I₂)
    (hy₃ : (f (y, y')).val ∈ A₃.charts.bd I₃)
    (hG : Set.MapsTo (bdMapL f hbd) {((⟨y, hy⟩ : GA.BoundaryRegular A₁ I₁), y')}ᶜ
      {(⟨f (y, y'), hy₃⟩ : GA.BoundaryRegular A₃ I₃)}ᶜ) :
    HEq (pointMap ℤ ((⟨y, hy⟩ : GA.BoundaryRegular A₁ I₁), y')
        (⟨f (y, y'), hy₃⟩ : GA.BoundaryRegular A₃ I₃) (GA.regDim A₁ I₁ - 1 + GA.regDim A₂ I₂)
        (bdMapL f hbd) hG
        (pointCrossBilinear ℤ l (⟨y, hy⟩ : GA.BoundaryRegular A₁ I₁) y' (GA.regDim A₁ I₁ - 1)
          (GA.regDim A₂ I₂) (FA.bdPart y hy (secVal a₁ y h₁))
          (FA.intPart y' hy' (secVal a₂ y' h₂))))
      (s • FA.bdPart (f (y, y')) hy₃ (secVal a₃ (f (y, y')) h₃)) := by
  obtain ⟨m, hm, -⟩ := half_chart A₁ I₁ y hy
  have h₁' : GA.regDim A₁ I₁ - 1 = m := by omega
  have e : m + 1 + GA.regDim A₂ I₂ = GA.regDim A₃ I₃ := by omega
  have e' : m + GA.regDim A₂ I₂ = GA.regDim A₃ I₃ - 1 := by omega
  obtain ⟨V₁, V₂, hV₁, hV₂, hVW⟩ := prod_nbhd W hWo y y' hyW
  have i₁ : V₁ ⊓ U₁ ≤ U₁ := inf_le_right
  have i₂ : (V₂ ⊓ intOpen A₂ I₂) ⊓ U₂ ≤ U₂ := inf_le_right
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ :=
    sec_cycle ((GA.regularOrientation A₁ I₁ ℤ).res U₁ _ i₁ a₁) y ⟨hV₁, h₁⟩
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ :=
    sec_cycle ((GA.regularOrientation A₂ I₂ ℤ).res U₂ _ i₂ a₂) y' ⟨⟨hV₂, hy'⟩, h₂⟩
  have hKint : ∀ z ∈ K₂.1, z.val ∉ A₂.charts.bd I₂ := fun z hz => (hKU₂ hz).1.2
  have r₁ : ∀ (z : A₁.Regular I₁) (hz : z ∈ K₁.1),
      c₁.Represents z hz (secVal a₁ z (hKU₁ hz).2) := fun z hz => by
    have := hc₁ z hz
    rwa [secVal_res] at this
  have r₂ : ∀ (z : A₂.Regular I₂) (hz : z ∈ K₂.1),
      c₂.Represents z hz (secVal a₂ z (hKU₂ hz).2) := fun z hz => by
    have := hc₂ z hz
    rwa [secVal_res] at this
  set c := prodCycleL f hbd l c₁ c₂ hKint hm h₁' rfl e e' with hc
  obtain ⟨U, hKU, b, hb⟩ := cycle_sec (kprod f K₁ K₂) c
  have my₁ : y ∈ K₁.1 := interior_subset hK₁
  have my₂ : y' ∈ K₂.1 := interior_subset hK₂
  have mz : f (y, y') ∈ (kprod f K₁ K₂).1 := ⟨(y, y'), ⟨my₁, my₂⟩, rfl⟩
  have agree : HA.openGerm (GA.regularOrientation A₃ I₃ ℤ) U (f (y, y')) (hKU mz) b =
      HA.openGerm (GA.regularOrientation A₃ I₃ ℤ) U₃ (f (y, y')) h₃ (s • a₃) := by
    refine value_agree A₃ I₃ ℤ (f (y, y')) U U₃ (hKU mz) h₃ b (s • a₃) (fun N hN => ?_)
    have hN' : f ⁻¹' (N ∩ (U₃ : Set (A₃.Regular I₃))) ∈ nhds (y, y') :=
      f.continuous.continuousAt (Filter.inter_mem hN (U₃.2.mem_nhds h₃))
    obtain ⟨M₁, hM₁, M₂, hM₂, hM⟩ := mem_nhds_prod_iff.1 hN'
    obtain ⟨x₁, hx₁, b₁⟩ := interior_dense A₁ I₁ y (M₁ ∩ K₁.1)
      (Filter.inter_mem hM₁ (mem_interior_iff_mem_nhds.1 hK₁))
    obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ ∈ M₂ ∩ K₂.1 :=
      ⟨y', mem_of_mem_nhds hM₂, my₂⟩
    have b₂ := hKint x₂ hx₂.2
    have mz' : f (x₁, x₂) ∈ (kprod f K₁ K₂).1 := ⟨(x₁, x₂), ⟨hx₁.2, hx₂.2⟩, rfl⟩
    have hzN := hM (Set.mk_mem_prod hx₁.1 hx₂.1)
    have b₃ : (f (x₁, x₂)).val ∉ A₃.charts.bd I₃ := fun h =>
      ((hbd (x₁, x₂)).1 h).elim b₁ b₂
    refine ⟨f (x₁, x₂), hzN.1, hKU mz', hzN.2, ?_⟩
    have hF : Set.MapsTo (cmap f) {(x₁, x₂)}ᶜ {f (x₁, x₂)}ᶜ :=
      fun p hp h => hp (f.injective h)
    have u₁ := (rep_int c₁ x₁ hx₁.2 b₁ _).1 (r₁ x₁ hx₁.2)
    have u₂ := (rep_int c₂ x₂ hx₂.2 b₂ _).1 (r₂ x₂ hx₂.2)
    have P := pchain_point f l c₁ c₂ hm rfl e x₁ x₂ hx₁.2 hx₂.2 (f (x₁, x₂)) mz' hF
      (hcast (singularPair ℤ ({x₁}ᶜ : Set (A₁.Regular I₁))) hm
        (FA.intPart x₁ b₁ (secVal a₁ x₁ (hKU₁ hx₁.2).2)))
      (FA.intPart x₂ b₂ (secVal a₂ x₂ (hKU₂ hx₂.2).2))
      (isClassOf_dcast hm u₁) u₂
    have Q := (rep_int c (f (x₁, x₂)) mz' b₃ _).1 (hb (f (x₁, x₂)) mz')
    have E := isClassOf_unique Q P
    have W0 := HW (x₁, x₂) (hVW x₁ (hKU₁ hx₁.2).1 x₂ (hKU₂ hx₂.2).1.1) (hKU₁ hx₁.2).2
      (hKU₂ hx₂.2).2 hzN.2 b₁ b₂ b₃ hF
    have E2 : HEq (FA.intPart (f (x₁, x₂)) b₃ (secVal b (f (x₁, x₂)) (hKU mz')))
        (s • FA.intPart (f (x₁, x₂)) b₃ (secVal a₃ (f (x₁, x₂)) hzN.2)) := by
      refine (heq_of_eq E).trans ((hcast_heq e _).trans (HEq.trans ?_ W0))
      exact cross_heq l (cmap f) x₁ x₂ (f (x₁, x₂)) hF hm.symm rfl _ _ (hcast_heq hm _) _ _
        HEq.rfl
    have E3 := eq_of_heq E2
    rw [← intPart_zsmul, ← secVal_smul] at E3
    have E4 := intPart_inj A₃ I₃ (f (x₁, x₂)) b₃ _ _ E3
    exact (relPhi A₃ I₃ (f (x₁, x₂))).toLinearEquiv.injective E4
  have hval : secVal b (f (y, y')) (hKU mz) =
      s • secVal a₃ (f (y, y')) h₃ := by
    rw [← secVal_smul]
    exact congrArg (relPhi A₃ I₃ (f (y, y'))).hom agree
  have u₁ := (rep_bd c₁ y my₁ hy _).1 (r₁ y my₁)
  have u₂ := (rep_int c₂ y' my₂ hy' _).1 (r₂ y' my₂)
  have P := prodCycleL_point f hbd l c₁ c₂ hKint hm h₁' rfl e e' y y' my₁ my₂ hy mz hy₃ hG
    (hcast (singularPair ℤ ({⟨y, hy⟩}ᶜ : Set (GA.BoundaryRegular A₁ I₁))) h₁'
      (FA.bdPart y hy (secVal a₁ y (hKU₁ my₁).2)))
    (FA.intPart y' hy' (secVal a₂ y' (hKU₂ my₂).2))
    (isClassOf_dcast h₁' u₁) u₂
  have Q := (rep_bd c (f (y, y')) mz hy₃ _).1 (hb (f (y, y')) mz)
  have E := isClassOf_unique Q P
  rw [hval, bdPart_zsmul] at E
  refine HEq.symm ((heq_of_eq E).trans ((hcast_heq e' _).trans ?_))
  exact cross_heq l (bdMapL f hbd) (⟨y, hy⟩ : GA.BoundaryRegular A₁ I₁) y'
    (⟨f (y, y'), hy₃⟩ : GA.BoundaryRegular A₃ I₃) hG h₁'.symm rfl _ _ (hcast_heq h₁' _) _ _
    HEq.rfl

/-- Boundary value of the product relation, boundary in the second factor. -/
theorem prodOn_bdR (hdim : GA.regDim A₃ I₃ = GA.regDim A₁ I₁ + GA.regDim A₂ I₂) (s : ℤ)
    {U₁ : Opens (A₁.Regular I₁)} {U₂ : Opens (A₂.Regular I₂)} {U₃ : Opens (A₃.Regular I₃)}
    (a₁ : (GA.regularOrientation A₁ I₁ ℤ).obj U₁) (a₂ : (GA.regularOrientation A₂ I₂ ℤ).obj U₂)
    (a₃ : (GA.regularOrientation A₃ I₃ ℤ).obj U₃) (W : Set (A₁.Regular I₁ × A₂.Regular I₂))
    (hWo : IsOpen W) (HW : ProdOn l f s a₁ a₂ a₃ W) (y : A₁.Regular I₁) (y' : A₂.Regular I₂)
    (hyW : (y, y') ∈ W) (h₁ : y ∈ U₁) (h₂ : y' ∈ U₂) (h₃ : f (y, y') ∈ U₃)
    (hy : y.val ∉ A₁.charts.bd I₁) (hy' : y'.val ∈ A₂.charts.bd I₂)
    (hy₃ : (f (y, y')).val ∈ A₃.charts.bd I₃)
    (hG : Set.MapsTo (bdMapR f hbd) {(y, (⟨y', hy'⟩ : GA.BoundaryRegular A₂ I₂))}ᶜ
      {(⟨f (y, y'), hy₃⟩ : GA.BoundaryRegular A₃ I₃)}ᶜ) :
    HEq (pointMap ℤ (y, (⟨y', hy'⟩ : GA.BoundaryRegular A₂ I₂))
        (⟨f (y, y'), hy₃⟩ : GA.BoundaryRegular A₃ I₃) (GA.regDim A₁ I₁ + (GA.regDim A₂ I₂ - 1))
        (bdMapR f hbd) hG
        (pointCrossBilinear ℤ l y (⟨y', hy'⟩ : GA.BoundaryRegular A₂ I₂) (GA.regDim A₁ I₁)
          (GA.regDim A₂ I₂ - 1) (FA.intPart y hy (secVal a₁ y h₁))
          (FA.bdPart y' hy' (secVal a₂ y' h₂))))
      (((-1 : ℤ) ^ GA.regDim A₁ I₁ * s) •
        FA.bdPart (f (y, y')) hy₃ (secVal a₃ (f (y, y')) h₃)) := by
  obtain ⟨m, hm, -⟩ := half_chart A₂ I₂ y' hy'
  have h₂' : GA.regDim A₂ I₂ - 1 = m := by omega
  have e : GA.regDim A₁ I₁ + (m + 1) = GA.regDim A₃ I₃ := by omega
  have e' : GA.regDim A₁ I₁ + m = GA.regDim A₃ I₃ - 1 := by omega
  obtain ⟨V₁, V₂, hV₁, hV₂, hVW⟩ := prod_nbhd W hWo y y' hyW
  have i₁ : (V₁ ⊓ intOpen A₁ I₁) ⊓ U₁ ≤ U₁ := inf_le_right
  have i₂ : V₂ ⊓ U₂ ≤ U₂ := inf_le_right
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ :=
    sec_cycle ((GA.regularOrientation A₁ I₁ ℤ).res U₁ _ i₁ a₁) y ⟨⟨hV₁, hy⟩, h₁⟩
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ :=
    sec_cycle ((GA.regularOrientation A₂ I₂ ℤ).res U₂ _ i₂ a₂) y' ⟨hV₂, h₂⟩
  have hKint : ∀ z ∈ K₁.1, z.val ∉ A₁.charts.bd I₁ := fun z hz => (hKU₁ hz).1.2
  have r₁ : ∀ (z : A₁.Regular I₁) (hz : z ∈ K₁.1),
      c₁.Represents z hz (secVal a₁ z (hKU₁ hz).2) := fun z hz => by
    have := hc₁ z hz
    rwa [secVal_res] at this
  have r₂ : ∀ (z : A₂.Regular I₂) (hz : z ∈ K₂.1),
      c₂.Represents z hz (secVal a₂ z (hKU₂ hz).2) := fun z hz => by
    have := hc₂ z hz
    rwa [secVal_res] at this
  set c := prodCycleR f hbd l c₁ c₂ hKint rfl hm h₂' e e' with hc
  obtain ⟨U, hKU, b, hb⟩ := cycle_sec (kprod f K₁ K₂) c
  have my₁ : y ∈ K₁.1 := interior_subset hK₁
  have my₂ : y' ∈ K₂.1 := interior_subset hK₂
  have mz : f (y, y') ∈ (kprod f K₁ K₂).1 := ⟨(y, y'), ⟨my₁, my₂⟩, rfl⟩
  have agree : HA.openGerm (GA.regularOrientation A₃ I₃ ℤ) U (f (y, y')) (hKU mz) b =
      HA.openGerm (GA.regularOrientation A₃ I₃ ℤ) U₃ (f (y, y')) h₃ (s • a₃) := by
    refine value_agree A₃ I₃ ℤ (f (y, y')) U U₃ (hKU mz) h₃ b (s • a₃) (fun N hN => ?_)
    have hN' : f ⁻¹' (N ∩ (U₃ : Set (A₃.Regular I₃))) ∈ nhds (y, y') :=
      f.continuous.continuousAt (Filter.inter_mem hN (U₃.2.mem_nhds h₃))
    obtain ⟨M₁, hM₁, M₂, hM₂, hM⟩ := mem_nhds_prod_iff.1 hN'
    obtain ⟨x₂, hx₂, b₂⟩ := interior_dense A₂ I₂ y' (M₂ ∩ K₂.1)
      (Filter.inter_mem hM₂ (mem_interior_iff_mem_nhds.1 hK₂))
    obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ ∈ M₁ ∩ K₁.1 :=
      ⟨y, mem_of_mem_nhds hM₁, my₁⟩
    have b₁ := hKint x₁ hx₁.2
    have mz' : f (x₁, x₂) ∈ (kprod f K₁ K₂).1 := ⟨(x₁, x₂), ⟨hx₁.2, hx₂.2⟩, rfl⟩
    have hzN := hM (Set.mk_mem_prod hx₁.1 hx₂.1)
    have b₃ : (f (x₁, x₂)).val ∉ A₃.charts.bd I₃ := fun h =>
      ((hbd (x₁, x₂)).1 h).elim b₁ b₂
    refine ⟨f (x₁, x₂), hzN.1, hKU mz', hzN.2, ?_⟩
    have hF : Set.MapsTo (cmap f) {(x₁, x₂)}ᶜ {f (x₁, x₂)}ᶜ :=
      fun p hp h => hp (f.injective h)
    have u₁ := (rep_int c₁ x₁ hx₁.2 b₁ _).1 (r₁ x₁ hx₁.2)
    have u₂ := (rep_int c₂ x₂ hx₂.2 b₂ _).1 (r₂ x₂ hx₂.2)
    have P := pchain_point f l c₁ c₂ rfl hm e x₁ x₂ hx₁.2 hx₂.2 (f (x₁, x₂)) mz' hF
      (FA.intPart x₁ b₁ (secVal a₁ x₁ (hKU₁ hx₁.2).2))
      (hcast (singularPair ℤ ({x₂}ᶜ : Set (A₂.Regular I₂))) hm
        (FA.intPart x₂ b₂ (secVal a₂ x₂ (hKU₂ hx₂.2).2)))
      u₁ (isClassOf_dcast hm u₂)
    have Q := (rep_int c (f (x₁, x₂)) mz' b₃ _).1 (hb (f (x₁, x₂)) mz')
    have E := isClassOf_unique Q P
    have W0 := HW (x₁, x₂) (hVW x₁ (hKU₁ hx₁.2).1.1 x₂ (hKU₂ hx₂.2).1) (hKU₁ hx₁.2).2
      (hKU₂ hx₂.2).2 hzN.2 b₁ b₂ b₃ hF
    have E2 : HEq (FA.intPart (f (x₁, x₂)) b₃ (secVal b (f (x₁, x₂)) (hKU mz')))
        (s • FA.intPart (f (x₁, x₂)) b₃ (secVal a₃ (f (x₁, x₂)) hzN.2)) := by
      refine (heq_of_eq E).trans ((hcast_heq e _).trans (HEq.trans ?_ W0))
      exact cross_heq l (cmap f) x₁ x₂ (f (x₁, x₂)) hF rfl hm.symm _ _ HEq.rfl _ _
        (hcast_heq hm _)
    have E3 := eq_of_heq E2
    rw [← intPart_zsmul, ← secVal_smul] at E3
    have E4 := intPart_inj A₃ I₃ (f (x₁, x₂)) b₃ _ _ E3
    exact (relPhi A₃ I₃ (f (x₁, x₂))).toLinearEquiv.injective E4
  have hval : secVal b (f (y, y')) (hKU mz) =
      s • secVal a₃ (f (y, y')) h₃ := by
    rw [← secVal_smul]
    exact congrArg (relPhi A₃ I₃ (f (y, y'))).hom agree
  have u₁ := (rep_int c₁ y my₁ hy _).1 (r₁ y my₁)
  have u₂ := (rep_bd c₂ y' my₂ hy' _).1 (r₂ y' my₂)
  have P := prodCycleR_point f hbd l c₁ c₂ hKint rfl hm h₂' e e' y y' my₁ my₂ hy' mz hy₃ hG
    (FA.intPart y hy (secVal a₁ y (hKU₁ my₁).2))
    (hcast (singularPair ℤ ({⟨y', hy'⟩}ᶜ : Set (GA.BoundaryRegular A₂ I₂))) h₂'
      (FA.bdPart y' hy' (secVal a₂ y' (hKU₂ my₂).2)))
    u₁ (isClassOf_dcast h₂' u₂)
  have Q := (rep_bd c (f (y, y')) mz hy₃ _).1 (hb (f (y, y')) mz)
  have E := isClassOf_unique Q P
  rw [hval, bdPart_zsmul] at E
  have E' : hcast (singularPair ℤ ({⟨f (y, y'), hy₃⟩}ᶜ : Set (GA.BoundaryRegular A₃ I₃))) e'
      (pointMap ℤ (y, (⟨y', hy'⟩ : GA.BoundaryRegular A₂ I₂))
        (⟨f (y, y'), hy₃⟩ : GA.BoundaryRegular A₃ I₃) (GA.regDim A₁ I₁ + m) (bdMapR f hbd) hG
        (pointCrossBilinear ℤ l y (⟨y', hy'⟩ : GA.BoundaryRegular A₂ I₂) (GA.regDim A₁ I₁) m
          (FA.intPart y hy (secVal a₁ y (hKU₁ my₁).2))
          (hcast (singularPair ℤ ({⟨y', hy'⟩}ᶜ : Set (GA.BoundaryRegular A₂ I₂))) h₂'
            (FA.bdPart y' hy' (secVal a₂ y' (hKU₂ my₂).2))))) =
      ((-1 : ℤ) ^ GA.regDim A₁ I₁ * s) • FA.bdPart (f (y, y')) hy₃ (secVal a₃ (f (y, y')) h₃) := by
    refine sign_solve _ _ _ _ ?_
    convert E
    refine Module.ext' _ _ (fun n x => ?_)
    exact (int_smul_eq_zsmul _ n x).trans (int_smul_eq_zsmul _ n x).symm
  refine HEq.symm ((heq_of_eq E'.symm).trans ((hcast_heq e' _).trans ?_))
  exact cross_heq l (bdMapR f hbd) y (⟨y', hy'⟩ : GA.BoundaryRegular A₂ I₂)
    (⟨f (y, y'), hy₃⟩ : GA.BoundaryRegular A₃ I₃) hG rfl h₂'.symm _ _ HEq.rfl _ _
    (hcast_heq h₂' _)

end Product

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

end

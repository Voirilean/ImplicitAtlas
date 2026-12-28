import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.GermBd
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
The two gluing lemmas: the product relation of two charts induces the product relation of a face
chart of one factor with the chart of the other factor.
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

/-! ## Point maps -/

section PointMaps

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem pointMap_comp (x : X) (y : Y) (z : Z) (f : C(X, Y)) (g : C(Y, Z))
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {y}ᶜ {z}ᶜ) (n : ℕ) (a : HA.pointH ℤ x n) :
    HA.pointMap ℤ y z n g hg (HA.pointMap ℤ x y n f hf a) =
      HA.pointMap ℤ x z n (g.comp f) (hg.comp hf) a := by
  unfold HA.pointMap
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
    pairMap_comp]

theorem pointMap_congr (x : X) (t t' : Y) (et : t = t') (f g : C(X, Y)) (e : f = g)
    (hf : Set.MapsTo f {x}ᶜ {t}ᶜ) (hg : Set.MapsTo g {x}ᶜ {t'}ᶜ) (n : ℕ) (a : HA.pointH ℤ x n) :
    HEq (HA.pointMap ℤ x t n f hf a) (HA.pointMap ℤ x t' n g hg a) := by
  subst et e
  rfl

theorem pointMap_idc (x : X) (h : Set.MapsTo (ContinuousMap.id X) {x}ᶜ {x}ᶜ) (n : ℕ)
    (a : HA.pointH ℤ x n) : HA.pointMap ℤ x x n (ContinuousMap.id X) h a = a := by
  unfold HA.pointMap
  rw [pairMap_id, HomologicalComplex.homologyMap_id]
  rfl

theorem heq_of_pointMap_heq {x : X} {y : Y} {f : C(X, Y)} {hf : Set.MapsTo f {x}ᶜ {y}ᶜ}
    {n m : ℕ} (e : n = m) (a : HA.pointH ℤ x n) (b : HA.pointH ℤ x m)
    (inj : Function.Injective (HA.pointMap ℤ x y m f hf))
    (h : HEq (HA.pointMap ℤ x y n f hf a) (HA.pointMap ℤ x y m f hf b)) : HEq a b := by
  subst e
  exact heq_of_eq (inj (eq_of_heq h))

theorem zsmul_zero_of_heq {x : X} {n m : ℕ} (e : n = m) {a : HA.pointH ℤ x n}
    {b : HA.pointH ℤ x m} (h : HEq a b) (r : ℤ) (h1 : r • a = 0) : r • b = 0 := by
  subst e
  rw [← eq_of_heq h]
  exact h1

theorem zsmul_heq_point {x : X} {n m : ℕ} (e : n = m) {a : HA.pointH ℤ x n}
    {b : HA.pointH ℤ x m} (h : HEq a b) (s : ℤ) : HEq (s • a) (s • b) := by
  subst e
  rw [eq_of_heq h]

end PointMaps

/-! ## Generators and boundary values -/

theorem gen_of_bijective {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (φ : M ≅ N) (g : M)
    (h : Function.Bijective (fun r : R => r • g)) :
    (∀ u : N, ∃ r : R, u = r • φ.hom g) ∧ ∀ r : R, r • φ.hom g = 0 → r = 0 := by
  refine ⟨fun u => ?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := h.2 (φ.inv u)
    refine ⟨r, ?_⟩
    rw [← map_smul]
    exact ((congrArg (fun m => φ.hom m) hr).trans (φ.inv_hom_id_apply u)).symm
  · apply h.1
    show r • g = (0 : R) • g
    rw [zero_smul]
    apply φ.toLinearEquiv.injective
    show φ.hom (r • g) = φ.hom 0
    rw [map_smul, map_zero]
    exact hr

section Gen

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  (A : GA.Atlas X ι d) (I : Finset ι)

theorem exists_gen (z : A.Regular I) :
    ∃ (W : Opens (A.Regular I)) (σ : (GA.regularOrientation A I ℤ).obj W), z ∈ W ∧
      ∀ (w : A.Regular I) (hw : w ∈ W),
        (∀ u : GA.chartLine A I w ℤ, ∃ r : ℤ, u = r • secVal σ w hw) ∧
        ∀ r : ℤ, r • secVal σ w hw = 0 → r = 0 := by
  obtain ⟨e⟩ := (GA.Impl.LineRank.lineRanks ι X d A ℤ).2.1 I z
  obtain ⟨W, σ, hz, h⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_generating_section
      A I ℤ z ⟨e.trans (relPhi A I z).toLinearEquiv.symm⟩
  refine ⟨W, σ, hz, fun w hw => ?_⟩
  have key := gen_of_bijective (R := ℤ) (relPhi A I w)
    (HA.openGerm (GA.regularOrientation A I ℤ) W w hw σ) (h w hw)
  refine ⟨fun u => ?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := key.1 u
    exact ⟨r, hr.trans (int_smul_eq_zsmul _ _ _)⟩
  · exact key.2 r ((int_smul_eq_zsmul _ _ _).trans hr)

theorem intPart_surj (y : A.Regular I) (h : y.val ∉ A.charts.bd I)
    (a : HA.pointH ℤ y (GA.regDim A I)) : ∃ u, FA.intPart y h u = a :=
  ⟨(eqToIso (GA.chartLine_of_not_bd A I y h ℤ)).inv a,
    (eqToIso (GA.chartLine_of_not_bd A I y h ℤ)).inv_hom_id_apply a⟩

variable {A I}

theorem secVal_point {U : Opens (A.Regular I)} (a : (GA.regularOrientation A I ℤ).obj U)
    (q : A.Regular I) (hq : q ∈ U) (w : A.Regular I) (e : w = q) (u : GA.chartLine A I w ℤ)
    (v : GA.chartLine A I q ℤ) (hv : secVal a q hq = v) (hu : HEq u v) :
    ∃ hm : w ∈ U, secVal a w hm = u := by
  subst e
  exact ⟨hq, hv.trans (eq_of_heq hu).symm⟩

theorem bdsec_heq {U : Opens (A.Regular I)} (a : (GA.regularOrientation A I ℤ).obj U)
    (w w' : A.Regular I) (e : w = w') (hw : w.val ∈ A.charts.bd I) (hw' : w'.val ∈ A.charts.bd I)
    (m : w ∈ U) (m' : w' ∈ U) (s : ℤ) :
    HEq (s • FA.bdPart w hw (secVal a w m)) (s • FA.bdPart w' hw' (secVal a w' m')) := by
  subst e
  rfl

end Gen

section Boundary

variable {X₀ X₁ ι₀ ι₁ : Type} [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
  [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁] [DecidableEq ι₀] [DecidableEq ι₁]
  {d₀ d₁ : ℤ} {A₀ : GA.Atlas X₀ ι₀ d₀} {A₁ : GA.Atlas X₁ ι₁ d₁} {I₀ : Finset ι₀}
  {I₁ : Finset ι₁}

theorem bdOn_of_germBoundary (j : C(A₀.Regular I₀, GA.BoundaryRegular A₁ I₁)) (y : A₀.Regular I₀)
    {v₁ : GA.chartLine A₀ I₀ y ℤ} {v₂ : GA.chartLine A₁ I₁ (j y).val ℤ}
    (H : GermBoundary j y v₁ v₂)
    {U₁ : Opens (A₀.Regular I₀)} {U₂ : Opens (A₁.Regular I₁)}
    (a₁ : (GA.regularOrientation A₀ I₀ ℤ).obj U₁) (a₂ : (GA.regularOrientation A₁ I₁ ℤ).obj U₂)
    (h₁ : y ∈ U₁) (h₂ : (j y).val ∈ U₂) (e₁ : secVal a₁ y h₁ = v₁)
    (e₂ : secVal a₂ (j y).val h₂ = v₂) :
    ∀ᶠ y₁ in nhds y, ∀ (q₁ : y₁ ∈ U₁) (q₂ : (j y₁).val ∈ U₂) (b₁ : y₁.val ∉ A₀.charts.bd I₀),
      PushesTo j y₁ (j y₁) (FA.intPart y₁ b₁ (secVal a₁ y₁ q₁))
        (FA.bdPart (j y₁).val (j y₁).property (secVal a₂ (j y₁).val q₂)) := by
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ := sec_cycle a₁ y h₁
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ := sec_cycle a₂ (j y).val h₂
  have r₁ : c₁.Represents y (interior_subset hK₁) v₁ := e₁ ▸ hc₁ y (interior_subset hK₁)
  have r₂ : c₂.Represents (j y).val (interior_subset hK₂) v₂ :=
    e₂ ▸ hc₂ (j y).val (interior_subset hK₂)
  have HA1 := H K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂
  have m1 : ∀ᶠ y₁ in nhds y, y₁ ∈ K₁.1 := mem_interior_iff_mem_nhds.1 hK₁
  have m2 : ∀ᶠ y₁ in nhds y, (j y₁).val ∈ K₂.1 :=
    (continuous_subtype_val.comp j.continuous).continuousAt (mem_interior_iff_mem_nhds.1 hK₂)
  filter_upwards [HA1, m1, m2] with y₁ H1 n1 n2 q₁ q₂ b₁
  exact H1 n1 n2 b₁ _ _ (hc₁ y₁ n1) (hc₂ _ n2)

/-- A face map is injective on the local homology of an interior point where it carries a
generator to a class with no torsion. -/
theorem pointMap_inj_bd (j : C(A₀.Regular I₀, GA.BoundaryRegular A₁ I₁)) (z : A₀.Regular I₀)
    (hz : z.val ∉ A₀.charts.bd I₀) (hdeg : GA.regDim A₀ I₀ = GA.regDim A₁ I₁ - 1)
    (g : GA.chartLine A₀ I₀ z ℤ) (g₃ : GA.chartLine A₁ I₁ (j z).val ℤ)
    (hg : ∀ u : GA.chartLine A₀ I₀ z ℤ, ∃ r : ℤ, u = r • g)
    (hg₃ : ∀ r : ℤ, r • g₃ = 0 → r = 0) (hF : Set.MapsTo j {z}ᶜ {j z}ᶜ)
    (hP : PushesTo j z (j z) (FA.intPart z hz g)
      (FA.bdPart (j z).val (j z).property g₃)) :
    Function.Injective (HA.pointMap ℤ z (j z) (GA.regDim A₀ I₀) j hF) := by
  intro a b hab
  obtain ⟨ua, rfl⟩ := intPart_surj A₀ I₀ z hz a
  obtain ⟨ub, rfl⟩ := intPart_surj A₀ I₀ z hz b
  obtain ⟨r, rfl⟩ := hg ua
  obtain ⟨r', rfl⟩ := hg ub
  rw [intPart_zsmul, intPart_zsmul] at hab ⊢
  rw [map_zsmul, map_zsmul] at hab
  have key : (r - r') • FA.bdPart (j z).val (j z).property g₃ = 0 := by
    have h1 : (r - r') • HA.pointMap ℤ z (j z) (GA.regDim A₀ I₀) j hF (FA.intPart z hz g) = 0 := by
      rw [sub_smul, hab, sub_self]
    exact zsmul_zero_of_heq hdeg (hP hF) (r - r') h1
  rw [← bdPart_zsmul] at key
  have k2 : (r - r') • g₃ = 0 :=
    bdPart_inj A₁ I₁ (j z).val (j z).property _ 0 (key.trans (by
      unfold FA.bdPart
      exact (map_zero _).symm))
  have k3 : r = r' := sub_eq_zero.1 (hg₃ _ k2)
  rw [k3]

end Boundary

/-! ## Gluing -/

section Glue

variable {X₀ X₁ X₂ X₃ T ι₀ ι₁ ι₂ ι₃ κ : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀] [TopologicalSpace X₁] [CompactSpace X₁]
  [T2Space X₁] [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃]
  [CompactSpace X₃] [T2Space X₃] [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] [DecidableEq κ]
  {d₀ d₁ d₂ d₃ e : ℤ}
  {A₀ : GA.Atlas X₀ ι₀ d₀} {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂}
  {A₃ : GA.Atlas X₃ ι₃ d₃} {B₀ : GA.Atlas T κ e}
  {I₀ : Finset ι₀} {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃} {K₀ : Finset κ}
  (l : RelativeShuffleLeibniz ℤ)

/-- The face is in the first factor. -/
theorem germProd_faceL (f₁ : A₁.Regular I₁ × A₂.Regular I₂ ≃ₜ A₃.Regular I₃)
    (hbd₁ : ∀ p, (f₁ p).val ∈ A₃.charts.bd I₃ ↔
      p.1.val ∈ A₁.charts.bd I₁ ∨ p.2.val ∈ A₂.charts.bd I₂)
    (hdim₁ : GA.regDim A₃ I₃ = GA.regDim A₁ I₁ + GA.regDim A₂ I₂)
    (f₀ : A₀.Regular I₀ × A₂.Regular I₂ ≃ₜ B₀.Regular K₀)
    (hdim₀ : GA.regDim B₀ K₀ = GA.regDim A₀ I₀ + GA.regDim A₂ I₂)
    (hdeg : GA.regDim A₀ I₀ = GA.regDim A₁ I₁ - 1)
    (j : C(A₀.Regular I₀, GA.BoundaryRegular A₁ I₁)) (jinj : Function.Injective j)
    (j₃ : C(B₀.Regular K₀, GA.BoundaryRegular A₃ I₃)) (j₃inj : Function.Injective j₃)
    (compat : ∀ p, (j₃ (f₀ p)).val = f₁ ((j p.1).val, p.2))
    (s : ℤ) (y₀ : A₀.Regular I₀) (y' : A₂.Regular I₂)
    {v₁ : GA.chartLine A₁ I₁ (j y₀).val ℤ} {v₂ : GA.chartLine A₂ I₂ y' ℤ}
    {v₃ : GA.chartLine A₃ I₃ (f₁ ((j y₀).val, y')) ℤ}
    {v₁' : GA.chartLine A₀ I₀ y₀ ℤ} {v₃' : GA.chartLine B₀ K₀ (f₀ (y₀, y')) ℤ}
    {v₃b : GA.chartLine A₃ I₃ (j₃ (f₀ (y₀, y'))).val ℤ} (h3b : HEq v₃b v₃)
    (H : GermProd l (cmap f₁) (j y₀).val y' s v₁ v₂ v₃)
    (B1 : GermBoundary j y₀ v₁' v₁) (B3 : GermBoundary j₃ (f₀ (y₀, y')) v₃' v₃b)
    (Hg : ∀ u : GA.chartLine B₀ K₀ (f₀ (y₀, y')) ℤ, u ≠ 0 →
      ∃ u₃ : GA.chartLine A₃ I₃ (j₃ (f₀ (y₀, y'))).val ℤ, u₃ ≠ 0 ∧
        GermBoundary j₃ (f₀ (y₀, y')) u u₃) :
    GermProd l (cmap f₀) y₀ y' s v₁' v₂ v₃' := by
  have hpos : 1 ≤ GA.regDim A₁ I₁ := by
    obtain ⟨m, hm, -⟩ := half_chart A₁ I₁ (j y₀).val (j y₀).property
    omega
  have hdegT : GA.regDim B₀ K₀ = GA.regDim A₃ I₃ - 1 := by omega
  obtain ⟨U₁, hU₁, a₁, e₁⟩ := exists_sec (j y₀).val v₁
  obtain ⟨U₂, hU₂, a₂, e₂⟩ := exists_sec y' v₂
  obtain ⟨U₃, hU₃, a₃, e₃⟩ := exists_sec (f₁ ((j y₀).val, y')) v₃
  obtain ⟨V₁, hV₁, b₁, f₁e⟩ := exists_sec y₀ v₁'
  obtain ⟨V₃, hV₃, b₃, f₃e⟩ := exists_sec (f₀ (y₀, y')) v₃'
  obtain ⟨hU₃b, e₃b⟩ := secVal_point a₃ _ hU₃ (j₃ (f₀ (y₀, y'))).val (compat (y₀, y')) v₃b v₃
    e₃ h3b
  obtain ⟨W, hWo, hyW, HW⟩ := prodOn_of_germProd (l := l) (f := f₁) s (j y₀).val y' H a₁ a₂ a₃
    hU₁ hU₂ hU₃ e₁ e₂ e₃
  have bd1 := bdOn_of_germBoundary j y₀ B1 b₁ a₁ hV₁ hU₁ f₁e e₁
  have bd3 := bdOn_of_germBoundary j₃ (f₀ (y₀, y')) B3 b₃ a₃ hV₃ hU₃b f₃e e₃b
  obtain ⟨Wg, σg, hzg, hgen⟩ := exists_gen B₀ K₀ (f₀ (y₀, y'))
  have hg0 : secVal σg (f₀ (y₀, y')) hzg ≠ 0 := fun h => by
    have := (hgen _ hzg).2 1 (by rw [one_smul, h])
    exact one_ne_zero this
  obtain ⟨g₃, hg₃, Bg⟩ := Hg _ hg0
  obtain ⟨WG, σG, hwG, hGen⟩ := exists_gen A₃ I₃ (j₃ (f₀ (y₀, y'))).val
  obtain ⟨r, hr⟩ := (hGen _ hwG).1 g₃
  have hr0 : r ≠ 0 := fun h => hg₃ (by rw [hr, h, zero_smul])
  have bdg := bdOn_of_germBoundary j₃ (f₀ (y₀, y')) Bg σg (r • σG) hzg hwG rfl
    (by rw [secVal_smul, ← hr])
  refine germProd_of_prodOn (l := l) (f := f₀) s y₀ y' b₁ a₂ b₃ hV₁ hU₂ hV₃ f₁e e₂ f₃e ?_
  have cj : Continuous (fun p : A₀.Regular I₀ × A₂.Regular I₂ => ((j p.1).val, p.2)) :=
    ((continuous_subtype_val.comp (j.continuous.comp continuous_fst))).prod_mk continuous_snd
  have n1 : ∀ᶠ a in nhds y₀, a ∈ V₁ ∧ (j a).val ∈ U₁ := by
    have m1 : ∀ᶠ a in nhds y₀, a ∈ V₁ := V₁.2.mem_nhds hV₁
    have m2 : ∀ᶠ a in nhds y₀, (j a).val ∈ U₁ :=
      (continuous_subtype_val.comp j.continuous).continuousAt.preimage_mem_nhds
        (U₁.2.mem_nhds hU₁)
    exact m1.and m2
  have n2 : ∀ᶠ p in nhds (y₀, y'), ((j p.1).val, p.2) ∈ W ∧ p.2 ∈ U₂ := by
    have m1 : ∀ᶠ p in nhds (y₀, y'), ((j p.1).val, p.2) ∈ W :=
      (cj.continuousAt (x := (y₀, y'))).preimage_mem_nhds (hWo.mem_nhds hyW)
    have m2 : ∀ᶠ p in nhds (y₀, y'), p.2 ∈ U₂ :=
      (continuous_snd.continuousAt (x := (y₀, y'))).preimage_mem_nhds (U₂.2.mem_nhds hU₂)
    exact m1.and m2
  have n3 : ∀ᶠ z in nhds (f₀ (y₀, y')),
      z ∈ V₃ ∧ (j₃ z).val ∈ U₃ ∧ z ∈ Wg ∧ (j₃ z).val ∈ WG := by
    have cj3 : Continuous (fun z => (j₃ z).val) := continuous_subtype_val.comp j₃.continuous
    have m1 : ∀ᶠ z in nhds (f₀ (y₀, y')), z ∈ V₃ := V₃.2.mem_nhds hV₃
    have m2 : ∀ᶠ z in nhds (f₀ (y₀, y')), (j₃ z).val ∈ U₃ :=
      cj3.continuousAt.preimage_mem_nhds (U₃.2.mem_nhds hU₃b)
    have m3 : ∀ᶠ z in nhds (f₀ (y₀, y')), z ∈ Wg := Wg.2.mem_nhds hzg
    have m4 : ∀ᶠ z in nhds (f₀ (y₀, y')), (j₃ z).val ∈ WG :=
      cj3.continuousAt.preimage_mem_nhds (WG.2.mem_nhds hwG)
    exact m1.and (m2.and (m3.and m4))
  have T1 := (continuous_fst.tendsto (y₀, y')).eventually (n1.and bd1)
  have T3 := (f₀.continuous.tendsto (y₀, y')).eventually (n3.and (bd3.and bdg))
  filter_upwards [T1, n2, T3] with p h1 h2 h3 q₁ q₂ q₃ c₁ c₂ c₃ hF
  obtain ⟨⟨-, hU1p⟩, B1p⟩ := h1
  obtain ⟨hWp, hU2p⟩ := h2
  obtain ⟨⟨-, hU3p, hgp, hGp⟩, B3p, Bgp⟩ := h3
  have h3p : f₁ ((j p.1).val, p.2) ∈ U₃ := compat p ▸ hU3p
  have hy₃ : (f₁ ((j p.1).val, p.2)).val ∈ A₃.charts.bd I₃ := (hbd₁ _).2 (Or.inl (j p.1).property)
  have hG : Set.MapsTo (bdMapL f₁ hbd₁) {(j p.1, p.2)}ᶜ
      {(⟨f₁ ((j p.1).val, p.2), hy₃⟩ : GA.BoundaryRegular A₃ I₃)}ᶜ := by
    intro w hw h
    have e := f₁.injective (congrArg Subtype.val h)
    exact hw (Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  have hj : Set.MapsTo j {p.1}ᶜ {j p.1}ᶜ := fun w hw h => hw (jinj h)
  have hid : Set.MapsTo (ContinuousMap.id (A₂.Regular I₂)) {p.2}ᶜ {p.2}ᶜ := fun w hw h => hw h
  have hjid : Set.MapsTo (ContinuousMap.prodMap j (ContinuousMap.id (A₂.Regular I₂)))
      {(p.1, p.2)}ᶜ {(j p.1, p.2)}ᶜ := fun w hw h =>
    hw (Prod.ext (jinj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  have hj3 : Set.MapsTo j₃ {f₀ p}ᶜ {j₃ (f₀ p)}ᶜ := fun w hw h => hw (j₃inj h)
  -- the image of the product class in `∂A₃`
  set a := FA.intPart p.1 c₁ (secVal b₁ p.1 q₁) with ha
  set b := FA.intPart p.2 c₂ (secVal a₂ p.2 q₂) with hb
  set C := pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₀ I₀) (GA.regDim A₂ I₂) a b with hC
  have hB1 : HEq (HA.pointMap ℤ p.1 (j p.1) (GA.regDim A₀ I₀) j hj a)
      (FA.bdPart (j p.1).val (j p.1).property (secVal a₁ (j p.1).val hU1p)) := B1p q₁ hU1p c₁ hj
  have P := prodOn_bdL hbd₁ hdim₁ s a₁ a₂ a₃ W hWo HW (j p.1).val p.2 hWp hU1p hU2p h3p
    (j p.1).property c₂ hy₃ hG
  have key1 : HEq (HA.pointMap ℤ (f₀ p) (j₃ (f₀ p)) (GA.regDim A₀ I₀ + GA.regDim A₂ I₂) j₃ hj3
      (HA.pointMap ℤ p (f₀ p) (GA.regDim A₀ I₀ + GA.regDim A₂ I₂) (cmap f₀) hF C))
      (s • FA.bdPart (j₃ (f₀ p)).val (j₃ (f₀ p)).property (secVal a₃ (j₃ (f₀ p)).val hU3p)) := by
    have s1 := pointMap_comp p (f₀ p) (j₃ (f₀ p)) (cmap f₀) j₃ hF hj3
      (GA.regDim A₀ I₀ + GA.regDim A₂ I₂) C
    have et : j₃ (f₀ p) = bdMapL f₁ hbd₁ (j p.1, p.2) := Subtype.ext (compat p)
    have ef : j₃.comp (cmap f₀) =
        (bdMapL f₁ hbd₁).comp (ContinuousMap.prodMap j (ContinuousMap.id (A₂.Regular I₂))) :=
      ContinuousMap.ext fun w => Subtype.ext (compat w)
    have s2 := pointMap_congr p (j₃ (f₀ p)) (bdMapL f₁ hbd₁ (j p.1, p.2)) et (j₃.comp (cmap f₀))
      _ ef (hj3.comp hF) (hG.comp hjid) (GA.regDim A₀ I₀ + GA.regDim A₂ I₂) C
    have s3 := pointMap_comp p (j p.1, p.2) (bdMapL f₁ hbd₁ (j p.1, p.2))
      (ContinuousMap.prodMap j (ContinuousMap.id (A₂.Regular I₂))) (bdMapL f₁ hbd₁) hjid hG
      (GA.regDim A₀ I₀ + GA.regDim A₂ I₂) C
    have s4 : HA.pointMap ℤ p (j p.1, p.2) (GA.regDim A₀ I₀ + GA.regDim A₂ I₂)
        (ContinuousMap.prodMap j (ContinuousMap.id (A₂.Regular I₂))) hjid C =
        pointCrossBilinear ℤ l (j p.1) p.2 (GA.regDim A₀ I₀) (GA.regDim A₂ I₂)
          (HA.pointMap ℤ p.1 (j p.1) (GA.regDim A₀ I₀) j hj a) b := by
      have h := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural ℤ l p.1 p.2 (j p.1) p.2
        j (ContinuousMap.id (A₂.Regular I₂)) hj hid hjid (GA.regDim A₀ I₀) (GA.regDim A₂ I₂) a b
      rw [pointMap_idc] at h
      exact h
    have s5 := cross_heq l (bdMapL f₁ hbd₁) (j p.1) p.2 (bdMapL f₁ hbd₁ (j p.1, p.2)) hG hdeg
      (rfl : GA.regDim A₂ I₂ = GA.regDim A₂ I₂)
      (HA.pointMap ℤ p.1 (j p.1) (GA.regDim A₀ I₀) j hj a) _ hB1 b b HEq.rfl
    refine (heq_of_eq s1).trans (s2.trans ((heq_of_eq (s3.symm.trans
      (congrArg _ s4))).trans (s5.trans (P.trans ?_))))
    exact bdsec_heq a₃ _ _ (compat p).symm hy₃ (j₃ (f₀ p)).property h3p hU3p s
  have key2 : HEq (HA.pointMap ℤ (f₀ p) (j₃ (f₀ p)) (GA.regDim B₀ K₀) j₃ hj3
      (s • FA.intPart (f₀ p) c₃ (secVal b₃ (f₀ p) q₃)))
      (s • FA.bdPart (j₃ (f₀ p)).val (j₃ (f₀ p)).property (secVal a₃ (j₃ (f₀ p)).val hU3p)) := by
    rw [map_zsmul]
    exact zsmul_heq_point (by omega) (B3p q₃ hU3p c₃ hj3) s
  have inj : Function.Injective (HA.pointMap ℤ (f₀ p) (j₃ (f₀ p)) (GA.regDim B₀ K₀) j₃ hj3) := by
    refine pointMap_inj_bd j₃ (f₀ p) c₃ hdegT (secVal σg (f₀ p) hgp)
      (secVal (r • σG) (j₃ (f₀ p)).val hGp) (hgen _ hgp).1 (fun r' h => ?_) hj3
      (Bgp hgp hGp c₃)
    rw [secVal_smul, smul_smul] at h
    exact (mul_eq_zero.1 ((hGen _ hGp).2 _ h)).resolve_right hr0
  exact heq_of_pointMap_heq hdim₀.symm _ _ inj (key1.trans key2.symm)

/-- The face is in the second factor. -/
theorem germProd_faceR (f₁ : A₁.Regular I₁ × A₂.Regular I₂ ≃ₜ A₃.Regular I₃)
    (hbd₁ : ∀ p, (f₁ p).val ∈ A₃.charts.bd I₃ ↔
      p.1.val ∈ A₁.charts.bd I₁ ∨ p.2.val ∈ A₂.charts.bd I₂)
    (hdim₁ : GA.regDim A₃ I₃ = GA.regDim A₁ I₁ + GA.regDim A₂ I₂)
    (f₀ : A₁.Regular I₁ × A₀.Regular I₀ ≃ₜ B₀.Regular K₀)
    (hdim₀ : GA.regDim B₀ K₀ = GA.regDim A₁ I₁ + GA.regDim A₀ I₀)
    (hdeg : GA.regDim A₀ I₀ = GA.regDim A₂ I₂ - 1)
    (j : C(A₀.Regular I₀, GA.BoundaryRegular A₂ I₂)) (jinj : Function.Injective j)
    (j₃ : C(B₀.Regular K₀, GA.BoundaryRegular A₃ I₃)) (j₃inj : Function.Injective j₃)
    (compat : ∀ p, (j₃ (f₀ p)).val = f₁ (p.1, (j p.2).val))
    (s : ℤ) (y : A₁.Regular I₁) (y₀ : A₀.Regular I₀)
    {v₁ : GA.chartLine A₁ I₁ y ℤ} {v₂ : GA.chartLine A₂ I₂ (j y₀).val ℤ}
    {v₃ : GA.chartLine A₃ I₃ (f₁ (y, (j y₀).val)) ℤ}
    {v₂' : GA.chartLine A₀ I₀ y₀ ℤ} {v₃' : GA.chartLine B₀ K₀ (f₀ (y, y₀)) ℤ}
    {v₃b : GA.chartLine A₃ I₃ (j₃ (f₀ (y, y₀))).val ℤ} (h3b : HEq v₃b v₃)
    (H : GermProd l (cmap f₁) y (j y₀).val s v₁ v₂ v₃)
    (B2 : GermBoundary j y₀ v₂' v₂) (B3 : GermBoundary j₃ (f₀ (y, y₀)) v₃' v₃b)
    (Hg : ∀ u : GA.chartLine B₀ K₀ (f₀ (y, y₀)) ℤ, u ≠ 0 →
      ∃ u₃ : GA.chartLine A₃ I₃ (j₃ (f₀ (y, y₀))).val ℤ, u₃ ≠ 0 ∧
        GermBoundary j₃ (f₀ (y, y₀)) u u₃) :
    GermProd l (cmap f₀) y y₀ ((-1 : ℤ) ^ GA.regDim A₁ I₁ * s) v₁ v₂' v₃' := by
  have hpos : 1 ≤ GA.regDim A₂ I₂ := by
    obtain ⟨m, hm, -⟩ := half_chart A₂ I₂ (j y₀).val (j y₀).property
    omega
  have hdegT : GA.regDim B₀ K₀ = GA.regDim A₃ I₃ - 1 := by omega
  obtain ⟨U₁, hU₁, a₁, e₁⟩ := exists_sec y v₁
  obtain ⟨U₂, hU₂, a₂, e₂⟩ := exists_sec (j y₀).val v₂
  obtain ⟨U₃, hU₃, a₃, e₃⟩ := exists_sec (f₁ (y, (j y₀).val)) v₃
  obtain ⟨V₂, hV₂, b₂, f₂e⟩ := exists_sec y₀ v₂'
  obtain ⟨V₃, hV₃, b₃, f₃e⟩ := exists_sec (f₀ (y, y₀)) v₃'
  obtain ⟨hU₃b, e₃b⟩ := secVal_point a₃ _ hU₃ (j₃ (f₀ (y, y₀))).val (compat (y, y₀)) v₃b v₃
    e₃ h3b
  obtain ⟨W, hWo, hyW, HW⟩ := prodOn_of_germProd (l := l) (f := f₁) s y (j y₀).val H a₁ a₂ a₃
    hU₁ hU₂ hU₃ e₁ e₂ e₃
  have bd2 := bdOn_of_germBoundary j y₀ B2 b₂ a₂ hV₂ hU₂ f₂e e₂
  have bd3 := bdOn_of_germBoundary j₃ (f₀ (y, y₀)) B3 b₃ a₃ hV₃ hU₃b f₃e e₃b
  obtain ⟨Wg, σg, hzg, hgen⟩ := exists_gen B₀ K₀ (f₀ (y, y₀))
  have hg0 : secVal σg (f₀ (y, y₀)) hzg ≠ 0 := fun h => by
    have := (hgen _ hzg).2 1 (by rw [one_smul, h])
    exact one_ne_zero this
  obtain ⟨g₃, hg₃, Bg⟩ := Hg _ hg0
  obtain ⟨WG, σG, hwG, hGen⟩ := exists_gen A₃ I₃ (j₃ (f₀ (y, y₀))).val
  obtain ⟨r, hr⟩ := (hGen _ hwG).1 g₃
  have hr0 : r ≠ 0 := fun h => hg₃ (by rw [hr, h, zero_smul])
  have bdg := bdOn_of_germBoundary j₃ (f₀ (y, y₀)) Bg σg (r • σG) hzg hwG rfl
    (by rw [secVal_smul, ← hr])
  refine germProd_of_prodOn (l := l) (f := f₀) _ y y₀ a₁ b₂ b₃ hU₁ hV₂ hV₃ e₁ f₂e f₃e ?_
  have cj : Continuous (fun p : A₁.Regular I₁ × A₀.Regular I₀ => (p.1, (j p.2).val)) :=
    continuous_fst.prod_mk (continuous_subtype_val.comp (j.continuous.comp continuous_snd))
  have n1 : ∀ᶠ a in nhds y₀, a ∈ V₂ ∧ (j a).val ∈ U₂ := by
    have m1 : ∀ᶠ a in nhds y₀, a ∈ V₂ := V₂.2.mem_nhds hV₂
    have m2 : ∀ᶠ a in nhds y₀, (j a).val ∈ U₂ :=
      (continuous_subtype_val.comp j.continuous).continuousAt.preimage_mem_nhds
        (U₂.2.mem_nhds hU₂)
    exact m1.and m2
  have n2 : ∀ᶠ p in nhds (y, y₀), (p.1, (j p.2).val) ∈ W ∧ p.1 ∈ U₁ := by
    have m1 : ∀ᶠ p in nhds (y, y₀), (p.1, (j p.2).val) ∈ W :=
      (cj.continuousAt (x := (y, y₀))).preimage_mem_nhds (hWo.mem_nhds hyW)
    have m2 : ∀ᶠ p in nhds (y, y₀), p.1 ∈ U₁ :=
      (continuous_fst.continuousAt (x := (y, y₀))).preimage_mem_nhds (U₁.2.mem_nhds hU₁)
    exact m1.and m2
  have n3 : ∀ᶠ z in nhds (f₀ (y, y₀)),
      z ∈ V₃ ∧ (j₃ z).val ∈ U₃ ∧ z ∈ Wg ∧ (j₃ z).val ∈ WG := by
    have cj3 : Continuous (fun z => (j₃ z).val) := continuous_subtype_val.comp j₃.continuous
    have m1 : ∀ᶠ z in nhds (f₀ (y, y₀)), z ∈ V₃ := V₃.2.mem_nhds hV₃
    have m2 : ∀ᶠ z in nhds (f₀ (y, y₀)), (j₃ z).val ∈ U₃ :=
      cj3.continuousAt.preimage_mem_nhds (U₃.2.mem_nhds hU₃b)
    have m3 : ∀ᶠ z in nhds (f₀ (y, y₀)), z ∈ Wg := Wg.2.mem_nhds hzg
    have m4 : ∀ᶠ z in nhds (f₀ (y, y₀)), (j₃ z).val ∈ WG :=
      cj3.continuousAt.preimage_mem_nhds (WG.2.mem_nhds hwG)
    exact m1.and (m2.and (m3.and m4))
  have T1 := (continuous_snd.tendsto (y, y₀)).eventually (n1.and bd2)
  have T3 := (f₀.continuous.tendsto (y, y₀)).eventually (n3.and (bd3.and bdg))
  filter_upwards [T1, n2, T3] with p h1 h2 h3 q₁ q₂ q₃ c₁ c₂ c₃ hF
  obtain ⟨⟨-, hU2p⟩, B2p⟩ := h1
  obtain ⟨hWp, hU1p⟩ := h2
  obtain ⟨⟨-, hU3p, hgp, hGp⟩, B3p, Bgp⟩ := h3
  have h3p : f₁ (p.1, (j p.2).val) ∈ U₃ := compat p ▸ hU3p
  have hy₃ : (f₁ (p.1, (j p.2).val)).val ∈ A₃.charts.bd I₃ := (hbd₁ _).2 (Or.inr (j p.2).property)
  have hG : Set.MapsTo (bdMapR f₁ hbd₁) {(p.1, j p.2)}ᶜ
      {(⟨f₁ (p.1, (j p.2).val), hy₃⟩ : GA.BoundaryRegular A₃ I₃)}ᶜ := by
    intro w hw h
    have e := f₁.injective (congrArg Subtype.val h)
    exact hw (Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2))
  have hj : Set.MapsTo j {p.2}ᶜ {j p.2}ᶜ := fun w hw h => hw (jinj h)
  have hid : Set.MapsTo (ContinuousMap.id (A₁.Regular I₁)) {p.1}ᶜ {p.1}ᶜ := fun w hw h => hw h
  have hjid : Set.MapsTo (ContinuousMap.prodMap (ContinuousMap.id (A₁.Regular I₁)) j)
      {(p.1, p.2)}ᶜ {(p.1, j p.2)}ᶜ := fun w hw h =>
    hw (Prod.ext (Prod.mk.inj h).1 (jinj (Prod.mk.inj h).2))
  have hj3 : Set.MapsTo j₃ {f₀ p}ᶜ {j₃ (f₀ p)}ᶜ := fun w hw h => hw (j₃inj h)
  set a := FA.intPart p.1 c₁ (secVal a₁ p.1 q₁) with ha
  set b := FA.intPart p.2 c₂ (secVal b₂ p.2 q₂) with hb
  set C := pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I₁) (GA.regDim A₀ I₀) a b with hC
  have hB2 : HEq (HA.pointMap ℤ p.2 (j p.2) (GA.regDim A₀ I₀) j hj b)
      (FA.bdPart (j p.2).val (j p.2).property (secVal a₂ (j p.2).val hU2p)) := B2p q₂ hU2p c₂ hj
  have P := prodOn_bdR hbd₁ hdim₁ s a₁ a₂ a₃ W hWo HW p.1 (j p.2).val hWp hU1p hU2p h3p
    c₁ (j p.2).property hy₃ hG
  have key1 : HEq (HA.pointMap ℤ (f₀ p) (j₃ (f₀ p)) (GA.regDim A₁ I₁ + GA.regDim A₀ I₀) j₃ hj3
      (HA.pointMap ℤ p (f₀ p) (GA.regDim A₁ I₁ + GA.regDim A₀ I₀) (cmap f₀) hF C))
      (((-1 : ℤ) ^ GA.regDim A₁ I₁ * s) •
        FA.bdPart (j₃ (f₀ p)).val (j₃ (f₀ p)).property (secVal a₃ (j₃ (f₀ p)).val hU3p)) := by
    have s1 := pointMap_comp p (f₀ p) (j₃ (f₀ p)) (cmap f₀) j₃ hF hj3
      (GA.regDim A₁ I₁ + GA.regDim A₀ I₀) C
    have et : j₃ (f₀ p) = bdMapR f₁ hbd₁ (p.1, j p.2) := Subtype.ext (compat p)
    have ef : j₃.comp (cmap f₀) =
        (bdMapR f₁ hbd₁).comp (ContinuousMap.prodMap (ContinuousMap.id (A₁.Regular I₁)) j) :=
      ContinuousMap.ext fun w => Subtype.ext (compat w)
    have s2 := pointMap_congr p (j₃ (f₀ p)) (bdMapR f₁ hbd₁ (p.1, j p.2)) et (j₃.comp (cmap f₀))
      _ ef (hj3.comp hF) (hG.comp hjid) (GA.regDim A₁ I₁ + GA.regDim A₀ I₀) C
    have s3 := pointMap_comp p (p.1, j p.2) (bdMapR f₁ hbd₁ (p.1, j p.2))
      (ContinuousMap.prodMap (ContinuousMap.id (A₁.Regular I₁)) j) (bdMapR f₁ hbd₁) hjid hG
      (GA.regDim A₁ I₁ + GA.regDim A₀ I₀) C
    have s4 : HA.pointMap ℤ p (p.1, j p.2) (GA.regDim A₁ I₁ + GA.regDim A₀ I₀)
        (ContinuousMap.prodMap (ContinuousMap.id (A₁.Regular I₁)) j) hjid C =
        pointCrossBilinear ℤ l p.1 (j p.2) (GA.regDim A₁ I₁) (GA.regDim A₀ I₀) a
          (HA.pointMap ℤ p.2 (j p.2) (GA.regDim A₀ I₀) j hj b) := by
      have h := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural ℤ l p.1 p.2 p.1 (j p.2)
        (ContinuousMap.id (A₁.Regular I₁)) j hid hj hjid (GA.regDim A₁ I₁) (GA.regDim A₀ I₀) a b
      rw [pointMap_idc] at h
      exact h
    have s5 := cross_heq l (bdMapR f₁ hbd₁) p.1 (j p.2) (bdMapR f₁ hbd₁ (p.1, j p.2)) hG
      (rfl : GA.regDim A₁ I₁ = GA.regDim A₁ I₁) hdeg a a HEq.rfl
      (HA.pointMap ℤ p.2 (j p.2) (GA.regDim A₀ I₀) j hj b) _ hB2
    refine (heq_of_eq s1).trans (s2.trans ((heq_of_eq (s3.symm.trans
      (congrArg _ s4))).trans (s5.trans (P.trans ?_))))
    exact bdsec_heq a₃ _ _ (compat p).symm hy₃ (j₃ (f₀ p)).property h3p hU3p _
  have key2 : HEq (HA.pointMap ℤ (f₀ p) (j₃ (f₀ p)) (GA.regDim B₀ K₀) j₃ hj3
      (((-1 : ℤ) ^ GA.regDim A₁ I₁ * s) • FA.intPart (f₀ p) c₃ (secVal b₃ (f₀ p) q₃)))
      (((-1 : ℤ) ^ GA.regDim A₁ I₁ * s) •
        FA.bdPart (j₃ (f₀ p)).val (j₃ (f₀ p)).property (secVal a₃ (j₃ (f₀ p)).val hU3p)) := by
    rw [map_zsmul]
    exact zsmul_heq_point (by omega) (B3p q₃ hU3p c₃ hj3) _
  have inj : Function.Injective (HA.pointMap ℤ (f₀ p) (j₃ (f₀ p)) (GA.regDim B₀ K₀) j₃ hj3) := by
    refine pointMap_inj_bd j₃ (f₀ p) c₃ hdegT (secVal σg (f₀ p) hgp)
      (secVal (r • σG) (j₃ (f₀ p)).val hGp) (hgen _ hgp).1 (fun r' h => ?_) hj3
      (Bgp hgp hGp c₃)
    rw [secVal_smul, smul_smul] at h
    exact (mul_eq_zero.1 ((hGen _ hGp).2 _ h)).resolve_right hr0
  exact heq_of_pointMap_heq hdim₀.symm _ _ inj (key1.trans key2.symm)

end Glue

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

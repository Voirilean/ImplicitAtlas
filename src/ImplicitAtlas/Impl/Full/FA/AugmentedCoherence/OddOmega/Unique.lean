import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Theta
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Sheaf
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.Basic
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic

/-!
The geometric comparison predicates `GermPush`, `GermBoundary`, `GermProd` of Pardon,
arXiv:1309.2370v6, Definition 7.2.6 determine their target values.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

section Atlas

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  (A : GA.Atlas X ι d) (I : Finset ι)

/-- Interior points are dense in the regular locus of a chart. -/
theorem interior_dense (x : A.Regular I) (N : Set (A.Regular I)) (hN : N ∈ nhds x) :
    ∃ y ∈ N, y.val ∉ A.charts.bd I := by
  by_cases hx : x.val ∈ A.charts.bd I
  · obtain ⟨m, _, χ, hxs, hχ⟩ := half_chart A I x hx
    have h0 : (χ x).1.1 = 0 := (hχ x hxs).1 hx
    let γ : ℝ → Half m := fun t => (⟨max t 0, le_max_right t 0⟩, (χ x).2)
    have hγ : Continuous γ :=
      ((continuous_id.max continuous_const).subtype_mk _).prod_mk continuous_const
    have hγ0 : γ 0 = χ x :=
      Prod.ext (Subtype.ext ((max_self (0 : ℝ)).trans h0.symm)) rfl
    have htgt : χ x ∈ χ.target := χ.map_source hxs
    have hcont : ContinuousAt (fun t => χ.symm (γ t)) 0 := by
      refine ContinuousAt.comp ?_ hγ.continuousAt
      rw [hγ0]
      exact χ.continuousAt_symm htgt
    have h1 : ∀ᶠ t in nhds (0 : ℝ), χ.symm (γ t) ∈ N := by
      apply hcont
      show N ∈ nhds (χ.symm (γ 0))
      rw [hγ0, χ.left_inv hxs]
      exact hN
    have h2 : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ χ.target :=
      hγ.continuousAt (by rw [hγ0]; exact χ.open_target.mem_nhds htgt)
    have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (χ.symm (γ t) ∈ N ∧ γ t ∈ χ.target) ∧
        t ∈ Set.Ioi (0 : ℝ) :=
      ((h1.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := h3.exists
    refine ⟨_, ht1, fun hb => ?_⟩
    have hs := χ.map_target ht2
    have h4 := (hχ _ hs).1 hb
    rw [χ.right_inv ht2] at h4
    change max t 0 = 0 at h4
    have ht4 : 0 < t := ht3
    rw [max_eq_left ht4.le] at h4
    exact ht4.ne' h4
  · exact ⟨x, mem_of_mem_nhds hN, hx⟩

/-- Two sections of `o_reg` which agree at points accumulating at `z` have the same germ at `z`. -/
theorem value_agree (R : Type) [CommRing R] (z : A.Regular I) (U U' : Opens (A.Regular I)) (hz : z ∈ U) (hz' : z ∈ U')
    (a : (GA.regularOrientation A I R).obj U) (a' : (GA.regularOrientation A I R).obj U')
    (near : ∀ N ∈ nhds z, ∃ y ∈ N, ∃ (hy : y ∈ U) (hy' : y ∈ U'),
      HA.openGerm (GA.regularOrientation A I R) U y hy a =
        HA.openGerm (GA.regularOrientation A I R) U' y hy' a') :
    HA.openGerm (GA.regularOrientation A I R) U z hz a =
      HA.openGerm (GA.regularOrientation A I R) U' z hz' a' := by
  obtain ⟨Φ, -, -⟩ := stalkByRelief ι X d A R I
  obtain ⟨e0⟩ := (GA.Impl.LineRank.lineRanks ι X d A R).2.1 I z
  obtain ⟨W, σ, hzW, hgen⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_generating_section
      A I R z ⟨e0.trans (Φ z).symm.toLinearEquiv⟩
  obtain ⟨r, hr⟩ := (hgen z hzW).surjective
    (HA.openGerm (GA.regularOrientation A I R) U z hz a)
  obtain ⟨r', hr'⟩ := (hgen z hzW).surjective
    (HA.openGerm (GA.regularOrientation A I R) U' z hz' a')
  have h1 : HA.openGerm (GA.regularOrientation A I R) U z hz a =
      HA.openGerm (GA.regularOrientation A I R) W z hzW (r • σ) := by
    rw [map_smul]
    exact hr.symm
  have h1' : HA.openGerm (GA.regularOrientation A I R) U' z hz' a' =
      HA.openGerm (GA.regularOrientation A I R) W z hzW (r' • σ) := by
    rw [map_smul]
    exact hr'.symm
  obtain ⟨V, hzV, hVU, hVW, e1⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_res_eq_of_germ_eq
      R (GA.regularOrientation A I R) U W z hz hzW a (r • σ) h1
  obtain ⟨V', hzV', hVU', hVW', e1'⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_res_eq_of_germ_eq
      R (GA.regularOrientation A I R) U' W z hz' hzW a' (r' • σ) h1'
  have hN : (V : Set (A.Regular I)) ∩ V' ∈ nhds z :=
    Filter.inter_mem (V.2.mem_nhds hzV) (V'.2.mem_nhds hzV')
  obtain ⟨y, ⟨hyV, hyV'⟩, hy, hy', heq⟩ := near _ hN
  have hyW : y ∈ W := hVW hyV
  have g1 : HA.openGerm (GA.regularOrientation A I R) U y hy a =
      r • HA.openGerm (GA.regularOrientation A I R) W y hyW σ := by
    rw [← HA.openGerm_res (GA.regularOrientation A I R) hVU y hyV a, e1,
      HA.openGerm_res (GA.regularOrientation A I R) hVW y hyV (r • σ), map_smul]
  have g2 : HA.openGerm (GA.regularOrientation A I R) U' y hy' a' =
      r' • HA.openGerm (GA.regularOrientation A I R) W y hyW σ := by
    rw [← HA.openGerm_res (GA.regularOrientation A I R) hVU' y hyV' a', e1',
      HA.openGerm_res (GA.regularOrientation A I R) hVW' y hyV' (r' • σ), map_smul]
  have hrr : r = r' := (hgen y hyW).injective (by
    show r • _ = r' • _
    rw [← g1, ← g2]
    exact heq)
  subst hrr
  rw [← hr, ← hr']

theorem intPart_inj (y : A.Regular I) (h : y.val ∉ A.charts.bd I)
    (a b : GA.chartLine A I y ℤ) (e : intPart y h a = intPart y h b) : a = b := by
  have k := congrArg (eqToHom (GA.chartLine_of_not_bd A I y h ℤ).symm).hom e
  unfold intPart at k
  rwa [eqToHom_cancel, eqToHom_cancel] at k

theorem bdPart_inj (y : A.Regular I) (h : y.val ∈ A.charts.bd I)
    (a b : GA.chartLine A I y ℤ) (e : bdPart y h a = bdPart y h b) : a = b := by
  have k := congrArg (eqToHom (GA.chartLine_of_bd A I y h ℤ).symm).hom e
  unfold bdPart at k
  rwa [eqToHom_cancel, eqToHom_cancel] at k

end Atlas

section Unique

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃}

theorem germPush_unique (f : C(A₁.Regular I₁, A₂.Regular I₂)) (finj : Function.Injective f)
    (y : A₁.Regular I₁)
    (hdense : ∀ N ∈ nhds y, ∃ y₁ ∈ N, y₁.val ∉ A₁.charts.bd I₁ ∧ (f y₁).val ∉ A₂.charts.bd I₂)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ v₂' : GA.chartLine A₂ I₂ (f y) ℤ)
    (H : GermPush f y v₁ v₂) (H' : GermPush f y v₁ v₂') : v₂ = v₂' := by
  obtain ⟨Φ₁, hsec₁, -⟩ := stalkByRelief ι₁ X₁ d₁ A₁ ℤ I₁
  obtain ⟨Φ₂, hsec₂, -⟩ := stalkByRelief ι₂ X₂ d₂ A₂ ℤ I₂
  obtain ⟨U₁, hy₁, a₁, ha₁⟩ := germ_surj (GA.regularOrientation A₁ I₁ ℤ) y ((Φ₁ y).inv v₁)
  obtain ⟨U₂, hy₂, a₂, ha₂⟩ :=
    germ_surj (GA.regularOrientation A₂ I₂ ℤ) (f y) ((Φ₂ (f y)).inv v₂)
  obtain ⟨U₂', hy₂', a₂', ha₂'⟩ :=
    germ_surj (GA.regularOrientation A₂ I₂ ℤ) (f y) ((Φ₂ (f y)).inv v₂')
  have e₁ : (Φ₁ y).hom (HA.openGerm (GA.regularOrientation A₁ I₁ ℤ) U₁ y hy₁ a₁) = v₁ := by
    rw [ha₁]
    exact (Φ₁ y).inv_hom_id_apply v₁
  have e₂ : (Φ₂ (f y)).hom (HA.openGerm (GA.regularOrientation A₂ I₂ ℤ) U₂ (f y) hy₂ a₂) = v₂ := by
    rw [ha₂]
    exact (Φ₂ (f y)).inv_hom_id_apply v₂
  have e₂' : (Φ₂ (f y)).hom (HA.openGerm (GA.regularOrientation A₂ I₂ ℤ) U₂' (f y) hy₂' a₂') =
      v₂' := by
    rw [ha₂']
    exact (Φ₂ (f y)).inv_hom_id_apply v₂'
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ := hsec₁ U₁ a₁ y hy₁
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ := hsec₂ U₂ a₂ (f y) hy₂
  obtain ⟨K₂', hK₂', hKU₂', c₂', hc₂'⟩ := hsec₂ U₂' a₂' (f y) hy₂'
  have r₁ : c₁.Represents y (interior_subset hK₁) v₁ := by
    have h := hc₁ y (interior_subset hK₁)
    rwa [e₁] at h
  have r₂ : c₂.Represents (f y) (interior_subset hK₂) v₂ := by
    have h := hc₂ (f y) (interior_subset hK₂)
    rwa [e₂] at h
  have r₂' : c₂'.Represents (f y) (interior_subset hK₂') v₂' := by
    have h := hc₂' (f y) (interior_subset hK₂')
    rwa [e₂'] at h
  have HA1 := H K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂
  have HA2 := H' K₁ hK₁ c₁ r₁ K₂' hK₂' c₂' r₂'
  have agree := value_agree A₂ I₂ ℤ (f y) U₂ U₂' hy₂ hy₂' a₂ a₂' (fun N hN => by
    have h3 : ∀ᶠ y₁ in nhds y, y₁ ∈ K₁.1 ∧ f y₁ ∈ N ∧ f y₁ ∈ K₂.1 ∧ f y₁ ∈ K₂'.1 := by
      have m1 : ∀ᶠ y₁ in nhds y, y₁ ∈ K₁.1 := mem_interior_iff_mem_nhds.1 hK₁
      have m2 : ∀ᶠ y₁ in nhds y, f y₁ ∈ N := f.continuous.continuousAt hN
      have m3 : ∀ᶠ y₁ in nhds y, f y₁ ∈ K₂.1 :=
        f.continuous.continuousAt (mem_interior_iff_mem_nhds.1 hK₂)
      have m4 : ∀ᶠ y₁ in nhds y, f y₁ ∈ K₂'.1 :=
        f.continuous.continuousAt (mem_interior_iff_mem_nhds.1 hK₂')
      exact m1.and (m2.and (m3.and m4))
    obtain ⟨y₁, ⟨⟨P1, P2⟩, m1, mN, m2, m2'⟩, b1, b2⟩ := hdense _ ((HA1.and HA2).and h3)
    refine ⟨f y₁, mN, hKU₂ m2, hKU₂' m2', ?_⟩
    have p := P1 m1 m2 b1 b2 _ _ (hc₁ y₁ m1) (hc₂ (f y₁) m2)
    have p' := P2 m1 m2' b1 b2 _ _ (hc₁ y₁ m1) (hc₂' (f y₁) m2')
    have hm : Set.MapsTo f {y₁}ᶜ {f y₁}ᶜ := fun x hx hfx => hx (finj hfx)
    have e := intPart_inj A₂ I₂ (f y₁) b2 _ _ (eq_of_heq ((p hm).symm.trans (p' hm)))
    exact (Φ₂ (f y₁)).toLinearEquiv.injective e)
  rw [← e₂, ← e₂', agree]

theorem germBoundary_unique (j : C(A₁.Regular I₁, GA.BoundaryRegular A₂ I₂))
    (jinj : Function.Injective j) (y : A₁.Regular I₁)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ v₂' : GA.chartLine A₂ I₂ (j y).val ℤ)
    (H : GermBoundary j y v₁ v₂) (H' : GermBoundary j y v₁ v₂') : v₂ = v₂' := by
  obtain ⟨Φ₁, hsec₁, -⟩ := stalkByRelief ι₁ X₁ d₁ A₁ ℤ I₁
  obtain ⟨Φ₂, hsec₂, -⟩ := stalkByRelief ι₂ X₂ d₂ A₂ ℤ I₂
  have jc : Continuous fun y₁ => (j y₁).val := continuous_subtype_val.comp j.continuous
  obtain ⟨U₁, hy₁, a₁, ha₁⟩ := germ_surj (GA.regularOrientation A₁ I₁ ℤ) y ((Φ₁ y).inv v₁)
  obtain ⟨U₂, hy₂, a₂, ha₂⟩ :=
    germ_surj (GA.regularOrientation A₂ I₂ ℤ) (j y).val ((Φ₂ (j y).val).inv v₂)
  obtain ⟨U₂', hy₂', a₂', ha₂'⟩ :=
    germ_surj (GA.regularOrientation A₂ I₂ ℤ) (j y).val ((Φ₂ (j y).val).inv v₂')
  have e₁ : (Φ₁ y).hom (HA.openGerm (GA.regularOrientation A₁ I₁ ℤ) U₁ y hy₁ a₁) = v₁ := by
    rw [ha₁]
    exact (Φ₁ y).inv_hom_id_apply v₁
  have e₂ : (Φ₂ (j y).val).hom
      (HA.openGerm (GA.regularOrientation A₂ I₂ ℤ) U₂ (j y).val hy₂ a₂) = v₂ := by
    rw [ha₂]
    exact (Φ₂ (j y).val).inv_hom_id_apply v₂
  have e₂' : (Φ₂ (j y).val).hom
      (HA.openGerm (GA.regularOrientation A₂ I₂ ℤ) U₂' (j y).val hy₂' a₂') = v₂' := by
    rw [ha₂']
    exact (Φ₂ (j y).val).inv_hom_id_apply v₂'
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ := hsec₁ U₁ a₁ y hy₁
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ := hsec₂ U₂ a₂ (j y).val hy₂
  obtain ⟨K₂', hK₂', hKU₂', c₂', hc₂'⟩ := hsec₂ U₂' a₂' (j y).val hy₂'
  have r₁ : c₁.Represents y (interior_subset hK₁) v₁ := by
    have h := hc₁ y (interior_subset hK₁)
    rwa [e₁] at h
  have r₂ : c₂.Represents (j y).val (interior_subset hK₂) v₂ := by
    have h := hc₂ (j y).val (interior_subset hK₂)
    rwa [e₂] at h
  have r₂' : c₂'.Represents (j y).val (interior_subset hK₂') v₂' := by
    have h := hc₂' (j y).val (interior_subset hK₂')
    rwa [e₂'] at h
  have HA1 := H K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂
  have HA2 := H' K₁ hK₁ c₁ r₁ K₂' hK₂' c₂' r₂'
  have agree := value_agree A₂ I₂ ℤ (j y).val U₂ U₂' hy₂ hy₂' a₂ a₂' (fun N hN => by
    have h3 : ∀ᶠ y₁ in nhds y, y₁ ∈ K₁.1 ∧ (j y₁).val ∈ N ∧ (j y₁).val ∈ K₂.1 ∧
        (j y₁).val ∈ K₂'.1 := by
      have m1 : ∀ᶠ y₁ in nhds y, y₁ ∈ K₁.1 := mem_interior_iff_mem_nhds.1 hK₁
      have m2 : ∀ᶠ y₁ in nhds y, (j y₁).val ∈ N := jc.continuousAt hN
      have m3 : ∀ᶠ y₁ in nhds y, (j y₁).val ∈ K₂.1 :=
        jc.continuousAt (mem_interior_iff_mem_nhds.1 hK₂)
      have m4 : ∀ᶠ y₁ in nhds y, (j y₁).val ∈ K₂'.1 :=
        jc.continuousAt (mem_interior_iff_mem_nhds.1 hK₂')
      exact m1.and (m2.and (m3.and m4))
    obtain ⟨y₁, ⟨⟨P1, P2⟩, m1, mN, m2, m2'⟩, b1⟩ :=
      interior_dense A₁ I₁ y _ ((HA1.and HA2).and h3)
    refine ⟨(j y₁).val, mN, hKU₂ m2, hKU₂' m2', ?_⟩
    have p := P1 m1 m2 b1 _ _ (hc₁ y₁ m1) (hc₂ (j y₁).val m2)
    have p' := P2 m1 m2' b1 _ _ (hc₁ y₁ m1) (hc₂' (j y₁).val m2')
    have hm : Set.MapsTo j {y₁}ᶜ {j y₁}ᶜ := fun x hx hfx => hx (jinj hfx)
    have e := bdPart_inj A₂ I₂ (j y₁).val (j y₁).property _ _
      (eq_of_heq ((p hm).symm.trans (p' hm)))
    exact (Φ₂ (j y₁).val).toLinearEquiv.injective e)
  rw [← e₂, ← e₂', agree]

theorem germProd_unique (l : HA.RelativeShuffleLeibniz ℤ)
    (f : C(A₁.Regular I₁ × A₂.Regular I₂, A₃.Regular I₃)) (finj : Function.Injective f)
    (fbd : ∀ p, p.1.val ∉ A₁.charts.bd I₁ → p.2.val ∉ A₂.charts.bd I₂ →
      (f p).val ∉ A₃.charts.bd I₃)
    (y : A₁.Regular I₁) (y' : A₂.Regular I₂) (sgn : ℤ) (hsgn : sgn * sgn = 1)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ y' ℤ)
    (v₃ v₃' : GA.chartLine A₃ I₃ (f (y, y')) ℤ)
    (H : GermProd l f y y' sgn v₁ v₂ v₃) (H' : GermProd l f y y' sgn v₁ v₂ v₃') : v₃ = v₃' := by
  obtain ⟨Φ₁, hsec₁, -⟩ := stalkByRelief ι₁ X₁ d₁ A₁ ℤ I₁
  obtain ⟨Φ₂, hsec₂, -⟩ := stalkByRelief ι₂ X₂ d₂ A₂ ℤ I₂
  obtain ⟨Φ₃, hsec₃, -⟩ := stalkByRelief ι₃ X₃ d₃ A₃ ℤ I₃
  obtain ⟨U₁, hy₁, a₁, ha₁⟩ := germ_surj (GA.regularOrientation A₁ I₁ ℤ) y ((Φ₁ y).inv v₁)
  obtain ⟨U₂, hy₂, a₂, ha₂⟩ := germ_surj (GA.regularOrientation A₂ I₂ ℤ) y' ((Φ₂ y').inv v₂)
  obtain ⟨U₃, hy₃, a₃, ha₃⟩ :=
    germ_surj (GA.regularOrientation A₃ I₃ ℤ) (f (y, y')) ((Φ₃ (f (y, y'))).inv v₃)
  obtain ⟨U₃', hy₃', a₃', ha₃'⟩ :=
    germ_surj (GA.regularOrientation A₃ I₃ ℤ) (f (y, y')) ((Φ₃ (f (y, y'))).inv v₃')
  have e₁ : (Φ₁ y).hom (HA.openGerm (GA.regularOrientation A₁ I₁ ℤ) U₁ y hy₁ a₁) = v₁ := by
    rw [ha₁]
    exact (Φ₁ y).inv_hom_id_apply v₁
  have e₂ : (Φ₂ y').hom (HA.openGerm (GA.regularOrientation A₂ I₂ ℤ) U₂ y' hy₂ a₂) = v₂ := by
    rw [ha₂]
    exact (Φ₂ y').inv_hom_id_apply v₂
  have e₃ : (Φ₃ (f (y, y'))).hom
      (HA.openGerm (GA.regularOrientation A₃ I₃ ℤ) U₃ (f (y, y')) hy₃ a₃) = v₃ := by
    rw [ha₃]
    exact (Φ₃ (f (y, y'))).inv_hom_id_apply v₃
  have e₃' : (Φ₃ (f (y, y'))).hom
      (HA.openGerm (GA.regularOrientation A₃ I₃ ℤ) U₃' (f (y, y')) hy₃' a₃') = v₃' := by
    rw [ha₃']
    exact (Φ₃ (f (y, y'))).inv_hom_id_apply v₃'
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ := hsec₁ U₁ a₁ y hy₁
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ := hsec₂ U₂ a₂ y' hy₂
  obtain ⟨K₃, hK₃, hKU₃, c₃, hc₃⟩ := hsec₃ U₃ a₃ (f (y, y')) hy₃
  obtain ⟨K₃', hK₃', hKU₃', c₃', hc₃'⟩ := hsec₃ U₃' a₃' (f (y, y')) hy₃'
  have r₁ : c₁.Represents y (interior_subset hK₁) v₁ := by
    have h := hc₁ y (interior_subset hK₁)
    rwa [e₁] at h
  have r₂ : c₂.Represents y' (interior_subset hK₂) v₂ := by
    have h := hc₂ y' (interior_subset hK₂)
    rwa [e₂] at h
  have r₃ : c₃.Represents (f (y, y')) (interior_subset hK₃) v₃ := by
    have h := hc₃ (f (y, y')) (interior_subset hK₃)
    rwa [e₃] at h
  have r₃' : c₃'.Represents (f (y, y')) (interior_subset hK₃') v₃' := by
    have h := hc₃' (f (y, y')) (interior_subset hK₃')
    rwa [e₃'] at h
  have HA1 := H K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂ K₃ hK₃ c₃ r₃
  have HA2 := H' K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂ K₃' hK₃' c₃' r₃'
  have agree := value_agree A₃ I₃ ℤ (f (y, y')) U₃ U₃' hy₃ hy₃' a₃ a₃' (fun N hN => by
    have h3 : ∀ᶠ p in nhds (y, y'), p.1 ∈ K₁.1 ∧ p.2 ∈ K₂.1 ∧ f p ∈ N ∧ f p ∈ K₃.1 ∧
        f p ∈ K₃'.1 := by
      have m1 : ∀ᶠ p in nhds (y, y'), p.1 ∈ K₁.1 :=
        continuous_fst.continuousAt (mem_interior_iff_mem_nhds.1 hK₁)
      have m2 : ∀ᶠ p in nhds (y, y'), p.2 ∈ K₂.1 :=
        continuous_snd.continuousAt (mem_interior_iff_mem_nhds.1 hK₂)
      have mN : ∀ᶠ p in nhds (y, y'), f p ∈ N := f.continuous.continuousAt hN
      have m3 : ∀ᶠ p in nhds (y, y'), f p ∈ K₃.1 :=
        f.continuous.continuousAt (mem_interior_iff_mem_nhds.1 hK₃)
      have m4 : ∀ᶠ p in nhds (y, y'), f p ∈ K₃'.1 :=
        f.continuous.continuousAt (mem_interior_iff_mem_nhds.1 hK₃')
      exact m1.and (m2.and (mN.and (m3.and m4)))
    obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1 ((HA1.and HA2).and h3)
    obtain ⟨y₁, h1, b1⟩ := interior_dense A₁ I₁ y V hV
    obtain ⟨y₂, h2, b2⟩ := interior_dense A₂ I₂ y' V' hV'
    obtain ⟨⟨P1, P2⟩, m1, m2, mN, m3, m3'⟩ := hVV (Set.mk_mem_prod h1 h2)
    have b3 := fbd (y₁, y₂) b1 b2
    refine ⟨f (y₁, y₂), mN, hKU₃ m3, hKU₃' m3', ?_⟩
    have p := P1 m1 m2 m3 b1 b2 b3 _ _ _ (hc₁ y₁ m1) (hc₂ y₂ m2) (hc₃ _ m3)
    have p' := P2 m1 m2 m3' b1 b2 b3 _ _ _ (hc₁ y₁ m1) (hc₂ y₂ m2) (hc₃' _ m3')
    have hm : Set.MapsTo f {(y₁, y₂)}ᶜ {f (y₁, y₂)}ᶜ := fun x hx hfx => hx (finj hfx)
    have e0 := eq_of_heq ((p hm).symm.trans (p' hm))
    have e1 := congrArg (fun z => sgn • z) e0
    simp only [smul_smul, hsgn, one_smul] at e1
    have e := intPart_inj A₃ I₃ _ b3 _ _ e1
    exact (Φ₃ (f (y₁, y₂))).toLinearEquiv.injective e)
  rw [← e₃, ← e₃', agree]

end Unique

end ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega
end

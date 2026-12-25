import Mathlib

/-! Gluing two smooth solutions of one smooth differential equation, depending on parameters,
along their common initial time. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open Set Filter
open scoped ContDiff Topology

theorem glue_contDiffOn_nat (n : ℕ) :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (V : ℝ × F → F) (O : Set (ℝ × F)), IsOpen O → ContDiffOn ℝ ∞ V O →
      ∀ (a s b : ℝ), a < s → s < b → ∀ (W : Set E), IsOpen W → ∀ (f g : ℝ × E → F),
      ContDiffOn ℝ ∞ f (Icc a s ×ˢ W) → ContDiffOn ℝ ∞ g (Icc s b ×ˢ W) →
      (∀ t ∈ Icc a s, ∀ x ∈ W, (t, f (t, x)) ∈ O ∧
        HasDerivWithinAt (fun r => f (r, x)) (V (t, f (t, x))) (Icc a s) t) →
      (∀ t ∈ Icc s b, ∀ x ∈ W, (t, g (t, x)) ∈ O ∧
        HasDerivWithinAt (fun r => g (r, x)) (V (t, g (t, x))) (Icc s b) t) →
      (∀ x ∈ W, f (s, x) = g (s, x)) →
      ContDiffOn ℝ n (fun z : ℝ × E => if z.1 ≤ s then f z else g z) (Ioo a b ×ˢ W) := by
  induction n with
  | zero =>
    intro E F _ _ _ _ V O _ _ a s b has hsb W hW f g hf hg _ _ hfg
    rw [Nat.cast_zero, contDiffOn_zero]
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy z.1 s with h | h | h
    · have hS : Icc a s ×ˢ W ∈ 𝓝 z := prod_mem_nhds (Icc_mem_nhds hz.1.1 h) (hW.mem_nhds hz.2)
      refine (hf.continuousOn.continuousAt hS).congr ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with w hw
      exact (if_pos (le_of_lt hw)).symm
    · have h1 : ContinuousWithinAt (fun z : ℝ × E => if z.1 ≤ s then f z else g z)
          (Iic s ×ˢ univ) z := by
        have hmem : Icc a s ×ˢ W ∈ 𝓝[Iic s ×ˢ univ] z := by
          refine mem_nhdsWithin.mpr ⟨Ioi a ×ˢ W, isOpen_Ioi.prod hW, ⟨hz.1.1, hz.2⟩, ?_⟩
          rintro w ⟨⟨hw1, hw2⟩, hw3, _⟩
          exact ⟨⟨le_of_lt hw1, hw3⟩, hw2⟩
        have hzS : z ∈ Icc a s ×ˢ W := ⟨⟨le_of_lt hz.1.1, le_of_eq h⟩, hz.2⟩
        refine ((hf.continuousOn z hzS).mono_of_mem_nhdsWithin hmem).congr (fun w hw => ?_) ?_
        · exact if_pos hw.1
        · exact if_pos (le_of_eq h)
      have h2 : ContinuousWithinAt (fun z : ℝ × E => if z.1 ≤ s then f z else g z)
          (Ici s ×ˢ W) z := by
        have hmem : Icc s b ×ˢ W ∈ 𝓝[Ici s ×ˢ W] z := by
          refine mem_nhdsWithin.mpr ⟨Iio b ×ˢ univ, isOpen_Iio.prod isOpen_univ,
            ⟨hz.1.2, mem_univ _⟩, ?_⟩
          rintro w ⟨⟨hw1, _⟩, hw3, hw4⟩
          exact ⟨⟨hw3, le_of_lt hw1⟩, hw4⟩
        have hzS : z ∈ Icc s b ×ˢ W := ⟨⟨le_of_eq h.symm, le_of_lt hz.1.2⟩, hz.2⟩
        have e : ∀ w ∈ Ici s ×ˢ W, (if w.1 ≤ s then f w else g w) = g w := by
          intro w hw
          split
          · rename_i hle
            have hws : w.1 = s := le_antisymm hle hw.1
            have : w = (s, w.2) := by rw [← hws]
            rw [this]
            exact hfg _ hw.2
          · rfl
        refine ((hg.continuousOn z hzS).mono_of_mem_nhdsWithin hmem).congr e ?_
        exact e z ⟨le_of_eq h.symm, hz.2⟩
      refine (h1.union h2).continuousAt (mem_of_superset ((hW.preimage continuous_snd).mem_nhds
        hz.2) fun w hw => ?_)
      rcases le_total w.1 s with hw1 | hw1
      · exact Or.inl ⟨hw1, mem_univ _⟩
      · exact Or.inr ⟨hw1, hw⟩
    · have hS : Icc s b ×ˢ W ∈ 𝓝 z := prod_mem_nhds (Icc_mem_nhds h hz.1.2) (hW.mem_nhds hz.2)
      refine (hg.continuousOn.continuousAt hS).congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with w hw
      exact (if_neg (not_le.mpr hw)).symm
  | succ n ih =>
    intro E F _ _ _ _ V O hO hV a s b has hsb W hW f g hf hg hfo hgo hfg
    set S := Icc a s ×ˢ W with hSdef
    set T := Icc s b ×ˢ W with hTdef
    have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc has).prod hW.uniqueDiffOn
    have hTu : UniqueDiffOn ℝ T := (uniqueDiffOn_Icc hsb).prod hW.uniqueDiffOn
    set Df : ℝ × E → E →L[ℝ] F := fun z =>
      (fderivWithin ℝ f S z).comp (ContinuousLinearMap.inr ℝ ℝ E) with hDf
    set Dg : ℝ × E → E →L[ℝ] F := fun z =>
      (fderivWithin ℝ g T z).comp (ContinuousLinearMap.inr ℝ ℝ E) with hDg
    set DV : ℝ × F → F →L[ℝ] F := fun y =>
      (fderiv ℝ V y).comp (ContinuousLinearMap.inr ℝ ℝ F) with hDV
    -- facts shared by both sides
    have side : ∀ (f : ℝ × E → F) (c d : ℝ), c < d → ContDiffOn ℝ ∞ f (Icc c d ×ˢ W) →
        (∀ t ∈ Icc c d, ∀ x ∈ W, (t, f (t, x)) ∈ O ∧
          HasDerivWithinAt (fun r => f (r, x)) (V (t, f (t, x))) (Icc c d) t) →
        (∀ t ∈ Icc c d, ∀ x ∈ W,
          fderivWithin ℝ f (Icc c d ×ˢ W) (t, x) =
            (ContinuousLinearMap.fst ℝ ℝ E).smulRight (V (t, f (t, x))) +
              ((fderivWithin ℝ f (Icc c d ×ˢ W) (t, x)).comp
                (ContinuousLinearMap.inr ℝ ℝ E)).comp (ContinuousLinearMap.snd ℝ ℝ E)) ∧
        (∀ t ∈ Icc c d, ∀ x ∈ W, HasFDerivAt (fun x' => f (t, x'))
          ((fderivWithin ℝ f (Icc c d ×ˢ W) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x) ∧
        (∀ t ∈ Icc c d, ∀ x ∈ W, HasDerivWithinAt
          (fun r => (fderivWithin ℝ f (Icc c d ×ˢ W) (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
          ((DV (t, f (t, x))).comp ((fderivWithin ℝ f (Icc c d ×ˢ W) (t, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ E))) (Icc c d) t) ∧
        ContDiffOn ℝ ∞ (fun z => (fderivWithin ℝ f (Icc c d ×ˢ W) z).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) (Icc c d ×ˢ W) := by
      intro f c d hcd hf hfo
      set S := Icc c d ×ˢ W with hSdef
      have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hcd).prod hW.uniqueDiffOn
      have hdiff : ∀ z ∈ S, HasFDerivWithinAt f (fderivWithin ℝ f S z) S z := fun z hz =>
        ((hf z hz).differentiableWithinAt (by exact_mod_cast le_top)).hasFDerivWithinAt
      have htime : ∀ t ∈ Icc c d, ∀ x ∈ W,
          fderivWithin ℝ f S (t, x) (1, 0) = V (t, f (t, x)) := by
        intro t ht x hx
        have h1 : HasDerivWithinAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : E)) (Icc c d) t :=
          (hasDerivWithinAt_id t _).prod (hasDerivWithinAt_const t _ x)
        have h2 := (hdiff (t, x) ⟨ht, hx⟩).comp_hasDerivWithinAt t h1
          (show MapsTo (fun r : ℝ => (r, x)) (Icc c d) S from fun r hr => ⟨hr, hx⟩)
        exact (uniqueDiffOn_Icc hcd t ht).eq_deriv _ h2 (hfo t ht x hx).2
      have hspace : ∀ t ∈ Icc c d, ∀ x ∈ W, HasFDerivAt (fun x' => f (t, x'))
          ((fderivWithin ℝ f S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
        intro t ht x hx
        have h1 : HasFDerivWithinAt (fun x' : E => (t, x')) (ContinuousLinearMap.inr ℝ ℝ E) W x :=
          (hasFDerivAt_prod_mk_right t x).hasFDerivWithinAt
        have h2 := (hdiff (t, x) ⟨ht, hx⟩).comp x h1 (fun y hy => ⟨ht, hy⟩)
        exact h2.hasFDerivAt (hW.mem_nhds hx)
      have hDf : ContDiffOn ℝ ∞ (fun z => (fderivWithin ℝ f S z).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) S :=
        (hf.fderivWithin (m := ∞) hSu (by simp)).clm_comp contDiffOn_const
      refine ⟨?_, hspace, ?_, hDf⟩
      · intro t ht x hx
        apply ContinuousLinearMap.ext
        intro v
        have hv : v = v.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v.2) := by
          ext <;> simp
        conv_lhs => rw [hv, map_add, map_smul, htime t ht x hx]
        rfl
      · intro t ht x hx
        set G : ℝ → E →L[ℝ] F := fun r =>
          (fderivWithin ℝ f S (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) with hG
        have hGs : ContDiffOn ℝ ∞ G (Icc c d) :=
          hDf.comp (contDiff_id.prod contDiff_const).contDiffOn (fun r hr => ⟨hr, hx⟩)
        set e : ℝ → E →L[ℝ] F := fun r => (DV (r, f (r, x))).comp (G r) with he
        have hec : ContinuousOn e (Icc c d) := by
          have h1 : ContinuousOn (fun r : ℝ => (r, f (r, x))) (Icc c d) :=
            continuousOn_id.prod (hf.continuousOn.comp
              (continuous_id.prod_mk continuous_const).continuousOn (fun r hr => ⟨hr, hx⟩))
          have h2 : ContinuousOn (fderiv ℝ V) O :=
            hV.continuousOn_fderiv_of_isOpen hO (by exact_mod_cast le_top)
          exact ((h2.comp h1 (fun r hr => (hfo r hr x hx).1)).clm_comp
            continuousOn_const).clm_comp hGs.continuousOn
        have hdc : ContinuousOn (derivWithin G (Icc c d)) (Icc c d) :=
          hGs.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) (by exact_mod_cast le_top)
        have hint : EqOn (derivWithin G (Icc c d)) e (Ioo c d) := by
          intro r hr
          have hS : S ∈ 𝓝 (r, x) := prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) (hW.mem_nhds hx)
          have hfat : ContDiffAt ℝ ∞ f (r, x) := hf.contDiffAt hS
          set f1 := fderiv ℝ f with hf1
          set D2 := fderiv ℝ f1 (r, x) with hD2
          have hD : HasFDerivAt f1 D2 (r, x) :=
            ((hfat.fderiv_right (m := ∞) (by simp)).differentiableAt
              (by exact_mod_cast le_top)).hasFDerivAt
          have hop : IsOpen (Ioo c d ×ˢ W) := isOpen_Ioo.prod hW
          have hsub : Ioo c d ×ˢ W ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
          have hev : ∀ᶠ y in 𝓝 (r, x), HasFDerivAt f (f1 y) y := by
            filter_upwards [hop.mem_nhds ⟨hr, hx⟩] with y hy
            have hSy : S ∈ 𝓝 y := mem_of_superset (hop.mem_nhds hy) hsub
            exact ((hf.contDiffAt hSy).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
          have htimeev : (fun y => f1 y (1, 0)) =ᶠ[𝓝 (r, x)] fun y => V (y.1, f y) := by
            filter_upwards [hop.mem_nhds ⟨hr, hx⟩] with y hy
            have hSy : S ∈ 𝓝 y := mem_of_superset (hop.mem_nhds hy) hsub
            rw [hf1, ← fderivWithin_of_mem_nhds hSy]
            exact htime y.1 (Ioo_subset_Icc_self hy.1) y.2 hy.2
          have h1 : HasFDerivAt (fun y => f1 y (1, 0))
              ((ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))).comp D2) (r, x) :=
            (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))).hasFDerivAt.comp (r, x) hD
          have hVd : HasFDerivAt V (fderiv ℝ V (r, f (r, x))) (r, f (r, x)) := by
            have h := (hfo r (Ioo_subset_Icc_self hr) x hx).1
            exact ((hV.contDiffAt (hO.mem_nhds h)).differentiableAt
              (by exact_mod_cast le_top)).hasFDerivAt
          have hfd : HasFDerivAt f (f1 (r, x)) (r, x) := hev.self_of_nhds
          have h2 : HasFDerivAt (fun y => V (y.1, f y))
              ((fderiv ℝ V (r, f (r, x))).comp
                ((ContinuousLinearMap.fst ℝ ℝ E).prod (f1 (r, x)))) (r, x) :=
            HasFDerivAt.comp (f := fun y : ℝ × E => (y.1, f y)) (r, x) hVd
              (hasFDerivAt_fst.prod hfd)
          have heq := (h1.congr_of_eventuallyEq htimeev.symm).unique h2
          have hGd : HasDerivAt (fun q => (f1 (q, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
              ((D2 (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) r := by
            have h7 : HasDerivAt (fun q : ℝ => (q, x)) ((1 : ℝ), (0 : E)) r :=
              (hasDerivAt_id r).prod (hasDerivAt_const r x)
            have h8 : HasDerivAt (fun q : ℝ => f1 (q, x)) (D2 (1, 0)) r :=
              hD.comp_hasDerivAt r h7
            have h9 := h8.clm_comp (hasDerivAt_const r (ContinuousLinearMap.inr ℝ ℝ E))
            simpa only [ContinuousLinearMap.comp_zero, add_zero] using h9
          have hGeq : G =ᶠ[𝓝 r] fun q => (f1 (q, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
            filter_upwards [Ioo_mem_nhds hr.1 hr.2] with q hq
            have hSq : S ∈ 𝓝 (q, x) := prod_mem_nhds (Icc_mem_nhds hq.1 hq.2) (hW.mem_nhds hx)
            simp only [hG, hf1, fderivWithin_of_mem_nhds hSq]
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2),
            (hGd.congr_of_eventuallyEq hGeq).deriv]
          apply ContinuousLinearMap.ext
          intro ξ
          have hsymm : D2 (1, 0) (0, ξ) = D2 (0, ξ) (1, 0) :=
            second_derivative_symmetric_of_eventually hev hD _ _
          have h := DFunLike.congr_fun heq ((0 : ℝ), ξ)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst'] at h
          change D2 (1, 0) (0, ξ) = DV (r, f (r, x)) (G r ξ)
          rw [hsymm, h]
          have hGr : G r ξ = f1 (r, x) (0, ξ) := by
            simp only [hG, hf1, fderivWithin_of_mem_nhds hS,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
          rw [hGr]
          rfl
        have hall : EqOn (derivWithin G (Icc c d)) e (Icc c d) :=
          hint.of_subset_closure hdc hec Ioo_subset_Icc_self (by rw [closure_Ioo (ne_of_lt hcd)])
        have h := ((hGs t ht).differentiableWithinAt (by exact_mod_cast le_top)).hasDerivWithinAt
        rw [hall ht] at h
        exact h
    obtain ⟨hf1, hf2, hf3, hf4⟩ := side f a s has hf hfo
    obtain ⟨hg1, hg2, hg3, hg4⟩ := side g s b hsb hg hgo
    have hDfg : ∀ x ∈ W, Df (s, x) = Dg (s, x) := by
      intro x hx
      have h1 := hf2 s (right_mem_Icc.mpr (le_of_lt has)) x hx
      have h2 := hg2 s (left_mem_Icc.mpr (le_of_lt hsb)) x hx
      have h3 : (fun x' => f (s, x')) =ᶠ[𝓝 x] fun x' => g (s, x') := by
        filter_upwards [hW.mem_nhds hx] with y hy
        exact hfg y hy
      exact h1.unique (h2.congr_of_eventuallyEq h3)
    -- the augmented equation
    set O' : Set (ℝ × (F × (E →L[ℝ] F))) := (fun p => (p.1, p.2.1)) ⁻¹' O with hO'def
    set V' : ℝ × (F × (E →L[ℝ] F)) → F × (E →L[ℝ] F) := fun p =>
      (V (p.1, p.2.1), (DV (p.1, p.2.1)).comp p.2.2) with hV'def
    have hpr : ContDiff ℝ ∞ (fun p : ℝ × (F × (E →L[ℝ] F)) => (p.1, p.2.1)) :=
      contDiff_fst.prod (contDiff_fst.comp contDiff_snd)
    have hO' : IsOpen O' := hO.preimage hpr.continuous
    have hV' : ContDiffOn ℝ ∞ V' O' := by
      have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (F × (E →L[ℝ] F)) => V (p.1, p.2.1)) O' :=
        hV.comp hpr.contDiffOn (fun p hp => hp)
      have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × (F × (E →L[ℝ] F)) => DV (p.1, p.2.1)) O' := by
        have h3 : ContDiffOn ℝ ∞ (fderiv ℝ V) O := hV.fderiv_of_isOpen hO (by simp)
        exact (h3.comp hpr.contDiffOn (fun p hp => hp)).clm_comp contDiffOn_const
      exact h1.prod (h2.clm_comp (contDiff_snd.comp contDiff_snd).contDiffOn)
    have key := ih (E := E) (F := F × (E →L[ℝ] F)) V' O' hO' hV' a s b has hsb W hW
      (fun z => (f z, Df z)) (fun z => (g z, Dg z)) (hf.prod hf4) (hg.prod hg4)
      (fun t ht x hx => ⟨(hfo t ht x hx).1, (hfo t ht x hx).2.prod (hf3 t ht x hx)⟩)
      (fun t ht x hx => ⟨(hgo t ht x hx).1, (hgo t ht x hx).2.prod (hg3 t ht x hx)⟩)
      (fun x hx => Prod.ext (hfg x hx) (hDfg x hx))
    set h : ℝ × E → F := fun z => if z.1 ≤ s then f z else g z with hh
    set D : ℝ × E → E →L[ℝ] F := fun z => if z.1 ≤ s then Df z else Dg z with hD
    have hh' : (fun z : ℝ × E => if z.1 ≤ s then (f z, Df z) else (g z, Dg z)) =
        fun z => (h z, D z) := by
      funext z
      simp only [hh, hD]
      split <;> rfl
    rw [hh'] at key
    have hhn : ContDiffOn ℝ n h (Ioo a b ×ˢ W) := contDiff_fst.comp_contDiffOn key
    have hDn : ContDiffOn ℝ n D (Ioo a b ×ˢ W) := contDiff_snd.comp_contDiffOn key
    set L : ℝ × E → ℝ × E →L[ℝ] F := fun z =>
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight (V (z.1, h z)) +
        (D z).comp (ContinuousLinearMap.snd ℝ ℝ E) with hL
    have hder : ∀ z ∈ Ioo a b ×ˢ W, HasFDerivAt h (L z) z := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      rcases lt_trichotomy t s with hts | hts | hts
      · have htI : t ∈ Icc a s := ⟨le_of_lt ht.1, le_of_lt hts⟩
        have hS : S ∈ 𝓝 (t, x) := prod_mem_nhds (Icc_mem_nhds ht.1 hts) (hW.mem_nhds hx)
        have h1 : HasFDerivAt f (fderivWithin ℝ f S (t, x)) (t, x) :=
          (((hf (t, x) ⟨htI, hx⟩).differentiableWithinAt
            (by exact_mod_cast le_top)).hasFDerivWithinAt).hasFDerivAt hS
        have e1 : L (t, x) = fderivWithin ℝ f S (t, x) := by
          rw [hf1 t htI x hx]
          simp only [hL, hh, hD, hDf, if_pos (le_of_lt hts)]
          rfl
        rw [e1]
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hts] with w hw
        exact if_pos (le_of_lt hw)
      · subst hts
        have htI : t ∈ Icc a t := right_mem_Icc.mpr (le_of_lt has)
        have htI' : t ∈ Icc t b := left_mem_Icc.mpr (le_of_lt hsb)
        have hhz : h (t, x) = f (t, x) := if_pos (le_refl t)
        have hDz : D (t, x) = Df (t, x) := if_pos (le_refl t)
        have h1 : HasFDerivWithinAt h (L (t, x)) (Iic t ×ˢ univ) (t, x) := by
          have hmem : S ∈ 𝓝[Iic t ×ˢ univ] (t, x) := by
            refine mem_nhdsWithin.mpr ⟨Ioi a ×ˢ W, isOpen_Ioi.prod hW, ⟨ht.1, hx⟩, ?_⟩
            rintro w ⟨⟨hw1, hw2⟩, hw3, _⟩
            exact ⟨⟨le_of_lt hw1, hw3⟩, hw2⟩
          have e1 : L (t, x) = fderivWithin ℝ f S (t, x) := by
            rw [hf1 t htI x hx]
            simp only [hL, hhz, hDz, hDf]
            rfl
          rw [e1]
          have h2 : HasFDerivWithinAt f (fderivWithin ℝ f S (t, x)) S (t, x) :=
            ((hf (t, x) ⟨htI, hx⟩).differentiableWithinAt
              (by exact_mod_cast le_top)).hasFDerivWithinAt
          refine (h2.mono_of_mem_nhdsWithin hmem).congr (fun w hw => ?_) hhz
          exact if_pos hw.1
        have h2 : HasFDerivWithinAt h (L (t, x)) (Ici t ×ˢ W) (t, x) := by
          have hmem : T ∈ 𝓝[Ici t ×ˢ W] (t, x) := by
            refine mem_nhdsWithin.mpr ⟨Iio b ×ˢ univ, isOpen_Iio.prod isOpen_univ,
              ⟨ht.2, mem_univ _⟩, ?_⟩
            rintro w ⟨⟨hw1, _⟩, hw3, hw4⟩
            exact ⟨⟨hw3, le_of_lt hw1⟩, hw4⟩
          have e : ∀ w ∈ Ici t ×ˢ W, h w = g w := by
            intro w hw
            simp only [hh]
            split
            · rename_i hle
              have hws : w.1 = t := le_antisymm hle hw.1
              have : w = (t, w.2) := by rw [← hws]
              rw [this]
              exact hfg _ hw.2
            · rfl
          have e1 : L (t, x) = fderivWithin ℝ g T (t, x) := by
            rw [hg1 t htI' x hx]
            simp only [hL, hhz, hDz, hDfg x hx, hDg, hfg x hx]
            rfl
          rw [e1]
          have h2 : HasFDerivWithinAt g (fderivWithin ℝ g T (t, x)) T (t, x) :=
            ((hg (t, x) ⟨htI', hx⟩).differentiableWithinAt
              (by exact_mod_cast le_top)).hasFDerivWithinAt
          exact (h2.mono_of_mem_nhdsWithin hmem).congr e (e (t, x) ⟨le_refl t, hx⟩)
        refine (h1.union h2).hasFDerivAt (mem_of_superset ((hW.preimage continuous_snd).mem_nhds
          hx) fun w hw => ?_)
        rcases le_total w.1 t with hw1 | hw1
        · exact Or.inl ⟨hw1, mem_univ _⟩
        · exact Or.inr ⟨hw1, hw⟩
      · have htI : t ∈ Icc s b := ⟨le_of_lt hts, le_of_lt ht.2⟩
        have hT : T ∈ 𝓝 (t, x) := prod_mem_nhds (Icc_mem_nhds hts ht.2) (hW.mem_nhds hx)
        have h1 : HasFDerivAt g (fderivWithin ℝ g T (t, x)) (t, x) :=
          (((hg (t, x) ⟨htI, hx⟩).differentiableWithinAt
            (by exact_mod_cast le_top)).hasFDerivWithinAt).hasFDerivAt hT
        have e1 : L (t, x) = fderivWithin ℝ g T (t, x) := by
          rw [hg1 t htI x hx]
          simp only [hL, hh, hD, hDg, if_neg (not_le.mpr hts)]
          rfl
        rw [e1]
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hts] with w hw
        exact if_neg (not_le.mpr hw)
    have hopen : IsOpen (Ioo a b ×ˢ W) := isOpen_Ioo.prod hW
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun z hz => (hder z hz).differentiableAt.differentiableWithinAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have hLn : ContDiffOn ℝ n L (Ioo a b ×ˢ W) := by
      have h1 : ContDiffOn ℝ n (fun z : ℝ × E => V (z.1, h z)) (Ioo a b ×ˢ W) := by
        refine (hV.of_le (by exact_mod_cast le_top)).comp (contDiffOn_fst.prod hhn) ?_
        rintro ⟨t, x⟩ ⟨ht, hx⟩
        simp only [hh, mem_preimage]
        split
        · rename_i hle
          exact (hfo t ⟨le_of_lt ht.1, hle⟩ x hx).1
        · rename_i hle
          exact (hgo t ⟨le_of_lt (not_le.mp hle), le_of_lt ht.2⟩ x hx).1
      exact (contDiffOn_const.smulRight h1).add (hDn.clm_comp contDiffOn_const)
    exact hLn.congr fun z hz => (hder z hz).fderiv

/-- Two smooth solutions of a smooth equation which agree at the common initial time glue to a
smooth function. -/
theorem glue_contDiffOn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : ℝ × F → F) (O : Set (ℝ × F)) (hO : IsOpen O) (hV : ContDiffOn ℝ ∞ V O)
    (a s b : ℝ) (has : a < s) (hsb : s < b) (W : Set E) (hW : IsOpen W) (f g : ℝ × E → F)
    (hf : ContDiffOn ℝ ∞ f (Icc a s ×ˢ W)) (hg : ContDiffOn ℝ ∞ g (Icc s b ×ˢ W))
    (hfo : ∀ t ∈ Icc a s, ∀ x ∈ W, (t, f (t, x)) ∈ O ∧
      HasDerivWithinAt (fun r => f (r, x)) (V (t, f (t, x))) (Icc a s) t)
    (hgo : ∀ t ∈ Icc s b, ∀ x ∈ W, (t, g (t, x)) ∈ O ∧
      HasDerivWithinAt (fun r => g (r, x)) (V (t, g (t, x))) (Icc s b) t)
    (hfg : ∀ x ∈ W, f (s, x) = g (s, x)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => if z.1 ≤ s then f z else g z) (Ioo a b ×ˢ W) :=
  contDiffOn_infty.2 fun n => glue_contDiffOn_nat n V O hO hV a s b has hsb W hW f g hf hg
    hfo hgo hfg

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

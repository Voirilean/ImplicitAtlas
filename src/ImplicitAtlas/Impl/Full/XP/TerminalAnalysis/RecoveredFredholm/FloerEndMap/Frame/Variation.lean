import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.Basic

/-! The spatial derivative of a Hamiltonian flow germ along one trajectory solves a linear
equation in every chart, so its vanishing on a vector does not depend on the time. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open scoped ContDiff Manifold Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  (σ : SymplecticStructure I M) (H : ℝ → M → ℝ)

/-- A solution of the Hamiltonian equation read in a chart. -/
theorem chart_hasDerivAt (hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s)) (p : M) {c : ℝ → M} {s : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c s)
    (hode : mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ) = hamiltonianField σ (H s) (c s))
    (hs : c s ∈ (extChartAt I p).source) :
    HasDerivAt (extChartAt I p ∘ c) (fieldCoord σ H p s (extChartAt I p (c s))) s := by
  have hed : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (c s) := mdifferentiableAt_chart p hs
  have hcomp := mfderiv_comp s hed hc
  have hdiff : DifferentiableAt ℝ (extChartAt I p ∘ c) s :=
    (MDifferentiableAt.comp s hed hc).differentiableAt
  have h2 := hdiff.hasDerivAt
  have h3 : deriv (extChartAt I p ∘ c) s = fieldCoord σ H p s (extChartAt I p (c s)) := by
    rw [fieldCoord_eq σ H p hHs s hs, ← fderiv_deriv, ← mfderiv_eq_fderiv, hcomp]
    exact congrArg (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (c s)) hode
  rw [h3] at h2
  exact h2

/-- Conversely a solution in a chart is a solution on the manifold. -/
theorem mfderiv_of_chart (hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s)) (p : M) {c : ℝ → M} {s : ℝ}
    (hcont : ContinuousAt c s) (hs : c s ∈ (extChartAt I p).source)
    (hd : HasDerivAt (extChartAt I p ∘ c) (fieldCoord σ H p s (extChartAt I p (c s))) s) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I c s ∧
      mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ) = hamiltonianField σ (H s) (c s) := by
  set e := extChartAt I p with he
  have hz : e (c s) ∈ e.target := e.map_source hs
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e (c s)) :=
    (contMDiffAt_chart_symm p hz).mdifferentiableAt (by exact_mod_cast le_top)
  have hk : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ c) s :=
    hd.differentiableAt.mdifferentiableAt
  have heq : c =ᶠ[𝓝 s] e.symm ∘ (e ∘ c) := by
    filter_upwards [hcont.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) p).mem_nhds hs)]
      with r hr
    exact (e.left_inv hr).symm
  have hsymm' : MDifferentiableAt 𝓘(ℝ, E) I e.symm ((e ∘ c) s) := hsymm
  have hcomp := mfderiv_comp s hsymm' hk
  refine ⟨(hsymm'.comp s hk).congr_of_eventuallyEq heq, ?_⟩
  rw [heq.mfderiv_eq, hcomp]
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ c) s (1 : ℝ) =
      fieldCoord σ H p s (e (c s)) := by
    rw [mfderiv_eq_fderiv]
    exact hd.deriv
  change mfderiv 𝓘(ℝ, E) I e.symm ((e ∘ c) s)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ c) s (1 : ℝ)) = _
  rw [h1, fieldCoord_eq σ H p hHs s hs]
  have h2 := dsymm_dchart (I := I) p hz (hamiltonianField σ (H s) (c s))
  have h3 : ∀ a : M, a = c s →
      (mfderiv 𝓘(ℝ, E) I e.symm (e (c s))
        (mfderiv I 𝓘(ℝ, E) e a (hamiltonianField σ (H s) (c s))) : E) =
      mfderiv 𝓘(ℝ, E) I e.symm (e (c s))
        (mfderiv I 𝓘(ℝ, E) e (c s) (hamiltonianField σ (H s) (c s))) := by
    rintro a rfl
    rfl
  exact (h3 _ (e.left_inv hs)).symm.trans h2

/-- Vanishing of the spatial derivative of the flow germ on a vector spreads over the whole
interval of definition. -/
theorem variation (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H))
    (Φ : ℝ → M → M) (R : Set (ℝ × M)) (hR : IsOpen R)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) R) (x0 : M) (a b : ℝ)
    (halong : ∀ s ∈ Ioo a b, (s, x0) ∈ R)
    (hode : ∀ s x, (s, x) ∈ R → MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r => Φ r x) s ∧
      mfderiv 𝓘(ℝ, ℝ) I (fun r => Φ r x) s (1 : ℝ) = hamiltonianField σ (H s) (Φ s x))
    (v : E) (s1 : ℝ) (hs1 : s1 ∈ Ioo a b)
    (h1 : fderiv ℝ (fun y => extChartAt I (Φ s1 x0) (Φ s1 ((extChartAt I x0).symm y)))
      (extChartAt I x0 x0) v = 0) :
    ∀ s2 ∈ Ioo a b, ∀ q, Φ s2 x0 ∈ (extChartAt I q).source →
      fderiv ℝ (fun y => extChartAt I q (Φ s2 ((extChartAt I x0).symm y)))
        (extChartAt I x0 x0) v = 0 := by
  set e0 := extChartAt I x0 with he0
  set y0 := e0 x0 with hy0
  have hy0t : y0 ∈ e0.target := mem_extChartAt_target x0
  have hψ0 : e0.symm y0 = x0 := e0.left_inv (mem_extChartAt_source x0)
  have hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    hH.comp ((contMDiff_const (c := s)).prod_mk contMDiff_id)
  have hflow : ∀ a : ℝ × M, a ∈ R →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) a := fun a ha =>
    hsm.contMDiffAt (hR.mem_nhds ha)
  have hflowx : ∀ s : ℝ, ∀ x, (s, x) ∈ R → ContMDiffAt I I ∞ (Φ s) x := by
    intro s x hx
    exact ContMDiffAt.comp (f := fun x' => (s, x')) x (hflow _ hx)
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hU : ∀ p : M, IsOpen {a : ℝ × E | a.2 ∈ e0.target ∧ (a.1, e0.symm a.2) ∈ R ∧
      Φ a.1 (e0.symm a.2) ∈ (extChartAt I p).source} := by
    intro p
    have h1 : ContinuousOn (fun a : ℝ × E => (a.1, e0.symm a.2)) (univ ×ˢ e0.target) :=
      continuousOn_fst.prod ((continuousOn_extChartAt_symm x0).comp continuousOn_snd
        fun a ha => ha.2)
    have h2 := h1.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target x0)) hR
    have h3 : ContinuousOn (fun a : ℝ × E => Φ a.1 (e0.symm a.2))
        ((univ ×ˢ e0.target) ∩ (fun a : ℝ × E => (a.1, e0.symm a.2)) ⁻¹' R) :=
      ContinuousOn.comp (g := Function.uncurry Φ) (t := R) hsm.continuousOn
        (h1.mono inter_subset_left) fun a ha => ha.2
    have h4 := h3.isOpen_inter_preimage h2 (isOpen_extChartAt_source (I := I) p)
    have heq : {a : ℝ × E | a.2 ∈ e0.target ∧ (a.1, e0.symm a.2) ∈ R ∧
        Φ a.1 (e0.symm a.2) ∈ (extChartAt I p).source} =
        ((univ ×ˢ e0.target) ∩ (fun a : ℝ × E => (a.1, e0.symm a.2)) ⁻¹' R) ∩
          (fun a : ℝ × E => Φ a.1 (e0.symm a.2)) ⁻¹' (extChartAt I p).source := by
      ext a
      simp only [mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_preimage,
        and_assoc]
    rw [heq]
    exact h4
  have hg : ∀ p : M, ∀ a : ℝ × E, a.2 ∈ e0.target → (a.1, e0.symm a.2) ∈ R →
      Φ a.1 (e0.symm a.2) ∈ (extChartAt I p).source →
      ContDiffAt ℝ ∞ (fun b : ℝ × E => extChartAt I p (Φ b.1 (e0.symm b.2))) a := by
    intro p a ha1 ha2 ha3
    have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun b : ℝ × E => (b.1, e0.symm b.2)) a :=
      contMDiffAt_fst.prod_mk (ContMDiffAt.comp (f := Prod.snd) a
        (contMDiffAt_chart_symm x0 ha1) contMDiffAt_snd)
    have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
        (fun b : ℝ × E => Φ b.1 (e0.symm b.2)) a :=
      ContMDiffAt.comp (f := fun b : ℝ × E => (b.1, e0.symm b.2)) a (hflow _ ha2) hm
    have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (Φ a.1 (e0.symm a.2)) := by
      have h : Φ a.1 (e0.symm a.2) ∈ (chartAt F p).source := by
        rwa [extChartAt_source] at ha3
      exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).contMDiffAt
        ((chartAt F p).open_source.mem_nhds h)
    have hcomp := ContMDiffAt.comp (f := fun b : ℝ × E => Φ b.1 (e0.symm b.2)) a hc hf
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
    exact hcomp.contDiffAt
  set P : ℝ → Prop := fun s =>
    fderiv ℝ (fun y => extChartAt I (Φ s x0) (Φ s (e0.symm y))) y0 v = 0 with hP
  have hslice : ∀ p : M, ∀ s : ℝ, (s, x0) ∈ R → Φ s x0 ∈ (extChartAt I p).source →
      DifferentiableAt ℝ (fun y => extChartAt I p (Φ s (e0.symm y))) y0 := by
    intro p s hsR hs
    have h := hg p (s, y0) hy0t (by rw [hψ0]; exact hsR) (by rw [hψ0]; exact hs)
    exact (ContDiffAt.comp (f := fun y : E => (s, y)) y0 h
      (contDiffAt_const.prod contDiffAt_id)).differentiableAt (by exact_mod_cast le_top)
  have hchange : ∀ p q : M, ∀ s : ℝ, (s, x0) ∈ R → Φ s x0 ∈ (extChartAt I p).source →
      Φ s x0 ∈ (extChartAt I q).source →
      fderiv ℝ (fun y => extChartAt I p (Φ s (e0.symm y))) y0 v = 0 →
      fderiv ℝ (fun y => extChartAt I q (Φ s (e0.symm y))) y0 v = 0 := by
    intro p q s hsR hp hq h0
    set fp := fun y => extChartAt I p (Φ s (e0.symm y)) with hfp
    set τ := fun z => extChartAt I q ((extChartAt I p).symm z) with hτ
    have hfp0 : fp y0 = extChartAt I p (Φ s x0) := by simp only [hfp, hψ0]
    have hτd : DifferentiableAt ℝ τ (fp y0) := by
      have hz : extChartAt I p (Φ s x0) ∈ (extChartAt I p).target :=
        (extChartAt I p).map_source hp
      have hl : (extChartAt I p).symm (extChartAt I p (Φ s x0)) = Φ s x0 :=
        (extChartAt I p).left_inv hp
      have h1 := contMDiffAt_chart_symm (I := I) (M := M) p hz
      have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I q)
          ((extChartAt I p).symm (extChartAt I p (Φ s x0))) := by
        rw [hl]
        have h : Φ s x0 ∈ (chartAt F q).source := by rwa [extChartAt_source] at hq
        exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := q)).contMDiffAt
          ((chartAt F q).open_source.mem_nhds h)
      rw [hfp0]
      exact (ContMDiffAt.comp (f := (extChartAt I p).symm) _ h2 h1).contDiffAt.differentiableAt
        (by exact_mod_cast le_top)
    have hcont : ContinuousAt (fun y => Φ s (e0.symm y)) y0 := by
      have h1 : ContinuousAt e0.symm y0 := (contMDiffAt_chart_symm x0 hy0t).continuousAt
      have h2 : ContinuousAt (Φ s) (e0.symm y0) := by
        rw [hψ0]; exact (hflowx s x0 hsR).continuousAt
      exact ContinuousAt.comp (f := e0.symm) h2 h1
    have heq : (fun y => extChartAt I q (Φ s (e0.symm y))) =ᶠ[𝓝 y0] τ ∘ fp := by
      have hmem : (extChartAt I p).source ∈ 𝓝 (Φ s (e0.symm y0)) := by
        rw [hψ0]; exact (isOpen_extChartAt_source p).mem_nhds hp
      filter_upwards [hcont.preimage_mem_nhds hmem] with y hy
      simp only [Function.comp_apply, hτ, hfp, (extChartAt I p).left_inv hy]
    rw [heq.fderiv_eq, fderiv_comp y0 hτd (hslice p s hsR hp), ContinuousLinearMap.comp_apply]
    change fderiv ℝ τ (fp y0) (fderiv ℝ fp y0 v) = 0
    rw [h0, map_zero]
  have hloc : ∀ s0 ∈ Ioo a b, ∀ᶠ s in 𝓝 s0, P s = P s0 := by
    intro s0 hs0ab
    set p := Φ s0 x0 with hp
    set g := fun b : ℝ × E => extChartAt I p (Φ b.1 (e0.symm b.2)) with hgdef
    set U := {a : ℝ × E | a.2 ∈ e0.target ∧ (a.1, e0.symm a.2) ∈ R ∧
      Φ a.1 (e0.symm a.2) ∈ (extChartAt I p).source} ∩ (Ioo a b ×ˢ univ) with hUdef
    have hUo : IsOpen U := (hU p).inter (isOpen_Ioo.prod isOpen_univ)
    have h0U : (s0, y0) ∈ U :=
      ⟨⟨hy0t, by rw [hψ0]; exact halong s0 hs0ab, by rw [hψ0]; exact mem_extChartAt_source p⟩,
        hs0ab, mem_univ _⟩
    have hgU : ∀ a ∈ U, ContDiffAt ℝ ∞ g a := fun a ha => hg p a ha.1.1 ha.1.2.1 ha.1.2.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo _ h0U
    have hmem : ∀ s ∈ Metric.ball s0 δ, (s, y0) ∈ U := by
      intro s hs
      apply hball
      rw [← ball_prod_same]
      exact ⟨hs, Metric.mem_ball_self hδ⟩
    have hode' : ∀ a ∈ U, fderiv ℝ g a (1, 0) = fieldCoord σ H p a.1 (g a) := by
      rintro ⟨s, y⟩ ha
      have ha2 : (s, e0.symm y) ∈ R := ha.1.2.1
      have ha3 : Φ s (e0.symm y) ∈ (extChartAt I p).source := ha.1.2.2
      have h1 : HasDerivAt (extChartAt I p ∘ fun r => Φ r (e0.symm y))
          (fieldCoord σ H p s (extChartAt I p (Φ s (e0.symm y)))) s :=
        chart_hasDerivAt σ H hHs p (hode s _ ha2).1 (hode s _ ha2).2 ha3
      have h5 : HasDerivAt (extChartAt I p ∘ fun r => Φ r (e0.symm y))
          (fderiv ℝ g (s, y) (1, 0)) s := by
        have h6 := ((hgU (s, y) ha).differentiableAt
          (by exact_mod_cast le_top)).hasFDerivAt
        have h7 : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : E)) s :=
          (hasDerivAt_id s).prod (hasDerivAt_const s y)
        exact h6.comp_hasDerivAt s h7
      exact h5.unique h1
    set W := fun s : ℝ => fderiv ℝ g (s, y0) (0, v) with hW
    set B := fun s : ℝ => fderiv ℝ (fieldCoord σ H p s) (g (s, y0)) with hB
    have htarget : ∀ a ∈ U, g a ∈ (extChartAt I p).target := fun a ha =>
      (extChartAt I p).map_source ha.1.2.2
    have hW' : ∀ s ∈ Metric.ball s0 δ, HasDerivAt W (B s (W s)) s := by
      intro s hs
      have ha := hmem s hs
      have hga := hgU _ ha
      have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (s, y0)) (s, y0) :=
        ((hga.fderiv_right (m := ∞) (by simp)).differentiableAt
          (by exact_mod_cast le_top)).hasFDerivAt
      set D2 := fderiv ℝ (fderiv ℝ g) (s, y0) with hD2
      have hev : ∀ᶠ b in 𝓝 (s, y0), HasFDerivAt g (fderiv ℝ g b) b := by
        filter_upwards [hUo.mem_nhds ha] with b hb
        exact ((hgU b hb).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
      have hsymm : D2 (1, 0) (0, v) = D2 (0, v) (1, 0) :=
        second_derivative_symmetric_of_eventually hev hD _ _
      have h1 : HasDerivAt W (D2 (1, 0) (0, v)) s := by
        have h7 : HasDerivAt (fun r : ℝ => (r, y0)) ((1 : ℝ), (0 : E)) s :=
          (hasDerivAt_id s).prod (hasDerivAt_const s y0)
        have h8 : HasDerivAt (fun r : ℝ => fderiv ℝ g (r, y0)) (D2 (1, 0)) s :=
          hD.comp_hasDerivAt s h7
        have h9 := h8.clm_apply (hasDerivAt_const s ((0 : ℝ), v))
        simpa only [map_zero, add_zero] using h9
      have hL : HasFDerivAt (fun b : ℝ × E => fieldCoord σ H p b.1 b.2)
          (fderiv ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (s, g (s, y0)))
          (s, g (s, y0)) :=
        ((contDiffAt_fieldCoord σ H p hH s (htarget _ ha)).differentiableAt
          (by exact_mod_cast le_top)).hasFDerivAt
      set L := fderiv ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (s, g (s, y0)) with hLdef
      have hBL : B s = L.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
        have h := hL.comp (g (s, y0)) (hasFDerivAt_prod_mk_right s (g (s, y0)))
        exact h.fderiv
      have hK : HasFDerivAt (fun b : ℝ × E => fieldCoord σ H p b.1 (g b))
          (L.comp ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (s, y0)))) (s, y0) := by
        have hinner : HasFDerivAt (fun b : ℝ × E => (b.1, g b))
            ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (s, y0))) (s, y0) :=
          hasFDerivAt_fst.prod (hga.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
        exact HasFDerivAt.comp (f := fun b : ℝ × E => (b.1, g b)) (s, y0) hL hinner
      have hK' : HasFDerivAt (fun b : ℝ × E => fderiv ℝ g b (1, 0))
          (L.comp ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (s, y0)))) (s, y0) := by
        refine hK.congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds ha] with b hb
        exact hode' b hb
      have hD' := hD.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (s, y0))
      have huniq := DFunLike.congr_fun (hD'.unique hK') ((0 : ℝ), v)
      simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst'] at huniq
      have hfin : D2 (1, 0) (0, v) = B s (W s) := by
        rw [hsymm, huniq, hBL]
        rfl
      rw [← hfin]
      exact h1
    have hWslice : ∀ s ∈ Metric.ball s0 δ, (P s ↔ W s = 0) := by
      intro s hs
      have ha := hmem s hs
      have hsR : (s, x0) ∈ R := by
        have h := ha.1.2.1
        rwa [hψ0] at h
      have hsp : Φ s x0 ∈ (extChartAt I p).source := by
        have h := ha.1.2.2
        change Φ s (e0.symm y0) ∈ (extChartAt I p).source at h
        rwa [hψ0] at h
      have hW2 : W s = fderiv ℝ (fun y => extChartAt I p (Φ s (e0.symm y))) y0 v := by
        have h1 := ((hgU _ ha).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
        have h2 := h1.comp y0 (hasFDerivAt_prod_mk_right s y0)
        have h3 : fderiv ℝ (fun y => extChartAt I p (Φ s (e0.symm y))) y0 =
            (fderiv ℝ g (s, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E) := h2.fderiv
        rw [h3]
        rfl
      rw [hW2]
      constructor
      · exact hchange _ p s hsR (mem_extChartAt_source _) hsp
      · exact hchange p _ s hsR hsp (mem_extChartAt_source _)
    have hsub : Icc (s0 - δ / 2) (s0 + δ / 2) ⊆ Metric.ball s0 δ := by
      intro s hs
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hBcont : ContinuousOn B (Icc (s0 - δ / 2) (s0 + δ / 2)) := by
      intro s hs
      have ha := hmem s (hsub hs)
      have hgs : ContDiffAt ℝ ∞ (fun r : ℝ => g (r, y0)) s :=
        ContDiffAt.comp (f := fun r : ℝ => (r, y0)) s (hgU _ ha)
          (contDiffAt_id.prod contDiffAt_const)
      have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (r : ℝ) (z : E) => fieldCoord σ H p r z)
          (s, g (s, y0)) := contDiffAt_fieldCoord σ H p hH s (htarget _ ha)
      have h : ContDiffAt ℝ ∞ B s := ContDiffAt.fderiv (n := ∞) hf hgs (by simp)
      exact h.continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hBcont
    have hzero : ∀ s1 ∈ Ioo (s0 - δ / 2) (s0 + δ / 2), W s1 = 0 →
        ∀ s ∈ Ioo (s0 - δ / 2) (s0 + δ / 2), W s = 0 := by
      intro s1 hs1 h1 s hs
      have hlip : ∀ r ∈ Ioo (s0 - δ / 2) (s0 + δ / 2),
          LipschitzOnWith C.toNNReal (fun w => B r w) univ := by
        intro r hr
        have hn : ‖B r‖₊ ≤ C.toNNReal := by
          have h := hC r (Ioo_subset_Icc_self hr)
          rw [← norm_toNNReal]
          exact Real.toNNReal_le_toNNReal h
        exact ((B r).lipschitz.weaken hn).lipschitzOnWith
      have hf : ∀ r ∈ Ioo (s0 - δ / 2) (s0 + δ / 2),
          HasDerivAt W ((fun w => B r w) (W r)) r ∧ W r ∈ (univ : Set E) := fun r hr =>
        ⟨hW' r (hsub (Ioo_subset_Icc_self hr)), mem_univ _⟩
      have hz : ∀ r ∈ Ioo (s0 - δ / 2) (s0 + δ / 2),
          HasDerivAt (fun _ : ℝ => (0 : E)) ((fun w => B r w) ((fun _ : ℝ => (0 : E)) r)) r ∧
            (fun _ : ℝ => (0 : E)) r ∈ (univ : Set E) := fun r _ => by
        refine ⟨?_, mem_univ _⟩
        simpa only [map_zero] using hasDerivAt_const r (0 : E)
      exact ODE_solution_unique_of_mem_Ioo (s := fun _ => (univ : Set E)) hlip hs1 hf hz h1 hs
    have hs0 : s0 ∈ Ioo (s0 - δ / 2) (s0 + δ / 2) := ⟨by linarith, by linarith⟩
    filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with s hs
    apply propext
    rw [hWslice s (hsub (Ioo_subset_Icc_self hs)), hWslice s0 (hsub (Ioo_subset_Icc_self hs0))]
    exact ⟨fun h => hzero s hs h s0 hs0, fun h => hzero s0 hs0 h s hs⟩
  intro s2 hs2 q hq
  haveI : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hconst : IsLocallyConstant (fun s : Ioo a b => P s.1) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    exact (continuous_subtype_val.tendsto s).eventually (hloc s.1 s.2)
  have hP2 : P s2 := by
    have h := hconst.apply_eq_of_preconnectedSpace ⟨s2, hs2⟩ ⟨s1, hs1⟩
    exact h ▸ h1
  exact hchange _ q s2 (halong s2 hs2) (mem_extChartAt_source _) hq hP2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

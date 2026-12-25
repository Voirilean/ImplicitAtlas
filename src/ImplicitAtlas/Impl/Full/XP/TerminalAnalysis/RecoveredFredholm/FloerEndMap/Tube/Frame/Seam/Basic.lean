import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Interval.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Path.Basic

/-! Pardon, arXiv:1309.2370, C.1.6 and C.4.1: an oriented frame along the lifted interval of a
loop is corrected near the seam and descends to a smooth periodic frame over the circle. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff Topology

theorem closeOrientedIntervalFrame : ∀ (T : FloerTarget) (γ : FloerTime → T.M) (n : ℕ)
    (A : OrientedLoopAtlas T γ n) (_ : OrientedIntervalFrame A),
    ∃ frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ t),
      letI := T.σ.manifold
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
        (fun z : ℝ × (Fin n → ℝ) =>
          (⟨γ (z.1 : FloerTime), frame (z.1 : FloerTime) z.2⟩ : TangentBundle T.I T.M)) := by
  intro T γ n A F
  letI := T.σ.manifold
  have per : Function.Periodic (fun s : ℝ => (s : FloerTime)) 1 := fun s =>
    AddCircle.coe_add_period 1 s
  have shift : ∀ (s : ℝ) (k : ℤ), ((s - k : ℝ) : FloerTime) = (s : FloerTime) := fun s k => by
    have h := per.sub_int_mul_eq (x := s) k
    rwa [mul_one] at h
  have one : ∀ t : ℝ, ((t - 1 : ℝ) : FloerTime) = (t : FloerTime) := fun t => by
    simpa using shift t 1
  have point : ∀ (s : ℝ) (k : ℤ) (w : T.E),
      (⟨γ ((s - k : ℝ) : FloerTime), w⟩ : TangentBundle T.I T.M) =
        ⟨γ (s : FloerTime), w⟩ := fun s k w => by
    rw [shift s k]
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → (Fin n → ℝ) ≃L[ℝ] T.E, F' = fun s => F.frame s := ⟨_, rfl⟩
  have Fsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
      (fun z : ℝ × (Fin n → ℝ) =>
        (⟨γ (z.1 : FloerTime), F' z.1 z.2⟩ : TangentBundle T.I T.M))
      (Ioo (-1) 2 ×ˢ univ) := by
    rw [hF']
    exact F.smooth
  have mdiff : ∀ (f : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ)) (z : ℝ × (Fin n → ℝ)),
      ContDiffAt ℝ ∞ f z → ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) ∞ f z := by
    intro f z h
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiffAt
  have Fshift : ∀ (k : ℤ) (z₀ : ℝ × (Fin n → ℝ)), z₀.1 - k ∈ Ioo (-1 : ℝ) 2 →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
        (fun z : ℝ × (Fin n → ℝ) =>
          (⟨γ (z.1 : FloerTime), F' (z.1 - k) z.2⟩ : TangentBundle T.I T.M)) z₀ := by
    intro k z₀ h
    have base := Fsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (z₀.1 - k, z₀.2) ∈ Ioo (-1 : ℝ) 2 ×ˢ univ from ⟨h, mem_univ _⟩))
    have mv : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => (z.1 - (k : ℝ), z.2)) z₀ :=
      (contDiffAt_fst.sub contDiffAt_const).prod contDiffAt_snd
    have comp := ContMDiffAt.comp z₀ base (mdiff _ z₀ mv)
    refine comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    exact (point z.1 k _).symm
  have Csm : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin n → ℝ) => (F' z.1).symm (F' (z.1 - 1) z.2)) (Ioo 0 2 ×ˢ univ) := by
    refine transition_smooth (fun s : ℝ => γ (s : FloerTime)) F' (fun s => F' (s - 1))
      isOpen_Ioo (Fsm.mono (prod_mono (Ioo_subset_Ioo (by norm_num) le_rfl) subset_rfl)) ?_
    rintro z ⟨hz, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h := Fshift 1 z (by
      rw [Int.cast_one]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    simpa only [Int.cast_one] using h
  obtain ⟨C, hC⟩ : ∃ C : ℝ → (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      C = fun t => (F' (t - 1)).trans (F' t).symm := ⟨_, rfl⟩
  have det1 : 0 < LinearMap.det (C 1).toLinearEquiv.toLinearMap := by
    obtain ⟨i, hi⟩ := A.cover ((1 : ℝ) : FloerTime)
    obtain ⟨c, hc⟩ : ∃ c : (Fin n → ℝ) ≃L[ℝ] T.E,
        c = (A.frame i ((1 : ℝ) : FloerTime) : (Fin n → ℝ) ≃L[ℝ] T.E) := ⟨_, rfl⟩
    have hc' : (A.frame i ((((1 : ℝ) - 1 : ℝ)) : FloerTime) : (Fin n → ℝ) ≃L[ℝ] T.E) = c := by
      rw [hc]
      obtain ⟨Ai, hAi⟩ : ∃ Ai : FloerTime → (Fin n → ℝ) ≃L[ℝ] T.E,
          Ai = fun u => A.frame i u := ⟨_, rfl⟩
      have h := congrArg Ai (one 1)
      rw [hAi] at h
      exact h
    have a : 0 < LinearMap.det ((F' 1).trans c.symm).toLinearEquiv.toLinearMap := by
      rw [hF', hc]
      exact F.positive i 1 ⟨by norm_num, by norm_num⟩ hi
    have b : 0 < LinearMap.det ((F' (1 - 1)).trans c.symm).toLinearEquiv.toLinearMap := by
      rw [hF', ← hc']
      exact F.positive i (1 - 1) ⟨by norm_num, by norm_num⟩ (by rw [one]; exact hi)
    have split : ((F' (1 - 1)).trans c.symm).toLinearEquiv.toLinearMap =
        ((F' 1).trans c.symm).toLinearEquiv.toLinearMap ∘ₗ (C 1).toLinearEquiv.toLinearMap := by
      rw [hC]
      refine LinearMap.ext fun v => ?_
      show c.symm (F' (1 - 1) v) = c.symm (F' 1 ((F' 1).symm (F' (1 - 1) v)))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [split, LinearMap.det_comp] at b
    exact pos_of_mul_pos_right b a.le
  obtain ⟨Q, Qsm, Q0, Q1, -⟩ := smoothPositivePath n (C 1) det1
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ,
      ψ = fun t => 1 + (t - 1) * Real.smoothTransition (4 * t - 5 / 2) := ⟨_, rfl⟩
  have ψsm : ContDiff ℝ ∞ ψ := by
    rw [hψ]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have ψlow : ∀ t : ℝ, t ≤ 5 / 8 → ψ t = 1 := fun t ht => by
    rw [hψ]
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have ψhigh : ∀ t : ℝ, 7 / 8 ≤ t → ψ t = t := fun t ht => by
    rw [hψ]
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have ψmem : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, ψ t ∈ Ioo (0 : ℝ) 2 := by
    intro t ht
    have s0 := Real.smoothTransition.nonneg (4 * t - 5 / 2)
    have s1 := Real.smoothTransition.le_one (4 * t - 5 / 2)
    have p := mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) s0
    have q := mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith [ht.2])
      (show (0 : ℝ) ≤ 1 - Real.smoothTransition (4 * t - 5 / 2) by linarith)
    rw [hψ]
    exact ⟨by dsimp only; nlinarith [ht.1], by dsimp only; nlinarith [ht.2]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      K = fun t => if t ≤ 9 / 16 then Q (4 * t - 1) else C (ψ t) := ⟨_, rfl⟩
  have Kleft : ∀ t : ℝ, t < 5 / 8 → K t = Q (4 * t - 1) := by
    intro t ht
    rw [hK]
    dsimp only
    by_cases h : t ≤ 9 / 16
    · rw [if_pos h]
    · rw [if_neg h, ψlow t ht.le, Q1 _ (by linarith [not_le.mp h])]
  have Kright : ∀ t : ℝ, 1 / 2 < t → K t = C (ψ t) := by
    intro t ht
    rw [hK]
    dsimp only
    by_cases h : t ≤ 9 / 16
    · rw [if_pos h, ψlow t (by linarith), Q1 _ (by linarith)]
    · rw [if_neg h]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → (Fin n → ℝ) ≃L[ℝ] T.E,
      G = fun s => (K (Int.fract s)).trans (F' (Int.fract s)) := ⟨_, rfl⟩
  have Gper : Function.Periodic G 1 := fun s => by
    rw [hG]
    simp only [Int.fract_add_one]
  refine ⟨fun t => Gper.lift t, fun z₀ => ?_⟩
  show ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
    (fun z : ℝ × (Fin n → ℝ) =>
      (⟨γ (z.1 : FloerTime), G z.1 z.2⟩ : TangentBundle T.I T.M)) z₀
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊z₀.1⌋ := ⟨_, rfl⟩
  have r0 : 0 ≤ z₀.1 - k := by
    rw [hk]
    exact sub_nonneg.mpr (Int.floor_le _)
  have r1 : z₀.1 - k < 1 := by
    rw [hk]
    linarith [Int.lt_floor_add_one z₀.1]
  have fr : ∀ s : ℝ, s - k ∈ Ico (0 : ℝ) 1 → Int.fract s = s - k := by
    intro s hs
    have h : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Int.fract, h]
  have cont1 : Continuous fun z : ℝ × (Fin n → ℝ) => z.1 - (k : ℝ) :=
    continuous_fst.sub continuous_const
  by_cases hr : z₀.1 - k < 1 / 8
  · have near : ∀ s : ℝ, s - k ∈ Ioo (-(1 / 8) : ℝ) (1 / 4) → G s = F' (s - k) := by
      intro s hs
      rw [hG]
      dsimp only
      by_cases h : 0 ≤ s - k
      · have hf := fr s ⟨h, by linarith [hs.2]⟩
        have hKr : K (s - k) = ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) := by
          rw [Kleft _ (by linarith [hs.2]), Q0 _ (by linarith [hs.2])]
        rw [hf, hKr]
        exact ContinuousLinearEquiv.ext (funext fun _ => rfl)
      · have h' : s - k < 0 := not_le.mp h
        have hf : Int.fract s = s - k + 1 := by
          have hfl : ⌊s⌋ = k - 1 := Int.floor_eq_iff.mpr
            ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
          rw [Int.fract, hfl]
          push_cast
          ring
        have hKr : K (s - k + 1) = C (s - k + 1) := by
          rw [Kright _ (by linarith [hs.1]), ψhigh _ (by linarith [hs.1])]
        have hb : s - k + 1 - 1 = s - k := by ring
        rw [hf, hKr, hC]
        dsimp only
        rw [hb]
        refine ContinuousLinearEquiv.ext (funext fun v => ?_)
        exact (F' (s - k + 1)).apply_symm_apply (F' (s - k) v)
    have base := Fshift k z₀ ⟨by linarith, by linarith⟩
    refine base.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage cont1).mem_nhds
      (show z₀ ∈ (fun z : ℝ × (Fin n → ℝ) => z.1 - (k : ℝ)) ⁻¹' Ioo (-(1 / 8)) (1 / 4) from
        ⟨show (-(1 / 8) : ℝ) < z₀.1 - k by linarith,
          show z₀.1 - k < (1 / 4 : ℝ) by linarith⟩)] with z hz
    rw [near z.1 hz]
  · have rpos : 1 / 8 ≤ z₀.1 - k := not_lt.mp hr
    have Ksm : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => K z.1 z.2) (z₀.1 - k, z₀.2) := by
      by_cases h : z₀.1 - k < 9 / 16
      · have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => Q (4 * z.1 - 1) z.2)
            (z₀.1 - k, z₀.2) := by
          have mv : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => (4 * z.1 - 1, z.2))
              (z₀.1 - k, z₀.2) :=
            ((contDiffAt_const.mul contDiffAt_fst).sub contDiffAt_const).prod contDiffAt_snd
          exact ContDiffAt.comp (g := fun w : ℝ × (Fin n → ℝ) => Q w.1 w.2)
            (f := fun z : ℝ × (Fin n → ℝ) => (4 * z.1 - 1, z.2)) _ Qsm.contDiffAt mv
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
          (show (z₀.1 - k, z₀.2) ∈ Prod.fst ⁻¹' Iio (5 / 8 : ℝ) from by
            show z₀.1 - k < 5 / 8
            linarith)] with w hw
        rw [Kleft w.1 hw]
      · have h9 : 9 / 16 ≤ z₀.1 - k := not_lt.mp h
        have mem := ψmem (z₀.1 - k) ⟨by linarith, r1⟩
        have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => C (ψ z.1) z.2)
            (z₀.1 - k, z₀.2) := by
          have hC' : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => C z.1 z.2)
              (ψ (z₀.1 - k), z₀.2) := by
            rw [hC]
            exact Csm.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨mem, mem_univ _⟩)
          have mv : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => (ψ z.1, z.2))
              (z₀.1 - k, z₀.2) :=
            (ψsm.contDiffAt.comp _ contDiffAt_fst).prod contDiffAt_snd
          exact ContDiffAt.comp (g := fun w : ℝ × (Fin n → ℝ) => C w.1 w.2)
            (f := fun z : ℝ × (Fin n → ℝ) => (ψ z.1, z.2)) _ hC' mv
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
          (show (z₀.1 - k, z₀.2) ∈ Prod.fst ⁻¹' Ioi (1 / 2 : ℝ) from by
            show 1 / 2 < z₀.1 - k
            linarith)] with w hw
        rw [Kright w.1 hw]
    have inner : ContDiffAt ℝ ∞
        (fun z : ℝ × (Fin n → ℝ) => (z.1 - (k : ℝ), K (z.1 - k) z.2)) z₀ := by
      have mv : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => (z.1 - (k : ℝ), z.2)) z₀ :=
        (contDiffAt_fst.sub contDiffAt_const).prod contDiffAt_snd
      have second : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => K (z.1 - k) z.2) z₀ :=
        ContDiffAt.comp (g := fun w : ℝ × (Fin n → ℝ) => K w.1 w.2)
          (f := fun z : ℝ × (Fin n → ℝ) => (z.1 - (k : ℝ), z.2)) z₀ Ksm mv
      exact (contDiffAt_fst.sub contDiffAt_const).prod second
    have base := Fsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (z₀.1 - k, K (z₀.1 - k) z₀.2) ∈ Ioo (-1 : ℝ) 2 ×ˢ univ from
        ⟨⟨show (-1 : ℝ) < z₀.1 - k by linarith, show z₀.1 - k < (2 : ℝ) by linarith⟩,
          mem_univ _⟩))
    have comp := ContMDiffAt.comp z₀ base (mdiff _ z₀ inner)
    refine comp.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage cont1).mem_nhds
      (show z₀ ∈ (fun z : ℝ × (Fin n → ℝ) => z.1 - (k : ℝ)) ⁻¹' Ioo 0 1 from
        ⟨show (0 : ℝ) < z₀.1 - k by linarith, r1⟩)] with z hz
    have hf := fr z.1 ⟨hz.1.le, hz.2⟩
    show (⟨γ (z.1 : FloerTime), G z.1 z.2⟩ : TangentBundle T.I T.M) =
      ⟨γ ((z.1 - k : ℝ) : FloerTime), F' (z.1 - k) (K (z.1 - k) z.2)⟩
    rw [point z.1 k, hG]
    dsimp only
    rw [hf]
    rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end

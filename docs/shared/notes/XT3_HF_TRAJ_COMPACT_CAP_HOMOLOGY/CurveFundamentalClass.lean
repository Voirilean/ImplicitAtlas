import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse.Core
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

set_option synthInstance.maxHeartbeats 200000

/-!
# Fundamental class pushforward on `FloerCurvePresentation` and `mainSphereHomeo`

Proves:
1. `localOrientation_of_holomorphic_at`: a continuous map `Φ : C(S₁.carrier, S₂.carrier)` mapping
   `z ↦ w` and `{z}ᶜ ⊆ {w}ᶜ`, holomorphic in chart coordinates at `z` with nonzero derivative,
   preserves local orientation classes at `(z, w)`.
2. `homologyMap_mainSphereHomeo`: `TrajAction.TrajectoryPath.mainSphereHomeo T i` preserves
   `sphereFundClass`.
3. `curve_pushforward_eq_sum_branches`: for any `pres : FloerCurvePresentation T`, any
   fundamental class `c_N` of `pres.marked.curve.surface`, and any `g : C(T.Curve, X)`,
   `(g ∘ pres.curve ∘ pres.marked.curve.ν)_* c_N = ∑ b : T.Branch, (g ∘ T.curveMk (b, ·))_* sphereFundClass`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveFundamentalClass

/-! ### Local orientation preservation under a locally holomorphic map with nonzero derivative -/

set_option maxHeartbeats 800000 in
theorem localOrientation_of_holomorphic_at {S₁ S₂ : AN.NormalizingSurface}
    (Φ : C(S₁.carrier, S₂.carrier)) (z : S₁.carrier) (w : S₂.carrier)
    (hw : Φ z = w) (hΦ : ∀ y ∈ ({z}ᶜ : Set S₁.carrier), Φ y ∈ ({w}ᶜ : Set S₂.carrier))
    (hdiff : DifferentiableAt ℂ (fun x => chartAt ℂ w (Φ ((chartAt ℂ z).symm x))) (chartAt ℂ z z))
    (hderiv_ne : deriv (fun x => chartAt ℂ w (Φ ((chartAt ℂ z).symm x))) (chartAt ℂ z z) ≠ 0)
    {c : Homology 2 S₁.carrier} (hc : AN.IsFundamentalClass S₁ c) :
    relMap Φ hΦ 2 (absToRel ({z}ᶜ : Set S₁.carrier) 2 c) ∈ AN.localOrientationClasses S₂ w := by
  obtain ⟨σ, a, b, c', h, hpos, hint, htar, hσ, hγ⟩ := hc z
  rw [hγ]
  obtain ⟨e, he⟩ : ∃ e : PartialHomeomorph S₁.carrier ℂ, e = chartAt ℂ z := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : PartialHomeomorph S₂.carrier ℂ, e' = chartAt ℂ w := ⟨_, rfl⟩
  rw [← he] at hint htar hσ hdiff hderiv_ne
  rw [← he'] at hdiff hderiv_ne
  have hzs : z ∈ e.source := by rw [he]; exact mem_chart_source ℂ z
  have hws : w ∈ e'.source := by rw [he']; exact mem_chart_source ℂ w
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = e z := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = e' w := ⟨_, rfl⟩
  rw [← hα] at hint hdiff hderiv_ne
  have hαt : α ∈ e.target := by rw [hα]; exact e.map_source hzs
  have hβt : β ∈ e'.target := by rw [hβ]; exact e'.map_source hws
  have hαz : e.symm α = z := by rw [hα]; exact e.left_inv hzs
  have hβw : e'.symm β = w := by rw [hβ]; exact e'.left_inv hws
  let f : ℂ → ℂ := fun x => e' (Φ (e.symm x))
  let V : Set ℂ := e.target ∩ (fun x => Φ (e.symm x)) ⁻¹' e'.source
  have hVo : IsOpen V :=
    (Φ.continuous.comp_continuousOn e.continuousOn_symm).isOpen_inter_preimage
      e.open_target e'.open_source
  have hαV : α ∈ V := ⟨hαt, by change Φ (e.symm α) ∈ e'.source; rw [hαz, hw]; exact hws⟩
  have hfα : f α = β := by dsimp only [f]; rw [hαz, hw, hβ]
  let lam : ℂ := deriv f α
  have hlam0 : lam ≠ 0 := hderiv_ne
  have hlamn : 0 < ‖lam‖ := norm_pos_iff.2 hlam0
  let T : stdSimplex ℝ (Fin 3) → ℂ := AN.triangleMap a b c'
  have hTc : Continuous T := ClassBiholo.continuous_triangleMap a b c'
  have hTr : ∀ p, T p ∈ e.target := htar
  have hrange : ∀ p (l : ℝ), 0 ≤ l → l ≤ 1 → α + l • (T p - α) ∈ e.target := by
    intro p l hl0 hl1
    have hαr : α ∈ range T := ClassBiholo.convexHull_subset_range a b c' (interior_subset hint)
    have h1 := ClassBiholo.convex_range_triangle a b c' (mem_range_self p) hαr hl0
      (sub_nonneg.2 hl1) (by ring)
    obtain ⟨q, hq⟩ := h1
    have e1 : α + l • (T p - α) = l • T p + (1 - l) • α := by module
    rw [e1, ← hq]
    exact hTr q
  have hTne : ∀ p (k : Fin 3), p.1 k = 0 → T p - α ≠ 0 := fun p k hk =>
    sub_ne_zero.2 (ClassBiholo.triangle_ne hpos hint p k hk)
  haveI : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex (Fin 3))
  obtain ⟨D, hD0, hD⟩ := (isCompact_range (hTc.sub (continuous_const (y := α)))).isBounded
    |>.exists_pos_norm_le
  have hDp : ∀ p, ‖T p - α‖ ≤ D := fun p => hD _ ⟨p, rfl⟩
  have ho : ∀ᶠ k in 𝓝 (0 : ℂ), ‖f (α + k) - β - lam * k‖ ≤ ‖lam‖ / 2 * ‖k‖ ∧ α + k ∈ V := by
    have hlam_half : 0 < ‖lam‖ / 2 := by positivity
    have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hdiff.hasDerivAt).def hlam_half
    have h2 : ∀ᶠ k in 𝓝 (0 : ℂ), α + k ∈ V := by
      have hc' : Continuous fun k : ℂ => α + k := continuous_const.add continuous_id
      exact hc'.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by simpa using hαV))
    filter_upwards [h1, h2] with k hk1 hk2
    refine ⟨?_, hk2⟩
    change ‖f (α + k) - f α - k • lam‖ ≤ ‖lam‖ / 2 * ‖k‖ at hk1
    rw [hfα, smul_eq_mul, mul_comm k lam] at hk1
    exact hk1
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 ho
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 e'.open_target β hβt
  obtain ⟨ε, hε, hε1, hεδ, hερ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * D < δ ∧ 2 * ‖lam‖ * (ε * D) < ρ := by
    refine ⟨min 1 (min (δ / (2 * D)) (ρ / (4 * ‖lam‖ * D))),
      lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
    · have h1 := (min_le_right (1 : ℝ) (min (δ / (2 * D)) (ρ / (4 * ‖lam‖ * D)))).trans
        (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hD0.le
      have h3 : δ / (2 * D) * D = δ / 2 := by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hD0.ne']
      linarith only [h2, h3, hδ]
    · have h1 := (min_le_right (1 : ℝ) (min (δ / (2 * D)) (ρ / (4 * ‖lam‖ * D)))).trans
        (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hD0.le)
        (show 0 ≤ 2 * ‖lam‖ by positivity)
      have h3 : 2 * ‖lam‖ * (ρ / (4 * ‖lam‖ * D) * D) = ρ / 2 := by
        rw [div_mul_eq_div_div, div_mul_cancel₀ _ hD0.ne', mul_div_assoc',
          show (4 * ‖lam‖) = 2 * (2 * ‖lam‖) by ring,
          mul_comm (2 * ‖lam‖) ρ,
          mul_div_mul_right _ _ (show (2 * ‖lam‖ : ℝ) ≠ 0 by positivity)]
      linarith only [h2, h3, hρ]
  let k : stdSimplex ℝ (Fin 3) → ℂ := fun p => ε • (T p - α)
  have hkc : Continuous k := (hTc.sub continuous_const).const_smul ε
  have hkn : ∀ p, ‖k p‖ ≤ ε * D := fun p => by
    dsimp only [k]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hDp p) hε.le
  have hkδ : ∀ p, ‖f (α + k p) - β - lam * k p‖ ≤ ‖lam‖ / 2 * ‖k p‖ ∧ α + k p ∈ V := fun p =>
    hsmall (by rw [dist_zero_right]; exact (hkn p).trans_lt hεδ)
  have hk0 : ∀ p (i : Fin 3), p.1 i = 0 → 0 < ‖k p‖ := fun p i hi => by
    dsimp only [k]; rw [norm_pos_iff]; exact smul_ne_zero hε.ne' (hTne p i hi)
  -- First homotopy: shrink the triangle towards `α` inside `e.target`
  have hl : ∀ s : unitInterval, ε ≤ 1 - (s : ℝ) * (1 - ε) ∧ 1 - (s : ℝ) * (1 - ε) ≤ 1 := fun s =>
    ⟨by nlinarith only [s.2.1, s.2.2, hε1], by nlinarith only [s.2.1, s.2.2, hε1]⟩
  have hm1 : ∀ (s : unitInterval) p, α + (1 - (s : ℝ) * (1 - ε)) • (T p - α) ∈ e.target :=
    fun s p => hrange p _ (hε.le.trans (hl s).1) (hl s).2
  have hc1 : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 3) =>
      α + (1 - (q.1 : ℝ) * (1 - ε)) • (T q.2 - α) :=
    continuous_const.add ((continuous_const.sub
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
      ((hTc.comp continuous_snd).sub continuous_const))
  let H1 : C(unitInterval × stdSimplex ℝ (Fin 3), S₁.carrier) :=
    ⟨fun q => e.symm (α + (1 - (q.1 : ℝ) * (1 - ε)) • (T q.2 - α)),
      e.continuousOn_symm.comp_continuous hc1 fun q => hm1 q.1 q.2⟩
  have hA1 : ∀ s p (i : Fin 3), p.1 i = 0 → H1 (s, p) ∈ ({z}ᶜ : Set S₁.carrier) := by
    intro s p i hi hz'
    rw [mem_singleton_iff] at hz'
    have h2 := congrArg e hz'
    change e (e.symm (α + (1 - (s : ℝ) * (1 - ε)) • (T p - α))) = e z at h2
    rw [e.right_inv (hm1 s p), ← hα] at h2
    have h3 : (1 - (s : ℝ) * (1 - ε)) • (T p - α) = 0 := by linear_combination h2
    rcases smul_eq_zero.1 h3 with h4 | h4
    · have := (hl s).1; linarith only [h4, hε, this]
    · exact hTne p i hi h4
  let σε : Simplex 2 S₁.carrier :=
    ⟨fun p => H1 (1, p), H1.continuous.comp (continuous_const.prod_mk continuous_id)⟩
  have cε : Finsupp.single σε (1 : ℤ) ∈ relCycles ({z}ᶜ : Set S₁.carrier) 2 :=
    ClassBiholo.mem_relCycles_of_boundary σε fun p i hi => hA1 1 p i hi
  have step1 : relClass (Finsupp.single σ (1 : ℤ)) h = relClass (Finsupp.single σε 1) cε := by
    refine ClassBiholo.class_eq_of_homotopy H1 hA1 σ σε (fun p => ?_) (fun _ => rfl) h cε
    rw [hσ]; change e.symm (T p) = e.symm (α + (1 - (0 : ℝ) * (1 - ε)) • (T p - α))
    congr 1; simp
  rw [step1]
  have hσε' : ∀ p, σε p = e.symm (α + k p) := fun p => by
    change e.symm (α + (1 - (1 : ℝ) * (1 - ε)) • (T p - α)) = e.symm (α + ε • (T p - α))
    congr 1; simp
  -- Second homotopy: deform `f(α + k p)` to its linear approximation `β + lam * k p`
  have hgk : ∀ (s : unitInterval) p,
      (β + lam * k p) + (1 - (s : ℝ)) • (f (α + k p) - β - lam * k p) ∈ e'.target := by
    intro s p
    refine hρt ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : (β + lam * k p) + (1 - (s : ℝ)) • (f (α + k p) - β - lam * k p) - β =
        lam * k p + (1 - (s : ℝ)) • (f (α + k p) - β - lam * k p) := by ring
    rw [h1]
    have h2 : ‖lam * k p + (1 - (s : ℝ)) • (f (α + k p) - β - lam * k p)‖ ≤
        ‖lam * k p‖ + ‖(1 - (s : ℝ)) • (f (α + k p) - β - lam * k p)‖ := norm_add_le _ _
    have h3 : ‖lam * k p‖ = ‖lam‖ * ‖k p‖ := norm_mul lam (k p)
    have h4 : ‖(1 - (s : ℝ)) • (f (α + k p) - β - lam * k p)‖ ≤ ‖lam‖ / 2 * ‖k p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [s.2.1])).trans (hkδ p).1
    have h5 : ‖lam‖ * ‖k p‖ ≤ ‖lam‖ * (ε * D) := mul_le_mul_of_nonneg_left (hkn p) hlamn.le
    have h5' : ‖lam‖ / 2 * ‖k p‖ ≤ ‖lam‖ / 2 * (ε * D) :=
      mul_le_mul_of_nonneg_left (hkn p) (by positivity)
    have hερ' : 2 * (‖lam‖ * (ε * D)) < ρ := by rwa [← mul_assoc]
    have h5'' : ‖lam‖ / 2 * (ε * D) = (‖lam‖ * (ε * D)) / 2 := by ring
    have hpos_t : 0 ≤ ‖lam‖ * (ε * D) := by positivity
    linarith only [h2, h3, h4, h5, h5', h5'', hερ', hpos_t]
  have hf_cont : Continuous (fun p => f (α + k p)) := by
    refine e'.continuousOn.comp_continuous
      (Φ.continuous.comp (e.continuousOn_symm.comp_continuous (continuous_const.add hkc)
        fun p => (hkδ p).2.1)) (fun p => (hkδ p).2.2)
  have hc2 : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 3) =>
      (β + lam * k q.2) + (1 - (q.1 : ℝ)) • (f (α + k q.2) - β - lam * k q.2) :=
    (continuous_const.add (continuous_const.mul (hkc.comp continuous_snd))).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (((hf_cont.comp continuous_snd).sub continuous_const).sub
          (continuous_const.mul (hkc.comp continuous_snd))))
  let H2 : C(unitInterval × stdSimplex ℝ (Fin 3), S₂.carrier) :=
    ⟨fun q => e'.symm ((β + lam * k q.2) + (1 - (q.1 : ℝ)) • (f (α + k q.2) - β - lam * k q.2)),
      e'.continuousOn_symm.comp_continuous hc2 fun q => hgk q.1 q.2⟩
  have hA2 : ∀ s p (i : Fin 3), p.1 i = 0 → H2 (s, p) ∈ ({w}ᶜ : Set S₂.carrier) := by
    intro s p i hi h'
    rw [mem_singleton_iff] at h'
    have h2 := congrArg e' h'
    change e' (e'.symm ((β + lam * k p) + (1 - (s : ℝ)) • (f (α + k p) - β - lam * k p))) = e' w at h2
    rw [e'.right_inv (hgk s p), ← hβ] at h2
    have h3 : lam * k p = -((1 - (s : ℝ)) • (f (α + k p) - β - lam * k p)) := by
      linear_combination h2
    have h4 := congrArg norm h3
    rw [norm_neg, norm_mul] at h4
    have h4' : ‖(1 - (s : ℝ)) • (f (α + k p) - β - lam * k p)‖ =
        (1 - (s : ℝ)) * ‖f (α + k p) - β - lam * k p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
    rw [h4'] at h4
    have h5 : (1 - (s : ℝ)) * ‖f (α + k p) - β - lam * k p‖ ≤ ‖lam‖ / 2 * ‖k p‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [s.2.1])).trans (hkδ p).1
    have h6 := mul_pos hlamn (hk0 p i hi)
    linarith only [h4, h5, h6]
  let σ' : Simplex 2 S₂.carrier :=
    ⟨fun p => H2 (1, p), H2.continuous.comp (continuous_const.prod_mk continuous_id)⟩
  have cσ : Finsupp.single σ' (1 : ℤ) ∈ relCycles ({w}ᶜ : Set S₂.carrier) 2 :=
    ClassBiholo.mem_relCycles_of_boundary σ' fun p i hi => hA2 1 p i hi
  have cφ : Finsupp.single (Φ.comp σε) (1 : ℤ) ∈ relCycles ({w}ᶜ : Set S₂.carrier) 2 := by
    have := pushChain_relCycles Φ hΦ 2 cε
    rwa [pushChain_single] at this
  have step2 : relClass (Finsupp.single (Φ.comp σε) (1 : ℤ)) cφ =
      relClass (Finsupp.single σ' 1) cσ := by
    refine ClassBiholo.class_eq_of_homotopy H2 hA2 (Φ.comp σε) σ' (fun p => ?_) (fun _ => rfl) cφ cσ
    change Φ (σε p) = e'.symm ((β + lam * k p) + (1 - (0 : ℝ)) • (f (α + k p) - β - lam * k p))
    rw [hσε']
    have : (β + lam * k p) + (1 - (0 : ℝ)) • (f (α + k p) - β - lam * k p) = f (α + k p) := by
      rw [sub_zero, one_smul]; ring
    rw [this]
    exact (e'.left_inv (hkδ p).2.2).symm
  have hrel1 : relMap Φ hΦ 2 (relClass (Finsupp.single σε (1 : ℤ)) cε) =
      relClass (Finsupp.single (Φ.comp σε) (1 : ℤ)) cφ :=
    ClassBiholo.relMap_single Φ hΦ σε cε cφ
  rw [hrel1, step2]
  let G : ℂ → ℂ := fun x => β + lam * (ε • (x - α))
  have key : ∀ p, AN.triangleMap (G a) (G b) (G c') p = β + lam * k p := fun p => by
    have hsum : p.1 0 + p.1 1 + p.1 2 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_three] at this; exact this
    dsimp only [AN.triangleMap, G, k, T]
    simp only [Complex.real_smul]
    have hsumC : (p.1 0 : ℂ) + (p.1 1 : ℂ) + (p.1 2 : ℂ) = 1 := by exact_mod_cast hsum
    linear_combination (β - lam * (ε : ℂ) * α) * hsumC
  have hσ'' : ∀ p, σ' p = e'.symm (AN.triangleMap (G a) (G b) (G c') p) := fun p => by
    change e'.symm ((β + lam * k p) + (1 - (1 : ℝ)) • (f (α + k p) - β - lam * k p)) = _
    rw [sub_self, zero_smul, add_zero, key p]
  have hlε : lam * (ε : ℂ) ≠ 0 := mul_ne_zero hlam0 (Complex.ofReal_ne_zero.mpr hε.ne')
  have hpos' : AN.IsPositiveTriangle (G a) (G b) (G c') := by
    have d : ∀ x y, G x - G y = (lam * ε) * (x - y) := fun x y => by
      dsimp only [G]; rw [Complex.real_smul, Complex.real_smul]; ring
    have e1 : (starRingEnd ℂ) (G b - G a) * (G c' - G a) =
        (Complex.normSq (lam * ε) : ℂ) * ((starRingEnd ℂ) (b - a) * (c' - a)) := by
      rw [d, d, map_mul, Complex.normSq_eq_conj_mul_self]; ring
    unfold AN.IsPositiveTriangle
    rw [e1, Complex.im_ofReal_mul]
    exact mul_pos (Complex.normSq_pos.2 hlε) hpos
  have hint' : β ∈ interior (convexHull ℝ ({G a, G b, G c'} : Set ℂ)) := by
    let Gh : ℂ ≃ₜ ℂ :=
      (Homeomorph.mulLeft₀ (lam * ε) hlε).trans (Homeomorph.addRight (β - lam * ε * α))
    have hGh : ∀ x, Gh x = G x := fun x => by
      change lam * ε * x + (β - lam * ε * α) = β + lam * (ε • (x - α))
      rw [Complex.real_smul]; ring
    let Ga : ℂ →ᵃ[ℝ] ℂ :=
      ⟨G, LinearMap.mulLeft ℝ (lam * ε), fun p v => by
        change β + lam * (ε • (v + p - α)) = lam * ε * v + (β + lam * (ε • (p - α)))
        rw [Complex.real_smul, Complex.real_smul]; ring⟩
    have h1 : Gh α ∈ Gh '' interior (convexHull ℝ {a, b, c'}) := mem_image_of_mem _ hint
    rw [Gh.image_interior] at h1
    have h2 : Gh '' convexHull ℝ ({a, b, c'} : Set ℂ) = convexHull ℝ ({G a, G b, G c'} : Set ℂ) := by
      have e1 : (Gh : ℂ → ℂ) = Ga := funext hGh
      rw [e1, AffineMap.image_convexHull, image_insert_eq, image_insert_eq, image_singleton]
      rfl
    have h3 : Gh α = β := by rw [hGh]; dsimp only [G]; rw [sub_self, smul_zero, mul_zero, add_zero]
    rwa [h2, h3] at h1
  refine ⟨σ', G a, G b, G c', cσ, hpos', ?_, fun p => ?_, fun p => ?_, rfl⟩
  · rw [← he', ← hβ]; exact hint'
  · rw [← he', key p]
    have h1 := hgk 1 p
    simpa only [Set.Icc.coe_one, sub_self, zero_smul, add_zero] using h1
  · rw [← he']; exact hσ'' p

/-! ### `mainSphereHomeo T i` and its orientation preservation -/

private theorem tendsto_coclosedCompact_of_norm_atTop {α : Type*} {l : Filter α}
    {g : α → ℂ} (hnorm : Tendsto (fun x => ‖g x‖) l atTop) :
    Tendsto g l (coclosedCompact ℂ) := by
  rw [coclosedCompact_eq_cocompact, Filter.cocompact]
  refine Filter.tendsto_iInf.mpr fun K => Filter.tendsto_iInf.mpr fun hK =>
    Filter.tendsto_principal.mpr ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  filter_upwards [hnorm.eventually_gt_atTop R] with x hx hxK
  have hle : ‖g x‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hxK
  linarith only [hx, hle]

/-- Canonical homeomorphism `AN.RiemannSphere ≃ₜ AN.RiemannSphere` extending `T.cylinder i (T.main i)`
by sending `negEnd i ↦ 0` and `posEnd i ↦ ∞`. -/
def mainSphereHomeo {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    AN.RiemannSphere ≃ₜ AN.RiemannSphere := by
  let f : AN.RiemannSphere → AN.RiemannSphere := fun x =>
    if x = T.negEnd i then OnePoint.some 0
    else if x = T.posEnd i then OnePoint.infty
    else OnePoint.some (T.cylinder i (T.main i) x).coord
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      dsimp only [f] at hxy
      by_cases hx0 : x = T.negEnd i <;> by_cases hy0 : y = T.negEnd i
      · exact hx0.trans hy0.symm
      · rw [if_pos hx0, if_neg hy0] at hxy
        split_ifs at hxy with hy1
        · exact absurd hxy (OnePoint.coe_ne_infty _)
        · exact absurd (Option.some.inj hxy).symm (AN.Cylinder.coord_ne_zero _)
      · rw [if_neg hx0, if_pos hy0] at hxy
        split_ifs at hxy with hx1
        · exact absurd hxy (OnePoint.infty_ne_coe _)
        · exact absurd (Option.some.inj hxy) (AN.Cylinder.coord_ne_zero _)
      · rw [if_neg hx0, if_neg hy0] at hxy
        by_cases hx1 : x = T.posEnd i <;> by_cases hy1 : y = T.posEnd i
        · exact hx1.trans hy1.symm
        · rw [if_pos hx1, if_neg hy1] at hxy; exact absurd hxy (OnePoint.infty_ne_coe _)
        · rw [if_neg hx1, if_pos hy1] at hxy; exact absurd hxy (OnePoint.coe_ne_infty _)
        · rw [if_neg hx1, if_neg hy1] at hxy
          have hc := AN.Cylinder.coord_injective (Option.some.inj hxy)
          have hsub : (⟨x, hx0, hx1⟩ : {z // z ≠ T.negEnd i ∧ z ≠ T.posEnd i}) = ⟨y, hy0, hy1⟩ :=
            (T.cylinder_main_bijective i).1 hc
          exact congrArg Subtype.val hsub
    · intro w
      induction w using OnePoint.rec with
      | infty =>
        refine ⟨T.posEnd i, ?_⟩
        dsimp only [f]
        rw [if_neg (T.negEnd_ne_posEnd i).symm, if_pos rfl]
      | coe z =>
        by_cases hz : z = 0
        · subst hz; exact ⟨T.negEnd i, by dsimp only [f]; rw [if_pos rfl]⟩
        · obtain ⟨⟨x, hx0, hx1⟩, hx⟩ := (T.cylinder_main_bijective i).2 (AN.Cylinder.ofC z)
          dsimp only at hx
          refine ⟨x, ?_⟩
          dsimp only [f]
          rw [if_neg hx0, if_neg hx1, hx, AN.Cylinder.coord_ofC hz]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = T.negEnd i
    · subst hx0
      have hval : f (T.negEnd i) = OnePoint.some 0 := by dsimp only [f]; rw [if_pos rfl]
      refine continuousWithinAt_compl_self.mp ?_
      rw [ContinuousWithinAt, hval]
      have hnorm : Tendsto (fun z => ‖(T.cylinder i (T.main i) z).coord‖)
          (𝓝[≠] T.negEnd i) (𝓝 0) := by
        simp_rw [AN.Cylinder.norm_coord]
        exact Real.tendsto_exp_atBot.comp (T.cylinder_tendsto_neg i)
      have h0 : Tendsto (fun z => (T.cylinder i (T.main i) z).coord)
          (𝓝[≠] T.negEnd i) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      have h1 : Tendsto (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord)
          (𝓝[≠] T.negEnd i) (𝓝 (OnePoint.some 0)) :=
        (OnePoint.continuous_coe.tendsto 0).comp h0
      refine h1.congr' ?_
      have hne_nhds : {T.posEnd i}ᶜ ∈ 𝓝 (T.negEnd i) :=
        isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_nhds] with z hz0 hz1
      dsimp only [f]
      rw [if_neg (Set.mem_compl_singleton_iff.mp hz0), if_neg (Set.mem_compl_singleton_iff.mp hz1)]
    · by_cases hx1 : x = T.posEnd i
      · subst hx1
        have hval : f (T.posEnd i) = OnePoint.infty := by
          dsimp only [f]; rw [if_neg (T.negEnd_ne_posEnd i).symm, if_pos rfl]
        refine continuousWithinAt_compl_self.mp ?_
        rw [ContinuousWithinAt, hval]
        have hnorm : Tendsto (fun z => ‖(T.cylinder i (T.main i) z).coord‖)
            (𝓝[≠] T.posEnd i) atTop := by
          simp_rw [AN.Cylinder.norm_coord]
          exact Real.tendsto_exp_atTop.comp (T.cylinder_tendsto_pos i)
        have hcob : Tendsto (fun z => (T.cylinder i (T.main i) z).coord)
            (𝓝[≠] T.posEnd i) (coclosedCompact ℂ) :=
          tendsto_coclosedCompact_of_norm_atTop hnorm
        have h1 : Tendsto (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord)
            (𝓝[≠] T.posEnd i) (𝓝 OnePoint.infty) :=
          (OnePoint.tendsto_coe_infty (X := ℂ)).comp hcob
        refine h1.congr' ?_
        have hne_nhds : {T.negEnd i}ᶜ ∈ 𝓝 (T.posEnd i) :=
          isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i).symm
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_nhds] with z hz1 hz0
        dsimp only [f]
        rw [if_neg (Set.mem_compl_singleton_iff.mp hz0), if_neg (Set.mem_compl_singleton_iff.mp hz1)]
      · have hdom_eq : AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) =
            ({T.negEnd i, T.posEnd i} : Set AN.RiemannSphere)ᶜ := by
          rw [AN.cylinderDomain, if_pos rfl]
        have hdom_open : IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i)) := by
          rw [hdom_eq]
          exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hx_dom : x ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) := by
          rw [hdom_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hx0, hx1⟩
        have hcont_coord : ContinuousAt (fun z => (T.cylinder i (T.main i) z).coord) x :=
          ((T.cylinder_holomorphic i (T.main i) (T.main_piece i)).continuousOn.continuousAt
            (hdom_open.mem_nhds hx_dom))
        have h1 : ContinuousAt (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord) x :=
          OnePoint.continuous_coe.continuousAt.comp hcont_coord
        refine h1.congr ?_
        filter_upwards [hdom_open.mem_nhds hx_dom] with z hz
        rw [hdom_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
        dsimp only [f]
        rw [if_neg hz.1, if_neg hz.2]
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

theorem mainSphereHomeo_negEnd {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    mainSphereHomeo T i (T.negEnd i) = OnePoint.some 0 := by
  change (if T.negEnd i = T.negEnd i then OnePoint.some 0 else _) = _
  rw [if_pos rfl]

theorem mainSphereHomeo_posEnd {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    mainSphereHomeo T i (T.posEnd i) = OnePoint.infty := by
  change (if T.posEnd i = T.negEnd i then _ else if T.posEnd i = T.posEnd i then OnePoint.infty else _) = _
  rw [if_neg (T.negEnd_ne_posEnd i).symm, if_pos rfl]

theorem mainSphereHomeo_apply_ne {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k)
    {x : AN.RiemannSphere} (hx0 : x ≠ T.negEnd i) (hx1 : x ≠ T.posEnd i) :
    mainSphereHomeo T i x = OnePoint.some (T.cylinder i (T.main i) x).coord := by
  change (if x = T.negEnd i then _ else if x = T.posEnd i then _ else _) = _
  rw [if_neg hx0, if_neg hx1]

theorem homologyMap_mainSphereHomeo {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    let F := mainSphereHomeo T i
    homologyMap ⟨F, F.continuous⟩ 2 sphereFundClass = sphereFundClass := by
  intro F
  let Φ : C(AN.RiemannSphere, AN.RiemannSphere) := ⟨F, F.continuous⟩
  -- Pick a ball in `ℂ` disjoint from `negEnd i` and `posEnd i`
  let M : ℝ := 1 + max ‖AN.RiemannSphere.toC (T.negEnd i)‖ ‖AN.RiemannSphere.toC (T.posEnd i)‖
  let U : Set ℂ := Metric.ball (M : ℂ) (1 / 2)
  have hU_disj : ∀ z ∈ U, OnePoint.some z ≠ T.negEnd i ∧ OnePoint.some z ≠ T.posEnd i := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hnorm : M - 1 / 2 < ‖z‖ := by
      have htri : ‖(M : ℂ)‖ - ‖z‖ ≤ ‖z - (M : ℂ)‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have hMpos : 0 ≤ M := by
        have h0 : 0 ≤ max ‖AN.RiemannSphere.toC (T.negEnd i)‖ ‖AN.RiemannSphere.toC (T.posEnd i)‖ :=
          le_max_of_le_left (norm_nonneg _)
        dsimp only [M]; linarith only [h0]
      rw [Complex.norm_real, Real.norm_of_nonneg hMpos] at htri
      have hlt : M - ‖z‖ < 1 / 2 := lt_of_le_of_lt htri hz
      linarith only [hlt]
    have hne : ∀ x : AN.RiemannSphere, ‖AN.RiemannSphere.toC x‖ ≤ M - 1 → OnePoint.some z ≠ x := by
      intro x hx heq
      have h1 : ‖z‖ = ‖AN.RiemannSphere.toC x‖ := by rw [← heq]; rfl
      rw [← h1] at hx
      have hlt : M - 1 < M - 1 / 2 := sub_lt_sub_left (by norm_num) M
      exact not_lt_of_ge hx (hlt.trans hnorm)
    have hle1 : ‖AN.RiemannSphere.toC (T.negEnd i)‖ ≤ M - 1 := by
      have h := le_max_left ‖AN.RiemannSphere.toC (T.negEnd i)‖ ‖AN.RiemannSphere.toC (T.posEnd i)‖
      dsimp only [M]; linarith only [h]
    have hle2 : ‖AN.RiemannSphere.toC (T.posEnd i)‖ ≤ M - 1 := by
      have h := le_max_right ‖AN.RiemannSphere.toC (T.negEnd i)‖ ‖AN.RiemannSphere.toC (T.posEnd i)‖
      dsimp only [M]; linarith only [h]
    exact ⟨hne (T.negEnd i) hle1, hne (T.posEnd i) hle2⟩
  let g : ℂ → ℂ := fun z => (T.cylinder i (T.main i) (OnePoint.some z)).coord
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) =
        ({T.negEnd i, T.posEnd i} : Set AN.RiemannSphere)ᶜ := by
      rw [AN.cylinderDomain, if_pos rfl]
    have hmem : OnePoint.some z ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) := by
      rw [hdom, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact hU_disj z hz
    have hmd := T.cylinder_holomorphic i (T.main i) (T.main_piece i) (OnePoint.some z) hmem
    have hopen_dom : IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i)) := by
      rw [hdom]; exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hmda : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun x => (T.cylinder i (T.main i) x).coord) (OnePoint.some z) :=
      hmd.mdifferentiableAt (hopen_dom.mem_nhds hmem)
    have hchart : chartAt ℂ (OnePoint.some z : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
      show (if (OnePoint.some z : AN.RiemannSphere) = OnePoint.infty then
        AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
      rw [if_neg (OnePoint.coe_ne_infty z)]
    rw [mdifferentiableAt_iff] at hmda
    have hd : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (OnePoint.some z)
        (fun x => (T.cylinder i (T.main i) x).coord))
        (extChartAt 𝓘(ℂ, ℂ) (OnePoint.some z) (OnePoint.some z)) :=
      hmda.2.differentiableAt (by simp [range_id])
    have heq_w : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (OnePoint.some z)
        (fun x => (T.cylinder i (T.main i) x).coord) = g := by
      funext w
      simp [writtenInExtChartAt, extChartAt, hchart, AN.RiemannSphere.chart0, g]
    have hcz : extChartAt 𝓘(ℂ, ℂ) (OnePoint.some z) (OnePoint.some z) = z := by
      simp [extChartAt, hchart, AN.RiemannSphere.chart0]
    rw [heq_w, hcz] at hd
    exact hd.differentiableWithinAt
  have hg_inj : Set.InjOn g U := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hF : ∀ z ∈ U, F (OnePoint.some z) = OnePoint.some (g z) := fun z hz =>
      mainSphereHomeo_apply_ne T i (hU_disj z hz).1 (hU_disj z hz).2
    have h1 : F (OnePoint.some z₁) = F (OnePoint.some z₂) := by
      rw [hF z₁ hz₁, hF z₂ hz₂, hEq]
    exact OnePoint.coe_injective (F.injective h1)
  -- Since `U` is convex and contains 2 distinct points, `∃ z₀ ∈ U, deriv g z₀ ≠ 0`
  have hex_deriv : ∃ z₀ ∈ U, deriv g z₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hconv : Convex ℝ U := convex_ball (M : ℂ) (1 / 2)
    have hconst : ∀ z₁ ∈ U, ∀ z₂ ∈ U, g z₁ = g z₂ := fun z₁ hz₁ z₂ hz₂ =>
      hconv.is_const_of_fderivWithin_eq_zero
        (fun z hz => ((hg_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).restrictScalars ℝ |>.differentiableWithinAt)
        (fun z hz => by
          have hda := (hg_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
          have hfd_c : HasFDerivAt g (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g z)) z :=
            hda.hasDerivAt.hasFDerivAt
          have h0 : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (0 : ℂ) = 0 := by ext; simp
          rw [hall z hz, h0] at hfd_c
          exact (hfd_c.restrictScalars ℝ).fderiv) hz₁ hz₂
    have hm1 : (M : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
    have hm2 : (M : ℂ) + (1 / 4 : ℝ) ∈ U := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      norm_num
    have heq := hg_inj hm1 hm2 (hconst _ hm1 _ hm2)
    have : ((1 / 4 : ℝ) : ℂ) = 0 := by linear_combination -heq
    exact (Complex.ofReal_ne_zero.mpr (by norm_num)) this
  obtain ⟨z₀, hz₀U, hderiv_ne⟩ := hex_deriv
  let x₀ : AN.RiemannSphere := OnePoint.some z₀
  let w₀ : AN.RiemannSphere := Φ x₀
  have hΦ_map : ∀ y ∈ ({x₀}ᶜ : Set AN.RiemannSphere), Φ y ∈ ({w₀}ᶜ : Set AN.RiemannSphere) := by
    intro y hy hw'
    exact hy (F.injective hw')
  have hchart_x₀ : chartAt ℂ x₀ = AN.RiemannSphere.chart0 := by
    show (if x₀ = OnePoint.infty then AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
    rw [if_neg (OnePoint.coe_ne_infty z₀)]
  have hw₀_eq : w₀ = OnePoint.some (g z₀) :=
    mainSphereHomeo_apply_ne T i (hU_disj z₀ hz₀U).1 (hU_disj z₀ hz₀U).2
  have hchart_w₀ : chartAt ℂ w₀ = AN.RiemannSphere.chart0 := by
    show (if w₀ = OnePoint.infty then AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
    rw [hw₀_eq, if_neg (OnePoint.coe_ne_infty (g z₀))]
  have heq_nhds : (fun x => chartAt ℂ w₀ (Φ ((chartAt ℂ x₀).symm x))) =ᶠ[𝓝 (chartAt ℂ x₀ x₀)] g := by
    have hcz : chartAt ℂ x₀ x₀ = z₀ := by rw [hchart_x₀]; rfl
    rw [hcz]
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀U] with x hx
    rw [hchart_x₀, hchart_w₀]
    have hΦx : Φ (OnePoint.some x) = OnePoint.some (g x) :=
      mainSphereHomeo_apply_ne T i (hU_disj x hx).1 (hU_disj x hx).2
    change AN.RiemannSphere.chart0 (Φ (OnePoint.some x)) = g x
    rw [hΦx]; rfl
  have hcz : chartAt ℂ x₀ x₀ = z₀ := by rw [hchart_x₀]; rfl
  have hg_da : DifferentiableAt ℂ g z₀ := (hg_diff z₀ hz₀U).differentiableAt (Metric.isOpen_ball.mem_nhds hz₀U)
  have hdiff_chart : DifferentiableAt ℂ (fun x => chartAt ℂ w₀ (Φ ((chartAt ℂ x₀).symm x)))
      (chartAt ℂ x₀ x₀) := by
    rw [hcz] at heq_nhds ⊢
    exact hg_da.congr_of_eventuallyEq heq_nhds
  have hderiv_chart : deriv (fun x => chartAt ℂ w₀ (Φ ((chartAt ℂ x₀).symm x)))
      (chartAt ℂ x₀ x₀) ≠ 0 := by
    rw [hcz] at heq_nhds ⊢
    rw [heq_nhds.deriv_eq]
    exact hderiv_ne
  have hloc := localOrientation_of_holomorphic_at (S₁ := AN.riemannSphereSurface)
    (S₂ := AN.riemannSphereSurface) Φ x₀ w₀ rfl hΦ_map hdiff_chart hderiv_chart
    isFundamentalClass_sphereFundClass
  refine riemannSphere_eq_of_absToRel_zero w₀ ?_
  have hnat : absToRel ({w₀}ᶜ : Set AN.RiemannSphere) 2 (homologyMap Φ 2 sphereFundClass) =
      relMap Φ hΦ_map 2 (absToRel ({x₀}ᶜ : Set AN.RiemannSphere) 2 sphereFundClass) :=
    (ClassCollapse.relMap_absToRel Φ hΦ_map sphereFundClass).symm
  rw [hnat]
  exact (ClassCollapseSurface.Basic.proved AN.riemannSphereSurface).2.1 w₀ hloc
    (isFundamentalClass_sphereFundClass w₀)

/-! ### Decomposition of the fundamental class of a `FloerCurvePresentation` into branches -/

set_option maxHeartbeats 800000 in
theorem curve_pushforward_eq_sum_branches {k : ℕ} (T : AN.FloerCylinderTree k)
    (pres : FloerCurvePresentation T)
    (c_N : Homology 2 pres.marked.curve.surface.carrier)
    (hc_N : AN.IsFundamentalClass pres.marked.curve.surface c_N)
    {X : Type} [TopologicalSpace X] (g : C(T.Curve, X)) :
    let νT : C(pres.marked.curve.surface.carrier, T.Curve) :=
      ⟨fun x => pres.curve (pres.marked.curve.ν x),
        pres.curve.continuous.comp pres.marked.curve.isQuotientMap.continuous⟩
    homologyMap (g.comp νT) 2 c_N =
      ∑ b : T.Branch,
        homologyMap ⟨fun x => g (T.curveMk (b, x)),
          g.continuous.comp (continuous_quot_mk.comp (continuous_const.prod_mk continuous_id))⟩ 2
          sphereFundClass := by
  intro νT
  let ι : T.Branch → C(AN.RiemannSphere, pres.marked.curve.surface.carrier) := fun b =>
    ⟨fun x => pres.normal.symm (b, x),
      pres.normal.symm.continuous.comp (continuous_const.prod_mk continuous_id)⟩
  let c_sum : Homology 2 pres.marked.curve.surface.carrier :=
    ∑ b : T.Branch, homologyMap (ι b) 2 sphereFundClass
  have hc_sum : AN.IsFundamentalClass pres.marked.curve.surface c_sum := by
    intro w
    let b₀ : T.Branch := (pres.normal w).1
    let z₀ : AN.RiemannSphere := (pres.normal w).2
    have hw_eq : ι b₀ z₀ = w := by
      change pres.normal.symm (pres.normal w) = w
      exact pres.normal.symm_apply_apply w
    have hother : ∀ b : T.Branch, b ≠ b₀ →
        absToRel ({w}ᶜ : Set pres.marked.curve.surface.carrier) 2
          (homologyMap (ι b) 2 sphereFundClass) = 0 := by
      intro b hne
      have hmaps : ∀ y : AN.RiemannSphere, ι b y ∈ ({w}ᶜ : Set pres.marked.curve.surface.carrier) := by
        intro y h
        rw [Set.mem_singleton_iff] at h
        have h1 := congrArg pres.normal h
        change pres.normal (pres.normal.symm (b, y)) = pres.normal w at h1
        rw [Homeomorph.apply_symm_apply] at h1
        exact hne (congrArg Prod.fst h1)
      change absToRel ({w}ᶜ) 2 (relClass (pushChain (ι b) 2 sphereParamCycle) _) = 0
      rw [absToRel_class ({w}ᶜ) 2 _ (by
        have hbd : boundary 2 (pushChain (ι b) 2 sphereParamCycle) = 0 := by
          rw [boundary_pushChain]
          have h0 : boundary 2 sphereParamCycle = 0 := by
            have := sphereParamCycle_mem_cycles
            change boundary 2 sphereParamCycle ∈ relChains (∅ : Set AN.RiemannSphere) 1 at this
            ext σ
            by_contra hne'
            have hmem := Finsupp.mem_support_iff.mpr hne'
            have hsupp := this hmem
            exact hsupp ⟨⟨![1, 0], by refine ⟨fun i => by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩⟩, rfl⟩
          rw [h0, map_zero]
        change boundary 2 _ ∈ relChains ({w}ᶜ) 1
        rw [hbd]; exact Submodule.zero_mem _)]
      change Submodule.Quotient.mk
          (p := (relBoundaries ({w}ᶜ) 2).comap (relCycles ({w}ᶜ) 2).subtype)
          ⟨pushChain (ι b) 2 sphereParamCycle, _⟩ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change pushChain (ι b) 2 sphereParamCycle ∈ relBoundaries ({w}ᶜ) 2
      refine Submodule.mem_sup_right ?_
      -- Every simplex in `pushChain (ι b) 2 sphereParamCycle` lands in `{w}ᶜ`
      unfold sphereParamCycle
      rw [map_sub, pushChain_single, pushChain_single]
      refine Submodule.sub_mem _ ?_ ?_
      · refine Finsupp.single_mem_supported ℤ _ ?_
        rintro _ ⟨p, rfl⟩; exact hmaps _
      · refine Finsupp.single_mem_supported ℤ _ ?_
        rintro _ ⟨p, rfl⟩; exact hmaps _
    rw [map_sum, Finset.sum_eq_single b₀ (fun b _ hne => hother b hne)
      (fun h => absurd (Finset.mem_univ b₀) h)]
    have hΦ_map : ∀ y ∈ ({z₀}ᶜ : Set AN.RiemannSphere),
        ι b₀ y ∈ ({w}ᶜ : Set pres.marked.curve.surface.carrier) := by
      intro y hy h
      rw [Set.mem_singleton_iff] at h
      have h1 := congrArg pres.normal h
      change pres.normal (pres.normal.symm (b₀, y)) = pres.normal w at h1
      rw [Homeomorph.apply_symm_apply] at h1
      exact hy (congrArg Prod.snd h1)
    rw [← ClassCollapse.relMap_absToRel (ι b₀) hΦ_map sphereFundClass]
    -- Show `ι b₀` is holomorphic at `z₀` with nonzero derivative using `pres.inverseHolomorphic b₀` and `pres.forwardHolomorphic b₀`
    have hinv_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (ι b₀) z₀ :=
      (pres.inverseHolomorphic b₀).mdifferentiable (by simp) z₀
    let S_b0 : Set pres.marked.curve.surface.carrier := {x | (pres.normal x).1 = b₀}
    have hSb0_open : IsOpen S_b0 :=
      (isOpen_discrete {b₀}).preimage (continuous_fst.comp pres.normal.continuous)
    have hfwd_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x => (pres.normal x).2) w :=
      ((pres.forwardHolomorphic b₀).mdifferentiableOn (by simp) w rfl).mdifferentiableAt
        (hSb0_open.mem_nhds rfl)
    let e := chartAt ℂ z₀
    let e' := chartAt ℂ w
    let f : ℂ → ℂ := fun x => e' (ι b₀ (e.symm x))
    let g_inv : ℂ → ℂ := fun y => e ((pres.normal (e'.symm y)).2)
    have hf_da : DifferentiableAt ℂ f (e z₀) := by
      rw [mdifferentiableAt_iff] at hinv_md
      have h1 := hinv_md.2.differentiableAt (by simp [range_id])
      have heq_f : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ (ι b₀) = f := by
        funext x
        change chartAt ℂ (ι b₀ z₀) (ι b₀ ((chartAt ℂ z₀).symm x)) = e' (ι b₀ (e.symm x))
        rw [hw_eq]
      have hcz : extChartAt 𝓘(ℂ, ℂ) z₀ z₀ = e z₀ := rfl
      rw [heq_f, hcz] at h1
      exact h1
    have hginv_da : DifferentiableAt ℂ g_inv (e' w) := by
      rw [mdifferentiableAt_iff] at hfwd_md
      exact hfwd_md.2.differentiableAt (by simp [range_id])
    have hcomp_id : (g_inv ∘ f) =ᶠ[𝓝 (e z₀)] id := by
      have hopen : IsOpen (e.target ∩ (fun x => ι b₀ (e.symm x)) ⁻¹' e'.source) :=
        ((ι b₀).continuous.comp_continuousOn e.continuousOn_symm).isOpen_inter_preimage
          e.open_target e'.open_source
      have hmem : e z₀ ∈ e.target ∩ (fun x => ι b₀ (e.symm x)) ⁻¹' e'.source :=
        ⟨e.map_source (mem_chart_source ℂ z₀), by
          change ι b₀ (e.symm (e z₀)) ∈ e'.source
          rw [e.left_inv (mem_chart_source ℂ z₀), hw_eq]
          exact mem_chart_source ℂ w⟩
      filter_upwards [hopen.mem_nhds hmem] with x hx
      dsimp only [Function.comp_apply, g_inv, f, id_eq]
      rw [e'.left_inv hx.2]
      change e ((pres.normal (pres.normal.symm (b₀, e.symm x))).2) = x
      rw [Homeomorph.apply_symm_apply, e.right_inv hx.1]
    have hderiv_ne : deriv f (e z₀) ≠ 0 := by
      have hf_at : f (e z₀) = e' w := by
        dsimp only [f]; rw [e.left_inv (mem_chart_source ℂ z₀), hw_eq]
      have hch := HasDerivAt.comp (e z₀) (hf_at ▸ hginv_da.hasDerivAt) hf_da.hasDerivAt
      have hid : deriv (g_inv ∘ f) (e z₀) = 1 := by
        rw [hcomp_id.deriv_eq]; exact deriv_id (e z₀)
      rw [hch.deriv] at hid
      intro h0
      rw [h0, mul_zero] at hid
      exact zero_ne_one hid
    exact localOrientation_of_holomorphic_at (S₁ := AN.riemannSphereSurface)
      (S₂ := pres.marked.curve.surface) (ι b₀) z₀ w hw_eq hΦ_map hf_da hderiv_ne
      isFundamentalClass_sphereFundClass
  rw [fundamentalClass_unique pres.marked.curve.surface hc_N hc_sum]
  dsimp only [c_sum]
  rw [map_sum (homologyMap (g.comp νT) 2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← homologyMap_comp (ι b) (g.comp νT) 2 sphereFundClass]
  exact congrArg (fun f : C(AN.RiemannSphere, X) => homologyMap f 2 sphereFundClass)
    (ContinuousMap.ext fun x => by
      change g (pres.curve (pres.marked.curve.ν (pres.normal.symm (b, x)))) = g (T.curveMk (b, x))
      rw [pres.commute, Homeomorph.apply_symm_apply])

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveFundamentalClass
end

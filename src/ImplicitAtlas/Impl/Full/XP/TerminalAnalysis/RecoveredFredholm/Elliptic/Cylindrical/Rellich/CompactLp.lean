import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.MollifyError
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Cutoff

/-!
`L^p` compactness of a bounded sequence of cut off `W^{1,p}` functions (Evans C.4--C.5, §5.7).

The mollifications at a fixed scale are uniformly bounded and Lipschitz, hence relatively compact
in the continuous functions on the support of the cutoff by Arzela--Ascoli.  Taking all scales at
once in the countable product gives one subsequence along which every mollified sequence converges
uniformly; the uniform mollification error then makes the original sequence Cauchy in `L^p`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

theorem lp_compact_cutoff :
    ∀ {U : Set PlaneCoord} (hU : IsOpen U) (ψ : PlaneCoord → ℝ) (hψ : IsChartTestFunction U ψ)
    {p : ℝ≥0∞} (hp : IsSobolevExponent p) (w : ℕ → PlaneCoord → ℝ)
    (hw : ∀ n, IsChartSobolev U 1 p (w n))
    (hb : ∃ B : ℝ, ∀ n, chartSobolevNorm U 1 p (fun x => ψ x * w n x) ≤ B),
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      eLpNorm (fun x => ψ x * (w (v i) x - w (v j) x)) p (volume.restrict U) <
        ENNReal.ofReal δ := by
  intro U hU ψ hψ p hp w hw hb
  obtain ⟨B, hB⟩ := hb
  obtain ⟨h, hh⟩ : ∃ h : ℕ → PlaneCoord → ℝ, h = fun n x => ψ x * w n x := ⟨_, rfl⟩
  have hK : IsCompact (tsupport ψ) := hψ.2.1
  have hKU : tsupport ψ ⊆ U := hψ.2.2
  have hKm : MeasurableSet (tsupport ψ) := hK.measurableSet
  have hh0 : ∀ n, ∀ x ∉ tsupport ψ, h n x = 0 := fun n x hx => by
    rw [hh]
    show ψ x * w n x = 0
    rw [image_eq_zero_of_nmem_tsupport hx, zero_mul]
  obtain ⟨_, hcut⟩ := chartSobolevNorm_cutoff_le_core U hU ψ hψ.1 hψ.2.1 hψ.2.2
    (le_refl 1) hp
  have hhs : ∀ n, IsChartSobolev U 1 p (h n) := fun n => by
    rw [hh]
    exact (hcut _ (hw n)).1
  obtain ⟨B', hB'0, hB'⟩ : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ n, chartSobolevNorm U 1 p (h n) ≤ B' :=
    ⟨max B 0, le_max_right _ _, fun n => by
      rw [hh]
      exact (hB n).trans (le_max_left _ _)⟩
  obtain ⟨ε₀, hε₀, C, hC, herr⟩ := mollify_error_le hU hK hKU hp
  obtain ⟨ε₀', hε₀', hlipm⟩ := mollify_lipschitz hU hK hKU hp
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun m : ℕ => min ε₀ ε₀' / (m + 2) := ⟨_, rfl⟩
  have hmin : 0 < min ε₀ ε₀' := lt_min hε₀ hε₀'
  have hεpos : ∀ m, 0 < ε m := fun m => by
    rw [hε]
    positivity
  have hεlt : ∀ m, ε m < min ε₀ ε₀' := fun m => by
    rw [hε]
    refine div_lt_self hmin ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hL : ∀ m : ℕ, ∃ L : ℝ≥0, ∀ n,
      (∀ x, |mollify U (ε m) (h n) x| ≤ L) ∧
      LipschitzWith L (fun x => mollify U (ε m) (h n) x) := by
    intro m
    obtain ⟨L, hL0, hL⟩ := hlipm (ε m) ⟨hεpos m, (hεlt m).trans_le (min_le_right _ _)⟩
    have hLB : 0 ≤ L * B' := mul_nonneg hL0.le hB'0
    refine ⟨⟨L * B', hLB⟩, fun n => ?_⟩
    obtain ⟨hbd, hl⟩ := hL (h n) (hhs n) (hh0 n)
    refine ⟨fun x => (hbd x).trans (mul_le_mul_of_nonneg_left (hB' n) hL0.le),
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq, dist_eq_norm]
    exact (hl x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB' n) hL0.le) (norm_nonneg _))
  choose L hL using hL
  have : CompactSpace (tsupport ψ) := isCompact_iff_compactSpace.1 hK
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → (tsupport ψ →ᵇ ℝ),
      ∀ m n (x : tsupport ψ), G m n x = mollify U (ε m) (h n) x.1 :=
    ⟨fun m n => BoundedContinuousFunction.mkOfCompact
      ⟨fun x => mollify U (ε m) (h n) x.1, (hL m n).2.continuous.comp continuous_subtype_val⟩,
      fun _ _ _ => rfl⟩
  have hcpt : ∀ m, IsCompact (closure (range (G m))) := by
    intro m
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-(L m : ℝ)) (L m)) isCompact_Icc
      (range (G m)) ?_ ?_
    · rintro f x ⟨n, rfl⟩
      rw [hG]
      exact abs_le.1 ((hL m n).1 _)
    · refine (Metric.uniformEquicontinuous_of_continuity_modulus (fun r => (L m : ℝ) * r) ?_
        _ fun x y f => ?_).equicontinuous
      · have := (continuous_const.mul continuous_id : Continuous fun r : ℝ => (L m : ℝ) * r).tendsto 0
        rwa [mul_zero] at this
      obtain ⟨n, hn⟩ := f.2
      rw [← hn, hG, hG]
      exact (hL m n).2.dist_le_mul x.1 y.1
  obtain ⟨a, _, v, hv, hlim⟩ := (isCompact_univ_pi hcpt).tendsto_subseq
    (x := fun n m => G m n) (fun n m _ => subset_closure (mem_range_self n))
  refine ⟨v, hv, fun δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * (C * min ε₀ ε₀' * B') / δ)
  have hsmall : C * ε m * B' ≤ δ / 3 := by
    have h2 : (0 : ℝ) < m + 2 := by positivity
    have h1 : 3 * (C * min ε₀ ε₀' * B') < (m + 2) * δ := by
      rw [div_lt_iff₀ hδ] at hm
      nlinarith
    have e : C * ε m * B' = C * min ε₀ ε₀' * B' / (m + 2) := by
      rw [hε]
      ring
    rw [e, div_le_iff₀ h2]
    linarith
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ≥0∞, V = (volume.restrict (tsupport ψ)) univ ^ p.toReal⁻¹ :=
    ⟨_, rfl⟩
  have hVt : V ≠ ∞ := by
    rw [hVdef, Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      hK.measure_lt_top.ne
  have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / (6 * (V.toReal + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    positivity
  have hcau : CauchySeq fun i => G m (v i) := by
    have := tendsto_pi_nhds.1 hlim m
    exact this.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcau η hη
  refine ⟨N, fun i j hi hj => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → PlaneCoord → ℝ, g = fun n x => mollify U (ε m) (h n) x := ⟨_, rfl⟩
  have hμ : volume.restrict (tsupport ψ) ≤ volume.restrict U := Measure.restrict_mono hKU le_rfl
  have hhm : ∀ n, AEStronglyMeasurable (h n) (volume.restrict (tsupport ψ)) := fun n => by
    obtain ⟨F, hF⟩ := hhs n
    have h00 := hF (0, 0) (by decide)
    have hae : h n =ᵐ[volume.restrict U] F (0, 0) := h00.1
    exact (h00.2.1.congr hae.symm).mono_measure hμ
  have hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (tsupport ψ)) := fun n => by
    rw [hg]
    exact (hL m n).2.continuous.aestronglyMeasurable
  have herrK : ∀ n, eLpNorm (g n - h n) p (volume.restrict (tsupport ψ)) ≤
      ENNReal.ofReal (δ / 3) := by
    intro n
    refine (eLpNorm_mono_measure _ hμ).trans ?_
    have h1 := herr (h n) (hhs n) (hh0 n) (ε m) ⟨hεpos m, (hεlt m).trans_le (min_le_left _ _)⟩
    rw [hg]
    refine h1.trans ?_
    have hCε : 0 ≤ C * ε m := mul_nonneg hC.le (hεpos m).le
    refine (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hB' n)) _).trans ?_
    rw [← ENNReal.ofReal_mul hCε]
    exact ENNReal.ofReal_le_ofReal hsmall
  have hmid : eLpNorm (g (v i) - g (v j)) p (volume.restrict (tsupport ψ)) ≤
      ENNReal.ofReal (δ / 6) := by
    have hbd : ∀ᵐ x ∂(volume.restrict (tsupport ψ)), ‖(g (v i) - g (v j)) x‖ ≤ η := by
      refine ae_restrict_of_forall_mem hKm fun x hx => ?_
      have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := G m (v i)) (g := G m (v j))
        (⟨x, hx⟩ : tsupport ψ)
      rw [hG, hG, dist_eq_norm] at h1
      rw [hg]
      exact h1.trans (hN i hi j hj).le
    refine (eLpNorm_le_of_ae_bound hbd).trans ?_
    rw [← hVdef]
    have h1 : V ≤ ENNReal.ofReal (V.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hVt]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (mul_le_mul_right' h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have : V.toReal + 1 ≠ 0 := by positivity
    rw [hηdef]
    field_simp
    ring
  have e : (fun x => ψ x * (w (v i) x - w (v j) x)) = h (v i) - h (v j) := by
    funext x
    rw [hh]
    show _ = ψ x * w (v i) x - ψ x * w (v j) x
    ring
  have hind : (tsupport ψ).indicator (h (v i) - h (v j)) = h (v i) - h (v j) :=
    indicator_eq_self.2 fun x hx => by_contra fun hxK => hx (by
      show h (v i) x - h (v j) x = 0
      rw [hh0 _ x hxK, hh0 _ x hxK, sub_zero])
  have hres : eLpNorm (h (v i) - h (v j)) p (volume.restrict U) =
      eLpNorm (h (v i) - h (v j)) p (volume.restrict (tsupport ψ)) := by
    conv_lhs => rw [← hind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hKm, Measure.restrict_restrict_of_subset hKU]
  have hdec : h (v i) - h (v j) =
      -(g (v i) - h (v i)) + (g (v i) - g (v j)) + (g (v j) - h (v j)) := by
    abel
  have m1 := (hgm (v i)).sub (hhm (v i))
  have m2 := (hgm (v i)).sub (hgm (v j))
  have m3 := (hgm (v j)).sub (hhm (v j))
  have hsum : eLpNorm (h (v i) - h (v j)) p (volume.restrict (tsupport ψ)) ≤
      ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 3) := by
    rw [hdec]
    refine (eLpNorm_add_le (m1.neg.add m2) m3 hp.1.le).trans (add_le_add ?_ (herrK _))
    refine (eLpNorm_add_le m1.neg m2 hp.1.le).trans (add_le_add ?_ hmid)
    rw [eLpNorm_neg]
    exact herrK _
  rw [e, hres]
  refine hsum.trans_lt ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff hδ]
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

end

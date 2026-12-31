import Mathlib

/-! Rigidity of a continuous finite matching of linear observations. -/
noncomputable section
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A radial estimate at every point (with radius depending on the point)
propagates along a compact segment. -/
private theorem propagate {U : Type} [NormedAddCommGroup U]
    (c : ℝ) (p : ℝ → U) (hc : Continuous p)
    (h : ∀ t, ∀ᶠ s in 𝓝 t, t ≤ s → ‖p s - p t‖ ≤ (s - t) * c) :
    ‖p 1 - p 0‖ ≤ c := by
  let S := Icc (0 : ℝ) 1 ∩ {t | ‖p t - p 0‖ ≤ t * c}
  have hs : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le (hc.sub continuous_const).norm (continuous_id.mul continuous_const))
  have h0 : (0 : ℝ) ∈ S := by simp [S]
  obtain ⟨t, ht, hmax⟩ := hs.exists_isGreatest ⟨0, h0⟩
  have ht1 : t = 1 := by
    by_contra ht'
    have lt := lt_of_le_of_ne ht.1.2 ht'
    have hz : ∀ᶠ s in 𝓝[>] t, t < s ∧ s < 1 ∧ (t ≤ s → ‖p s - p t‖ ≤ (s-t)*c) :=
      (show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin).and ((eventually_lt_nhds lt).and (h t) |>.filter_mono nhdsWithin_le_nhds)
    obtain ⟨s, hts, hs1, hp⟩ := hz.exists
    refine (not_le.mpr hts) (hmax ?_)
    refine ⟨⟨ht.1.1.trans hts.le, hs1.le⟩, ?_⟩
    calc
      ‖p s - p 0‖ ≤ ‖p s - p t‖ + ‖p t - p 0‖ := by simpa only [dist_eq_norm] using dist_triangle (p s) (p t) (p 0)
      _ ≤ (s-t)*c + t*c := add_le_add (hp hts.le) ht.2
      _ = s*c := by ring
  subst t
  simpa using (show ‖p 1 - p 0‖ ≤ 1 * c from ht.2)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → E →L[ℝ] E) (B : κ → E →L[ℝ] E)

private theorem compare_norms (f : E → E) (hf : Continuous f)
    (h : ∀ x j, ∃ i, B j (f x) = A i x) (x y : E) :
    ‖ContinuousLinearMap.pi B (f x - f y)‖ ≤ ‖ContinuousLinearMap.pi A (x - y)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  change ‖B j (f x - f y)‖ ≤ _
  let q (t : ℝ) := y + t • (x - y)
  have hq : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
  let p (t : ℝ) := B j (f (q t))
  have hp : Continuous p := (B j).continuous.comp (hf.comp hq)
  have est : ‖p 1 - p 0‖ ≤ ‖ContinuousLinearMap.pi A (x - y)‖ := by
    apply propagate _ p hp
    intro t
    have same : ∀ᶠ s in 𝓝 t, ∀ i, p s = A i (q s) → p t = A i (q t) := by
      apply eventually_all.mpr
      intro i
      by_cases hi : p t = A i (q t)
      · exact Eventually.of_forall fun _ _ => hi
      · filter_upwards [(isClosed_eq hp ((A i).continuous.comp hq)).isOpen_compl.mem_nhds hi] with s hs he
        exact (hs he).elim
    filter_upwards [same] with s hs hts
    obtain ⟨i, hi⟩ := h (q s) j
    change p s = A i (q s) at hi
    rw [hi, hs i hi, ← map_sub]
    have hsub : q s - q t = (s-t) • (x-y) := by unfold q; rw [add_sub_add_left_eq_sub, sub_smul]
    rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hts)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (ContinuousLinearMap.pi A (x-y)) i)
      (sub_nonneg.mpr hts)
  rw [map_sub]
  simpa [p, q] using est

/-- Equality of finite sets of linear observations determines a linear
transition. This permits repeated observations and changing matchings. -/
theorem rigid [FiniteDimensional ℝ E]
    (ha : Function.Injective (ContinuousLinearMap.pi A))
    (hb : Function.Injective (ContinuousLinearMap.pi B))
    (f : E ≃ E) (hf : Continuous f) (hg : Continuous f.symm) (hz : f 0 = 0)
    (he : ∀ x, range (fun i => A i x) = range (fun j => B j (f x))) :
    ∃ L : E ≃ₗ[ℝ] E, ∀ x, L x = f x := by
  let a := LinearEquiv.ofInjective (ContinuousLinearMap.pi A).toLinearMap ha
  let b := LinearEquiv.ofInjective (ContinuousLinearMap.pi B).toLinearMap hb
  let e := (a.symm.toEquiv.trans f).trans b.toEquiv
  have hdist : ∀ x y, dist (e x) (e y) = dist x y := by
    intro x y
    obtain ⟨x, rfl⟩ := a.surjective x
    obtain ⟨y, rfl⟩ := a.surjective y
    have hxy (z : E) : e (a z) = b (f z) := by simp [e]
    rw [hxy, hxy]
    change dist (ContinuousLinearMap.pi B (f x)) (ContinuousLinearMap.pi B (f y)) =
      dist (ContinuousLinearMap.pi A x) (ContinuousLinearMap.pi A y)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub (ContinuousLinearMap.pi B), ← map_sub (ContinuousLinearMap.pi A)]
    apply le_antisymm
    · apply compare_norms A B f hf _ x y
      intro z j
      obtain ⟨i, hi⟩ := (show B j (f z) ∈ range (fun i => A i z) by rw [he]; exact ⟨j, rfl⟩)
      exact ⟨i, hi.symm⟩
    · have h' : ∀ z i, ∃ j, A i (f.symm z) = B j z := by
        intro z i
        obtain ⟨j, hj⟩ := (show A i (f.symm z) ∈ range (fun j => B j z) by
          rw [← f.apply_symm_apply z] -- use the matching at the inverse point
          simp only [Equiv.symm_apply_apply, ← he]
          exact ⟨i, rfl⟩)
        exact ⟨j, hj.symm⟩
      simpa only [Equiv.symm_apply_apply] using compare_norms B A f.symm hg h' (f x) (f y)
  let w : _ ≃ᵢ _ := ⟨e, Isometry.of_dist_eq hdist⟩
  let L := (a.trans w.toRealLinearIsometryEquiv.toLinearEquiv).trans b.symm
  refine ⟨L, fun x => ?_⟩
  have hw (x : E) : w (a x) = b (f x) := by change e (a x) = _; simp [e]
  have hw0 : w 0 = 0 := by simpa [hz] using hw 0
  change b.symm (w.toRealLinearIsometryEquiv (a x)) = _
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [hw, hw0, sub_zero, b.symm_apply_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition

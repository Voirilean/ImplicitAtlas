import ImplicitAtlas.Specs.Full.EQ.MFPLTriCoreFlags

/-!
# Proof of `EQ_MF_PL_RAY_EXIT` (`RayExit`)

Given a compact set `P ⊆ Euc b` respecting a finite set of affine tests `H`,
and two distinct points `c, x ∈ P` with the same weak sign profile, we show
there is a unique `(t, y) ∈ (0, 1) × P` with `profile H x ⊂ profile H y` and
`x = (1 - t) • c + t • y`.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFPLRayExit

open Set
open scoped Classical
open ImplicitAtlas.Full.EQ.MFPLTriCore

private def ray {b : ℕ} (c x : Euc b) (s : ℝ) : Euc b :=
  (1 - s) • c + s • x

private lemma ray_eq_lineMap {b : ℕ} (c x : Euc b) (s : ℝ) :
    ray c x s = AffineMap.lineMap c x s := by
  rw [ray, AffineMap.lineMap_apply_module]

private lemma affine_ray {b : ℕ} (f : Euc b →ᵃ[ℝ] ℝ) (c x : Euc b) (s : ℝ) :
    f (ray c x s) = (1 - s) * f c + s * f x := by
  rw [ray_eq_lineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  simp [smul_eq_mul]

private lemma ray_one {b : ℕ} (c x : Euc b) : ray c x 1 = x := by
  simp [ray]

private lemma ray_sub_left {b : ℕ} (c x : Euc b) (s : ℝ) :
    ray c x s - c = s • (x - c) := by
  rw [ray, sub_smul, one_smul, smul_sub]
  abel

private lemma ray_inv {b : ℕ} (c x : Euc b) {s : ℝ} (hs : s ≠ 0) :
    (1 - s⁻¹) • c + s⁻¹ • ray c x s = x := by
  rw [ray, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, ← add_assoc, ← add_smul]
  have h0 : 1 - s⁻¹ + s⁻¹ * (1 - s) = 0 := by
    field_simp [hs]
  rw [h0, zero_smul, zero_add]

private lemma eq_ray_inv {b : ℕ} (c x y : Euc b) {t : ℝ} (ht : t ≠ 0)
    (hxy : x = (1 - t) • c + t • y) :
    y = ray c x t⁻¹ := by
  have h1 : t • y = x - (1 - t) • c := by
    rw [hxy, add_sub_cancel_left]
  have h2 : y = t⁻¹ • (x - (1 - t) • c) := by
    rw [← h1, inv_smul_smul₀ ht]
  rw [h2, ray, smul_sub, smul_smul]
  have h3 : -(t⁻¹ * (1 - t)) = 1 - t⁻¹ := by
    field_simp [ht]
  rw [sub_eq_add_neg, ← neg_smul, h3, add_comm]

private lemma exists_gt_of_profile_eq {b : ℕ} (H : Tests b) (c x : Euc b)
    (hcx : profile H c = profile H x) {s : ℝ} (hs1 : 1 ≤ s)
    (hprof : profile H (ray c x s) = profile H x) :
    ∃ s' : ℝ, s < s' ∧ 1 ≤ s' ∧ profile H x ⊆ profile H (ray c x s') := by
  let step : ↥H × Bool → ℝ := fun p =>
    if p.1.val (ray c x s) = 0 then 1
    else |p.1.val (ray c x s)| / (|p.1.val x - p.1.val c| + 1)
  have hstep_pos : ∀ p, 0 < step p := by
    intro p
    dsimp [step]
    split_ifs with h0
    · norm_num
    · exact div_pos (abs_pos.mpr h0) (by positivity)
  let vals : Finset ℝ := insert 1 (Finset.univ.image step)
  have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := vals.min' hvals_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · norm_num
    · rcases Finset.mem_image.mp hr' with ⟨p, _, rfl⟩
      exact hstep_pos p
  have hδ_le : ∀ p, δ ≤ step p := fun p =>
    Finset.min'_le vals (step p)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem step (Finset.mem_univ p)))
  refine ⟨s + δ, by linarith, by linarith, fun p hp => ?_⟩
  set f : Euc b →ᵃ[ℝ] ℝ := p.1.val
  have hfs_eq : f (ray c x (s + δ)) = f (ray c x s) + δ * (f x - f c) := by
    rw [affine_ray, affine_ray]
    ring
  by_cases h0 : f (ray c x s) = 0
  · have hmemT : (p.1, true) ∈ profile H (ray c x s) := by simp [profile, f, h0]
    have hmemF : (p.1, false) ∈ profile H (ray c x s) := by simp [profile, f, h0]
    rw [hprof] at hmemT hmemF
    have hfx : f x = 0 := le_antisymm (by simpa [profile, f] using hmemF)
      (by simpa [profile, f] using hmemT)
    rw [← hcx] at hmemT hmemF
    have hfc : f c = 0 := le_antisymm (by simpa [profile, f] using hmemF)
      (by simpa [profile, f] using hmemT)
    have hval : f (ray c x (s + δ)) = 0 := by
      rw [hfs_eq, h0, hfx, hfc]
      ring
    cases hb : p.2 <;> simp [profile, f, hb, hval]
  · have hle : δ ≤ |f (ray c x s)| / (|f x - f c| + 1) := by
      have := hδ_le p
      simpa [step, f, h0] using this
    have hdenom : 0 < |f x - f c| + 1 := by positivity
    have habs_bound : δ * |f x - f c| ≤ |f (ray c x s)| := by
      have h1 : δ * (|f x - f c| + 1) ≤ |f (ray c x s)| := (le_div_iff₀ hdenom).mp hle
      nlinarith [abs_nonneg (f x - f c)]
    have hprod_le : |δ * (f x - f c)| ≤ |f (ray c x s)| := by
      rw [abs_mul, abs_of_pos hδ_pos]
      exact habs_bound
    have hp_s : p ∈ profile H (ray c x s) := by
      rw [hprof]
      exact hp
    cases hb : p.2
    · have hneg : f (ray c x s) ≤ 0 := by simpa [profile, f, hb] using hp_s
      have habs : |f (ray c x s)| = -f (ray c x s) := abs_of_nonpos hneg
      have hupper : δ * (f x - f c) ≤ -f (ray c x s) :=
        (le_abs_self _).trans (hprod_le.trans_eq habs)
      simp only [profile, f, hb, Bool.false_eq_true, ↓reduceIte, mem_setOf_eq]
      linarith [hfs_eq, hupper]
    · have hpos : 0 ≤ f (ray c x s) := by simpa [profile, f, hb] using hp_s
      have habs : |f (ray c x s)| = f (ray c x s) := abs_of_nonneg hpos
      have hlower : -f (ray c x s) ≤ δ * (f x - f c) := by
        have := (neg_le_abs (δ * (f x - f c))).trans (hprod_le.trans_eq habs)
        linarith
      simp only [profile, f, hb, ↓reduceIte, mem_setOf_eq]
      linarith [hfs_eq, hlower]

theorem proved : RayExit := by
  intro b H P hP hR x hx c hc hcx hne
  let S : Set ℝ := { s : ℝ | 1 ≤ s ∧ profile H x ⊆ profile H (ray c x s) }
  have h1_mem : (1 : ℝ) ∈ S := ⟨le_rfl, by rw [ray_one]⟩
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_closed : IsClosed S := by
    have hEq : S = Ici (1 : ℝ) ∩ ⋂ p ∈ profile H x,
        { s : ℝ | p ∈ profile H (ray c x s) } := by
      ext s
      simp [S, subset_def]
    rw [hEq]
    refine isClosed_Ici.inter (isClosed_biInter fun p _ => ?_)
    have hcont : Continuous (fun s : ℝ => p.1.val (ray c x s)) := by
      have hfun : (fun s : ℝ => p.1.val (ray c x s)) =
          fun s : ℝ => (1 - s) * p.1.val c + s * p.1.val x :=
        funext fun s => affine_ray p.1.val c x s
      rw [hfun]
      fun_prop
    cases hb : p.2
    · simpa [profile, hb] using isClosed_le hcont continuous_const
    · simpa [profile, hb] using isClosed_le continuous_const hcont
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hRball⟩ := hP.isBounded.subset_closedBall (0 : Euc b)
    refine ⟨(R + ‖c‖) / ‖x - c‖, fun s hs => ?_⟩
    have hpos : 0 < ‖x - c‖ := norm_sub_pos_iff.mpr hne
    have hmemP : ray c x s ∈ P := hR x hx (ray c x s) hs.2
    have hleR : ‖ray c x s‖ ≤ R := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hRball hmemP)
    have hnorm : ‖ray c x s - c‖ ≤ R + ‖c‖ :=
      (norm_sub_le _ _).trans (add_le_add_right hleR _)
    have hraynorm : ‖ray c x s - c‖ = s * ‖x - c‖ := by
      rw [ray_sub_left, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
    rw [hraynorm] at hnorm
    exact (le_div_iff₀ hpos).mpr hnorm
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have h1_lt_s₀ : 1 < s₀ := by
    obtain ⟨s', hs'gt, hs'1, hs'sub⟩ :=
      exists_gt_of_profile_eq H c x hcx le_rfl (by rw [ray_one])
    exact lt_of_lt_of_le hs'gt (le_csSup hS_bdd ⟨hs'1, hs'sub⟩)
  have hs₀_strict : profile H x ⊂ profile H (ray c x s₀) := by
    refine ssubset_iff_subset_ne.mpr ⟨hs₀_mem.2, fun heq => ?_⟩
    obtain ⟨s', hs'gt, hs'1, hs'sub⟩ :=
      exists_gt_of_profile_eq H c x hcx hs₀_mem.1 heq.symm
    exact not_lt_of_ge (le_csSup hS_bdd ⟨hs'1, hs'sub⟩) hs'gt
  have hs₀_pos : 0 < s₀ := by linarith
  refine ⟨(s₀⁻¹, ray c x s₀),
    ⟨⟨inv_pos.mpr hs₀_pos, inv_lt_one_of_one_lt₀ h1_lt_s₀⟩,
     hR x hx (ray c x s₀) hs₀_mem.2,
     hs₀_strict,
     (ray_inv c x hs₀_pos.ne').symm⟩, ?_⟩
  rintro ⟨t', y'⟩ ⟨⟨ht'0, ht'1⟩, _, hstrict', hxy'⟩
  have hy'_eq : y' = ray c x t'⁻¹ := eq_ray_inv c x y' ht'0.ne' hxy'
  set s' : ℝ := t'⁻¹
  have h1_lt_s' : 1 < s' := one_lt_inv₀ ht'0 |>.mpr ht'1
  have hs'_mem : s' ∈ S := ⟨h1_lt_s'.le, hy'_eq ▸ hstrict'.subset⟩
  have hs'_le : s' ≤ s₀ := le_csSup hS_bdd hs'_mem
  have hs'_eq : s' = s₀ := by
    by_contra hne_s
    have hs'_lt : s' < s₀ := lt_of_le_of_ne hs'_le hne_s
    obtain ⟨p, hp_s', hp_nx⟩ := exists_of_ssubset (hy'_eq ▸ hstrict')
    set f : Euc b →ᵃ[ℝ] ℝ := p.1.val
    have hdiff_s' : f (ray c x s') - f x = (s' - 1) * (f x - f c) := by
      rw [affine_ray]
      ring
    have hdiff_s₀ : f (ray c x s₀) - f (ray c x s') = (s₀ - s') * (f x - f c) := by
      rw [affine_ray, affine_ray]
      ring
    cases hb : p.2
    · have hfs'_le : f (ray c x s') ≤ 0 := by simpa [profile, f, hb] using hp_s'
      have hfx_pos : 0 < f x := by
        by_contra hle
        exact hp_nx (by simpa [profile, f, hb] using not_lt.mp hle)
      have hslope_neg : f x - f c < 0 := by
        nlinarith [hdiff_s', hfs'_le, hfx_pos, h1_lt_s']
      have hfs₀_neg : f (ray c x s₀) < 0 := by
        nlinarith [hdiff_s₀, hfs'_le, hslope_neg, hs'_lt]
      have hmemT : (p.1, true) ∈ profile H x := by
        simp [profile, f, hfx_pos.le]
      have hfs₀_nonneg : 0 ≤ f (ray c x s₀) := by
        simpa [profile, f] using hs₀_mem.2 hmemT
      linarith
    · have hfs'_nonneg : 0 ≤ f (ray c x s') := by simpa [profile, f, hb] using hp_s'
      have hfx_neg : f x < 0 := by
        by_contra hge
        exact hp_nx (by simpa [profile, f, hb] using not_lt.mp hge)
      have hslope_pos : 0 < f x - f c := by
        nlinarith [hdiff_s', hfs'_nonneg, hfx_neg, h1_lt_s']
      have hfs₀_pos : 0 < f (ray c x s₀) := by
        nlinarith [hdiff_s₀, hfs'_nonneg, hslope_pos, hs'_lt]
      have hmemF : (p.1, false) ∈ profile H x := by
        simp [profile, f, hfx_neg.le]
      have hfs₀_nonpos : f (ray c x s₀) ≤ 0 := by
        simpa [profile, f] using hs₀_mem.2 hmemF
      linarith
  have ht'_eq : t' = s₀⁻¹ := by
    rw [← hs'_eq]
    exact (inv_inv t').symm
  exact Prod.ext ht'_eq (by rw [hy'_eq, hs'_eq])

end ImplicitAtlas.Full.EQ.MFPLRayExit

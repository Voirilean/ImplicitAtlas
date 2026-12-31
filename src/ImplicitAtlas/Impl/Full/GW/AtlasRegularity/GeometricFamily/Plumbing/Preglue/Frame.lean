import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Local

/-! A moving frame of the pulled back tangent bundle over the open disk of
radius two, obtained by transporting along the tube.  The identity is joined
to a constant map through an exhaustion by radial maps, each step being cut
into short straight segments. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

set_option maxHeartbeats 1000000

def rad (k : ℕ) : ℝ := 2 - 1 / ((k:ℝ) + 1)

theorem rad_lt_two (k : ℕ) : rad k < 2 := by
  have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
  unfold rad; linarith

theorem one_le_rad (k : ℕ) : 1 ≤ rad k := by
  have : 1 / ((k:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  unfold rad; linarith

theorem rad_lt {k l : ℕ} (h : k < l) : rad k < rad l := by
  have : 1 / ((l:ℝ) + 1) < 1 / ((k:ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (k:ℝ) < l := by exact_mod_cast h
    linarith
  unfold rad; linarith

theorem rad_le {k l : ℕ} (h : k ≤ l) : rad k ≤ rad l := by
  rcases h.lt_or_eq with h | h
  · exact (rad_lt h).le
  · rw [h]

/-- Radial maps of the plane which exhaust the disk of radius two. -/
def radial : ℕ → PlaneCoord → PlaneCoord
  | 0, _ => 0
  | (k+1), z => Real.smoothTransition
      ((rad (k+1) ^ 2 - ‖z‖ ^ 2) / (rad (k+1) ^ 2 - rad k ^ 2)) • z

theorem radial_smooth (k : ℕ) : ContDiff ℝ ∞ (radial k) := by
  cases k with
  | zero => exact contDiff_const
  | succ k =>
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)).smul contDiff_id

theorem rad_sq_lt (k : ℕ) : rad k ^ 2 < rad (k+1) ^ 2 := by
  have h1 := one_le_rad k
  have h2 := rad_lt (Nat.lt_succ_self k)
  exact pow_lt_pow_left₀ h2 (by linarith) two_ne_zero

theorem radial_norm (k : ℕ) (z : PlaneCoord) : ‖radial k z‖ ≤ rad k := by
  cases k with
  | zero =>
    have := one_le_rad 0
    simp only [radial, norm_zero]; linarith
  | succ k =>
    have h1 := one_le_rad (k+1)
    have hd : 0 < rad (k+1) ^ 2 - rad k ^ 2 := sub_pos.mpr (rad_sq_lt k)
    simp only [radial]
    by_cases hz : ‖z‖ ≤ rad (k+1)
    · rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      calc _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)
        _ ≤ _ := by rwa [one_mul]
    · rw [Real.smoothTransition.zero_of_nonpos, zero_smul, norm_zero]
      · linarith
      · apply div_nonpos_of_nonpos_of_nonneg _ hd.le
        have : rad (k+1) ^ 2 ≤ ‖z‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) (le_of_not_le hz) 2
        linarith

theorem radial_id {k : ℕ} {z : PlaneCoord} (h : ‖z‖ ≤ rad k) : radial (k+1) z = z := by
  have hd : 0 < rad (k+1) ^ 2 - rad k ^ 2 := sub_pos.mpr (rad_sq_lt k)
  simp only [radial]
  rw [Real.smoothTransition.one_of_one_le, one_smul]
  rw [le_div_iff₀ hd, one_mul]
  have : ‖z‖ ^ 2 ≤ rad k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

theorem rad_exhausts {z : PlaneCoord} (hz : z ∈ disk 2) : ∃ k, ‖z‖ < rad k := by
  have hz' : ‖z‖ < 2 := mem_ball_zero_iff.mp hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0:ℝ) < 2 - ‖z‖ by linarith)
  exact ⟨n, by unfold rad; linarith⟩

theorem closedBall_rad_subset (k : ℕ) : Metric.closedBall (0:PlaneCoord) (rad k) ⊆ disk 2 :=
  Metric.closedBall_subset_ball (rad_lt_two k)

section
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
  [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]

/-- Points of a compact disk which are close have images in a fixed open
neighbourhood of the diagonal. -/
theorem near_diagonal {target : Set (X × X)} (htarget : IsOpen target)
    (hdiag : ∀ x, (x,x) ∈ target) {u : PlaneCoord → X} (hu : ContinuousOn u (disk 2)) (k : ℕ) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall (0:PlaneCoord) (rad k),
      ∀ y ∈ Metric.closedBall (0:PlaneCoord) (rad k), dist x y < δ → (u x, u y) ∈ target := by
  by_contra hc
  push_neg at hc
  choose x hx y hy hd ht using fun n : ℕ => hc (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨x0, hx0, φ, hφ, hlim⟩ := (isCompact_closedBall (0:PlaneCoord) (rad k)).tendsto_subseq hx
  have hlim' : Tendsto (y ∘ φ) atTop (𝓝 x0) := by
    refine hlim.congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (hd (φ n)).le.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (n:ℝ) ≤ φ n := by exact_mod_cast hφ.le_apply
    linarith
  have hx0' : x0 ∈ disk 2 := closedBall_rad_subset k hx0
  have hcu : ContinuousAt u x0 := hu.continuousAt (Metric.isOpen_ball.mem_nhds hx0')
  have h2 : Tendsto (fun n => (u (x (φ n)), u (y (φ n)))) atTop (𝓝 (u x0, u x0)) :=
    (hcu.tendsto.comp hlim).prod_mk_nhds (hcu.tendsto.comp hlim')
  obtain ⟨n, hn⟩ := (h2.eventually (htarget.mem_nhds (hdiag (u x0)))).exists
  exact ht (φ n) hn

theorem frame_exists (pt : X → X → V ≃ₗ[ℝ] V) (target : Set (X × X))
    (htarget : IsOpen target) (hdiag : ∀ x, (x,x) ∈ target)
    (hpt : ContMDiffOn (𝓘(ℝ,V).tangent.prod 𝓘(ℝ,V)) 𝓘(ℝ,V).tangent ∞
      (fun t : TangentBundle 𝓘(ℝ,V) X × X =>
        (⟨t.2, pt t.1.1 t.2 t.1.2⟩ : TangentBundle 𝓘(ℝ,V) X))
      {t | (t.1.1,t.2) ∈ target})
    (hid : ∀ x v, pt x x v = v)
    (u : PlaneCoord → X) (hu : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,V) ∞ u (disk 2)) :
    ∃ F : PlaneCoord → V ≃ₗ[ℝ] V,
      ContMDiffOn 𝓘(ℝ,PlaneCoord × V) 𝓘(ℝ,V).tangent ∞
        (fun t : PlaneCoord × V => (⟨u t.1, F t.1 t.2⟩ : TangentBundle 𝓘(ℝ,V) X))
        (disk 2 ×ˢ univ) := by
  classical
  set Framed : (PlaneCoord → PlaneCoord) → (PlaneCoord → V ≃ₗ[ℝ] V) → Prop := fun a F =>
    ContMDiffOn 𝓘(ℝ,PlaneCoord × V) 𝓘(ℝ,V).tangent ∞
      (fun t : PlaneCoord × V => (⟨u (a t.1), F t.1 t.2⟩ : TangentBundle 𝓘(ℝ,V) X))
      (disk 2 ×ˢ univ) with hFramed
  have step : ∀ (a b : PlaneCoord → PlaneCoord) (F : PlaneCoord → V ≃ₗ[ℝ] V),
      ContDiff ℝ ∞ b → (∀ z ∈ disk 2, b z ∈ disk 2) → Framed a F →
      (∀ z ∈ disk 2, (u (a z), u (b z)) ∈ target) →
      Framed b (fun z => (F z).trans (pt (u (a z)) (u (b z)))) := by
    intro a b F hb hb2 hF htar
    have h1 : ContMDiffOn 𝓘(ℝ,PlaneCoord × V) 𝓘(ℝ,V) ∞ (fun t : PlaneCoord × V => u (b t.1))
        (disk 2 ×ˢ univ) :=
      hu.comp ((hb.comp contDiff_fst).contMDiff.contMDiffOn) (fun t ht => hb2 t.1 ht.1)
    exact hpt.comp (hF.prod_mk h1) (fun t ht => htar t.1 ht.1)
  have next : ∀ (k : ℕ) (F : PlaneCoord → V ≃ₗ[ℝ] V), Framed (radial k) F →
      ∃ F' : PlaneCoord → V ≃ₗ[ℝ] V, Framed (radial (k+1)) F' ∧
        ∀ z, radial k z = radial (k+1) z → F' z = F z := by
    intro k F hF
    obtain ⟨δ, hδ, hnear⟩ := near_diagonal htarget hdiag hu.continuousOn (k+1)
    obtain ⟨n, hn⟩ := exists_nat_gt (4/δ)
    have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
    set c : ℕ → PlaneCoord → PlaneCoord :=
      fun i z => radial k z + ((i:ℝ)/n) • (radial (k+1) z - radial k z) with hc
    have hcs (i : ℕ) : ContDiff ℝ ∞ (c i) :=
      (radial_smooth k).add (((radial_smooth (k+1)).sub (radial_smooth k)).const_smul _)
    have hcm : ∀ i ≤ n, ∀ z, c i z ∈ Metric.closedBall (0:PlaneCoord) (rad (k+1)) := by
      intro i hi z
      refine (convex_closedBall (0:PlaneCoord) (rad (k+1))).add_smul_sub_mem ?_ ?_ ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        exact (radial_norm k z).trans (rad_le (Nat.le_succ k))
      · rw [mem_closedBall_zero_iff]
        exact radial_norm (k+1) z
      · positivity
      · rw [div_le_one hn0]; exact_mod_cast hi
    have hcd : ∀ i z, dist (c i z) (c (i+1) z) < δ := by
      intro i z
      have h1 : c (i+1) z - c i z = ((1:ℝ)/n) • (radial (k+1) z - radial k z) := by
        simp only [hc]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        push_cast
        ring
      rw [dist_comm, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖radial (k+1) z - radial k z‖ ≤ 4 := by
        have := radial_norm (k+1) z
        have := radial_norm k z
        have := rad_lt_two k
        have := rad_lt_two (k+1)
        exact (norm_sub_le _ _).trans (by linarith)
      have h3 : 4 < n * δ := by rwa [div_lt_iff₀ hδ] at hn
      calc (1:ℝ)/n * ‖radial (k+1) z - radial k z‖ ≤ 1/n * 4 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < δ := by
            rw [one_div_mul_eq_div, div_lt_iff₀ hn0, mul_comm]; exact h3
    have key : ∀ i ≤ n, ∃ G : PlaneCoord → V ≃ₗ[ℝ] V, Framed (c i) G ∧
        ∀ z, radial k z = radial (k+1) z → G z = F z := by
      intro i
      induction i with
      | zero =>
        intro _
        have h0 : c 0 = radial k := by
          funext z; simp [hc]
        exact ⟨F, by rw [h0]; exact hF, fun _ _ => rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨G, hG, hGF⟩ := ih (Nat.le_of_succ_le hi)
        refine ⟨fun z => (G z).trans (pt (u (c i z)) (u (c (i+1) z))),
          step (c i) (c (i+1)) G (hcs _)
          (fun z _ => closedBall_rad_subset _ (hcm _ hi z)) hG
          (fun z _ => hnear _ (hcm i (Nat.le_of_succ_le hi) z) _ (hcm _ hi z) (hcd i z)), ?_⟩
        intro z hz
        have h1 (j : ℕ) : c j z = radial k z := by
          simp only [hc, ← hz, sub_self, smul_zero, add_zero]
        apply LinearEquiv.ext
        intro v
        rw [LinearEquiv.trans_apply, h1, h1, hid, hGF z hz]
    have hcn : c n = radial (k+1) := by
      funext z
      simp only [hc, div_self hn0.ne', one_smul, add_sub_cancel]
    obtain ⟨G, hG, hGF⟩ := key n le_rfl
    exact ⟨G, hcn ▸ hG, hGF⟩
  choose! nx hnx1 hnx2 using next
  set Fs : ℕ → PlaneCoord → V ≃ₗ[ℝ] V :=
    fun k => Nat.rec (motive := fun _ => PlaneCoord → V ≃ₗ[ℝ] V)
      (fun _ => LinearEquiv.refl ℝ V) (fun k F => nx k F) k with hFsdef
  have hFs : ∀ k, Framed (radial k) (Fs k) := by
    intro k
    induction k with
    | zero =>
      intro t _
      apply ContMDiffAt.contMDiffWithinAt
      exact (fibre_iff (E := PlaneCoord × V) (M := PlaneCoord × V) (u 0)
        (fun t : PlaneCoord × V => t.2) t).mpr contDiff_snd.contMDiff.contMDiffAt
    | succ k ih => exact hnx1 k _ ih
  have hstable : ∀ z k, ‖z‖ < rad k → ∀ m, k+1 ≤ m → Fs m z = Fs (k+1) z := by
    intro z k hz m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
      have h1 : radial (m'+1) z = z :=
        radial_id (hz.le.trans (rad_le (by omega)))
      have h2 : radial (m'+1+1) z = z :=
        radial_id (hz.le.trans (rad_le (by omega)))
      rw [← ih]
      exact hnx2 (m'+1) _ (hFs _) z (h1.trans h2.symm)
  set F : PlaneCoord → V ≃ₗ[ℝ] V :=
    fun z => if h : ∃ k, ‖z‖ < rad k then Fs (Nat.find h + 1) z else LinearEquiv.refl ℝ V
    with hF
  have hFeq : ∀ z K, ‖z‖ < rad K → F z = Fs (K+1) z := by
    intro z K hz
    have h : ∃ k, ‖z‖ < rad k := ⟨K, hz⟩
    simp only [hF, dif_pos h]
    exact (hstable z _ (Nat.find_spec h) (K+1)
      (Nat.succ_le_succ (Nat.find_min' h hz))).symm
  refine ⟨F, fun t ht => ?_⟩
  obtain ⟨K, hK⟩ := rad_exhausts ht.1
  have ho : IsOpen (Metric.ball (0:PlaneCoord) (rad K) ×ˢ (univ : Set V)) :=
    Metric.isOpen_ball.prod isOpen_univ
  have htm : t ∈ Metric.ball (0:PlaneCoord) (rad K) ×ˢ (univ : Set V) :=
    ⟨mem_ball_zero_iff.mpr hK, mem_univ _⟩
  have hbig : (disk 2 ×ˢ (univ : Set V)) ∈ 𝓝 t :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ht
  have h1 := (hFs (K+1)).contMDiffAt hbig
  apply ContMDiffAt.contMDiffWithinAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds htm] with s hs
  have hs' : ‖s.1‖ < rad K := mem_ball_zero_iff.mp hs.1
  rw [radial_id hs'.le, hFeq s.1 K hs']
end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

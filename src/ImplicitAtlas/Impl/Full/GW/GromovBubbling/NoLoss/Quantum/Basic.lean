import ImplicitAtlas.Specs.Full.GW.GromovConcentration
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Basic
import Batteries.Tactic.OpenPrivate

/-!
# Quantization of concentrating energy

McDuff–Salamon, proof of Theorem 5.3.1. Every point of the universal curve has finitely many
holomorphic annular charts (punctured discs at smooth points and at nodes, long annuli where a
node is smoothed). Energy below the threshold of the long-cylinder estimate decays toward the
point, so the energy concentrating there is zero.
-/
noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck

open private stableRange_of_isStable from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

/-- The annulus `c / r < |z| < r`; for `c = 0` it is a punctured disc. -/
def annulus (c r : ℝ) : Set ℂ := {z | c / r < ‖z‖ ∧ ‖z‖ < r}

theorem mem_annulus {c r : ℝ} {z : ℂ} : z ∈ annulus c r ↔ c / r < ‖z‖ ∧ ‖z‖ < r := Iff.rfl

theorem isOpen_annulus (c r : ℝ) : IsOpen (annulus c r) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem annulus_mono {c r ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (h : ρ ≤ r) :
    annulus c ρ ⊆ annulus c r := fun _ hz =>
  ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hc hρ h) hz.1, lt_of_lt_of_le hz.2 h⟩

/-- A chart of the fibre over `b` on an annulus, with image in `O`. -/
structure Piece {g m : ℕ} (P : CurvePatch g m) (O : Set P.T) (b : P.B) (r : ℝ) where
  c : ℝ
  c_nonneg : 0 ≤ c
  Ψ : ℂ → P.T
  smooth : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω Ψ (annulus c r)
  inj : Set.InjOn Ψ (annulus c r)
  mem : ∀ z ∈ annulus c r, P.F.proj (Ψ z) = b ∧ Ψ z ∈ NodalSmooth P ∧ Ψ z ∈ O

/-- Every point of the total space of a patch has a basis of neighbourhoods whose intersection
with each nearby fibre is covered, up to finitely many points, by two annular charts. -/
theorem local_pieces {g m : ℕ} (P : CurvePatch g m) (hP : CurvePatchHolomorphic P)
    (hsr : stableRange g m) (y0 : P.T) (O : Set P.T) (hO : IsOpen O) (hy0 : y0 ∈ O) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∃ N : Set P.T, IsOpen N ∧ y0 ∈ N ∧
      ∀ y ∈ N, ∃ (Q : Bool → Piece P O (P.F.proj y) r) (F : Set P.T), F.Finite ∧
        ∀ y' ∈ N, P.F.proj y' = P.F.proj y → y' ∈ F ∨
          ∃ i, ∃ z ∈ annulus (Q i).c ρ, (Q i).Ψ z = y' := by
  classical
  haveI : T2Space P.T := P.geom.total_hausdorff
  by_cases hsm : y0 ∈ NodalSmooth P
  · obtain ⟨Φ, τ, V, B0, r0, hr0, hVo, hyV, hB0o, hbB0, hτc, hτ0, hΦc, hΦ0, hinv, hfam⟩ :=
      exists_smooth_coords P y0 hsm
    have h1 : ∀ᶠ q : P.B × ℂ in 𝓝 (P.F.proj y0, 0), Φ q.1 q.2 ∈ O :=
      hΦc.preimage_mem_nhds (hO.mem_nhds (show Φ (P.F.proj y0) 0 ∈ O by rwa [hΦ0]))
    rw [nhds_prod_eq] at h1
    obtain ⟨pb, hpb, pt, hpt, hprod⟩ := eventually_prod_iff.1 h1
    obtain ⟨r1, hr1, hr1t⟩ := Metric.eventually_nhds_iff.1 hpt
    obtain ⟨B1, hB1, hB1o, hbB1⟩ := eventually_nhds_iff.1 hpb
    refine ⟨min r0 r1, lt_min hr0 hr1, fun ρ hρ hρr => ?_⟩
    set N : Set P.T := interior (V ∩ τ ⁻¹' Metric.ball 0 ρ ∩ P.F.proj ⁻¹' (B0 ∩ B1)) with hN
    have hyN : y0 ∈ N := by
      rw [hN, mem_interior_iff_mem_nhds]
      refine inter_mem (inter_mem (hVo.mem_nhds hyV) ?_) ?_
      · exact hτc.preimage_mem_nhds (by rw [hτ0]; exact Metric.ball_mem_nhds _ hρ)
      · exact P.F.proj_continuous.continuousAt.preimage_mem_nhds
          ((hB0o.inter hB1o).mem_nhds ⟨hbB0, hbB1⟩)
    refine ⟨N, isOpen_interior, hyN, fun y hy => ?_⟩
    have hyb : P.F.proj y ∈ B0 ∩ B1 := (interior_subset hy).2
    have hsub : annulus 0 (min r0 r1) ⊆ Metric.ball (0 : ℂ) r0 := fun z hz => by
      rw [mem_ball_zero_iff]
      exact lt_of_lt_of_le hz.2 (min_le_left _ _)
    obtain ⟨hf1, hf2, hf3⟩ := hfam _ hyb.1
    have hO' : ∀ z ∈ annulus 0 (min r0 r1), Φ (P.F.proj y) z ∈ O := by
      intro z hz
      refine hprod (hB1 _ hyb.2) (hr1t ?_)
      rw [dist_zero_right]
      exact lt_of_lt_of_le hz.2 (min_le_right _ _)
    let Q : Piece P O (P.F.proj y) (min r0 r1) :=
      { c := 0
        c_nonneg := le_rfl
        Ψ := Φ (P.F.proj y)
        smooth := hf2.mono hsub
        inj := hf3.mono hsub
        mem := fun z hz => ⟨(hf1 z (hsub hz)).1, (hf1 z (hsub hz)).2, hO' z hz⟩ }
    refine ⟨fun _ => Q, {Φ (P.F.proj y) 0}, Set.finite_singleton _, fun y' hy' hyy => ?_⟩
    have h3 := interior_subset hy'
    have h4 : Φ (P.F.proj y) (τ y') = y' := by
      rw [← hyy]
      exact hinv y' h3.1.1
    by_cases h5 : τ y' = 0
    · left
      rw [Set.mem_singleton_iff, ← h5]
      exact h4.symm
    · right
      refine ⟨true, τ y', mem_annulus.2 ⟨?_, mem_ball_zero_iff.1 h3.1.2⟩, h4⟩
      show (0 : ℝ) / ρ < ‖τ y'‖
      rw [zero_div]
      exact norm_pos_iff.2 h5
  · obtain ⟨mm, A, B, hyA, hA0, hAB, -, hAi, hBs, hBi, hid⟩ :=
      ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm g m hsr (P.toData hP) y0 hsm
    have h0t : (0 : ℂ × ℂ × (Fin mm → ℂ)) ∈ A.target := hA0 ▸ A.map_source hyA
    have hA0s : A.symm 0 = y0 := by
      rw [← hA0]
      exact A.left_inv hyA
    have h1 : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ × (Fin mm → ℂ)), q ∈ A.target ∧ A.symm q ∈ O := by
      refine Filter.Eventually.and (A.open_target.mem_nhds h0t) ?_
      exact (A.continuousAt_symm h0t).preimage_mem_nhds (hO.mem_nhds (by rwa [hA0s]))
    obtain ⟨R, hR, hRt⟩ := Metric.eventually_nhds_iff.1 h1
    set r : ℝ := R / 2 with hr
    have hr0 : 0 < r := half_pos hR
    have hrR : r < R := half_lt_self hR
    have hball : ∀ (x y : ℂ) (s : Fin mm → ℂ), ‖x‖ ≤ r → ‖y‖ ≤ r → ‖s‖ ≤ r →
        ((x, y, s) : ℂ × ℂ × (Fin mm → ℂ)) ∈ A.target ∧ A.symm (x, y, s) ∈ O := by
      intro x y s hx hy hs
      refine hRt ?_
      rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
      exact max_lt (lt_of_le_of_lt hx hrR)
        (max_lt (lt_of_le_of_lt hy hrR) (lt_of_le_of_lt hs hrR))
    have hfibre : ∀ b ∈ B.source, ∀ q ∈ A.target, (q.1 * q.2.1, q.2.2) = B b →
        P.F.proj (A.symm q) = b := by
      intro b hb q hq hqb
      have h2 := hid _ (A.map_target hq)
      rw [A.right_inv hq] at h2
      exact B.injOn (hAB (A.map_target hq)) hb (h2.trans hqb)
    refine ⟨r, hr0, fun ρ hρ hρr => ?_⟩
    set N : Set P.T := A.source ∩ A ⁻¹' Metric.ball 0 ρ with hN
    have hNo : IsOpen N := A.continuousOn.isOpen_inter_preimage A.open_source Metric.isOpen_ball
    have hyN : y0 ∈ N := ⟨hyA, by
      rw [Set.mem_preimage, hA0]
      exact Metric.mem_ball_self hρ⟩
    refine ⟨N, hNo, hyN, fun y hy => ?_⟩
    have hnorm : ∀ y' ∈ N, ‖(A y').1‖ < ρ ∧ ‖(A y').2.1‖ < ρ ∧ ‖(A y').2.2‖ < ρ := by
      intro y' hy'
      have h := mem_ball_zero_iff.1 hy'.2
      rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff] at h
      exact ⟨h.1, h.2.1, h.2.2⟩
    obtain ⟨t, ht⟩ : ∃ t : ℂ, (A y).1 * (A y).2.1 = t := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : Fin mm → ℂ, (A y).2.2 = s := ⟨_, rfl⟩
    have hbB : P.F.proj y ∈ B.source := hAB hy.1
    have hBb : ((t, s) : ℂ × (Fin mm → ℂ)) = B (P.F.proj y) := by
      rw [← ht, ← hs]
      exact (hid y hy.1).symm
    have hsr' : ‖s‖ ≤ r := hs ▸ ((hnorm y hy).2.2.le).trans hρr
    have hsame : ∀ y' ∈ N, P.F.proj y' = P.F.proj y →
        (A y').1 * (A y').2.1 = t ∧ (A y').2.2 = s := by
      intro y' hy' hyy
      have h2 : B (P.F.proj y') = ((A y').1 * (A y').2.1, (A y').2.2) := hid y' hy'.1
      rw [hyy, ← hBb] at h2
      exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
    by_cases ht0 : t = 0
    · set q : Bool → ℂ → ℂ × ℂ × (Fin mm → ℂ) := fun i z =>
        if i then (z, 0, s) else (0, z, s) with hq
      have hqmem : ∀ i, ∀ z ∈ annulus 0 r, q i z ∈ A.target ∧ A.symm (q i z) ∈ O := by
        intro i z hz
        have h0 : ‖(0 : ℂ)‖ ≤ r := by
          rw [norm_zero]
          exact hr0.le
        cases i
        · exact hball _ _ _ h0 hz.2.le hsr'
        · exact hball _ _ _ hz.2.le h0 hsr'
      have hqprod : ∀ i z, ((q i z).1 * (q i z).2.1, (q i z).2.2) = B (P.F.proj y) := by
        intro i z
        rw [← hBb, ht0]
        cases i <;> simp [hq]
      have hqne : ∀ i, ∀ z ∈ annulus 0 r, (q i z).1 ≠ 0 ∨ (q i z).2.1 ≠ 0 := by
        intro i z hz
        have hz0 : z ≠ 0 := by
          have h := hz.1
          rw [zero_div] at h
          exact norm_pos_iff.1 h
        cases i
        · exact Or.inr hz0
        · exact Or.inl hz0
      have hqd : ∀ i, ContDiff ℂ ω (q i) := by
        intro i
        cases i
        · exact contDiff_const.prod (contDiff_id.prod contDiff_const)
        · exact contDiff_id.prod (contDiff_const.prod contDiff_const)
      have hqi : ∀ i, Function.Injective (q i) := by
        intro i z w h
        cases i
        · exact congrArg (fun p : ℂ × ℂ × (Fin mm → ℂ) => p.2.1) h
        · exact congrArg (fun p : ℂ × ℂ × (Fin mm → ℂ) => p.1) h
      let Q : Bool → Piece P O (P.F.proj y) r := fun i =>
        { c := 0
          c_nonneg := le_rfl
          Ψ := fun z => A.symm (q i z)
          smooth := hAi.comp (hqd i).contMDiff.contMDiffOn fun z hz => (hqmem i z hz).1
          inj := fun z hz w hw h => hqi i (A.symm.injOn (hqmem i z hz).1 (hqmem i w hw).1 h)
          mem := fun z hz => ⟨hfibre _ hbB _ (hqmem i z hz).1 (hqprod i z),
            mem_smooth_of_node P A B hAB hAi hBs hBi hid (hqmem i z hz).1 (hqne i z hz),
            (hqmem i z hz).2⟩ }
      refine ⟨Q, {A.symm (0, 0, s)}, Set.finite_singleton _, fun y' hy' hyy => ?_⟩
      obtain ⟨h3, h4⟩ := hsame y' hy' hyy
      rw [ht0] at h3
      have hy'A : A.symm (A y') = y' := A.left_inv hy'.1
      obtain ⟨n1, n2, -⟩ := hnorm y' hy'
      by_cases hx : (A y').1 = 0
      · by_cases hz : (A y').2.1 = 0
        · left
          have h5 : A y' = (0, 0, s) := Prod.ext hx (Prod.ext hz h4)
          rw [Set.mem_singleton_iff, ← h5, hy'A]
        · right
          refine ⟨false, (A y').2.1, mem_annulus.2 ⟨?_, n2⟩, ?_⟩
          · show (0 : ℝ) / ρ < ‖(A y').2.1‖
            rw [zero_div]
            exact norm_pos_iff.2 hz
          · have h5 : ((0, (A y').2.1, s) : ℂ × ℂ × (Fin mm → ℂ)) = A y' :=
              Prod.ext hx.symm (Prod.ext rfl h4.symm)
            show A.symm (0, (A y').2.1, s) = y'
            rw [h5, hy'A]
      · have hz : (A y').2.1 = 0 := (mul_eq_zero.1 h3).resolve_left hx
        right
        refine ⟨true, (A y').1, mem_annulus.2 ⟨?_, n1⟩, ?_⟩
        · show (0 : ℝ) / ρ < ‖(A y').1‖
          rw [zero_div]
          exact norm_pos_iff.2 hx
        · have h5 : (((A y').1, 0, s) : ℂ × ℂ × (Fin mm → ℂ)) = A y' :=
            Prod.ext rfl (Prod.ext hz.symm h4.symm)
          show A.symm ((A y').1, 0, s) = y'
          rw [h5, hy'A]
    · have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
      have hz0 : ∀ z ∈ annulus ‖t‖ r, z ≠ 0 := fun z hz =>
        norm_pos_iff.1 ((div_pos htn hr0).trans hz.1)
      set q : ℂ → ℂ × ℂ × (Fin mm → ℂ) := fun z => (z, t / z, s) with hq
      have hqmem : ∀ z ∈ annulus ‖t‖ r, q z ∈ A.target ∧ A.symm (q z) ∈ O := by
        intro z hz
        refine hball _ _ _ hz.2.le ?_ hsr'
        rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hz0 z hz)), mul_comm]
        exact ((div_lt_iff₀ hr0).1 hz.1).le
      have hqd : ContDiffOn ℂ ω q (annulus ‖t‖ r) :=
        contDiffOn_id.prod ((contDiffOn_const.div contDiffOn_id hz0).prod contDiffOn_const)
      have hqprod : ∀ z ∈ annulus ‖t‖ r, ((q z).1 * (q z).2.1, (q z).2.2) = B (P.F.proj y) := by
        intro z hz
        rw [← hBb]
        exact Prod.ext (mul_div_cancel₀ _ (hz0 z hz)) rfl
      let Q : Piece P O (P.F.proj y) r :=
        { c := ‖t‖
          c_nonneg := norm_nonneg _
          Ψ := fun z => A.symm (q z)
          smooth := hAi.comp hqd.contMDiffOn fun z hz => (hqmem z hz).1
          inj := fun z hz w hw h =>
            congrArg Prod.fst (A.symm.injOn (hqmem z hz).1 (hqmem w hw).1 h)
          mem := fun z hz => ⟨hfibre _ hbB _ (hqmem z hz).1 (hqprod z hz),
            mem_smooth_of_node P A B hAB hAi hBs hBi hid (hqmem z hz).1 (Or.inl (hz0 z hz)),
            (hqmem z hz).2⟩ }
      refine ⟨fun _ => Q, ∅, Set.finite_empty, fun y' hy' hyy => Or.inr ?_⟩
      obtain ⟨h3, h4⟩ := hsame y' hy' hyy
      obtain ⟨n1, n2, -⟩ := hnorm y' hy'
      have hx : (A y').1 ≠ 0 := by
        intro h
        apply ht0
        rw [← h3, h, zero_mul]
      refine ⟨true, (A y').1, mem_annulus.2 ⟨?_, n1⟩, ?_⟩
      · show ‖t‖ / ρ < ‖(A y').1‖
        rw [div_lt_iff₀ hρ, ← h3, norm_mul]
        exact mul_lt_mul_of_pos_left n2 (norm_pos_iff.2 hx)
      · have h5 : (((A y').1, t / (A y').1, s) : ℂ × ℂ × (Fin mm → ℂ)) = A y' := by
          refine Prod.ext rfl (Prod.ext ?_ h4.symm)
          show t / (A y').1 = (A y').2.1
          rw [← h3, mul_div_cancel_left₀ _ hx]
        show A.symm ((A y').1, t / (A y').1, s) = y'
        rw [h5]
        exact A.left_inv hy'.1

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)

/-- The long-cylinder estimate on an annular chart, including the punctured disc. -/
theorem annulus_decay {δ C μ : ℝ}
    (hdec : ∀ (u : ℂ → X) (r R T : ℝ), 0 < r → 0 ≤ T →
      HolomorphicOn J u {z | r < ‖z‖ ∧ ‖z‖ < R} →
      localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} ≤ ENNReal.ofReal δ →
      localEnergy J u {z | Real.exp T * r < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * R} ≤
        ENNReal.ofReal (C * Real.exp (-(μ * T))) * localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R})
    {v : ℂ → X} {c r ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hv : HolomorphicOn J v (annulus c r))
    (hE : localEnergy J v (annulus c r) ≤ ENNReal.ofReal δ) :
    localEnergy J v (annulus c ρ) ≤
      ENNReal.ofReal (C * Real.exp (-(μ * Real.log (r / ρ)))) * ENNReal.ofReal δ := by
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Real.log (r / ρ) = T := ⟨_, rfl⟩
  rw [hT]
  have hT0 : 0 ≤ T := hT ▸ Real.log_nonneg ((one_le_div hρ).2 hρr)
  have he : Real.exp T = r / ρ := hT ▸ Real.exp_log (div_pos hr hρ)
  have hout : Real.exp (-T) * r = ρ := by
    rw [Real.exp_neg, he]
    field_simp
  have key : ∀ s : ℝ, 0 < s → c / r ≤ s →
      localEnergy J v {z | Real.exp T * s < ‖z‖ ∧ ‖z‖ < ρ} ≤
        ENNReal.ofReal (C * Real.exp (-(μ * T))) * ENNReal.ofReal δ := by
    intro s hs hcs
    have hsub : {z : ℂ | s < ‖z‖ ∧ ‖z‖ < r} ⊆ annulus c r := fun z hz =>
      ⟨lt_of_le_of_lt hcs hz.1, hz.2⟩
    have hv' : HolomorphicOn J v {z : ℂ | s < ‖z‖ ∧ ‖z‖ < r} :=
      ⟨hv.1.mono hsub, fun w hw => hv.2 w (hsub hw)⟩
    have hmono : localEnergy J v {z : ℂ | s < ‖z‖ ∧ ‖z‖ < r} ≤
        localEnergy J v (annulus c r) := lintegral_mono_set hsub
    have h := hdec v s r T hs hT0 hv' (hmono.trans hE)
    rw [hout] at h
    exact h.trans (mul_le_mul_left' (hmono.trans hE) _)
  rcases hc.eq_or_lt with h0 | hc0
  swap
  · have h := key (c / r) (div_pos hc0 hr) le_rfl
    have hin : Real.exp T * (c / r) = c / ρ := by
      rw [he]
      field_simp
      ring
    rwa [hin] at h
  have hB : ∀ n : ℕ, localEnergy J v {z | ρ / (n + 2) < ‖z‖ ∧ ‖z‖ < ρ} ≤
      ENNReal.ofReal (C * Real.exp (-(μ * T))) * ENNReal.ofReal δ := by
    intro n
    have hb : (0 : ℝ) < ρ / (n + 2) := div_pos hρ (by positivity)
    have h := key (ρ / (n + 2) / Real.exp T) (div_pos hb (Real.exp_pos _))
      (by rw [← h0, zero_div]; exact (div_pos hb (Real.exp_pos _)).le)
    rwa [mul_div_cancel₀ _ (Real.exp_pos T).ne'] at h
  have hEν : ∀ s : Set ℂ, localEnergy J v s =
      (volume.withDensity fun w => ENNReal.ofReal (energyDensity J v w)) s :=
    fun s => (withDensity_apply' _ s).symm
  have hmono : Monotone fun n : ℕ => {z : ℂ | ρ / (n + 2) < ‖z‖ ∧ ‖z‖ < ρ} := by
    intro m n hmn z hz
    refine ⟨lt_of_le_of_lt ?_ hz.1, hz.2⟩
    exact div_le_div_of_nonneg_left hρ.le (by positivity)
      (add_le_add_right (Nat.cast_le.2 hmn) _)
  have hU : annulus c ρ = ⋃ n : ℕ, {z : ℂ | ρ / (n + 2) < ‖z‖ ∧ ‖z‖ < ρ} := by
    ext z
    rw [mem_annulus, Set.mem_iUnion, ← h0, zero_div]
    constructor
    · rintro ⟨hz0, hzρ⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (ρ / ‖z‖)
      refine ⟨n, ?_, hzρ⟩
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hz0] at hn
      nlinarith
    · rintro ⟨n, hn, hzρ⟩
      exact ⟨lt_trans (div_pos hρ (by positivity)) hn, hzρ⟩
  rw [hEν, hU, hmono.directed_le.measure_iUnion]
  exact iSup_le fun n => (hEν _).symm.le.trans (hB n)

/-- The energy of a part of a surface covered, up to finitely many points, by holomorphic
charts is at most the sum of the energies of the charts. -/
theorem surfaceEnergy_le_sum (S : AN.NormalizingSurface) {f : S.carrier → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (hcr : ∀ z, CR J f z) {ι : Type*} [Fintype ι]
    (σ : ι → ℂ → S.carrier) (V : ι → Set ℂ) (hV : ∀ i, IsOpen (V i))
    (hσ : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (σ i) (V i)) (hinj : ∀ i, Set.InjOn (σ i) (V i))
    {A F : Set S.carrier} (hF : F.Finite) (hA : A ⊆ (⋃ i, σ i '' V i) ∪ F) :
    surfaceEnergy J S f A ≤ ∑ i, localEnergy J (f ∘ σ i) (V i) := by
  classical
  unfold surfaceEnergy
  refine iSup_le fun t => iSup_le fun W => iSup_le fun h1 => iSup_le fun h2 => ?_
  set O : S.carrier → ι → Set ℂ := fun z i => V i ∩ σ i ⁻¹' (chartAt ℂ z).source with hO
  set D : S.carrier → ι → Set ℂ := fun z i => O z i ∩ (chartAt ℂ z ∘ σ i) ⁻¹' W z with hD
  have hOo : ∀ z i, IsOpen (O z i) := fun z i =>
    (hσ i).continuousOn.isOpen_inter_preimage (hV i) (chartAt ℂ z).open_source
  have hdiff : ∀ z i, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ z ∘ σ i) (O z i) := fun z i =>
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := z)).comp ((hσ i).mono Set.inter_subset_left)
      fun _ h => h.2
  have hDm : ∀ z ∈ t, ∀ i, MeasurableSet (D z i) := by
    intro z hz i
    have h3 := (hdiff z i).continuousOn.restrict.measurable (h1 z hz).1
    have h4 := (hOo z i).measurableSet.subtype_image h3
    have h5 : D z i = Subtype.val ''
        ((O z i).restrict (chartAt ℂ z ∘ σ i) ⁻¹' W z) := by
      ext v
      constructor
      · intro hv
        exact ⟨⟨v, hv.1⟩, hv.2, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, hw⟩
    rw [h5]
    exact h4
  have hpiece : ∀ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (W z) ≤
      ∑ i, localEnergy J (f ∘ σ i) (D z i) := by
    intro z hz
    have hEν : ∀ s : Set ℂ, localEnergy J (f ∘ (chartAt ℂ z).symm) s =
        (volume.withDensity fun w =>
          ENNReal.ofReal (energyDensity J (f ∘ (chartAt ℂ z).symm) w)) s :=
      fun s => (withDensity_apply' _ s).symm
    have hWt : W z ⊆ (chartAt ℂ z).target := (h1 z hz).2.1
    have hfin : (W z ∩ (chartAt ℂ z).symm ⁻¹' F).Finite := by
      refine Set.Finite.of_finite_image (f := (chartAt ℂ z).symm) (hF.subset ?_)
        ((chartAt ℂ z).symm.injOn.mono fun w hw => hWt hw.1)
      rintro _ ⟨w, hw, rfl⟩
      exact hw.2
    have hcover : W z ⊆ (⋃ i, (chartAt ℂ z ∘ σ i) '' D z i) ∪
        (W z ∩ (chartAt ℂ z).symm ⁻¹' F) := by
      intro w hw
      have hwA : (chartAt ℂ z).symm w ∈ A := (h1 z hz).2.2 ⟨w, hw, rfl⟩
      rcases hA hwA with h | h
      · obtain ⟨i, v, hv, hvw⟩ := Set.mem_iUnion.1 h
        have hvs : σ i v ∈ (chartAt ℂ z).source := by
          rw [hvw]
          exact (chartAt ℂ z).map_target (hWt hw)
        have hχv : (chartAt ℂ z ∘ σ i) v = w := by
          show chartAt ℂ z (σ i v) = w
          rw [hvw, (chartAt ℂ z).right_inv (hWt hw)]
        refine Or.inl (Set.mem_iUnion.2 ⟨i, v, ⟨⟨hv, hvs⟩, ?_⟩, hχv⟩)
        show (chartAt ℂ z ∘ σ i) v ∈ W z
        rw [hχv]
        exact hw
      · exact Or.inr ⟨hw, h⟩
    have himg : ∀ i, localEnergy J (f ∘ (chartAt ℂ z).symm) ((chartAt ℂ z ∘ σ i) '' D z i) =
        localEnergy J (f ∘ σ i) (D z i) := by
      intro i
      have hhol := holomorphicOn_surface J S hf hcr (chartAt ℂ z).open_target
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := z))
      have hcomp := localEnergy_comp J (g := f ∘ (chartAt ℂ z).symm) (h := chartAt ℂ z ∘ σ i)
        (hOo z i) (hDm z hz i) Set.inter_subset_left
        ((contMDiffOn_iff_contDiffOn.1 (hdiff z i)).differentiableOn le_top)
        (fun v hv w hw h => hinj i hv.1 hw.1 ((chartAt ℂ z).injOn hv.2 hw.2 h))
        (fun v hv => by
          have htgt : (chartAt ℂ z ∘ σ i) v ∈ (chartAt ℂ z).target :=
            (chartAt ℂ z).map_source hv.1.2
          exact ⟨((hhol.1 _ htgt).contMDiffAt
            ((chartAt ℂ z).open_target.mem_nhds htgt)).mdifferentiableAt (by decide),
            cr_of_one J (hhol.2 _ htgt)⟩)
      rw [← hcomp]
      have heq : Set.EqOn ((f ∘ (chartAt ℂ z).symm) ∘ (chartAt ℂ z ∘ σ i)) (f ∘ σ i) (O z i) := by
        intro v hv
        show f ((chartAt ℂ z).symm (chartAt ℂ z (σ i v))) = f (σ i v)
        rw [(chartAt ℂ z).left_inv hv.2]
      unfold localEnergy
      refine setLIntegral_congr_fun (hDm z hz i) (Eventually.of_forall fun v hv => ?_)
      rw [energyDensity_congr J (hOo z i) heq hv.1]
    have hnull : (volume.withDensity fun w =>
        ENNReal.ofReal (energyDensity J (f ∘ (chartAt ℂ z).symm) w))
          (W z ∩ (chartAt ℂ z).symm ⁻¹' F) = 0 :=
      withDensity_absolutelyContinuous volume _ (hfin.measure_zero volume)
    rw [hEν]
    refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← hEν, himg]
  calc ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (W z)
      ≤ ∑ z ∈ t, ∑ i, localEnergy J (f ∘ σ i) (D z i) := Finset.sum_le_sum hpiece
    _ = ∑ i, ∑ z ∈ t, localEnergy J (f ∘ σ i) (D z i) := Finset.sum_comm
    _ ≤ ∑ i, localEnergy J (f ∘ σ i) (V i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hdisj : (t : Set S.carrier).PairwiseDisjoint fun z => D z i := by
          intro z hz z' hz' hne
          refine Set.disjoint_left.2 fun v hv hv' => ?_
          have h3 : σ i v ∈ (chartAt ℂ z).symm '' W z :=
            ⟨_, hv.2, (chartAt ℂ z).left_inv hv.1.2⟩
          have h4 : σ i v ∈ (chartAt ℂ z').symm '' W z' :=
            ⟨_, hv'.2, (chartAt ℂ z').left_inv hv'.1.2⟩
          exact Set.disjoint_left.1 (h2 hz hz' hne) h3 h4
        unfold localEnergy
        rw [← lintegral_biUnion_finset hdisj (fun z hz => hDm z hz i)]
        exact lintegral_mono_set
          (Set.iUnion₂_subset fun z _ => Set.inter_subset_left.trans Set.inter_subset_left)

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M), EnergyFacts J → LocalFacts J →
      ∃ h : ℝ, 0 < h ∧ Bubbling.Quantized D J h := by
  intro E X _ _ _ _ M D hD _ J _ _
  classical
  obtain ⟨δ, C, μ, hδ, hC, hμ, hdec⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Basic.proved M J
      (ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic.proved M J)
  refine ⟨δ, hδ, fun β g n a S q => ?_⟩
  by_cases hlt : S.concentration q < ENNReal.ofReal δ
  swap
  · exact Or.inr (not_lt.1 hlt)
  left
  obtain ⟨δ0, hδ0⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hδ0p, hlim⟩ := iInf_lt_iff.1 hδ0
  have hfreq : ∃ᶠ k in atTop, S.ballEnergy q δ0 k < ENNReal.ofReal δ :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hlim
  obtain ⟨φ, hφ, hφE⟩ := extraction_of_frequently_atTop hfreq
  suffices key : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ →
      ∃ ρ' : ℝ, 0 < ρ' ∧ ∀ k, S.ballEnergy q ρ' (φ k) ≤ ε by
    by_contra hne
    obtain ⟨ε, hε0, hε⟩ := exists_between (pos_iff_ne_zero.2 hne)
    obtain ⟨ρ', hρ', h⟩ := key ε hε0 (ne_top_of_lt hε)
    have h1 : S.concentration q ≤ ε := by
      refine iInf₂_le_of_le ρ' hρ' ?_
      exact liminf_le_of_frequently_le (frequently_atTop.2 fun N => ⟨φ N, hφ.id_le N, h N⟩)
        (by isBoundedDefault)
    exact absurd (h1.trans_lt hε) (lt_irrefl _)
  intro ε hε0 hεt
  haveI := M.compact
  haveI := M.hausdorff
  letI := D.curves.points g (n + S.ℓ)
  letI := D.curves.curves g (n + S.ℓ)
  have hsr : stableRange g (n + S.ℓ) := stableRange_of_isStable S.C.val S.C.property
  obtain ⟨⟨A, hA⟩, -⟩ := hD
  obtain ⟨x0, hx0⟩ : ∃ x0 : StableClasses g (n + S.ℓ),
      UniversalCurve.coarseProjQuot (markedRelation g (n + S.ℓ)) q = x0 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : CurvePatch g (n + S.ℓ), A g (n + S.ℓ) hsr x0 = P := ⟨_, rfl⟩
  obtain ⟨hPhol, hatlas, -, -⟩ := hA g (n + S.ℓ) hsr
  have hPh : CurvePatchHolomorphic P := hPdef ▸ hPhol x0
  obtain ⟨-, -, -, -, -, hpatch, -, -⟩ := hatlas
  have hp := hpatch x0
  rw [hPdef] at hp
  obtain ⟨⟨b0, hb0⟩, -, -, htc, hto, -, -⟩ := hp
  haveI : T2Space P.T := P.geom.total_hausdorff
  obtain ⟨y0, hy0⟩ : ∃ y0 : P.T, P.total y0 = q := by
    obtain ⟨⟨A', x'⟩, hA'⟩ := Quotient.exists_rep q
    have h1 : DMcoarsePoint (markedRelation g (n + S.ℓ)) (P.obj b0) =
        DMcoarsePoint (markedRelation g (n + S.ℓ)) A' := by
      have h2 : DMcoarsePoint (markedRelation g (n + S.ℓ)) A' = x0 := by
        rw [← hx0, ← hA']
        rfl
      rw [h2]
      exact hb0
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    refine ⟨(P.realise b0 (f.symm x')).val, ?_⟩
    rw [Neck.Basic.total_realise, ← hA']
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + S.ℓ)))
      (a := ⟨P.obj b0, f.symm x'⟩) (b := ⟨A', x'⟩) ⟨f, hf, hfm, f.apply_symm_apply x'⟩
  obtain ⟨O, hOdef⟩ : ∃ O : Set P.T, P.total ⁻¹' Metric.ball q δ0 = O := ⟨_, rfl⟩
  have hOo : IsOpen O := hOdef ▸ Metric.isOpen_ball.preimage htc
  have hy0O : y0 ∈ O := by
    rw [← hOdef, Set.mem_preimage, hy0]
    exact Metric.mem_ball_self hδ0p
  obtain ⟨r, hr, hpieces⟩ := local_pieces P hPh hsr y0 O hOo hy0O
  letI := Fintype.ofFinite P.G
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 2 * (Fintype.card P.G : ℝ) * C * δ = K := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ by positivity
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε0.ne' hεt
  obtain ⟨T, hT⟩ : ∃ T : ℝ, K / (μ * ε.toReal) = T := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ div_nonneg hK0 (mul_pos hμ hεr).le
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, r * Real.exp (-T) = ρ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ mul_pos hr (Real.exp_pos _)
  have hρr : ρ ≤ r :=
    hρ ▸ mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hT0))
  have hlog : Real.log (r / ρ) = T := by
    have h : r / ρ = Real.exp T := by
      rw [← hρ, Real.exp_neg]
      field_simp
    rw [h, Real.log_exp]
  have hsmall : K * Real.exp (-(μ * T)) ≤ ε.toReal := by
    have h1 : μ * T = K / ε.toReal := by
      rw [← hT]
      field_simp
      ring
    have h2 : K / ε.toReal + 1 ≤ Real.exp (K / ε.toReal) := Real.add_one_le_exp _
    have h3 : K ≤ ε.toReal * Real.exp (K / ε.toReal) := by
      have h4 := mul_le_mul_of_nonneg_left h2 hεr.le
      rw [mul_add, mul_div_cancel₀ _ hεr.ne', mul_one] at h4
      linarith
    rw [h1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h3
  obtain ⟨N, hNo, hy0N, hN⟩ := hpieces ρ hρ0 hρr
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 (hto N hNo) q ⟨y0, hy0N, hy0⟩
  refine ⟨ρ', hρ', fun k => ?_⟩
  set a' := a (S.idx (φ k)) with ha'
  set L : ExtraMarks a' S.ℓ := S.L (φ k) with hL
  set Bk : Set a'.domain.curve.N :=
    {w | dist (intoUniversal L.curve (a'.domain.curve.ν w)) q < ρ'} with hBk
  have hgoal : S.ballEnergy q ρ' (φ k) =
      surfaceEnergy J a'.domain.curve.surface (a'.u ∘ a'.domain.curve.ν) Bk := rfl
  have hδ0E : surfaceEnergy J a'.domain.curve.surface (a'.u ∘ a'.domain.curve.ν)
      {w | dist (intoUniversal L.curve (a'.domain.curve.ν w)) q < δ0} < ENNReal.ofReal δ :=
    hφE k
  rw [hgoal]
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a'.u ∘ a'.domain.curve.ν) := a'.hol.1
  have hcr := cr_of_normalization J a'.domain.curve.surface a'.domain.curve.ν a'.u a'.hol
  rcases Bk.eq_empty_or_nonempty with he | ⟨w1, hw1⟩
  · refine le_trans (surfaceEnergy_le_sum J _ hf hcr (ι := Empty) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
      (F := ∅) Set.finite_empty (A := Bk) ?_) (by simp)
    rw [he]
    exact Set.empty_subset _
  have hlift : ∀ w ∈ Bk, ∃ y ∈ N, P.total y = intoUniversal L.curve (a'.domain.curve.ν w) := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := hball (Metric.mem_ball.2 hw)
    exact ⟨y, hy, hyw⟩
  have hiso : ∀ (y : P.T) (b : P.B) (h : P.F.proj y = b) (x : a'.domain.curve.C),
      P.total y = intoUniversal L.curve x →
      ∃ e : MarkedCurve.Iso (P.obj b).val L.curve.val,
        e.hom ((P.realise b).symm ⟨y, h⟩) = x := by
    intro y b h x hx
    rw [Neck.Basic.total_eq P y b h] at hx
    obtain ⟨f, hf, hfm, hfx⟩ := Quotient.exact hx
    obtain ⟨e, he⟩ := iso_mem_iff.1 hf
    refine ⟨e, ?_⟩
    rw [he]
    exact hfx
  obtain ⟨y1, -, hy1⟩ := hlift w1 hw1
  obtain ⟨b1, hb1⟩ : ∃ b1 : P.B, P.F.proj y1 = b1 := ⟨_, rfl⟩
  obtain ⟨e, -⟩ := hiso y1 b1 hb1 _ hy1
  have hE : ∀ γ : P.G, ∃ E' : MarkedCurve.Iso (P.obj (γ • b1)).val (P.obj b1).val,
      ∀ x, (P.realise b1 (E'.hom x)).val = γ⁻¹ • (P.realise (γ • b1) x).val := by
    intro γ
    have key : ∀ c : P.B, γ⁻¹ • (γ • b1) = c →
        ∃ E' : MarkedCurve.Iso (P.obj (γ • b1)).val (P.obj c).val,
          ∀ x, (P.realise c (E'.hom x)).val = γ⁻¹ • (P.realise (γ • b1) x).val := by
      rintro c rfl
      exact ⟨P.lift γ⁻¹ (γ • b1), fun x => (P.transport γ⁻¹ (γ • b1) x).symm⟩
    exact key b1 (inv_smul_smul γ b1)
  choose E' hE' using hE
  obtain ⟨eγ, heγ⟩ : ∃ eγ : ∀ γ : P.G, MarkedCurve.Iso (P.obj (γ • b1)).val L.curve.val,
      ∀ γ x, (eγ γ).hom x = e.hom ((E' γ).hom x) :=
    ⟨fun γ => (E' γ).trans e, fun _ _ => rfl⟩
  have hrep : ∀ w ∈ Bk, ∃ γ : P.G, ∃ y ∈ N, ∃ h : P.F.proj y = γ • b1,
      (eγ γ).hom ((P.realise (γ • b1)).symm ⟨y, h⟩) = a'.domain.curve.ν w := by
    intro w hw
    obtain ⟨y, hyN, hyw⟩ := hlift w hw
    obtain ⟨e', he'⟩ := hiso y (P.F.proj y) rfl _ hyw
    obtain ⟨γ, ⟨hγ, hγx⟩, -⟩ := P.full b1 (P.F.proj y) (e.trans e'.symm)
    refine ⟨γ, y, hyN, hγ.symm, ?_⟩
    have h1 : (P.realise b1 (e.hom.symm (a'.domain.curve.ν w))).val = γ⁻¹ • y := by
      have h2 := hγx (e.hom.symm (a'.domain.curve.ν w))
      have h3 : (e.trans e'.symm).hom (e.hom.symm (a'.domain.curve.ν w)) =
          (P.realise (P.F.proj y)).symm ⟨y, rfl⟩ := by
        show e'.hom.symm (e.hom (e.hom.symm (a'.domain.curve.ν w))) = _
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq]
        exact he'.symm
      rw [h3, Homeomorph.apply_symm_apply] at h2
      exact eq_inv_smul_iff.2 h2
    have h4 : (E' γ).hom ((P.realise (γ • b1)).symm ⟨y, hγ.symm⟩) =
        e.hom.symm (a'.domain.curve.ν w) := by
      apply (P.realise b1).injective
      apply Subtype.ext
      rw [hE' γ, Homeomorph.apply_symm_apply, h1]
    rw [heγ, h4]
    exact e.hom.apply_symm_apply _
  obtain ⟨I, hI⟩ : ∃ I : Finset P.G, ∀ γ, γ ∈ I ↔ ∃ y ∈ N, P.F.proj y = γ • b1 :=
    ⟨Finset.univ.filter fun γ => ∃ y ∈ N, P.F.proj y = γ • b1, fun γ => by simp⟩
  have hdata : ∀ γ : I, ∃ (Q : Bool → Piece P O (γ.1 • b1) r) (F : Set P.T), F.Finite ∧
      ∀ y' ∈ N, P.F.proj y' = γ.1 • b1 → y' ∈ F ∨
        ∃ i, ∃ z ∈ annulus (Q i).c ρ, (Q i).Ψ z = y' := by
    intro γ
    obtain ⟨y, hyN, hy⟩ := (hI γ.1).1 γ.2
    have h := hN y hyN
    rw [hy] at h
    exact h
  choose Q F hF hcov using hdata
  have hlifts : ∀ j : I × Bool, ∃ σ : ℂ → (P.geom.norm (j.1.1 • b1)).surface.carrier,
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ (annulus (Q j.1 j.2).c r) ∧
      Set.InjOn σ (annulus (Q j.1 j.2).c r) ∧
      ∀ t ∈ annulus (Q j.1 j.2).c r,
        ((P.geom.norm (j.1.1 • b1)).ν (σ t)).val = (Q j.1 j.2).Ψ t := fun j =>
    exists_lift P hPh _ _ _ (isOpen_annulus _ _) (Q j.1 j.2).smooth (Q j.1 j.2).inj
      (fun t ht => ⟨((Q j.1 j.2).mem t ht).1, ((Q j.1 j.2).mem t ht).2.1⟩)
  choose σ hσ hσi hσν using hlifts
  obtain ⟨σ', hσ'⟩ : ∃ σ' : I × Bool → ℂ → a'.domain.curve.N, ∀ j t,
      σ' j t = (eγ j.1.1).lift ((P.norm (j.1.1 • b1)).symm (σ j t)) :=
    ⟨fun j t => (eγ j.1.1).lift ((P.norm (j.1.1 • b1)).symm (σ j t)), fun _ _ => rfl⟩
  have hpt : ∀ j : I × Bool, ∀ t ∈ annulus (Q j.1 j.2).c r,
      ∀ h : P.F.proj ((Q j.1 j.2).Ψ t) = j.1.1 • b1,
      a'.domain.curve.ν (σ' j t) =
        (eγ j.1.1).hom ((P.realise (j.1.1 • b1)).symm ⟨(Q j.1 j.2).Ψ t, h⟩) := by
    intro j t ht h
    have h1 : P.realise (j.1.1 • b1) ((P.obj (j.1.1 • b1)).val.curve.ν
        ((P.norm (j.1.1 • b1)).symm (σ j t))) = ⟨(Q j.1 j.2).Ψ t, h⟩ := by
      rw [P.descent, (P.norm _).apply_symm_apply]
      exact Subtype.ext (hσν j t ht)
    have h2 : (P.obj (j.1.1 • b1)).val.curve.ν ((P.norm (j.1.1 • b1)).symm (σ j t)) =
        (P.realise (j.1.1 • b1)).symm ⟨(Q j.1 j.2).Ψ t, h⟩ := by
      rw [← h1, (P.realise _).symm_apply_apply]
    rw [← h2, hσ']
    exact ((eγ j.1.1).hom_ν _).symm
  have hσ'h : ∀ j : I × Bool,
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (σ' j) (annulus (Q j.1 j.2).c r) := fun j => by
    have h := ((eγ j.1.1).lift.contMDiff.comp
      (P.norm (j.1.1 • b1)).symm.contMDiff).comp_contMDiffOn (hσ j)
    exact h.congr fun t _ => hσ' j t
  have hσ'i : ∀ j : I × Bool, Set.InjOn (σ' j) (annulus (Q j.1 j.2).c r) := by
    intro j s hs t ht h
    rw [hσ', hσ'] at h
    exact hσi j hs ht ((P.norm _).symm.injective ((eγ j.1.1).lift.injective h))
  have hbound : ∀ j : I × Bool,
      localEnergy J ((a'.u ∘ a'.domain.curve.ν) ∘ σ' j) (annulus (Q j.1 j.2).c ρ) ≤
        ENNReal.ofReal (C * Real.exp (-(μ * T))) * ENNReal.ofReal δ := by
    intro j
    have h := Neck.Basic.disc_data J L P hPh _ (eγ j.1.1) (Q j.1 j.2).Ψ _ (isOpen_annulus _ _)
      (Q j.1 j.2).smooth (Q j.1 j.2).inj
      (fun t ht => ⟨((Q j.1 j.2).mem t ht).1, ((Q j.1 j.2).mem t ht).2.1⟩)
      ((a'.u ∘ a'.domain.curve.ν) ∘ σ' j)
      (fun t ht h => by
        show a'.u (a'.domain.curve.ν (σ' j t)) = _
        rw [hpt j t ht h])
    have hE : localEnergy J ((a'.u ∘ a'.domain.curve.ν) ∘ σ' j) (annulus (Q j.1 j.2).c r) ≤
        ENNReal.ofReal δ := by
      refine (h.2.trans (surfaceEnergy_mono J _ _ ?_)).trans hδ0E.le
      rintro w ⟨t, ht, hw⟩
      show dist (intoUniversal L.curve (a'.domain.curve.ν w)) q < δ0
      rw [hw]
      have h5 : (Q j.1 j.2).Ψ t ∈ P.total ⁻¹' Metric.ball q δ0 := by
        rw [hOdef]
        exact ((Q j.1 j.2).mem t ht).2.2
      exact h5
    rw [← hlog]
    exact annulus_decay J hdec (Q j.1 j.2).c_nonneg hρ0 hρr h.1 hE
  have hνfin : ∀ x, (a'.domain.curve.ν ⁻¹' {x}).Finite := by
    intro x
    by_cases h : ∃ a0, a'.domain.curve.ν a0 = x
    · obtain ⟨a0, h0⟩ := h
      by_cases h1 : ∃ a1, a1 ≠ a0 ∧ a'.domain.curve.ν a1 = x
      · obtain ⟨a1, hne, h1⟩ := h1
        refine (Set.toFinite {a0, a1}).subset fun c hc => ?_
        rcases a'.domain.curve.fibre_le_two a0 a1 c (h0.trans h1.symm) (h0.trans hc.symm) with
          h | h | h
        · exact absurd h.symm hne
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · refine (Set.finite_singleton a0).subset fun c hc => ?_
        by_contra hn
        exact h1 ⟨c, hn, hc⟩
    · exact Set.finite_empty.subset fun c hc => (h ⟨c, hc⟩).elim
  obtain ⟨F', hF'⟩ : ∃ F' : Set a'.domain.curve.N, F' = ⋃ γ : I, a'.domain.curve.ν ⁻¹'
      {x | ∃ y ∈ F γ, ∃ h : P.F.proj y = γ.1 • b1,
        (eγ γ.1).hom ((P.realise (γ.1 • b1)).symm ⟨y, h⟩) = x} := ⟨_, rfl⟩
  have hF'fin : F'.Finite := by
    rw [hF']
    refine Set.finite_iUnion fun γ => Set.Finite.preimage' ?_ fun x _ => hνfin x
    refine ((hF γ).biUnion (t := fun y => {x | ∃ h : P.F.proj y = γ.1 • b1,
      (eγ γ.1).hom ((P.realise (γ.1 • b1)).symm ⟨y, h⟩) = x})
      fun y _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro x ⟨h, rfl⟩ x' ⟨h', rfl⟩
      rfl
    · rintro x ⟨y, hy, h⟩
      exact Set.mem_biUnion hy h
  have hcover : Bk ⊆ (⋃ j : I × Bool, σ' j '' annulus (Q j.1 j.2).c ρ) ∪ F' := by
    intro w hw
    obtain ⟨γ, y, hyN, hy, hyw⟩ := hrep w hw
    obtain ⟨γ', hγ'⟩ : ∃ γ' : I, γ'.1 = γ := ⟨⟨γ, (hI γ).2 ⟨y, hyN, hy⟩⟩, rfl⟩
    subst hγ'
    rcases hcov γ' y hyN hy with h | ⟨i, z, hz, hzy⟩
    · right
      rw [hF']
      exact Set.mem_iUnion.2 ⟨γ', y, h, hy, hyw⟩
    · left
      refine Set.mem_iUnion.2 ⟨(γ', i), z, hz, ?_⟩
      have hzr : z ∈ annulus (Q γ' i).c r := annulus_mono (Q γ' i).c_nonneg hρ0 hρr hz
      obtain ⟨u, hu⟩ : ∃ u, (eγ γ'.1).lift.symm w = u := ⟨_, rfl⟩
      have h2 : (P.obj (γ'.1 • b1)).val.curve.ν u = (P.realise (γ'.1 • b1)).symm ⟨y, hy⟩ := by
        apply (eγ γ'.1).hom.injective
        rw [(eγ γ'.1).hom_ν, ← hu, Diffeomorph.apply_symm_apply]
        exact hyw.symm
      have h1 : ((P.geom.norm (γ'.1 • b1)).ν (P.norm (γ'.1 • b1) u)).val = (Q γ' i).Ψ z := by
        rw [hzy, ← P.descent, h2, Homeomorph.apply_symm_apply]
      have h3 : P.norm (γ'.1 • b1) u = σ (γ', i) z := by
        refine (P.geom.norm (γ'.1 • b1)).unique_lift _ (σ (γ', i) z) ?_ (Subtype.ext ?_)
        · show ((P.geom.norm (γ'.1 • b1)).ν (P.norm (γ'.1 • b1) u)).val ∈ NodalSmooth P
          rw [h1]
          exact ((Q γ' i).mem z hzr).2.1
        · rw [h1]
          exact (hσν (γ', i) z hzr).symm
      rw [hσ']
      show (eγ γ'.1).lift ((P.norm (γ'.1 • b1)).symm (σ (γ', i) z)) = w
      rw [← h3, (P.norm _).symm_apply_apply, ← hu, Diffeomorph.apply_symm_apply]
  refine (surfaceEnergy_le_sum J _ hf hcr σ' (fun j => annulus (Q j.1 j.2).c ρ)
    (fun j => isOpen_annulus _ _)
    (fun j => (hσ'h j).mono (annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr))
    (fun j => (hσ'i j).mono (annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr))
    hF'fin hcover).trans ?_
  refine (Finset.sum_le_sum fun j _ => hbound j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (I × Bool) ≤ 2 * Fintype.card P.G := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, mul_comm]
    exact Nat.mul_le_mul_left 2 (Finset.card_le_univ I)
  refine (mul_le_mul_right' (Nat.cast_le.2 hcard) _).trans ?_
  have hsum : ((2 * Fintype.card P.G : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (C * Real.exp (-(μ * T))) * ENNReal.ofReal δ) =
      ENNReal.ofReal (K * Real.exp (-(μ * T))) := by
    have h1 : 0 ≤ C * Real.exp (-(μ * T)) := mul_nonneg hC.le (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hK]
    congr 1
    push_cast
    ring
  rw [hsum]
  exact (ENNReal.ofReal_le_ofReal hsmall).trans (ENNReal.ofReal_toReal hεt).le

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic

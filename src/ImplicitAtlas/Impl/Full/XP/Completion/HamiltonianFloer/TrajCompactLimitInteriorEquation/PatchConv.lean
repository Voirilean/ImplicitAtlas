import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.PatchData

/-!
# Uniform Validity, Piece Matching, and Cylinder Convergence on Disc Charts

Proves that on any compact subset `K ⊆ Metric.ball 0 Dc.r` whose limit image lies in
`Dom.tree.puncturedNorm i`, the disc family `qSeq` eventually lies inside `AN.cylinderDomain`,
lands on piece `Dom.pieceIdx (LP.ρ m) i`, and has cylinder coordinates `(t, s - sShift)`
converging uniformly to `Dom.tree.cylinder i` on `K`.
-/

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit

namespace LimPatch

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
  {C0 : FloerInteriorC0Limit S Dom ML}
  (LP : LimPatch S Dom ML C0)

theorem tendsto_point_qSeq (Dc : DiscChart LP.P LP.b0) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : Tendsto z atTop (𝓝 z₀)) (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) Dc.r) :
    letI := D.curves.points 0 (2 + S.r)
    Tendsto (fun k => (S.L (LP.sub (φ k))).point (LP.qSeq Dc (φ k) (z k)))
      atTop (𝓝 (Dom.L_lim.point (LP.qLim Dc z₀))) := by
  letI := D.curves.points 0 (2 + S.r)
  have hbt : Tendsto (fun k => LP.b (φ k)) atTop (𝓝 LP.b0) := LP.b_tendsto.comp hφ
  have hc : ContinuousAt (fun q : ℂ × LP.P.B => LP.P.total (Dc.ψ q.1 q.2)) (z₀, LP.b0) :=
    LP.htot.continuousAt.comp (Dc.cont.continuousAt
      ((Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds ⟨hz₀, Dc.mem_V⟩))
  have h := hc.tendsto.comp (hz.prod_mk_nhds hbt)
  rw [← LP.point_qLim Dc hz₀] at h
  refine h.congr' ?_
  filter_upwards [hbt.eventually (Dc.isOpen_V.mem_nhds Dc.mem_V),
    hz.eventually (Metric.isOpen_ball.mem_nhds hz₀)] with k hbk hzk
  exact (LP.point_qSeq Dc hbk hzk).symm

theorem eventually_valid_on_compact (Dc : DiscChart LP.P LP.b0)
    {i : Fin Dom.k} {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ Metric.ball (0 : ℂ) Dc.r)
    (hKp : ∀ z ∈ K, LP.qLim Dc z ∈ Dom.tree.puncturedNorm i) :
    ∀ᶠ m in atTop, LP.b m ∈ Dc.V ∧ ∀ z ∈ K,
      (LP.qSeq Dc m z).2 ∈ AN.cylinderDomain (LP.rep m).tree.main (LP.rep m).tree.negEnd
        (LP.rep m).tree.posEnd ((LP.rep m).tree.pieceOf (LP.qSeq Dc m z).1) (LP.qSeq Dc m z).1 := by
  have hbV : ∀ᶠ m in atTop, LP.b m ∈ Dc.V :=
    LP.b_tendsto.eventually (Dc.isOpen_V.mem_nhds Dc.mem_V)
  by_contra hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hnot).and_eventually hbV)
  have hchoose : ∀ k, ∃ z ∈ K,
      (LP.qSeq Dc (φ k) z).2 ∉ AN.cylinderDomain (LP.rep (φ k)).tree.main
        (LP.rep (φ k)).tree.negEnd (LP.rep (φ k)).tree.posEnd
        ((LP.rep (φ k)).tree.pieceOf (LP.qSeq Dc (φ k) z).1) (LP.qSeq Dc (φ k) z).1 := by
    intro k
    have h1 := (hbad k).1
    have h2 := (hbad k).2
    push_neg at h1
    exact h1 h2
  choose z hzK hzbad using hchoose
  haveI : FirstCountableTopology ℂ := ⟨fun _ => Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated⟩
  obtain ⟨z₀, hz₀K, σ', hσ', hzt⟩ := hK.tendsto_subseq hzK
  have hbt : Tendsto (fun k => LP.b (φ (σ' k))) atTop (𝓝 LP.b0) :=
    LP.b_tendsto.comp (hφ.tendsto_atTop.comp hσ'.tendsto_atTop)
  have hψt : Tendsto (fun k => Dc.ψ (z (σ' k)) (LP.b (φ (σ' k)))) atTop (𝓝 (Dc.ψ z₀ LP.b0)) :=
    (Dc.cont.continuousAt ((Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds
      ⟨hKr hz₀K, Dc.mem_V⟩)).tendsto.comp (hzt.prod_mk_nhds hbt)
  have hmark_or : ∀ k,
      Dc.ψ (z (σ' k)) (LP.b (φ (σ' k))) = LP.P.F.mark ⟨0, by omega⟩ (LP.b (φ (σ' k))) ∨
      Dc.ψ (z (σ' k)) (LP.b (φ (σ' k))) = LP.P.F.mark ⟨1, by omega⟩ (LP.b (φ (σ' k))) := by
    intro k
    by_contra hneither
    push_neg at hneither
    have hbVk := (hbad (σ' k)).2
    have hzk := hKr (hzK (σ' k))
    have hpt := Dc.pt_lam (LP.b (φ (σ' k))) hbVk (z (σ' k)) hzk
    exact hzbad (σ' k) (mem_cylinderDomain_of_not_branch_of_ne_ends (S.L (LP.sub (φ (σ' k))))
      (LP.e (φ (σ' k))) (Dc.not_branch hbVk hzk) (hpt.symm ▸ hneither.1) (hpt.symm ▸ hneither.2))
  haveI := LP.P.geom.total_hausdorff
  have hlim_mark : ∃ j : Fin 2, ∃ hjn : j.val < 2 + S.r,
      Dc.ψ z₀ LP.b0 = LP.P.F.mark ⟨j.val, hjn⟩ LP.b0 := by
    by_cases h0 : ∃ᶠ k in atTop,
        Dc.ψ (z (σ' k)) (LP.b (φ (σ' k))) = LP.P.F.mark ⟨0, by omega⟩ (LP.b (φ (σ' k)))
    · obtain ⟨τ, hτ, hτeq⟩ := extraction_of_frequently_atTop h0
      refine ⟨0, by omega, tendsto_nhds_unique (hψt.comp hτ.tendsto_atTop) ?_⟩
      exact ((LP.P.F.mark_continuous ⟨0, by omega⟩).continuousAt.tendsto.comp
        (hbt.comp hτ.tendsto_atTop)).congr fun k => (hτeq k).symm
    · have h1 : ∀ᶠ k in atTop,
          Dc.ψ (z (σ' k)) (LP.b (φ (σ' k))) = LP.P.F.mark ⟨1, by omega⟩ (LP.b (φ (σ' k))) := by
        filter_upwards [not_frequently.1 h0] with k hk
        exact (hmark_or k).resolve_left hk
      refine ⟨1, by omega, tendsto_nhds_unique hψt ?_⟩
      exact ((LP.P.F.mark_continuous ⟨1, by omega⟩).continuousAt.tendsto.comp hbt).congr'
        (h1.mono fun k hk => hk.symm)
  obtain ⟨j, hjn, hjeq⟩ := hlim_mark
  have hν_eq : (LP.P.obj LP.b0).val.curve.ν (Dc.lam LP.b0 z₀) =
      (LP.P.obj LP.b0).val.mark ⟨j.val, hjn⟩ := by
    apply (LP.P.realise LP.b0).injective
    apply Subtype.ext
    rw [LP.P.mark, ← hjeq]
    exact Dc.pt_lam LP.b0 Dc.mem_V z₀ (hKr hz₀K)
  have hmark_eq : Dom.L_lim.markedCurve.val.mark ⟨j.val, hjn⟩ =
      Dom.L_lim.presentation.marked.mark j := by
    change (Sum.elim Dom.L_lim.presentation.marked.mark Dom.L_lim.y
      (finSumFinEquiv.symm ⟨j.val, hjn⟩)) = _
    have hs : finSumFinEquiv.symm ⟨j.val, hjn⟩ = Sum.inl j := by
      apply finSumFinEquiv.injective
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left, Fin.castAdd]
      exact Fin.ext rfl
    rw [hs]; rfl
  have hck : Dom.tree.curveMk (LP.qLim Dc z₀) =
      Dom.L_lim.presentation.curve (Dom.L_lim.presentation.marked.mark j) := by
    unfold qLim
    rw [← Dom.L_lim.presentation.commute]
    change Dom.L_lim.presentation.curve
      (Dom.L_lim.markedCurve.val.curve.ν (LP.e0.lift (Dc.lam LP.b0 z₀))) = _
    rw [← LP.e0.hom_ν, hν_eq, LP.e0.hom_mark, hmark_eq]
  have hnb := Dc.not_branch Dc.mem_V (hKr hz₀K)
  have huniq : ∀ q' : Dom.tree.Preimage, Dom.tree.curveMk q' = Dom.tree.curveMk (LP.qLim Dc z₀) →
      q' = LP.qLim Dc z₀ := by
    intro q' hq'
    by_contra hne
    let p' := LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm q')
    refine hnb ⟨p', fun hpp => hne ?_, ?_⟩
    · have : LP.e0.lift p' = LP.e0.lift (Dc.lam LP.b0 z₀) := congrArg LP.e0.lift hpp.symm
      rw [Diffeomorph.apply_symm_apply] at this
      have := congrArg Dom.L_lim.presentation.normal this
      rw [Homeomorph.apply_symm_apply] at this
      exact this
    · apply LP.e0.hom.injective
      rw [LP.e0.hom_ν, LP.e0.hom_ν]
      apply Dom.L_lim.presentation.curve.injective
      change Dom.L_lim.presentation.curve (Dom.L_lim.presentation.marked.curve.ν (LP.e0.lift (Dc.lam LP.b0 z₀))) =
        Dom.L_lim.presentation.curve (Dom.L_lim.presentation.marked.curve.ν (LP.e0.lift p'))
      rw [Dom.L_lim.presentation.commute, Dom.L_lim.presentation.commute]
      have hp' : Dom.L_lim.presentation.normal (LP.e0.lift p') = q' := by simp [p']
      rw [hp']
      exact hq'.symm
  have hq0 := hKp z₀ hz₀K
  fin_cases j
  · dsimp only at hck
    have hk0 : 0 < Dom.k := by have := Dom.tree.one_le; omega
    have hq_eq : Dom.tree.negPoint ⟨0, hk0⟩ = LP.qLim Dc z₀ := by
      refine huniq _ ?_
      rw [hck]
      change _ = Dom.L_lim.presentation.curve (Dom.L_lim.presentation.marked.mark 0)
      rw [Dom.L_lim.presentation.minus]
      simp [AN.FloerCylinderTree.markPoint, hk0]
    have hi0 : i = ⟨0, hk0⟩ := by
      have hp1 : Dom.tree.pieceOf (LP.qLim Dc z₀).1 = i := hq0.1
      rw [← hq_eq] at hp1
      exact hp1.symm.trans (Dom.tree.main_piece ⟨0, hk0⟩)
    exact hq0.2 (Or.inl (by rw [← hq_eq, hi0]))
  · dsimp only at hck
    have hkl : Dom.k - 1 < Dom.k := by have := Dom.tree.one_le; omega
    have hq_eq : Dom.tree.posPoint ⟨Dom.k - 1, hkl⟩ = LP.qLim Dc z₀ := by
      refine huniq _ ?_
      rw [hck]
      change _ = Dom.L_lim.presentation.curve (Dom.L_lim.presentation.marked.mark 1)
      rw [Dom.L_lim.presentation.plus]
      simp [AN.FloerCylinderTree.markPoint]
    have hil : i = ⟨Dom.k - 1, hkl⟩ := by
      have hp1 : Dom.tree.pieceOf (LP.qLim Dc z₀).1 = i := hq0.1
      rw [← hq_eq] at hp1
      exact hp1.symm.trans (Dom.tree.main_piece ⟨Dom.k - 1, hkl⟩)
    exact hq0.2 (Or.inr (by rw [← hq_eq, hil]; rfl))

theorem eventually_piece_and_cyl_on_compact (Dc : DiscChart LP.P LP.b0)
    {i : Fin Dom.k} {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ Metric.ball (0 : ℂ) Dc.r)
    (hKp : ∀ z ∈ K, LP.qLim Dc z ∈ Dom.tree.puncturedNorm i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, LP.b m ∈ Dc.V ∧ ∀ z ∈ K,
      (LP.qSeq Dc m z).2 ∈ AN.cylinderDomain (LP.rep m).tree.main (LP.rep m).tree.negEnd
        (LP.rep m).tree.posEnd ((LP.rep m).tree.pieceOf (LP.qSeq Dc m z).1) (LP.qSeq Dc m z).1 ∧
      (LP.rep m).tree.pieceOf (LP.qSeq Dc m z).1 = Dom.pieceIdx (LP.ρ m) i ∧
      dist ((LP.rep m).tree.cylinder ((LP.rep m).tree.pieceOf (LP.qSeq Dc m z).1)
        (LP.qSeq Dc m z).1 (LP.qSeq Dc m z).2).1
        (Dom.tree.cylinder i (LP.qLim Dc z).1 (LP.qLim Dc z).2).1 < ε ∧
      |(((LP.rep m).tree.cylinder ((LP.rep m).tree.pieceOf (LP.qSeq Dc m z).1)
        (LP.qSeq Dc m z).1 (LP.qSeq Dc m z).2).2 - Dom.sShift (LP.ρ m) i) -
        (Dom.tree.cylinder i (LP.qLim Dc z).1 (LP.qLim Dc z).2).2| < ε := by
  have hval := LP.eventually_valid_on_compact Dc hK hKr hKp
  by_contra hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hnot).and_eventually hval)
  have hchoose : ∀ k, ∃ z ∈ K,
      ¬((LP.rep (φ k)).tree.pieceOf (LP.qSeq Dc (φ k) z).1 = Dom.pieceIdx (LP.ρ (φ k)) i ∧
        dist ((LP.rep (φ k)).tree.cylinder ((LP.rep (φ k)).tree.pieceOf (LP.qSeq Dc (φ k) z).1)
          (LP.qSeq Dc (φ k) z).1 (LP.qSeq Dc (φ k) z).2).1
          (Dom.tree.cylinder i (LP.qLim Dc z).1 (LP.qLim Dc z).2).1 < ε ∧
        |(((LP.rep (φ k)).tree.cylinder ((LP.rep (φ k)).tree.pieceOf (LP.qSeq Dc (φ k) z).1)
          (LP.qSeq Dc (φ k) z).1 (LP.qSeq Dc (φ k) z).2).2 - Dom.sShift (LP.ρ (φ k)) i) -
          (Dom.tree.cylinder i (LP.qLim Dc z).1 (LP.qLim Dc z).2).2| < ε) := by
    intro k
    have h1 := (hbad k).1
    have h2 := (hbad k).2
    push_neg at h1
    obtain ⟨z, hzK, hz⟩ := h1 h2.1
    exact ⟨z, hzK, fun ⟨hA, hB, hC⟩ => not_le.mpr hC (hz (h2.2 z hzK) hA hB)⟩
  choose z hzK hzbad using hchoose
  haveI : FirstCountableTopology ℂ := ⟨fun _ => Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated⟩
  obtain ⟨z₀, hz₀K, σ', hσ', hzt⟩ := hK.tendsto_subseq hzK
  let ψk : ℕ → ℕ := fun k => φ (σ' k)
  have hψk : Tendsto ψk atTop atTop := hφ.tendsto_atTop.comp hσ'.tendsto_atTop
  have hpt : letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun k => (S.L (LP.sub (ψk k))).point (LP.qSeq Dc (ψk k) (z (σ' k))))
        atTop (𝓝 (Dom.L_lim.point (LP.qLim Dc z₀))) :=
    LP.tendsto_point_qSeq Dc hψk hzt (hKr hz₀K)
  have hdom : ∀ k, (LP.qSeq Dc (ψk k) (z (σ' k))).2 ∈
      AN.cylinderDomain (LP.rep (ψk k)).tree.main (LP.rep (ψk k)).tree.negEnd
        (LP.rep (ψk k)).tree.posEnd
        ((LP.rep (ψk k)).tree.pieceOf (LP.qSeq Dc (ψk k) (z (σ' k))).1)
        (LP.qSeq Dc (ψk k) (z (σ' k))).1 :=
    fun k => (hbad (σ' k)).2.2 (z (σ' k)) (hzK (σ' k))
  obtain ⟨hpiece, ht_lim, hs_lim⟩ :=
    Dom.punctured_tendsto_of_subseq LP.ρ_mono.tendsto_atTop hψk i (LP.qLim Dc z₀)
      (hKp z₀ hz₀K) (fun k => LP.qSeq Dc (ψk k) (z (σ' k))) hdom hpt
  have hcyl_cont : ContinuousAt (fun w => Dom.tree.cylinder i (LP.qLim Dc 0).1 (LP.qLim Dc w).2) z₀ := by
    have hbr : (LP.qLim Dc z₀).1 = (LP.qLim Dc 0).1 := LP.qLim_branch_const Dc (hKr hz₀K)
    have hpc : Dom.tree.pieceOf (LP.qLim Dc 0).1 = i := hbr ▸ (hKp z₀ hz₀K).1
    have hmem : (LP.qLim Dc z₀).2 ∈ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd
        Dom.tree.posEnd i (LP.qLim Dc 0).1 :=
      (Dom.tree.mem_cylinderDomain_iff i _ hpc _).mpr (by
        have h1 := hKp z₀ hz₀K; rwa [← hbr])
    have hc1 := (continuousOn_cylinder Dom.tree i _ hpc).continuousAt
      ((isOpen_cylinderDomain Dom.tree i _).mem_nhds hmem)
    have hc2 := (continuous_snd.comp_continuousOn (LP.qLim_contOn Dc)).continuousAt
      (Metric.isOpen_ball.mem_nhds (hKr hz₀K))
    exact hc1.comp (f := fun w => (LP.qLim Dc w).2) hc2
  have hbr_z : ∀ k, (LP.qLim Dc (z (σ' k))).1 = (LP.qLim Dc 0).1 :=
    fun k => LP.qLim_branch_const Dc (hKr (hzK (σ' k)))
  have hbr_z0 : (LP.qLim Dc z₀).1 = (LP.qLim Dc 0).1 := LP.qLim_branch_const Dc (hKr hz₀K)
  have ht_z : Tendsto (fun k => (Dom.tree.cylinder i (LP.qLim Dc (z (σ' k))).1
      (LP.qLim Dc (z (σ' k))).2).1) atTop
      (𝓝 (Dom.tree.cylinder i (LP.qLim Dc z₀).1 (LP.qLim Dc z₀).2).1) := by
    have h1 := (continuous_fst.continuousAt.comp hcyl_cont).tendsto.comp hzt
    simpa only [hbr_z, hbr_z0] using h1
  have hs_z : Tendsto (fun k => (Dom.tree.cylinder i (LP.qLim Dc (z (σ' k))).1
      (LP.qLim Dc (z (σ' k))).2).2) atTop
      (𝓝 (Dom.tree.cylinder i (LP.qLim Dc z₀).1 (LP.qLim Dc z₀).2).2) := by
    have h1 := (continuous_snd.continuousAt.comp hcyl_cont).tendsto.comp hzt
    simpa only [hbr_z, hbr_z0] using h1
  have hdt : ∀ᶠ k in atTop, dist ((LP.rep (ψk k)).tree.cylinder
      ((LP.rep (ψk k)).tree.pieceOf (LP.qSeq Dc (ψk k) (z (σ' k))).1)
      (LP.qSeq Dc (ψk k) (z (σ' k))).1 (LP.qSeq Dc (ψk k) (z (σ' k))).2).1
      (Dom.tree.cylinder i (LP.qLim Dc (z (σ' k))).1 (LP.qLim Dc (z (σ' k))).2).1 < ε := by
    have h1 := ht_lim.dist ht_z
    rw [dist_self] at h1
    exact h1.eventually (Iio_mem_nhds hε)
  have hds : ∀ᶠ k in atTop, |(((LP.rep (ψk k)).tree.cylinder
      ((LP.rep (ψk k)).tree.pieceOf (LP.qSeq Dc (ψk k) (z (σ' k))).1)
      (LP.qSeq Dc (ψk k) (z (σ' k))).1 (LP.qSeq Dc (ψk k) (z (σ' k))).2).2 -
      Dom.sShift (LP.ρ (ψk k)) i) -
      (Dom.tree.cylinder i (LP.qLim Dc (z (σ' k))).1 (LP.qLim Dc (z (σ' k))).2).2| < ε := by
    have h1 := (hs_lim.sub hs_z).abs
    rw [sub_self, abs_zero] at h1
    exact h1.eventually (Iio_mem_nhds hε)
  obtain ⟨k, hpk, htk, hsk⟩ := (hpiece.and (hdt.and hds)).exists
  exact hzbad (σ' k) ⟨hpk, htk, hsk⟩

end LimPatch

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end

import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowRegFundParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.NervePairing
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.StairCechEval
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.ZeroChartBridge
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_RegularFundamental
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free

/-!
# Prop. 5.3.4 regular zero-locus fundamental-class match from the rigid Čech bridge

Proves `AgreementParts.RegularZeroFundamentalMatchOfBridge` (`XT3_SECTION_AGREE_SHADOW_REG_FUND_MATCH`)
with the explicit universal sign `shadowRegSign n r = regularSign n r * chainSign (-(n - r : ℤ))`,
which equals `(-1 : ℤˣ) ^ (n - r) * crossSign r (n - r)`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

/-- Explicit universal sign relating `D.z d hdr` (under `polyhedralImage`) to the regular
fundamental class `VFC.fundamental oB oE s c`, depending only on `(n, r)`. -/
def shadowRegSign (n r : ℕ) : ℤˣ :=
  EulerData.Sign.RegularCase.regularSign n r *
    ImplicitAtlas.Full.SA.chainSign (-((n - r : ℕ) : ℤ))

/-- Explicit closed-form formula for `shadowRegSign`:
`shadowRegSign n r = (-1 : ℤˣ) ^ (n - r) * crossSign r (n - r)`. -/
theorem shadowRegSign_eq (n r : ℕ) :
    shadowRegSign n r =
      (-1 : ℤˣ) ^ (n - r) * EulerData.Sign.RegularCase.crossSign r (n - r) := by
  unfold shadowRegSign EulerData.Sign.RegularCase.regularSign
    EulerData.Sign.RegularCase.stairSign ImplicitAtlas.Full.SA.chainSign
  rw [mul_right_comm]
  congr 1
  generalize n - r = d
  have h1 : (-(d : ℤ)) * (-(d : ℤ) + 1) / 2 = ((d * (d - 1) / 2 : ℕ) : ℤ) := by
    cases d with
    | zero => simp
    | succ k =>
      have heq : (-((k + 1 : ℕ) : ℤ)) * (-((k + 1 : ℕ) : ℤ) + 1) = (((k + 1) * k : ℕ) : ℤ) := by
        push_cast; ring
      rw [heq]; norm_num [Nat.add_sub_cancel]
  rw [h1, zpow_natCast, ← pow_add]
  have hsum : d * (d + 1) / 2 + d * (d - 1) / 2 = d * d := by
    cases d with
    | zero => rfl
    | succ k =>
      obtain ⟨q, hq⟩ := Nat.even_mul_pred_self (k + 1)
      simp only [Nat.add_sub_cancel] at hq ⊢
      have h1 : (k + 1) * (k + 1 + 1) = 2 * (q + (k + 1)) := by nlinarith
      have h2 : (k + 1) * k = 2 * q := by linarith
      rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
      nlinarith
  rw [hsum]
  have hpar : ∀ m : ℕ, (-1 : ℤˣ) ^ (m * m) = (-1 : ℤˣ) ^ m := fun m => by
    obtain ⟨q, hq⟩ := Nat.even_mul_pred_self m
    have hm : m * m = m + 2 * q := by
      cases m with
      | zero => simp at hq; linarith
      | succ k => simp only [Nat.add_sub_cancel] at hq; nlinarith
    rw [hm, pow_add, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, mul_one]
  exact hpar d

private theorem rn_orientation_sheet (d : ℕ) (a : ℚ) :
    ∃ (U : Set (VFC.Rn d)) (z : (VFC.CQ (VFC.Rn d)).X d), IsOpen U ∧ (0 : VFC.Rn d) ∈ U ∧
      VFC.cycleOver U z ∧
      ∀ y ∈ U, ∀ (ψ : PartialHomeomorph (VFC.Rn d) (VFC.Rn d)) (L : VFC.Rn d →L[ℝ] VFC.Rn d),
        0 ∈ ψ.source → ψ 0 = y → HasFDerivAt ψ L 0 → LinearMap.det L.toLinearMap ≠ 0 →
        VFC.atPoint z y ψ (if 0 < LinearMap.det L.toLinearMap then a else -a) := by
  let φ := PartialHomeomorph.refl (VFC.Rn d)
  obtain ⟨ε₀, ρ, σ₀, U, hε₀, hρ, hball, hnorm, hσ₀, hU, hUo, hφ0U, _, hbd⟩ := VFC.simplex_nbhd φ a (Set.mem_univ 0)
  refine ⟨U, VFC.simplexChain σ₀ a, hUo, hφ0U, hbd, fun y hy ψ L hψ0 hψy hL hdet => ?_⟩
  rw [hU] at hy; obtain ⟨y₀, hy₀, rfl⟩ := hy
  obtain ⟨ε, σ, hε, hσ, b, w, hbw⟩ := VFC.cong_local_degree_chart φ ψ L ε₀ ρ σ₀ y₀ hε₀ hρ hball hnorm hσ₀ hy₀.1 hy₀.2 hψ0 hψy hL hdet
  refine ⟨ε, hε, σ, hσ, a • b, a • w, ?_⟩
  have h1 : VFC.simplexChain σ₀ a = a • VFC.simplexChain σ₀ 1 := by rw [VFC.SimplexSheet.smul_simplexChain, mul_one]
  have h2 : (VFC.CQ (VFC.Rn d)).d (d + 1) d (a • b) = a • (VFC.CQ (VFC.Rn d)).d (d + 1) d b := map_smul _ _ _
  have h3 : VFC.onChains d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({φ y₀}ᶜ : Set (VFC.Rn d)), VFC.Rn d)) (a • w) =
      a • VFC.onChains d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({φ y₀}ᶜ : Set (VFC.Rn d)), VFC.Rn d)) w := by
    simp only [VFC.onChains, map_smul]
  rw [h1, hbw, h2, h3, smul_add, smul_add, VFC.SimplexSheet.smul_simplexChain]; split_ifs <;> simp

/-- Regular fundamental-class match for the explicit sign `shadowRegSign`. -/
theorem regularZeroFundamentalMatch_of_bridge :
    AgreementParts.RegularZeroRigidFunctionalBridge →
      AgreementParts.RegularZeroFundamentalMatchFor shadowRegSign := by
  intro hBridge B _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ _ _ _ hs d hdr D c hc hZ
  have hpc := NeighborhoodShadow.polyhedralComparison_proved
  let y_sing : VFC.HQ d ↥(VFC.zeros s) :=
    polyhedralImage ↥(VFC.zeros s) hZ d (((shadowRegSign n r : ℤ)) • D.z d hdr)
  have hM : Shadow.Matches d (((shadowRegSign n r : ℤ)) • D.z d hdr) y_sing :=
    (((hpc.1 ↥(VFC.zeros s) hZ).2.2 d).2.1 _ _).mpr rfl
  have hreg_fund := XT3PertGen.regular_fundamental oB oE D.hor s d hdr D.hcompact hs
  obtain ⟨c₀, hc₀, huniq⟩ := hreg_fund.2
  rw [huniq c hc]; apply huniq y_sing; refine ⟨hreg_fund.1, ?_⟩
  obtain ⟨z_cyc, hz_cyc⟩ := (ModuleCat.epi_iff_surjective ((VFC.CQ ↥(VFC.zeros s)).homologyπ d)).1
    inferInstance y_sing
  obtain ⟨y_st, hy_st⟩ := (ModuleCat.epi_iff_surjective
    ((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).homologyπ (-(d : ℤ)))).1 inferInstance (D.z d hdr)
  let sgn : ℚ := ((shadowRegSign n r : ℤ) : ℚ)
  have hy_st_sgn : ((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).homologyπ (-(d : ℤ))).hom
      (sgn • y_st) = ((shadowRegSign n r : ℤ)) • D.z d hdr := by
    rw [map_smul, hy_st]; exact Int.cast_smul_eq_zsmul ℚ (shadowRegSign n r : ℤ) (D.z d hdr)
  have hlo : GA.LocallyOrientable A.toGA :=
    GA.locallyOrientableOver_of_subsingleton A.toGA ℤ fun I =>
      (inferInstance : Subsingleton (∀ _ : ↥I, Unit))
  obtain ⟨v, hv, _⟩ :=
    (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.proved A.toGA ℚ D.h' D.O).1
      hlo D.I'.e (D.hI ▸ D.hci)
  refine ⟨((VFC.CQ ↥(VFC.zeros s)).iCycles d).hom z_cyc, ⟨z_cyc, rfl, hz_cyc⟩, ?_⟩
  intro x φ_any a_any hφ_any
  haveI : SecondCountableTopology ↥(VFC.zeros s) :=
    XT3PertGen.secondCountable_compact_subset (n := n) D.hcompact
  obtain ⟨z_c, ⟨zc_cyc, rfl, _⟩, hzc_at⟩ := hc₀.2
  obtain ⟨P, L, δ₀, hδ₀, φ_x, U_or, hxP, hP0, hxU, hP_src, hU_or, hφ_src, hφ_P, _, hφ_zc,
      Q, M, hLM, hPQ, hQd⟩ := exists_smooth_zeroChart_data oB oE D.hor s hdr hs x
  let sE_x := VFC.frameSign (EuclideanSpace.basisFun (Fin r) ℝ).toBasis (VFC.fibreOrientation oE x.val)
  let sB_x := VFC.frameSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (oB x.val)
  let a_x : ℚ := Frame.detSign L * sE_x * sB_x
  suffices hzy_at_x : VFC.atPoint (((VFC.CQ ↥(VFC.zeros s)).iCycles d).hom z_cyc) x φ_x a_x by
    have hsame := (VFC.at_point_congruence d x φ_x a_x hφ_zc.1 hφ_zc.2.1 _ _ (hzc_at x φ_x a_x hφ_zc)).mp hzy_at_x
    exact (VFC.at_point_congruence d x φ_any a_any hφ_any.1 hφ_any.2.1 _ _ (hzc_at x φ_any a_any hφ_any)).mpr hsame
  obtain ⟨U_sh, w_Rn, hU_sh_open, h0_sh, hw_cyc, hw_at⟩ := rn_orientation_sheet d a_x
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hU_sh_open 0 h0_sh
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  let H : Opens B :=
    ⟨(P.source ∩ P ⁻¹' (Set.univ ×ˢ Metric.ball (0 : VFC.Rn d) (δ / 4))) ∩ U_or.1,
      (isOpen_iff_mem_nhds.mpr fun z hz => Filter.inter_mem (P.open_source.mem_nhds hz.1)
        ((P.continuousOn.continuousAt (P.open_source.mem_nhds hz.1)).preimage_mem_nhds
          ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hz.2))).inter U_or.2⟩
  have hxH : x.val ∈ H := ⟨⟨hxP, by
    change P x.val ∈ Set.univ ×ˢ Metric.ball (0 : VFC.Rn d) (δ / 4)
    rw [hP0]; exact ⟨Set.mem_univ _, Metric.mem_ball_self (by linarith)⟩⟩, hxU⟩
  obtain ⟨T_op, hxT, hTH, _, hL_est⟩ := estimate_open L (chartAt (VFC.Rn n) x.val)
    ((linearBlocks r d hdr).symm ∘ Q) ((linearBlocks r d hdr).symm ∘ P) x.val
    (mem_chart_source _ _) H hxH (hLM ▸ split_derivative hdr Q M _ hQd)
    (fun z hz _ => congrArg (linearBlocks r d hdr).symm (hPQ z hz.1.1).symm)
  obtain ⟨c_sq, hc_sq, f, hf, W, hWT, _, _, hf_W, _, _⟩ :=
    test_coordinates (VFC.zeros s) P (fun z hz => (hP_src z hz).2.2.2) x hxP hP0 T_op hxT
  have hW_H : ∀ z ∈ W, z ∈ H := fun z hz => hTH (hWT hz)
  have hw_cond : ∀ z ∈ W, z ∈ (chartAt (VFC.Rn n) x.val).source ∧
      z ∈ (trivializationAt (VFC.Rn r) E x.val).baseSet ∧
      (P z).1 = (trivializationAt (VFC.Rn r) E x.val ((asBundleSection s).toMap r z)).2 := fun z hz =>
    let hp := hP_src z (hW_H z hz).1.1; ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hf_P : ∀ u, (f u).val ∈ P.source ∧ P (f u).val = (0, squeeze d c_sq u) := fun u =>
    ⟨(hW_H _ (hf_W u).1).1.1, (hf_W u).2⟩
  obtain ⟨x_cech, hx_rep, hx_val⟩ := exists_stair_cech_cycle D hs d hdr v hv x.val
    (trivializationAt (VFC.Rn r) E x.val) P L W hw_cond
    (fun z hz y hy => hL_est z (hWT hz) y (hWT hy)) f hf c_sq hc_sq (hf_W 0).1 hf_P
  have hpair := nervePairing_of_bridge hBridge D d hdr v hv (stairPart f hf) (localCocycle f hf)
    (localCocycle_closed f hf) y_st hy_st x_cech hx_rep
  obtain ⟨μ, b_loc, u_loc, hdec⟩ := exists_local_degree_at_zero f hf z_cyc
  have heval := localCocycle_eval_of_decomp f hf z_cyc μ b_loc u_loc hdec (sgn • y_st)
    (by rw [hy_st_sgn, hz_cyc]; exact hM)
  have hμ_eq : μ = a_x := by
    have hor_eq := hU_or (f 0).val (hW_H _ (hf_W 0).1).2 (hw_cond _ (hf_W 0).1).2.1 (hw_cond _ (hf_W 0).1).1
    have hval' : v (nerveCechClass (stairPart f hf) (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) x_cech) =
        ((regularSign n r).val : ℚ) * a_x := by
      rw [hx_val, hor_eq.1, hor_eq.2]; simp only [a_x, sE_x, sB_x]; ring
    have heval' : sgn * localCocycle f hf (evalCoord (stairPart f hf) d
        (((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).iCycles (-(d : ℤ))).hom y_st)) = μ := by
      rw [← heval, map_smul]; unfold evalCoord; simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    have hdnr : n - r = d := by omega
    have hrs_sq : ((regularSign n r).val : ℚ) * ((regularSign n r).val : ℚ) = 1 := by
      rcases Int.units_eq_one_or (regularSign n r) with h | h <;> simp [h]
    have hsgn_eq : sgn = ((regularSign n r).val : ℚ) * ((chainSign (-(d : ℤ)) : ℤˣ) : ℚ) := by
      change ((shadowRegSign n r : ℤ) : ℚ) = _; unfold shadowRegSign; rw [hdnr, Units.val_mul, Int.cast_mul]
    calc μ = sgn * localCocycle f hf (evalCoord (stairPart f hf) d
          (((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).iCycles (-(d : ℤ))).hom y_st)) := heval'.symm
      _ = ((regularSign n r).val : ℚ) * (((chainSign (-(d : ℤ)) : ℤˣ) : ℚ) *
          localCocycle f hf (evalCoord (stairPart f hf) d
            (((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).iCycles (-(d : ℤ))).hom y_st))) := by
        rw [hsgn_eq]; ring
      _ = ((regularSign n r).val : ℚ) * (((regularSign n r).val : ℚ) * a_x) := by rw [hpair, hval']
      _ = (((regularSign n r).val : ℚ) * ((regularSign n r).val : ℚ)) * a_x := by ring
      _ = a_x := by rw [hrs_sq, one_mul]
  let φ_r : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s) :=
    φ_x.restrOpen (Metric.ball (0 : VFC.Rn d) δ) Metric.isOpen_ball
  have hφ_r_src : φ_r.source = Metric.ball (0 : VFC.Rn d) δ := by
    change φ_x.source ∩ Metric.ball (0 : VFC.Rn d) δ = Metric.ball (0 : VFC.Rn d) δ
    rw [hφ_src]; exact Set.inter_eq_right.mpr (Metric.ball_subset_ball (min_le_left _ _))
  have hφ_r_at : VFC.atPoint (((VFC.CQ ↥(VFC.zeros s)).iCycles d).hom z_cyc) x φ_r a_x := by
    refine atPoint_of_baryF_decomp x φ_r δ hδ hφ_r_src hφ_zc.2.1 U_sh w_Rn h0_sh hw_cyc a_x hw_at
      f hf c_sq hc_sq (Metric.ball_subset_ball (min_le_right _ _) |>.trans hball₁) (fun u => ?_)
      z_cyc b_loc u_loc (hμ_eq ▸ hdec)
    have hsq_mem : squeeze d c_sq u ∈ Metric.ball (0 : VFC.Rn d) (δ / 4) := by
      have h2 : P (f u).val ∈ Set.univ ×ˢ Metric.ball (0 : VFC.Rn d) (δ / 4) := (hW_H _ (hf_W u).1).1.2
      rw [(hf_W u).2] at h2; exact h2.2
    refine ⟨hsq_mem, ?_⟩
    have hball0 : squeeze d c_sq u ∈ φ_x.source := hφ_src.symm ▸
      Metric.ball_subset_ball (le_trans (show δ / 4 ≤ δ by linarith) (min_le_left δ₀ δ₁)) hsq_mem
    apply Subtype.ext
    exact P.injOn (hf_P u).1 (hφ_P _ hball0).1 ((hf_P u).2.trans (hφ_P _ hball0).2.symm)
  obtain ⟨ε, hε, σ, hσ, b_f, u_f, hf_eq⟩ := hφ_r_at
  exact ⟨ε, hε, σ, fun t => ⟨(hσ t).1.1, (hσ t).2⟩, b_f, u_f, hf_eq⟩

/-- Main theorem for `XT3_SECTION_AGREE_SHADOW_REG_FUND_MATCH`. -/
theorem proved : AgreementParts.RegularZeroFundamentalMatchOfBridge :=
  fun hBridge => ⟨shadowRegSign, regularZeroFundamentalMatch_of_bridge hBridge⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

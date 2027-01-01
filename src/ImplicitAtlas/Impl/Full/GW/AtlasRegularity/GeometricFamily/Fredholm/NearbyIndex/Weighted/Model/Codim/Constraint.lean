import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Subspace

/-!
# Constraint Map, Bound, and Reverse Kernel Implication

Defines the finite-dimensional `CodimSpace`, the bounded linear map
`codimConstraint : SrcTuple A.dummyData →ₗ[ℝ] CodimSpace`, proves `codim_bound`, and proves
that `srcNorm (s - A.srcMap w ξ) = 0` implies `codimConstraint s = 0`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (sobolevVec_add sobolevVec_smul)
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
  (ae_zero_of_chartSobolevNormVec_eq_zero)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} {p : g.D.P}

/-! ### 1. Tangent projection and `CodimSpace` -/

abbrev CodimSpace (g : G I) (p : g.D.P) : Type :=
  ({j : Fin g.D.N // p.1 j = 0} → I.R) × (Fin g.D.S.stab.ℓ → I.V) × (Fin I.r → I.V)

lemma exists_tangent_proj (i : Fin g.D.S.stab.ℓ) :
    ∃ π : I.V →ₗ[ℝ] I.V, ∀ v : I.V, π v = 0 ↔ v ∈ g.D.S.stab.D.tangent (g.u p (g.tip p i)) := by
  let T := g.D.S.stab.D.tangent (g.u p (g.tip p i))
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl T
  refine ⟨Q.subtype.comp (Submodule.linearProjOfIsCompl Q T hQ.symm), fun v => ?_⟩
  change (Submodule.linearProjOfIsCompl Q T hQ.symm v).1 = 0 ↔ v ∈ T
  have hv_mem : v ∈ T ⊔ Q := hQ.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨t, ht, q, hq, rfl⟩ := Submodule.mem_sup.mp hv_mem
  have hproj : (Submodule.linearProjOfIsCompl Q T hQ.symm (t + q)).1 = q := by
    rw [map_add]
    have h1 : Submodule.linearProjOfIsCompl Q T hQ.symm t = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hQ.symm ⟨t, ht⟩
    have h2 : Submodule.linearProjOfIsCompl Q T hQ.symm q = ⟨q, hq⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hQ.symm ⟨q, hq⟩
    rw [h1, h2, zero_add]
  rw [hproj]
  constructor
  · intro hq0; rw [hq0, add_zero]; exact ht
  · intro htq
    have hqT : q ∈ T := by simpa [add_sub_cancel_left] using T.sub_mem htq ht
    have hqbot : q ∈ T ⊓ Q := ⟨hqT, hq⟩
    rw [hQ.inf_eq_bot] at hqbot
    exact (Submodule.mem_bot ℝ).mp hqbot

/-! ### 2. Full constraint map, bound, and reverse kernel implication -/

lemma exists_codimConstraint {w : W g} (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p) (h0 : (0 : (w.f p).X) ∈ w.dom p) :
    ∃ (L : SrcTuple (modelWeightedAtlasData hg hp).dummyData →ₗ[ℝ] CodimSpace g p),
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2),
          ‖L s‖ ≤ C * srcNorm (modelWeightedAtlasData hg hp).dummyData g.D.k s) ∧
      (∀ s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2),
        L s = 0 →
          (∀ (j : {j : Fin g.D.N // p.1 j = 0}),
            s.2.1 ⟨(j.1, true), j.2⟩ = s.2.1 ⟨(j.1, false), j.2⟩) ∧
          (∀ i : Fin g.D.S.stab.ℓ, ∃ l : Fin g.c.m, ∃ z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l),
            g.c.pos p l z = g.tip p i ∧
            ∃ v : I.V, v ∈ g.D.S.stab.D.tangent (g.u p (g.tip p i)) ∧
              IsPointValue (modelWeightedAtlasData hg hp).S s.1 (.inl l) (g.c.patch p l z)
                (g.frame l z v)) ∧
          (∀ i : Fin I.r, ∃ l : Fin g.c.m, ∃ z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l),
            g.c.pos p l z = w.pts p 0 i ∧
            IsPointValue (modelWeightedAtlasData hg hp).S s.1 (.inl l) (g.c.patch p l z) 0)) ∧
      (∀ s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2),
        ∀ ξ : ↥(FrozenSubspace w p),
          srcNorm (modelWeightedAtlasData hg hp).dummyData g.D.k
            (s - (modelWeightedAtlasData hg hp).srcMap w ξ) = 0 →
          L s = 0) := by
  classical
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  let S := srcSectionsSubmodule hg hp
  choose l_tip z_tip hz_tip hpos_tip using tip_mem_core_disk hg hp
  choose l_pt z_pt hz_pt hpos_pt using pts_mem_core_disk hg hp heq h0
  choose ev_tip K_tip hK_tip hev_tip hbd_tip using fun i =>
    corePointEval_exists hg hp (l_tip i) (z_tip i) (hz_tip i)
  choose ev_pt K_pt hK_pt hev_pt hbd_pt using fun i =>
    corePointEval_exists hg hp (l_pt i) (z_pt i) (hz_pt i)
  choose π_tip hπ_tip using exists_tangent_proj (g := g) (p := p)
  let πCLM : Fin g.D.S.stab.ℓ → I.V →L[ℝ] I.V := fun i => (π_tip i).toContinuousLinearMap
  let L_node : ↥S →ₗ[ℝ] ({j : Fin g.D.N // p.1 j = 0} → I.R) :=
    LinearMap.pi fun j =>
      { toFun := fun s => s.1.2.1 ⟨(j.1, true), j.2⟩ - s.1.2.1 ⟨(j.1, false), j.2⟩
        map_add' := fun s t => by
          show (s.1.2.1 _ + t.1.2.1 _) - (s.1.2.1 _ + t.1.2.1 _) = _
          abel
        map_smul' := fun c s => by
          show c • s.1.2.1 _ - c • s.1.2.1 _ = _
          rw [← smul_sub]; rfl }
  let L_tip : ↥S →ₗ[ℝ] (Fin g.D.S.stab.ℓ → I.V) :=
    LinearMap.pi fun i => (π_tip i).comp (ev_tip i)
  let L_pt : ↥S →ₗ[ℝ] (Fin I.r → I.V) :=
    LinearMap.pi fun i => ev_pt i
  let L₀ : ↥S →ₗ[ℝ] CodimSpace g p := L_node.prod (L_tip.prod L_pt)
  obtain ⟨L, hL⟩ := LinearMap.exists_extend L₀
  have hL_apply : ∀ (s : SrcTuple D) (hs : s ∈ S), L s = L₀ ⟨s, hs⟩ := fun s hs => by
    have := LinearMap.congr_fun hL ⟨s, hs⟩
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype] using this
  let C_tip : ℝ := ∑ i : Fin g.D.S.stab.ℓ, ‖πCLM i‖ * K_tip i
  let C_pt : ℝ := ∑ i : Fin I.r, K_pt i
  let C : ℝ := 1 + C_tip + C_pt
  have hC_nonneg : 0 ≤ C := by
    have h1 : 0 ≤ C_tip := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hK_tip i)
    have h2 : 0 ≤ C_pt := Finset.sum_nonneg fun i _ => hK_pt i
    dsimp only [C]; linarith
  have hsrcNorm_nonneg : ∀ s : SrcTuple D, 0 ≤ srcNorm D g.D.k s := fun s => by
    unfold srcNorm
    refine add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  refine ⟨L, ⟨C, hC_nonneg, fun s hs => ?_⟩, fun s hs hLs => ?_, fun s hs ξ h0norm => ?_⟩
  · rw [hL_apply s hs]
    have hnode_bd : ‖L_node ⟨s, hs⟩‖ ≤ 1 * srcNorm D g.D.k s := by
      rw [one_mul, pi_norm_le_iff_of_nonneg (hsrcNorm_nonneg s)]
      intro j
      have hterm : ∀ e : NodeEnd g p, ‖s.2.1 e‖ ≤ ∑ k, |s.2.1 e k| := fun e => by
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg (s.2.1 e k))]
        intro k
        exact Finset.single_le_sum (fun m _ => abs_nonneg (s.2.1 e m)) (Finset.mem_univ k)
      have he_ne : (⟨(j.1, true), j.2⟩ : NodeEnd g p) ≠ ⟨(j.1, false), j.2⟩ := by
        intro h
        have := congrArg (fun e : NodeEnd g p => e.1.2) h
        simp at this
      have hsum_two : (∑ k, |s.2.1 ⟨(j.1, true), j.2⟩ k|) + (∑ k, |s.2.1 ⟨(j.1, false), j.2⟩ k|) ≤
          srcNorm D g.D.k s := by
        unfold srcNorm
        refine le_add_of_nonneg_of_le
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_
        have hpair : ({⟨(j.1, true), j.2⟩, ⟨(j.1, false), j.2⟩} : Finset (NodeEnd g p)) ⊆
            Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun e : NodeEnd g p => (∑ k, |s.2.1 e k|) +
            endSobolevNormVec (D.endData e).region g.D.k (s.2.2 e))
          hpair (fun e _ _ => add_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg (s.2.1 e k))
            (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
        rw [Finset.sum_pair he_ne] at hle
        have ha : 0 ≤ endSobolevNormVec (D.endData ⟨(j.1, true), j.2⟩).region g.D.k
            (s.2.2 ⟨(j.1, true), j.2⟩) := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        have hb : 0 ≤ endSobolevNormVec (D.endData ⟨(j.1, false), j.2⟩).region g.D.k
            (s.2.2 ⟨(j.1, false), j.2⟩) := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        dsimp only at hle
        change _ ≤ ∑ e : D.E, ((∑ k, |s.2.1 e k|) +
          endSobolevNormVec (D.endData e).region g.D.k (s.2.2 e)) at hle
        linarith
      calc ‖s.2.1 ⟨(j.1, true), j.2⟩ - s.2.1 ⟨(j.1, false), j.2⟩‖
          ≤ ‖s.2.1 ⟨(j.1, true), j.2⟩‖ + ‖s.2.1 ⟨(j.1, false), j.2⟩‖ := norm_sub_le _ _
        _ ≤ (∑ k, |s.2.1 ⟨(j.1, true), j.2⟩ k|) + (∑ k, |s.2.1 ⟨(j.1, false), j.2⟩ k|) :=
            add_le_add (hterm _) (hterm _)
        _ ≤ srcNorm D g.D.k s := hsum_two
    have htip_bd : ‖L_tip ⟨s, hs⟩‖ ≤ C_tip * srcNorm D g.D.k s := by
      have hC_tip_nn : 0 ≤ C_tip := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hK_tip i)
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_tip_nn (hsrcNorm_nonneg s))]
      intro i
      have hle : ‖πCLM i‖ * K_tip i ≤ C_tip :=
        Finset.single_le_sum (fun j _ => mul_nonneg (norm_nonneg _) (hK_tip j)) (Finset.mem_univ i)
      calc ‖πCLM i (ev_tip i ⟨s, hs⟩)‖
          ≤ ‖πCLM i‖ * ‖ev_tip i ⟨s, hs⟩‖ := (πCLM i).le_opNorm _
        _ ≤ ‖πCLM i‖ * (K_tip i * srcNorm D g.D.k s) :=
            mul_le_mul_of_nonneg_left (hbd_tip i ⟨s, hs⟩) (norm_nonneg _)
        _ = (‖πCLM i‖ * K_tip i) * srcNorm D g.D.k s := (mul_assoc _ _ _).symm
        _ ≤ C_tip * srcNorm D g.D.k s := mul_le_mul_of_nonneg_right hle (hsrcNorm_nonneg s)
    have hpt_bd : ‖L_pt ⟨s, hs⟩‖ ≤ C_pt * srcNorm D g.D.k s := by
      have hC_pt_nn : 0 ≤ C_pt := Finset.sum_nonneg fun i _ => hK_pt i
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_pt_nn (hsrcNorm_nonneg s))]
      intro i
      have hle : K_pt i ≤ C_pt := Finset.single_le_sum (fun j _ => hK_pt j) (Finset.mem_univ i)
      exact (hbd_pt i ⟨s, hs⟩).trans (mul_le_mul_of_nonneg_right hle (hsrcNorm_nonneg s))
    have h1 : ‖L_node ⟨s, hs⟩‖ ≤ C * srcNorm D g.D.k s := by
      have hC_tip_nn : 0 ≤ C_tip := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hK_tip i)
      have hC_pt_nn : 0 ≤ C_pt := Finset.sum_nonneg fun i _ => hK_pt i
      have hnn := hsrcNorm_nonneg s
      dsimp only [C]; nlinarith
    have h2 : ‖L_tip ⟨s, hs⟩‖ ≤ C * srcNorm D g.D.k s := by
      have hC_pt_nn : 0 ≤ C_pt := Finset.sum_nonneg fun i _ => hK_pt i
      have hnn := hsrcNorm_nonneg s
      dsimp only [C]; nlinarith
    have h3 : ‖L_pt ⟨s, hs⟩‖ ≤ C * srcNorm D g.D.k s := by
      have hC_tip_nn : 0 ≤ C_tip := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hK_tip i)
      have hnn := hsrcNorm_nonneg s
      dsimp only [C]; nlinarith
    exact max_le h1 (max_le h2 h3)
  · rw [hL_apply s hs] at hLs
    have h1 : L_node ⟨s, hs⟩ = 0 := congrArg Prod.fst hLs
    have h2 : L_tip ⟨s, hs⟩ = 0 := congrArg (fun x => x.2.1) hLs
    have h3 : L_pt ⟨s, hs⟩ = 0 := congrArg (fun x => x.2.2) hLs
    refine ⟨fun j => sub_eq_zero.mp (congrFun h1 j), fun i => ?_, fun i => ?_⟩
    · refine ⟨l_tip i, z_tip i, hz_tip i, hpos_tip i, ev_tip i ⟨s, hs⟩, ?_, hev_tip i ⟨s, hs⟩⟩
      exact (hπ_tip i _).mp (congrFun h2 i)
    · refine ⟨l_pt i, z_pt i, hz_pt i, hpos_pt i, ?_⟩
      have hv0 : ev_pt i ⟨s, hs⟩ = 0 := congrFun h3 i
      have hpv := hev_pt i ⟨s, hs⟩
      rwa [hv0, map_zero] at hpv
  · rw [hL_apply s hs]
    have hsum0 : D.puncturedSobolevNorm g.D.k 2 (s - A.srcMap w ξ).1 = 0 ∧
        ∀ e : NodeEnd g p, (∑ k, |(s - A.srcMap w ξ).2.1 e k|) = 0 := by
      unfold srcNorm at h0norm
      have hp_nn : 0 ≤ D.puncturedSobolevNorm g.D.k 2 (s - A.srcMap w ξ).1 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have he_nn : 0 ≤ ∑ e : NodeEnd g p, ((∑ k, |(s - A.srcMap w ξ).2.1 e k|) +
          endSobolevNormVec (D.endData e).region g.D.k ((s - A.srcMap w ξ).2.2 e)) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      have hboth := (add_eq_zero_iff_of_nonneg hp_nn he_nn).mp h0norm
      refine ⟨hboth.1, fun e => ?_⟩
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).mp hboth.2 e (Finset.mem_univ e)
      exact ((add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).mp he0).1
    have hnode_eq : ∀ e : NodeEnd g p, s.2.1 e = (A.srcMap w ξ).2.1 e := fun e => by
      funext k
      have hk0 : |(s - A.srcMap w ξ).2.1 e k| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp (hsum0.2 e) k (Finset.mem_univ k)
      exact sub_eq_zero.mp (abs_eq_zero.mp hk0)
    have hsq : ∃ r, g.SourceSq p (w.fld p ξ.1) 0 r :=
      (hsp.1 (w.fld p ξ.1) 0).mp ⟨ξ.1, rfl, ξ.2.1⟩
    obtain ⟨r, htip_ξ, a_core, _, hcomp_core, _, _⟩ := hsq
    have hcore_ae : ∀ l : Fin g.c.m,
        s.1 (.inl l) =ᵐ[volume.restrict (D.puncturedCore (.inl l))]
          g.coreField p (w.fld p ξ.1) l := by
      intro l
      have hU_open := isOpen_puncturedCore_model hg hp (.inl l)
      have hU_sub2 : D.puncturedCore (.inl l) ⊆ disk 2 :=
        Set.Subset.trans (fun _ hy => hy.1) (Metric.ball_subset_ball (by norm_num))
      have hsrc_eqOn : EqOn ((A.srcMap w ξ).1 (.inl l)) (g.coreField p (w.fld p ξ.1) l)
          (D.puncturedCore (.inl l)) := by
        intro y hy
        change g.frame l ((coreDiskChart hg hp l) (g.c.patch p l y))
            (w.fld p ξ.1 (g.c.pos p l y)) =
          g.frame l y (w.fld p ξ.1 (g.c.pos p l y))
        have hinv : (coreDiskChart hg hp l) (g.c.patch p l y) = y :=
          (coreDiskChart hg hp l).right_inv (hU_sub2 hy)
        rw [hinv]
      have hsrc_ae : (A.srcMap w ξ).1 (.inl l) =ᵐ[volume.restrict (D.puncturedCore (.inl l))]
          g.coreField p (w.fld p ξ.1) l :=
        (ae_restrict_iff' hU_open.measurableSet).mpr (Eventually.of_forall hsrc_eqOn)
      have hsob_ξ : IsChartSobolevVec (D.puncturedCore (.inl l)) g.D.k 2
          (g.coreField p (w.fld p ξ.1) l) :=
        isChartSobolevVec_of_compactSq hg hp l (hcomp_core l)
      have hsob_diff : IsChartSobolevVec (D.puncturedCore (.inl l)) g.D.k 2
          (s.1 (.inl l) - g.coreField p (w.fld p ξ.1) l) := by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ]
        exact sobolevVec_add hU_open (hs.1.2 (.inl l)) (sobolevVec_smul (-1 : ℝ) hsob_ξ)
      have hdiff_ae : (s - A.srcMap w ξ).1 (.inl l) =ᵐ[volume.restrict (D.puncturedCore (.inl l))]
          (s.1 (.inl l) - g.coreField p (w.fld p ξ.1) l) := by
        filter_upwards [hsrc_ae] with y hy
        change s.1 (.inl l) y - (A.srcMap w ξ).1 (.inl l) y =
          s.1 (.inl l) y - g.coreField p (w.fld p ξ.1) l y
        rw [hy]
      have hnorm_l : chartSobolevNormVec (D.puncturedCore (.inl l)) g.D.k 2
          (s.1 (.inl l) - g.coreField p (w.fld p ξ.1) l) = 0 := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg).mp hsum0.1 (.inl l) (Finset.mem_univ _)
        have hnorm_eq : chartSobolevNormVec (D.puncturedCore (.inl l)) g.D.k 2
            ((s - A.srcMap w ξ).1 (.inl l)) =
          chartSobolevNormVec (D.puncturedCore (.inl l)) g.D.k 2
            (s.1 (.inl l) - g.coreField p (w.fld p ξ.1) l) := by
          unfold chartSobolevNormVec
          refine Finset.sum_congr rfl fun i _ => ?_
          have hci : (fun y => (s.1 (.inl l) - g.coreField p (w.fld p ξ.1) l) y i)
              =ᵐ[volume.restrict (D.puncturedCore (.inl l))]
              (fun y => (s - A.srcMap w ξ).1 (.inl l) y i) :=
            hdiff_ae.symm.mono fun y hy => congrFun hy i
          exact ((localChartAnalysis.2.2.2.1 (D.puncturedCore (.inl l)) hU_open g.D.k 2
            exponent_two).2.1 _ _ hci (hsob_diff i)).2.2.symm
        rwa [← hnorm_eq]
      have hk1 : 1 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
      have hae0 := ae_zero_of_chartSobolevNormVec_eq_zero hk1 hsob_diff hnorm_l
      exact hae0.mono fun y hy => sub_eq_zero.mp hy
    have hcore_pt : ∀ (l : Fin g.c.m) (z : PlaneCoord), z ∈ D.puncturedCore (.inl l) →
        IsPointValue A.S s.1 (.inl l) (g.c.patch p l z)
          (g.frame l z (w.fld p ξ.1 (g.c.pos p l z))) := by
      intro l z hz
      have hU_open := isOpen_puncturedCore_model hg hp (.inl l)
      have hU_sub2 : D.puncturedCore (.inl l) ⊆ disk 2 :=
        Set.Subset.trans (fun _ hy => hy.1) (Metric.ball_subset_ball (by norm_num))
      have hz_src : g.c.patch p l z ∈ (A.S.chart (.inl l)).source := ⟨z, hU_sub2 hz, rfl⟩
      have hchart_z : A.S.chart (.inl l) (g.c.patch p l z) = z :=
        (A.S.chart (.inl l)).right_inv (hU_sub2 hz)
      refine ⟨hz_src, g.coreField p (w.fld p ξ.1) l, D.puncturedCore (.inl l), hU_open,
        by rwa [hchart_z], hU_sub2, (hcomp_core l).1.mono hU_sub2, hcore_ae l, ?_⟩
      rw [hchart_z]; rfl
    apply Prod.ext
    · funext j
      show s.2.1 ⟨(j.1, true), j.2⟩ - s.2.1 ⟨(j.1, false), j.2⟩ = 0
      rw [hnode_eq, hnode_eq]
      exact sub_self _
    · apply Prod.ext
      · funext i
        show π_tip i (ev_tip i ⟨s, hs⟩) = 0
        have heq_v : ev_tip i ⟨s, hs⟩ = w.fld p ξ.1 (g.tip p i) := by
          apply (g.frame (l_tip i) (z_tip i)).injective
          have hpv := hcore_pt (l_tip i) (z_tip i) (hz_tip i)
          rw [hpos_tip i] at hpv
          exact pointValue_unique (hev_tip i ⟨s, hs⟩) hpv
        rw [heq_v]
        exact (hπ_tip i _).mpr (htip_ξ i)
      · funext i
        show ev_pt i ⟨s, hs⟩ = 0
        apply (g.frame (l_pt i) (z_pt i)).injective
        rw [map_zero]
        have hpv := hcore_pt (l_pt i) (z_pt i) (hz_pt i)
        rw [hpos_pt i, ξ.2.2 i, map_zero] at hpv
        exact pointValue_unique (hev_pt i ⟨s, hs⟩) hpv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

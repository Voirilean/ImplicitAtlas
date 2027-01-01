import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.SingularLocalEval
import VirtualFundamentalClass.Specs.RelativeOrientation

/-! # Local point-homology and open-ball excision helpers for `ZeroChartBridge` -/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
section LocalExcisionSplit

theorem mem_Sm_iff {X κ : Type} [TopologicalSpace X] (U : κ → Set X) (m : ℕ) (z : singularChain ℚ X m) :
    z ∈ Sm ℚ U m ↔ ∀ σ : C(VFC.DeltaQ m, X), σ ∈ z.support → ∃ t, Set.range σ ⊆ U t := by
  constructor
  · intro hz
    refine Submodule.span_induction (p := fun w _ => ∀ σ : C(VFC.DeltaQ m, X), σ ∈ w.support → ∃ t, Set.range σ ⊆ U t) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨σ, hσ, rfl⟩ τ hτ; rw [Finsupp.mem_support_iff] at hτ
      have heq : τ = σ := by by_contra hne; exact hτ (Finsupp.single_eq_of_ne (Ne.symm hne))
      exact heq ▸ hσ
    · intro σ hσ; simp at hσ
    · intro x y _ _ hx hy σ hσ; rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h; exact hx σ h; exact hy σ h
    · intro a x _ hx σ hσ; exact hx σ (Finsupp.support_smul hσ)
  · intro h; let z' : C(VFC.DeltaQ m, X) →₀ ℚ := z
    change z' ∈ Sm ℚ U m; rw [← Finsupp.sum_single z', Finsupp.sum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    rw [show Finsupp.single σ (z' σ) = (z' σ) • single ℚ σ 1 by
      change Finsupp.single σ (z' σ) = (z' σ) • Finsupp.single σ 1; rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, h σ hσ, rfl⟩)

/-- Positive dilation `v ↦ ε • v` acts as `+1` on `HA.pointH ℚ 0 d`. -/
theorem pointMap_smul_pos {d : ℕ} (ε : ℝ) (hε : 0 < ε) (a : HA.pointH ℚ (0 : VFC.Rn d) d) :
    HA.pointMap ℚ (0 : VFC.Rn d) 0 d ⟨fun v => ε • v, continuous_const.smul continuous_id⟩
      (fun _ hv h0 => hv ((smul_eq_zero.mp h0).resolve_left hε.ne')) a = a := by
  let L : VFC.Rn d ≃L[ℝ] VFC.Rn d :=
    { toFun := (ε • ·), invFun := (ε⁻¹ • ·), map_add' := smul_add ε, map_smul' := smul_comm ε,
      left_inv := fun v => by simp [inv_smul_smul₀ hε.ne'], right_inv := fun v => by simp [smul_inv_smul₀ hε.ne'],
      continuous_toFun := continuous_const.smul continuous_id, continuous_invFun := continuous_const.smul continuous_id }
  have hdet : Frame.detSign L = 1 := by
    unfold Frame.detSign
    have hd : LinearMap.det (L.toLinearEquiv : VFC.Rn d →ₗ[ℝ] VFC.Rn d) = ε ^ d := by
      rw [show (L.toLinearEquiv : VFC.Rn d →ₗ[ℝ] VFC.Rn d) = ε • LinearMap.id by ext v; simp [L],
        LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [if_pos (hd ▸ pow_pos hε d)]
  have hm : Set.MapsTo (⟨L, L.continuous⟩ : C(VFC.Rn d, VFC.Rn d)) ({0} : Set (VFC.Rn d))ᶜ ({0} : Set (VFC.Rn d))ᶜ :=
    fun v hv h0 => by change ε • v = (0 : VFC.Rn d) at h0; exact hv ((smul_eq_zero.mp h0).resolve_left hε.ne')
  obtain ⟨h, hh0, hhact⟩ := Frame.map_generator d L hm
  obtain ⟨_, _, hbij⟩ := barySimp_generates_pointH d
  obtain ⟨c₁, hc₁⟩ := hbij.2 h; obtain ⟨c₂, hc₂⟩ := hbij.2 a; dsimp only at hc₁ hc₂
  have hc₁0 : c₁ ≠ 0 := fun h0 => hh0 (by rw [← hc₁, h0, zero_smul])
  have ha_eq : a = (c₂ * c₁⁻¹) • h := by rw [← hc₂, ← hc₁, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁0, mul_one]
  change (HomologicalComplex.homologyMap (HA.pairMap ℚ ({0}ᶜ) ({0}ᶜ) ⟨L, L.continuous⟩ hm) d).hom a = a
  rw [ha_eq, map_smul, hhact, hdet, one_smul]

/-- `barySimplex ε` and `barySimp d` represent the same class in `HA.pointH ℚ 0 d` for `ε > 0`. -/
theorem barySimplex_pointH_eq {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z₀ : (HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).cycles d)
    (hz₀ : ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).iCycles d).hom z₀ =
      ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn d))).f d).hom' (single ℚ (Frame.barySimp d) 1)) :
    let σ_ε : C(VFC.DeltaQ d, VFC.Rn d) := ⟨VFC.barySimplex ε, VFC.continuous_barySimplex ε⟩
    ∃ z_ε : (HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).cycles d,
      ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).iCycles d).hom z_ε =
        ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn d))).f d).hom' (single ℚ σ_ε 1) ∧
      ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).homologyπ d).hom z_ε =
        ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).homologyπ d).hom z₀ := by
  intro σ_ε
  let dil : C(VFC.Rn d, VFC.Rn d) := ⟨fun v => ε • v, continuous_const.smul continuous_id⟩
  have hm : Set.MapsTo dil ({0}ᶜ : Set (VFC.Rn d)) ({0}ᶜ : Set (VFC.Rn d)) :=
    fun _ hv h0 => hv ((smul_eq_zero.mp h0).resolve_left hε.ne')
  let pmap := HA.pairMap ℚ ({0}ᶜ) ({0}ᶜ) dil hm; let z_ε := HomologicalComplex.cyclesMap pmap d z₀; refine ⟨z_ε, ?_, ?_⟩
  · have hci : ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).iCycles d).hom z_ε =
        (pmap.f d).hom (((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).iCycles d).hom z₀) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i pmap d) z₀
    rw [hci, hz₀]
    refine (congrArg (fun φ => (φ.f d).hom' (single ℚ (Frame.barySimp d) 1))
      (HA.pairMap_proj ℚ ({0}ᶜ) ({0}ᶜ) dil hm)).trans (congrArg ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn d))).f d).hom' ?_)
    change push ℚ d dil (single ℚ (Frame.barySimp d) 1) = single ℚ σ_ε 1
    rw [push_single]; congr 1; ext u i; change ε * (1 * _) = ε * _; rw [one_mul]
  · have hnat : ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).homologyπ d).hom z_ε =
        (HomologicalComplex.homologyMap pmap d).hom (((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).homologyπ d).hom z₀) :=
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality pmap d) z₀).symm
    rw [hnat]; exact pointMap_smul_pos ε hε _

/-- Two chains with equal image in `HA.pointH ℚ x d` satisfy `VFC.sameOver {x}`. -/
theorem sameOver_of_pointH_eq {X : Type} [TopologicalSpace X] {d : ℕ} (x : X)
    (z₁ z₂ : (VFC.CQ X).X d) (c₁ c₂ : (HA.singularPair ℚ ({x}ᶜ : Set X)).cycles d)
    (hc₁ : ((HA.singularPair ℚ ({x}ᶜ : Set X)).iCycles d).hom c₁ = ((HA.singularPairProj ℚ ({x}ᶜ : Set X)).f d).hom' z₁)
    (hc₂ : ((HA.singularPair ℚ ({x}ᶜ : Set X)).iCycles d).hom c₂ = ((HA.singularPairProj ℚ ({x}ᶜ : Set X)).f d).hom' z₂)
    (h : ((HA.singularPair ℚ ({x}ᶜ : Set X)).homologyπ d).hom c₁ = ((HA.singularPair ℚ ({x}ᶜ : Set X)).homologyπ d).hom c₂) :
    VFC.sameOver {x} z₁ z₂ := by
  let proj := HA.singularPairProj ℚ ({x}ᶜ : Set X)
  have hex : (ShortComplex.mk ((HA.singularPair ℚ ({x}ᶜ : Set X)).toCycles (d + 1) d)
      ((HA.singularPair ℚ ({x}ᶜ : Set X)).homologyπ d)
      ((HA.singularPair ℚ ({x}ᶜ : Set X)).toCycles_comp_homologyπ (d + 1) d)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ ((HA.singularPair ℚ ({x}ᶜ : Set X)).homologyIsCokernel (d + 1) d (ChainComplex.prev ℕ d))
  obtain ⟨b_rel, hb_rel⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex (c₂ - c₁)
    (show (HA.singularPair ℚ ({x}ᶜ : Set X)).homologyπ d (c₂ - c₁) = 0 by rw [map_sub, h, sub_self])
  have hepi : Epi (proj.f (d + 1)) := by unfold proj HA.singularPairProj; infer_instance
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (proj.f (d + 1))).1 hepi b_rel
  let z₁' : singularChain ℚ X d := z₁; let z₂' : singularChain ℚ X d := z₂
  have hker : (proj.f d).hom' ((z₂' - z₁') - bd ℚ d b) = 0 := by
    have hti : ((HA.singularPair ℚ ({x}ᶜ : Set X)).iCycles d).hom (((HA.singularPair ℚ ({x}ᶜ : Set X)).toCycles (d + 1) d).hom b_rel) =
        ((HA.singularPair ℚ ({x}ᶜ : Set X)).d (d + 1) d).hom b_rel :=
      ConcreteCategory.congr_hom ((HA.singularPair ℚ ({x}ᶜ : Set X)).toCycles_i (d + 1) d) b_rel
    rw [map_sub, map_sub, ← hc₂, ← hc₁, ← map_sub, ← hb_rel]
    change ((HA.singularPair ℚ ({x}ᶜ : Set X)).iCycles d).hom (((HA.singularPair ℚ ({x}ᶜ : Set X)).toCycles (d + 1) d).hom b_rel) - _ = 0
    rw [hti]; change ((HA.singularPair ℚ ({x}ᶜ : Set X)).d (d + 1) d).hom' b_rel - _ = 0
    rw [← hb]; change ((HA.singularPair ℚ ({x}ᶜ : Set X)).d (d + 1) d).hom' ((proj.f (d + 1)).hom' b) - _ = 0
    rw [HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd ℚ ({x}ᶜ : Set X) d b, sub_self]
  obtain ⟨u, hu⟩ := (projected_eq ℚ ({x}ᶜ : Set X) d _).1 hker
  refine ⟨b, u, ?_⟩
  change z₂' = z₁' + bd ℚ d b + push ℚ d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({x}ᶜ : Set X), X)) u; rw [hu]; abel

/-- For small `ε`, `VFC.barySimplex ε` lands inside `Metric.ball 0 δ`. -/
theorem exists_barySimplex_in_ball {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : VFC.DeltaQ d, VFC.barySimplex ε t ∈ Metric.ball (0 : VFC.Rn d) δ := by
  let ε := δ / (2 * (Real.sqrt d + 1)); have hden : (0 : ℝ) < 2 * (Real.sqrt d + 1) := by positivity
  have hε : 0 < ε := div_pos hδ hden; refine ⟨ε, hε, fun t => ?_⟩; rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  have hpt : ∀ i : Fin d, ‖VFC.barySimplex ε t i‖ ^ 2 ≤ ε ^ 2 := fun i => by
    have habs : |((t.val i.succ : ℝ) - 1 / ((d : ℝ) + 1))| < 1 := by rw [abs_lt]; simpa [VFC.barySimplex] using barySimplex_mem_interior (d := d) t i
    have hle : ‖VFC.barySimplex ε t i‖ ≤ ε := by rw [Real.norm_eq_abs]; change |ε * _| ≤ ε; rw [abs_mul, abs_of_pos hε]; nlinarith [habs]
    nlinarith [norm_nonneg (VFC.barySimplex ε t i)]
  have hle : Real.sqrt (∑ i : Fin d, ‖VFC.barySimplex ε t i‖ ^ 2) ≤ ε * Real.sqrt d :=
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hpt i)).trans_eq (by simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hε.le, mul_comm])
  exact lt_of_le_of_lt hle (by have h1 : ε * Real.sqrt d < ε * (2 * (Real.sqrt d + 1)) := mul_lt_mul_of_pos_left (by linarith [Real.sqrt_nonneg d]) hε; rwa [div_mul_cancel₀ δ hden.ne'] at h1)

/-- Split a global `(k + 1)`-cycle `z_cyc` on `X` relative to `φ(K_Rn) ⊆ φ(ball 0 δ)`. -/
theorem split_cycle_in_ball {X : Type} [TopologicalSpace X] [T2Space X] {k : ℕ}
    (φ : PartialHomeomorph (VFC.Rn (k + 1)) X) (δ : ℝ) (hφ_src : φ.source = Metric.ball (0 : VFC.Rn (k + 1)) δ)
    (K_Rn : Set (VFC.Rn (k + 1))) (hK_cp : IsCompact K_Rn) (hK_sub : K_Rn ⊆ Metric.ball (0 : VFC.Rn (k + 1)) δ)
    (z_cyc : (VFC.CQ X).cycles (k + 1)) :
    let d' := k + 1
    let φ_ball : C(↥(Metric.ball (0 : VFC.Rn d') δ), X) :=
      ⟨fun y => φ y.val, φ.continuousOn.comp_continuous continuous_subtype_val fun y => hφ_src.symm ▸ y.2⟩
    let inclB : C(↥(Metric.ball (0 : VFC.Rn d') δ), VFC.Rn d') := ⟨Subtype.val, continuous_subtype_val⟩
    ∃ (z_ball : singularChain ℚ ↥(Metric.ball (0 : VFC.Rn d') δ) d')
      (b₁ : singularChain ℚ X (d' + 1)) (sK : singularChain ℚ X d'),
      ((VFC.CQ X).iCycles d').hom z_cyc = push ℚ d' φ_ball z_ball + sK + bd ℚ d' b₁ ∧
      (∀ σ : C(VFC.DeltaQ d', X), σ ∈ sK.support → Set.range σ ⊆ (φ '' K_Rn)ᶜ) ∧
      VFC.cycleOver K_Rn (push ℚ d' inclB z_ball) ∧
      (∀ p : ↥(Metric.ball (0 : VFC.Rn d') δ), p.val ∈ K_Rn →
        ((HA.singularPair ℚ ({p}ᶜ : Set ↥(Metric.ball (0 : VFC.Rn d') δ))).d d' k).hom'
          (((HA.singularPairProj ℚ ({p}ᶜ)).f d').hom' z_ball) = 0) := by
  intro d' φ_ball inclB
  let U : Set X := φ.target; let K : Set X := φ '' K_Rn
  have hK_sub_U : K ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact φ.map_source (hφ_src.symm ▸ hK_sub hy)
  have hK_X_cp : IsCompact K := hK_cp.image_of_continuousOn (φ.continuousOn.mono (hφ_src.symm ▸ hK_sub))
  let cov : Bool → Set X := fun t => if t then U else Kᶜ
  have hcov_open : ∀ t, IsOpen (cov t) := fun t => by cases t; exact hK_X_cp.isClosed.isOpen_compl; exact φ.open_target
  have hcov_all : ∀ y : X, ∃ t, y ∈ cov t := fun y => by by_cases hy : y ∈ K; exact ⟨true, hK_sub_U hy⟩; exact ⟨false, hy⟩
  have hcy : bd ℚ k (((VFC.CQ X).iCycles d').hom z_cyc) = 0 := ConcreteCategory.congr_hom ((VFC.CQ X).iCycles_d d' k) z_cyc
  obtain ⟨s_all, hs_mem, b₁, hb₁⟩ := smallSimplices_boundary ℚ X Bool cov hcov_open hcov_all k
    (((VFC.CQ X).iCycles d').hom z_cyc) (by change bd ℚ k _ ∈ _; rw [hcy]; exact zero_mem _)
  change ((VFC.CQ X).iCycles d').hom z_cyc = s_all + bd ℚ d' b₁ at hb₁
  let sU : singularChain ℚ X d' := s_all.filter fun (σ : C(VFC.DeltaQ d', X)) => Set.range σ ⊆ U; let sK : singularChain ℚ X d' := s_all - sU
  have hsU_supp : ∀ (σ : C(VFC.DeltaQ d', X)), σ ∈ sU.support → Set.range σ ⊆ U := fun σ hσ => by rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hσ; by_contra h; exact hσ (if_neg h)
  have hsK_supp : ∀ (σ : C(VFC.DeltaQ d', X)), σ ∈ sK.support → Set.range σ ⊆ Kᶜ := fun σ hσ => by
    have hmem : σ ∈ s_all.support := by by_contra h0; exact Finsupp.mem_support_iff.mp hσ (by rw [Finsupp.sub_apply, Finsupp.filter_apply]; split_ifs <;> simp [Finsupp.not_mem_support_iff.mp h0])
    have hnot : ¬ Set.range σ ⊆ U := fun hU' => Finsupp.mem_support_iff.mp hσ (by rw [Finsupp.sub_apply, Finsupp.filter_apply, if_pos hU', sub_self])
    obtain ⟨t, ht⟩ := (mem_Sm_iff cov d' s_all).mp hs_mem σ hmem; cases t; exact ht; exact (hnot ht).elim
  let liftBall := Finsupp.linearCombination ℚ fun σ : (TopCat.toSSet.obj (TopCat.of X)).obj (op (SimplexCategory.mk d')) =>
      let σ' : C(VFC.DeltaQ d', X) := σ
      if h : Set.range σ' ⊆ U then single ℚ (⟨fun t => ⟨φ.symm (σ' t), hφ_src ▸ φ.map_target (h (Set.mem_range_self t))⟩,
        (φ.symm.continuousOn.comp_continuous σ'.continuous fun t => h (Set.mem_range_self t)).subtype_mk _⟩ : C(VFC.DeltaQ d', ↥(Metric.ball (0 : VFC.Rn d') δ))) 1 else 0
  let z_ball : singularChain ℚ ↥(Metric.ball (0 : VFC.Rn d') δ) d' := liftBall sU
  have hpush_X : push ℚ d' φ_ball z_ball = sU := by
    conv_rhs => rw [← Finsupp.sum_single sU, Finsupp.sum]
    conv_lhs => rw [show z_ball = liftBall sU from rfl, ← Finsupp.sum_single sU, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    dsimp only [liftBall]; rw [Finsupp.linearCombination_single, dif_pos (hsU_supp σ hσ), map_smul, push_single]
    change _ • Finsupp.single _ (1 : ℚ) = _; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1; exact ContinuousMap.ext fun t => φ.right_inv (hsU_supp σ hσ (Set.mem_range_self t))
  have hbd_sU : ∀ (τ : C(VFC.DeltaQ k, X)), τ ∈ (bd ℚ k sU).support → Set.range τ ⊆ U ∩ Kᶜ := fun τ hτ => by
    have h1 : bd ℚ k sU = - bd ℚ k sK := eq_neg_of_add_eq_zero_left <| by
      rw [← map_add, show sU + sK = s_all by simp [sK]]
      have := congrArg (bd ℚ k) hb₁
      have hdd : bd ℚ k (bd ℚ d' b₁) = 0 := ConcreteCategory.congr_hom ((VFC.CQ X).d_comp_d (d' + 1) d' k) b₁
      rw [hcy, map_add, hdd, add_zero] at this; exact this.symm
    have hbd_sm : ∀ (S : Set X) (c : singularChain ℚ X d'), (∀ (σ : C(VFC.DeltaQ d', X)), σ ∈ c.support → Set.range σ ⊆ S) →
        ∀ (τ : C(VFC.DeltaQ k, X)), τ ∈ (bd ℚ k c).support → Set.range τ ⊆ S := fun S c hc τ hτ => by
      have hle : Sm ℚ (fun _ : Unit => S) d' ≤ (Sm ℚ (fun _ : Unit => S) k).comap (bd ℚ k) := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨σ, ⟨_, hσ⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, bd_single]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨σ.comp (coface k j), ⟨(), fun y ⟨t, ht⟩ => ht ▸ hσ (Set.mem_range_self _)⟩, rfl⟩
      obtain ⟨_, h'⟩ := (mem_Sm_iff _ k _).mp (hle ((mem_Sm_iff _ d' c).mpr fun σ hσ => ⟨(), hc σ hσ⟩)) τ hτ; exact h'
    exact fun y hy => ⟨hbd_sm U sU hsU_supp τ hτ hy, hbd_sm Kᶜ sK hsK_supp τ (by rwa [h1, Finsupp.support_neg] at hτ) hy⟩
  have hbd_ball_supp : ∀ (τ : C(VFC.DeltaQ k, ↥(Metric.ball (0 : VFC.Rn d') δ))), τ ∈ (bd ℚ k z_ball).support → ∀ t, (τ t).val ∉ K_Rn := by
    let liftBallK := Finsupp.linearCombination ℚ fun τ : (TopCat.toSSet.obj (TopCat.of X)).obj (op (SimplexCategory.mk k)) =>
        let τ' : C(VFC.DeltaQ k, X) := τ
        if h : Set.range τ' ⊆ U then single ℚ (⟨fun t => ⟨φ.symm (τ' t), hφ_src ▸ φ.map_target (h (Set.mem_range_self t))⟩,
          (φ.symm.continuousOn.comp_continuous τ'.continuous fun t => h (Set.mem_range_self t)).subtype_mk _⟩ : C(VFC.DeltaQ k, ↥(Metric.ball (0 : VFC.Rn d') δ))) 1 else 0
    have hcomm : bd ℚ k z_ball = liftBallK (bd ℚ k sU) := by
      have hle : Sm ℚ (fun _ : Unit => U) d' ≤ LinearMap.eqLocus ((bd ℚ k).comp liftBall) (liftBallK.comp (bd ℚ k)) := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨σ, ⟨_, hσ⟩, rfl⟩
        change bd ℚ k (liftBall (single ℚ σ 1)) = liftBallK (bd ℚ k (single ℚ σ 1))
        dsimp only [liftBall, liftBallK]
        rw [show single ℚ σ 1 = Finsupp.single σ (1 : ℚ) from rfl, Finsupp.linearCombination_single, one_smul, dif_pos hσ,
          bd_single, show bd ℚ k (Finsupp.single σ (1 : ℚ)) = bd ℚ k (single ℚ σ 1) from rfl, bd_single, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : Set.range (σ.comp (coface k j)) ⊆ U := fun y ⟨t, ht⟩ => ht ▸ hσ (Set.mem_range_self _)
        rw [map_smul, show single ℚ (σ.comp (coface k j)) 1 = Finsupp.single _ (1 : ℚ) from rfl,
          Finsupp.linearCombination_single, one_smul, dif_pos hj]; rfl
      exact hle ((mem_Sm_iff _ d' sU).mpr fun σ hσ => ⟨(), hsU_supp σ hσ⟩)
    rw [hcomm]
    have hmem : liftBallK (bd ℚ k sU) ∈ Sm ℚ (fun _ : Unit => {p : ↥(Metric.ball (0 : VFC.Rn d') δ) | p.val ∉ K_Rn}) k := by
      rw [← Finsupp.sum_single (bd ℚ k sU), Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun τ hτ => ?_
      let τ' : C(VFC.DeltaQ k, X) := τ
      dsimp only [liftBallK]; rw [Finsupp.linearCombination_single, dif_pos ((hbd_sU τ' hτ).trans Set.inter_subset_left)]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨(), fun _ ⟨t, ht⟩ hyK => ?_⟩, rfl⟩)
      have h1 := hbd_sU τ' hτ (Set.mem_range_self t)
      exact h1.2 ⟨φ.symm (τ' t), by have hval : φ.symm (τ' t) = _ := congrArg Subtype.val ht; rwa [hval], φ.right_inv h1.1⟩
    intro τ hτ t; obtain ⟨_, h⟩ := (mem_Sm_iff _ k _).mp hmem τ hτ; exact h (Set.mem_range_self t)
  refine ⟨z_ball, b₁, sK, by rw [hpush_X, hb₁, show sU + sK = s_all by simp [sK]], hsK_supp, ?_, ?_⟩
  · intro m hm; cases Nat.succ.inj hm
    have hsupp : ∀ (τ : C(VFC.DeltaQ k, VFC.Rn d')), τ ∈ (bd ℚ k (push ℚ d' inclB z_ball)).support → Set.range τ ⊆ K_Rnᶜ := by
      rw [show bd ℚ k (push ℚ d' inclB z_ball) = push ℚ k inclB (bd ℚ k z_ball) from push_bd ℚ k inclB z_ball]
      have hmem : push ℚ k inclB (bd ℚ k z_ball) ∈ Sm ℚ (fun _ : Unit => K_Rnᶜ) k := by
        rw [← Finsupp.sum_single (bd ℚ k z_ball), Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun τ hτ => ?_
        let τ' : C(VFC.DeltaQ k, ↥(Metric.ball (0 : VFC.Rn d') δ)) := τ
        change push ℚ k inclB (single ℚ τ' ((bd ℚ k z_ball).toFun τ)) ∈ _; rw [push_single, single_eq_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨(), fun _ ⟨t, ht⟩ => ht ▸ hbd_ball_supp τ' hτ t⟩, rfl⟩)
      intro τ hτ; obtain ⟨_, h⟩ := (mem_Sm_iff _ k _).mp hmem τ hτ; exact h
    refine ⟨Finsupp.linearCombination ℚ (fun τ => let τ' : C(VFC.DeltaQ k, VFC.Rn d') := τ
      if h : Set.range τ' ⊆ K_Rnᶜ then single ℚ ⟨fun t => ⟨τ' t, h (Set.mem_range_self t)⟩, τ'.continuous.subtype_mk _⟩ 1 else 0) (bd ℚ k (push ℚ d' inclB z_ball)), ?_⟩
    change bd ℚ k _ = push ℚ k _ _
    conv_rhs => rw [← Finsupp.sum_single (bd ℚ k _), Finsupp.sum, map_sum, map_sum]
    conv_lhs => rw [← Finsupp.sum_single (bd ℚ k _), Finsupp.sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [Finsupp.linearCombination_single, dif_pos (hsupp τ hτ), map_smul, push_single]
    change _ = _ • Finsupp.single _ (1 : ℚ); rw [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
  · intro p hp; rw [HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd]
    refine (projected_eq ℚ ({p}ᶜ) k _).2 ⟨Finsupp.linearCombination ℚ (fun τ => let τ' : C(VFC.DeltaQ k, ↥(Metric.ball (0 : VFC.Rn d') δ)) := τ
      if h : Set.range τ' ⊆ ({p}ᶜ) then single ℚ ⟨fun t => ⟨τ' t, h (Set.mem_range_self t)⟩, τ'.continuous.subtype_mk _⟩ 1 else 0) (bd ℚ k z_ball), ?_⟩
    conv_lhs => rw [← Finsupp.sum_single (bd ℚ k z_ball), Finsupp.sum, map_sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single (bd ℚ k z_ball), Finsupp.sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    let τ' : C(VFC.DeltaQ k, ↥(Metric.ball (0 : VFC.Rn d') δ)) := τ
    have hsub : Set.range τ' ⊆ ({p}ᶜ) :=
      fun y ⟨t, ht⟩ heq => hbd_ball_supp τ' hτ t (by rw [congrArg Subtype.val (ht.trans (Set.mem_singleton_iff.mp heq))]; exact hp)
    rw [Finsupp.linearCombination_single, dif_pos hsub, map_smul, push_single]
    change _ • Finsupp.single _ (1 : ℚ) = _; rw [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl

end LocalExcisionSplit
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

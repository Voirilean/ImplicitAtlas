import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.LocalExcisionSplit

/-! # Point-homology comparison at `q₀ = squeeze d' c 0` -/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

section ZeroChartPointH

theorem chain_lift_cycle {C : ChainComplex (ModuleCat ℚ) ℕ} {k : ℕ} (x : C.X (k + 1))
    (hx : (C.d (k + 1) k).hom' x = 0) :
    ∃ z : C.cycles (k + 1), (C.iCycles (k + 1)).hom z = x := by
  have hex : (ShortComplex.mk (C.iCycles (k + 1)) (C.d (k + 1) k) (C.iCycles_d (k + 1) k)).Exact :=
    ShortComplex.exact_of_f_is_kernel _
      (C.cyclesIsKernel (k + 1) k (ComplexShape.next_eq' (ComplexShape.down ℕ) rfl))
  exact (ShortComplex.moduleCat_exact_iff _).1 hex x hx

theorem pointMap_homologyπ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    (x : X) (y : Y) (g : C(X, Y)) (hg : Set.MapsTo g ({x}ᶜ) ({y}ᶜ))
    (z : (HA.singularPair ℚ ({x}ᶜ : Set X)).cycles d) :
    HA.pointMap ℚ x y d g hg (((HA.singularPair ℚ ({x}ᶜ : Set X)).homologyπ d).hom z) =
      ((HA.singularPair ℚ ({y}ᶜ : Set Y)).homologyπ d).hom
        ((HomologicalComplex.cyclesMap (HA.pairMap ℚ ({x}ᶜ) ({y}ᶜ) g hg) d) z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (HA.pairMap ℚ ({x}ᶜ) ({y}ᶜ) g hg) d) z

theorem cyclesMap_i_apply {C D : ChainComplex (ModuleCat ℚ) ℕ} (f : C ⟶ D) (d : ℕ) (z : C.cycles d) :
    (D.iCycles d) ((HomologicalComplex.cyclesMap f d) z) = (f.f d).hom' ((C.iCycles d).hom z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f d) z

theorem pairProj_d {X : Type} [TopologicalSpace X] (A : Set X) (d : ℕ) (b : singularChain ℚ X (d + 1)) :
    ((HA.singularPair ℚ A).d (d + 1) d) (((HA.singularPairProj ℚ A).f (d + 1)).hom b) =
      ((HA.singularPairProj ℚ A).f d).hom' (bd ℚ d b) :=
  HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd ℚ A d b

theorem pairMap_proj_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (g : C(X, Y)) (hg : Set.MapsTo g A B) (d : ℕ) (z : singularChain ℚ X d) :
    ((HA.pairMap ℚ A B g hg).f d).hom' (((HA.singularPairProj ℚ A).f d).hom' z) =
      ((HA.singularPairProj ℚ B).f d).hom' (push ℚ d g z) :=
  congrArg (fun φ => (φ.f d).hom' z) (HA.pairMap_proj ℚ A B g hg)

theorem sK_proj_zero {X : Type} [TopologicalSpace X] {d : ℕ} {K : Set X} {p : X}
    (hp : p ∈ K) (sK : singularChain ℚ X d) (hsK : ∀ (σ : C(VFC.DeltaQ d, X)), σ ∈ sK.support → Set.range σ ⊆ Kᶜ) :
    ((HA.singularPairProj ℚ ({p}ᶜ : Set X)).f d).hom' sK = 0 := by
  refine (projected_eq ℚ ({p}ᶜ : Set X) d sK).2 ⟨Finsupp.linearCombination ℚ (fun σ =>
    let σ' : C(VFC.DeltaQ d, X) := σ
    if h : Set.range σ' ⊆ ({p}ᶜ : Set X) then
      single ℚ ⟨fun t => ⟨σ' t, h (Set.mem_range_self t)⟩, σ'.continuous.subtype_mk _⟩ 1 else 0) sK, ?_⟩
  conv_lhs => rw [← Finsupp.sum_single sK, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single sK, Finsupp.sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  let σ' : C(VFC.DeltaQ d, X) := σ
  have hsub : Set.range σ' ⊆ ({p}ᶜ : Set X) := fun y hy heq => hsK σ' hσ hy (heq ▸ hp)
  rw [Finsupp.linearCombination_single, dif_pos hsub, map_smul, push_single]
  change _ • Finsupp.single _ (1 : ℚ) = _; rw [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl

theorem cycleOver_pair_d_zero {d k : ℕ} (hk : d = k + 1) (K_Rn : Set (VFC.Rn d))
    (p : VFC.Rn d) (hp : p ∈ K_Rn) (w : singularChain ℚ (VFC.Rn d) d) (hw : VFC.cycleOver K_Rn w) :
    ((HA.singularPair ℚ ({p}ᶜ : Set (VFC.Rn d))).d d k).hom'
      (((HA.singularPairProj ℚ ({p}ᶜ : Set (VFC.Rn d))).f d).hom' w) = 0 := by
  subst hk
  obtain ⟨u_w, hu_w⟩ := hw k rfl
  change bd ℚ k w = push ℚ k (⟨Subtype.val, continuous_subtype_val⟩ : C(↥K_Rnᶜ, VFC.Rn (k + 1))) u_w at hu_w
  rw [HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd, hu_w]
  have hsub : K_Rnᶜ ⊆ ({p}ᶜ : Set (VFC.Rn (k + 1))) := fun y hy heq => hy (heq ▸ hp)
  have heq : push ℚ k (⟨Subtype.val, continuous_subtype_val⟩ : C(↥K_Rnᶜ, VFC.Rn (k + 1))) u_w =
      push ℚ k (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({p}ᶜ : Set (VFC.Rn (k + 1))), VFC.Rn (k + 1)))
        (push ℚ k ⟨fun y => ⟨y.val, hsub y.2⟩, continuous_subtype_val.subtype_mk _⟩ u_w) := by
    rw [← push_comp]; rfl
  exact (projected_eq ℚ ({p}ᶜ : Set (VFC.Rn (k + 1))) k _).2 ⟨_, heq.symm⟩

/-- Show `VFC.sameOver {q₀} w_Rn z_Rn` by pushing along `φ_ball` and using `centered_action`. -/
theorem sameOver_at_q0 {X : Type} [TopologicalSpace X] [T2Space X] {k : ℕ}
    (φ : PartialHomeomorph (VFC.Rn (k + 1)) X) (δ : ℝ) (hδ : 0 < δ)
    (_hφ_src : φ.source = Metric.ball (0 : VFC.Rn (k + 1)) δ)
    (f : C(VFC.Rn (k + 1), X)) (hf : Topology.IsOpenEmbedding f) (c : ℝ) (hc : 0 < c)
    (hf_eq : ∀ u, squeeze (k + 1) c u ∈ Metric.ball (0 : VFC.Rn (k + 1)) (δ / 4) ∧ f u = φ (squeeze (k + 1) c u))
    (z_cyc : (VFC.CQ X).cycles (k + 1)) (a : ℚ) (b : (VFC.CQ X).X (k + 2))
    (u : (VFC.CQ ↥({f 0}ᶜ : Set X)).X (k + 1))
    (hdec : ((VFC.CQ X).iCycles (k + 1)).hom z_cyc =
      VFC.simplexChain (baryF f) a + ((VFC.CQ X).d (k + 2) (k + 1)).hom b +
        VFC.onChains (k + 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({f 0}ᶜ : Set X), X)) u)
    (w_Rn : (VFC.CQ (VFC.Rn (k + 1))).X (k + 1))
    (hw_cyc_K : VFC.cycleOver (segment ℝ (0 : VFC.Rn (k + 1)) (squeeze (k + 1) c 0)) w_Rn)
    (hw_at_q₀ : VFC.atPoint w_Rn (squeeze (k + 1) c 0)
      (Homeomorph.addRight (squeeze (k + 1) c 0)).toPartialHomeomorph a)
    (z_ball : singularChain ℚ ↥(Metric.ball (0 : VFC.Rn (k + 1)) δ) (k + 1))
    (b₁ : singularChain ℚ X (k + 2)) (sK : singularChain ℚ X (k + 1))
    (φ_ball : C(↥(Metric.ball (0 : VFC.Rn (k + 1)) δ), X))
    (hφ_ball : ∀ y, φ_ball y = φ y.val) (hφ_ball_open : Topology.IsOpenEmbedding φ_ball)
    (hz_split : ((VFC.CQ X).iCycles (k + 1)).hom z_cyc = push ℚ (k + 1) φ_ball z_ball + sK + bd ℚ (k + 1) b₁)
    (hsK_supp : ∀ (σ : C(VFC.DeltaQ (k + 1), X)), σ ∈ sK.support → Set.range σ ⊆ (φ '' segment ℝ (0 : VFC.Rn (k + 1)) (squeeze (k + 1) c 0))ᶜ)
    (hz_Rn_cyc : VFC.cycleOver (segment ℝ (0 : VFC.Rn (k + 1)) (squeeze (k + 1) c 0))
      (push ℚ (k + 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Metric.ball (0 : VFC.Rn (k + 1)) δ), VFC.Rn (k + 1))) z_ball))
    (hzb_cyc : ((HA.singularPair ℚ ({(⟨squeeze (k + 1) c 0, Metric.ball_subset_ball (by linarith) (hf_eq 0).1⟩ :
      ↥(Metric.ball (0 : VFC.Rn (k + 1)) δ))}ᶜ)).d (k + 1) k).hom'
      (((HA.singularPairProj ℚ _).f (k + 1)).hom' z_ball) = 0) :
    VFC.sameOver {squeeze (k + 1) c 0} w_Rn
      (push ℚ (k + 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Metric.ball (0 : VFC.Rn (k + 1)) δ), VFC.Rn (k + 1))) z_ball) := by
  let d' := k + 1
  let q₀ : VFC.Rn d' := squeeze d' c 0
  have hq₀_mem : q₀ ∈ Metric.ball (0 : VFC.Rn d') δ := Metric.ball_subset_ball (by linarith) (hf_eq 0).1
  let q₀_b : ↥(Metric.ball (0 : VFC.Rn d') δ) := ⟨q₀, hq₀_mem⟩
  let inclB : C(↥(Metric.ball (0 : VFC.Rn d') δ), VFC.Rn d') := ⟨Subtype.val, continuous_subtype_val⟩
  let z_Rn : singularChain ℚ (VFC.Rn d') d' := push ℚ d' inclB z_ball
  obtain ⟨z₀, hz₀_i, _⟩ := barySimp_generates_pointH d'
  obtain ⟨ε, hε, σ_q, hσ_q, b_q, u_q, hw_eq⟩ := hw_at_q₀
  obtain ⟨z_ε, hz_ε_i, hz_ε_hom⟩ := barySimplex_pointH_eq ε hε z₀ hz₀_i
  let trC : C(VFC.Rn d', VFC.Rn d') := ⟨fun v => v + q₀, continuous_id.add continuous_const⟩
  have htr_m : Set.MapsTo trC ({0}ᶜ : Set (VFC.Rn d')) ({q₀}ᶜ : Set (VFC.Rn d')) :=
    fun v hv h0 => hv (add_right_cancel (h0.trans (zero_add q₀).symm))
  obtain ⟨cw, hcw⟩ := chain_lift_cycle (C := HA.singularPair ℚ ({q₀}ᶜ : Set (VFC.Rn d'))) _
    (cycleOver_pair_d_zero rfl _ q₀ (right_mem_segment ℝ 0 q₀) w_Rn hw_cyc_K)
  obtain ⟨cz, hcz⟩ := chain_lift_cycle (C := HA.singularPair ℚ ({q₀}ᶜ : Set (VFC.Rn d'))) _
    (cycleOver_pair_d_zero rfl _ q₀ (right_mem_segment ℝ 0 q₀) z_Rn hz_Rn_cyc)
  obtain ⟨cb, hcb⟩ := chain_lift_cycle (C := HA.singularPair ℚ ({q₀_b}ᶜ)) _ hzb_cyc
  apply sameOver_of_pointH_eq q₀ w_Rn z_Rn cw cz hcw hcz
  have hcw_eq : ((HA.singularPair ℚ ({q₀}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom cw =
      a • HA.pointMap ℚ 0 q₀ d' trC htr_m (((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom z₀) := by
    rw [← hz_ε_hom, pointMap_homologyπ 0 q₀ trC htr_m z_ε, ← map_smul]
    apply Frame.homologyClass_eq d' cw (a • HomologicalComplex.cyclesMap (HA.pairMap ℚ ({0}ᶜ) ({q₀}ᶜ) trC htr_m) d' z_ε)
      (((HA.singularPairProj ℚ ({q₀}ᶜ : Set (VFC.Rn d'))).f (d' + 1)).hom b_q)
    have hpu : ((HA.singularPairProj ℚ ({q₀}ᶜ : Set (VFC.Rn d'))).f d').hom'
        (VFC.onChains d' (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({q₀}ᶜ : Set (VFC.Rn d')), VFC.Rn d')) u_q) = 0 :=
      (projected_eq ℚ ({q₀}ᶜ : Set (VFC.Rn d')) d' _).2 ⟨u_q, rfl⟩
    rw [hcw, hw_eq, map_add, map_add, map_smul,
      cyclesMap_i_apply (HA.pairMap ℚ ({0}ᶜ) ({q₀}ᶜ) trC htr_m) d' z_ε, hz_ε_i,
      pairProj_d ({q₀}ᶜ) d' b_q,
      pairMap_proj_apply ({0}ᶜ) ({q₀}ᶜ) trC htr_m d' _, hpu, add_zero]
    have hsc : VFC.simplexChain σ_q a = a • single ℚ σ_q 1 := by
      change Finsupp.single σ_q a = a • Finsupp.single σ_q 1; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hσ_eq : σ_q = trC.comp ⟨VFC.barySimplex ε, VFC.continuous_barySimplex ε⟩ :=
      ContinuousMap.ext fun t => (hσ_q t).2
    rw [hsc, map_smul, push_single, hσ_eq]; rfl
  have hinclB_m : Set.MapsTo inclB ({q₀_b}ᶜ) ({q₀}ᶜ) := HA.Impl.LocalCross.mapsTo_punctured inclB Subtype.val_injective q₀_b q₀ rfl
  have hφ_q₀ : φ_ball q₀_b = f 0 := (hφ_ball q₀_b).trans (hf_eq 0).2.symm
  have hφ_m : Set.MapsTo φ_ball ({q₀_b}ᶜ) ({f 0}ᶜ) :=
    HA.Impl.LocalCross.mapsTo_punctured φ_ball hφ_ball_open.injective q₀_b (f 0) hφ_q₀
  have hcb_Rn : HA.pointMap ℚ q₀_b q₀ d' inclB hinclB_m (((HA.singularPair ℚ ({q₀_b}ᶜ)).homologyπ d').hom cb) =
      ((HA.singularPair ℚ ({q₀}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom cz := by
    rw [pointMap_homologyπ q₀_b q₀ inclB hinclB_m cb]
    refine congrArg ((HA.singularPair ℚ ({q₀}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom ?_
    apply (ModuleCat.mono_iff_injective ((HA.singularPair ℚ ({q₀}ᶜ : Set (VFC.Rn d'))).iCycles d')).mp inferInstance
    change ((HA.singularPair ℚ ({q₀}ᶜ : Set (VFC.Rn d'))).iCycles d')
      ((HomologicalComplex.cyclesMap (HA.pairMap ℚ ({q₀_b}ᶜ) ({q₀}ᶜ) inclB hinclB_m) d') cb) = _
    rw [cyclesMap_i_apply (HA.pairMap ℚ ({q₀_b}ᶜ) ({q₀}ᶜ) inclB hinclB_m) d' cb, hcb, hcz]
    exact pairMap_proj_apply ({q₀_b}ᶜ) ({q₀}ᶜ) inclB hinclB_m d' z_ball
  have hcb_X : HA.pointMap ℚ q₀_b (f 0) d' φ_ball hφ_m (((HA.singularPair ℚ ({q₀_b}ᶜ)).homologyπ d').hom cb) =
      a • HA.pointMap ℚ 0 (f 0) d' f (HA.Impl.LocalCross.mapsTo_punctured f hf.injective 0 (f 0) rfl)
        (((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom z₀) := by
    have hz_split' : (((singularFunctor ℚ).obj (TopCat.of X)).iCycles d').hom z_cyc = push ℚ d' φ_ball z_ball + sK + bd ℚ d' b₁ := hz_split
    have hdec' : (((singularFunctor ℚ).obj (TopCat.of X)).iCycles d').hom z_cyc =
        VFC.simplexChain (baryF f) a + ((VFC.CQ X).d (d' + 1) d').hom b +
          VFC.onChains d' (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({f 0}ᶜ : Set X), X)) u := hdec
    have hproj_z : HA.pointMap ℚ q₀_b (f 0) d' φ_ball hφ_m (((HA.singularPair ℚ ({q₀_b}ᶜ)).homologyπ d').hom cb) =
        ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).homologyπ d').hom
          (HomologicalComplex.cyclesMap (HA.singularPairProj ℚ ({f 0}ᶜ : Set X)) d' z_cyc) := by
      rw [pointMap_homologyπ q₀_b (f 0) φ_ball hφ_m cb]
      apply Frame.homologyClass_eq d' _ _ (((HA.singularPairProj ℚ ({f 0}ᶜ : Set X)).f (d' + 1)).hom (-b₁))
      rw [cyclesMap_i_apply (HA.pairMap ℚ ({q₀_b}ᶜ) ({f 0}ᶜ) φ_ball hφ_m) d' cb, hcb,
        cyclesMap_i_apply (HA.singularPairProj ℚ ({f 0}ᶜ : Set X)) d' z_cyc,
        pairMap_proj_apply ({q₀_b}ᶜ) ({f 0}ᶜ) φ_ball hφ_m d' z_ball,
        pairProj_d ({f 0}ᶜ) d' (-b₁), map_neg, ← map_add,
        show (((singularFunctor ℚ).obj (TopCat.of X)).iCycles d').hom z_cyc + -bd ℚ d' b₁ = push ℚ d' φ_ball z_ball + sK by rw [hz_split']; abel,
        map_add, sK_proj_zero (K := φ '' segment ℝ 0 q₀) ⟨q₀, right_mem_segment ℝ 0 q₀, (hf_eq 0).2.symm⟩ sK hsK_supp, add_zero]
    rw [hproj_z, pointMap_homologyπ 0 (f 0) f (HA.Impl.LocalCross.mapsTo_punctured f hf.injective 0 (f 0) rfl) z₀, ← map_smul]
    apply Frame.homologyClass_eq d' _ _ (((HA.singularPairProj ℚ ({f 0}ᶜ : Set X)).f (d' + 1)).hom b)
    have hpu : ((HA.singularPairProj ℚ ({f 0}ᶜ : Set X)).f d').hom'
        (VFC.onChains d' (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({f 0}ᶜ : Set X), X)) u) = 0 :=
      (projected_eq ℚ ({f 0}ᶜ : Set X) d' _).2 ⟨u, rfl⟩
    rw [cyclesMap_i_apply (HA.singularPairProj ℚ ({f 0}ᶜ : Set X)) d' z_cyc, hdec', map_add, map_add,
      map_smul, cyclesMap_i_apply (HA.pairMap ℚ ({0}ᶜ) ({f 0}ᶜ) f (HA.Impl.LocalCross.mapsTo_punctured f hf.injective 0 (f 0) rfl)) d' z₀,
      hz₀_i, pairProj_d ({f 0}ᶜ) d' b,
      pairMap_proj_apply ({0}ᶜ) ({f 0}ᶜ) f _ d' _, hpu, add_zero]
    have hsc : VFC.simplexChain (baryF f) a = a • single ℚ (baryF f) 1 := by
      change Finsupp.single (baryF f) a = a • Finsupp.single (baryF f) 1; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, push_single]; rfl
  let sqB : C(VFC.Rn d', ↥(Metric.ball (0 : VFC.Rn d') δ)) :=
    ⟨fun v => ⟨squeeze d' c v, Metric.ball_subset_ball (by linarith) (hf_eq v).1⟩,
      (squeeze_open d' c hc).continuous.subtype_mk _⟩
  have hsqB_m : Set.MapsTo sqB ({0}ᶜ) ({q₀_b}ᶜ) :=
    HA.Impl.LocalCross.mapsTo_punctured sqB (fun _ _ h => (squeeze_open d' c hc).injective (congrArg Subtype.val h)) 0 q₀_b rfl
  have hpm_congr : ∀ {Y : Type} [TopologicalSpace Y] {y : Y} (g₁ g₂ : C(VFC.Rn d', Y)) (h : g₁ = g₂)
      (hm₁ : Set.MapsTo g₁ ({0}ᶜ) ({y}ᶜ)) (hm₂ : Set.MapsTo g₂ ({0}ᶜ) ({y}ᶜ)),
      HA.pointMap ℚ 0 y d' g₁ hm₁ = HA.pointMap ℚ 0 y d' g₂ hm₂ := fun _ _ h _ _ => by subst h; rfl
  have hcb_val : ((HA.singularPair ℚ ({q₀_b}ᶜ)).homologyπ d').hom cb =
      a • HA.pointMap ℚ 0 q₀_b d' sqB hsqB_m (((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom z₀) := by
    apply (HA.Impl.LocalCross.pointMap_bijective ℚ φ_ball hφ_ball_open q₀_b (f 0) hφ_q₀ d' hφ_m).1
    rw [hcb_X, map_smul, ← HA.Impl.LocalCross.pointMap_comp,
      hpm_congr (φ_ball.comp sqB) f (ContinuousMap.ext fun v => (hφ_ball _).trans (hf_eq v).2.symm)]
  rw [hcw_eq, ← hcb_Rn, hcb_val, map_smul, ← HA.Impl.LocalCross.pointMap_comp,
    hpm_congr (inclB.comp sqB) (trC.comp (centeredSqueeze d' c)) (ContinuousMap.ext fun v => (sub_add_cancel _ _).symm) _
      (htr_m.comp (center_ne d' c hc)),
    HA.Impl.LocalCross.pointMap_comp ℚ 0 0 q₀ d' (centeredSqueeze d' c) trC (center_ne d' c hc) htr_m,
    centered_action d' c hc ℚ]

end ZeroChartPointH

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

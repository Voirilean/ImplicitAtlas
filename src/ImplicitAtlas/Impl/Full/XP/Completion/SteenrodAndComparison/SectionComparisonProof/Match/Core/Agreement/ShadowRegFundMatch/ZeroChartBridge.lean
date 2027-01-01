import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.ZeroChartModel
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.ZeroChartPointH
import VirtualFundamentalClass.Impl.Homology.SimplexOrientationSheet
import VirtualFundamentalClass.Impl.Homology.ConvexPointRestriction
import VirtualFundamentalClass.Impl.Homology.RelativeRestrictions

/-! # Transport of local degree at `f 0` along `baryF f` to `VFC.atPoint` at `x` -/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

section ZeroChartBridge

/-- Transport local degree `a` at `f 0` along `baryF f` to `VFC.atPoint z_cyc x φ a`. -/
theorem atPoint_of_baryF_decomp {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] {d : ℕ}
    (x : X) (φ : PartialHomeomorph (VFC.Rn d) X) (δ : ℝ) (hδ : 0 < δ)
    (hφ_src : φ.source = Metric.ball (0 : VFC.Rn d) δ) (hφ0 : φ 0 = x)
    (U_sh : Set (VFC.Rn d)) (w_Rn : (VFC.CQ (VFC.Rn d)).X d) (h0_sh : (0 : VFC.Rn d) ∈ U_sh)
    (hw_cyc : VFC.cycleOver U_sh w_Rn) (a : ℚ)
    (hw_at : ∀ y ∈ U_sh, ∀ (ψ : PartialHomeomorph (VFC.Rn d) (VFC.Rn d)) (L : VFC.Rn d →L[ℝ] VFC.Rn d),
      0 ∈ ψ.source → ψ 0 = y → HasFDerivAt ψ L 0 → LinearMap.det L.toLinearMap ≠ 0 →
      VFC.atPoint w_Rn y ψ (if 0 < LinearMap.det L.toLinearMap then a else -a))
    (f : C(VFC.Rn d, X)) (hf : Topology.IsOpenEmbedding f) (c : ℝ) (hc : 0 < c)
    (hball_sub : Metric.ball (0 : VFC.Rn d) δ ⊆ U_sh)
    (hf_eq : ∀ u, squeeze d c u ∈ Metric.ball (0 : VFC.Rn d) (δ / 4) ∧ f u = φ (squeeze d c u))
    (z_cyc : (VFC.CQ X).cycles d) (b : (VFC.CQ X).X (d + 1))
    (u : (VFC.CQ ↥({f 0}ᶜ : Set X)).X d)
    (hdec : ((VFC.CQ X).iCycles d).hom z_cyc =
      VFC.simplexChain (baryF f) a + ((VFC.CQ X).d (d + 1) d).hom b +
        VFC.onChains d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({f 0}ᶜ : Set X), X)) u) :
    VFC.atPoint (((VFC.CQ X).iCycles d).hom z_cyc) x φ a := by
  cases d with
  | zero =>
    have h0 : squeeze 0 c 0 = 0 := Subsingleton.elim _ _
    have hfx : f 0 = x := by rw [(hf_eq 0).2, h0, hφ0]
    refine ⟨1, zero_lt_one, baryF f, fun t => ?_, b, hfx ▸ u, ?_⟩
    · refine ⟨by rw [hφ_src]; exact Subsingleton.elim _ (0 : VFC.Rn 0) ▸ Metric.mem_ball_self hδ, ?_⟩
      change f (VFC.barySimplex 1 t) = φ (VFC.barySimplex 1 t)
      rw [Subsingleton.elim (VFC.barySimplex 1 t) 0, hfx, hφ0]
    · subst hfx; exact hdec
  | succ k =>
    let d' := k + 1
    let q₀ : VFC.Rn d' := squeeze d' c 0
    have hq₀_mem : q₀ ∈ Metric.ball (0 : VFC.Rn d') δ := Metric.ball_subset_ball (by linarith) (hf_eq 0).1
    let K_Rn : Set (VFC.Rn d') := segment ℝ (0 : VFC.Rn d') q₀
    have hK_Rn_cp : IsCompact K_Rn := by
      have heq : K_Rn = (fun t : ℝ => t • q₀) '' Set.Icc (0 : ℝ) 1 := by
        ext y; constructor
        · rintro ⟨a, b, ha, hb, hab, rfl⟩; exact ⟨b, ⟨hb, by linarith⟩, by simp⟩
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨1 - t, t, by linarith, ht0, by ring, by simp⟩
      rw [heq]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
    have hK_Rn_cv : Convex ℝ K_Rn := convex_segment 0 q₀
    have hK_Rn_sub : K_Rn ⊆ Metric.ball (0 : VFC.Rn d') δ :=
      (convex_ball (0 : VFC.Rn d') δ).segment_subset (Metric.mem_ball_self hδ) hq₀_mem
    obtain ⟨z_ball, b₁, sK, hz_split, hsK_supp, hz_Rn_cyc, hzb_cyc⟩ :=
      split_cycle_in_ball φ δ hφ_src K_Rn hK_Rn_cp hK_Rn_sub z_cyc
    let φ_ball : C(↥(Metric.ball (0 : VFC.Rn d') δ), X) :=
      ⟨fun y => φ y.val, φ.continuousOn.comp_continuous continuous_subtype_val fun y => hφ_src.symm ▸ y.2⟩
    let inclB : C(↥(Metric.ball (0 : VFC.Rn d') δ), VFC.Rn d') := ⟨Subtype.val, continuous_subtype_val⟩
    let z_Rn : singularChain ℚ (VFC.Rn d') d' := push ℚ d' inclB z_ball
    have hφ_ball_open : Topology.IsOpenEmbedding φ_ball := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap φ_ball.continuous
        (fun a b hab => Subtype.ext (φ.injOn (hφ_src.symm ▸ a.2) (hφ_src.symm ▸ b.2) hab)) ?_
      intro V hV; obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV
      have heq : φ_ball '' (Subtype.val ⁻¹' W) = φ '' (W ∩ Metric.ball (0 : VFC.Rn d') δ) := by
        ext y; constructor
        · rintro ⟨⟨a, ha⟩, hW, rfl⟩; exact ⟨a, ⟨hW, ha⟩, rfl⟩
        · rintro ⟨a, ⟨hW, ha⟩, rfl⟩; exact ⟨⟨a, ha⟩, hW, rfl⟩
      rw [heq]; exact φ.isOpen_image_of_subset_source (hW_open.inter Metric.isOpen_ball)
        (Set.inter_subset_right.trans hφ_src.symm.subset)
    have hw_cyc_K : VFC.cycleOver K_Rn w_Rn := VFC.cycleOver_restrict_subset (hK_Rn_sub.trans hball_sub) w_Rn hw_cyc
    let zero_b : ↥(Metric.ball (0 : VFC.Rn d') δ) := ⟨0, Metric.mem_ball_self hδ⟩
    let tr_q₀ : PartialHomeomorph (VFC.Rn d') (VFC.Rn d') := (Homeomorph.addRight q₀).toPartialHomeomorph
    have hdet_id : LinearMap.det (ContinuousLinearMap.id ℝ (VFC.Rn d')).toLinearMap = 1 := by
      change LinearMap.det (LinearMap.id : VFC.Rn d' →ₗ[ℝ] VFC.Rn d') = 1; exact LinearMap.det_id
    have hw_at_q₀ : VFC.atPoint w_Rn q₀ tr_q₀ a := by
      have h := hw_at q₀ (hball_sub hq₀_mem) tr_q₀ (ContinuousLinearMap.id ℝ (VFC.Rn d'))
        (Set.mem_univ 0) (zero_add q₀) ((hasFDerivAt_id (0 : VFC.Rn d')).add_const q₀) (hdet_id.symm ▸ one_ne_zero)
      rwa [hdet_id, if_pos zero_lt_one] at h
    have hw_at_0 : VFC.atPoint w_Rn 0 (PartialHomeomorph.refl (VFC.Rn d')) a := by
      have h := hw_at 0 h0_sh (PartialHomeomorph.refl (VFC.Rn d')) (ContinuousLinearMap.id ℝ (VFC.Rn d'))
        (Set.mem_univ 0) rfl (hasFDerivAt_id (0 : VFC.Rn d')) (hdet_id.symm ▸ one_ne_zero)
      rwa [hdet_id, if_pos zero_lt_one] at h
    have hsame_q₀ : VFC.sameOver {q₀} w_Rn z_Rn :=
      sameOver_at_q0 φ δ hδ hφ_src f hf c hc hf_eq z_cyc a b u hdec w_Rn hw_cyc_K hw_at_q₀
        z_ball b₁ sK φ_ball (fun _ => rfl) hφ_ball_open hz_split hsK_supp hz_Rn_cyc
        (hzb_cyc ⟨q₀, hq₀_mem⟩ (right_mem_segment ℝ 0 q₀))
    have hsame_0 : VFC.sameOver {0} w_Rn z_Rn :=
      VFC.sameOver_restrict_subset (Set.singleton_subset_iff.mpr (left_mem_segment ℝ 0 q₀)) w_Rn z_Rn
        ((VFC.convex_point_restriction d' K_Rn hK_Rn_cp hK_Rn_cv q₀ (right_mem_segment ℝ 0 q₀) d').1
          w_Rn z_Rn hw_cyc_K hz_Rn_cyc hsame_q₀)
    obtain ⟨z₀, hz₀_i, _⟩ := barySimp_generates_pointH d'
    obtain ⟨ε₀, hε₀, σ₀, hσ₀, b_w0, u_w0, hw0_eq⟩ := hw_at_0
    obtain ⟨b_0, u_0, h0_eq⟩ := hsame_0
    obtain ⟨ε, hε, hε_ball⟩ := exists_barySimplex_in_ball (d := d') hδ
    obtain ⟨z_ε₀, hz_ε₀_i, hz_ε₀_hom⟩ := barySimplex_pointH_eq ε₀ hε₀ z₀ hz₀_i
    obtain ⟨z_ε, hz_ε_i, hz_ε_hom⟩ := barySimplex_pointH_eq ε hε z₀ hz₀_i
    let σ_εB : C(VFC.DeltaQ d', ↥(Metric.ball (0 : VFC.Rn d') δ)) :=
      ⟨fun t => ⟨VFC.barySimplex ε t, hε_ball t⟩, (VFC.continuous_barySimplex ε).subtype_mk _⟩
    let σ_εX : C(VFC.DeltaQ d', X) := φ_ball.comp σ_εB
    have hinclB_m0 : Set.MapsTo inclB ({zero_b}ᶜ) ({0}ᶜ) := HA.Impl.LocalCross.mapsTo_punctured inclB Subtype.val_injective zero_b 0 rfl
    have hφ_m0 : Set.MapsTo φ_ball ({zero_b}ᶜ) ({x}ᶜ) := HA.Impl.LocalCross.mapsTo_punctured φ_ball hφ_ball_open.injective zero_b x hφ0
    obtain ⟨cb0, hcb0⟩ := chain_lift_cycle (C := HA.singularPair ℚ ({zero_b}ᶜ)) _
      (hzb_cyc zero_b (left_mem_segment ℝ 0 q₀))
    obtain ⟨cεB, hcεB⟩ : ∃ cεB : (HA.singularPair ℚ ({zero_b}ᶜ)).cycles d',
        ((HA.singularPair ℚ ({zero_b}ᶜ)).iCycles d').hom cεB =
          ((HA.singularPairProj ℚ ({zero_b}ᶜ)).f d').hom' (single ℚ σ_εB 1) := by
      refine chain_lift_cycle (C := HA.singularPair ℚ ({zero_b}ᶜ)) _ ?_
      have h0_Rn : ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).d d' k).hom'
          (((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn d'))).f d').hom' (single ℚ (inclB.comp σ_εB) 1)) = 0 := by
        have : single ℚ (inclB.comp σ_εB) 1 = single ℚ ⟨VFC.barySimplex ε, VFC.continuous_barySimplex ε⟩ 1 := rfl
        rw [this, ← hz_ε_i]; exact ConcreteCategory.congr_hom ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).iCycles_d d' k) z_ε
      rw [HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd]
      have hbd_Rn : bd ℚ k (single ℚ (inclB.comp σ_εB) 1) = push ℚ k inclB (bd ℚ k (single ℚ σ_εB 1)) := by
        rw [← push_single, push_bd]
      obtain ⟨u_ε, hu_ε⟩ := (projected_eq ℚ ({0}ᶜ : Set (VFC.Rn d')) k _).1
        (by rw [← HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd]; exact h0_Rn)
      refine (projected_eq ℚ ({zero_b}ᶜ) k _).2 ⟨Finsupp.linearCombination ℚ (fun τ =>
        let τ' : C(VFC.DeltaQ k, ↥(Metric.ball (0 : VFC.Rn d') δ)) := τ
        if h : Set.range τ' ⊆ ({zero_b}ᶜ) then
          single ℚ ⟨fun t => ⟨τ' t, h (Set.mem_range_self t)⟩, τ'.continuous.subtype_mk _⟩ 1 else 0) (bd ℚ k (single ℚ σ_εB 1)), ?_⟩
      have hsupp : ∀ (τ : C(VFC.DeltaQ k, ↥(Metric.ball (0 : VFC.Rn d') δ))), τ ∈ (bd ℚ k (single ℚ σ_εB 1)).support → Set.range τ ⊆ ({zero_b}ᶜ) := fun τ hτ => by
        have hmem : inclB.comp τ ∈ (push ℚ k inclB (bd ℚ k (single ℚ σ_εB 1))).support := by
          rw [Finsupp.mem_support_iff] at hτ ⊢; intro h0; apply hτ
          have hcoeff : (push ℚ k inclB (bd ℚ k (single ℚ σ_εB 1))).toFun (inclB.comp τ) = (bd ℚ k (single ℚ σ_εB 1)).toFun τ := by
            let c0 : (TopCat.toSSet.obj (TopCat.of ↥(Metric.ball (0 : VFC.Rn d') δ))).obj (op (SimplexCategory.mk k)) →₀ ℚ :=
              bd ℚ k (single ℚ σ_εB 1)
            let p0 : (TopCat.toSSet.obj (TopCat.of (VFC.Rn d'))).obj (op (SimplexCategory.mk k)) →₀ ℚ :=
              push ℚ k inclB c0
            have hsum : p0 = ∑ τ' ∈ c0.support, (push ℚ k inclB (Finsupp.single τ' (c0 τ')) :
                (TopCat.toSSet.obj (TopCat.of (VFC.Rn d'))).obj (op (SimplexCategory.mk k)) →₀ ℚ) := by
              change push ℚ k inclB c0 = _; conv_lhs => rw [← Finsupp.sum_single c0, Finsupp.sum, map_sum]
            change p0 (inclB.comp τ) = c0 τ
            rw [hsum, Finsupp.finset_sum_apply]
            refine (Finset.sum_eq_single τ ?_ ?_).trans ?_
            · intro τ' _ hne
              let τ'' : C(VFC.DeltaQ k, ↥(Metric.ball (0 : VFC.Rn d') δ)) := τ'
              rw [show (push ℚ k inclB (Finsupp.single τ' (c0 τ')) : _ →₀ ℚ) = Finsupp.single (inclB.comp τ'') (c0 τ') from push_single ℚ k inclB τ'' (c0 τ')]
              refine Finsupp.single_eq_of_ne ?_
              intro he; exact hne (ContinuousMap.ext fun t => Subtype.val_injective (ContinuousMap.congr_fun he t))
            · intro hnot; exact absurd hnot (not_not.mpr (Finsupp.mem_support_iff.mpr hτ))
            · rw [show (push ℚ k inclB (Finsupp.single τ (c0 τ)) : _ →₀ ℚ) = Finsupp.single (inclB.comp τ) (c0 τ) from push_single ℚ k inclB τ (c0 τ)]
              exact Finsupp.single_eq_same
          exact hcoeff.symm.trans h0
        rw [← hbd_Rn, ← hu_ε] at hmem
        have hu_sm : push ℚ k (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({0}ᶜ : Set (VFC.Rn d')), VFC.Rn d')) u_ε ∈
            Sm ℚ (fun _ : Unit => ({0}ᶜ : Set (VFC.Rn d'))) k := by
          rw [← Finsupp.sum_single u_ε, Finsupp.sum, map_sum]
          refine Submodule.sum_mem _ fun σ _ => ?_
          let σ' : C(VFC.DeltaQ k, ↥({0}ᶜ : Set (VFC.Rn d'))) := σ
          change push ℚ k _ (single ℚ σ' (u_ε.toFun σ)) ∈ _; rw [push_single, single_eq_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨(), fun _ ⟨t, ht⟩ => ht ▸ (σ' t).2⟩, rfl⟩)
        obtain ⟨_, hsub⟩ := (mem_Sm_iff _ k _).mp hu_sm _ hmem
        exact fun y ⟨t, ht⟩ hy0 => hsub ⟨t, congrArg Subtype.val ht⟩ (congrArg Subtype.val hy0)
      conv_lhs => rw [← Finsupp.sum_single (bd ℚ k (single ℚ σ_εB 1)), Finsupp.sum, map_sum, map_sum]
      conv_rhs => rw [← Finsupp.sum_single (bd ℚ k (single ℚ σ_εB 1)), Finsupp.sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [Finsupp.linearCombination_single, dif_pos (hsupp τ hτ), map_smul, push_single]
      change _ • Finsupp.single _ (1 : ℚ) = _; rw [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
    have hcb0_eq : ((HA.singularPair ℚ ({zero_b}ᶜ)).homologyπ d').hom cb0 =
        a • ((HA.singularPair ℚ ({zero_b}ᶜ)).homologyπ d').hom cεB := by
      letI : T2Space (VFC.Rn d') := ⟨fun p q hpq =>
        ⟨Metric.ball p (dist p q / 2), Metric.ball q (dist p q / 2), Metric.isOpen_ball, Metric.isOpen_ball,
          Metric.mem_ball_self (half_pos (dist_pos.mpr hpq)), Metric.mem_ball_self (half_pos (dist_pos.mpr hpq)),
          Set.disjoint_left.mpr fun z h1 h2 => by have := dist_triangle_left p q z; rw [Metric.mem_ball] at h1 h2; linarith⟩⟩
      apply (HA.Impl.LocalCross.pointMap_bijective ℚ inclB Metric.isOpen_ball.isOpenEmbedding_subtypeVal zero_b 0 rfl d' hinclB_m0).1
      rw [map_smul, pointMap_homologyπ zero_b 0 inclB hinclB_m0 cb0, pointMap_homologyπ zero_b 0 inclB hinclB_m0 cεB]
      have hεB_Rn : ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom
          (HomologicalComplex.cyclesMap (HA.pairMap ℚ ({zero_b}ᶜ) ({0}ᶜ) inclB hinclB_m0) d' cεB) =
          ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom z_ε₀ := by
        rw [hz_ε₀_hom, ← hz_ε_hom]
        refine congrArg ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).homologyπ d').hom ?_
        apply (ModuleCat.mono_iff_injective ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).iCycles d')).mp inferInstance
        change ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d'))).iCycles d')
          ((HomologicalComplex.cyclesMap (HA.pairMap ℚ ({zero_b}ᶜ) ({0}ᶜ) inclB hinclB_m0) d') cεB) = _
        rw [cyclesMap_i_apply (HA.pairMap ℚ ({zero_b}ᶜ) ({0}ᶜ) inclB hinclB_m0) d' cεB, hcεB, hz_ε_i,
          pairMap_proj_apply ({zero_b}ᶜ) ({0}ᶜ) inclB hinclB_m0 d' (single ℚ σ_εB 1),
          push_single]; rfl
      rw [hεB_Rn, ← map_smul]
      apply Frame.homologyClass_eq d' _ _ (((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn d'))).f (d' + 1)).hom (b_w0 + b_0))
      have hpu1 : ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn d'))).f d').hom'
          (VFC.onChains d' (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({0}ᶜ : Set (VFC.Rn d')), VFC.Rn d')) u_w0) = 0 :=
        (projected_eq ℚ ({0}ᶜ : Set (VFC.Rn d')) d' _).2 ⟨u_w0, rfl⟩
      have hpu2 : ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn d'))).f d').hom'
          (VFC.onChains d' (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({0}ᶜ : Set (VFC.Rn d')), VFC.Rn d')) u_0) = 0 :=
        (projected_eq ℚ ({0}ᶜ : Set (VFC.Rn d')) d' _).2 ⟨u_0, rfl⟩
      rw [cyclesMap_i_apply (HA.pairMap ℚ ({zero_b}ᶜ) ({0}ᶜ) inclB hinclB_m0) d' cb0, hcb0,
        pairMap_proj_apply ({zero_b}ᶜ) ({0}ᶜ) inclB hinclB_m0 d' z_ball,
        show push ℚ d' inclB z_ball = z_Rn from rfl, h0_eq, hw0_eq, map_smul, hz_ε₀_i,
        pairProj_d ({0}ᶜ) d' (b_w0 + b_0), map_add, map_add, map_add, map_add, map_add,
        hpu1, hpu2, add_zero, add_zero]
      have hsc : VFC.simplexChain σ₀ a = a • single ℚ ⟨VFC.barySimplex ε₀, VFC.continuous_barySimplex ε₀⟩ 1 := by
        change Finsupp.single σ₀ a = a • Finsupp.single _ 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]; congr 1; exact ContinuousMap.ext fun t => (hσ₀ t).2
      rw [hsc, map_smul, map_add, add_assoc]; rfl
    have hX_same : VFC.sameOver {x} (VFC.simplexChain σ_εX a) (((VFC.CQ X).iCycles d').hom z_cyc) := by
      let cεX := a • HomologicalComplex.cyclesMap (HA.pairMap ℚ ({zero_b}ᶜ) ({x}ᶜ) φ_ball hφ_m0) d' cεB
      let czX := HomologicalComplex.cyclesMap (HA.singularPairProj ℚ ({x}ᶜ : Set X)) d' z_cyc
      have hz_split' : (((singularFunctor ℚ).obj (TopCat.of X)).iCycles d').hom z_cyc = push ℚ d' φ_ball z_ball + sK + bd ℚ d' b₁ := hz_split
      apply sameOver_of_pointH_eq x (VFC.simplexChain σ_εX a) (((VFC.CQ X).iCycles d').hom z_cyc) cεX czX
      · rw [map_smul]
        change a • ((HA.singularPair ℚ ({x}ᶜ : Set X)).iCycles d')
          ((HomologicalComplex.cyclesMap (HA.pairMap ℚ ({zero_b}ᶜ) ({x}ᶜ) φ_ball hφ_m0) d') cεB) = _
        rw [cyclesMap_i_apply (HA.pairMap ℚ ({zero_b}ᶜ) ({x}ᶜ) φ_ball hφ_m0) d' cεB, hcεB,
          pairMap_proj_apply ({zero_b}ᶜ) ({x}ᶜ) φ_ball hφ_m0 d' (single ℚ σ_εB 1),
          push_single, ← map_smul]
        change _ = ((HA.singularPairProj ℚ ({x}ᶜ : Set X)).f d').hom' (VFC.simplexChain σ_εX a)
        congr 1; change a • Finsupp.single σ_εX 1 = Finsupp.single σ_εX a; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      · exact cyclesMap_i_apply (HA.singularPairProj ℚ ({x}ᶜ : Set X)) d' z_cyc
      · rw [map_smul, ← pointMap_homologyπ zero_b x φ_ball hφ_m0 cεB, ← map_smul, ← hcb0_eq,
          pointMap_homologyπ zero_b x φ_ball hφ_m0 cb0]
        apply Frame.homologyClass_eq d' _ _ (((HA.singularPairProj ℚ ({x}ᶜ : Set X)).f (d' + 1)).hom (-b₁))
        rw [cyclesMap_i_apply (HA.pairMap ℚ ({zero_b}ᶜ) ({x}ᶜ) φ_ball hφ_m0) d' cb0, hcb0,
          cyclesMap_i_apply (HA.singularPairProj ℚ ({x}ᶜ : Set X)) d' z_cyc,
          pairMap_proj_apply ({zero_b}ᶜ) ({x}ᶜ) φ_ball hφ_m0 d' z_ball,
          pairProj_d ({x}ᶜ) d' (-b₁), map_neg, ← map_add,
          show (((singularFunctor ℚ).obj (TopCat.of X)).iCycles d').hom z_cyc + -bd ℚ d' b₁ = push ℚ d' φ_ball z_ball + sK by rw [hz_split']; abel,
          map_add, sK_proj_zero (K := φ '' K_Rn) ⟨0, left_mem_segment ℝ 0 q₀, hφ0⟩ sK hsK_supp, add_zero]
    obtain ⟨b_f, u_f, h_f⟩ := hX_same
    exact ⟨ε, hε, σ_εX, fun t => ⟨hφ_src.symm ▸ hε_ball t, rfl⟩, b_f, u_f, h_f⟩

end ZeroChartBridge

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

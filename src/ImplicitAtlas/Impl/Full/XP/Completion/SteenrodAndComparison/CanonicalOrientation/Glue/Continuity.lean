import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Independence
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.Basic

/-! The canonical frames are locally constant in local trivializations. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle Metric
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointMap_comp pointMap_bijective mapsTo_punctured
  pointCrossLocalIso pointCross_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply orientPoint orientPoint_apply orientPoint_comp rankOne_normed rankOne_model
    RankOne pointMap_homotopy pointMap_id pointMap_congr exists_product linear_punctured fibreEq)

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)]
  (A : SectionDataAtlas s ι)

theorem relCast_injective (R : Type) [CommRing R] {M N : ModuleCat.{0} R} (h : M = N) :
    Function.Injective (HA.relCast R h) := by
  subst h
  exact fun _ _ e => e

/-- The derivative of the transition map between two preferred charts is the change of the
preferred trivializations of the tangent bundle. -/
theorem transition_deriv (x z : B) (hz : z ∈ (chartAt (VFC.Rn n) x).source)
    (h1 : z ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x).baseSet)
    (h2 : z ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) z).baseSet) :
    ∃ L : VFC.Rn n ≃L[ℝ] VFC.Rn n,
      (∀ v, L ((trivializationAt (VFC.Rn n) (TangentFibre n B) x).continuousLinearEquivAt ℝ z h1 v)
        = (trivializationAt (VFC.Rn n) (TangentFibre n B) z).continuousLinearEquivAt ℝ z h2 v) ∧
      HasFDerivAt (fun t => chartAt (VFC.Rn n) z
          ((chartAt (VFC.Rn n) x).symm (t + chartAt (VFC.Rn n) x z)) - chartAt (VFC.Rn n) z z)
        (L : VFC.Rn n →L[ℝ] VFC.Rn n) 0 := by
  set e1 := (trivializationAt (VFC.Rn n) (TangentFibre n B) x).continuousLinearEquivAt ℝ z h1
    with he1
  set e2 := (trivializationAt (VFC.Rn n) (TangentFibre n B) z).continuousLinearEquivAt ℝ z h2
    with he2
  let L : VFC.Rn n ≃L[ℝ] VFC.Rn n := e1.symm.trans e2
  refine ⟨L, fun v => ?_, ?_⟩
  · show e2 (e1.symm (e1 v)) = e2 v
    rw [e1.symm_apply_apply]
  have hzx : z ∈ (extChartAt 𝓘(ℝ, VFC.Rn n) x).source := by rw [extChartAt_source]; exact hz
  have hzz : z ∈ (extChartAt 𝓘(ℝ, VFC.Rn n) z).source := mem_extChartAt_source z
  have ea : ∀ a : VFC.Rn n, L a = tangentCoordChange 𝓘(ℝ, VFC.Rn n) x z z a := by
    intro a
    have s1 : e1.symm a = tangentCoordChange 𝓘(ℝ, VFC.Rn n) x z z a := by
      apply e1.injective
      rw [e1.apply_symm_apply]
      show a = tangentCoordChange 𝓘(ℝ, VFC.Rn n) z x z
        (tangentCoordChange 𝓘(ℝ, VFC.Rn n) x z z a)
      rw [tangentCoordChange_comp ⟨⟨hzx, hzz⟩, hzx⟩, tangentCoordChange_self hzx]
    show e2 (e1.symm a) = _
    rw [s1]
    show tangentCoordChange 𝓘(ℝ, VFC.Rn n) z z z _ = _
    exact tangentCoordChange_self hzz
  have hA := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, VFC.Rn n)) (x := x) (y := z) (z := z)
    ⟨hzx, hzz⟩
  have hL : (L : VFC.Rn n →L[ℝ] VFC.Rn n) = tangentCoordChange 𝓘(ℝ, VFC.Rn n) x z z :=
    ContinuousLinearMap.ext ea
  have hr : Set.range (𝓘(ℝ, VFC.Rn n)) = Set.univ := by simp
  rw [hr, hasFDerivWithinAt_univ, ← hL] at hA
  have hA' : HasFDerivAt (fun a => chartAt (VFC.Rn n) z ((chartAt (VFC.Rn n) x).symm a))
      (L : VFC.Rn n →L[ℝ] VFC.Rn n) (chartAt (VFC.Rn n) x z) := hA
  have h3 : HasFDerivAt (fun t : VFC.Rn n => t + chartAt (VFC.Rn n) x z)
      (ContinuousLinearMap.id ℝ (VFC.Rn n)) 0 := (hasFDerivAt_id 0).add_const _
  rw [← zero_add (chartAt (VFC.Rn n) x z)] at hA'
  have h4 := (hA'.comp 0 h3).sub_const (chartAt (VFC.Rn n) z z)
  rw [ContinuousLinearMap.comp_id] at h4
  exact h4

/-- A linear homeomorphism induces a bijection of orientation lines. -/
theorem orientationMap_bijective (r : ℕ) {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (L : V ≃L[ℝ] VFC.Rn r) :
    Function.Bijective (orientationMap R r L).hom := by
  have hinj : Function.Injective
      (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))) :=
    relCast_injective R (vectorOrientation_eq R r (VFC.Rn r))
  constructor
  · intro a b h
    apply (orientPoint R r L).injective
    rw [orientPoint_apply, orientPoint_apply]
    exact congrArg (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))) h
  · intro y
    refine ⟨(orientPoint R r L).symm (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r)) y),
      hinj ?_⟩
    change HA.relCast R (vectorOrientation_eq R r (VFC.Rn r)) (orientationMap R r L _) = _
    rw [← orientPoint_apply, LinearEquiv.apply_symm_apply]

/-- The point cross product with a generator in the second factor is injective. -/
theorem cross_left_inj (l : HA.RelativeShuffleLeibniz R) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (x : X) (y : Y) (p q : ℕ)
    (e : PartialHomeomorph X (VFC.Rn p)) (f : PartialHomeomorph Y (VFC.Rn q)) (hx : x ∈ e.source)
    (hy : y ∈ f.source) (eO : R ≃ₗ[R] HA.pointH R y q) (a a' : HA.pointH R x p)
    (h : HA.pointCross R l x y p q (a ⊗ₜ[R] eO 1) =
      HA.pointCross R l x y p q (a' ⊗ₜ[R] eO 1)) : a = a' := by
  have h5 := (pointCrossLocalIso R l x y p q e f hx hy).1 h
  have h6 := congrArg (fun t => (TensorProduct.rid R _)
    (TensorProduct.map (LinearMap.id) eO.symm.toLinearMap t)) h5
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul] at h6
  exact h6

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 6400000 in
theorem frame_continuous (l : HA.RelativeShuffleLeibniz R)
    (hlines : GA.LocalOrientationLineFacts A.toGA R)
    (I : Finset ι) (x : ↥(VFC.zeros s)) (y0 : A.toGA.Regular I)
    (p0 : GA.Foot A.toGA.transitions ∅ I y0.val (A.toGA.base x))
    (K : ∀ (z : ↥(VFC.zeros s)) (y : A.toGA.Regular I),
      GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base z) → y.val ∉ A.toGA.charts.bd I →
      ((GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R) ≃ₗ[R]
        (vectorOrientation R r (E z.val) →ₗ[R]
          vectorOrientation R n (TangentFibre n B z.val))))
    (hK : ∀ z y p hy, IsFrame A l I z y p hy (K z y p hy))
    (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V) (hxV : x.val ∈ V) :
    ∃ (W0 N : Set (A.toGA.Regular I)) (τ : ∀ y, y ∈ W0 →
        (GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R)) (U : Set B) (c0 : R),
      GA.IsRegularSection A.toGA I R {zr : GA.RegularZero A.toGA I | zr.chart ∈ W0}
        (fun zr => τ zr.1.chart zr.2) ∧
      IsOpen N ∧ y0 ∈ N ∧ N ⊆ W0 ∧ IsOpen U ∧ x.val ∈ U ∧
      ∀ (z : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
        (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base z))
        (hy : y.val ∉ A.toGA.charts.bd I) (hyW : y ∈ W0), y ∈ N → z.val ∈ U →
        ∀ hzV : z.val ∈ V, K z y p hy (c0 • τ y hyW) = σ.1 ⟨z.val, hzV⟩ := by
  classical
  have hbd : ∀ y : A.toGA.Regular I, y.val ∉ A.toGA.charts.bd I := fun _ h => h
  have yv0 := foot_point A I x y0 p0
  obtain ⟨W0, hW0, hy0W, τ, hτ, hreg, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_local_frame
      A.toGA R hlines I y0
  obtain ⟨ψO⟩ := hlines.1 I
  have hz0 : (⟨x, y0, p0⟩ : GA.RegularZero A.toGA I).chart ∈ W0 := hy0W
  obtain ⟨Kc, hKc, hcyc⟩ := hreg ⟨⟨x, y0, p0⟩, hz0⟩
  obtain ⟨cyc, hcyc⟩ := hcyc (ψO 1)
  -- the relief cycle is an honest relative cycle
  have hbdc : cyc.bdChain = 0 := by
    obtain ⟨q, hq⟩ := GA.Impl.ReliefStalk.pr_surj (R := R) (GA.reliefBdSet A.toGA I Kc)ᶜ
      (GA.regDim A.toGA I - 1) cyc.bdChain
    have : q = 0 := by
      have : IsEmpty C(ImplicitAtlas.Full.HA.SmallChains.Pt (GA.regDim A.toGA I - 1),
          ↥(GA.bdSet A.toGA I)) :=
        ⟨fun f => hbd (f (ImplicitAtlas.Full.HA.SmallChains.vertexPt
          (n := GA.regDim A.toGA I - 1) 0)).1 (f (ImplicitAtlas.Full.HA.SmallChains.vertexPt
          (n := GA.regDim A.toGA I - 1) 0)).2⟩
      have : Subsingleton (HA.singularChain R ↥(GA.bdSet A.toGA I) (GA.regDim A.toGA I - 1)) :=
        inferInstanceAs (Subsingleton (C(ImplicitAtlas.Full.HA.SmallChains.Pt
          (GA.regDim A.toGA I - 1), ↥(GA.bdSet A.toGA I)) →₀ R))
      exact Subsingleton.elim _ _
    rw [← hq, this, map_zero]
  have hcl : (HA.singularPair R Kc.1ᶜ).d (GA.regDim A.toGA I)
      ((ComplexShape.down ℕ).next (GA.regDim A.toGA I)) cyc.chain = 0 := by
    have hd0 : (HA.singularPair R Kc.1ᶜ).d (GA.regDim A.toGA I) (GA.regDim A.toGA I - 1)
        cyc.chain = 0 := by
      rw [cyc.boundary_eq, hbdc, map_zero, neg_zero]
    rw [GA.Impl.ReliefStalk.next_eq]
    exact hd0
  set Γ := GA.chainClass (HA.singularPair R Kc.1ᶜ) (GA.regDim A.toGA I) cyc.chain hcl with hΓ
  have hres : ∀ (y : A.toGA.Regular I) (hyW : y ∈ W0) (z : ↥(VFC.zeros s))
      (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base z)) (hyK : y ∈ Kc.1)
      (hm : Set.MapsTo (ContinuousMap.id (A.toGA.Regular I)) Kc.1ᶜ {y}ᶜ),
      relH R Kc.1ᶜ {y}ᶜ (ContinuousMap.id _) hm (GA.regDim A.toGA I) Γ =
      (eqToHom (GA.chartLine_of_not_bd A.toGA I y (hbd y) R)).hom (τ y hyW (ψO 1)) := by
    intro y hyW z p hyK hm
    have h := hcyc ⟨⟨z, y, p⟩, hyW⟩ hyK
    unfold GA.ReliefCycle.Represents at h
    rw [dif_neg (hbd y)] at h
    obtain ⟨hb, h⟩ := h
    refine Eq.trans ?_ h.symm
    exact GA.Impl.ReliefStalk.chainClass_map (HA.singularPair R Kc.1ᶜ) (GA.regDim A.toGA I)
      (HA.pairMap R Kc.1ᶜ {y}ᶜ (ContinuousMap.id _) hm) cyc.chain hcl hb
  -- the product structure around `y0`
  have hexp : ∃ (m : ℕ) (κ : PartialHomeomorph (A.toGA.Regular I) (VFC.Rn m))
      (_ : y0 ∈ κ.source) (M1 : Opens (VFC.Rn r × A.toGA.Regular I))
      (_ : ((0 : VFC.Rn r), y0) ∈ M1) (ψ0 : C(M1, B × Obs (fun a => (A.datum a).dim) I)),
      Topology.IsOpenEmbedding ψ0 ∧
      (∀ z : M1, z.val.1 = 0 → ψ0 z = z.val.2.val.val) ∧
      (∀ z : M1, (ψ0 z).1 ∈ (trivializationAt (VFC.Rn r) E x.val).baseSet ∧
        (ψ0 z).1 ∈ (chartAt (VFC.Rn n) x.val).source) ∧
      (∀ z : M1, fibreEq s (toThickening A.datum) (trivializationAt (VFC.Rn r) E x.val) I (ψ0 z)
        = z.val.1) := by
    obtain ⟨m, -, h⟩ :=
      exists_product s (toThickening A.datum) I (A.toGA.reg_open I) y0 x.val (by rw [yv0])
    exact ⟨m, h⟩
  obtain ⟨m, κ, hy0κ, M1, h0M1, ψ0, hψ0, h0ψ, hbase0, heq0⟩ := hexp
  have hxe : x.val ∈ (trivializationAt (VFC.Rn r) E x.val).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val
  have hxe' : x.val ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val
  obtain ⟨u0, hu0d⟩ : ∃ u0, u0 = κ y0 := ⟨_, rfl⟩
  have hκu0 : κ.symm u0 = y0 := by rw [hu0d]; exact κ.left_inv hy0κ
  let G : Set (VFC.Rn r × VFC.Rn m) := Prod.snd ⁻¹' κ.target ∩
    (fun q => (q.1, κ.symm q.2)) ⁻¹'
      ((M1 : Set (VFC.Rn r × A.toGA.Regular I)) ∩ Prod.snd ⁻¹' (interior Kc.1 ∩ W0))
  have hGo : IsOpen G :=
    (continuous_fst.continuousOn.prod (κ.continuousOn_symm.comp continuous_snd.continuousOn
      fun _ h => h)).isOpen_inter_preimage (κ.open_target.preimage continuous_snd)
      (M1.2.inter ((isOpen_interior.inter hW0).preimage continuous_snd))
  have h0G : ((0 : VFC.Rn r), u0) ∈ G := by
    refine ⟨?_, ?_⟩
    · show u0 ∈ κ.target
      rw [hu0d]
      exact κ.map_source hy0κ
    · show ((0 : VFC.Rn r), κ.symm u0) ∈
        (M1 : Set (VFC.Rn r × A.toGA.Regular I)) ∩ Prod.snd ⁻¹' (interior Kc.1 ∩ W0)
      rw [hκu0]
      exact ⟨h0M1, hKc, hy0W⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hGo _ h0G
  have hmem : ∀ (v : VFC.Rn r) (q : VFC.Rn m), dist v 0 < ρ → dist q u0 < ρ →
      q ∈ κ.target ∧ (v, κ.symm q) ∈ M1 ∧ κ.symm q ∈ interior Kc.1 ∧ κ.symm q ∈ W0 := by
    intro v q hv hq
    have : (v, q) ∈ ball ((0 : VFC.Rn r), u0) ρ := by
      rw [← ball_prod_same]
      exact ⟨hv, hq⟩
    obtain ⟨h1, h2, h3, h4⟩ := hball this
    exact ⟨h1, h2, h3, h4⟩
  have h00 : dist (0 : VFC.Rn r) 0 < ρ := by rw [dist_self]; exact hρ
  have hb1 : ball u0 ρ ⊆ κ.target := fun q hq => (hmem 0 q h00 hq).1
  have hb2 : ∀ q ∈ ball u0 ρ, κ.symm q ∈ Kc.1 := fun q hq =>
    interior_subset (hmem 0 q h00 hq).2.2.1
  have hu0 : u0 ∈ ball u0 (ρ / 2) := mem_ball_self (by linarith)
  obtain ⟨β, hβ⟩ := translate_class R κ Kc.1 u0 ρ hρ hb1 hb2 (GA.regDim A.toGA I) Γ hu0
  let N : Set (A.toGA.Regular I) := κ.source ∩ κ ⁻¹' ball u0 (ρ / 4) ∩ interior Kc.1 ∩ W0
  have hNo : IsOpen N :=
    ((κ.continuousOn.isOpen_inter_preimage κ.open_source isOpen_ball).inter
      isOpen_interior).inter hW0
  have hy0N : y0 ∈ N := by
    refine ⟨⟨⟨hy0κ, ?_⟩, hKc⟩, hy0W⟩
    show κ y0 ∈ ball u0 (ρ / 4)
    rw [← hu0d]
    exact mem_ball_self (by linarith)
  -- the family in the preferred trivializations at `x`
  obtain ⟨f, hf⟩ := σ.2 (trivializationAt (VFC.Rn r) E x.val)
    (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val) ⟨x.val, hxV⟩ hxe hxe'
  rw [_root_.eventually_nhds_iff] at hf
  obtain ⟨t, ht, hto, hxt⟩ := hf
  obtain ⟨U, hU, hUt⟩ := isOpen_induced_iff.1 hto
  have hxU : x.val ∈ U := by rw [← hUt] at hxt; exact hxt
  -- the domain of the translated product structures
  let Dom : Opens (VFC.Rn r × ball u0 (ρ / 2)) :=
    ⟨{p | ‖p.1‖ < ρ / 2}, isOpen_lt (continuous_norm.comp continuous_fst) continuous_const⟩
  have hp : ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))) ∈ Dom := by
    show ‖(0 : VFC.Rn r)‖ < ρ / 2
    rw [norm_zero]
    linarith
  obtain ⟨p00, hp00⟩ : ∃ p00 : Dom, p00 = ⟨_, hp⟩ := ⟨_, rfl⟩
  have hmove : ∀ (q : ball u0 (ρ / 2)) (w : VFC.Rn m), dist w u0 < ρ / 4 → ∀ t : unitInterval,
      dist (q.val + (t : ℝ) • (w - u0)) u0 < ρ := by
    intro q w hw t
    have hq : dist q.val u0 < ρ / 2 := q.2
    have h2 : ‖(t : ℝ) • (w - u0)‖ ≤ ‖w - u0‖ := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    rw [dist_eq_norm] at hq hw ⊢
    have h1 : q.val + (t : ℝ) • (w - u0) - u0 = (q.val - u0) + (t : ℝ) • (w - u0) := by abel
    rw [h1]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hv : ∀ q : Dom, dist q.val.1 0 < ρ := by
    intro q
    have h1 : ‖q.val.1‖ < ρ / 2 := q.2
    rw [dist_zero_right]
    linarith
  have hΛ : ∀ (w : VFC.Rn m), dist w u0 < ρ / 4 → ∃ Λ : C(Dom × unitInterval, M1), ∀ q,
      (Λ q).val = (q.1.val.1, κ.symm (q.1.val.2.val + (q.2 : ℝ) • (w - u0))) := by
    intro w hw
    have hcont : Continuous fun q : Dom × unitInterval =>
        ((q.1.val.1, κ.symm (q.1.val.2.val + (q.2 : ℝ) • (w - u0))) :
          VFC.Rn r × A.toGA.Regular I) := by
      refine (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prod_mk ?_
      refine κ.continuousOn_symm.comp_continuous ?_
        (fun q => (hmem 0 _ h00 (hmove _ w hw _)).1)
      exact (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
    exact ⟨⟨fun q => ⟨_, (hmem q.1.val.1 _ (hv q.1) (hmove q.1.val.2 w hw q.2)).2.1⟩,
      hcont.subtype_mk _⟩, fun _ => rfl⟩
  choose Λ hΛv using hΛ
  let Λt : ∀ (w : VFC.Rn m), dist w u0 < ρ / 4 → unitInterval → C(Dom, M1) := fun w hw t =>
    (Λ w hw).comp ⟨fun p => (p, t), continuous_id.prod_mk continuous_const⟩
  have hΛt : ∀ w hw t (q : Dom), (Λt w hw t q).val =
      (q.val.1, κ.symm (q.val.2.val + (t : ℝ) • (w - u0))) := fun w hw t q => hΛv w hw (q, t)
  have hΛ1 : ∀ w hw (q : Dom), (Λt w hw 1 q).val =
      (q.val.1, κ.symm (q.val.2.val + (w - u0))) := by
    intro w hw q
    rw [hΛt, Set.Icc.coe_one, one_smul]
  have hΛinj : ∀ w hw t, Function.Injective (Λt w hw t) := by
    intro w hw t q q' h
    have h1 := congrArg Subtype.val h
    rw [hΛt, hΛt] at h1
    have h2 := (Prod.ext_iff.1 h1).1
    have h3 := κ.symm.injOn (hmem 0 _ h00 (hmove q.val.2 w hw t)).1
      (hmem 0 _ h00 (hmove q'.val.2 w hw t)).1 (Prod.ext_iff.1 h1).2
    have h4 := add_right_cancel h3
    exact Subtype.ext (Prod.ext h2 (Subtype.ext h4))
  have hp1 : ∀ w hw, (Λt w hw 1 p00).val = ((0 : VFC.Rn r), κ.symm w) := by
    intro w hw
    rw [hΛ1, hp00]
    show ((0 : VFC.Rn r), κ.symm (u0 + (w - u0))) = _
    rw [add_sub_cancel]
  -- generators
  obtain ⟨eR⟩ := rankOne_model R r
  obtain ⟨b'', hb''⟩ := (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R
    (VFC.Rn r × ball u0 (ρ / 2)) (Dom : Set _) Dom.2 (0, ⟨u0, hu0⟩) hp
    (r + GA.regDim A.toGA I)).2
    (HA.pointCross R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) r (GA.regDim A.toGA I)
      (eR 1 ⊗ₜ[R] β))
  have hb3 : HA.pointMap R p00 ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))
      (r + GA.regDim A.toGA I) ⟨Subtype.val, continuous_subtype_val⟩
      (mapsTo_punctured _ Subtype.val_injective _ _ (by rw [hp00]))
      (hp00 ▸ b'' : HA.pointH R p00 (r + GA.regDim A.toGA I)) =
      HA.pointCross R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) r (GA.regDim A.toGA I)
        (eR 1 ⊗ₜ[R] β) := by
    subst hp00
    exact hb''
  obtain ⟨b2, hb2'⟩ : ∃ b2 : HA.pointH R p00 (r + GA.regDim A.toGA I),
      ∀ hm, HA.pointMap R p00 ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))
        (r + GA.regDim A.toGA I) ⟨Subtype.val, continuous_subtype_val⟩ hm b2 =
        HA.pointCross R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) r (GA.regDim A.toGA I)
          (eR 1 ⊗ₜ[R] β) := ⟨_, fun _ => hb3⟩
  -- the framing relation at a point over `z` near `x`
  have frame : ∀ (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (z : ↥(VFC.zeros s))
      (y : A.toGA.Regular I) (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base z))
      (hyW : y ∈ W0), y = κ.symm w →
      ∀ (hze : z.val ∈ (trivializationAt (VFC.Rn r) E x.val).baseSet),
      ∃ (O : Opens Dom) (h0O : p00 ∈ O)
        (b' : HA.pointH R (⟨p00, h0O⟩ : O) (r + GA.regDim A.toGA I)),
        (∀ hm, HA.pointMap R (⟨p00, h0O⟩ : O) p00 (r + GA.regDim A.toGA I)
          ⟨Subtype.val, continuous_subtype_val⟩ hm b' = b2) ∧
        (∀ q : O, (ψ0 (Λt w hw 1 q.val)).1 ∈ (chartAt (VFC.Rn n) z.val).source) ∧
        ∀ (χz : C(O, VFC.Rn n × GA.E A.toGA.lab I)),
          (∀ q : O, χz q = (chartAt (VFC.Rn n) z.val (ψ0 (Λt w hw 1 q.val)).1 -
            chartAt (VFC.Rn n) z.val z.val, (ψ0 (Λt w hw 1 q.val)).2)) →
          ∀ hm : Set.MapsTo χz {(⟨p00, h0O⟩ : O)}ᶜ
              {((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))}ᶜ,
            HA.pointMap R (⟨p00, h0O⟩ : O) ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))
              (r + GA.regDim A.toGA I) χz hm b' =
              castH R ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I)) (reg_add_rank A I y).symm
                (HA.pointCross R l (0 : VFC.Rn n) (0 : GA.E A.toGA.lab I) n
                  (GA.dimE A.toGA.lab I)
                  (orientPoint R n
                    ((trivializationAt (VFC.Rn n) (TangentFibre n B)
                      z.val).continuousLinearEquivAt ℝ z.val
                      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                        z.val))
                    (K z y p (hbd y) (τ y hyW)
                      ((orientPoint R r ((trivializationAt (VFC.Rn r) E
                        x.val).continuousLinearEquivAt ℝ z.val hze)).symm (eR 1))) ⊗ₜ[R]
                    ψO 1)) := by
    intro w hw z y p hyW hyeq hze
    have yv := foot_point A I z y p
    subst hyeq
    have hwρ : dist w u0 < ρ := by linarith
    have hM0 : ((0 : VFC.Rn r), κ.symm w) ∈ M1 := (hmem 0 w h00 hwρ).2.1
    let cz := chartAt (VFC.Rn n) z.val
    let Mz : Opens (VFC.Rn r × A.toGA.Regular I) :=
      ⟨Subtype.val '' (ψ0 ⁻¹' (Prod.fst ⁻¹' cz.source)),
        M1.2.isOpenMap_subtype_val _
          (cz.open_source.preimage (continuous_fst.comp ψ0.continuous))⟩
    have hle : (Mz : Set (VFC.Rn r × A.toGA.Regular I)) ⊆ M1 := by
      rintro q ⟨m0, -, rfl⟩
      exact m0.2
    let j : C(Mz, M1) := ⟨Set.inclusion hle, continuous_inclusion hle⟩
    have hjsrc : ∀ q : Mz, (ψ0 (j q)).1 ∈ cz.source := by
      intro q
      obtain ⟨m0, h1, h2⟩ := q.2
      have : j q = m0 := Subtype.ext h2.symm
      rw [this]
      exact h1
    have h0z : ((0 : VFC.Rn r), κ.symm w) ∈ Mz := by
      refine ⟨⟨_, hM0⟩, ?_, rfl⟩
      show (ψ0 ⟨_, hM0⟩).1 ∈ cz.source
      rw [h0ψ ⟨_, hM0⟩ rfl]
      show (κ.symm w).val.val.1 ∈ cz.source
      rw [yv]
      exact mem_chart_source _ z.val
    let O : Opens Dom := ⟨(fun q => (Λt w hw 1 q).val) ⁻¹' Mz,
      Mz.2.preimage (continuous_subtype_val.comp (Λt w hw 1).continuous)⟩
    have h0O : p00 ∈ O := by
      show (Λt w hw 1 p00).val ∈ Mz
      rw [hp1]
      exact h0z
    obtain ⟨b', hb'⟩ := (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R Dom
      (O : Set Dom) O.2 p00 h0O (r + GA.regDim A.toGA I)).2 b2
    have hsrc : ∀ q : O, (ψ0 (Λt w hw 1 q.val)).1 ∈ cz.source := by
      intro q
      obtain ⟨m0, h1, h2⟩ := (q.2 : (Λt w hw 1 q.val).val ∈ Mz)
      have : Λt w hw 1 q.val = m0 := Subtype.ext h2.symm
      rw [this]
      exact h1
    refine ⟨O, h0O, b', fun _ => hb', hsrc, fun χz hχz hm => ?_⟩
    let ψz : C(Mz, B × Obs (fun a => (A.datum a).dim) I) := ψ0.comp j
    have hψz : Topology.IsOpenEmbedding ψz :=
      hψ0.comp (TopologicalSpace.Opens.isOpenEmbedding_of_le (U := Mz) (V := M1) hle)
    let ιM : C(Mz, VFC.Rn r × A.toGA.Regular I) := ⟨Subtype.val, continuous_subtype_val⟩
    let χ : C(Mz, VFC.Rn n × GA.E A.toGA.lab I) :=
      ⟨fun q => (cz (ψz q).1 - cz z.val, (ψz q).2),
        ((cz.continuousOn.comp_continuous (continuous_fst.comp ψz.continuous)
          fun q => hjsrc q).sub continuous_const).prod_mk (continuous_snd.comp ψz.continuous)⟩
    let mz : Mz := ⟨_, h0z⟩
    have hχ0 : χ mz = ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I)) := by
      have h1 : ψ0 (j mz) = (κ.symm w).val.val := h0ψ (j mz) rfl
      show (cz (ψ0 (j mz)).1 - cz z.val, (ψ0 (j mz)).2) = _
      rw [h1, yv]
      exact Prod.ext (sub_self _) rfl
    have hχinj : Function.Injective χ := by
      intro a b h
      have h1 := sub_left_inj.1 (Prod.ext_iff.1 h).1
      exact hψz.injective (Prod.ext (cz.injOn (hjsrc a) (hjsrc b) h1) (Prod.ext_iff.1 h).2)
    let Λz : C(O, Mz) := ⟨fun q => ⟨(Λt w hw 1 q.val).val, q.2⟩,
      (continuous_subtype_val.comp ((Λt w hw 1).continuous.comp
        continuous_subtype_val)).subtype_mk _⟩
    have hΛzinj : Function.Injective Λz := by
      intro q q' h
      have h1 := congrArg Subtype.val h
      exact Subtype.ext (hΛinj w hw 1 (Subtype.ext h1))
    have hΛz0 : Λz ⟨p00, h0O⟩ = mz := Subtype.ext (hp1 w hw)
    have mΛ := mapsTo_punctured Λz hΛzinj ⟨p00, h0O⟩ mz hΛz0
    have mι := mapsTo_punctured ιM Subtype.val_injective mz ((0 : VFC.Rn r), κ.symm w) rfl
    have mχ := mapsTo_punctured χ hχinj mz _ hχ0
    let a := HA.pointMap R (⟨p00, h0O⟩ : O) mz (r + GA.regDim A.toGA I) Λz mΛ b'
    have hwt : ∀ q : ball u0 (ρ / 2), q.val + (w - u0) ∈ κ.target := by
      intro q
      have h := hmove q w hw 1
      rw [Set.Icc.coe_one, one_smul] at h
      exact (hmem 0 _ h00 h).1
    let σw : C(ball u0 (ρ / 2), A.toGA.Regular I) := ⟨fun q => κ.symm (q.val + (w - u0)),
      κ.continuousOn_symm.comp_continuous (continuous_subtype_val.add continuous_const) hwt⟩
    have hσ0 : σw ⟨u0, hu0⟩ = κ.symm w := by
      show κ.symm (u0 + (w - u0)) = _
      rw [add_sub_cancel]
    have hσinj : Function.Injective σw := by
      intro a b h
      have h1 := κ.symm.injOn (hwt a) (hwt b) h
      exact Subtype.ext (add_right_cancel h1)
    have mσ := mapsTo_punctured σw hσinj ⟨u0, hu0⟩ (κ.symm w) hσ0
    have hyK : κ.symm w ∈ Kc.1 := interior_subset (hmem 0 w h00 hwρ).2.2.1
    have mK := GA.mapsTo_compl_singleton (A := A.toGA) (I := I) (K := Kc) (κ.symm w) hyK
    have hσβ := hβ w hw σw (fun _ => rfl) mσ mK
    rw [hres (κ.symm w) hyW z p hyK mK] at hσβ
    let P : C(VFC.Rn r × ball u0 (ρ / 2), VFC.Rn r × A.toGA.Regular I) :=
      (ContinuousMap.id (VFC.Rn r)).prodMap σw
    have mP : Set.MapsTo P {((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))}ᶜ
        {((0 : VFC.Rn r), κ.symm w)}ᶜ :=
      mapsTo_punctured P (Function.Injective.prodMap Function.injective_id hσinj) _ _
        (Prod.ext rfl hσ0)
    let vD : C(Dom, VFC.Rn r × ball u0 (ρ / 2)) := ⟨Subtype.val, continuous_subtype_val⟩
    have mvD : Set.MapsTo vD {p00}ᶜ {((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))}ᶜ :=
      mapsTo_punctured vD Subtype.val_injective _ _ (by rw [hp00]; rfl)
    let vO : C(O, Dom) := ⟨Subtype.val, continuous_subtype_val⟩
    have mvO : Set.MapsTo vO {(⟨p00, h0O⟩ : O)}ᶜ {p00}ᶜ :=
      mapsTo_punctured vO Subtype.val_injective _ _ rfl
    have hιa : HA.pointMap R mz ((0 : VFC.Rn r), κ.symm w) (r + GA.regDim A.toGA I) ιM mι a =
        HA.pointCross R l (0 : VFC.Rn r) (κ.symm w) r (GA.regDim A.toGA I)
          (eR 1 ⊗ₜ[R] (eqToHom (GA.chartLine_of_not_bd A.toGA I (κ.symm w) (hbd _) R)).hom
            (τ (κ.symm w) hyW (ψO 1))) := by
      have e1 := pointMap_comp R (⟨p00, h0O⟩ : O) mz ((0 : VFC.Rn r), κ.symm w)
        (r + GA.regDim A.toGA I) Λz ιM mΛ mι b'
      have e2 : HA.pointMap R (⟨p00, h0O⟩ : O) ((0 : VFC.Rn r), κ.symm w)
            (r + GA.regDim A.toGA I) (ιM.comp Λz) (mι.comp mΛ) b' =
          HA.pointMap R (⟨p00, h0O⟩ : O) ((0 : VFC.Rn r), κ.symm w)
            (r + GA.regDim A.toGA I) ((P.comp vD).comp vO) ((mP.comp mvD).comp mvO) b' :=
        pointMap_congr R _ _ _ _ _ (fun q => hΛ1 w hw q.val) _ _ _
      have e3 := pointMap_comp R (⟨p00, h0O⟩ : O) p00 ((0 : VFC.Rn r), κ.symm w)
        (r + GA.regDim A.toGA I) vO (P.comp vD) mvO (mP.comp mvD) b'
      have e4 := pointMap_comp R p00 ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))
        ((0 : VFC.Rn r), κ.symm w) (r + GA.regDim A.toGA I) vD P mvD mP b2
      have e5 := pointCross_natural R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2))
        (0 : VFC.Rn r) (κ.symm w) (ContinuousMap.id (VFC.Rn r)) σw (fun _ h => h) mσ mP r
        (GA.regDim A.toGA I) (eR 1) β
      rw [pointMap_id, hσβ] at e5
      refine e1.symm.trans (e2.trans (e3.trans ?_))
      rw [show HA.pointMap R (⟨p00, h0O⟩ : O) p00 (r + GA.regDim A.toGA I) vO mvO b' = b2
        from hb']
      refine e4.trans ?_
      rw [show HA.pointMap R p00 ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))
          (r + GA.regDim A.toGA I) vD mvD b2 = _ from hb2' mvD]
      exact e5
    have hF := hK z (κ.symm w) p (hbd _) (trivializationAt (VFC.Rn r) E x.val) hze Mz h0z ψz hψz
      (fun q hq => h0ψ (j q) hq) (fun q => ⟨(hbase0 (j q)).1, hjsrc q⟩) (fun q => heq0 (j q))
      ιM (fun _ => rfl) χ (fun _ => rfl) mι mχ (r + GA.regDim A.toGA I) rfl
      (reg_add_rank A I (κ.symm w)).symm (τ _ hyW) (ψO 1)
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val
        hze)).symm (eR 1)) a
      (by
        rw [← orientPoint_apply, LinearEquiv.apply_symm_apply]
        exact hιa)
    rw [← orientPoint_apply] at hF
    have h3 : HA.pointMap R (⟨p00, h0O⟩ : O) ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))
          (r + GA.regDim A.toGA I) χz hm b' =
        HA.pointMap R mz ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))
          (r + GA.regDim A.toGA I) χ mχ a := by
      have e1 := pointMap_comp R (⟨p00, h0O⟩ : O) mz ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))
        (r + GA.regDim A.toGA I) Λz χ mΛ mχ b'
      refine Eq.trans ?_ e1
      exact pointMap_congr R _ _ _ _ _ (fun q => (hχz q).trans rfl) _ _ _
    rw [h3, castH_apply]
    exact hF
  -- the model frame at `x`
  have hx0 : dist u0 u0 < ρ / 4 := by rw [dist_self]; linarith
  obtain ⟨O0, h00O, b0', hb0', -, hχ0⟩ :=
    frame u0 hx0 x y0 p0 hy0W hκu0.symm hxe
  let cx := chartAt (VFC.Rn n) x.val
  let χx : C(M1, VFC.Rn n × GA.E A.toGA.lab I) :=
    ⟨fun q => (cx (ψ0 q).1 - cx x.val, (ψ0 q).2),
      ((cx.continuousOn.comp_continuous (continuous_fst.comp ψ0.continuous)
        fun q => (hbase0 q).2).sub continuous_const).prod_mk
        (continuous_snd.comp ψ0.continuous)⟩
  have hχxinj : Function.Injective χx := by
    intro a b h
    have h1 := sub_left_inj.1 (Prod.ext_iff.1 h).1
    exact hψ0.injective
      (Prod.ext (cx.injOn (hbase0 a).2 (hbase0 b).2 h1) (Prod.ext_iff.1 h).2)
  have hψy : ∀ (q : M1) (y : A.toGA.Regular I) (z : ↥(VFC.zeros s)),
      q.val = ((0 : VFC.Rn r), y) → y.val.val = (z.val, 0) → ψ0 q = (z.val, 0) := by
    intro q y z hq hy
    rw [h0ψ q (by rw [hq]), hq]
    exact hy
  have hΦp : ∀ w hw (z : ↥(VFC.zeros s)), (κ.symm w).val.val = (z.val, 0) →
      χx (Λt w hw 1 p00) = (cx z.val - cx x.val, 0) := by
    intro w hw z hz
    have h1 := hψy (Λt w hw 1 p00) (κ.symm w) z (hp1 w hw) hz
    show (cx (ψ0 (Λt w hw 1 p00)).1 - cx x.val, (ψ0 (Λt w hw 1 p00)).2) = _
    rw [h1]
  let Φ0 : C(Dom, VFC.Rn n × GA.E A.toGA.lab I) := χx.comp (Λt u0 hx0 1)
  have hΦ00 : Φ0 p00 = ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I)) := by
    have h := hΦp u0 hx0 x (by rw [hκu0]; exact yv0)
    rw [sub_self] at h
    exact h
  have hΦ0inj : Function.Injective Φ0 := hχxinj.comp (hΛinj u0 hx0 1)
  have mΦ0 := mapsTo_punctured Φ0 hΦ0inj p00 _ hΦ00
  obtain ⟨ηx, hηx⟩ : ∃ ηx : HA.pointH R (0 : VFC.Rn n) n,
      ηx = orientPoint R n
        ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ x.val
          (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
        (K x y0 p0 (hbd y0) (τ y0 hy0W)
          ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val
            hxe)).symm (eR 1))) := ⟨_, rfl⟩
  have h2y : n + GA.dimE A.toGA.lab I = r + GA.regDim A.toGA I := (reg_add_rank A I y0).symm
  have hA : HA.pointMap R p00 ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))
      (r + GA.regDim A.toGA I) Φ0 mΦ0 b2 =
      castH R ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I)) h2y
        (HA.pointCross R l (0 : VFC.Rn n) (0 : GA.E A.toGA.lab I) n (GA.dimE A.toGA.lab I)
          (ηx ⊗ₜ[R] ψO 1)) := by
    let vO : C(O0, Dom) := ⟨Subtype.val, continuous_subtype_val⟩
    have mvO : Set.MapsTo vO {(⟨p00, h00O⟩ : O0)}ᶜ {p00}ᶜ :=
      mapsTo_punctured vO Subtype.val_injective _ _ rfl
    have h := hχ0 (Φ0.comp vO) (fun _ => rfl) (mΦ0.comp mvO)
    rw [pointMap_comp R _ p00 _ _ vO Φ0 mvO mΦ0,
      show HA.pointMap R (⟨p00, h00O⟩ : O0) p00 (r + GA.regDim A.toGA I) vO mvO b0' = b2
        from hb0' mvO] at h
    rw [hηx]
    exact h
  -- the constant relating the family to the frame
  have hgen : ∀ mm : modelOrientation R n, ∃ a : R,
      a • (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val) x.val
        hxe').hom (K x y0 p0 (hbd y0) (τ y0 hy0W)
          ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val
            hxe)).symm (eR 1))) = mm := by
    intro mm
    let Ft := LinearEquiv.ofBijective
      (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val) x.val hxe').hom
      (orientationMap_bijective n _)
    let eV := eR ≪≫ₗ (orientPoint R r
      ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val hxe)).symm
    let φ : vectorOrientation R r (E x.val) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val) :=
      (LinearMap.toSpanSingleton R _ (Ft.symm mm)).comp eV.symm.toLinearMap
    obtain ⟨a, ha⟩ := (hτ y0 hy0W).2 ((K x y0 p0 (hbd y0)).symm φ)
    have ha' : a • K x y0 p0 (hbd y0) (τ y0 hy0W) = φ := by
      rw [← map_smul]
      have : a • τ y0 hy0W = (K x y0 p0 (hbd y0)).symm φ := ha
      rw [this, LinearEquiv.apply_symm_apply]
    refine ⟨a, ?_⟩
    have h1 : φ (eV 1) = Ft.symm mm := by
      show (eV.symm (eV 1)) • Ft.symm mm = _
      rw [eV.symm_apply_apply, one_smul]
    have h2 : a • K x y0 p0 (hbd y0) (τ y0 hy0W) (eV 1) = Ft.symm mm := by
      rw [← h1, ← ha']
      rfl
    have h3 := congrArg Ft h2
    rw [map_smul, Ft.apply_symm_apply] at h3
    exact h3
  obtain ⟨c0, hc0⟩ := hgen (f ((fibreTransport R r (trivializationAt (VFC.Rn r) E x.val) x.val
    hxe).hom ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ
      x.val hxe)).symm (eR 1))))
  refine ⟨W0, N, τ, U, c0, hreg, hNo, hy0N, fun _ h => h.2, hU, hxU,
    fun z y p hy hyW hyN hzU hzV => ?_⟩
  obtain ⟨⟨⟨hys, hyb⟩, -⟩, -⟩ := hyN
  obtain ⟨w, hwd⟩ : ∃ w, w = κ y := ⟨_, rfl⟩
  have hw : dist w u0 < ρ / 4 := by rw [hwd]; exact hyb
  have hyeq : y = κ.symm w := by rw [hwd]; exact (κ.left_inv hys).symm
  have yv := foot_point A I z y p
  have hM : ((0 : VFC.Rn r), y) ∈ M1 := by
    rw [hyeq]
    exact (hmem 0 w h00 (by linarith)).2.1
  have hψ1 : ψ0 ⟨_, hM⟩ = (z.val, 0) := hψy ⟨_, hM⟩ y z rfl yv
  have hze : z.val ∈ (trivializationAt (VFC.Rn r) E x.val).baseSet := by
    have h := (hbase0 ⟨_, hM⟩).1
    rwa [hψ1] at h
  have hzc : z.val ∈ cx.source := by
    have h := (hbase0 ⟨_, hM⟩).2
    rwa [hψ1] at h
  have hze' : z.val ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hzc
  obtain ⟨O, h0O, b', hb', hsrc, hχz⟩ := frame w hw z y p hyW hyeq hze
  have yv' : (κ.symm w).val.val = (z.val, 0) := by rw [← hyeq]; exact yv
  -- translate the product structure at `x`
  obtain ⟨d1, hd1⟩ : ∃ d1 : VFC.Rn n, d1 = cx z.val - cx x.val := ⟨_, rfl⟩
  let Φ1 : C(Dom, VFC.Rn n × GA.E A.toGA.lab I) := χx.comp (Λt w hw 1)
  have hΦ10 : Φ1 p00 = (d1, 0) := by
    rw [hd1]
    exact hΦp w hw z yv'
  have hΦ1inj : Function.Injective Φ1 := hχxinj.comp (hΛinj w hw 1)
  have mΦ1 := mapsTo_punctured Φ1 hΦ1inj p00 _ hΦ10
  let T1 : C(VFC.Rn n, VFC.Rn n) := ⟨fun a => a + d1, continuous_id.add continuous_const⟩
  have hT10 : T1 0 = d1 := zero_add _
  have mT1 := mapsTo_punctured T1 (add_left_injective d1) 0 d1 hT10
  let T : C(VFC.Rn n × GA.E A.toGA.lab I, VFC.Rn n × GA.E A.toGA.lab I) :=
    T1.prodMap (ContinuousMap.id _)
  have mT : Set.MapsTo T {((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))}ᶜ
      {(d1, (0 : GA.E A.toGA.lab I))}ᶜ :=
    mapsTo_punctured T (Function.Injective.prodMap (add_left_injective d1) Function.injective_id)
      _ _ (Prod.ext hT10 rfl)
  have hΛ0 : ∀ q : Dom, (Λ w hw (q, 0)) = Λt u0 hx0 1 q := by
    intro q
    apply Subtype.ext
    rw [hΛv, hΛ1]
    show (q.val.1, κ.symm (q.val.2.val + ((0 : unitInterval) : ℝ) • (w - u0))) = _
    rw [Set.Icc.coe_zero, zero_smul, sub_self]
  have hhom : HA.pointMap R p00 (d1, (0 : GA.E A.toGA.lab I)) (r + GA.regDim A.toGA I) Φ1 mΦ1 b2
      = HA.pointMap R p00 (d1, (0 : GA.E A.toGA.lab I)) (r + GA.regDim A.toGA I) (T.comp Φ0)
        (mT.comp mΦ0) b2 := by
    let H : C(Dom × unitInterval, VFC.Rn n × GA.E A.toGA.lab I) :=
      ⟨fun q => χx (Λ w hw q) - χx (Λ w hw (p00, q.2)) + (d1, 0),
        ((χx.continuous.comp (Λ w hw).continuous).sub (χx.continuous.comp
          ((Λ w hw).continuous.comp (continuous_const.prod_mk continuous_snd)))).add
          continuous_const⟩
    refine (pointMap_homotopy R p00 (d1, (0 : GA.E A.toGA.lab I)) (r + GA.regDim A.toGA I)
      (T.comp Φ0) Φ1 (mT.comp mΦ0) mΦ1 H (fun q => ?_) (fun q => ?_) (fun q hq t h => ?_) b2).symm
    · show T (Φ0 q) = χx (Λ w hw (q, 0)) - χx (Λ w hw (p00, 0)) + (d1, 0)
      rw [hΛ0, hΛ0, show χx (Λt u0 hx0 1 q) = Φ0 q from rfl,
        show χx (Λt u0 hx0 1 p00) = Φ0 p00 from rfl, hΦ00]
      refine Prod.ext ?_ ?_
      · show (Φ0 q).1 + d1 = (Φ0 q).1 - 0 + d1
        rw [sub_zero]
      · show (Φ0 q).2 = (Φ0 q).2 - 0 + 0
        rw [sub_zero, add_zero]
    · show Φ1 q = χx (Λt w hw 1 q) - χx (Λt w hw 1 p00) + (d1, 0)
      rw [show χx (Λt w hw 1 q) = Φ1 q from rfl, show χx (Λt w hw 1 p00) = Φ1 p00 from rfl,
        hΦ10, sub_add_cancel]
    · have h1 : χx (Λt w hw t q) - χx (Λt w hw t p00) + (d1, 0) = (d1, 0) := h
      have h2 := sub_eq_zero.1 (add_left_eq_self.1 h1)
      exact hq (hΛinj w hw t (hχxinj h2))
  have hB : HA.pointMap R p00 (d1, (0 : GA.E A.toGA.lab I)) (r + GA.regDim A.toGA I) Φ1 mΦ1 b2 =
      castH R (d1, (0 : GA.E A.toGA.lab I)) h2y
        (HA.pointCross R l d1 (0 : GA.E A.toGA.lab I) n (GA.dimE A.toGA.lab I)
          (HA.pointMap R (0 : VFC.Rn n) d1 n T1 mT1 ηx ⊗ₜ[R] ψO 1)) := by
    have e5 := pointCross_natural R l (0 : VFC.Rn n) (0 : GA.E A.toGA.lab I) d1
      (0 : GA.E A.toGA.lab I) T1 (ContinuousMap.id _) mT1 (fun _ h => h) mT n
      (GA.dimE A.toGA.lab I) ηx (ψO 1)
    rw [pointMap_id] at e5
    rw [hhom, pointMap_comp R p00 _ _ _ Φ0 T mΦ0 mT, hA, pointMap_castH]
    exact congrArg (castH R _ h2y) e5
  -- push forward through the transition map to the chart at `z`
  let cz := chartAt (VFC.Rn n) z.val
  let Ω1 : Opens (VFC.Rn n) :=
    ⟨(fun a => a + cx x.val) ⁻¹' (cx.target ∩ cx.symm ⁻¹' cz.source),
      (cx.continuousOn_symm.isOpen_inter_preimage cx.open_target cz.open_source).preimage
        (continuous_id.add continuous_const)⟩
  have hfst : ∀ q : M1, (χx q).1 + cx x.val = cx (ψ0 q).1 := by
    intro q
    show cx (ψ0 q).1 - cx x.val + cx x.val = _
    rw [sub_add_cancel]
  have hd1x : d1 + cx x.val = cx z.val := by rw [hd1, sub_add_cancel]
  have hd1Ω : d1 ∈ Ω1 := by
    show d1 + cx x.val ∈ cx.target ∩ cx.symm ⁻¹' cz.source
    rw [hd1x]
    refine ⟨cx.map_source hzc, ?_⟩
    show cx.symm (cx z.val) ∈ cz.source
    rw [cx.left_inv hzc]
    exact mem_chart_source _ z.val
  have hfmem : ∀ q : O, (Φ1 q.val).1 ∈ Ω1 := by
    intro q
    show (χx (Λt w hw 1 q.val)).1 + cx x.val ∈ cx.target ∩ cx.symm ⁻¹' cz.source
    rw [hfst]
    refine ⟨cx.map_source (hbase0 _).2, ?_⟩
    show cx.symm (cx (ψ0 (Λt w hw 1 q.val)).1) ∈ cz.source
    rw [cx.left_inv (hbase0 _).2]
    exact hsrc q
  let fz : C(O, Ω1 × GA.E A.toGA.lab I) :=
    ⟨fun q => (⟨(Φ1 q.val).1, hfmem q⟩, (Φ1 q.val).2),
      ((continuous_fst.comp (Φ1.continuous.comp continuous_subtype_val)).subtype_mk _).prod_mk
        (continuous_snd.comp (Φ1.continuous.comp continuous_subtype_val))⟩
  let pΩ : Ω1 × GA.E A.toGA.lab I := (⟨d1, hd1Ω⟩, 0)
  have hfz0 : fz ⟨p00, h0O⟩ = pΩ :=
    Prod.ext (Subtype.ext (Prod.ext_iff.1 hΦ10).1) (Prod.ext_iff.1 hΦ10).2
  have hfzinj : Function.Injective fz := by
    intro a b h
    have h1 : Φ1 a.val = Φ1 b.val :=
      Prod.ext (congrArg (fun t => t.1.val) h) (congrArg (fun t => t.2) h)
    exact Subtype.ext (hΦ1inj h1)
  have mfz := mapsTo_punctured fz hfzinj ⟨p00, h0O⟩ pΩ hfz0
  let vΩ : C(Ω1, VFC.Rn n) := ⟨Subtype.val, continuous_subtype_val⟩
  have mvΩ := mapsTo_punctured vΩ Subtype.val_injective (⟨d1, hd1Ω⟩ : Ω1) d1 rfl
  let iΩ : C(Ω1 × GA.E A.toGA.lab I, VFC.Rn n × GA.E A.toGA.lab I) :=
    vΩ.prodMap (ContinuousMap.id _)
  have hiΩ : Topology.IsOpenEmbedding iΩ :=
    Ω1.2.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
  have miΩ : Set.MapsTo iΩ {pΩ}ᶜ {(d1, (0 : GA.E A.toGA.lab I))}ᶜ :=
    mapsTo_punctured iΩ hiΩ.injective pΩ _ rfl
  let vO : C(O, Dom) := ⟨Subtype.val, continuous_subtype_val⟩
  have mvO : Set.MapsTo vO {(⟨p00, h0O⟩ : O)}ᶜ {p00}ᶜ :=
    mapsTo_punctured vO Subtype.val_injective _ _ rfl
  obtain ⟨γ, hγd⟩ : ∃ γ : HA.pointH R pΩ (r + GA.regDim A.toGA I),
      γ = HA.pointMap R (⟨p00, h0O⟩ : O) pΩ (r + GA.regDim A.toGA I) fz mfz b' := ⟨_, rfl⟩
  have hiγ : HA.pointMap R pΩ (d1, (0 : GA.E A.toGA.lab I)) (r + GA.regDim A.toGA I) iΩ miΩ γ =
      HA.pointMap R p00 (d1, (0 : GA.E A.toGA.lab I)) (r + GA.regDim A.toGA I) Φ1 mΦ1 b2 := by
    rw [hγd, ← pointMap_comp R _ pΩ _ _ fz iΩ mfz miΩ]
    have e : HA.pointMap R (⟨p00, h0O⟩ : O) (d1, (0 : GA.E A.toGA.lab I))
          (r + GA.regDim A.toGA I) (iΩ.comp fz) (miΩ.comp mfz) b' =
        HA.pointMap R (⟨p00, h0O⟩ : O) (d1, (0 : GA.E A.toGA.lab I))
          (r + GA.regDim A.toGA I) (Φ1.comp vO) (mΦ1.comp mvO) b' :=
      pointMap_congr R _ _ _ _ _ (fun _ => rfl) _ _ _
    rw [e, pointMap_comp R _ p00 _ _ vO Φ1 mvO mΦ1,
      show HA.pointMap R (⟨p00, h0O⟩ : O) p00 (r + GA.regDim A.toGA I) vO mvO b' = b2
        from hb' mvO]
  obtain ⟨η1, hη1⟩ := (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R (VFC.Rn n)
    (Ω1 : Set (VFC.Rn n)) Ω1.2 d1 hd1Ω n).2 (HA.pointMap R (0 : VFC.Rn n) d1 n T1 mT1 ηx)
  have hγ : γ = castH R pΩ h2y
      (HA.pointCross R l (⟨d1, hd1Ω⟩ : Ω1) (0 : GA.E A.toGA.lab I) n (GA.dimE A.toGA.lab I)
        (η1 ⊗ₜ[R] ψO 1)) := by
    apply (pointMap_bijective R iΩ hiΩ pΩ (d1, (0 : GA.E A.toGA.lab I)) rfl
      (r + GA.regDim A.toGA I) miΩ).1
    have e5 := pointCross_natural R l (⟨d1, hd1Ω⟩ : Ω1) (0 : GA.E A.toGA.lab I) d1
      (0 : GA.E A.toGA.lab I) vΩ (ContinuousMap.id _) mvΩ (fun _ h => h) miΩ n
      (GA.dimE A.toGA.lab I) η1 (ψO 1)
    rw [pointMap_id, show HA.pointMap R (⟨d1, hd1Ω⟩ : Ω1) d1 n vΩ mvΩ η1 =
      HA.pointMap R (0 : VFC.Rn n) d1 n T1 mT1 ηx from hη1] at e5
    rw [hiγ, hB, pointMap_castH]
    exact (congrArg (castH R _ h2y) e5).symm
  let g1 : C(Ω1, VFC.Rn n) :=
    ⟨fun a => cz (cx.symm (a.val + cx x.val)) - cz z.val,
      (cz.continuousOn.comp_continuous (cx.continuousOn_symm.comp_continuous
        (continuous_subtype_val.add continuous_const) fun a => a.2.1) fun a => a.2.2).sub
        continuous_const⟩
  have hg1d : g1 ⟨d1, hd1Ω⟩ = 0 := by
    show cz (cx.symm (d1 + cx x.val)) - cz z.val = 0
    rw [hd1x, cx.left_inv hzc, sub_self]
  have hg1inj : Function.Injective g1 := by
    intro a b h
    have h1 := sub_left_inj.1 h
    have h2 := cz.injOn a.2.2 b.2.2 h1
    have h3 := cx.symm.injOn a.2.1 b.2.1 h2
    exact Subtype.ext (add_right_cancel h3)
  have mg1 := mapsTo_punctured g1 hg1inj (⟨d1, hd1Ω⟩ : Ω1) 0 hg1d
  let Gm : C(Ω1 × GA.E A.toGA.lab I, VFC.Rn n × GA.E A.toGA.lab I) :=
    g1.prodMap (ContinuousMap.id _)
  have mGm : Set.MapsTo Gm {pΩ}ᶜ {((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))}ᶜ :=
    mapsTo_punctured Gm (Function.Injective.prodMap hg1inj Function.injective_id) pΩ _
      (Prod.ext hg1d rfl)
  have hχzq : ∀ q : O, (Gm.comp fz) q =
      (cz (ψ0 (Λt w hw 1 q.val)).1 - cz z.val, (ψ0 (Λt w hw 1 q.val)).2) := by
    intro q
    show (cz (cx.symm ((χx (Λt w hw 1 q.val)).1 + cx x.val)) - cz z.val,
      (ψ0 (Λt w hw 1 q.val)).2) = _
    rw [hfst, cx.left_inv (hbase0 _).2]
  have hzr := hχz (Gm.comp fz) hχzq (mGm.comp mfz)
  rw [pointMap_comp R _ pΩ _ _ fz Gm mfz mGm, ← hγd, hγ, pointMap_castH] at hzr
  have e6 := pointCross_natural R l (⟨d1, hd1Ω⟩ : Ω1) (0 : GA.E A.toGA.lab I) (0 : VFC.Rn n)
    (0 : GA.E A.toGA.lab I) g1 (ContinuousMap.id _) mg1 (fun _ h => h) mGm n
    (GA.dimE A.toGA.lab I) η1 (ψO 1)
  rw [pointMap_id] at e6
  have hzr' := (congrArg (castH R _ h2y) e6).symm.trans hzr
  have LE : GA.E A.toGA.lab I ≃L[ℝ] VFC.Rn (GA.dimE A.toGA.lab I) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_obs A I]
      exact finrank_euclideanSpace_fin.symm)
  have hηz := cross_left_inj l (0 : VFC.Rn n) (0 : GA.E A.toGA.lab I) n (GA.dimE A.toGA.lab I)
    (PartialHomeomorph.refl (VFC.Rn n)) LE.toHomeomorph.toPartialHomeomorph trivial trivial ψO _ _
    ((castH R _ h2y).injective hzr')
  -- the transition map acts through its derivative
  obtain ⟨L, hL1, hLd⟩ := transition_deriv x.val z.val hzc hze'
    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) z.val)
  let Ω2 : Opens (VFC.Rn n) := ⟨(fun a => a + d1) ⁻¹' Ω1,
    Ω1.2.preimage (continuous_id.add continuous_const)⟩
  have h02 : (0 : VFC.Rn n) ∈ Ω2 := by
    show 0 + d1 ∈ Ω1
    rw [zero_add]
    exact hd1Ω
  let T2 : C(Ω2, Ω1) := ⟨fun a => ⟨a.val + d1, a.2⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩
  have hT2 : Topology.IsOpenEmbedding T2 :=
    (Ω1.2.isOpenEmbedding_subtypeVal.of_comp_iff T2).1
      ((Homeomorph.addRight d1).isOpenEmbedding.comp Ω2.2.isOpenEmbedding_subtypeVal)
  have hT20 : T2 ⟨0, h02⟩ = ⟨d1, hd1Ω⟩ := Subtype.ext (zero_add _)
  have mT2 := mapsTo_punctured T2 hT2.injective (⟨0, h02⟩ : Ω2) _ hT20
  obtain ⟨γ', hγ'⟩ := (pointMap_bijective R T2 hT2 ⟨0, h02⟩ ⟨d1, hd1Ω⟩ hT20 n mT2).2 η1
  have hder := pointMap_eq_derivative R (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R)
    (Ω2 : Set (VFC.Rn n)) Ω2.2 h02 (g1.comp T2)
    (fun a => cz (cx.symm (a + cx z.val)) - cz z.val)
    (fun a => by
      show cz (cx.symm (a.val + d1 + cx x.val)) - cz z.val = _
      rw [add_assoc, hd1x])
    (by
      show cz (cx.symm (0 + cx z.val)) - cz z.val = 0
      rw [zero_add, cx.left_inv hzc, sub_self])
    L hLd n (mg1.comp mT2) γ'
  have hinc : HA.pointInclusion R (Ω2 : Set (VFC.Rn n)) 0 h02 n γ' = ηx := by
    let Tn : C(VFC.Rn n, VFC.Rn n) := ⟨fun a => a - d1, continuous_id.sub continuous_const⟩
    have hTn : Tn d1 = 0 := sub_self _
    have mTn := mapsTo_punctured Tn (sub_left_injective : Function.Injective fun a : VFC.Rn n => a - d1)
      d1 0 hTn
    let v2 : C(Ω2, VFC.Rn n) := ⟨Subtype.val, continuous_subtype_val⟩
    have mv2 := mapsTo_punctured v2 Subtype.val_injective (⟨0, h02⟩ : Ω2) 0 rfl
    show HA.pointMap R (⟨0, h02⟩ : Ω2) 0 n v2 mv2 γ' = ηx
    have e : HA.pointMap R (⟨0, h02⟩ : Ω2) 0 n v2 mv2 γ' =
        HA.pointMap R (⟨0, h02⟩ : Ω2) 0 n ((Tn.comp vΩ).comp T2) ((mTn.comp mvΩ).comp mT2) γ' :=
      pointMap_congr R _ _ _ _ _ (fun a => (add_sub_cancel_right a.val d1).symm) _ _ _
    rw [e, pointMap_comp R _ (⟨d1, hd1Ω⟩ : Ω1) _ _ T2 (Tn.comp vΩ) mT2 (mTn.comp mvΩ), hγ',
      pointMap_comp R _ d1 _ _ vΩ Tn mvΩ mTn,
      show HA.pointMap R (⟨d1, hd1Ω⟩ : Ω1) d1 n vΩ mvΩ η1 =
        HA.pointMap R (0 : VFC.Rn n) d1 n T1 mT1 ηx from hη1,
      ← pointMap_comp R _ d1 _ _ T1 Tn mT1 mTn]
    have e' : HA.pointMap R (0 : VFC.Rn n) 0 n (Tn.comp T1) (mTn.comp mT1) ηx =
        HA.pointMap R (0 : VFC.Rn n) 0 n (ContinuousMap.id _) (fun _ h => h) ηx :=
      pointMap_congr R _ _ _ _ _ (fun a => add_sub_cancel_right a d1) _ _ _
    rw [e', pointMap_id]
  have hg1η : HA.pointMap R (⟨d1, hd1Ω⟩ : Ω1) 0 n g1 mg1 η1 =
      HA.pointMap R (0 : VFC.Rn n) (0 : VFC.Rn n) n ⟨L, L.continuous⟩ (linear_punctured L) ηx := by
    rw [← hγ', ← pointMap_comp R _ (⟨d1, hd1Ω⟩ : Ω1) _ _ T2 g1 mT2 mg1, hder, hinc]
  rw [hg1η] at hηz
  have hcomp := orientPoint_comp R n
    ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ z.val hze')
    ((trivializationAt (VFC.Rn n) (TangentFibre n B) z.val).continuousLinearEquivAt ℝ z.val
      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) z.val))
    L hL1 (linear_punctured L)
    (K z y p (hbd y) (τ y hyW)
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val
        hze)).symm (eR 1)))
  have hLinj := (pointMap_bijective R ⟨L, L.continuous⟩ L.toHomeomorph.isOpenEmbedding
    (0 : VFC.Rn n) 0 (map_zero L) n (linear_punctured L)).1
  have hconst := hLinj (hcomp.trans hηz.symm)
  rw [hηx, orientPoint_apply, orientPoint_apply] at hconst
  have hconst' := relCast_injective R (vectorOrientation_eq R n (VFC.Rn n)) hconst
  -- conclude
  have hv0 : (fibreTransport R r (trivializationAt (VFC.Rn r) E x.val) z.val hze).hom
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val
        hze)).symm (eR 1)) =
      (fibreTransport R r (trivializationAt (VFC.Rn r) E x.val) x.val hxe).hom
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val
        hxe)).symm (eR 1)) := by
    apply relCast_injective R (vectorOrientation_eq R r (VFC.Rn r))
    have h1 := (orientPoint R r ((trivializationAt (VFC.Rn r) E
      x.val).continuousLinearEquivAt ℝ z.val hze)).apply_symm_apply (eR 1)
    have h2 := (orientPoint R r ((trivializationAt (VFC.Rn r) E
      x.val).continuousLinearEquivAt ℝ x.val hxe)).apply_symm_apply (eR 1)
    rw [orientPoint_apply] at h1 h2
    exact h1.trans h2.symm
  have hmemU : (⟨z.val, hzV⟩ : V) ∈ t := by rw [← hUt]; exact hzU
  have hfz : (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val) z.val
        hze').hom (σ.1 ⟨z.val, hzV⟩
        ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val
          hze)).symm (eR 1))) =
      f ((fibreTransport R r (trivializationAt (VFC.Rn r) E x.val) z.val hze).hom
        ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val
          hze)).symm (eR 1))) :=
    ht _ hmemU hze hze' _
  have hconst'' : (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val) x.val
        hxe').hom (K x y0 p0 (hbd y0) (τ y0 hy0W)
        ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val
          hxe)).symm (eR 1))) =
      (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val) z.val hze').hom
        (K z y p (hbd y) (τ y hyW)
        ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val
          hze)).symm (eR 1))) := hconst'.symm
  rw [hv0, ← hc0, hconst'', ← map_smul] at hfz
  have hfinal : σ.1 ⟨z.val, hzV⟩
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val
        hze)).symm (eR 1)) =
      c0 • K z y p (hbd y) (τ y hyW)
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val
        hze)).symm (eR 1)) :=
    (orientationMap_bijective (R := R) n _).1 hfz
  rw [map_smul]
  change c0 • K z y p (hbd y) (τ y hyW) = σ.1 ⟨z.val, hzV⟩
  let eVz := eR ≪≫ₗ (orientPoint R r
    ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ z.val hze)).symm
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, rfl⟩ := eVz.surjective v
  have ha : eVz a = a • eVz 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [ha, map_smul, map_smul]
  exact congrArg (a • ·) hfinal.symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
end

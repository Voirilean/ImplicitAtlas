import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Reg
import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Solve
import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Lifts

/-!
# One-forms in the Dirichlet Hilbert space, and smooth primitives of a real Čech cocycle
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Metric Set Filter
open ImplicitAtlas.Full.DM.Impl.RiemannDipole
open ImplicitAtlas.Full.DM.Impl.RiemannPeriods (Cocycle)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.HodgeRep

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- A continuous real one-form, given by its complex coefficient in every chart. -/
structure Form (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] where
  v : M → ℂ → ℂ
  cont : ∀ x : M, ContinuousOn (v x) (chartAt ℂ x).target
  compat : ∀ x y : M, ∀ z ∈ ov x y,
    v x z = starRingEnd ℂ (deriv (tr x y) z) * v y (tr x y z)

theorem hasDerivAt_tr [IsManifold 𝓘(ℂ, ℂ) ω M] {x y : M} {z : ℂ} (hz : z ∈ ov x y) :
    HasDerivAt (tr x y) (deriv (tr x y) z) z :=
  ((differentiableOn_tr x y).differentiableAt ((isOpen_ov x y).mem_nhds hz)).hasDerivAt

/-- The chain rule for the gradient under a change of chart. -/
theorem grad_coord_tr [IsManifold 𝓘(ℂ, ℂ) ω M] {x y : M} {w : M → ℝ} {z : ℂ} (hz : z ∈ ov x y)
    (hw : DifferentiableAt ℝ (coord y w) (tr x y z)) :
    grad (coord x w) z = starRingEnd ℂ (deriv (tr x y) z) * grad (coord y w) (tr x y z) := by
  rw [grad_congr (coord_eventuallyEq w hz)]
  exact grad_comp (hasDerivAt_tr hz) hw

/-- The differential of a smooth function. -/
def gradForm [IsManifold 𝓘(ℂ, ℂ) ω M] (w : smoothFns M) : Form M where
  v x := grad (coord x w)
  cont x := Smooth.gradOn w.2 x
  compat _ _ _ hz := grad_coord_tr hz (Smooth.diffAt w.2 _ (tr_mem hz).1)

variable {p : M} (A : Atlas p)

theorem memℒp_form (u : Form M) (j : Fin A.n) :
    Memℒp (u.v (A.x j)) 2 (volume.restrict (A.Q j)) := by
  have := A.finite_Q j
  have hc : ContinuousOn (u.v (A.x j)) (closedBall (A.z j) (A.r j)) :=
    (u.cont _).mono (A.closedBall_sub j)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (A.z j) (A.r j)).exists_bound_of_continuousOn hc
  refine Memℒp.of_bound ((hc.mono ((A.Q_sub j).trans ball_subset_closedBall)).aestronglyMeasurable
    (A.measurableSet_Q j)) C ?_
  exact (ae_restrict_iff' (A.measurableSet_Q j)).2
    (Eventually.of_forall fun z hz => hC z (ball_subset_closedBall (A.Q_sub j hz)))

/-- A one-form as an element of the Hilbert space. -/
def emb (u : Form M) : A.Space :=
  (WithLp.equiv 2 _).symm fun j => (memℒp_form A u j).toLp _

theorem emb_gradForm [IsManifold 𝓘(ℂ, ℂ) ω M] (w : smoothFns M) :
    emb A (gradForm w) = A.T w := rfl

theorem inner_emb (u u' : Form M) :
    ⟪emb A u, emb A u'⟫_ℝ = ∑ j, ∫ z in A.Q j, ⟪u.v (A.x j) z, u'.v (A.x j) z⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪(memℒp_form A u j).toLp _, (memℒp_form A u' j).toLp _⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memℒp_form A u j).coeFn_toLp, (memℒp_form A u' j).coeFn_toLp] with z h1 h2
  rw [h1, h2]

theorem integrableOn_inner_form (u u' : Form M) (x : M) {C : Set ℂ} (hC : IsCompact C)
    (hCt : C ⊆ (chartAt ℂ x).target) :
    IntegrableOn (fun z => ⟪u.v x z, u'.v x z⟫_ℝ) C :=
  (((u.cont x).mono hCt).inner ((u'.cont x).mono hCt)).integrableOn_compact hC

/-- A chart integral of the pairing of two forms splits along the partition of the surface. -/
theorem integral_decomp_form [IsManifold 𝓘(ℂ, ℂ) ω M] (u u' : Form M) (x : M) {W C : Set ℂ}
    (hW : MeasurableSet W) (hC : IsCompact C) (hWC : W ⊆ C) (hCt : C ⊆ (chartAt ℂ x).target) :
    ∫ z in W, ⟪u.v x z, u'.v x z⟫_ℝ =
      ∑ j, ∫ w in tr x (A.x j) '' A.piece x W j, ⟪u.v (A.x j) w, u'.v (A.x j) w⟫_ℝ := by
  have hWt : W ⊆ (chartAt ℂ x).target := hWC.trans hCt
  have hi : IntegrableOn (fun z => ⟪u.v x z, u'.v x z⟫_ℝ) W :=
    (integrableOn_inner_form u u' x hC hCt).mono_set hWC
  conv_lhs => rw [← A.iUnion_piece x hWt]
  rw [integral_fintype_iUnion (fun j => A.measurableSet_piece x hW j) (A.disjoint_piece x W)
    (fun j => hi.mono_set (A.piece_sub x W j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hov := A.piece_sub_ov x W j
  have key := integral_image_holomorphic (ψ := tr x (A.x j)) (A.measurableSet_piece x hW j)
    (fun z hz => (differentiableOn_tr x (A.x j)).differentiableAt
      ((isOpen_ov _ _).mem_nhds (hov hz)))
    ((injOn_tr _ _).mono hov) (fun w => ⟪u.v (A.x j) w, u'.v (A.x j) w⟫_ℝ)
  rw [key]
  refine setIntegral_congr_fun (A.measurableSet_piece x hW j) fun z hz => ?_
  show ⟪u.v x z, u'.v x z⟫_ℝ = _
  rw [u.compat x (A.x j) z (hov hz), u'.compat x (A.x j) z (hov hz), inner_conj_mul]

/-- Pairing a form with the differential of a test function supported in one chart set. -/
theorem inner_emb_ext [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] (u : Form M) (x : M) {W C : Set ℂ}
    (hW : MeasurableSet W) (hC : IsCompact C) (hWC : W ⊆ C) (hCt : C ⊆ (chartAt ℂ x).target)
    {φ : ℂ → ℝ} (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ W) (hs : Smooth (ext x φ)) :
    ⟪emb A u, A.T ⟨ext x φ, hs⟩⟫_ℝ = ∫ z in W, ⟪u.v x z, grad φ z⟫_ℝ := by
  have hWt : W ⊆ (chartAt ℂ x).target := hWC.trans hCt
  have htsub : tsupport φ ⊆ (chartAt ℂ x).target := hsub.trans hWt
  set g : Form M := gradForm ⟨ext x φ, hs⟩ with hg
  have e0 : ∫ z in W, ⟪u.v x z, grad φ z⟫_ℝ = ∫ z in W, ⟪u.v x z, g.v x z⟫_ℝ := by
    refine setIntegral_congr_fun hW fun z hz => ?_
    have ev : coord x (ext x φ) =ᶠ[𝓝 z] φ := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds (hWt hz)] with v hv
      exact coord_ext x φ hv
    show ⟪u.v x z, grad φ z⟫_ℝ = ⟪u.v x z, grad (coord x (ext x φ)) z⟫_ℝ
    rw [grad_congr ev]
  rw [e0, integral_decomp_form A u g x hW hC hWC hCt, ← emb_gradForm, ← hg, inner_emb]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (A.measurableSet_Q j)
    (A.mapsTo_piece x W j).image_subset fun v hv => ?_
  obtain ⟨hvQ, hvn⟩ := hv
  have hvt : v ∈ (chartAt ℂ (A.x j)).target := A.mem_target_of_mem_Q hvQ
  have hqK : (chartAt ℂ (A.x j)).symm v ∉ (chartAt ℂ x).symm '' tsupport φ := by
    rintro ⟨z, hz, e⟩
    apply hvn
    have hzt : z ∈ (chartAt ℂ x).target := htsub hz
    have hsj : (chartAt ℂ (A.x j)).symm v ∈ (chartAt ℂ (A.x j)).source :=
      (chartAt ℂ (A.x j)).map_target hvt
    have hball : (chartAt ℂ (A.x j)).symm v ∈ A.D j := by
      refine ⟨hsj, ?_⟩
      rw [mem_preimage, (chartAt ℂ (A.x j)).right_inv hvt]
      exact A.Q_sub j hvQ
    refine ⟨z, ⟨⟨hsub hz, hzt, ?_⟩, fun c => ?_⟩, ?_⟩
    · rw [mem_preimage, e]
      exact hball
    · obtain ⟨k, hk⟩ := mem_iUnion.1 c
      obtain ⟨hlt, hk⟩ := mem_iUnion.1 hk
      apply hvQ.2
      refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hlt, A.Q_sub j hvQ, ?_⟩⟩
      have := hk.2
      rw [mem_preimage, e] at this
      exact this
    · show chartAt ℂ (A.x j) ((chartAt ℂ x).symm z) = v
      rw [e, (chartAt ℂ (A.x j)).right_inv hvt]
  have hK := (isCompact_symm_image x hc htsub).isClosed
  have ev : coord (A.x j) (ext x φ) =ᶠ[𝓝 v] fun _ => (0:ℝ) := by
    have hcont := (chartAt ℂ (A.x j)).continuousAt_symm hvt
    filter_upwards [hcont.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hqK)] with w hw
    exact ext_eq_zero hw
  show ⟪u.v (A.x j) v, grad (coord (A.x j) (ext x φ)) v⟫_ℝ = 0
  rw [grad_zero_of_eventually ev, inner_zero_right]

/-! ### Smooth primitives of the cocycle -/

/-- A disc atlas whose doubled discs lie in the chosen members of the cover. -/
theorem exists_atlas_sub [CompactSpace M] (K : Cocycle M) (p : M) :
    ∃ A : Atlas p, ∀ i, ∀ z ∈ closedBall (A.z i) (2 * A.r i),
      (chartAt ℂ (A.x i)).symm z ∈ K.U (K.ix (A.x i)) := by
  classical
  have h : ∀ q : M, ∃ r > 0, closedBall (chartAt ℂ q q) (2 * r) ⊆
      (chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' K.U (K.ix q) := by
    intro q
    have o : IsOpen ((chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' K.U (K.ix q)) :=
      (chartAt ℂ q).isOpen_inter_preimage_symm (K.isOpen _)
    have m : chartAt ℂ q q ∈ (chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' K.U (K.ix q) := by
      refine ⟨mem_chart_target ℂ q, ?_⟩
      rw [mem_preimage, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
      exact K.mem_ix q
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 o _ m
    exact ⟨ε / 4, by linarith, (closedBall_subset_ball (by linarith)).trans hε⟩
  choose r r0 hr using h
  let D : M → Set M := fun q =>
    (chartAt ℂ q).source ∩ (chartAt ℂ q) ⁻¹' ball (chartAt ℂ q q) (r q)
  have Dn : ∀ q, D q ∈ 𝓝 q := fun q =>
    inter_mem ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))
      (((chartAt ℂ q).continuousAt (mem_chart_source ℂ q)).preimage_mem_nhds
        (ball_mem_nhds _ (r0 q)))
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover D (fun q _ => Dn q)
  let s : Finset M := insert p t
  refine ⟨{ n := s.card
            x := fun i => (s.equivFin.symm i).1
            r := fun i => r (s.equivFin.symm i).1
            i0 := s.equivFin ⟨p, Finset.mem_insert_self _ _⟩
            hx0 := by simp
            hr := fun i => r0 _
            hsub := fun i => (hr _).trans inter_subset_left
            cover := fun q => ?_ }, fun i z hz => (hr _ hz).2⟩
  obtain ⟨q0, hq0, hh⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  refine ⟨s.equivFin ⟨q0, Finset.mem_insert_of_mem hq0⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hh

/-- A real Čech cocycle has smooth primitives (partition of unity). -/
theorem exists_primitives [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (K : Cocycle M) (A : Atlas p)
    (hA : ∀ i, ∀ z ∈ closedBall (A.z i) (2 * A.r i),
      (chartAt ℂ (A.x i)).symm z ∈ K.U (K.ix (A.x i))) :
    ∃ g : K.ι → M → ℝ,
      (∀ i k, ∀ y ∈ K.U i ∩ K.U k, g i y - g k y = K.b i k y) ∧
      ∀ i x, ∀ z ∈ (chartAt ℂ x).target, (chartAt ℂ x).symm z ∈ K.U i →
        ContDiffAt ℝ ∞ (coord x (g i)) z := by
  let φ : (j : Fin A.n) → ContDiffBump (A.z j) := fun j =>
    ⟨A.r j, 3 * A.r j / 2, A.hr j, by linarith [A.hr j]⟩
  have tφ : ∀ j, tsupport (φ j) ⊆ closedBall (A.z j) (2 * A.r j) := fun j => by
    rw [(φ j).tsupport_eq]
    exact closedBall_subset_closedBall (show 3 * A.r j / 2 ≤ 2 * A.r j by linarith [A.hr j])
  set β : Fin A.n → M → ℝ := fun j => ext (A.x j) (φ j) with hβ
  have βs : ∀ j, Smooth (β j) := fun j =>
    smooth_ext (A.x j) (φ j).contDiff (φ j).hasCompactSupport ((tφ j).trans (A.hsub j))
  have β0 : ∀ j y, 0 ≤ β j y := fun j y =>
    Set.indicator_nonneg (fun _ _ => (φ j).nonneg) y
  set S : M → ℝ := fun y => ∑ j, β j y with hS
  have S1 : ∀ y, 1 ≤ S y := by
    intro y
    obtain ⟨j, hj⟩ := A.exists_mem_D y
    have e : β j y = 1 := by
      show (chartAt ℂ (A.x j)).source.indicator (fun q => φ j (chartAt ℂ (A.x j) q)) y = 1
      rw [indicator_of_mem hj.1]
      exact (φ j).one_of_mem_closedBall (ball_subset_closedBall hj.2)
    calc (1:ℝ) = β j y := e.symm
      _ ≤ S y := Finset.single_le_sum (fun k _ => β0 k y) (Finset.mem_univ j)
  have S0 : ∀ y, S y ≠ 0 := fun y => (lt_of_lt_of_le one_pos (S1 y)).ne'
  set g : K.ι → M → ℝ := fun i y =>
    ∑ j, β j y / S y * K.b i (K.ix (A.x j)) y with hg
  -- the points where `β j` does not vanish lie in the chosen member of the cover
  set L : Fin A.n → Set M := fun j => (chartAt ℂ (A.x j)).symm '' tsupport (φ j) with hL
  have LU : ∀ j, L j ⊆ K.U (K.ix (A.x j)) := by
    rintro j _ ⟨z, hz, rfl⟩
    exact hA j z (tφ j hz)
  have β_out : ∀ j y, y ∉ L j → β j y = 0 := fun j y hy => ext_eq_zero hy
  refine ⟨g, ?_, ?_⟩
  · intro i k y hy
    have term : ∀ j, β j y / S y * K.b i (K.ix (A.x j)) y -
        β j y / S y * K.b k (K.ix (A.x j)) y = β j y / S y * K.b i k y := by
      intro j
      by_cases h : y ∈ L j
      · have := K.add_b hy.1 hy.2 (LU j h)
        rw [← mul_sub, ← this, add_sub_cancel_right]
      · rw [β_out j y h]
        simp
    show (∑ j, β j y / S y * K.b i (K.ix (A.x j)) y) -
      (∑ j, β j y / S y * K.b k (K.ix (A.x j)) y) = K.b i k y
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => term j, ← Finset.sum_mul,
      ← Finset.sum_div]
    show S y / S y * K.b i k y = K.b i k y
    rw [div_self (S0 y), one_mul]
  · intro i x z hz hy
    have hβz : ∀ j, ContDiffAt ℝ ∞ (coord x (β j)) z := fun j =>
      (βs j x).contDiffAt ((chartAt ℂ x).open_target.mem_nhds hz)
    have hSz : ContDiffAt ℝ ∞ (coord x S) z :=
      ContDiffAt.sum fun j _ => hβz j
    have e : coord x (g i) = fun w =>
        ∑ j, coord x (β j) w / coord x S w * coord x (K.b i (K.ix (A.x j))) w := rfl
    rw [e]
    refine ContDiffAt.sum fun j _ => ?_
    have hρ : ContDiffAt ℝ ∞ (fun w => coord x (β j) w / coord x S w) z :=
      (hβz j).div hSz (S0 _)
    have hcont := (chartAt ℂ x).continuousAt_symm hz
    by_cases h : (chartAt ℂ x).symm z ∈ L j
    · have hmem : (chartAt ℂ x).symm z ∈ K.U i ∩ K.U (K.ix (A.x j)) := ⟨hy, LU j h⟩
      have ev : coord x (K.b i (K.ix (A.x j))) =ᶠ[𝓝 z]
          fun _ => K.b i (K.ix (A.x j)) ((chartAt ℂ x).symm z) :=
        hcont.eventually (K.lc _ _ _ hmem)
      exact hρ.mul (contDiffAt_const.congr_of_eventuallyEq ev)
    · have hcl : IsClosed (L j) :=
        (isCompact_symm_image (A.x j) (φ j).hasCompactSupport
          ((tφ j).trans (A.hsub j))).isClosed
      have ev : (fun w => coord x (β j) w / coord x S w * coord x (K.b i (K.ix (A.x j))) w)
          =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        filter_upwards [hcont.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds h)] with w hw
        have : coord x (β j) w = 0 := β_out j _ hw
        rw [this, zero_div, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq ev

end ImplicitAtlas.Full.DM.Impl.HodgeRep
end

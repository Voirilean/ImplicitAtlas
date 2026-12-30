import ImplicitAtlas.Impl.Full.HF.CapGroupComparison.SphereParam
import ImplicitAtlas.Impl.Full.HF.CapGroupComparison.PathInvariance

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

/-!
# Isomorphism `capChangeGroup X ≃+ sphereGroup D x` for path-connected spaces

Establishes `exists_capGroupEquiv` (target `HF_CAP_GROUP_COMPARISON`): for any path-connected
topological space `X`, `D : DiskChain`, and `x : X`, there is an additive group isomorphism
`e : capChangeGroup X ≃+ sphereGroup D x` compatible with `gluedClass` and `triangleCap` differences.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart

namespace ImplicitAtlas.Full.HF.CapGroup

instance (priority := high) {Y : Type} : AddCommGroup (AN.FloerCap.Chains Y) :=
  FreeAbelianGroup.addCommGroup _

instance (priority := high) {Y : Type} : AddGroup (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddGroup

instance (priority := high) {Y : Type} : AddMonoid (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddMonoid

instance (priority := high) {Y : Type} : AddZeroClass (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddZeroClass

instance (priority := high) {Y : Type} : Add (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAdd

instance (priority := high) {Y : Type} : Sub (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toSub

instance (priority := high) {Y : Type} : Neg (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toNeg

instance (priority := high) {Y : Type} : AddCommMagma (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddCommMagma

variable {X : Type} [TopologicalSpace X]

theorem h2ToFloer_mem_capChangeGroup (D : DiskChain) (T : TriangleChart) (x : X)
    (a : sphereGroup D x) :
    h2ToFloer a.val ∈ capChangeGroup X := by
  have hmem : a.val ∈ spherical D x := by
    rw [← sphereGroup_eq_spherical D x]
    exact a.property
  obtain ⟨s, u, _, hu⟩ := hmem
  rw [← hu, h2ToFloer_gluedClass D T (constantCap x) u]
  let f : AN.RiemannSphere → X := fun z =>
    match z with
    | OnePoint.infty => x
    | OnePoint.some w => u.val (T.param (sphereParamInv w))
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    cases z with
    | none =>
      rw [ContinuousAt, Filter.tendsto_def]
      intro U hU
      have hU_open : ∃ V, V ⊆ U ∧ IsOpen V ∧ x ∈ V := mem_nhds_iff.mp hU
      obtain ⟨V, hVU, hVo, hxV⟩ := hU_open
      let K : Set (AN.FloerSimplex 2) := (fun p => u.val (T.param p)) ⁻¹' Vᶜ
      have hK_closed : IsClosed K :=
        hVo.isClosed_compl.preimage (u.val.continuous.comp T.param.continuous)
      have hK_compact : IsCompact K := by
        have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hS_closed : IsClosed
            {x : Fin 2 → ℝ | (∀ i j, i ≤ j → x i ≤ x j) ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
          simp only [Set.setOf_and, Set.setOf_forall]
          refine IsClosed.inter ?_ ?_
          · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
              isClosed_le (continuous_apply (π := fun _ : Fin 2 => ℝ) i)
                (continuous_apply (π := fun _ : Fin 2 => ℝ) j)
          · exact isClosed_iInter fun i =>
              (isClosed_le continuous_const (continuous_apply (π := fun _ : Fin 2 => ℝ) i)).inter
                (isClosed_le (continuous_apply (π := fun _ : Fin 2 => ℝ) i) continuous_const)
        haveI : CompactSpace (AN.FloerSimplex 2) :=
          isCompact_iff_compactSpace.mp
            (hbox.of_isClosed_subset hS_closed fun x hx i _ => hx.2 i)
        exact hK_closed.isCompact
      have hK_lt : ∀ p ∈ K, simplexGauge p < 1 := by
        intro p hp
        refine lt_of_le_of_ne (simplexGauge_le_one p) fun hp1 => hp ?_
        have hbd : p.val 0 = 0 ∨ p.val 1 = 1 ∨ p.val 0 = p.val 1 :=
          (simplexGauge_eq_one_iff p).mp hp1
        have hmem_bd : T.param p ∈ Set.range boundaryPoint := by
          rcases hbd with h0 | h1 | h01
          · exact ⟨_, (T.first p h0).symm⟩
          · exact ⟨_, (T.second p h1).symm⟩
          · exact ⟨_, (T.third p h01).symm⟩
        rcases hmem_bd with ⟨w, hw⟩
        change u.val (T.param p) ∈ V
        rw [← hw, u.property w]
        exact hxV
      have hbound : ∃ l₀ : ℝ, l₀ < 1 ∧ ∀ p ∈ K, simplexGauge p ≤ l₀ := by
        by_cases hKne : K.Nonempty
        · obtain ⟨p₀, hp₀K, hp₀max⟩ :=
            hK_compact.exists_isMaxOn hKne continuous_simplexGauge.continuousOn
          exact ⟨simplexGauge p₀, hK_lt p₀ hp₀K, fun p hp => hp₀max hp⟩
        · exact ⟨0, by norm_num, fun p hp => absurd ⟨p, hp⟩ hKne⟩
      obtain ⟨l₀, hl₀, hKl₀⟩ := hbound
      let R : ℝ := max 0 ((4 / 3 : ℝ) * (max 0 l₀ / (1 - max 0 l₀)) + 1)
      have hKball : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
      change f ⁻¹' U ∈ 𝓝 OnePoint.infty
      rw [OnePoint.nhds_infty_eq, coclosedCompact_complex_eq_cocompact, Filter.mem_sup,
        Filter.mem_map, Filter.mem_pure, Filter.mem_cocompact]
      refine ⟨⟨Metric.closedBall (0 : ℂ) R, hKball, fun w hw => ?_⟩, hVU hxV⟩
      apply hVU
      by_contra hnotV
      have hmemK : sphereParamInv w ∈ K := hnotV
      have hle : simplexGauge (sphereParamInv w) ≤ max 0 l₀ :=
        (hKl₀ _ hmemK).trans (le_max_right 0 l₀)
      rw [simplexGauge_sphereParamInv] at hle
      have hm_nn : 0 ≤ triGauge w.im w.re := triGauge_nonneg w.im w.re
      have hden : 0 < 1 + triGauge w.im w.re := by linarith only [hm_nn]
      have hl0' : max 0 l₀ < 1 := max_lt one_pos hl₀
      have h1l0 : 0 < 1 - max 0 l₀ := by linarith only [hl0']
      have hm_le : triGauge w.im w.re ≤ max 0 l₀ / (1 - max 0 l₀) := by
        rw [div_le_iff₀ hden] at hle
        rw [le_div_iff₀ h1l0]
        nlinarith only [hle, hm_nn, hl0']
      have hwnorm : ‖w‖ ≤ R := by
        have h1 := norm_le_triGauge w
        have h2 : (4 / 3 : ℝ) * triGauge w.im w.re ≤ (4 / 3 : ℝ) * (max 0 l₀ / (1 - max 0 l₀)) :=
          mul_le_mul_of_nonneg_left hm_le (by norm_num)
        have h3 : (4 / 3 : ℝ) * (max 0 l₀ / (1 - max 0 l₀)) + 1 ≤ R := le_max_right _ _
        linarith only [h1, h2, h3]
      exact hw (by rwa [Metric.mem_closedBall, dist_zero_right])
    | some w =>
      have hcomp : Continuous (fun w' : ℂ => f (OnePoint.some w')) :=
        u.val.continuous.comp (T.param.continuous.comp continuous_sphereParamInv)
      have hlim : Tendsto (fun w' : ℂ => f (OnePoint.some w')) (𝓝 w) (𝓝 (f (OnePoint.some w))) :=
        hcomp.continuousAt
      change Tendsto f (𝓝 (OnePoint.some w)) (𝓝 (f (OnePoint.some w)))
      rw [OnePoint.nhds_coe_eq]
      exact hlim
  have hchain_eq : (triangleCap T u).chain - (triangleCap T (constantCap x)).chain =
      AN.sphereChain f := by
    unfold AN.sphereChain AN.FloerCap.chain
    congr 1
    · congr 1
      funext p
      by_cases hpl : simplexGauge p < 1
      · change u.val (T.param p) = f (AN.sphereParam p)
        have hsp : AN.sphereParam p = OnePoint.some
            (((p.val 1 - 2 / 3 : ℝ) + (p.val 0 - 1 / 3 : ℝ) * Complex.I) /
              ((1 - simplexGauge p : ℝ) : ℂ)) := if_pos hpl
        rw [hsp]
        change u.val (T.param p) = u.val (T.param (sphereParamInv _))
        rw [sphereParamInv_sphereParam hpl]
      · have hp1 : simplexGauge p = 1 := le_antisymm (simplexGauge_le_one p) (not_lt.mp hpl)
        change u.val (T.param p) = f (AN.sphereParam p)
        rw [sphereParam_bdry hp1]
        change u.val (T.param p) = x
        have hbd : p.val 0 = 0 ∨ p.val 1 = 1 ∨ p.val 0 = p.val 1 :=
          (simplexGauge_eq_one_iff p).mp hp1
        rcases hbd with h0 | h1 | h01
        · rw [T.first p h0]; exact u.property _
        · rw [T.second p h1]; exact u.property _
        · rw [T.third p h01]; exact u.property _
  rw [← QuotientAddGroup.mk_sub, hchain_eq]
  exact AddSubgroup.subset_closure ⟨f, hf_cont, rfl⟩

private lemma simplexGauge_symm_boundaryPoint (T : TriangleChart) (w : LoopCircle) :
    simplexGauge (T.param.symm (boundaryPoint w)) = 1 := by
  have hex : ∃ p : AN.FloerSimplex 2, simplexGauge p = 1 ∧ T.param p = boundaryPoint w := by
    let t_circ : AN.FloerTime := turn.symm w
    let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t_circ).val
    have hr0 : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) 0 t_circ).2.1
    have hr1 : r < 1 := by
      have h := (AddCircle.equivIco (1 : ℝ) 0 t_circ).2.2
      simpa only [zero_add] using h
    have hturn : turn (r : AN.FloerTime) = w := by
      have hq : (r : AN.FloerTime) = t_circ :=
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply t_circ
      rw [hq]
      exact turn.apply_symm_apply w
    by_cases h13 : r ≤ 1 / 3
    · let p : AN.FloerSimplex 2 := ⟨![0, 3 * r], by
        constructor
        · intro i j hij
          fin_cases i
          · fin_cases j
            · exact le_rfl
            · change (0 : ℝ) ≤ 3 * r; linarith only [hr0]
          · fin_cases j
            · exact absurd hij (by decide)
            · exact le_rfl
        · intro i
          fin_cases i
          · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; exact ⟨le_rfl, by norm_num⟩
          · change (0 : ℝ) ≤ 3 * r ∧ 3 * r ≤ 1
            exact ⟨by linarith only [hr0], by linarith only [h13]⟩⟩
      refine ⟨p, (simplexGauge_eq_one_iff p).mpr (Or.inl rfl), ?_⟩
      rw [T.first p rfl]
      change boundaryPoint (turn (((3 * r / 3 : ℝ)) : AN.FloerTime)) = boundaryPoint w
      rw [show (3 * r / 3 : ℝ) = r by ring, hturn]
    · by_cases h23 : r ≤ 2 / 3
      · let p : AN.FloerSimplex 2 := ⟨![3 * r - 1, 1], by
          constructor
          · intro i j hij
            fin_cases i
            · fin_cases j
              · exact le_rfl
              · change 3 * r - 1 ≤ 1; linarith only [h23]
            · fin_cases j
              · exact absurd hij (by decide)
              · exact le_rfl
          · intro i
            fin_cases i
            · change (0 : ℝ) ≤ 3 * r - 1 ∧ 3 * r - 1 ≤ 1
              exact ⟨by linarith only [h13], by linarith only [h23]⟩
            · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; exact ⟨by norm_num, le_rfl⟩⟩
        refine ⟨p, (simplexGauge_eq_one_iff p).mpr (Or.inr (Or.inl rfl)), ?_⟩
        rw [T.second p rfl]
        change boundaryPoint (turn ((((1 + (3 * r - 1)) / 3 : ℝ)) : AN.FloerTime)) = boundaryPoint w
        rw [show ((1 + (3 * r - 1)) / 3 : ℝ) = r by ring, hturn]
      · let p : AN.FloerSimplex 2 := ⟨![3 * (1 - r), 3 * (1 - r)], by
          constructor
          · intro i j hij
            fin_cases i
            · fin_cases j <;> exact le_rfl
            · fin_cases j
              · exact absurd hij (by decide)
              · exact le_rfl
          · intro i
            fin_cases i
            · change (0 : ℝ) ≤ 3 * (1 - r) ∧ 3 * (1 - r) ≤ 1
              exact ⟨by linarith only [hr1], by linarith only [h23]⟩
            · change (0 : ℝ) ≤ 3 * (1 - r) ∧ 3 * (1 - r) ≤ 1
              exact ⟨by linarith only [hr1], by linarith only [h23]⟩⟩
        refine ⟨p, (simplexGauge_eq_one_iff p).mpr (Or.inr (Or.inr rfl)), ?_⟩
        rw [T.third p rfl]
        change boundaryPoint (turn (((1 - 3 * (1 - r) / 3 : ℝ)) : AN.FloerTime)) = boundaryPoint w
        rw [show (1 - 3 * (1 - r) / 3 : ℝ) = r by ring, hturn]
  obtain ⟨p, hp1, hpT⟩ := hex
  rw [← hpT, Homeomorph.symm_apply_apply]
  exact hp1

theorem capChangeGroup_le_range_h2ToFloer [PathConnectedSpace X]
    (D : DiskChain) (T : TriangleChart) (x : X) (b : capChangeGroup X) :
    ∃ a : sphereGroup D x, h2ToFloer a.val = b.val := by
  have hle : capChangeGroup X ≤ (sphereGroup D x).map h2ToFloer := by
    unfold capChangeGroup
    rw [AddSubgroup.closure_le]
    rintro c ⟨f, hf, rfl⟩
    let u_f : BasedDisk (f OnePoint.infty) :=
      ⟨⟨fun z => f (AN.sphereParam (T.param.symm z)),
          hf.comp (continuous_sphereParam.comp T.param.symm.continuous)⟩,
        fun w => by
          change f (AN.sphereParam (T.param.symm (boundaryPoint w))) = f OnePoint.infty
          rw [sphereParam_bdry (simplexGauge_symm_boundaryPoint T w)]⟩
    obtain ⟨u', hu'⟩ := gluedClass_based_path_invariant D
      (PathConnectedSpace.joined x (f OnePoint.infty)) u_f
    refine ⟨gluedClass D u' (constantCap x), ?_, ?_⟩
    · change gluedClass D u' (constantCap x) ∈ (sphereGroup D x : Set (GW.H₂ X))
      rw [sphereGroup_eq_spherical D x]
      exact ⟨Quot.mk _ u', u', rfl, rfl⟩
    · rw [hu', h2ToFloer_gluedClass D T (constantCap (f OnePoint.infty)) u_f,
        ← QuotientAddGroup.mk_sub]
      congr 1
      unfold AN.sphereChain AN.FloerCap.chain
      congr 1
      · congr 1
        funext p
        change f (AN.sphereParam (T.param.symm (T.param p))) = f (AN.sphereParam p)
        rw [Homeomorph.symm_apply_apply]
  obtain ⟨a, ha, hab⟩ := hle b.property
  exact ⟨⟨a, ha⟩, hab⟩

def capGroupEquiv [PathConnectedSpace X] (D : DiskChain) (T : TriangleChart) (x : X) :
    capChangeGroup X ≃+ sphereGroup D x :=
  (AddEquiv.ofBijective
    ({ toFun := fun a : sphereGroup D x => ⟨h2ToFloer a.val, h2ToFloer_mem_capChangeGroup D T x a⟩
       map_zero' := Subtype.ext (map_zero h2ToFloer)
       map_add' := fun a₁ a₂ => Subtype.ext (map_add h2ToFloer a₁.val a₂.val) } :
      sphereGroup D x →+ capChangeGroup X)
    ⟨fun a₁ a₂ h => Subtype.ext (h2ToFloer_injective (congrArg Subtype.val h)),
     fun b => by
       obtain ⟨a, ha⟩ := capChangeGroup_le_range_h2ToFloer D T x b
       exact ⟨a, Subtype.ext ha⟩⟩).symm

theorem h2ToFloer_capGroupEquiv [PathConnectedSpace X] (D : DiskChain) (T : TriangleChart)
    (x : X) (a : capChangeGroup X) :
    h2ToFloer (capGroupEquiv D T x a).val = a.val := by
  have h := (capGroupEquiv D T x).symm.apply_symm_apply a
  exact congrArg Subtype.val h

theorem exists_capGroupEquiv :
    ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (D : DiskChain) (x : X),
      ∃ e : capChangeGroup X ≃+ sphereGroup D x,
        ∀ (γ : LoopCircle → X) (u v : Cap γ) (T : TriangleChart) (a : capChangeGroup X),
          gluedClass D v u = (e a).val ↔
            (QuotientAddGroup.mk (triangleCap T v).chain -
                QuotientAddGroup.mk (triangleCap T u).chain :
              AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = a.val := by
  intro X _ _ D x
  let T₀ : TriangleChart := Classical.choice (triangleStatement_proved X).1
  refine ⟨capGroupEquiv D T₀ x, fun γ u v T a => ?_⟩
  constructor
  · intro h
    rw [← h2ToFloer_gluedClass D T u v, h, h2ToFloer_capGroupEquiv]
  · intro h
    apply h2ToFloer_injective
    rw [h2ToFloer_gluedClass D T u v, h2ToFloer_capGroupEquiv]
    exact h

end ImplicitAtlas.Full.HF.CapGroup
end

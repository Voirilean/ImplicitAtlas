import ImplicitAtlas.Specs.Full.GW.SmoothOrientReadouts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition.Rigidity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Main

/-! Smooth-domain chart transitions via finite observations (Pardon §B.13). -/

open Set Filter Topology
open ImplicitAtlas.Full.GW.SmoothOrient

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition

def FiniteTransition : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T U : E → E) (x y : E),
    T x = y → U y = x →
    (∀ᶠ v in 𝓝 x, ContinuousAt T v ∧ U (T v) = v) →
    (∀ᶠ w in 𝓝 y, ContinuousAt U w ∧ T (U w) = w) →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → E → E) (G : κ → E → E),
      (∀ i, F i x = 0 ∧ DifferentiableAt ℝ (F i) x) →
      (∀ j, G j y = 0 ∧ DifferentiableAt ℝ (G j) y) →
      (∀ᶠ v in 𝓝 x, v - x ∈ range (fun i => F i v)) →
      (∀ᶠ w in 𝓝 y, w - y ∈ range (fun j => G j w)) →
      (∀ᶠ v in 𝓝 x, range (fun i => F i v) = range (fun j => G j (T v))) →
      ∃ L : E →L[ℝ] E, HasFDerivAt T L x ∧ LinearMap.det L.toLinearMap ≠ 0

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition

/-! Directional blow-up of continuous finite selections. -/
noncomputable section
open Set Filter Topology Asymptotics

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ray (x : E) (p : ℝ × E) : E := x + p.1 • p.2
def scaled (f : E → E) (x : E) (p : ℝ × E) : E := p.1⁻¹ • (f (ray x p) - f x)
def cone (E : Type) : Set (ℝ × E) := Ioi 0 ×ˢ univ
def ScaleLimit (f : E → E) (x : E) (L : E → E) : Prop :=
  ∀ v, Tendsto (scaled f x) (𝓝[cone E] (0, v)) (𝓝 (L v))

local instance ray_neBot (v : E) : NeBot (𝓝[cone E] (0, v)) := by
  rw [cone, nhdsWithin_prod_eq, nhdsWithin_univ]
  infer_instance

theorem ray_tendsto (x v : E) : Tendsto (ray x) (𝓝[cone E] (0, v)) (𝓝 x) := by
  have h : Continuous (ray x) := continuous_const.add (continuous_fst.smul continuous_snd)
  simpa [ray] using (h.continuousAt (x := ((0 : ℝ), v))).continuousWithinAt (s := cone E) |>.tendsto

theorem scale_of_deriv {f : E → E} {x : E} {A : E →L[ℝ] E} (h : HasFDerivAt f A x) :
    ScaleLimit f x A := by
  intro v
  let l := 𝓝[cone E] (0, v)
  have hv : Tendsto (fun p : ℝ × E => p.2) l (𝓝 v) :=
    continuous_snd.continuousAt.continuousWithinAt
  have hr : Tendsto (fun p : ℝ × E => p.1 • p.2) l (𝓝 0) := by
    simpa using ((continuous_fst.smul (continuous_snd : Continuous (@Prod.snd ℝ E))).continuousAt
      (x := ((0 : ℝ), v))).continuousWithinAt (s := cone E) |>.tendsto
  have ho : (fun p : ℝ × E => f (ray x p) - f x - A (p.1 • p.2)) =o[l] fun p => p.1 := by
    have hb : (fun p : ℝ × E => p.1 • p.2) =O[l] fun p => p.1 := by
      apply IsBigO.of_bound (‖v‖ + 1)
      filter_upwards [hv.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖))] with p hp
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt hp) (norm_nonneg _)
    exact ((hasFDerivAt_iff_isLittleO_nhds_zero.mp h).comp_tendsto hr).trans_isBigO hb
  have hsum := ho.tendsto_inv_smul_nhds_zero.add (A.continuous.continuousAt.tendsto.comp hv)
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have ht : 0 < p.1 := hp.1
  simp only [Function.comp_apply, scaled, map_smul, smul_sub, inv_smul_smul₀ ht.ne', sub_add_cancel]

private theorem choose_frequent {α ι : Type} [Finite ι] {l : Filter α} [l.NeBot]
    {p : α → ι → Prop} (h : ∀ᶠ x in l, ∃ i, p x i) :
    ∃ i, ∃ᶠ x in l, p x i := by
  by_contra! hn
  have ht : ∀ᶠ x in l, ∀ i, ¬ p x i := eventually_all.mpr (fun i => not_frequently.mp (hn i))
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := (h.and ht).exists
  exact hx i hi

/-- If the image is locally connected at a punctured approach and lies
in a finite union of converging branches, then it has a single limit. -/
theorem finite_limit {ι : Type} [Finite ι] {v : E} {f : ℝ × E → E}
    {F : ι → ℝ × E → E} {a : ι → E}
    (hc : ∀ᶠ p in 𝓝[cone E] (0, v), ContinuousAt f p)
    (he : ∀ᶠ p in 𝓝[cone E] (0, v), ∃ i, f p = F i p)
    (ht : ∀ i, Tendsto (F i) (𝓝[cone E] (0, v)) (𝓝 (a i))) :
    ∃ y, Tendsto f (𝓝[cone E] (0, v)) (𝓝 y) := by
  classical
  obtain ⟨i, hi⟩ := choose_frequent he
  refine ⟨a i, tendsto_iff_forall_eventually_mem.mpr ?_⟩
  intro U hU
  obtain ⟨W, hW, hw, hiw⟩ := mem_nhds_iff.mp hU
  have hclosed : IsClosed (range a \ {a i}) :=
    (show (range a \ {a i}).Finite from (Set.finite_range a).diff).isClosed
  obtain ⟨P, Q, hp, hq, hP, hQ, hd⟩ := normal_separation
    (isClosed_singleton (x := a i)) hclosed (by simp [Set.disjoint_left])
  let D := P ∩ W
  have hD : IsOpen D := hp.inter hw
  have hiD : a i ∈ D := ⟨hP rfl, hiw⟩
  have hcases : ∀ᶠ p in 𝓝[cone E] (0, v), f p ∈ D ∪ Q := by
    have he' : ∀ᶠ p in 𝓝[cone E] (0, v), ∀ j, F j p ∈ D ∪ Q := by
      apply eventually_all.mpr
      intro j
      apply (ht j).eventually ((hD.union hq).eventually_mem ?_)
      by_cases haj : a j = a i
      · exact Or.inl (haj ▸ hiD)
      · exact Or.inr (hQ ⟨⟨j, rfl⟩, haj⟩)
    filter_upwards [he, he'] with p hp hh
    obtain ⟨j, rfl'⟩ := hp
    rw [rfl']
    exact hh j
  obtain ⟨r, hr, hh⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp (hc.and hcases)
  let S := Metric.ball ((0 : ℝ), v) r ∩ cone E
  have hS : S ∈ 𝓝[cone E] (0,v) := inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have hs : IsPreconnected S :=
    ((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).prod (convex_univ : Convex ℝ (univ : Set E)))).isPreconnected
  have him : IsPreconnected (f '' S) := hs.image f fun p h => (hh h).1.continuousWithinAt
  have hhit : (f '' S ∩ D).Nonempty := by
    obtain ⟨p, heq, hps, hfd⟩ := (hi.and_eventually
      ((eventually_mem_set.mpr hS).and ((ht i).eventually (hD.eventually_mem hiD)))).exists
    exact ⟨f p, ⟨p,hps,rfl⟩, heq.symm ▸ hfd⟩
  have hsub : f '' S ⊆ D := him.subset_left_of_subset_union hD hq
    (hd.mono_left inter_subset_left) (by rintro _ ⟨p, h, rfl⟩; exact (hh h).2) hhit
  filter_upwards [hS] with p hp
  exact hW (hsub ⟨p, hp, rfl⟩).2


variable {x : E} {T U L M : E → E}

/-- The joint limit is continuous in the direction. -/
theorem ScaleLimit.continuous (h : ScaleLimit T x L) : Continuous L := by
  refine continuous_iff_continuousAt.mpr fun v => Metric.continuousAt_iff.mpr ?_
  intro ε hε
  have hnear := Metric.tendsto_nhds.mp (h v) (ε/2) (half_pos hε)
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨r, hr, fun w hw => ?_⟩
  have hb : ((0 : ℝ), w) ∈ Metric.ball ((0 : ℝ), v) r := by
    simpa [Metric.mem_ball, Prod.dist_eq, hr] using hw
  obtain ⟨p, hp, hc, hl⟩ := (((Metric.isOpen_ball.eventually_mem hb).filter_mono
    (nhdsWithin_le_nhds (s := cone E))).and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (Metric.tendsto_nhds.mp (h w) (ε/2) (half_pos hε)))).exists
  have hpp := hh p hp hc
  exact (dist_triangle (L w) (scaled T x p) (L v)).trans_lt (by rw [dist_comm (L w)]; linarith)

theorem ScaleLimit.reparam (h : ScaleLimit T x L) (v : E) :
    Tendsto (fun p : ℝ × E => (p.1, scaled T x p))
      (𝓝[cone E] (0,v)) (𝓝[cone E] (0,L v)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact ((continuous_fst.continuousAt (x := ((0 : ℝ),v))).continuousWithinAt
      (s := cone E) |>.tendsto).prod_mk_nhds (h v)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact ⟨hp.1, mem_univ _⟩

theorem ScaleLimit.comp (h : ScaleLimit T x L) (h' : ScaleLimit U (T x) M) :
    ScaleLimit (U ∘ T) x (M ∘ L) := by
  intro v
  apply ((h' (L v)).comp (h.reparam v)).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have ht : 0 < p.1 := hp.1
  simp only [Function.comp_apply, scaled, ray, smul_inv_smul₀ ht.ne', add_sub_cancel]

theorem ScaleLimit.congr (h : ScaleLimit T x L) (he : T =ᶠ[𝓝 x] U) : ScaleLimit U x L := by
  intro v
  apply (h v).congr'
  filter_upwards [(ray_tendsto x v).eventually he] with p hp
  simp only [scaled, he.eq_of_nhds, hp]

theorem ScaleLimit.inverse (h : ScaleLimit T x L) (h' : ScaleLimit U (T x) M)
    (hi : ∀ᶠ v in 𝓝 x, U (T v) = v) : Function.LeftInverse M L := by
  have hid : ScaleLimit (id : E → E) x (M ∘ L) := (h.comp h').congr hi
  exact fun v => tendsto_nhds_unique (hid v) (scale_of_deriv (hasFDerivAt_id (𝕜 := ℝ) x) v)

theorem ScaleLimit.at_zero (h : ScaleLimit T x L) : L 0 = 0 := by
  have hl : Tendsto (fun t : ℝ => (t, (0 : E))) (𝓝[>] 0) (𝓝[cone E] (0,0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) tendsto_id).prod_mk_nhds
      tendsto_const_nhds, by filter_upwards [self_mem_nhdsWithin] with t ht; exact ⟨ht, mem_univ _⟩⟩
  exact tendsto_nhds_unique ((h 0).comp hl) (by simp [Function.comp_def, scaled, ray])

theorem ScaleLimit.hasFDerivAt [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (h : ScaleLimit T x A) : HasFDerivAt T A x := by
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  let S := {p : ℝ × E | p ∈ cone E → dist (scaled T x p) (A p.2) < ε}
  have hs : ({0} : Set ℝ) ×ˢ (Metric.closedBall (0 : E) 1) ⊆ interior S := by
    rintro ⟨t,v⟩ ⟨ht,_⟩
    obtain rfl := (show t = 0 from ht)
    have hv : Tendsto (fun p : ℝ × E => A p.2) (𝓝[cone E] (0,v)) (𝓝 (A v)) :=
      A.continuous.continuousAt.tendsto.comp continuous_snd.continuousAt.continuousWithinAt
    have hh := ((h v).dist hv).eventually (gt_mem_nhds (show dist (A v) (A v) < ε by simpa))
    exact mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp hh)
  obtain ⟨s,u,ho,_,h0,hu,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior hs
  have hnorm : Tendsto (fun y => ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((show Tendsto (fun y : E => y) (𝓝 x) (𝓝 x) from tendsto_id).sub (tendsto_const_nhds (x := x))).norm
  filter_upwards [hnorm.eventually (ho.eventually_mem (h0 rfl))] with y hy
  by_cases he : y = x
  · simpa [he]
  let r := ‖y-x‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let v := r⁻¹ • (y-x)
  have hball : v ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact le_of_eq (inv_mul_cancel₀ hr.ne')
  have hineq : dist (scaled T x (r,v)) (A v) < ε :=
    (show (r,v) ∈ S from interior_subset (hsub ⟨hy, hu hball⟩)) ⟨hr, mem_univ _⟩
  have hray : ray x (r,v) = y := by
    change x + r • r⁻¹ • (y-x) = _
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  rw [dist_eq_norm, scaled, hray] at hineq
  change ‖r⁻¹ • (T y - T x) - A (r⁻¹ • (y-x))‖ < ε at hineq
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hineq
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact hineq

variable {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → E → E} {G : κ → E → E}

omit [Fintype ι] in
theorem scaled_selection
    (hF : ∀ i, F i x = 0 ∧ DifferentiableAt ℝ (F i) x)
    (he : ∀ᶠ z in 𝓝 x, T z - T x ∈ range (fun i => F i z)) (v : E) :
    ∀ᶠ p in 𝓝[cone E] (0,v), ∃ i, scaled T x p = scaled (F i) x p := by
  filter_upwards [(ray_tendsto x v).eventually he] with p hp
  obtain ⟨i,hi⟩ := hp
  exact ⟨i, by simp only [scaled, (hF i).1, sub_zero, hi]⟩

theorem selection_limit
    (hF : ∀ i, F i x = 0 ∧ DifferentiableAt ℝ (F i) x)
    (he : ∀ᶠ z in 𝓝 x, T z - T x ∈ range (fun i => F i z))
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt T z) :
    ∃ L, ScaleLimit T x L := by
  unfold ScaleLimit
  have hlim : ∀ v : E, ∃ y, Tendsto (scaled T x) (𝓝[cone E] (0, v)) (𝓝 y) := by
    intro v
    refine finite_limit ?_ (scaled_selection hF he v)
      (fun i => scale_of_deriv (hF i).2.hasFDerivAt v)
    filter_upwards [(ray_tendsto x v).eventually hc, self_mem_nhdsWithin] with p hp hs
    have ht : 0 < p.1 := hs.1
    have hr : Continuous (ray x) := continuous_const.add (continuous_fst.smul continuous_snd)
    exact (continuous_fst.continuousAt.inv₀ ht.ne').smul
      ((hp.comp hr.continuousAt).sub continuousAt_const)
  choose L hL using hlim
  exact ⟨L,hL⟩

theorem separation
    (hF : ∀ i, F i x = 0 ∧ DifferentiableAt ℝ (F i) x)
    (he : ∀ᶠ z in 𝓝 x, z - x ∈ range (fun i => F i z)) :
    Function.Injective (ContinuousLinearMap.pi (fun i => fderiv ℝ (F i) x)) := by
  intro v w hvw
  obtain ⟨i, hi⟩ := choose_frequent (scaled_selection (T := id) hF he (v - w))
  have hh : v - w = fderiv ℝ (F i) x (v-w) :=
    tendsto_nhds_unique_of_frequently_eq (scale_of_deriv (hasFDerivAt_id (𝕜 := ℝ) x) (v-w))
      (scale_of_deriv (hF i).2.hasFDerivAt (v-w)) hi
  apply sub_eq_zero.mp
  exact hh.trans (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun hvw i))

theorem match_linear
    (hF : ∀ i, F i x = 0 ∧ DifferentiableAt ℝ (F i) x)
    (hG : ∀ j, G j (T x) = 0 ∧ DifferentiableAt ℝ (G j) (T x))
    (he : ∀ᶠ z in 𝓝 x, range (fun i => F i z) = range (fun j => G j (T z)))
    (hL : ScaleLimit T x L) (v : E) :
    range (fun i => fderiv ℝ (F i) x v) = range (fun j => fderiv ℝ (G j) (T x) (L v)) := by
  have hf (i : ι) := scale_of_deriv (hF i).2.hasFDerivAt v
  have hg (j : κ) := hL.comp (scale_of_deriv (hG j).2.hasFDerivAt) v
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    have h : ∀ᶠ p in 𝓝[cone E] (0,v), ∃ j, scaled (G j ∘ T) x p = scaled (F i) x p := by
      filter_upwards [(ray_tendsto x v).eventually he] with p hp
      obtain ⟨j,hj⟩ := (show F i (ray x p) ∈ range (fun j => G j (T (ray x p))) from hp ▸ ⟨i,rfl⟩)
      exact ⟨j, by simp only [scaled, Function.comp_apply, (hF i).1, (hG j).1, hj]⟩
    obtain ⟨j,hj⟩ := choose_frequent h
    exact ⟨j, tendsto_nhds_unique_of_frequently_eq (hg j) (hf i) hj⟩
  · rintro _ ⟨j,rfl⟩
    have h : ∀ᶠ p in 𝓝[cone E] (0,v), ∃ i, scaled (F i) x p = scaled (G j ∘ T) x p := by
      filter_upwards [(ray_tendsto x v).eventually he] with p hp
      obtain ⟨i,hi⟩ := (show G j (T (ray x p)) ∈ range (fun i => F i (ray x p)) from hp.symm ▸ ⟨j,rfl⟩)
      exact ⟨i, by simp only [scaled, Function.comp_apply, (hF i).1, (hG j).1, hi]⟩
    obtain ⟨i,hi⟩ := choose_frequent h
    exact ⟨i, tendsto_nhds_unique_of_frequently_eq (hf i) (hg j) hi⟩

theorem finiteTransition : FiniteTransition := by
  intro E _ _ _ T U x y hxy hyx ht hu ι κ _ _ F G hF hG hFI hGI he
  subst y
  obtain ⟨L,hL⟩ := selection_limit (T := T) hF
    (by filter_upwards [he, ht.self_of_nhds.1.eventually hGI] with v h1 h2; rwa [h1])
    (ht.mono fun _ h => h.1)
  have hu' : ContinuousAt U (T x) := hu.self_of_nhds.1
  have ht' : Tendsto U (𝓝 (T x)) (𝓝 x) := by simpa only [hyx] using hu'.tendsto
  obtain ⟨M,hM⟩ := selection_limit (T := U) hG
    (by
      filter_upwards [hu, ht'.eventually he, ht'.eventually hFI] with w h1 h2 h3
      rw [h1.2] at h2
      rwa [hyx, ← h2])
    (hu.mono fun _ h => h.1)
  have hi := hL.inverse hM (ht.mono fun _ h => h.2)
  have hj := hM.inverse (show ScaleLimit T (U (T x)) L by rwa [hyx]) (hu.mono fun _ h => h.2)
  let f : E ≃ E := ⟨L,M,hi,hj⟩
  obtain ⟨A,hA⟩ := rigid _ _ (separation hF hFI) (separation hG hGI) f
    hL.continuous hM.continuous hL.at_zero (match_linear hF hG he hL)
  refine ⟨A.toLinearMap.toContinuousLinearMap, ?_, ?_⟩
  · apply ScaleLimit.hasFDerivAt
    exact (show (A : E → E) = L from funext hA).symm ▸ hL
  · change LinearMap.det A.toLinearMap ≠ 0
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det A).ne_zero
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition

variable {Z : Type*} [TopologicalSpace Z] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem transition_nhds (e d : PartialHomeomorph Z E) (z : Z)
    (he : z ∈ e.source) (hd : z ∈ d.source) :
    ∀ᶠ v in 𝓝 (e z), ContinuousAt (d ∘ e.symm) v ∧
      (e ∘ d.symm) ((d ∘ e.symm) v) = v ∧ d.symm (d (e.symm v)) = e.symm v := by
  have h : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    simpa only [e.left_inv he] using (e.symm.continuousAt (e.map_source he)).tendsto
  filter_upwards [e.open_target.mem_nhds (e.map_source he), h.eventually (d.open_source.eventually_mem hd)]
    with v hv hw
  exact ⟨(d.continuousAt hw).comp (e.symm.continuousAt hv),
    by simp only [Function.comp_apply, d.left_inv hw, e.right_inv hv], d.left_inv hw⟩

omit [TopologicalSpace Z] [FiniteDimensional ℝ E] in
private theorem branches_union {S R : Z → Set E} {d : E → Z} {x : E}
    (h : Branches S d x) (g : Branches R d x) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → E → E),
      (∀ i, F i x = 0 ∧ DifferentiableAt ℝ (F i) x) ∧
      ∀ᶠ v in 𝓝 x, S (d v) ∪ R (d v) = range (fun i => F i v) := by
  obtain ⟨k,F,hF,hS⟩ := h
  obtain ⟨l,G,hG,hR⟩ := g
  refine ⟨Fin k ⊕ Fin l, inferInstance, Sum.elim F G, ?_, ?_⟩
  · rintro (i|j)
    · exact hF i
    · exact hG j
  · filter_upwards [hS, hR] with v hv hw
    rw [hv, hw]
    ext y
    constructor
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr j,rfl⟩
    · rintro ⟨i|j,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,rfl⟩

theorem transition_of_branches (h : FiniteTransition) (e d : PartialHomeomorph Z E) (z : Z)
    (he : z ∈ e.source) (hd : z ∈ d.source) (S R : Z → Set E)
    (hS : ∀ᶠ v in 𝓝 (e z), v - e z ∈ S (e.symm v))
    (hR : ∀ᶠ v in 𝓝 (d z), v - d z ∈ R (d.symm v))
    (hSe : Branches S e.symm (e z)) (hSd : Branches S d.symm (d z))
    (hRe : Branches R e.symm (e z)) (hRd : Branches R d.symm (d z)) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (fun v => d (e.symm v)) L (e z) ∧ LinearMap.det L.toLinearMap ≠ 0 := by
  obtain ⟨ι,hi,F,hF,hf⟩ := branches_union hSe hRe
  obtain ⟨κ,hj,G,hG,hg⟩ := branches_union hSd hRd
  have ht := transition_nhds e d z he hd
  have hu := transition_nhds d e z hd he
  have hxy : (d ∘ e.symm) (e z) = d z := congrArg d (e.left_inv he)
  have hyx : (e ∘ d.symm) (d z) = e z := congrArg e (d.left_inv hd)
  refine h (d ∘ e.symm) (e ∘ d.symm) _ _ hxy hyx
    (ht.mono fun _ a => ⟨a.1,a.2.1⟩) (hu.mono fun _ a => ⟨a.1,a.2.1⟩) F G hF hG ?_ ?_ ?_
  · filter_upwards [hf, hS] with v hv hs
    rw [← hv]
    exact Or.inl hs
  · filter_upwards [hg, hR] with v hv hr
    rw [← hv]
    exact Or.inr hr
  · have htd : Tendsto (d ∘ e.symm) (𝓝 (e z)) (𝓝 (d z)) := by
      simpa only [hxy] using ht.self_of_nhds.1.tendsto
    filter_upwards [hf, htd.eventually hg, ht] with v hv hw h'
    rw [← hv, ← hw, Function.comp_apply, h'.2.2]

theorem transition_of_readouts (h : FiniteTransition) (g : Readouts) : ChartTransition := by
  intro E X _ _ _ _ W atlas J β D genus n hD ha Idx _ data hc hi hg c hC τ hτ ht A
  dsimp only
  intro ho hl hm e d z he hd
  have hread := g W atlas J β D genus n hD ha Idx data hc hi hg c hC τ hτ ht A ho hl hm
  obtain ⟨S,hS,hSe,hSd⟩ := hread e d z he hd
  obtain ⟨R,hR,hRd,hRe⟩ := hread d e z hd he
  exact transition_of_branches h e d z he.1 hd.1 S R hS hR
    hSe hSd hRe hRd

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition.Main

theorem proved : ImplicitAtlas.Full.GW.SmoothOrient.ChartTransition :=
  transition_of_readouts finiteTransition ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Main.proved

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition.Main

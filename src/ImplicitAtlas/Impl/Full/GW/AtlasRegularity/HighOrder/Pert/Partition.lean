import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem

/-!
# Division-free partition of unity gluing into `ChartW`

Glues local `C^r` maps `E → ChartW W_i` over a cover of `closure V` into a global `C^r` map
`E → ChartW V`, using a division-free telescoping product of `ContDiffBump` functions and
`ChartW.exists_extByZeroCLM`.
-/

noncomputable section

set_option maxHeartbeats 600000

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Partition

/-- Telescoping partition weight `χ_i(x) = (∏_{j < i} (1 - b_j(x))) * b_i(x)`. -/
def telescopeWeight {N : ℕ} (b : Fin N → PlaneCoord → ℝ) (i : Fin N) (x : PlaneCoord) : ℝ :=
  (∏ j ∈ Finset.univ.filter (fun j : Fin N => j < i), (1 - b j x)) * b i x

lemma telescopeWeight_contDiff {N : ℕ} {b : Fin N → PlaneCoord → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (i : Fin N) :
    ContDiff ℝ ∞ (telescopeWeight b i) := by
  unfold telescopeWeight
  refine ContDiff.mul ?_ (hb i)
  suffices ∀ s : Finset (Fin N), ContDiff ℝ ∞ (fun x => ∏ j ∈ s, (1 - b j x)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a t ha ih =>
    simpa [Finset.prod_insert ha] using (contDiff_const.sub (hb a)).mul ih

lemma telescopeWeight_hasCompactSupport {N : ℕ} {b : Fin N → PlaneCoord → ℝ}
    (hbc : ∀ i, HasCompactSupport (b i)) (i : Fin N) :
    HasCompactSupport (telescopeWeight b i) :=
  (hbc i).mul_left

lemma tsupport_telescopeWeight_subset {N : ℕ} (b : Fin N → PlaneCoord → ℝ) (i : Fin N) :
    tsupport (telescopeWeight b i) ⊆ tsupport (b i) :=
  tsupport_mul_subset_right

lemma one_sub_sum_telescopeWeight :
    ∀ (N : ℕ) (b : Fin N → PlaneCoord → ℝ) (x : PlaneCoord),
      1 - ∑ i : Fin N, telescopeWeight b i x = ∏ i : Fin N, (1 - b i x)
  | 0, _, _ => by simp
  | N + 1, b, x => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev : ∀ i : Fin N,
        telescopeWeight (fun j : Fin N => b j.castSucc) i x = telescopeWeight b i.castSucc x := by
      intro i
      unfold telescopeWeight
      congr 1
      refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact Fin.castSucc_lt_castSucc_iff.2 hj
      · intro j₁ _ j₂ _ h
        exact Fin.castSucc_injective N h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : j.val < N := lt_trans hj i.isLt
        refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj
      · intro _ _
        rfl
    have hlast : (∏ j : Fin N, (1 - b j.castSucc x)) * b (Fin.last N) x =
        telescopeWeight b (Fin.last N) x := by
      unfold telescopeWeight
      congr 1
      refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.castSucc_lt_last j
      · intro j₁ _ j₂ _ h
        exact Fin.castSucc_injective N h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _
        rfl
    simp_rw [← hprev]
    rw [← hlast]
    have ih := one_sub_sum_telescopeWeight N (fun j : Fin N => b j.castSucc) x
    linarith

lemma sum_telescopeWeight_eq_one {N : ℕ} {b : Fin N → PlaneCoord → ℝ} {x : PlaneCoord}
    (h1 : ∃ i : Fin N, b i x = 1) :
    ∑ i : Fin N, telescopeWeight b i x = 1 := by
  obtain ⟨i, hi⟩ := h1
  have hprod : ∏ j : Fin N, (1 - b j x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self])
  have h := one_sub_sum_telescopeWeight N b x
  linarith

/-- Given a local `C^r` `ChartW` representation around every point of `closure V`, glue them into
a global `C^r` map `E → ChartW V hV k₀ p hp` on a shrunken open neighborhood of `0`. -/
theorem glue_chartW_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Set E} (hR : IsOpen R) (h0R : (0 : E) ∈ R) {r : ℕ}
    {V : Set PlaneCoord} (hV : IsOpen V) (hVc : IsCompact (closure V))
    {k₀ : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (hk : ChartSobolevPointwiseCondition k₀ 0 p)
    {f : E → PlaneCoord → ℝ}
    (hf_cont : ∀ t ∈ R, ContinuousOn (f t) V)
    (hloc : ∀ y₀ ∈ closure V,
      ∃ (W : Set PlaneCoord) (hW : IsOpen W) (R₀ : Set E),
        y₀ ∈ W ∧ IsOpen R₀ ∧ (0 : E) ∈ R₀ ∧ R₀ ⊆ R ∧
        ∃ F_loc : E → ChartW W hW k₀ p hp,
          ContDiffOn ℝ r F_loc R₀ ∧
          ∀ t ∈ R₀, ∀ y ∈ W ∩ V, rep hk (F_loc t) y = f t y) :
    ∃ R' : Set E, IsOpen R' ∧ (0 : E) ∈ R' ∧ R' ⊆ R ∧
      ∃ F : E → ChartW V hV k₀ p hp,
        ContDiffOn ℝ r F R' ∧
        ∀ t ∈ R', ∀ y ∈ V, rep hk (F t) y = f t y := by
  classical
  have hball : ∀ y₀ : closure V,
      ∃ (W : Set PlaneCoord) (hW : IsOpen W) (R₀ : Set E) (δ : ℝ),
        0 < δ ∧ Metric.closedBall y₀.1 (2 * δ) ⊆ W ∧
        IsOpen R₀ ∧ (0 : E) ∈ R₀ ∧ R₀ ⊆ R ∧
        ∃ F_loc : E → ChartW W hW k₀ p hp,
          ContDiffOn ℝ r F_loc R₀ ∧
          ∀ t ∈ R₀, ∀ y ∈ W ∩ V, rep hk (F_loc t) y = f t y := by
    intro ⟨y₀, hy₀⟩
    obtain ⟨W, hW, R₀, hyW, hR₀, h0R₀, hR₀R, F_loc, hF_cd, hF_eq⟩ := hloc y₀ hy₀
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW y₀ hyW
    refine ⟨W, hW, R₀, ε / 3, by positivity, ?_, hR₀, h0R₀, hR₀R, F_loc, hF_cd, hF_eq⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hεW
  choose W hW R₀ δ hδ hcbW hR₀ h0R₀ hR₀R F_loc hF_cd hF_eq using hball
  obtain ⟨s, hs⟩ := hVc.elim_finite_subcover
    (fun y₀ : closure V => Metric.ball y₀.1 (δ y₀))
    (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hδ ⟨y, hy⟩)⟩)
  let N := s.card
  let e : Fin N ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let ctr : Fin N → closure V := fun a => (e a).1
  let bump : ∀ a : Fin N, ContDiffBump (ctr a).1 := fun a =>
    ⟨δ (ctr a), 2 * δ (ctr a), hδ (ctr a), by linarith [hδ (ctr a)]⟩
  let b : Fin N → PlaneCoord → ℝ := fun a => bump a
  let χ : Fin N → PlaneCoord → ℝ := fun a => telescopeWeight b a
  have hχ_cd : ∀ a, ContDiff ℝ ∞ (χ a) :=
    fun a => telescopeWeight_contDiff (fun j => (bump j).contDiff) a
  have hχ_cs : ∀ a, HasCompactSupport (χ a) :=
    fun a => telescopeWeight_hasCompactSupport (fun j => (bump j).hasCompactSupport) a
  have hχ_ts : ∀ a, tsupport (χ a) ⊆ W (ctr a) := fun a =>
    (tsupport_telescopeWeight_subset b a).trans
      (by rw [(bump a).tsupport_eq]; exact hcbW (ctr a))
  have hχ_sum : ∀ y ∈ closure V, ∑ a : Fin N, χ a y = 1 := by
    intro y hy
    have hmem := hs hy
    simp only [mem_iUnion] at hmem
    obtain ⟨y₀, hy₀s, hyb⟩ := hmem
    refine sum_telescopeWeight_eq_one ⟨e.symm ⟨y₀, hy₀s⟩, ?_⟩
    have hctr : ctr (e.symm ⟨y₀, hy₀s⟩) = y₀ := by simp [ctr]
    have hcb : y ∈ Metric.closedBall (ctr (e.symm ⟨y₀, hy₀s⟩)).1 (δ (ctr (e.symm ⟨y₀, hy₀s⟩))) := by
      rw [hctr]
      exact Metric.ball_subset_closedBall hyb
    exact (bump (e.symm ⟨y₀, hy₀s⟩)).one_of_mem_closedBall hcb
  -- Extension-by-zero CLM composed with restriction to V
  have hT_ex : ∀ a : Fin N,
      ∃ T : ChartW (W (ctr a)) (hW (ctr a)) k₀ p hp →L[ℝ] ChartW V hV k₀ p hp,
        ∀ (u : ChartW (W (ctr a)) (hW (ctr a)) k₀ p hp),
          ((T u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict V] fun x => χ a x * u.val x := by
    intro a
    obtain ⟨E_a, hE_a⟩ := ChartW.exists_extByZeroCLM (hU := isOpen_univ) (k := k₀) (hp := hp)
      (hW (ctr a)) (subset_univ _) (hχ_cd a) (hχ_cs a) (hχ_ts a)
    let T := (ChartW.restrictCLM (hU := isOpen_univ) (k := k₀) (hp := hp) hV (subset_univ V)).comp E_a
    refine ⟨T, fun u => ?_⟩
    have hu_eq : ChartW.ofFun (hU := hW (ctr a)) (k := k₀) (hp := hp)
        (u.val : PlaneCoord → ℝ) u.mem = u := by
      ext1
      exact AEEqFun.ext (AEEqFun.coeFn_mk _ _)
    have h1 : ((E_a u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict Set.univ] fun x => χ a x * u.val x := by
      simpa [hu_eq] using hE_a (u.val : PlaneCoord → ℝ) u.mem
    have h2 : ((E_a u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict V] fun x => χ a x * u.val x :=
      ae_restrict_of_ae_restrict_of_subset (subset_univ V) h1
    have hres : ((T u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict V] ((E_a u).val : PlaneCoord → ℝ) :=
      AEEqFun.coeFn_mk _ _
    exact hres.trans h2
  choose T hT_ae using hT_ex
  let R' : Set E := R ∩ ⋂ a : Fin N, R₀ (ctr a)
  have hR'_open : IsOpen R' := hR.inter (isOpen_iInter_of_finite fun a => hR₀ (ctr a))
  have h0R' : (0 : E) ∈ R' := ⟨h0R, mem_iInter.2 fun a => h0R₀ (ctr a)⟩
  have hR'R : R' ⊆ R := inter_subset_left
  let F : E → ChartW V hV k₀ p hp := fun t => ∑ a : Fin N, T a (F_loc (ctr a) t)
  refine ⟨R', hR'_open, h0R', hR'R, F, ?_, ?_⟩
  · refine ContDiffOn.sum fun a _ => ?_
    have hsub : R' ⊆ R₀ (ctr a) := inter_subset_right.trans (iInter_subset _ a)
    exact (T a).contDiff.comp_contDiffOn ((hF_cd (ctr a)).mono hsub)
  · intro t ht y hy
    have hterm : ∀ a : Fin N, rep hk (T a (F_loc (ctr a) t)) y = χ a y * f t y := by
      intro a
      have ht_a : t ∈ R₀ (ctr a) := (mem_iInter.1 ht.2) a
      have hcont : ContinuousOn (fun x => χ a x * f t x) V :=
        (hχ_cd a).continuous.continuousOn.mul (hf_cont t ht.1)
      have hae_rep : ((F_loc (ctr a) t).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (W (ctr a))]
          rep hk (F_loc (ctr a) t) := (rep_ae hk (F_loc (ctr a) t)).symm
      have hae_WV : ((F_loc (ctr a) t).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (W (ctr a) ∩ V)]
          f t := by
        have h1 := ae_restrict_of_ae_restrict_of_subset (s := W (ctr a) ∩ V) inter_subset_left hae_rep
        filter_upwards [h1, ae_restrict_mem ((hW (ctr a)).inter hV).measurableSet] with x hx hxm
        exact hx.trans (hF_eq (ctr a) t ht_a x hxm)
      have hae_mul : (fun x => χ a x * (F_loc (ctr a) t).val x) =ᵐ[volume.restrict V]
          fun x => χ a x * f t x := by
        have hmeas_W : MeasurableSet (W (ctr a)) := (hW (ctr a)).measurableSet
        have hmeas_V : MeasurableSet V := hV.measurableSet
        have hae_on_W : ∀ᵐ x ∂volume.restrict V, x ∈ W (ctr a) →
            (F_loc (ctr a) t).val x = f t x := by
          rw [ae_restrict_iff' hmeas_V]
          have h2 : ∀ᵐ x ∂volume, x ∈ W (ctr a) ∩ V → (F_loc (ctr a) t).val x = f t x :=
            (ae_restrict_iff' (hmeas_W.inter hmeas_V)).1 hae_WV
          filter_upwards [h2] with x hx hxV hxW
          exact hx ⟨hxW, hxV⟩
        filter_upwards [hae_on_W] with x hx
        by_cases hxW : x ∈ W (ctr a)
        · rw [hx hxW]
        · have hχ0 : χ a x = 0 := by
            by_contra hne
            exact hxW (hχ_ts a (subset_tsupport (χ a) (Function.mem_support.2 hne)))
          simp [hχ0]
      exact rep_eqOn hk (T a (F_loc (ctr a) t)) hcont ((hT_ae a (F_loc (ctr a) t)).trans hae_mul).symm hy
    rw [rep_sum hk Finset.univ _ hy]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hχ_sum y (subset_closure hy), one_mul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Partition

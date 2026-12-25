import ImplicitAtlas.Specs.Full.XP.Completion.PurityParts

/-!
# Local product charts of the deformation space

Pardon, Lemma 4.3.1 (purity): near every point the deformation space is a half-space, and near
the support over `x` there is one open set which, at every level `Q` with `x ∈ V_Q`, is a product
of a normal direction with the set of allowed deformation parameters.
-/

noncomputable section
open scoped Topology
open Set

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts

open ImplicitAtlas

theorem t2_normed (E : Type) [NormedAddCommGroup E] : T2Space E := by
  refine ⟨fun x y h => ?_⟩
  have hd : 0 < dist x y := dist_pos.mpr h
  exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    Metric.mem_ball_self (by positivity), Metric.ball_disjoint_ball (by linarith)⟩

attribute [local instance 2000] t2_normed

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)

/-! ### Footprints and regular lifts -/

theorem foot_inj {I J : Finset ι} {y y' : A.charts.space J} {x : A.charts.space I}
    (h : Foot A.charts A.transitions I J y x) (h' : Foot A.charts A.transitions I J y' x) :
    y = y' := by
  obtain ⟨hIJ, z, hz⟩ := h
  obtain ⟨_, z', hz'⟩ := h'
  have : A.transitions.psi I J hIJ ⟨y, z⟩ = A.transitions.psi I J hIJ ⟨y', z'⟩ :=
    Subtype.ext (hz.trans hz'.symm)
  exact congrArg Subtype.val ((A.transitions.psi I J hIJ).injective this)

theorem foot_comp {I J K : Finset ι} (h1 : I ⊆ J) (h2 : J ⊆ K) {z : A.charts.space K}
    {x : A.charts.space I} (h : Foot A.charts A.transitions I K z x) :
    ∃ y, Foot A.charts A.transitions J K z y ∧ Foot A.charts A.transitions I J y x :=
  (A.valid.1.2.1 I J K h1 h2 z x).mp h

/-- The point `y` of the chart `J` has a regular lift at level `P`. -/
def Lifts (P J : Finset ι) (y : A.charts.space J) : Prop :=
  ∃ y1 ∈ A.charts.reg P, Foot A.charts A.transitions P J y y1

theorem lifts_mono {P P' J : Finset ι} (h : P ⊆ P') (h' : P' ⊆ J) {y : A.charts.space J}
    (hy : Lifts A P J y) : Lifts A P' J y := by
  obtain ⟨y1, hy1, hf⟩ := hy
  obtain ⟨z, hz, hz1⟩ := foot_comp A h h' hf
  exact ⟨z, (A.valid.2.2.1 P P' z y1 hz1 hy1).1, hz⟩

theorem exists_open_lifts {P J : Finset ι} (y0 : A.charts.space J) (hy0 : Lifts A P J y0) :
    ∃ U : Set (A.charts.space J), IsOpen U ∧ y0 ∈ U ∧
      ∀ y ∈ U, y ∈ extraZero A.charts P J → Lifts A P J y := by
  obtain ⟨y1, hy1, hPJ, z0, hz0⟩ := hy0
  have hc : Continuous fun v : ↥(extraZero A.charts P J) =>
      (A.transitions.psi P J hPJ v).val :=
    continuous_subtype_val.comp (A.transitions.psi P J hPJ).continuous
  have ho := (A.valid.2.1 P).preimage hc
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp ho
  refine ⟨U, hU, ?_, fun y hy hz =>
    ⟨(A.transitions.psi P J hPJ ⟨y, hz⟩).val, ?_, hPJ, hz, rfl⟩⟩
  · have : (⟨y0, z0⟩ : ↥(extraZero A.charts P J)) ∈ Subtype.val ⁻¹' U := by
      rw [he]
      change (A.transitions.psi P J hPJ ⟨y0, z0⟩).val ∈ A.charts.reg P
      rw [hz0]
      exact hy1
    exact this
  · have : (⟨y, hz⟩ : ↥(extraZero A.charts P J)) ∈ Subtype.val ⁻¹' U := hy
    rw [he] at this
    exact this

/-! ### The chart at level `Q` -/

section Level

variable (I J Q : Finset ι) (hIJ : I ⊆ J) (hQ : Q ⊆ I) {m : ℕ}

/-- Normal coordinates: the base coordinates and the free obstruction coordinates. -/
abbrev Normal (m : ℕ) : Type :=
  VFC.Rn m × ((a : {a : ι // a ∉ Q}) → VFC.Rn (A.charts.dim a.val))

variable (e : PartialHomeomorph (A.charts.space J) (VFC.Rn m × Obs A.charts.dim (J \ Q)))
  (he : ∀ z ∈ e.source, ∀ a : ↥(J \ Q),
    (e z).2 a = A.charts.coord J ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ z)
  (N : Set (A.charts.space J)) (hN : IsOpen N) (hNs : N ⊆ e.source) (hNr : N ⊆ A.charts.reg J)
  (hNl : ∀ P, Q ⊆ P → P ⊆ I → ∀ y ∈ N, y ∈ extraZero A.charts P J → Lifts A P J y)
  (z0 : VFC.Rn m)

/-- The value of the local model reconstructed from the chart coordinates. -/
def model (w : Normal A Q m × (ι → ℝ)) : VFC.Rn m × Obs A.charts.dim (J \ Q) :=
  (z0 + w.1.1, fun a => w.2 a.val • w.1.2 ⟨a.val, (Finset.mem_sdiff.mp a.property).2⟩)

theorem continuous_model : Continuous (model A J Q z0 (m := m)) := by
  refine (continuous_const.add (continuous_fst.comp continuous_fst)).prod_mk
    (continuous_pi fun a => ?_)
  exact ((continuous_apply a.val).comp continuous_snd).smul
    ((continuous_apply (⟨a.val, (Finset.mem_sdiff.mp a.property).2⟩ : {a : ι // a ∉ Q})).comp
      (continuous_snd.comp continuous_fst))

/-- The open set of chart coordinates. -/
def chartOpen : Set (Normal A Q m × (ι → ℝ)) :=
  {w | (∀ a ∈ Q, 0 < w.2 a) ∧ model A J Q z0 w ∈ e.target ∧ e.symm (model A J Q z0 w) ∈ N}

include hN in
theorem isOpen_chartOpen : IsOpen (chartOpen A J Q e N z0) := by
  have h1 : IsOpen {w : Normal A Q m × (ι → ℝ) | ∀ a ∈ Q, 0 < w.2 a} := by
    have : {w : Normal A Q m × (ι → ℝ) | ∀ a ∈ Q, 0 < w.2 a} =
        ⋂ a ∈ Q, {w | 0 < w.2 a} := by
      ext w
      simp
    rw [this]
    exact isOpen_biInter_finset fun a _ =>
      isOpen_lt continuous_const ((continuous_apply a).comp continuous_snd)
  exact h1.inter ((e.isOpen_inter_preimage_symm hN).preimage (continuous_model A J Q z0))

/-- The constraints on the deformation parameters. -/
def params : Set (Normal A Q m × (ι → ℝ)) :=
  {w | (∀ a, 0 ≤ w.2 a) ∧ (∀ a ∉ I, w.2 a = 0) ∧ ∀ a ∈ Q, 0 < w.2 a}

/-- The piece of the deformation space covered by the chart. -/
def patch : Set ↥(deformation A I J) :=
  {p | p.val.2.2 ∈ N ∧ ∀ a ∈ Q, 0 < p.val.2.1 a}

include hN in
theorem isOpen_patch : IsOpen (patch A I J Q N) := by
  have h1 : IsOpen {p : ↥(deformation A I J) | p.val.2.2 ∈ N} :=
    hN.preimage (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have h2 : IsOpen {p : ↥(deformation A I J) | ∀ a ∈ Q, 0 < p.val.2.1 a} := by
    have : {p : ↥(deformation A I J) | ∀ a ∈ Q, 0 < p.val.2.1 a} =
        ⋂ a ∈ Q, {p | 0 < p.val.2.1 a} := by
      ext p
      simp
    rw [this]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const
      ((continuous_apply a).comp (continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val)))
  exact h1.inter h2

/-- The inverse of the chart, on the level of triples. -/
def obstruction (w : Normal A Q m × (ι → ℝ)) (a : ι) : VFC.Rn (A.charts.dim a) :=
  if h : a ∈ Q then
    (w.2 a)⁻¹ • A.charts.coord J ⟨a, hIJ (hQ h)⟩ (e.symm (model A J Q z0 w))
  else w.1.2 ⟨a, h⟩

include he hNs hNr hNl in
theorem obstruction_mem (w : Normal A Q m × (ι → ℝ))
    (hw : w ∈ chartOpen A J Q e N z0 ∩ params A I Q) :
    (obstruction A I J Q hIJ hQ e z0 w, w.2, e.symm (model A J Q z0 w)) ∈ deformation A I J := by
  obtain ⟨⟨_, htg, hyN⟩, ht0, htI, htQ⟩ := hw
  set y := e.symm (model A J Q z0 w) with hy
  have hey : e y = model A J Q z0 w := e.right_inv htg
  have hcoord : ∀ a : ↥J, A.charts.coord J a y =
      w.2 a.val • obstruction A I J Q hIJ hQ e z0 w a.val := by
    intro a
    by_cases h : a.val ∈ Q
    · rw [obstruction, dif_pos h, ← hy, smul_inv_smul₀ (htQ _ h).ne']
    · rw [obstruction, dif_neg h]
      have h' := he y (hNs hyN) ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, h⟩⟩
      rw [hey] at h'
      exact h'.symm
  refine ⟨hIJ, hNr hyN, ht0, htI, hcoord, ?_⟩
  refine hNl (positiveIndex w.2) (fun a ha => mem_positiveIndex.mpr (htQ a ha)) ?_ y hyN ?_
  · intro a ha
    by_contra h
    exact (mem_positiveIndex.mp ha).ne' (htI a h)
  · intro a ha
    have h0 : w.2 a.val = 0 :=
      le_antisymm (le_of_not_gt fun h => ha (mem_positiveIndex.mpr h)) (ht0 _)
    rw [hcoord a, h0, zero_smul]

include he hNs in
theorem model_of_point (p : ↥(deformation A I J)) (hp : p.val.2.2 ∈ N) :
    model A J Q z0 ((((e p.val.2.2).1 - z0, fun a => p.val.1 a.val), p.val.2.1) :
      Normal A Q m × (ι → ℝ)) = e p.val.2.2 := by
  refine Prod.ext (add_sub_cancel _ _) (funext fun a => ?_)
  change p.val.2.1 a.val • p.val.1 a.val = _
  rw [he _ (hNs hp) a]
  exact (p.property.2.2.2.2.1 ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩).symm

/-- The chart of the deformation space at level `Q`. -/
def chart : ↥(patch A I J Q N) ≃ₜ ↥(chartOpen A J Q e N z0 ∩ params A I Q) where
  toFun p := ⟨(((e p.val.val.2.2).1 - z0, fun a => p.val.val.1 a.val), p.val.val.2.1), by
    have hm := model_of_point A I J Q e he N hNs z0 p.val p.property.1
    refine ⟨⟨p.property.2, ?_, ?_⟩, p.val.property.2.2.1, p.val.property.2.2.2.1,
      p.property.2⟩
    · rw [hm]
      exact e.map_source (hNs p.property.1)
    · rw [hm, e.left_inv (hNs p.property.1)]
      exact p.property.1⟩
  invFun w := ⟨⟨(obstruction A I J Q hIJ hQ e z0 w.val, w.val.2,
      e.symm (model A J Q z0 w.val)),
    obstruction_mem A I J Q hIJ hQ e he N hNs hNr hNl z0 w.val w.property⟩,
    w.property.1.2.2, w.property.2.2.2⟩
  left_inv p := by
    have hm := model_of_point A I J Q e he N hNs z0 p.val p.property.1
    have hy : e.symm (model A J Q z0 ((((e p.val.val.2.2).1 - z0,
        fun a => p.val.val.1 a.val), p.val.val.2.1) : Normal A Q m × (ι → ℝ))) =
        p.val.val.2.2 := by
      rw [hm, e.left_inv (hNs p.property.1)]
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun a => ?_) (Prod.ext rfl hy)))
    change obstruction A I J Q hIJ hQ e z0 _ a = p.val.val.1 a
    by_cases h : a ∈ Q
    · rw [obstruction, dif_pos h, hy]
      have := p.val.property.2.2.2.2.1 ⟨a, hIJ (hQ h)⟩
      rw [this]
      exact inv_smul_smul₀ (p.property.2 a h).ne' _
    · rw [obstruction, dif_neg h]
  right_inv w := by
    have hey : e (e.symm (model A J Q z0 w.val)) = model A J Q z0 w.val :=
      e.right_inv w.property.1.2.1
    refine Subtype.ext (Prod.ext (Prod.ext ?_ (funext fun a => ?_)) rfl)
    · change (e (e.symm (model A J Q z0 w.val))).1 - z0 = w.val.1.1
      rw [hey]
      exact add_sub_cancel_left _ _
    · change obstruction A I J Q hIJ hQ e z0 w.val a.val = w.val.1.2 a
      rw [obstruction, dif_neg a.property]
  continuous_toFun := by
    have hy : Continuous fun p : ↥(patch A I J Q N) => p.val.val.2.2 :=
      continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp
        continuous_subtype_val))
    have hey : Continuous fun p : ↥(patch A I J Q N) => e p.val.val.2.2 :=
      e.continuousOn.comp_continuous hy fun p => hNs p.property.1
    have hu : Continuous fun p : ↥(patch A I J Q N) => p.val.val.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have ht : Continuous fun p : ↥(patch A I J Q N) => p.val.val.2.1 :=
      continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp
        continuous_subtype_val))
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_fst.comp hey).sub continuous_const).prod_mk
      (continuous_pi fun a => (continuous_apply a.val).comp hu)).prod_mk ht
  continuous_invFun := by
    have hy : Continuous fun w : ↥(chartOpen A J Q e N z0 ∩ params A I Q) =>
        e.symm (model A J Q z0 w.val) :=
      e.continuousOn_symm.comp_continuous
        ((continuous_model A J Q z0).comp continuous_subtype_val) fun w => w.property.1.2.1
    have ht : ∀ a, Continuous fun w : ↥(chartOpen A J Q e N z0 ∩ params A I Q) => w.val.2 a :=
      fun a => (continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (continuous_pi fun a => ?_).prod_mk
      ((continuous_snd.comp continuous_subtype_val).prod_mk hy)
    by_cases h : a ∈ Q
    · simp only [obstruction, dif_pos h]
      exact ((ht a).inv₀ fun w => (w.property.2.2.2 a h).ne').smul
        ((A.charts.continuous_coord J _).comp hy)
    · simp only [obstruction, dif_neg h]
      exact (continuous_apply _).comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val))

end Level

/-! ### Dimensions -/

theorem finrank_Rn (k : ℕ) : Module.finrank ℝ (VFC.Rn k) = k := by
  unfold VFC.Rn
  simp

theorem finrank_normal (Q : Finset ι) (m : ℕ) (hm : (m : ℤ) = d + ∑ a ∈ Q, (A.charts.dim a : ℤ)) :
    Module.finrank ℝ (Normal A Q m) = (d + ∑ a, (A.charts.dim a : ℤ)).toNat := by
  have h1 : Module.finrank ℝ (Normal A Q m) =
      m + ∑ a : {a : ι // a ∉ Q}, A.charts.dim a.val := by
    rw [Module.finrank_prod, finrank_Rn, Module.finrank_pi_fintype]
    simp only [finrank_Rn]
  have h2 : ∑ a : {a : ι // a ∉ Q}, A.charts.dim a.val + ∑ a ∈ Q, A.charts.dim a =
      ∑ a, A.charts.dim a := by
    rw [← Finset.sum_subtype (Qᶜ) (fun a => by simp) (fun a => A.charts.dim a),
      Finset.sum_compl_add_sum]
  have h3 : (Module.finrank ℝ (Normal A Q m) : ℤ) = d + ∑ a, (A.charts.dim a : ℤ) := by
    have h4 := congrArg (fun k : ℕ => (k : ℤ)) h2
    push_cast at h4
    rw [h1]
    push_cast
    linarith
  omega

theorem dim_nonneg (Q : Finset ι) (m : ℕ) (hm : (m : ℤ) = d + ∑ a ∈ Q, (A.charts.dim a : ℤ)) :
    0 ≤ d + ∑ a, (A.charts.dim a : ℤ) := by
  have : ∑ a ∈ Q, (A.charts.dim a : ℤ) ≤ ∑ a, (A.charts.dim a : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have : (0 : ℤ) ≤ (m : ℤ) := by positivity
  linarith

/-- Neighbourhoods on which regular lifts persist, one for every level. -/
theorem exists_nbhds {J : Finset ι} (y0 : A.charts.space J) :
    ∃ U : Finset ι → Set (A.charts.space J), (∀ P, IsOpen (U P)) ∧ (∀ P, y0 ∈ U P) ∧
      ∀ P, Lifts A P J y0 → ∀ y ∈ U P, y ∈ extraZero A.charts P J → Lifts A P J y := by
  have h : ∀ P, ∃ U : Set (A.charts.space J), IsOpen U ∧ y0 ∈ U ∧
      (Lifts A P J y0 → ∀ y ∈ U, y ∈ extraZero A.charts P J → Lifts A P J y) := by
    intro P
    by_cases h : Lifts A P J y0
    · obtain ⟨U, h1, h2, h3⟩ := exists_open_lifts A y0 h
      exact ⟨U, h1, h2, fun _ => h3⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h' => (h h').elim⟩
  choose U h1 h2 h3 using h
  exact ⟨U, h1, h2, h3⟩

/-! ### Half-space charts -/

theorem halfspace_chart (I J : Finset ι) (hIJ : I ⊆ J) (p : ↥(deformation A I J)) :
    ∃ (W : Set ↥(deformation A I J))
      (O : Set (Fin ((d + ∑ a, (A.charts.dim a : ℤ)).toNat + I.card) → ℝ))
      (β : Set (Fin ((d + ∑ a, (A.charts.dim a : ℤ)).toNat + I.card))), IsOpen W ∧ p ∈ W ∧
      IsOpen O ∧ Nonempty (↥W ≃ₜ ↥(O ∩ {v : Fin ((d + ∑ a, (A.charts.dim a : ℤ)).toNat +
        I.card) → ℝ | ∀ i ∈ β, 0 ≤ v i})) := by
  set P := positiveIndex p.val.2.1 with hPdef
  have hPI : P ⊆ I := deformation_positive_subset p
  set y0 := p.val.2.2 with hy0
  obtain ⟨y1, hy1, hfoot⟩ : ∃ y1 ∈ A.charts.reg P, Foot A.charts A.transitions P J y0 y1 :=
    p.property.2.2.2.2.2
  obtain ⟨_, m, hm, e, hye, he⟩ := A.valid.2.2.1 P J y0 y1 hfoot hy1
  have hlift : Lifts A P J y0 := ⟨y1, hy1, hfoot⟩
  obtain ⟨U, hUo, hUy, hUl⟩ := exists_nbhds A y0
  set N : Set (A.charts.space J) := A.charts.reg J ∩ e.source ∩ ⋂ P', U P' with hNdef
  have hN : IsOpen N := ((A.valid.2.1 J).inter e.open_source).inter
    (isOpen_iInter_of_finite hUo)
  have hNs : N ⊆ e.source := fun y hy => hy.1.2
  have hNr : N ⊆ A.charts.reg J := fun y hy => hy.1.1
  have hNl : ∀ P', P ⊆ P' → P' ⊆ I → ∀ y ∈ N, y ∈ extraZero A.charts P' J →
      Lifts A P' J y := fun P' h1 h2 y hy =>
    hUl P' (lifts_mono A h1 (h2.trans hIJ) hlift) y (mem_iInter.mp hy.2 P')
  have hyN : y0 ∈ N := ⟨⟨p.property.2.1, hye⟩, mem_iInter.mpr hUy⟩
  have hpW : p ∈ patch A I J P N := ⟨hyN, fun a ha => mem_positiveIndex.mp ha⟩
  set k := (d + ∑ a, (A.charts.dim a : ℤ)).toNat with hk
  have hfr : Module.finrank ℝ (Normal A P m) = Module.finrank ℝ (Fin k → ℝ) := by
    rw [finrank_normal A P m hm, Module.finrank_fin_fun]
  set L : Normal A P m ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfr with hL
  set ext : (↥I → ℝ) → (ι → ℝ) := fun s a => if h : a ∈ I then s ⟨a, h⟩ else 0 with hext
  have hextc : Continuous ext := by
    refine continuous_pi fun a => ?_
    by_cases h : a ∈ I
    · simp only [hext, dif_pos h]
      exact continuous_apply _
    · simp only [hext, dif_neg h]
      exact continuous_const
  have hextmem : ∀ (s : ↥I → ℝ) (a : ↥I), ext s a.val = s a := fun s a => by
    simp only [hext, dif_pos a.property, Subtype.coe_eta]
  have hres : ∀ t : ι → ℝ, (∀ a ∉ I, t a = 0) → ext (fun a : ↥I => t a.val) = t := by
    intro t ht
    funext a
    by_cases h : a ∈ I
    · simp only [hext, dif_pos h]
    · simp only [hext, dif_neg h, ht a h]
  set O := chartOpen A J P e N 0 with hOdef
  set T' : Set (Normal A P m × (↥I → ℝ)) :=
    {z | (z.1, ext z.2) ∈ O ∧ ∀ a : ↥I, 0 ≤ z.2 a} with hT'
  have H1 : ↥(O ∩ params A I P (m := m)) ≃ₜ ↥T' :=
    { toFun := fun w => ⟨(w.val.1, fun a => w.val.2 a.val), by
        refine ⟨?_, fun a => w.property.2.1 _⟩
        change (w.val.1, ext fun a : ↥I => w.val.2 a.val) ∈ O
        rw [hres _ w.property.2.2.1]
        exact w.property.1⟩
      invFun := fun z => ⟨(z.val.1, ext z.val.2), z.property.1, by
        refine ⟨fun a => ?_, fun a ha => ?_, z.property.1.1⟩
        · by_cases h : a ∈ I
          · have := hextmem z.val.2 ⟨a, h⟩
            change 0 ≤ ext z.val.2 a
            rw [this]
            exact z.property.2 _
          · change 0 ≤ ext z.val.2 a
            simp only [hext, dif_neg h, le_refl]
        · change ext z.val.2 a = 0
          simp only [hext, dif_neg ha]⟩
      left_inv := fun w => Subtype.ext (Prod.ext rfl (hres _ w.property.2.2.1))
      right_inv := fun z => Subtype.ext (Prod.ext rfl (funext fun a => hextmem _ a))
      continuous_toFun := by
        refine continuous_induced_rng.2 ?_
        show Continuous fun w : ↥(O ∩ params A I P (m := m)) =>
          (w.val.1, fun a : ↥I => w.val.2 a.val)
        exact (continuous_fst.comp continuous_subtype_val).prod_mk (continuous_pi fun a =>
          (continuous_apply a.val).comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        show Continuous fun z : ↥T' => (z.val.1, ext z.val.2)
        exact (continuous_fst.comp continuous_subtype_val).prod_mk
          (hextc.comp (continuous_snd.comp continuous_subtype_val)) }
  set σ : Fin k ⊕ ↥I ≃ Fin (k + I.card) :=
    (Equiv.sumCongr (Equiv.refl _) I.equivFin).trans finSumFinEquiv with hσ
  let E : Normal A P m × (↥I → ℝ) ≃ₜ (Fin (k + I.card) → ℝ) :=
    { toFun := fun z i => Sum.elim (L z.1) z.2 (σ.symm i)
      invFun := fun v => (L.symm fun j => v (σ (Sum.inl j)), fun a => v (σ (Sum.inr a)))
      left_inv := fun z => by
        refine Prod.ext ?_ (funext fun a => ?_)
        · simp only [σ.symm_apply_apply, Sum.elim_inl]
          exact L.symm_apply_apply z.1
        · simp only [σ.symm_apply_apply, Sum.elim_inr]
      right_inv := fun v => by
        funext i
        obtain ⟨j, rfl⟩ := σ.surjective i
        rcases j with j | a <;> simp
      continuous_toFun := by
        have h : ∀ c : Fin k ⊕ ↥I,
            Continuous fun z : Normal A P m × (↥I → ℝ) => Sum.elim (L z.1) z.2 c := by
          rintro (j | a)
          · exact (continuous_apply j).comp (L.continuous.comp continuous_fst)
          · exact (continuous_apply a).comp continuous_snd
        exact continuous_pi fun i => h (σ.symm i)
      continuous_invFun := (L.symm.continuous.comp
        (continuous_pi fun j => continuous_apply _)).prod_mk
        (continuous_pi fun a => continuous_apply _) }
  have hE2 : ∀ (v : Fin (k + I.card) → ℝ) (a : ↥I), (E.symm v).2 a = v (σ (Sum.inr a)) :=
    fun _ _ => rfl
  set O' : Set (Fin (k + I.card) → ℝ) :=
    E.symm ⁻¹' {z | (z.1, ext z.2) ∈ O} with hO'
  set β : Set (Fin (k + I.card)) := {i | ∃ a : ↥I, a.val ∉ P ∧ i = σ (Sum.inr a)} with hβ
  have hO'o : IsOpen O' := (((isOpen_chartOpen A J P e N hN 0).preimage
    (continuous_fst.prod_mk (hextc.comp continuous_snd))).preimage E.symm.continuous)
  have himg : E '' T' = O' ∩ {v | ∀ i ∈ β, 0 ≤ v i} := by
    rw [E.image_eq_preimage]
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro i ⟨a, _, rfl⟩
      exact h2 a
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun a => ?_⟩
      by_cases ha : a.val ∈ P
      · have h3 : 0 < ext (E.symm v).2 a.val := h1.1 a.val ha
        rw [hextmem] at h3
        exact h3.le
      · exact h2 _ ⟨a, ha, rfl⟩
  exact ⟨patch A I J P N, O', β, isOpen_patch A I J P N hN, hpW, hO'o,
    ⟨(chart A I J P hIJ hPI e he N hNs hNr hNl 0).trans
      (H1.trans ((E.image T').trans (Homeomorph.setCongr himg)))⟩⟩

/-! ### The product chart near the support over a point -/

theorem support_chart (I J : Finset ι) (hIJ : I ⊆ J) (x : X)
    (hxI : x ∈ PhaseOne.regularFoot A I) (hxJ : x ∈ PhaseOne.regularFoot A J) :
    ∃ (n : ℕ) (W : Set ↥(deformation A I J)), (n : ℤ) = d + ∑ a, (A.charts.dim a : ℤ) ∧
      IsOpen W ∧ deformationSupport A I J ⟨{x}, isCompact_singleton⟩ ⊆ W ∧
      ∀ Q : Finset ι, Q ⊆ I → x ∈ PhaseOne.regularFoot A Q →
        ∃ O : Set ((Fin n → ℝ) × (ι → ℝ)), IsOpen O ∧
          (∀ t : ι → ℝ, (∀ a, 0 ≤ t a) → (∀ a ∉ I, t a = 0) → (∀ a ∈ Q, 0 < t a) →
            ((0 : Fin n → ℝ), t) ∈ O) ∧
          ∃ h : ↥(W ∩ {p : ↥(deformation A I J) | ∀ a ∈ Q, 0 < p.val.2.1 a}) ≃ₜ
              ↥(O ∩ {z : (Fin n → ℝ) × (ι → ℝ) |
                (∀ a, 0 ≤ z.2 a) ∧ (∀ a ∉ I, z.2 a = 0) ∧ ∀ a ∈ Q, 0 < z.2 a}),
            ∀ w, (h w).val.2 = w.val.val.2.1 ∧
              (w.val ∈ deformationSupport A I J ⟨{x}, isCompact_singleton⟩ ↔
                (h w).val.1 = 0) := by
  obtain ⟨yx, hyx, hfx⟩ := hxJ
  have hlift : ∀ Q, Q ⊆ I → x ∈ PhaseOne.regularFoot A Q → Lifts A Q J yx := by
    intro Q hQ hx
    obtain ⟨yQ, hyQ, hfQ⟩ := hx
    obtain ⟨z, hz, hz1⟩ := foot_comp A (Finset.empty_subset Q) (hQ.trans hIJ) hfx
    rw [foot_inj A hz1 hfQ] at hz
    exact ⟨yQ, hyQ, hz⟩
  have hproj : ∀ Q : Finset ι, ∃ S : Set (A.charts.space J), IsOpen S ∧ yx ∈ S ∧
      (Q ⊆ I → x ∈ PhaseOne.regularFoot A Q →
        ∃ (m : ℕ) (_ : (m : ℤ) = d + ∑ a ∈ Q, (A.charts.dim a : ℤ))
          (e : PartialHomeomorph (A.charts.space J) (VFC.Rn m × Obs A.charts.dim (J \ Q))),
          e.source = S ∧ ∀ z ∈ e.source, ∀ a : ↥(J \ Q),
            (e z).2 a = A.charts.coord J ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ z) := by
    intro Q
    by_cases h : Q ⊆ I ∧ x ∈ PhaseOne.regularFoot A Q
    · obtain ⟨yQ, hyQ, hfQ⟩ := hlift Q h.1 h.2
      obtain ⟨_, m, hm, e, hye, he⟩ := A.valid.2.2.1 Q J yx yQ hfQ hyQ
      exact ⟨e.source, e.open_source, hye, fun _ _ => ⟨m, hm, e, rfl, he⟩⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose S hSo hSy hSe using hproj
  obtain ⟨U, hUo, hUy, hUl⟩ := exists_nbhds A yx
  set N : Set (A.charts.space J) := A.charts.reg J ∩ (⋂ P, U P) ∩ ⋂ Q, S Q with hNdef
  have hN : IsOpen N := ((A.valid.2.1 J).inter (isOpen_iInter_of_finite hUo)).inter
    (isOpen_iInter_of_finite hSo)
  have hyN : yx ∈ N := ⟨⟨hyx, mem_iInter.mpr hUy⟩, mem_iInter.mpr hSy⟩
  obtain ⟨mI, hmI, -⟩ := hSe I subset_rfl hxI
  set n := (d + ∑ a, (A.charts.dim a : ℤ)).toNat with hn
  have hnn : (n : ℤ) = d + ∑ a, (A.charts.dim a : ℤ) :=
    Int.toNat_of_nonneg (dim_nonneg A I mI hmI)
  set W : Set ↥(deformation A I J) := {p | p.val.2.2 ∈ N} with hW
  have hWo : IsOpen W := hN.preimage (continuous_snd.comp
    (continuous_snd.comp continuous_subtype_val))
  refine ⟨n, W, hnn, hWo, ?_, ?_⟩
  · rintro p ⟨_, x', hx', hf⟩
    have hx'' : x' = x := hx'
    rw [hx''] at hf
    change p.val.2.2 ∈ N
    rw [foot_inj A hf hfx]
    exact hyN
  intro Q hQ hxQ
  obtain ⟨m, hm, e, hes, he⟩ := hSe Q hQ hxQ
  have hNs : N ⊆ e.source := fun y hy => by
    rw [hes]
    exact mem_iInter.mp hy.2 Q
  have hNr : N ⊆ A.charts.reg J := fun y hy => hy.1.1
  have hNl : ∀ P, Q ⊆ P → P ⊆ I → ∀ y ∈ N, y ∈ extraZero A.charts P J → Lifts A P J y :=
    fun P h1 h2 y hy => hUl P (lifts_mono A h1 (h2.trans hIJ) (hlift Q hQ hxQ)) y
      (mem_iInter.mp hy.1.2 P)
  have hyx0 : yx ∈ extraZero A.charts ∅ J := by
    obtain ⟨_, hz, _⟩ := hfx
    exact hz
  set z0 := (e yx).1 with hz0
  have he0 : e yx = (z0, 0) := by
    refine Prod.ext rfl (funext fun a => ?_)
    rw [he yx (hNs hyN) a]
    exact hyx0 _ (Finset.not_mem_empty _)
  have hfr : Module.finrank ℝ (Normal A Q m) = Module.finrank ℝ (Fin n → ℝ) := by
    rw [finrank_normal A Q m hm, Module.finrank_fin_fun]
  set L : Normal A Q m ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfr with hL
  set E : Normal A Q m × (ι → ℝ) ≃ₜ (Fin n → ℝ) × (ι → ℝ) :=
    L.toHomeomorph.prodCongr (Homeomorph.refl _) with hE
  set O : Set ((Fin n → ℝ) × (ι → ℝ)) := E.symm ⁻¹' chartOpen A J Q e N z0 with hO
  refine ⟨O, (isOpen_chartOpen A J Q e N hN z0).preimage E.symm.continuous, ?_, ?_⟩
  · intro t _ _ htQ
    change (L.symm 0, t) ∈ chartOpen A J Q e N z0
    have hmod : model A J Q z0 ((L.symm 0, t) : Normal A Q m × (ι → ℝ)) = e yx := by
      rw [map_zero, he0]
      refine Prod.ext (add_zero _) (funext fun a => ?_)
      exact smul_zero _
    refine ⟨htQ, ?_, ?_⟩
    · rw [hmod]
      exact e.map_source (hNs hyN)
    · rw [hmod, e.left_inv (hNs hyN)]
      exact hyN
  have himg : E '' (chartOpen A J Q e N z0 ∩ params A I Q) = O ∩
      {z : (Fin n → ℝ) × (ι → ℝ) |
        (∀ a, 0 ≤ z.2 a) ∧ (∀ a ∉ I, z.2 a = 0) ∧ ∀ a ∈ Q, 0 < z.2 a} := by
    rw [E.image_eq_preimage]
    rfl
  have hset : W ∩ {p : ↥(deformation A I J) | ∀ a ∈ Q, 0 < p.val.2.1 a} = patch A I J Q N :=
    rfl
  set h := (Homeomorph.setCongr hset).trans ((chart A I J Q hIJ hQ e he N hNs hNr hNl z0).trans
    ((E.image _).trans (Homeomorph.setCongr himg))) with hh
  refine ⟨h, fun w => ⟨rfl, ?_⟩⟩
  have hw1 : (h w).val.1 = L ((e w.val.val.2.2).1 - z0, fun a => w.val.val.1 a.val) := rfl
  rw [hw1, map_eq_zero_iff L L.injective]
  have hwN : w.val.val.2.2 ∈ N := w.property.1
  have hcoord := w.val.property.2.2.2.2.1
  constructor
  · rintro ⟨hu, x', hx', hf⟩
    have hx'' : x' = x := hx'
    rw [hx''] at hf
    have hy : w.val.val.2.2 = yx := foot_inj A hf hfx
    refine Prod.ext ?_ (funext fun a => ?_)
    · change (e w.val.val.2.2).1 - z0 = 0
      rw [hy, ← hz0, sub_self]
    · change w.val.val.1 a.val = 0
      rw [hu]
      rfl
  · intro hc
    have h1 : (e w.val.val.2.2).1 = z0 := sub_eq_zero.mp (congrArg Prod.fst hc)
    have h2 : ∀ a ∉ Q, w.val.val.1 a = 0 := fun a ha => congrFun (congrArg Prod.snd hc) ⟨a, ha⟩
    have h3 : e w.val.val.2.2 = e yx := by
      rw [he0]
      refine Prod.ext h1 (funext fun a => ?_)
      have ha := Finset.mem_sdiff.mp a.property
      rw [he _ (hNs hwN) a, hcoord ⟨a.val, ha.1⟩]
      change w.val.val.2.1 a.val • w.val.val.1 a.val = 0
      rw [h2 _ ha.2, smul_zero]
    have hy : w.val.val.2.2 = yx := e.injOn (hNs hwN) (hNs hyN) h3
    refine ⟨funext fun a => ?_, x, rfl, by rw [hy]; exact hfx⟩
    by_cases ha : a ∈ Q
    · have h4 := hcoord ⟨a, hIJ (hQ ha)⟩
      rw [hy, hyx0 _ (Finset.not_mem_empty _)] at h4
      exact (smul_eq_zero.mp h4.symm).resolve_left (w.property.2 a ha).ne'
    · exact h2 a ha

theorem proved : ImplicitAtlas.Full.XP.PurityParts.DeformationLocalStatement := by
  intro X _ _ _ ι _ _ d A I J hIJ
  exact ⟨⟨_, fun p => halfspace_chart A I J hIJ p⟩,
    fun x hI hJ => support_chart A I J hIJ x hI hJ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts

import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Neighborhoods of branch points and nodes on a nodal curve

For a nodal curve `Γ : GW.NodalCurve`:
1. `branchPoints_eq_preimage_nodes`: `Γ.branchPoints = Γ.ν ⁻¹' Γ.nodes`.
2. `smoothHomeomorph`: `ν` restricts to a homeomorphism `Γ.branchPointsᶜ ≃ₜ Γ.nodesᶜ`.
3. `exists_retract_nhds`: there exist open neighborhoods `U` of `Γ.branchPoints` in `Γ.N` and
   `V = Γ.ν '' U` of `Γ.nodes` in `Γ.C` with `Γ.ν ⁻¹' V = U` such that `U` deformation retracts
   onto `Γ.branchPoints` (discrete) and `V` deformation retracts onto `Γ.nodes` (discrete).
-/

open Set Topology Filter

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing

variable (Γ : ImplicitAtlas.Full.GW.NodalCurve)

theorem branchPoints_eq_preimage_nodes : Γ.branchPoints = Γ.ν ⁻¹' Γ.nodes := by
  ext a
  constructor
  · rintro ⟨b, hne, hab⟩
    exact ⟨a, b, hne, rfl, hab.symm⟩
  · rintro ⟨x, y, hxy, hxa, hya⟩
    by_cases h : x = a
    · subst h
      exact ⟨y, hxy, hxa.trans hya.symm⟩
    · exact ⟨x, Ne.symm h, hxa.symm⟩

theorem mem_branchPoints_iff (a : Γ.N) : a ∈ Γ.branchPoints ↔ Γ.ν a ∈ Γ.nodes :=
  Set.ext_iff.1 (branchPoints_eq_preimage_nodes Γ) a

theorem isClosed_nodes : IsClosed Γ.nodes := by
  haveI : T2Space Γ.C := Γ.t2Space_C
  exact Γ.nodes_finite.isClosed

theorem isClosed_branchPoints : IsClosed Γ.branchPoints :=
  Γ.branchPoints_finite.isClosed

theorem discrete_of_finite_t2 {X : Type} [TopologicalSpace X] [T2Space X] {S : Set X}
    (hS : S.Finite) : DiscreteTopology ↥S := by
  haveI : Finite ↥S := hS.to_subtype
  exact inferInstance

/-- Away from the nodes, the normalization map is a homeomorphism. -/
def smoothHomeomorph : ↥(Γ.branchPointsᶜ) ≃ₜ ↥(Γ.nodesᶜ) := by
  let f : ↥(Γ.branchPointsᶜ) → ↥(Γ.nodesᶜ) := fun x =>
    ⟨Γ.ν x.1, fun h => x.2 ((mem_branchPoints_iff Γ x.1).2 h)⟩
  have hf_cont : Continuous f :=
    (Γ.isQuotientMap.continuous.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hν : Γ.ν x = Γ.ν y := congrArg Subtype.val hxy
    by_contra hne
    exact hx ⟨y, fun h => hne (Subtype.ext h), hν⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := Γ.ν_surjective c
    exact ⟨⟨x, fun hx => hc ((mem_branchPoints_iff Γ x).1 hx)⟩, rfl⟩
  have hf_closed : IsClosedMap f := by
    intro F hF
    rw [isClosed_induced_iff] at hF ⊢
    obtain ⟨K, hK, rfl⟩ := hF
    refine ⟨Γ.ν '' K, Γ.isClosedMap_ν K hK, ?_⟩
    ext ⟨c, hc⟩
    simp only [mem_preimage, mem_image, Subtype.exists]
    constructor
    · rintro ⟨x, hxK, rfl⟩
      have hx : x ∈ Γ.branchPointsᶜ := fun h => hc ((mem_branchPoints_iff Γ x).1 h)
      exact ⟨x, hx, hxK, rfl⟩
    · rintro ⟨x, _, hxK, hxc⟩
      exact ⟨x, hxK, congrArg Subtype.val hxc⟩
  exact Homeomorph.homeomorphOfContinuousClosed (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    hf_cont hf_closed

/-- Pairwise disjoint open neighborhoods around a finite set in a Hausdorff space. -/
theorem exists_pairwiseDisjoint_open_nhds {X : Type} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hS : S.Finite) :
    ∃ W : ↥S → Set X, (∀ b, IsOpen (W b)) ∧ (∀ b, b.1 ∈ W b) ∧
      Pairwise (fun b₁ b₂ => Disjoint (W b₁) (W b₂)) := by
  haveI : Fintype ↥S := hS.fintype
  classical
  have hsep : ∀ b₁ b₂ : ↥S, b₁ ≠ b₂ →
      ∃ U₁ U₂ : Set X, IsOpen U₁ ∧ IsOpen U₂ ∧ b₁.1 ∈ U₁ ∧ b₂.1 ∈ U₂ ∧ Disjoint U₁ U₂ :=
    fun b₁ b₂ hne => t2_separation (fun h => hne (Subtype.ext h))
  let U₁ : ↥S → ↥S → Set X := fun b₁ b₂ =>
    if h : b₁ ≠ b₂ then Classical.choose (hsep b₁ b₂ h) else Set.univ
  let U₂ : ↥S → ↥S → Set X := fun b₁ b₂ =>
    if h : b₁ ≠ b₂ then Classical.choose (Classical.choose_spec (hsep b₁ b₂ h)) else Set.univ
  have hspec : ∀ (b₁ b₂ : ↥S) (h : b₁ ≠ b₂),
      IsOpen (U₁ b₁ b₂) ∧ IsOpen (U₂ b₁ b₂) ∧ b₁.1 ∈ U₁ b₁ b₂ ∧ b₂.1 ∈ U₂ b₁ b₂ ∧
        Disjoint (U₁ b₁ b₂) (U₂ b₁ b₂) := by
    intro b₁ b₂ h
    simp only [U₁, U₂, dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (hsep b₁ b₂ h))
  refine ⟨fun b => (⋂ b', U₁ b b') ∩ (⋂ b', U₂ b' b), ?_, ?_, ?_⟩
  · intro b
    refine (isOpen_iInter_of_finite fun b' => ?_).inter (isOpen_iInter_of_finite fun b' => ?_)
    · by_cases h : b ≠ b'
      · exact (hspec b b' h).1
      · simp only [U₁, dif_neg h]; exact isOpen_univ
    · by_cases h : b' ≠ b
      · exact (hspec b' b h).2.1
      · simp only [U₂, dif_neg h]; exact isOpen_univ
  · intro b
    refine ⟨mem_iInter.2 fun b' => ?_, mem_iInter.2 fun b' => ?_⟩
    · by_cases h : b ≠ b'
      · exact (hspec b b' h).2.2.1
      · simp only [U₁, dif_neg h]; exact mem_univ _
    · by_cases h : b' ≠ b
      · exact (hspec b' b h).2.2.2.1
      · simp only [U₂, dif_neg h]; exact mem_univ _
  · intro b₁ b₂ hne
    refine (hspec b₁ b₂ hne).2.2.2.2.mono ?_ ?_
    · exact inter_subset_left.trans (iInter_subset _ b₂)
    · exact inter_subset_right.trans (iInter_subset _ b₁)

/-- For a nodal curve `Γ`, there exist open neighborhoods `U` of `Γ.branchPoints` and
`V` of `Γ.nodes` with `Γ.ν ⁻¹' V = U`, each deformation retracting onto the corresponding
finite (discrete) set. -/
theorem exists_retract_nhds :
    ∃ (U : Set Γ.N) (V : Set Γ.C),
      IsOpen U ∧ IsOpen V ∧ Γ.branchPoints ⊆ U ∧ Γ.nodes ⊆ V ∧ Γ.ν ⁻¹' V = U ∧
      (∃ (sN : C(↥Γ.branchPoints, ↥U)) (rN : C(↥U, ↥Γ.branchPoints))
        (HN : C(↥U × unitInterval, ↥U)),
        (∀ b, rN (sN b) = b) ∧ (∀ x, HN (x, 0) = x) ∧ (∀ x, HN (x, 1) = sN (rN x))) ∧
      (∃ (sC : C(↥Γ.nodes, ↥V)) (rC : C(↥V, ↥Γ.nodes))
        (HC : C(↥V × unitInterval, ↥V)),
        (∀ z, rC (sC z) = z) ∧ (∀ v, HC (v, 0) = v) ∧ (∀ v, HC (v, 1) = sC (rC v))) := by
  haveI : T2Space Γ.C := Γ.t2Space_C
  haveI : DiscreteTopology ↥Γ.branchPoints := discrete_of_finite_t2 Γ.branchPoints_finite
  haveI : DiscreteTopology ↥Γ.nodes := discrete_of_finite_t2 Γ.nodes_finite
  haveI : Fintype ↥Γ.branchPoints := Γ.branchPoints_finite.fintype
  classical
  obtain ⟨W, hW_open, hW_mem, hW_disj⟩ := exists_pairwiseDisjoint_open_nhds Γ.branchPoints_finite
  -- Shrink each W b to a coordinate ball around b in chartAt ℂ b.1
  have hball : ∀ b : ↥Γ.branchPoints, ∃ r : ℝ, 0 < r ∧
      Metric.ball (chartAt ℂ b.1 b.1) r ⊆ (chartAt ℂ b.1).target ∧
      (chartAt ℂ b.1).symm '' Metric.ball (chartAt ℂ b.1 b.1) r ⊆ W b := by
    intro b
    let e := chartAt ℂ b.1
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' W b) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW_open b)
    have hmem : e b.1 ∈ e.target ∩ e.symm ⁻¹' W b :=
      ⟨e.map_source (mem_chart_source ℂ b.1), by
        simpa [e.left_inv (mem_chart_source ℂ b.1)] using hW_mem b⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO (e b.1) hmem
    refine ⟨r, hr, hsub.trans inter_subset_left, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub hw).2
  let r : ↥Γ.branchPoints → ℝ := fun b => Classical.choose (hball b)
  have hr_pos : ∀ b, 0 < r b := fun b => (Classical.choose_spec (hball b)).1
  have hr_tgt : ∀ b, Metric.ball (chartAt ℂ b.1 b.1) (r b) ⊆ (chartAt ℂ b.1).target :=
    fun b => (Classical.choose_spec (hball b)).2.1
  have hr_W : ∀ b, (chartAt ℂ b.1).symm '' Metric.ball (chartAt ℂ b.1 b.1) (r b) ⊆ W b :=
    fun b => (Classical.choose_spec (hball b)).2.2
  let Ub : ↥Γ.branchPoints → Set Γ.N := fun b =>
    (chartAt ℂ b.1).source ∩ (chartAt ℂ b.1) ⁻¹' Metric.ball (chartAt ℂ b.1 b.1) (r b)
  have hUb_open : ∀ b, IsOpen (Ub b) := fun b =>
    (chartAt ℂ b.1).continuousOn.isOpen_inter_preimage (chartAt ℂ b.1).open_source
      Metric.isOpen_ball
  have hUb_mem : ∀ b, b.1 ∈ Ub b := fun b =>
    ⟨mem_chart_source ℂ b.1, Metric.mem_ball_self (hr_pos b)⟩
  have hUb_sub_W : ∀ b, Ub b ⊆ W b := by
    intro b x ⟨hxs, hxb⟩
    have := hr_W b ⟨chartAt ℂ b.1 x, hxb, rfl⟩
    rwa [(chartAt ℂ b.1).left_inv hxs] at this
  have hUb_disj : Pairwise (fun b₁ b₂ => Disjoint (Ub b₁) (Ub b₂)) :=
    fun b₁ b₂ hne => (hW_disj hne).mono (hUb_sub_W b₁) (hUb_sub_W b₂)
  let U : Set Γ.N := ⋃ b : ↥Γ.branchPoints, Ub b
  let V : Set Γ.C := Γ.ν '' U
  have hU_open : IsOpen U := isOpen_iUnion hUb_open
  have hB_sub_U : Γ.branchPoints ⊆ U := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, hUb_mem ⟨x, hx⟩⟩
  have hpre : Γ.ν ⁻¹' V = U := by
    ext x
    constructor
    · rintro ⟨y, hyU, hyx⟩
      by_cases h : x = y
      · exact h ▸ hyU
      · exact hB_sub_U ⟨y, h, hyx.symm⟩
    · intro hxU
      exact ⟨x, hxU, rfl⟩
  have hV_open : IsOpen V := Γ.isQuotientMap.isOpen_preimage.1 (by rw [hpre]; exact hU_open)
  have hZ_sub_V : Γ.nodes ⊆ V := by
    intro c hc
    obtain ⟨a, ha⟩ := Γ.ν_surjective c
    have haB : a ∈ Γ.branchPoints := (mem_branchPoints_iff Γ a).2 (ha.symm ▸ hc)
    exact ⟨a, hB_sub_U haB, ha⟩
  -- Radial contraction on each Ub b
  let cb : ∀ (b : ↥Γ.branchPoints), Γ.N × unitInterval → ℂ := fun b p =>
    ((1 - (p.2 : ℝ)) : ℂ) * chartAt ℂ b.1 p.1 + ((p.2 : ℝ) : ℂ) * chartAt ℂ b.1 b.1
  have hcb_ball : ∀ (b : ↥Γ.branchPoints) {x : Γ.N} (hx : x ∈ Ub b) (t : unitInterval),
      cb b (x, t) ∈ Metric.ball (chartAt ℂ b.1 b.1) (r b) := by
    intro b x hx t
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : cb b (x, t) - chartAt ℂ b.1 b.1 =
        ((1 - (t : ℝ) : ℝ) : ℂ) * (chartAt ℂ b.1 x - chartAt ℂ b.1 b.1) := by
      dsimp only [cb]
      push_cast
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
    calc (1 - (t : ℝ)) * ‖chartAt ℂ b.1 x - chartAt ℂ b.1 b.1‖
        ≤ 1 * ‖chartAt ℂ b.1 x - chartAt ℂ b.1 b.1‖ := by
          gcongr; linarith [t.2.1]
      _ = dist (chartAt ℂ b.1 x) (chartAt ℂ b.1 b.1) := by rw [one_mul, dist_eq_norm]
      _ < r b := hx.2
  let hb : ∀ (b : ↥Γ.branchPoints), Γ.N × unitInterval → Γ.N := fun b p =>
    (chartAt ℂ b.1).symm (cb b p)
  have hhb_mem : ∀ (b : ↥Γ.branchPoints) {x : Γ.N} (hx : x ∈ Ub b) (t : unitInterval),
      hb b (x, t) ∈ Ub b := by
    intro b x hx t
    have hball' := hcb_ball b hx t
    have htgt := hr_tgt b hball'
    refine ⟨(chartAt ℂ b.1).map_target htgt, ?_⟩
    rw [mem_preimage, (chartAt ℂ b.1).right_inv htgt]
    exact hball'
  -- Retraction rN : U → branchPoints and homotopy HN : U × I → U
  have hex_b : ∀ x : ↥U, ∃ b : ↥Γ.branchPoints, x.1 ∈ Ub b := fun x => mem_iUnion.1 x.2
  let rN_fun : ↥U → ↥Γ.branchPoints := fun x => Classical.choose (hex_b x)
  have hrN_mem : ∀ x : ↥U, x.1 ∈ Ub (rN_fun x) := fun x => Classical.choose_spec (hex_b x)
  have hrN_eq : ∀ (x : ↥U) (b : ↥Γ.branchPoints), x.1 ∈ Ub b → rN_fun x = b := by
    intro x b hxb
    by_contra hne
    exact Set.disjoint_left.1 (hUb_disj hne) (hrN_mem x) hxb
  have hrN_cont : Continuous rN_fun := by
    rw [continuous_def]
    intro S _
    have hEq : rN_fun ⁻¹' S = ⋃ b ∈ S, Subtype.val ⁻¹' Ub b := by
      ext x
      simp only [mem_preimage, mem_iUnion]
      constructor
      · intro hx; exact ⟨rN_fun x, hx, hrN_mem x⟩
      · rintro ⟨b, hbS, hxb⟩; rwa [hrN_eq x b hxb]
    rw [hEq]
    exact isOpen_biUnion fun b _ => (hUb_open b).preimage continuous_subtype_val
  let rN : C(↥U, ↥Γ.branchPoints) := ⟨rN_fun, hrN_cont⟩
  let sN : C(↥Γ.branchPoints, ↥U) := ⟨fun b => ⟨b.1, hB_sub_U b.2⟩, continuous_of_discreteTopology⟩
  have hrNsN : ∀ b : ↥Γ.branchPoints, rN (sN b) = b := fun b => hrN_eq (sN b) b (hUb_mem b)
  let HN_fun : ↥U × unitInterval → ↥U := fun p =>
    ⟨hb (rN_fun p.1) (p.1.1, p.2), mem_iUnion.2 ⟨rN_fun p.1, hhb_mem (rN_fun p.1) (hrN_mem p.1) p.2⟩⟩
  have hHN_cont : Continuous HN_fun := by
    refine continuous_induced_rng.2 ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨x, t⟩
    let b := rN_fun x
    let O : Set (↥U × unitInterval) := (Subtype.val ⁻¹' Ub b) ×ˢ Set.univ
    have hO_open : IsOpen O := ((hUb_open b).preimage continuous_subtype_val).prod isOpen_univ
    have hO_mem : (x, t) ∈ O := ⟨hrN_mem x, mem_univ t⟩
    have hcb_cont : ContinuousOn (fun p : ↥U × unitInterval => cb b (p.1.1, p.2)) O := by
      have he_cont : ContinuousOn (fun p : ↥U × unitInterval => chartAt ℂ b.1 p.1.1) O :=
        (chartAt ℂ b.1).continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
          (fun p hp => hp.1.1)
      have ht_cont : ContinuousOn (fun p : ↥U × unitInterval => ((p.2 : ℝ) : ℂ)) O :=
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
      have h1t_cont : ContinuousOn (fun p : ↥U × unitInterval => ((1 - (p.2 : ℝ)) : ℂ)) O := by
        simpa [Complex.ofReal_sub, Complex.ofReal_one] using
          (continuousOn_const (c := (1 : ℂ))).sub ht_cont
      exact (h1t_cont.mul he_cont).add (ht_cont.mul continuousOn_const)
    have hhb_cont : ContinuousOn (fun p : ↥U × unitInterval => hb b (p.1.1, p.2)) O :=
      (chartAt ℂ b.1).continuousOn_symm.comp hcb_cont (fun p hp => hr_tgt b (hcb_ball b hp.1 p.2))
    have hloc : ContinuousAt (fun p : ↥U × unitInterval => hb b (p.1.1, p.2)) (x, t) :=
      hhb_cont.continuousAt (hO_open.mem_nhds hO_mem)
    have heq : (fun p : ↥U × unitInterval => (HN_fun p).1) =ᶠ[𝓝 (x, t)]
        (fun p : ↥U × unitInterval => hb b (p.1.1, p.2)) := by
      filter_upwards [hO_open.mem_nhds hO_mem] with p hp
      change hb (rN_fun p.1) (p.1.1, p.2) = hb b (p.1.1, p.2)
      rw [hrN_eq p.1 b hp.1]
    exact hloc.congr heq.symm
  let HN : C(↥U × unitInterval, ↥U) := ⟨HN_fun, hHN_cont⟩
  have hHN0 : ∀ x : ↥U, HN (x, 0) = x := by
    intro x
    apply Subtype.ext
    change (chartAt ℂ (rN_fun x).1).symm
      (((1 - (0 : ℝ)) : ℂ) * chartAt ℂ (rN_fun x).1 x.1 +
        ((0 : ℝ) : ℂ) * chartAt ℂ (rN_fun x).1 (rN_fun x).1) = x.1
    simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ (rN_fun x).1).left_inv (hrN_mem x).1
  have hHN1 : ∀ x : ↥U, HN (x, 1) = sN (rN x) := by
    intro x
    apply Subtype.ext
    change (chartAt ℂ (rN_fun x).1).symm
      (((1 - (1 : ℝ)) : ℂ) * chartAt ℂ (rN_fun x).1 x.1 +
        ((1 : ℝ) : ℂ) * chartAt ℂ (rN_fun x).1 (rN_fun x).1) = (rN_fun x).1
    simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add]
    exact (chartAt ℂ (rN_fun x).1).left_inv (mem_chart_source ℂ (rN_fun x).1)
  have hHN_fix : ∀ (b : ↥Γ.branchPoints) (t : unitInterval), HN (sN b, t) = sN b := by
    intro b t
    apply Subtype.ext
    have hrb : rN_fun (sN b) = b := hrNsN b
    change hb (rN_fun (sN b)) (b.1, t) = b.1
    rw [hrb]
    change (chartAt ℂ b.1).symm
      (((1 - (t : ℝ)) : ℂ) * chartAt ℂ b.1 b.1 + ((t : ℝ) : ℂ) * chartAt ℂ b.1 b.1) = b.1
    have hsum : ((1 - (t : ℝ)) : ℂ) * chartAt ℂ b.1 b.1 + ((t : ℝ) : ℂ) * chartAt ℂ b.1 b.1 =
        chartAt ℂ b.1 b.1 := by
      push_cast; ring
    rw [hsum]
    exact (chartAt ℂ b.1).left_inv (mem_chart_source ℂ b.1)
  -- Restricted map νU : U → V (surjective, continuous, closed)
  let νU : C(↥U, ↥V) :=
    ⟨fun x => ⟨Γ.ν x.1, ⟨x.1, x.2, rfl⟩⟩,
      (Γ.isQuotientMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hνU_surj : Function.Surjective νU := by
    rintro ⟨c, x, hxU, rfl⟩
    exact ⟨⟨x, hxU⟩, rfl⟩
  have hνU_closed : IsClosedMap νU := by
    intro F hF
    rw [isClosed_induced_iff] at hF ⊢
    obtain ⟨K, hK, rfl⟩ := hF
    refine ⟨Γ.ν '' K, Γ.isClosedMap_ν K hK, ?_⟩
    ext ⟨c, hcV⟩
    simp only [mem_preimage, mem_image, Subtype.exists]
    constructor
    · rintro ⟨x, hxK, rfl⟩
      have hxU : x ∈ U := hpre ▸ hcV
      exact ⟨x, hxU, hxK, rfl⟩
    · rintro ⟨x, _, hxK, hxc⟩
      exact ⟨x, hxK, congrArg Subtype.val hxc⟩
  -- Descend rN and HN to V
  have hrC_welldef : ∀ x₁ x₂ : ↥U, νU x₁ = νU x₂ → Γ.ν (rN x₁).1 = Γ.ν (rN x₂).1 := by
    intro x₁ x₂ h
    have hν : Γ.ν x₁.1 = Γ.ν x₂.1 := congrArg Subtype.val h
    by_cases h12 : x₁ = x₂
    · rw [h12]
    · have hx₁B : x₁.1 ∈ Γ.branchPoints := ⟨x₂.1, fun e => h12 (Subtype.ext e), hν⟩
      have hx₂B : x₂.1 ∈ Γ.branchPoints := ⟨x₁.1, fun e => h12 (Subtype.ext e.symm), hν.symm⟩
      have e1 : rN x₁ = ⟨x₁.1, hx₁B⟩ := hrNsN ⟨x₁.1, hx₁B⟩
      have e2 : rN x₂ = ⟨x₂.1, hx₂B⟩ := hrNsN ⟨x₂.1, hx₂B⟩
      rw [e1, e2]
      exact hν
  have hHC_welldef : ∀ (x₁ x₂ : ↥U) (t : unitInterval),
      νU x₁ = νU x₂ → νU (HN (x₁, t)) = νU (HN (x₂, t)) := by
    intro x₁ x₂ t h
    have hν : Γ.ν x₁.1 = Γ.ν x₂.1 := congrArg Subtype.val h
    by_cases h12 : x₁ = x₂
    · rw [h12]
    · have hx₁B : x₁.1 ∈ Γ.branchPoints := ⟨x₂.1, fun e => h12 (Subtype.ext e), hν⟩
      have hx₂B : x₂.1 ∈ Γ.branchPoints := ⟨x₁.1, fun e => h12 (Subtype.ext e.symm), hν.symm⟩
      have e1 : HN (x₁, t) = x₁ := hHN_fix ⟨x₁.1, hx₁B⟩ t
      have e2 : HN (x₂, t) = x₂ := hHN_fix ⟨x₂.1, hx₂B⟩ t
      rw [e1, e2, h]
  let liftV : ↥V → ↥U := fun v => Classical.choose (hνU_surj v)
  have hliftV : ∀ v : ↥V, νU (liftV v) = v := fun v => Classical.choose_spec (hνU_surj v)
  let rC_fun : ↥V → ↥Γ.nodes := fun v =>
    ⟨Γ.ν (rN (liftV v)).1, (mem_branchPoints_iff Γ _).1 (rN (liftV v)).2⟩
  have hrC_comp : ∀ x : ↥U, rC_fun (νU x) =
      ⟨Γ.ν (rN x).1, (mem_branchPoints_iff Γ _).1 (rN x).2⟩ := fun x =>
    Subtype.ext (hrC_welldef (liftV (νU x)) x (hliftV (νU x)))
  have hrC_cont : Continuous rC_fun := by
    rw [continuous_def]
    intro S _
    have hpre_open : IsOpen (νU ⁻¹' (rC_fun ⁻¹' S)) := by
      have hcomp_cont : Continuous (rC_fun ∘ νU) := by
        have hEq : rC_fun ∘ νU = fun x =>
            ⟨Γ.ν (rN x).1, (mem_branchPoints_iff Γ _).1 (rN x).2⟩ :=
          funext hrC_comp
        rw [hEq]
        exact (continuous_of_discreteTopology (f := fun b : ↥Γ.branchPoints =>
          (⟨Γ.ν b.1, (mem_branchPoints_iff Γ b.1).1 b.2⟩ : ↥Γ.nodes))).comp rN.continuous
      exact isOpen_discrete S |>.preimage hcomp_cont
    have hcl : IsClosed (νU '' (νU ⁻¹' (rC_fun ⁻¹' S))ᶜ) :=
      hνU_closed _ hpre_open.isClosed_compl
    have hEq : rC_fun ⁻¹' S = (νU '' (νU ⁻¹' (rC_fun ⁻¹' S))ᶜ)ᶜ := by
      ext v
      obtain ⟨x, rfl⟩ := hνU_surj v
      simp only [mem_compl_iff, mem_image, mem_preimage, not_exists, not_and]
      constructor
      · intro hx y hy hxy
        exact hy (by rwa [hxy])
      · intro h
        by_contra hx
        exact h x hx rfl
    rw [hEq]
    exact hcl.isOpen_compl
  let rC : C(↥V, ↥Γ.nodes) := ⟨rC_fun, hrC_cont⟩
  let sC : C(↥Γ.nodes, ↥V) := ⟨fun z => ⟨z.1, hZ_sub_V z.2⟩, continuous_of_discreteTopology⟩
  have hrCsC : ∀ z : ↥Γ.nodes, rC (sC z) = z := by
    intro z
    obtain ⟨a, ha⟩ := Γ.ν_surjective z.1
    have haB : a ∈ Γ.branchPoints := (mem_branchPoints_iff Γ a).2 (ha.symm ▸ z.2)
    have hνa : νU (sN ⟨a, haB⟩) = sC z := Subtype.ext ha
    rw [← hνa]
    apply Subtype.ext
    change (rC_fun (νU (sN ⟨a, haB⟩))).1 = z.1
    rw [hrC_comp, hrNsN]
    exact ha
  let HC_fun : ↥V × unitInterval → ↥V := fun p => νU (HN (liftV p.1, p.2))
  have hHC_comp : ∀ (x : ↥U) (t : unitInterval), HC_fun (νU x, t) = νU (HN (x, t)) :=
    fun x t => hHC_welldef (liftV (νU x)) x t (hliftV (νU x))
  have hHC_cont : Continuous HC_fun := by
    rw [continuous_def]
    intro O hO
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v₀, t₀⟩ hmem
    have hfib_fin : (νU ⁻¹' {v₀}).Finite := by
      have hsub : Subtype.val '' (νU ⁻¹' {v₀}) ⊆ Γ.ν ⁻¹' {v₀.1} := by
        rintro _ ⟨x, hx, rfl⟩
        exact congrArg Subtype.val hx
      exact ((Γ.fibre_finite v₀.1).subset hsub).of_finite_image Subtype.val_injective.injOn
    have hopen_pre : IsOpen ((fun p : ↥U × unitInterval => νU (HN p)) ⁻¹' O) :=
      hO.preimage (νU.continuous.comp HN.continuous)
    have hbox : ∀ x : ↥U, x ∈ νU ⁻¹' {v₀} →
        ∃ (Ax : Set ↥U) (Ix : Set unitInterval),
          IsOpen Ax ∧ IsOpen Ix ∧ x ∈ Ax ∧ t₀ ∈ Ix ∧
          Ax ×ˢ Ix ⊆ (fun p : ↥U × unitInterval => νU (HN p)) ⁻¹' O := by
      intro x hx
      have hx' : (x, t₀) ∈ (fun p : ↥U × unitInterval => νU (HN p)) ⁻¹' O := by
        show νU (HN (x, t₀)) ∈ O
        have hv : νU x = v₀ := hx
        rw [← hHC_comp x t₀, hv]
        exact hmem
      exact isOpen_prod_iff.1 hopen_pre x t₀ hx'
    let Ax : ↥(νU ⁻¹' {v₀}) → Set ↥U := fun x => Classical.choose (hbox x.1 x.2)
    let Ix : ↥(νU ⁻¹' {v₀}) → Set unitInterval :=
      fun x => Classical.choose (Classical.choose_spec (hbox x.1 x.2))
    have hbox_spec : ∀ x : ↥(νU ⁻¹' {v₀}),
        IsOpen (Ax x) ∧ IsOpen (Ix x) ∧ x.1 ∈ Ax x ∧ t₀ ∈ Ix x ∧
          Ax x ×ˢ Ix x ⊆ (fun p : ↥U × unitInterval => νU (HN p)) ⁻¹' O :=
      fun x => Classical.choose_spec (Classical.choose_spec (hbox x.1 x.2))
    haveI : Finite ↥(νU ⁻¹' {v₀}) := hfib_fin.to_subtype
    let A : Set ↥U := ⋃ x : ↥(νU ⁻¹' {v₀}), Ax x
    let I₀ : Set unitInterval := ⋂ x : ↥(νU ⁻¹' {v₀}), Ix x
    have hA_open : IsOpen A := isOpen_iUnion fun x => (hbox_spec x).1
    have hI₀_open : IsOpen I₀ := isOpen_iInter_of_finite fun x => (hbox_spec x).2.1
    have ht₀_I₀ : t₀ ∈ I₀ := mem_iInter.2 fun x => (hbox_spec x).2.2.2.1
    let V₀ : Set ↥V := (νU '' Aᶜ)ᶜ
    have hV₀_open : IsOpen V₀ := (hνU_closed _ hA_open.isClosed_compl).isOpen_compl
    have hv₀_V₀ : v₀ ∈ V₀ := by
      rintro ⟨x, hxA, hxv⟩
      exact hxA (mem_iUnion.2 ⟨⟨x, hxv⟩, (hbox_spec ⟨x, hxv⟩).2.2.1⟩)
    refine mem_nhds_iff.2 ⟨V₀ ×ˢ I₀, ?_, hV₀_open.prod hI₀_open, ⟨hv₀_V₀, ht₀_I₀⟩⟩
    rintro ⟨v, t⟩ ⟨hv, ht⟩
    obtain ⟨x, rfl⟩ := hνU_surj v
    have hxA : x ∈ A := by
      by_contra hx
      exact hv ⟨x, hx, rfl⟩
    obtain ⟨x₀, hx₀⟩ := mem_iUnion.1 hxA
    have ht' : t ∈ Ix x₀ := mem_iInter.1 ht x₀
    show HC_fun (νU x, t) ∈ O
    rw [hHC_comp]
    exact (hbox_spec x₀).2.2.2.2 ⟨hx₀, ht'⟩
  let HC : C(↥V × unitInterval, ↥V) := ⟨HC_fun, hHC_cont⟩
  have hHC0 : ∀ v : ↥V, HC (v, 0) = v := fun v => by
    obtain ⟨x, rfl⟩ := hνU_surj v
    change HC_fun (νU x, 0) = νU x
    rw [hHC_comp, hHN0]
  have hHC1 : ∀ v : ↥V, HC (v, 1) = sC (rC v) := fun v => by
    obtain ⟨x, rfl⟩ := hνU_surj v
    change HC_fun (νU x, 1) = sC (rC (νU x))
    rw [hHC_comp, hHN1]
    apply Subtype.ext
    change Γ.ν (rN x).1 = (rC_fun (νU x)).1
    rw [hrC_comp]
  exact ⟨U, V, hU_open, hV_open, hB_sub_U, hZ_sub_V, hpre,
    ⟨sN, rN, HN, hrNsN, hHN0, hHN1⟩, ⟨sC, rC, HC, hrCsC, hHC0, hHC1⟩⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing

end

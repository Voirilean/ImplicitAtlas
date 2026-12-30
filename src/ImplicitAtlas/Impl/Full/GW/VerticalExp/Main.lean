import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# A local addition on a closed manifold

For a compact Hausdorff smooth manifold `X` modelled on a finite dimensional real vector space `V`
we construct `exp x : T_x X → X` which is based (`exp x 0 = x`), smooth near the zero section of
the tangent bundle, and whose fibre derivative at the origin is the identity.

The map is obtained by composing finitely many chart translations, weighted by a smooth partition
of unity subordinate to a finite chart cover.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

namespace ImplicitAtlas.Full.GW.Vertical

namespace LocalAddition

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]

open Classical in
/-- Translation by `w` in the chart `χ`, whenever this makes sense, and the identity otherwise. -/
noncomputable def step (χ : PartialHomeomorph X V) (y : X) (w : V) : X :=
  if y ∈ χ.source ∧ χ y + w ∈ χ.target then χ.symm (χ y + w) else y

omit [NormedSpace ℝ V] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X] in
lemma step_zero (χ : PartialHomeomorph X V) (y : X) : step χ y (0 : V) = y := by
  unfold step
  split_ifs with h
  · rw [add_zero, χ.left_inv h.1]
  · rfl

omit [NormedSpace ℝ V] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X] in
lemma step_of_mem (χ : PartialHomeomorph X V) {y : X} {w : V} (hy : y ∈ χ.source)
    (hw : χ y + w ∈ χ.target) : step χ y w = χ.symm (χ y + w) := by
  unfold step
  rw [if_pos ⟨hy, hw⟩]

variable {ι : Type} (a : ι → X) (ρ : ι → X → ℝ)

/-- The weighted chart increment of a tangent vector. -/
noncomputable def incr (i : ι) (t : TangentBundle 𝓘(ℝ, V) X) : V :=
  ρ i t.1 • (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (a i) t).2

/-- Successive chart translations of the base point of a tangent vector. -/
noncomputable def walk : List ι → TangentBundle 𝓘(ℝ, V) X → X
  | [], t => t.1
  | i :: l, t => step (chartAt V (a i)) (walk l t) (incr a ρ i t)

lemma walk_nil (t : TangentBundle 𝓘(ℝ, V) X) : walk a ρ [] t = t.1 := rfl

lemma walk_cons (i : ι) (l : List ι) (t : TangentBundle 𝓘(ℝ, V) X) :
    walk a ρ (i :: l) t = step (chartAt V (a i)) (walk a ρ l t) (incr a ρ i t) := rfl

lemma triv_zero (b x : X) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) b (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).2 = 0 := by
  rw [TangentBundle.trivializationAt_apply]
  exact ContinuousLinearMap.map_zero _

lemma incr_zero (i : ι) (x : X) :
    incr a ρ i (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) = 0 := by
  unfold incr
  rw [triv_zero, smul_zero]

lemma walk_zero (l : List ι) (x : X) :
    walk a ρ l (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [walk_cons, incr_zero, step_zero, ih]

lemma exists_smooth (hρs : ∀ i, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (ρ i))
    (hρsub : ∀ i, tsupport (ρ i) ⊆ (chartAt V (a i)).source) (l : List ι) :
    ∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
      (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O) ∧
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞ (walk a ρ l) O := by
  induction l with
  | nil =>
    exact ⟨univ, isOpen_univ, fun _ => mem_univ _, Bundle.contMDiffOn_proj (TangentSpace 𝓘(ℝ, V))⟩
  | cons i l ih =>
    obtain ⟨O, hO, h0, hs⟩ := ih
    have key : ∀ x : X, ∃ N : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen N ∧
        (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ N ∧
        ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞ (walk a ρ (i :: l)) N := by
      intro x
      have hproj : Continuous (fun t : TangentBundle 𝓘(ℝ, V) X => t.1) :=
        FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V))
      by_cases hx : x ∈ (chartAt V (a i)).source
      · set χ := chartAt V (a i) with hχ
        set N₁ := O ∩ walk a ρ l ⁻¹' χ.source with hN₁
        have hN₁o : IsOpen N₁ := hs.continuousOn.isOpen_inter_preimage hO χ.open_source
        set N₂ := N₁ ∩ (fun t : TangentBundle 𝓘(ℝ, V) X => t.1) ⁻¹' χ.source with hN₂
        have hN₂o : IsOpen N₂ := hN₁o.inter (χ.open_source.preimage hproj)
        have hw : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞ (incr a ρ i) N₂ := by
          have h1 : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ) ∞
              (fun t : TangentBundle 𝓘(ℝ, V) X => ρ i t.1) N₂ :=
            ((hρs i).comp (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, V)))).contMDiffOn
          have h2 : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
              (fun t : TangentBundle 𝓘(ℝ, V) X =>
                (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (a i) t).2) N₂ := by
            have he := Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞)
              (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (a i))
            exact (contMDiff_snd.comp_contMDiffOn he).mono fun t ht => ht.2
          exact h1.smul h2
        have hc : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
            (fun t => χ (walk a ρ l t) + incr a ρ i t) N₂ := by
          have hχs : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ χ χ.source := contMDiffOn_chart
          exact (hχs.comp (hs.mono fun t ht => ht.1.1) fun t ht => ht.1.2).add hw
        set N := N₂ ∩ (fun t => χ (walk a ρ l t) + incr a ρ i t) ⁻¹' χ.target with hN
        have hNo : IsOpen N := hc.continuousOn.isOpen_inter_preimage hN₂o χ.open_target
        refine ⟨N, hNo, ?_, ?_⟩
        · have hz : walk a ρ l (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) = x := walk_zero a ρ l x
          refine ⟨⟨⟨h0 x, ?_⟩, hx⟩, ?_⟩
          · show walk a ρ l _ ∈ χ.source
            rw [hz]; exact hx
          · show χ (walk a ρ l _) + incr a ρ i _ ∈ χ.target
            rw [hz, incr_zero, add_zero]
            exact χ.map_source hx
        · have hsym : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ χ.symm χ.target := contMDiffOn_chart_symm
          refine (hsym.comp (hc.mono fun t ht => ht.1) fun t ht => ht.2).congr fun t ht => ?_
          rw [walk_cons]
          exact step_of_mem χ ht.1.1.2 ht.2
      · set N := O ∩ (fun t : TangentBundle 𝓘(ℝ, V) X => t.1) ⁻¹' (tsupport (ρ i))ᶜ with hN
        have hNo : IsOpen N :=
          hO.inter ((isClosed_tsupport (ρ i)).isOpen_compl.preimage hproj)
        refine ⟨N, hNo, ⟨h0 x, fun h => hx (hρsub i h)⟩, ?_⟩
        refine (hs.mono fun t ht => ht.1).congr fun t ht => ?_
        have hρ0 : ρ i t.1 = 0 := image_eq_zero_of_nmem_tsupport ht.2
        have hw : incr a ρ i t = 0 := by
          unfold incr
          rw [hρ0, zero_smul]
        rw [walk_cons, hw, step_zero]
    choose N hN hxN hsN using key
    refine ⟨⋃ x, N x, isOpen_iUnion hN, fun x => mem_iUnion.2 ⟨x, hxN x⟩, ?_⟩
    intro p hp
    obtain ⟨x, hx⟩ := mem_iUnion.1 hp
    exact ((hsN x).contMDiffAt ((hN x).mem_nhds hx)).contMDiffWithinAt

/-- Transition maps between charts are differentiable. -/
lemma transition_differentiableAt (b c : X) {x : X} (hb : x ∈ (chartAt V b).source)
    (hc : x ∈ (chartAt V c).source) :
    DifferentiableAt ℝ (chartAt V c ∘ (chartAt V b).symm) (chartAt V b x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V b).symm (chartAt V b x) := by
    have h : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V b).symm (chartAt V b).target :=
      contMDiffOn_chart_symm
    exact h.contMDiffAt ((chartAt V b).open_target.mem_nhds ((chartAt V b).map_source hb))
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V c)
      ((chartAt V b).symm (chartAt V b x)) := by
    rw [(chartAt V b).left_inv hb]
    have h : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V c) (chartAt V c).source :=
      contMDiffOn_chart
    exact h.contMDiffAt ((chartAt V c).open_source.mem_nhds hc)
  exact (h2.comp _ h1).contDiffAt.differentiableAt (mod_cast le_top)

lemma triv_apply (b x : X) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) b (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X)).2 =
      fderiv ℝ (chartAt V b ∘ (chartAt V x).symm) (chartAt V x x) v := by
  rw [TangentBundle.trivializationAt_apply, ← fderivWithin_univ]
  simp only [modelWithCornersSelf_coe, range_id]
  rfl

lemma continuous_fibre {f : TangentBundle 𝓘(ℝ, V) X → X} {O : Set (TangentBundle 𝓘(ℝ, V) X)}
    (hO : IsOpen O) (h0 : ∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O)
    (hf : ContinuousOn f O) (x : X) :
    ContinuousAt (fun w : V => f (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)) 0 := by
  have hmk : Continuous (fun w : V => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)) :=
    FiberBundle.continuous_totalSpaceMk V (TangentSpace 𝓘(ℝ, V)) x
  exact ContinuousAt.comp (g := f) (hf.continuousAt (hO.mem_nhds (h0 x))) hmk.continuousAt

lemma hasFDerivAt_walk (hρs : ∀ i, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (ρ i))
    (hρsub : ∀ i, tsupport (ρ i) ⊆ (chartAt V (a i)).source) (x : X) (l : List ι) :
    HasFDerivAt (fun w : V => chartAt V x (walk a ρ l (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)))
      ((l.map fun i => ρ i x).sum • ContinuousLinearMap.id ℝ V) 0 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_smul]
    exact hasFDerivAt_const (chartAt V x x) (0 : V)
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x ∈ (chartAt V (a i)).source
    · set χ := chartAt V (a i) with hχ
      set ψ := chartAt V x with hψ
      have hxψ : x ∈ ψ.source := mem_chart_source V x
      set c := (l.map fun i => ρ i x).sum with hc
      set T : V → V := χ ∘ ψ.symm with hT
      set S : V → V := ψ ∘ χ.symm with hS
      set L := fderiv ℝ T (ψ x) with hL
      set M := fderiv ℝ S (χ x) with hM
      have hTd : HasFDerivAt T L (ψ x) :=
        (transition_differentiableAt x (a i) hxψ hx).hasFDerivAt
      have hSd : HasFDerivAt S M (χ x) :=
        (transition_differentiableAt (a i) x hx hxψ).hasFDerivAt
      have hTx : T (ψ x) = χ x := by
        show χ (ψ.symm (ψ x)) = χ x
        rw [ψ.left_inv hxψ]
      have hML : M.comp L = ContinuousLinearMap.id ℝ V := by
        have h1 : HasFDerivAt (S ∘ T) (M.comp L) (ψ x) := by
          have hSd' : HasFDerivAt S M (T (ψ x)) := by rw [hTx]; exact hSd
          exact hSd'.comp (ψ x) hTd
        have h2 : S ∘ T =ᶠ[𝓝 (ψ x)] id := by
          have hn1 : ψ.target ∈ 𝓝 (ψ x) := ψ.open_target.mem_nhds (ψ.map_source hxψ)
          have hn2 : ψ.symm ⁻¹' χ.source ∈ 𝓝 (ψ x) := by
            refine (ψ.continuousAt_symm (ψ.map_source hxψ)).preimage_mem_nhds ?_
            rw [ψ.left_inv hxψ]
            exact χ.open_source.mem_nhds hx
          filter_upwards [hn1, hn2] with z hz1 hz2
          show ψ (χ.symm (χ (ψ.symm z))) = z
          rw [χ.left_inv hz2, ψ.right_inv hz1]
        exact h1.unique ((hasFDerivAt_id (ψ x)).congr_of_eventuallyEq h2)
      obtain ⟨O, hO, h0, hs⟩ := exists_smooth a ρ hρs hρsub l
      set y : V → X := fun w => walk a ρ l (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X) with hy
      have hy0 : y 0 = x := walk_zero a ρ l x
      have hyc : ContinuousAt y 0 := continuous_fibre hO h0 hs.continuousOn x
      set G : V → V := fun w => ψ (y w) with hG
      have hGd : HasFDerivAt G (c • ContinuousLinearMap.id ℝ V) 0 := ih
      have hG0 : G 0 = ψ x := by rw [hG]; dsimp only; rw [hy0]
      set H : V → V := fun w => T (G w) + ρ i x • L w with hH
      have hHd : HasFDerivAt H ((c + ρ i x) • L) 0 := by
        have hTd' : HasFDerivAt T L (G 0) := by rw [hG0]; exact hTd
        have h1 := hTd'.comp (0 : V) hGd
        have h2 : HasFDerivAt (fun w : V => ρ i x • L w) (ρ i x • L) 0 :=
          (L.hasFDerivAt).const_smul (ρ i x)
        have h3 := h1.add h2
        have e : L.comp (c • ContinuousLinearMap.id ℝ V) + ρ i x • L = (c + ρ i x) • L := by
          ext v
          simp [add_smul]
        rw [e] at h3
        exact h3
      have hH0 : H 0 = χ x := by
        rw [hH]; dsimp only; rw [hG0, hTx, map_zero, smul_zero, add_zero]
      have hF : HasFDerivAt (S ∘ H) ((ρ i x + c) • ContinuousLinearMap.id ℝ V) 0 := by
        have hSd' : HasFDerivAt S M (H 0) := by rw [hH0]; exact hSd
        have h1 := hSd'.comp (0 : V) hHd
        have e : M.comp ((c + ρ i x) • L) = (ρ i x + c) • ContinuousLinearMap.id ℝ V := by
          rw [ContinuousLinearMap.comp_smul, hML, add_comm]
        rw [e] at h1
        exact h1
      refine hF.congr_of_eventuallyEq ?_
      have hyψ : ∀ᶠ w in 𝓝 (0 : V), y w ∈ ψ.source := by
        refine hyc.preimage_mem_nhds ?_
        rw [hy0]
        exact ψ.open_source.mem_nhds hxψ
      have hyχ : ∀ᶠ w in 𝓝 (0 : V), y w ∈ χ.source := by
        refine hyc.preimage_mem_nhds ?_
        rw [hy0]
        exact χ.open_source.mem_nhds hx
      have hHt : ∀ᶠ w in 𝓝 (0 : V), H w ∈ χ.target := by
        refine hHd.continuousAt.preimage_mem_nhds ?_
        rw [hH0]
        exact χ.open_target.mem_nhds (χ.map_source hx)
      filter_upwards [hyψ, hyχ, hHt] with w h1 h2 h3
      have hTG : T (G w) = χ (y w) := by
        show χ (ψ.symm (ψ (y w))) = χ (y w)
        rw [ψ.left_inv h1]
      have hw : incr a ρ i (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X) = ρ i x • L w := by
        unfold incr
        rw [triv_apply]
      have hHw : H w = χ (y w) + ρ i x • L w := by rw [hH]; dsimp only; rw [hTG]
      show ψ (walk a ρ (i :: l) ⟨x, w⟩) = ψ (χ.symm (H w))
      rw [walk_cons, hw, hHw]
      rw [hHw] at h3
      exact congrArg ψ (step_of_mem χ h2 h3)
    · have hρ0 : ρ i x = 0 := image_eq_zero_of_nmem_tsupport fun h => hx (hρsub i h)
      have hfun : (fun w : V => chartAt V x (walk a ρ (i :: l) (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)))
          = fun w : V => chartAt V x (walk a ρ l (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)) := by
        funext w
        have hw : incr a ρ i (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X) = 0 := by
          unfold incr
          rw [hρ0, zero_smul]
        rw [walk_cons, hw, step_zero]
      rw [hfun, hρ0, zero_add]
      exact ih

end LocalAddition

open LocalAddition in
/-- A closed manifold admits a smooth local addition with identity fibre derivative. -/
theorem exists_localAddition
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    [CompactSpace X] [T2Space X] :
    ∃ exp : ∀ x : X, TangentSpace 𝓘(ℝ, V) x → X,
      (∀ x, exp x 0 = x) ∧
      (∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
        (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O) ∧
        ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
          (fun t : TangentBundle 𝓘(ℝ, V) X => exp t.1 t.2) O) ∧
      ∀ x v, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => exp x w) 0 v = (v : V) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (chartAt V x).source) (fun x => (chartAt V x).open_source)
    (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source V x⟩)
  have hcov : (univ : Set X) ⊆ ⋃ i : s, (chartAt V (i : X)).source := by
    intro y hy
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 (hs hy)
    exact mem_iUnion.2 ⟨⟨b, hb⟩, hyb⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) isClosed_univ
    (fun i : s => (chartAt V (i : X)).source) (fun i => (chartAt V (i : X)).open_source) hcov
  set a : s → X := fun i => (i : X) with ha
  set ρ : s → X → ℝ := fun i x => f i x with hρ
  have hρs : ∀ i, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (ρ i) := fun i => (f i).contMDiff
  have hρsub : ∀ i, tsupport (ρ i) ⊆ (chartAt V (a i)).source := fun i => hf i
  set l : List s := (Finset.univ : Finset s).toList with hl
  have hsum : ∀ x : X, (l.map fun i => ρ i x).sum = 1 := by
    intro x
    rw [hl, Finset.sum_to_list]
    have h := f.sum_eq_one (mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at h
  obtain ⟨O, hO, h0, hsm⟩ := exists_smooth a ρ hρs hρsub l
  refine ⟨fun x v => walk a ρ l (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X),
    fun x => walk_zero a ρ l x, ⟨O, hO, h0, hsm⟩, fun x v => ?_⟩
  have hD : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V)
      (fun w : V => walk a ρ l (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)) (0 : V)
      (ContinuousLinearMap.id ℝ V) := by
    refine ⟨continuous_fibre hO h0 hsm.continuousOn x, ?_⟩
    have hd := hasFDerivAt_walk a ρ hρs hρsub x l
    rw [hsum x, one_smul] at hd
    have hz : walk a ρ l (⟨x, (0 : V)⟩ : TangentBundle 𝓘(ℝ, V) X) = x := walk_zero a ρ l x
    refine (hd.hasFDerivWithinAt (s := range (𝓘(ℝ, V)))).congr_of_eventuallyEq ?_ ?_
    · refine Filter.Eventually.of_forall fun w => ?_
      simp only [writtenInExtChartAt, hz, mfld_simps]
    · simp only [writtenInExtChartAt, hz, mfld_simps]
  rw [hD.mfderiv]
  rfl

end ImplicitAtlas.Full.GW.Vertical

import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointGenus

/-! Marked normalized attachment with its explicit contraction. Adapted from private
arguments in DM.UniversalProjection.Surjectivity.SphereAttachment.Basic ll. 28–88,
566–758, 1082–1096, same source digest as JointGenus. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Function Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach

section SumMaps

theorem contMDiffAt_complex_iff {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) (x : X) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x ↔ ContinuousAt f x ∧
      ContDiffAt ℂ ω (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [contMDiffAt_iff]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    ModelWithCorners.range_eq_univ, Set.range_id, contDiffWithinAt_univ, id_eq,
    Function.comp_apply]

variable {M M' P : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace M'] [ChartedSpace ℂ M'] [TopologicalSpace P] [ChartedSpace ℂ P]

theorem contMDiff_inl' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.inl : M → M ⊕ M') := by
  intro x
  rw [contMDiffAt_complex_iff]
  refine ⟨continuous_inl.continuousAt, contDiffAt_id.congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
  show chartAt ℂ (Sum.inl x : M ⊕ M') (Sum.inl ((chartAt ℂ x).symm w)) = w
  rw [show chartAt ℂ (Sum.inl x : M ⊕ M') =
      (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inl from rfl,
    PartialHomeomorph.lift_openEmbedding_apply, (chartAt ℂ x).right_inv hw]

theorem contMDiff_inr' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.inr : M' → M ⊕ M') := by
  intro x
  rw [contMDiffAt_complex_iff]
  refine ⟨continuous_inr.continuousAt, contDiffAt_id.congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
  show chartAt ℂ (Sum.inr x : M ⊕ M') (Sum.inr ((chartAt ℂ x).symm w)) = w
  rw [show chartAt ℂ (Sum.inr x : M ⊕ M') =
      (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inr from rfl,
    PartialHomeomorph.lift_openEmbedding_apply, (chartAt ℂ x).right_inv hw]

theorem contMDiff_sum_elim {f : M → P} {g : M' → P}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.elim f g) := by
  rintro (x | x)
  · have h := (contMDiffAt_complex_iff f x).mp (hf x)
    rw [contMDiffAt_complex_iff]
    refine ⟨(hf.continuous.sum_elim hg.continuous).continuousAt, ?_⟩
    have e1 : chartAt ℂ (Sum.inl x : M ⊕ M') (Sum.inl x) = chartAt ℂ x x := by
      rw [show chartAt ℂ (Sum.inl x : M ⊕ M') =
      (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inl from rfl,
        PartialHomeomorph.lift_openEmbedding_apply]
    rw [e1]
    refine h.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    rfl
  · have h := (contMDiffAt_complex_iff g x).mp (hg x)
    rw [contMDiffAt_complex_iff]
    refine ⟨(hf.continuous.sum_elim hg.continuous).continuousAt, ?_⟩
    have e1 : chartAt ℂ (Sum.inr x : M ⊕ M') (Sum.inr x) = chartAt ℂ x x := by
      rw [show chartAt ℂ (Sum.inr x : M ⊕ M') =
      (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inr from rfl,
        PartialHomeomorph.lift_openEmbedding_apply]
    rw [e1]
    refine h.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    rfl

end SumMaps
namespace Joint
variable {g n : ℕ} {Γ : StableMarked g n} (G : Joint Γ)

/-! #### The marked curve -/

def lift (j : Fin n) : Γ.val.curve.N :=
  surjInv Γ.val.curve.ν_surjective (Γ.val.mark j)

theorem ν_lift (j : Fin n) : Γ.val.curve.ν (lift j : Γ.val.curve.N) = Γ.val.mark j :=
  surjInv_eq _ _

def oldPoint (j : Fin n) : Γ.val.curve.N ⊕ RiemannSphere :=
  open Classical in
  if Γ.val.curve.ν (lift j) = G.x then Sum.inr s1 else Sum.inl (lift j)

theorem oldPoint_eq {j : Fin n} (h : Γ.val.mark j = G.x) : G.oldPoint j = Sum.inr s1 := by
  classical exact if_pos ((ν_lift j).trans h)

theorem oldPoint_ne {j : Fin n} (h : Γ.val.mark j ≠ G.x) :
    G.oldPoint j = Sum.inl (lift j) := by
  classical exact if_neg fun h' => h ((ν_lift j).symm.trans h')

theorem key_oldPoint_ne {j : Fin n} (h : Γ.val.mark j ≠ G.x) :
    G.key (G.oldPoint j) = Sum.inl (Γ.val.mark j) := by
  rw [G.oldPoint_ne h, G.key_inl_ne (by rw [ν_lift]; exact h), ν_lift]

def marks : Fin (n+1) → G.Glued :=
  Fin.snoc (α := fun _ => G.Glued) (fun j => G.pt (G.oldPoint j)) (G.pt (Sum.inr s2))

theorem marks_old (j : Fin n) : G.marks j.castSucc = G.pt (G.oldPoint j) := by
  simp only [marks, Fin.snoc_castSucc]

theorem marks_last : G.marks (Fin.last n) = G.pt (Sum.inr s2) := by
  simp only [marks, Fin.snoc_last]

theorem e_ne_s2 (a : Γ.val.curve.N) : G.e a ≠ s2 := by
  rcases G.e_mem a with h | h <;> rw [h]
  exacts [s02, s12]

/-- A sphere point glued to no branch of `x` is only glued to itself. -/
theorem eq_of_key_inr {s : RiemannSphere}
    (hs : ∀ a, Γ.val.curve.ν a = G.x → G.e a ≠ s) {z} (hz : G.key z = Sum.inr s) :
    z = Sum.inr s := by
  rcases G.key_eq_inr hz with h | ⟨a, _, ha, he⟩
  · exact h
  · exact absurd he (hs a ha)

theorem marks_legal : legalMarks G.pt G.marks := by
  have hk : ∀ j : Fin n, G.key (G.oldPoint j) =
      open Classical in
      if Γ.val.mark j = G.x then Sum.inr s1 else Sum.inl (Γ.val.mark j) := by
    intro j
    by_cases h : Γ.val.mark j = G.x
    · rw [if_pos h, G.oldPoint_eq h, G.key_inr]
    · rw [if_neg h, G.key_oldPoint_ne h]
  have hlast : ∀ j : Fin n, G.pt (G.oldPoint j) ≠ G.pt (Sum.inr s2) := by
    intro j h
    have h' := G.pt_eq.mp h
    rw [hk, G.key_inr] at h'
    split_ifs at h'
    exact s12 (Sum.inr.inj h')
  constructor
  · intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [G.marks_last, G.marks_old] at h
        exact absurd h.symm (hlast j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [G.marks_last, G.marks_old] at h
        exact absurd h (hlast i)
      | cast j =>
        rw [G.marks_old, G.marks_old] at h
        have h' := G.pt_eq.mp h
        rw [hk, hk] at h'
        refine congrArg _ (Γ.val.legal.1 ?_)
        split_ifs at h' with hi hj
        · exact hi.trans hj.symm
        · exact Sum.inl.inj h'
  · rintro i ⟨a, b, hne, ha, hb⟩
    refine hne ?_
    induction i using Fin.lastCases with
    | last =>
      rw [G.marks_last] at ha hb
      have h2 : ∀ z, G.pt z = G.pt (Sum.inr s2) → z = Sum.inr s2 := fun z hz =>
        G.eq_of_key_inr (fun a _ => G.e_ne_s2 a) ((G.pt_eq.mp hz).trans (G.key_inr _))
      rw [h2 a ha, h2 b hb]
    | cast j =>
      rw [G.marks_old] at ha hb
      by_cases hj : Γ.val.mark j = G.x
      · have h2 : ∀ z, G.pt z = G.pt (G.oldPoint j) → z = Sum.inr s1 := by
          intro z hz
          refine G.eq_of_key_inr (G.one_free ⟨j, hj⟩) ((G.pt_eq.mp hz).trans ?_)
          rw [G.oldPoint_eq hj, G.key_inr]
        rw [h2 a ha, h2 b hb]
      · have h2 : ∀ z, G.pt z = G.pt (G.oldPoint j) →
            ∃ c, z = Sum.inl c ∧ Γ.val.curve.ν c = Γ.val.mark j := fun z hz =>
          (G.key_eq_inl ((G.pt_eq.mp hz).trans (G.key_oldPoint_ne hj))).2
        obtain ⟨c, rfl, hc⟩ := h2 a ha
        obtain ⟨d, rfl, hd⟩ := h2 b hb
        by_contra hcd
        exact Γ.val.mark_not_mem_nodes j ⟨c, d, fun h => hcd (congrArg _ h), hc, hd⟩

/-- The `(n+1)`-marked curve obtained by the attachment. -/
def marked : MarkedCurve g (n+1) where
  curve := G.curve
  mark := G.marks
  legal := G.marks_legal
  genus_eq := G.arithmeticGenus_eq

/-! #### The contraction -/

theorem proj_marks (j : Fin n) : G.proj (G.marks j.castSucc) = Γ.val.mark j := by
  rw [G.marks_old, G.proj_pt]
  by_cases h : Γ.val.mark j = G.x
  · rw [G.oldPoint_eq h]
    exact h.symm
  · rw [G.oldPoint_ne h]
    exact ν_lift j

theorem contractsOne :
    ContractsOne (dropAux (n := n) (r := 1) G.marked) Γ.val G.proj := by
  have hE : {z : Γ.val.curve.N ⊕ RiemannSphere | ConnectedComponents.mk z =
      ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)} = range Sum.inr :=
    Set.ext fun z => mem_sphereComp z
  have himg : ∀ u : G.Glued, u ∈ G.pt '' range Sum.inr ↔ G.proj u = G.x := by
    intro u
    rw [G.proj_eq_x_iff]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨s, rfl⟩, rfl⟩
  refine ⟨G.proj_isQuotientMap, fun j => G.proj_marks j, G.sphereComp, ?_, ?_⟩
  · refine ⟨G.genus_sphere, ?_⟩
    have hsub : specialOn (dropAux (n := n) (r := 1) G.marked) G.sphereComp ⊆
        ({Sum.inr s0, Sum.inr s1} : Set (Γ.val.curve.N ⊕ RiemannSphere)) := by
      rintro z ⟨hz, hsp⟩
      obtain ⟨s, rfl⟩ := (mem_sphereComp z).mp hz
      have hs : s = s0 ∨ s = s1 := by
        rcases hsp with ⟨w, hne, hw⟩ | ⟨j, hj⟩
        · have hw' : G.key w = Sum.inr s := ((G.pt_eq.mp hw).symm.trans (G.key_inr s))
          rcases G.key_eq_inr hw' with h | ⟨a, _, _, ha⟩
          · exact absurd h.symm hne
          · rw [← ha]
            exact G.e_mem a
        · have hj' : G.pt (G.oldPoint j) = G.pt (Sum.inr s) := (G.marks_old j).symm.trans hj
          have h' := (G.pt_eq.mp hj').trans (G.key_inr s)
          by_cases hm : Γ.val.mark j = G.x
          · rw [G.oldPoint_eq hm, G.key_inr] at h'
            exact Or.inr (Sum.inr.inj h').symm
          · rw [G.key_oldPoint_ne hm] at h'
            exact absurd h' Sum.inl_ne_inr
      rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hfin : ({Sum.inr s0, Sum.inr s1} : Set (Γ.val.curve.N ⊕ RiemannSphere)).Finite :=
      (finite_singleton _).insert _
    refine ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans ?_⟩
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])
  obtain ⟨u0, hu0, _⟩ := G.zero
  change (∀ x y : G.Glued, G.proj x = G.proj y ↔ x = y ∨
      (x ∈ G.pt '' {z : Γ.val.curve.N ⊕ RiemannSphere | ConnectedComponents.mk z =
          ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)} ∧
        y ∈ G.pt '' {z : Γ.val.curve.N ⊕ RiemannSphere | ConnectedComponents.mk z =
          ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)})) ∧
    ∃ (f : Γ.val.curve.N ⊕ RiemannSphere → Γ.val.curve.N)
      (j : Γ.val.curve.N → Γ.val.curve.N ⊕ RiemannSphere),
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f
        {z : Γ.val.curve.N ⊕ RiemannSphere | ConnectedComponents.mk z =
          ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)}ᶜ ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j ∧
      (∀ y, j y ∈ {z : Γ.val.curve.N ⊕ RiemannSphere | ConnectedComponents.mk z =
          ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)}ᶜ ∧ f (j y) = y) ∧
      (∀ x ∈ {z : Γ.val.curve.N ⊕ RiemannSphere | ConnectedComponents.mk z =
          ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)}ᶜ,
        j (f x) = x ∧ Γ.val.curve.ν (f x) = G.proj (G.pt x))
  rw [hE]
  refine ⟨fun u v => ⟨fun h => ?_, ?_⟩, Sum.elim id (fun _ => u0), Sum.inl, ?_, contMDiff_inl',
    fun y => ⟨?_, rfl⟩, ?_⟩
  · by_cases hu : G.proj u = G.x
    · exact Or.inr ⟨(himg u).mpr hu, (himg v).mpr (h.symm.trans hu)⟩
    · exact Or.inl (G.eq_of_proj_eq h hu)
  · rintro (rfl | ⟨hu, hv⟩)
    · rfl
    · rw [(himg u).mp hu, (himg v).mp hv]
  · exact (contMDiff_sum_elim contMDiff_id contMDiff_const).contMDiffOn
  · rintro ⟨s, hs⟩
    exact Sum.inr_ne_inl hs
  · rintro (a | s) hz
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨s, rfl⟩ hz

def tail (Γ : StableMarked g n) (i : Fin n) : Joint Γ := by
  have hx := Γ.val.mark_not_mem_nodes i
  exact
    { x := Γ.val.mark i
      e := fun _ => s0
      e_mem := fun _ => Or.inl rfl
      inj := fun a b ha hb _ => by
        by_contra hab
        exact hx ⟨a, b, hab, ha, hb⟩
      zero := by
        obtain ⟨a, ha⟩ := Γ.val.curve.ν_surjective (Γ.val.mark i)
        exact ⟨a, ha, rfl⟩
      one := Or.inr ⟨i, rfl⟩
      one_free := fun _ _ _ => s01
      count := by
        rw [diff_singleton_eq_self hx, Γ.val.curve.fibre_ncard_of_not_mem_nodes hx] }

end Joint
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach

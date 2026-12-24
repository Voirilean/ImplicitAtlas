import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereGenus.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic
import ImplicitAtlas.Impl.Full.DM.ForgetStabilize.Basic
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Surjectivity of the universal projection at marked points and nodes

Pardon, arXiv:1309.2370, Definition 9.1.1 (cases (b), (c)); Knudsen 1983, II §§1–2.

A rational component is glued to a stable curve `Γ` at a point `x`: the preimages of `x` in the
normalization are glued to distinct points of the Riemann sphere.  For a marked point `x` this is
a rational tail carrying the old mark and the new mark; for a node `x` it is a rational bridge
carrying the new mark.  Forgetting the last mark contracts the new component back to `x`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Function Set

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereAttachment

open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN

/-! ### Holomorphic maps and disjoint unions -/

section SumMaps

private theorem contMDiffAt_complex_iff {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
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

private theorem contMDiff_inl' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.inl : M → M ⊕ M') := by
  intro x
  rw [contMDiffAt_complex_iff]
  refine ⟨continuous_inl.continuousAt, contDiffAt_id.congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
  show chartAt ℂ (Sum.inl x : M ⊕ M') (Sum.inl ((chartAt ℂ x).symm w)) = w
  rw [show chartAt ℂ (Sum.inl x : M ⊕ M') =
      (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inl from rfl,
    PartialHomeomorph.lift_openEmbedding_apply, (chartAt ℂ x).right_inv hw]

private theorem contMDiff_inr' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.inr : M' → M ⊕ M') := by
  intro x
  rw [contMDiffAt_complex_iff]
  refine ⟨continuous_inr.continuousAt, contDiffAt_id.congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
  show chartAt ℂ (Sum.inr x : M ⊕ M') (Sum.inr ((chartAt ℂ x).symm w)) = w
  rw [show chartAt ℂ (Sum.inr x : M ⊕ M') =
      (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inr from rfl,
    PartialHomeomorph.lift_openEmbedding_apply, (chartAt ℂ x).right_inv hw]

private theorem contMDiff_sum_elim {f : M → P} {g : M' → P}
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

/-- A complex one-manifold has no isolated points, so finite sets have dense complement. -/
private theorem dense_compl_finite {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace ℂ N] {t : Set N} (ht : t.Finite) : Dense tᶜ := by
  have : ∀ a : N, (𝓝[≠] a).NeBot := fun a => by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds]
    intro h
    have ho : IsOpen ({a} : Set N) := isOpen_iff_mem_nhds.mpr fun y hy => by
      rw [mem_singleton_iff.mp hy]
      exact h
    have h1 := (chartAt ℂ a).isOpen_image_of_subset_source ho
      (singleton_subset_iff.mpr (mem_chart_source ℂ a))
    rw [image_singleton] at h1
    exact not_isOpen_singleton _ h1
  rw [compl_eq_univ_diff]
  exact dense_univ.diff_finite ht

private theorem finrank_H1_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Module.finrank ℚ (VFC.HQ 1 X) = Module.finrank ℚ (VFC.HQ 1 Y) :=
  ((VFC.rationalH 1).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) h)).toLinearEquiv.finrank_eq

/-! ### The two special points and the new mark on the sphere -/

private abbrev s0 : RiemannSphere := OnePoint.infty
private abbrev s1 : RiemannSphere := OnePoint.some 0
private abbrev s2 : RiemannSphere := OnePoint.some 1

private theorem s01 : s0 ≠ s1 := OnePoint.infty_ne_coe 0
private theorem s02 : s0 ≠ s2 := OnePoint.infty_ne_coe 1
private theorem s12 : s1 ≠ s2 := fun h => zero_ne_one (OnePoint.coe_injective h)

variable {g n : ℕ}

/-- The data of a rational attachment at `x`: the branches of `x` are glued to the points `e` of
the sphere. -/
structure Gluing (Γ : StableMarked g n) where
  x : Γ.val.curve.C
  e : Γ.val.curve.N → RiemannSphere
  e_mem : ∀ a, e a = s0 ∨ e a = s1
  inj : ∀ a b, Γ.val.curve.ν a = x → Γ.val.curve.ν b = x → e a = e b → a = b
  zero : ∃ a, Γ.val.curve.ν a = x ∧ e a = s0
  one : (∃ a, Γ.val.curve.ν a = x ∧ e a = s1) ∨ x ∈ range Γ.val.mark
  one_free : x ∈ range Γ.val.mark → ∀ a, Γ.val.curve.ν a = x → e a ≠ s1
  count : (Γ.val.curve.nodes \ {x}).ncard + (Γ.val.curve.ν ⁻¹' {x}).ncard =
    Γ.val.curve.nodes.ncard + 1

namespace Gluing

variable {Γ : StableMarked g n} (G : Gluing Γ)

/-- Two points of `N ⊕ ℙ¹` are glued iff they have the same key. -/
def key : Γ.val.curve.N ⊕ RiemannSphere → Γ.val.curve.C ⊕ RiemannSphere :=
  open Classical in
  Sum.elim (fun a => if Γ.val.curve.ν a = G.x then Sum.inr (G.e a)
    else Sum.inl (Γ.val.curve.ν a)) Sum.inr

theorem key_inr (s : RiemannSphere) : G.key (Sum.inr s) = Sum.inr s := rfl

theorem key_inl_eq {a : Γ.val.curve.N} (h : Γ.val.curve.ν a = G.x) :
    G.key (Sum.inl a) = Sum.inr (G.e a) := by
  classical exact if_pos h

theorem key_inl_ne {a : Γ.val.curve.N} (h : Γ.val.curve.ν a ≠ G.x) :
    G.key (Sum.inl a) = Sum.inl (Γ.val.curve.ν a) := by
  classical exact if_neg h

theorem key_eq_inr {z : Γ.val.curve.N ⊕ RiemannSphere} {s : RiemannSphere}
    (h : G.key z = Sum.inr s) :
    z = Sum.inr s ∨ ∃ a, z = Sum.inl a ∧ Γ.val.curve.ν a = G.x ∧ G.e a = s := by
  rcases z with a | t
  · by_cases ha : Γ.val.curve.ν a = G.x
    · rw [G.key_inl_eq ha] at h
      exact Or.inr ⟨a, rfl, ha, Sum.inr.inj h⟩
    · rw [G.key_inl_ne ha] at h
      exact absurd h Sum.inl_ne_inr
  · rw [G.key_inr] at h
    exact Or.inl (congrArg Sum.inr (Sum.inr.inj h))

theorem key_eq_inl {z : Γ.val.curve.N ⊕ RiemannSphere} {d : Γ.val.curve.C}
    (h : G.key z = Sum.inl d) :
    d ≠ G.x ∧ ∃ a, z = Sum.inl a ∧ Γ.val.curve.ν a = d := by
  rcases z with a | t
  · by_cases ha : Γ.val.curve.ν a = G.x
    · rw [G.key_inl_eq ha] at h
      exact absurd h Sum.inr_ne_inl
    · rw [G.key_inl_ne ha] at h
      have hd := Sum.inl.inj h
      exact ⟨hd ▸ ha, a, rfl, hd⟩
  · rw [G.key_inr] at h
    exact absurd h Sum.inr_ne_inl

/-- The glued curve. -/
abbrev Glued : Type := Quotient (Setoid.ker G.key)

/-- The normalization map of the glued curve. -/
def pt (z : Γ.val.curve.N ⊕ RiemannSphere) : G.Glued := Quotient.mk _ z

theorem pt_eq {z w} : G.pt z = G.pt w ↔ G.key z = G.key w :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem pt_surjective : Surjective G.pt := Quotient.mk_surjective

theorem pt_inl {a : Γ.val.curve.N} (h : Γ.val.curve.ν a = G.x) :
    G.pt (Sum.inl a) = G.pt (Sum.inr (G.e a)) :=
  G.pt_eq.mpr (by rw [G.key_inl_eq h, G.key_inr])

def base : Γ.val.curve.N ⊕ RiemannSphere → Γ.val.curve.C :=
  Sum.elim Γ.val.curve.ν fun _ => G.x

theorem base_eq {z w} (h : G.key z = G.key w) : G.base z = G.base w := by
  have H : ∀ z, G.base z = Sum.elim id (fun _ => G.x) (G.key z) := by
    rintro (a | s)
    · by_cases ha : Γ.val.curve.ν a = G.x
      · rw [G.key_inl_eq ha]; exact ha
      · rw [G.key_inl_ne ha]; rfl
    · rfl
  rw [H, H, h]

/-- The contraction of the attached component back to `x`. -/
def proj : G.Glued → Γ.val.curve.C := Quotient.lift G.base fun _ _ h => G.base_eq h

theorem proj_pt (z) : G.proj (G.pt z) = G.base z := rfl

theorem proj_continuous : Continuous G.proj :=
  continuous_quot_lift _ (Γ.val.curve.isQuotientMap.continuous.sum_elim continuous_const)

theorem proj_surjective : Surjective G.proj := fun c => by
  obtain ⟨a, ha⟩ := Γ.val.curve.ν_surjective c
  exact ⟨G.pt (Sum.inl a), ha⟩

theorem proj_isQuotientMap : Topology.IsQuotientMap G.proj := by
  have : T2Space Γ.val.curve.C := (curveTopologyStatement Γ.val.curve).2
  exact G.proj_continuous.isClosedMap.isQuotientMap G.proj_continuous G.proj_surjective

theorem proj_eq_x_iff (u : G.Glued) :
    G.proj u = G.x ↔ ∃ s, u = G.pt (Sum.inr s) := by
  obtain ⟨z, rfl⟩ := G.pt_surjective u
  constructor
  · intro h
    rcases z with a | s
    · exact ⟨G.e a, G.pt_inl h⟩
    · exact ⟨s, rfl⟩
  · rintro ⟨s, hs⟩
    rw [hs]
    rfl

theorem eq_of_proj_eq {u v : G.Glued} (h : G.proj u = G.proj v) (hu : G.proj u ≠ G.x) :
    u = v := by
  obtain ⟨z, rfl⟩ := G.pt_surjective u
  obtain ⟨w, rfl⟩ := G.pt_surjective v
  rcases z with a | s
  swap
  · exact absurd rfl hu
  rcases w with b | s
  swap
  · exact absurd h hu
  have ha : Γ.val.curve.ν a ≠ G.x := hu
  have hab : Γ.val.curve.ν a = Γ.val.curve.ν b := h
  exact G.pt_eq.mpr (by rw [G.key_inl_ne ha, G.key_inl_ne (hab ▸ ha), hab])

theorem glued_connected : ConnectedSpace G.Glued := by
  have := Γ.val.curve.connected
  have hfib : ∀ c, IsConnected (G.proj ⁻¹' {c}) := by
    intro c
    by_cases hc : c = G.x
    · have e : G.proj ⁻¹' {c} = range fun s => G.pt (Sum.inr s) := by
        ext u
        rw [mem_preimage, mem_singleton_iff, hc, G.proj_eq_x_iff]
        exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩
      rw [e]
      exact isConnected_range (continuous_quot_mk.comp continuous_inr)
    · obtain ⟨u, hu⟩ := G.proj_surjective c
      have e : G.proj ⁻¹' {c} = {u} := by
        ext v
        rw [mem_preimage, mem_singleton_iff, mem_singleton_iff]
        constructor
        · intro hv
          exact G.eq_of_proj_eq (hv.trans hu.symm) (hv ▸ hc)
        · rintro rfl
          exact hu
      rw [e]
      exact isConnected_singleton
  obtain ⟨c0⟩ : Nonempty Γ.val.curve.C := inferInstance
  obtain ⟨q, _⟩ := G.proj_surjective c0
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨q, ?_⟩
  rw [← G.proj_isQuotientMap.preimage_connectedComponent hfib q,
    PreconnectedSpace.connectedComponent_eq_univ, preimage_univ]

/-! #### Nodes -/

private theorem fibre_finite : (Γ.val.curve.ν ⁻¹' {G.x}).Finite := by
  refine finite_of_ncard_ne_zero ?_
  by_cases hx : G.x ∈ Γ.val.curve.nodes
  · rw [Γ.val.curve.fibre_ncard_of_mem_nodes hx]
    norm_num
  · rw [Γ.val.curve.fibre_ncard_of_not_mem_nodes hx]
    norm_num

def nodeSet : Set G.Glued := {c | ∃ a b, a ≠ b ∧ G.pt a = c ∧ G.pt b = c}

def code : G.Glued → Γ.val.curve.C ⊕ RiemannSphere := Quotient.lift G.key fun _ _ h => h

theorem code_injective : Injective G.code := by
  intro u v h
  obtain ⟨z, rfl⟩ := G.pt_surjective u
  obtain ⟨w, rfl⟩ := G.pt_surjective v
  exact G.pt_eq.mpr h

theorem code_nodes : G.code '' G.nodeSet =
    Sum.inl '' (Γ.val.curve.nodes \ {G.x}) ∪ Sum.inr '' (G.e '' (Γ.val.curve.ν ⁻¹' {G.x})) := by
  ext t
  constructor
  · rintro ⟨c, ⟨a, b, hne, ha, hb⟩, rfl⟩
    have hab : G.key a = G.key b := G.pt_eq.mp (ha.trans hb.symm)
    rw [← ha]
    show G.key a ∈ _
    cases ht : G.key a with
    | inl d =>
      obtain ⟨hd, a', rfl, ha'⟩ := G.key_eq_inl ht
      obtain ⟨_, b', rfl, hb'⟩ := G.key_eq_inl (hab.symm.trans ht)
      exact Or.inl ⟨d, ⟨⟨a', b', fun h => hne (congrArg _ h), ha', hb'⟩, hd⟩, rfl⟩
    | inr s =>
      refine Or.inr ⟨s, ?_, rfl⟩
      rcases G.key_eq_inr ht with h1 | ⟨a', _, h2, h3⟩
      · rcases G.key_eq_inr (hab.symm.trans ht) with h4 | ⟨b', _, h5, h6⟩
        · exact absurd (h1.trans h4.symm) hne
        · exact ⟨b', h5, h6⟩
      · exact ⟨a', h2, h3⟩
  · rintro (⟨d, ⟨⟨a, b, hne, ha, hb⟩, hd⟩, rfl⟩ | ⟨s, ⟨a, ha, rfl⟩, rfl⟩)
    · have ha' : Γ.val.curve.ν a ≠ G.x := fun h => hd (ha.symm.trans h)
      have hb' : Γ.val.curve.ν b ≠ G.x := fun h => hd (hb.symm.trans h)
      refine ⟨G.pt (Sum.inl a), ⟨Sum.inl a, Sum.inl b, fun h => hne (Sum.inl.inj h), rfl, ?_⟩, ?_⟩
      · exact G.pt_eq.mpr (by rw [G.key_inl_ne ha', G.key_inl_ne hb', ha, hb])
      · show G.key (Sum.inl a) = Sum.inl d
        rw [G.key_inl_ne ha', ha]
    · exact ⟨G.pt (Sum.inl a), ⟨Sum.inl a, Sum.inr (G.e a), Sum.inl_ne_inr, rfl,
        (G.pt_inl ha).symm⟩, G.key_inl_eq ha⟩

private theorem code_nodes_finite : (G.code '' G.nodeSet).Finite := by
  rw [G.code_nodes]
  exact ((Γ.val.curve.nodes_finite.diff).image _).union ((G.fibre_finite.image _).image _)

theorem nodeSet_finite : G.nodeSet.Finite :=
  G.code_nodes_finite.of_finite_image G.code_injective.injOn

theorem nodeSet_ncard : G.nodeSet.ncard = Γ.val.curve.nodes.ncard + 1 := by
  have h1 : (Γ.val.curve.nodes \ {G.x}).Finite := Γ.val.curve.nodes_finite.diff
  rw [← ncard_image_of_injective G.nodeSet G.code_injective, G.code_nodes,
    ncard_union_eq _ (h1.image _) ((G.fibre_finite.image _).image _),
    ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective,
    ncard_image_of_injOn, G.count]
  · exact fun a ha b hb h => G.inj a b ha hb h
  · rw [disjoint_left]
    rintro t ⟨d, _, rfl⟩ ⟨s, _, hs⟩
    exact Sum.inr_ne_inl hs

/-- The nodal curve obtained by the attachment. -/
def curve : NodalCurve where
  N := Γ.val.curve.N ⊕ RiemannSphere
  C := G.Glued
  ν := G.pt
  isQuotientMap := isQuotientMap_quot_mk
  fibre_le_two := by
    intro a b c hab hac
    have kab := G.pt_eq.mp hab
    have kac := G.pt_eq.mp hac
    cases ht : G.key a with
    | inl d =>
      obtain ⟨_, a', rfl, ha⟩ := G.key_eq_inl ht
      obtain ⟨_, b', rfl, hb⟩ := G.key_eq_inl (kab.symm.trans ht)
      obtain ⟨_, c', rfl, hc⟩ := G.key_eq_inl (kac.symm.trans ht)
      rcases Γ.val.curve.fibre_le_two a' b' c' (ha.trans hb.symm) (ha.trans hc.symm) with h | h | h
      · exact Or.inl (congrArg _ h)
      · exact Or.inr (Or.inl (congrArg _ h))
      · exact Or.inr (Or.inr (congrArg _ h))
    | inr s =>
      have two : ∀ z w, G.key z = Sum.inr s → G.key w = Sum.inr s →
          (z = Sum.inr s ↔ w = Sum.inr s) → z = w := by
        intro z w hz hw h
        rcases G.key_eq_inr hz with h1 | ⟨z', h1, h2, h3⟩
        · rw [h1, h.mp h1]
        · rcases G.key_eq_inr hw with h4 | ⟨w', h4, h5, h6⟩
          · exact absurd (h1.symm.trans (h.mpr h4)) Sum.inl_ne_inr
          · rw [h1, h4, G.inj z' w' h2 h5 (h3.trans h6.symm)]
      have hb := kab.symm.trans ht
      have hc := kac.symm.trans ht
      by_cases h1 : a = Sum.inr s <;> by_cases h2 : b = Sum.inr s <;>
        by_cases h3 : c = Sum.inr s
      all_goals first
        | exact Or.inl (two a b ht hb (iff_of_true h1 h2))
        | exact Or.inl (two a b ht hb (iff_of_false h1 h2))
        | exact Or.inr (Or.inl (two a c ht hc (iff_of_true h1 h3)))
        | exact Or.inr (Or.inl (two a c ht hc (iff_of_false h1 h3)))
        | exact Or.inr (Or.inr (two b c hb hc (iff_of_true h2 h3)))
        | exact Or.inr (Or.inr (two b c hb hc (iff_of_false h2 h3)))
  nodes_finite := G.nodeSet_finite
  connected := G.glued_connected

/-! #### Components and genus -/

private theorem cc_inl (a : Γ.val.curve.N) :
    connectedComponent (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) =
      Sum.inl '' connectedComponent a := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have h1 : connectedComponent (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) ⊆ range Sum.inl :=
      isClopen_range_inl.connectedComponent_subset ⟨a, rfl⟩
    have h2 : IsPreconnected (Sum.inl ⁻¹'
        connectedComponent (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl h1
    obtain ⟨b, rfl⟩ := h1 hz
    exact ⟨b, h2.subset_connectedComponent mem_connectedComponent hz, rfl⟩
  · exact (isPreconnected_connectedComponent.image _ continuous_inl.continuousOn
      ).subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩

private theorem cc_inr (s : RiemannSphere) :
    connectedComponent (Sum.inr s : Γ.val.curve.N ⊕ RiemannSphere) = range Sum.inr :=
  Subset.antisymm (isClopen_range_inr.connectedComponent_subset ⟨s, rfl⟩)
    ((isPreconnected_range continuous_inr).subset_connectedComponent ⟨s, rfl⟩)

private def compMap : ConnectedComponents Γ.val.curve.N ⊕ Unit →
    ConnectedComponents (Γ.val.curve.N ⊕ RiemannSphere) :=
  Sum.elim
    (continuous_inl (X := Γ.val.curve.N) (Y := RiemannSphere)).connectedComponentsMap
    fun _ => ConnectedComponents.mk (Sum.inr s0)

private theorem compMap_bijective :
    Bijective (compMap : ConnectedComponents Γ.val.curve.N ⊕ Unit → _) := by
  have hmk : ∀ a : Γ.val.curve.N, compMap (Sum.inl (ConnectedComponents.mk a)) =
      ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) := fun _ => rfl
  have hne : ∀ a : Γ.val.curve.N,
      ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) ≠
        ConnectedComponents.mk (Sum.inr s0) := by
    intro a h
    have h' := ConnectedComponents.coe_eq_coe'.mp h.symm
    rw [cc_inl] at h'
    obtain ⟨b, _, hb⟩ := h'
    exact Sum.inl_ne_inr hb
  constructor
  · rintro (L | u) (L' | u') h
    · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe L
      obtain ⟨a', rfl⟩ := ConnectedComponents.surjective_coe L'
      rw [hmk, hmk] at h
      have h' := ConnectedComponents.coe_eq_coe.mp h
      rw [cc_inl, cc_inl] at h'
      exact congrArg _ (ConnectedComponents.coe_eq_coe.mpr
        (Sum.inl_injective.image_injective h'))
    · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe L
      exact absurd h (hne a)
    · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe L'
      exact absurd h.symm (hne a)
    · rfl
  · intro K
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe K
    rcases z with a | s
    · exact ⟨Sum.inl (ConnectedComponents.mk a), rfl⟩
    · refine ⟨Sum.inr (), ?_⟩
      show ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere) =
        ConnectedComponents.mk (Sum.inr s)
      rw [ConnectedComponents.coe_eq_coe, cc_inr, cc_inr]

/-- The component of the attached sphere. -/
private def sphereComp : ConnectedComponents G.curve.N :=
  ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)

private theorem mem_sphereComp (z : Γ.val.curve.N ⊕ RiemannSphere) :
    ConnectedComponents.mk z =
      ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere) ↔
        z ∈ range Sum.inr := by
  rw [ConnectedComponents.coe_eq_coe', cc_inr]

private theorem mem_fibre_inl {a y : Γ.val.curve.N}
    (hy : ConnectedComponents.mk y = ConnectedComponents.mk a) :
    ConnectedComponents.mk (Sum.inl y : Γ.val.curve.N ⊕ RiemannSphere) =
      ConnectedComponents.mk (Sum.inl a) := by
  rw [ConnectedComponents.coe_eq_coe', cc_inl]
  exact ⟨y, ConnectedComponents.coe_eq_coe'.mp hy, rfl⟩

private theorem of_fibre_inl {a : Γ.val.curve.N} {z : Γ.val.curve.N ⊕ RiemannSphere}
    (hz : ConnectedComponents.mk z =
      ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)) :
    ∃ b, z = Sum.inl b ∧ ConnectedComponents.mk b = ConnectedComponents.mk a := by
  rw [ConnectedComponents.coe_eq_coe', cc_inl] at hz
  obtain ⟨b, hb, e⟩ := hz
  exact ⟨b, e.symm, ConnectedComponents.coe_eq_coe'.mpr hb⟩

private theorem elim_fibre_inl {a : Γ.val.curve.N} {z : Γ.val.curve.N ⊕ RiemannSphere}
    (hz : ConnectedComponents.mk z =
      ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)) :
    ConnectedComponents.mk (Sum.elim id (fun _ => a) z) = ConnectedComponents.mk a := by
  obtain ⟨b, e, hb⟩ := of_fibre_inl hz
  rw [e]
  exact hb

private def fibreInl (a : Γ.val.curve.N) :
    {y : Γ.val.curve.N // ConnectedComponents.mk y = ConnectedComponents.mk a} ≃ₜ
      {z : Γ.val.curve.N ⊕ RiemannSphere // ConnectedComponents.mk z =
        ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)} where
  toFun y := ⟨Sum.inl y.val, mem_fibre_inl y.property⟩
  invFun z := ⟨Sum.elim id (fun _ => a) z.val, elim_fibre_inl z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := by
    obtain ⟨b, e, _⟩ := of_fibre_inl z.property
    apply Subtype.ext
    show Sum.inl (Sum.elim id (fun _ => a) z.val) = z.val
    rw [e]
    rfl
  continuous_toFun :=
    (continuous_inl.comp continuous_subtype_val).subtype_mk fun y => mem_fibre_inl y.property
  continuous_invFun :=
    ((continuous_id.sum_elim continuous_const).comp continuous_subtype_val).subtype_mk
      fun z => elim_fibre_inl z.property

private def fibreInr :
    RiemannSphere ≃ₜ (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk
      (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)} :
        Set (Γ.val.curve.N ⊕ RiemannSphere)) where
  toFun s := ⟨Sum.inr s, (mem_sphereComp _).mpr ⟨s, rfl⟩⟩
  invFun z := Sum.elim (fun _ => s0) id z.val
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨t, ht⟩ := (mem_sphereComp _).mp z.property
    apply Subtype.ext
    show Sum.inr (Sum.elim (fun _ => s0) id z.val) = z.val
    rw [← ht]
    rfl
  continuous_toFun := continuous_inr.subtype_mk _
  continuous_invFun := (continuous_const.sum_elim continuous_id).comp continuous_subtype_val

private theorem genus_inl (L : ConnectedComponents Γ.val.curve.N) :
    G.curve.componentGenus (compMap (Sum.inl L)) = Γ.val.curve.componentGenus L := by
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe L
  unfold NodalCurve.componentGenus
  congr 1
  exact (finrank_H1_congr (fibreInl a)).symm

private theorem genus_sphere : G.curve.componentGenus G.sphereComp = 0 := by
  unfold NodalCurve.componentGenus
  have h := finrank_H1_congr (fibreInr (Γ := Γ))
  rw [SphereGenus.riemannSphere_genus_zero] at h
  exact (congrArg (· / 2) h.symm).trans (Nat.zero_div 2)

private theorem arithmeticGenus_eq : G.curve.arithmeticGenus = g := by
  have : LocallyConnectedSpace Γ.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  have : Finite (ConnectedComponents Γ.val.curve.N) :=
    ImplicitAtlas.Full.DM.Impl.ElementaryContraction.finite_connectedComponents _
  have := Fintype.ofFinite (ConnectedComponents Γ.val.curve.N)
  let E : ConnectedComponents Γ.val.curve.N ⊕ Unit ≃ ConnectedComponents G.curve.N :=
    Equiv.ofBijective compMap compMap_bijective
  have hcard : Nat.card (ConnectedComponents G.curve.N) =
      Nat.card (ConnectedComponents Γ.val.curve.N) + 1 := by
    rw [← Nat.card_congr E, Nat.card_sum, Nat.card_unique (α := Unit)]
  have : Finite (ConnectedComponents G.curve.N) := Finite.of_equiv _ E
  have := Fintype.ofFinite (ConnectedComponents G.curve.N)
  have hsum : (∑ᶠ K : ConnectedComponents G.curve.N, (G.curve.componentGenus K : ℤ)) =
      ∑ᶠ L : ConnectedComponents Γ.val.curve.N, (Γ.val.curve.componentGenus L : ℤ) := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have h1 : ∑ K : ConnectedComponents G.curve.N, (G.curve.componentGenus K : ℤ) =
        ∑ i : ConnectedComponents Γ.val.curve.N ⊕ Unit, (G.curve.componentGenus (E i) : ℤ) :=
      (Equiv.sum_comp E fun K : ConnectedComponents G.curve.N =>
        (G.curve.componentGenus K : ℤ)).symm
    have h2 : ∀ L : ConnectedComponents Γ.val.curve.N,
        G.curve.componentGenus (E (Sum.inl L)) = Γ.val.curve.componentGenus L :=
      fun L => G.genus_inl L
    have h3 : ∀ u : Unit, G.curve.componentGenus (E (Sum.inr u)) = 0 := fun _ => G.genus_sphere
    rw [h1, Fintype.sum_sum_type]
    simp only [h2, h3, Nat.cast_zero, Finset.sum_const_zero, add_zero]
  have hnodes : G.curve.numNodes = Γ.val.curve.numNodes + 1 := G.nodeSet_ncard
  have h := Γ.val.genus_eq
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents at h ⊢
  rw [hsum, hnodes, hcard]
  push_cast
  omega

/-! #### The marked curve -/

private def lift (j : Fin n) : Γ.val.curve.N :=
  surjInv Γ.val.curve.ν_surjective (Γ.val.mark j)

private theorem ν_lift (j : Fin n) : Γ.val.curve.ν (lift j : Γ.val.curve.N) = Γ.val.mark j :=
  surjInv_eq _ _

private def oldPoint (j : Fin n) : Γ.val.curve.N ⊕ RiemannSphere :=
  open Classical in
  if Γ.val.curve.ν (lift j) = G.x then Sum.inr s1 else Sum.inl (lift j)

private theorem oldPoint_eq {j : Fin n} (h : Γ.val.mark j = G.x) : G.oldPoint j = Sum.inr s1 := by
  classical exact if_pos ((ν_lift j).trans h)

private theorem oldPoint_ne {j : Fin n} (h : Γ.val.mark j ≠ G.x) :
    G.oldPoint j = Sum.inl (lift j) := by
  classical exact if_neg fun h' => h ((ν_lift j).symm.trans h')

private theorem key_oldPoint_ne {j : Fin n} (h : Γ.val.mark j ≠ G.x) :
    G.key (G.oldPoint j) = Sum.inl (Γ.val.mark j) := by
  rw [G.oldPoint_ne h, G.key_inl_ne (by rw [ν_lift]; exact h), ν_lift]

private def marks : Fin (n+1) → G.Glued :=
  Fin.snoc (α := fun _ => G.Glued) (fun j => G.pt (G.oldPoint j)) (G.pt (Sum.inr s2))

private theorem marks_old (j : Fin n) : G.marks j.castSucc = G.pt (G.oldPoint j) := by
  simp only [marks, Fin.snoc_castSucc]

private theorem marks_last : G.marks (Fin.last n) = G.pt (Sum.inr s2) := by
  simp only [marks, Fin.snoc_last]

private theorem e_ne_s2 (a : Γ.val.curve.N) : G.e a ≠ s2 := by
  rcases G.e_mem a with h | h <;> rw [h]
  exacts [s02, s12]

/-- A sphere point glued to no branch of `x` is only glued to itself. -/
private theorem eq_of_key_inr {s : RiemannSphere}
    (hs : ∀ a, Γ.val.curve.ν a = G.x → G.e a ≠ s) {z} (hz : G.key z = Sum.inr s) :
    z = Sum.inr s := by
  rcases G.key_eq_inr hz with h | ⟨a, _, ha, he⟩
  · exact h
  · exact absurd he (hs a ha)

private theorem marks_legal : legalMarks G.pt G.marks := by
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
private def marked : MarkedCurve g (n+1) where
  curve := G.curve
  mark := G.marks
  legal := G.marks_legal
  genus_eq := G.arithmeticGenus_eq

/-! #### The contraction -/

private theorem proj_marks (j : Fin n) : G.proj (G.marks j.castSucc) = Γ.val.mark j := by
  rw [G.marks_old, G.proj_pt]
  by_cases h : Γ.val.mark j = G.x
  · rw [G.oldPoint_eq h]
    exact h.symm
  · rw [G.oldPoint_ne h]
    exact ν_lift j

private theorem contractsOne :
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

/-! #### Stability -/

section Aut

variable (u : MarkedCurve.Iso G.marked G.marked)
  (hm : ∀ i, u.hom (G.marked.mark i) = G.marked.mark i)

include hm

private theorem symm_marks (i : Fin (n+1)) :
    u.symm.hom (G.marked.mark i) = G.marked.mark i :=
  (Equiv.symm_apply_eq u.hom).mpr (hm i).symm

private theorem hom_pt (z : Γ.val.curve.N ⊕ RiemannSphere) :
    u.hom (G.pt z) = G.pt (u.lift z) := u.hom_ν z

private theorem lift_new :
    u.lift (Sum.inr s2 : Γ.val.curve.N ⊕ RiemannSphere) =
      (Sum.inr s2 : Γ.val.curve.N ⊕ RiemannSphere) := by
  have h : u.hom (G.marks (Fin.last n)) = G.marks (Fin.last n) := hm (Fin.last n)
  rw [G.marks_last, G.hom_pt u hm] at h
  exact G.eq_of_key_inr (fun a _ => G.e_ne_s2 a) ((G.pt_eq.mp h).trans (G.key_inr _))

private theorem lift_inr_mem (s : RiemannSphere) :
    u.lift (Sum.inr s : Γ.val.curve.N ⊕ RiemannSphere) ∈
      range (Sum.inr : RiemannSphere → Γ.val.curve.N ⊕ RiemannSphere) := by
  have h : Continuous (fun z : Γ.val.curve.N ⊕ RiemannSphere =>
      (u.lift z : Γ.val.curve.N ⊕ RiemannSphere)) := u.lift.continuous
  have h1 := h.mapsTo_connectedComponent (Sum.inr s2 : Γ.val.curve.N ⊕ RiemannSphere)
    (show (Sum.inr s : Γ.val.curve.N ⊕ RiemannSphere) ∈ connectedComponent (Sum.inr s2) by
      rw [cc_inr]; exact ⟨s, rfl⟩)
  simp only [G.lift_new u hm] at h1
  rwa [cc_inr] at h1

end Aut

section Descent

variable (u : MarkedCurve.Iso G.marked G.marked)
  (hm : ∀ i, u.hom (G.marked.mark i) = G.marked.mark i)

/-- The restriction of the lift to the old normalization. -/
private def resN (u : MarkedCurve.Iso G.marked G.marked) (a0 : Γ.val.curve.N)
    (a : Γ.val.curve.N) : Γ.val.curve.N :=
  Sum.elim id (fun _ => a0) (u.lift (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) :
    Γ.val.curve.N ⊕ RiemannSphere)

/-- The restriction of the lift to the sphere. -/
private def resS (u : MarkedCurve.Iso G.marked G.marked) (s : RiemannSphere) : RiemannSphere :=
  Sum.elim (fun _ => s0) id (u.lift (Sum.inr s : Γ.val.curve.N ⊕ RiemannSphere) :
    Γ.val.curve.N ⊕ RiemannSphere)

include hm

private theorem lift_inr (s : RiemannSphere) :
    u.lift (Sum.inr s : Γ.val.curve.N ⊕ RiemannSphere) =
      (Sum.inr (G.resS u s) : Γ.val.curve.N ⊕ RiemannSphere) := by
  obtain ⟨t, ht⟩ := G.lift_inr_mem u hm s
  unfold resS
  rw [← ht]
  rfl

private theorem lift_inl (a0 a : Γ.val.curve.N) :
    u.lift (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) =
      (Sum.inl (G.resN u a0 a) : Γ.val.curve.N ⊕ RiemannSphere) := by
  unfold resN
  cases h : (u.lift (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) :
      Γ.val.curve.N ⊕ RiemannSphere) with
  | inl b => rfl
  | inr t =>
    obtain ⟨t', ht'⟩ := G.lift_inr_mem u.symm (G.symm_marks u hm) t
    have h2 : (u.symm.lift (Sum.inr t : Γ.val.curve.N ⊕ RiemannSphere) :
        Γ.val.curve.N ⊕ RiemannSphere) = Sum.inl a := by
      have := u.lift.symm_apply_apply (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)
      rw [show (u.lift (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) :
          Γ.val.curve.N ⊕ RiemannSphere) = Sum.inr t from h] at this
      exact this
    exact absurd (ht'.trans h2) Sum.inr_ne_inl

private theorem resN_symm (a0 a : Γ.val.curve.N) : G.resN u.symm a0 (G.resN u a0 a) = a := by
  have h1 := G.lift_inl u hm a0 a
  have h2 : (u.symm.lift (Sum.inl (G.resN u a0 a) : Γ.val.curve.N ⊕ RiemannSphere) :
      Γ.val.curve.N ⊕ RiemannSphere) = Sum.inl a := by
    have := u.lift.symm_apply_apply (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)
    rw [h1] at this
    exact this
  unfold resN at h2 ⊢
  rw [h2]
  rfl

private theorem resS_symm (s : RiemannSphere) : G.resS u.symm (G.resS u s) = s := by
  have h1 := G.lift_inr u hm s
  have h2 : (u.symm.lift (Sum.inr (G.resS u s) : Γ.val.curve.N ⊕ RiemannSphere) :
      Γ.val.curve.N ⊕ RiemannSphere) = Sum.inr s := by
    have := u.lift.symm_apply_apply (Sum.inr s : Γ.val.curve.N ⊕ RiemannSphere)
    rw [h1] at this
    exact this
  unfold resS at h2 ⊢
  rw [h2]
  rfl

private theorem proj_hom_eq_x (q : G.Glued) (hq : G.proj q = G.x) :
    G.proj (u.hom q) = G.x := by
  obtain ⟨s, rfl⟩ := (G.proj_eq_x_iff q).mp hq
  have h : u.hom (G.pt (Sum.inr s)) = G.pt (Sum.inr (G.resS u s)) :=
    (G.hom_pt u hm _).trans (congrArg G.pt (G.lift_inr u hm s))
  rw [h]
  rfl

private def down (u : MarkedCurve.Iso G.marked G.marked) (c : Γ.val.curve.C) : Γ.val.curve.C :=
  G.proj (u.hom (G.pt (Sum.inl (surjInv Γ.val.curve.ν_surjective c))))

private theorem down_proj (q : G.Glued) : G.down u (G.proj q) = G.proj (u.hom q) := by
  have hsec : G.proj (G.pt (Sum.inl (surjInv Γ.val.curve.ν_surjective (G.proj q)))) =
      G.proj q := surjInv_eq Γ.val.curve.ν_surjective _
  by_cases h : G.proj q = G.x
  · exact (G.proj_hom_eq_x u hm _ (hsec.trans h)).trans (G.proj_hom_eq_x u hm q h).symm
  · have e : G.pt (Sum.inl (surjInv Γ.val.curve.ν_surjective (G.proj q))) = q :=
      G.eq_of_proj_eq hsec (by rw [hsec]; exact h)
    unfold down
    rw [e]

private theorem down_ν (a0 a : Γ.val.curve.N) :
    G.down u (Γ.val.curve.ν a) = Γ.val.curve.ν (G.resN u a0 a) := by
  have h : u.hom (G.pt (Sum.inl a)) = G.pt (Sum.inl (G.resN u a0 a)) :=
    (G.hom_pt u hm _).trans (congrArg G.pt (G.lift_inl u hm a0 a))
  refine (G.down_proj u hm (G.pt (Sum.inl a))).trans ?_
  rw [h]
  rfl

private theorem down_symm (c : Γ.val.curve.C) : G.down u.symm (G.down u c) = c := by
  obtain ⟨q, rfl⟩ := G.proj_surjective c
  rw [G.down_proj u hm, G.down_proj u.symm (G.symm_marks u hm)]
  exact congrArg G.proj (u.hom.symm_apply_apply q)

private theorem down_mark (j : Fin n) : G.down u (Γ.val.mark j) = Γ.val.mark j := by
  have h : u.hom (G.marks j.castSucc) = G.marks j.castSucc := hm j.castSucc
  rw [← G.proj_marks j, G.down_proj u hm, h]

end Descent

/-- The automorphism of `Γ` induced by an automorphism of the glued curve fixing the marks. -/
private def descend (u : MarkedCurve.Iso G.marked G.marked)
    (hm : ∀ i, u.hom (G.marked.mark i) = G.marked.mark i) (a0 : Γ.val.curve.N) :
    MarkedCurve.Iso Γ.val Γ.val where
  lift :=
    { toFun := G.resN u a0
      invFun := G.resN u.symm a0
      left_inv := G.resN_symm u hm a0
      right_inv := G.resN_symm u.symm (G.symm_marks u hm) a0
      contMDiff_toFun :=
        (contMDiff_sum_elim contMDiff_id contMDiff_const).comp
          ((show ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
              (fun z : Γ.val.curve.N ⊕ RiemannSphere =>
                (u.lift z : Γ.val.curve.N ⊕ RiemannSphere)) from u.lift.contMDiff).comp
            contMDiff_inl')
      contMDiff_invFun :=
        (contMDiff_sum_elim contMDiff_id contMDiff_const).comp
          ((show ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
              (fun z : Γ.val.curve.N ⊕ RiemannSphere =>
                (u.symm.lift z : Γ.val.curve.N ⊕ RiemannSphere)) from u.symm.lift.contMDiff).comp
            contMDiff_inl') }
  hom :=
    { toFun := G.down u
      invFun := G.down u.symm
      left_inv := G.down_symm u hm
      right_inv := G.down_symm u.symm (G.symm_marks u hm) }
  hom_ν a := G.down_ν u hm a0 a
  hom_mark j := G.down_mark u hm j

private def sphereAut (u : MarkedCurve.Iso G.marked G.marked)
    (hm : ∀ i, u.hom (G.marked.mark i) = G.marked.mark i) :
    RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere where
  toFun := G.resS u
  invFun := G.resS u.symm
  left_inv := G.resS_symm u hm
  right_inv := G.resS_symm u.symm (G.symm_marks u hm)
  contMDiff_toFun :=
    (contMDiff_sum_elim contMDiff_const contMDiff_id).comp
      ((show ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z : Γ.val.curve.N ⊕ RiemannSphere =>
            (u.lift z : Γ.val.curve.N ⊕ RiemannSphere)) from u.lift.contMDiff).comp
        contMDiff_inr')
  contMDiff_invFun :=
    (contMDiff_sum_elim contMDiff_const contMDiff_id).comp
      ((show ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z : Γ.val.curve.N ⊕ RiemannSphere =>
            (u.symm.lift z : Γ.val.curve.N ⊕ RiemannSphere)) from u.symm.lift.contMDiff).comp
        contMDiff_inr')

/-- Two automorphisms of the glued curve fixing the marks and inducing the same map of `Γ`
coincide. -/
private theorem lift_unique (u v : MarkedCurve.Iso G.marked G.marked)
    (hu : ∀ i, u.hom (G.marked.mark i) = G.marked.mark i)
    (hv : ∀ i, v.hom (G.marked.mark i) = G.marked.mark i)
    (h : ∀ c, G.down u c = G.down v c) (z : Γ.val.curve.N ⊕ RiemannSphere) :
    (u.lift z : Γ.val.curve.N ⊕ RiemannSphere) = v.lift z := by
  obtain ⟨a0, ha0, hea0⟩ := G.zero
  have hN : G.resN u a0 = G.resN v a0 := by
    have hc : ∀ w : MarkedCurve.Iso G.marked G.marked,
        (∀ i, w.hom (G.marked.mark i) = G.marked.mark i) → Continuous (G.resN w a0) := by
      intro w hw
      exact (G.descend w hw a0).lift.continuous
    refine Continuous.ext_on (dense_compl_finite Γ.val.curve.branchPoints_finite)
      (hc u hu) (hc v hv) fun a ha => ?_
    have h1 : Γ.val.curve.ν (G.resN u a0 a) = Γ.val.curve.ν (G.resN v a0 a) := by
      rw [← G.down_ν u hu, ← G.down_ν v hv, h]
    by_contra hne
    have hnode : ∀ b, b ≠ G.resN u a0 a →
        Γ.val.curve.ν b = Γ.val.curve.ν (G.resN u a0 a) → False := by
      intro b hb hbν
      refine ha ⟨G.resN u.symm a0 b, fun hab => hb ?_, ?_⟩
      · have := G.resN_symm u.symm (G.symm_marks u hu) a0 b
        rw [← hab] at this
        exact this.symm
      · have h2 := congrArg (G.down u.symm) hbν
        rw [G.down_ν u.symm (G.symm_marks u hu) a0, G.down_ν u.symm (G.symm_marks u hu) a0,
          G.resN_symm u hu] at h2
        exact h2.symm
    exact hnode _ (Ne.symm hne) h1.symm
  have he : ∀ (w : MarkedCurve.Iso G.marked G.marked)
      (hw : ∀ i, w.hom (G.marked.mark i) = G.marked.mark i) (a : Γ.val.curve.N),
      Γ.val.curve.ν a = G.x → G.resS w (G.e a) = G.e (G.resN w a0 a) := by
    intro w hw a ha
    have h1 : w.hom (G.pt (Sum.inl a)) = G.pt (Sum.inl (G.resN w a0 a)) :=
      (G.hom_pt w hw _).trans (congrArg G.pt (G.lift_inl w hw a0 a))
    have h2 : w.hom (G.pt (Sum.inr (G.e a))) = G.pt (Sum.inr (G.resS w (G.e a))) :=
      (G.hom_pt w hw _).trans (congrArg G.pt (G.lift_inr w hw _))
    rw [G.pt_inl ha] at h1
    have h3 := G.pt_eq.mp (h1.symm.trans h2)
    rw [G.key_inr] at h3
    rcases G.key_eq_inr h3 with h4 | ⟨b, hb, _, hbe⟩
    · exact absurd h4 Sum.inl_ne_inr
    · rw [Sum.inl.inj hb]
      exact hbe.symm
  have hS : ∀ s, G.resS u s = G.resS v s := by
    have hbranch : ∀ a, Γ.val.curve.ν a = G.x → G.resS u (G.e a) = G.resS v (G.e a) := by
      intro a ha
      rw [he u hu a ha, he v hv a ha, hN]
    have q0 : G.resS u s0 = G.resS v s0 := hea0 ▸ hbranch a0 ha0
    have q2 : G.resS u s2 = G.resS v s2 := by
      unfold resS
      rw [G.lift_new u hu, G.lift_new v hv]
    have q1 : G.resS u s1 = G.resS v s1 := by
      rcases G.one with ⟨a1, ha1, hea1⟩ | ⟨j, hj⟩
      · exact hea1 ▸ hbranch a1 ha1
      · have fix : ∀ (w : MarkedCurve.Iso G.marked G.marked),
            (∀ i, w.hom (G.marked.mark i) = G.marked.mark i) → G.resS w s1 = s1 := by
          intro w hw
          have h1 : w.hom (G.marks j.castSucc) = G.marks j.castSucc := hw j.castSucc
          rw [G.marks_old, G.oldPoint_eq hj, G.hom_pt w hw, G.lift_inr w hw] at h1
          have h2 := (G.pt_eq.mp h1)
          rw [G.key_inr, G.key_inr] at h2
          exact Sum.inr.inj h2
        rw [fix u hu, fix v hv]
    let χ := (G.sphereAut u hu).trans (G.sphereAut v hv).symm
    have hfix : ∀ s, G.resS u s = G.resS v s → χ s = s := by
      intro s hs
      show G.resS v.symm (G.resS u s) = s
      rw [hs, G.resS_symm v hv]
    intro s
    have h1 : χ s = s := SphereRigidity.riemannSphere_aut_fix_three χ s0 s1 s2 s01 s12 s02
      (hfix _ q0) (hfix _ q1) (hfix _ q2) s
    have h2 := congrArg (G.sphereAut v hv) h1
    change G.resS v (G.resS v.symm (G.resS u s)) = G.resS v s at h2
    have h3 : G.resS v (G.resS v.symm (G.resS u s)) = G.resS u s :=
      G.resS_symm v.symm (G.symm_marks v hv) _
    exact h3.symm.trans h2
  rcases z with a | s
  · rw [G.lift_inl u hu a0, G.lift_inl v hv a0, hN]
  · rw [G.lift_inr u hu, G.lift_inr v hv, hS]

private theorem stable : IsStable (markedRelation g (n+1)) G.marked := by
  obtain ⟨a0, _, _⟩ := G.zero
  have hrep : ∀ σ : automorphismGroup (markedRelation g (n+1)) G.marked,
      ∃ u : MarkedCurve.Iso G.marked G.marked, u.hom = σ.val ∧
        ∀ i, u.hom (G.marked.mark i) = G.marked.mark i := by
    intro σ
    obtain ⟨u, hu⟩ := iso_mem_iff.mp σ.property.1
    refine ⟨u, hu, fun i => ?_⟩
    rw [hu]
    exact σ.property.2 i
  choose U hU hmU using hrep
  let F : automorphismGroup (markedRelation g (n+1)) G.marked →
      automorphismGroup (markedRelation g n) Γ.val := fun σ =>
    ⟨(G.descend (U σ) (hmU σ) a0).hom,
      iso_mem_iff.mpr ⟨G.descend (U σ) (hmU σ) a0, rfl⟩,
      (G.descend (U σ) (hmU σ) a0).hom_mark⟩
  letI : Finite (automorphismGroup (markedRelation g n) Γ.val) := Γ.property
  refine Finite.of_injective F fun σ τ hστ => Subtype.ext ?_
  have hd : ∀ c, G.down (U σ) c = G.down (U τ) c := fun c =>
    congrFun (congrArg (fun w : automorphismGroup (markedRelation g n) Γ.val =>
      (w.val : Γ.val.curve.C → Γ.val.curve.C)) hστ) c
  have hl := G.lift_unique (U σ) (U τ) (hmU σ) (hmU τ) hd
  have h : U σ = U τ := MarkedCurve.Iso.ext hl
  have hσ := hU σ
  have hτ := hU τ
  rw [h] at hσ
  exact hσ.symm.trans hτ

/-- Forgetting the last mark of the glued curve gives back `Γ` with the point `x`. -/
theorem lift_point (hg : stableRange g n) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      lastImage A s = ⟨Γ, G.x⟩ := by
  let A : StableMarked g (n+1) := ⟨G.marked, G.stable⟩
  have hc : Contraction (dropAux (n := n) (r := 1) G.marked) Γ.val G.proj := by
    have := Contraction.step G.contractsOne (Contraction.iso (MarkedCurve.Iso.refl Γ.val))
    exact this
  let s : Stabilization (n := n) (r := 1) A.val := ⟨hg, Γ, G.proj, hc⟩
  refine ⟨A, s, ?_⟩
  have h : G.proj (G.marks (Fin.last n)) = G.x := by
    rw [G.marks_last]
    rfl
  change (⟨Γ, G.proj (G.marks (Fin.last n))⟩ : UniversalCurve (markedRelation g n)) = ⟨Γ, G.x⟩
  rw [h]

end Gluing

/-- **Rational tail**: a marked point is the image of the forgotten mark. -/
theorem tail_lift (g n : ℕ) (hg : stableRange g n) (Γ : StableMarked g n) (i : Fin n) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      lastImage A s = ⟨Γ, Γ.val.mark i⟩ := by
  have hx := Γ.val.mark_not_mem_nodes i
  let G : Gluing Γ :=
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
  exact G.lift_point hg

/-- **Rational bridge**: a node is the image of the forgotten mark. -/
theorem bridge_lift (g n : ℕ) (hg : stableRange g n) (Γ : StableMarked g n)
    (x : Γ.val.curve.C) (hx : x ∈ Γ.val.curve.nodes) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      lastImage A s = ⟨Γ, x⟩ := by
  classical
  have hx' := hx
  obtain ⟨u0, u1, hne, h0, h1⟩ := hx'
  have hmem : ∀ a, Γ.val.curve.ν a = x → a = u0 ∨ a = u1 := by
    intro a ha
    rcases Γ.val.curve.fibre_le_two u0 u1 a (h0.trans h1.symm) (h0.trans ha.symm) with h | h | h
    · exact absurd h hne
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  let G : Gluing Γ :=
    { x := x
      e := fun a => if a = u0 then s0 else s1
      e_mem := fun a => by
        by_cases h : a = u0
        · exact Or.inl (if_pos h)
        · exact Or.inr (if_neg h)
      inj := fun a b ha hb h => by
        have h' : (if a = u0 then s0 else s1) = (if b = u0 then s0 else s1) := h
        have h10 : ∀ c, c = u1 → c ≠ u0 := fun c hc h => hne (h.symm.trans hc)
        rcases hmem a ha with ha' | ha' <;> rcases hmem b hb with hb' | hb'
        · rw [ha', hb']
        · rw [if_pos ha', if_neg (h10 b hb')] at h'
          exact absurd h' s01
        · rw [if_neg (h10 a ha'), if_pos hb'] at h'
          exact absurd h'.symm s01
        · rw [ha', hb']
      zero := ⟨u0, h0, if_pos rfl⟩
      one := Or.inl ⟨u1, h1, if_neg hne.symm⟩
      one_free := fun ⟨j, hj⟩ => absurd (hj ▸ hx) (Γ.val.mark_not_mem_nodes j)
      count := by
        have hpos : 0 < Γ.val.curve.nodes.ncard :=
          (ncard_pos (hs := Γ.val.curve.nodes_finite)).2 ⟨x, hx⟩
        rw [ncard_diff_singleton_of_mem hx Γ.val.curve.nodes_finite,
          Γ.val.curve.fibre_ncard_of_mem_nodes hx]
        omega }
  exact G.lift_point hg

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereAttachment

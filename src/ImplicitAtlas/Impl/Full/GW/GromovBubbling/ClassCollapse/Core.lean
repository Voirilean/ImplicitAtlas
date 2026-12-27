import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse.Local

/-! Nearby fibres of a holomorphic nodal family collapse onto the central fibre preserving the
fundamental class. The proof combines the surface theory of fundamental classes, the homology of a
nodal curve and the collapse map. -/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom
open Set
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse

/-- Pushing forward commutes with passing to relative homology. -/
theorem relMap_absToRel {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {A : Set Y} {B : Set Z} (hf : ∀ y ∈ A, f y ∈ B) (c : Homology 2 Y) :
    relMap f hf 2 (absToRel A 2 c) = absToRel B 2 (homologyMap f 2 c) := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    ((relBoundaries (∅ : Set Y) 2).comap (relCycles (∅ : Set Y) 2).subtype) c
  refine congrArg (Submodule.Quotient.mk (p := (relBoundaries B 2).comap
    (relCycles B 2).subtype)) (Subtype.ext ?_)
  show pushChain f 2 (pushChain (ContinuousMap.id Y) 2 x) =
    pushChain (ContinuousMap.id Z) 2 (pushChain f 2 x)
  rw [pushChain_id, pushChain_id]

/-- A nodal curve has finitely many branch points. -/
theorem branchPoints_finite (Γ : NodalCurve) : Γ.branchPoints.Finite := by
  have hfib : ∀ c : Γ.C, (Γ.ν ⁻¹' {c}).Finite := by
    intro c
    by_cases h : ∃ a b : Γ.N, a ≠ b ∧ Γ.ν a = c ∧ Γ.ν b = c
    · obtain ⟨a, b, hne, ha, hb⟩ := h
      refine (toFinite ({a, b} : Set Γ.N)).subset fun x hx => ?_
      rcases Γ.fibre_le_two a b x (ha.trans hb.symm) (ha.trans (Eq.symm hx)) with h | h | h
      · exact absurd h hne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · refine Set.Subsingleton.finite fun x hx y hy => ?_
      by_contra hne
      exact h ⟨x, y, hne, hx, hy⟩
  refine (Γ.nodes_finite.preimage' fun c _ => hfib c).subset ?_
  rintro a ⟨b, hne, hab⟩
  exact ⟨a, b, hne, rfl, hab.symm⟩

/-- Finitely many points away from the branch points meet every component. -/
theorem exists_points (Γ : NodalCurve) : ∃ Q : Set Γ.N, Q.Finite ∧ Disjoint Q Γ.branchPoints ∧
    ∀ x, ∃ p ∈ Q, p ∈ connectedComponent x := by
  have : LocallyConnectedSpace Γ.N := ChartedSpace.locallyConnectedSpace ℂ Γ.N
  have hne : ∀ x : Γ.N, (connectedComponent x \ Γ.branchPoints).Nonempty := by
    intro x
    refine (Set.Infinite.diff ?_ (branchPoints_finite Γ)).nonempty
    set e := chartAt ℂ x with he
    have hxs : x ∈ e.source := mem_chart_source ℂ x
    have hW : IsOpen (e.target ∩ e.symm ⁻¹' connectedComponent x) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_connectedComponent
    have hxW : e x ∈ e.target ∩ e.symm ⁻¹' connectedComponent x := by
      refine ⟨e.map_source hxs, ?_⟩
      show e.symm (e x) ∈ connectedComponent x
      rw [e.left_inv hxs]
      exact mem_connectedComponent
    have hinf := infinite_of_mem_nhds (e x) (hW.mem_nhds hxW)
    refine (hinf.image (e.symm.injOn.mono inter_subset_left)).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  choose q hq using hne
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Γ.N => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩)
  refine ⟨q '' t, t.finite_toSet.image q, ?_, fun x => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨y, -, rfl⟩
    exact (hq y).2
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine ⟨q y, mem_image_of_mem q hy, ?_⟩
    rw [← connectedComponent_eq hxy]
    exact (hq y).1

set_option maxHeartbeats 1600000 in
theorem core
    (hsurf : ∀ S : AN.NormalizingSurface,
    (∃ c : AN.SingHom.Homology 2 S.carrier, AN.IsFundamentalClass S c) ∧
    (∀ z : S.carrier, (AN.localOrientationClasses S z).Subsingleton) ∧
    (∀ P : Set S.carrier, (∀ x : S.carrier, ∃ p ∈ P, p ∈ connectedComponent x) →
      ∀ c : AN.SingHom.Homology 2 S.carrier,
        (∀ p ∈ P, AN.SingHom.absToRel ({p}ᶜ : Set S.carrier) 2 c = 0) → c = 0))
    (hglue : ∀ Γ : GW.NodalCurve,
    Function.Bijective (AN.SingHom.homologyMap (⟨Γ.ν, Γ.isQuotientMap.continuous⟩ : C(Γ.N, Γ.C)) 2) ∧
    ∀ p : Γ.N, p ∉ Γ.branchPoints →
      ∀ h : (∀ y ∈ ({p}ᶜ : Set Γ.N), Γ.ν y ∈ ({Γ.ν p}ᶜ : Set Γ.C)),
        Function.Injective
          (AN.SingHom.relMap (⟨Γ.ν, Γ.isQuotientMap.continuous⟩ : C(Γ.N, Γ.C)) h 2))
    (hretract : ∀ {g m : ℕ} (P : DM.CurvePatch g m), CurvePatchHolomorphic P →
    ∀ (b₀ : P.B) (Q : Set (P.obj b₀).val.curve.N), Q.Finite →
      Disjoint Q (P.obj b₀).val.curve.branchPoints →
    ∀ (U : Set (P.T × P.T)), IsOpen U → Set.diagonal P.T ⊆ U →
    ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧
      ∀ b ∈ V, ∃ φ : C((P.obj b).val.curve.C, (P.obj b₀).val.curve.C),
        (∀ z : (P.obj b).val.curve.C, ((P.realise b z).val, (P.realise b₀ (φ z)).val) ∈ U) ∧
        ∀ q ∈ Q, ∃ h : PartialHomeomorph (P.obj b).val.curve.N (P.obj b₀).val.curve.N,
          ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h h.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h.symm h.target ∧
          q ∈ h.target ∧
          (∀ y ∈ h.source, φ ((P.obj b).val.curve.ν y) = (P.obj b₀).val.curve.ν (h y)) ∧
          (∀ y, φ ((P.obj b).val.curve.ν y) = (P.obj b₀).val.curve.ν q → y ∈ h.source)) :
    ∀ {g m : ℕ} (P : DM.CurvePatch g m), CurvePatchHolomorphic P →
    ∀ (b₀ : P.B) (U : Set (P.T × P.T)), IsOpen U → Set.diagonal P.T ⊆ U →
    ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧
      ∀ b ∈ V, ∃ φ : C((P.obj b).val.curve.C, (P.obj b₀).val.curve.C),
        (∀ z : (P.obj b).val.curve.C,
          ((P.realise b z).val, (P.realise b₀ (φ z)).val) ∈ U) ∧
        ∀ (c : AN.SingHom.Homology 2 (P.obj b).val.curve.surface.carrier),
          AN.IsFundamentalClass (P.obj b).val.curve.surface c →
          ∃ c₀ : AN.SingHom.Homology 2 (P.obj b₀).val.curve.surface.carrier,
            AN.IsFundamentalClass (P.obj b₀).val.curve.surface c₀ ∧
            AN.SingHom.homologyMap
              (φ.comp ⟨(P.obj b).val.curve.ν, (P.obj b).val.curve.isQuotientMap.continuous⟩) 2 c =
              AN.SingHom.homologyMap
                ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩ 2 c₀ := by
  intro g m P hP b₀ U hU hd
  obtain ⟨Q, hQf, hQE, hQ⟩ := exists_points (P.obj b₀).val.curve
  obtain ⟨V, hV, hb, H⟩ :=
    hretract P hP b₀ Q hQf hQE U hU hd
  refine ⟨V, hV, hb, fun b hbV => ?_⟩
  obtain ⟨φ, hφU, hφQ⟩ := H b hbV
  refine ⟨φ, hφU, fun c hc => ?_⟩
  obtain ⟨⟨c₀, hc₀⟩, hsub, hdet⟩ :=
    hsurf (P.obj b₀).val.curve.surface
  refine ⟨c₀, hc₀, ?_⟩
  obtain ⟨hbij, hinj⟩ :=
    hglue (P.obj b₀).val.curve
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : C((P.obj b₀).val.curve.surface.carrier, (P.obj b₀).val.curve.C),
      ν₀ = ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩ := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : C((P.obj b).val.curve.surface.carrier, (P.obj b₀).val.curve.C),
      ψ = φ.comp ⟨(P.obj b).val.curve.ν, (P.obj b).val.curve.isQuotientMap.continuous⟩ :=
    ⟨_, rfl⟩
  rw [← hν₀, ← hψdef]
  obtain ⟨d, hd'⟩ : ∃ d, homologyMap ν₀ 2 d = homologyMap ψ 2 c := by
    rw [hν₀]
    exact hbij.2 (homologyMap ψ 2 c)
  refine hd'.symm.trans (congrArg (homologyMap ν₀ 2) ?_)
  rw [← sub_eq_zero]
  refine hdet Q hQ _ fun p hp => ?_
  rw [map_sub, sub_eq_zero]
  have hpE : p ∉ (P.obj b₀).val.curve.branchPoints := disjoint_left.1 hQE hp
  have hsingle : ∀ y, (P.obj b₀).val.curve.ν y = (P.obj b₀).val.curve.ν p → y = p := by
    intro y hy
    by_contra hne
    exact hpE ⟨y, Ne.symm hne, hy.symm⟩
  obtain ⟨h, hh, hh', hpt, hφh, hpre⟩ := hφQ p hp
  have hψh : ∀ y ∈ h.source, ψ y = ν₀ (h y) := fun y hy => by
    rw [hψdef, hν₀]
    exact hφh y hy
  have hq : h.symm p ∈ h.source := h.map_target hpt
  have hqp : h (h.symm p) = p := h.right_inv hpt
  have hψx : ∀ y ∈ ({h.symm p}ᶜ : Set (P.obj b).val.curve.surface.carrier),
      ψ y ∈ ({ν₀ p}ᶜ : Set (P.obj b₀).val.curve.C) := by
    intro y hy hyp
    rw [mem_singleton_iff, hψdef, hν₀] at hyp
    have hys : y ∈ h.source := hpre y hyp
    have h1 : h y = p := hsingle _ ((hφh y hys).symm.trans hyp)
    refine hy ?_
    rw [mem_singleton_iff, ← h1]
    exact (h.left_inv hys).symm
  have hνx : ∀ y ∈ ({p}ᶜ : Set (P.obj b₀).val.curve.surface.carrier),
      ν₀ y ∈ ({ν₀ p}ᶜ : Set (P.obj b₀).val.curve.C) := by
    intro y hy hyp
    rw [mem_singleton_iff, hν₀] at hyp
    exact hy (hsingle y hyp)
  have hinj' : Function.Injective (relMap ν₀ hνx 2) := by
    subst hν₀
    exact hinj p hpE hνx
  apply hinj'
  obtain ⟨γ', hγ', heq⟩ := local_class (S' := (P.obj b).val.curve.surface)
    (S := (P.obj b₀).val.curve.surface) ψ ν₀ h hh hh' hψh (h.symm p) hq p hqp (ν₀ p) hψx hνx
    (hc (h.symm p))
  have hγp : γ' = absToRel ({p}ᶜ : Set (P.obj b₀).val.curve.surface.carrier) 2 c₀ :=
    hsub p hγ' (hc₀ p)
  rw [← hγp, ← heq, relMap_absToRel ν₀ hνx, relMap_absToRel ψ hψx, hd']

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse

end

# PRATLAS-ORI-MODEL: machine-checked proof draft for reuse

This is a **reference draft in the project's shared notes, not an accepted/mainline Lean implementation**. Current card holder can copy the exact code into the designated owned file, add paper-aligned notes, run formal CHECK/ACCEPTANCE independently. No claim of ORI existence beyond this subgoal.

- Intended path: src/ImplicitAtlas/Impl/Full/XP/TerminalAtlas/OrientationExistence/Model.lean
- Model.lean SHA-256: a917fb8f29077db891002b1488e38b413281641ec9f7e596ebfae953463170b7
- Current locked target SHA-256: ad31d2ae485a5bfae804c281ddd8346bbbd83e59b2c6dbab71352c55d465fd50
- Current OrientationExistenceParts.lean (locked spec) content SHA-256: 29d2d8cc702c16f0113ddf4d9220a7e8c42928e40a5f81658c4defff6cf2918d
- General proof scratch LEAN c33a6d69-8272-44ee-8732-1dab26d67353 PASSED. Exact final draft used in SPLIT_TYPECHECK 874fc0e7-35d8-4966-b89a-a37199506c1b PASSED.
- Pardon v6 3.1.1(ix)(x), 3.2.1–3: finite free kernel gives a common open slice of the actual zero locus; the actual footprint is an open embedding on that slice. Restrict the Euclidean/half-space projection to its zero section, read it into the lower regular chart using that embedding, take its product with the normal coordinate and compose. Every center, footprint slice, normal and boundary equation is verified. No extra assumption, no arbitrary global section.

Exact draft:

```lean
import ImplicitAtlas.Specs.Full.GA.OrientationExistenceParts
open Set
noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.OrientationExistence

/-- A point separated from each nonidentity finite translate admits one open
neighbourhood disjoint from each of its nonidentity translates. This is the
local free quotient slice in Pardon 3.1.1(ix)--(x). -/
theorem finiteSlice {G T : Type} [Finite G] [TopologicalSpace T] [T2Space T]
    (a : G → T → T) (e : G) (x : T)
    (ha : ∀ g, Continuous (a g))
    (hfree : ∀ g, a g x = x → g = e) :
    ∃ U : Set T, IsOpen U ∧ x ∈ U ∧
      ∀ g, g ≠ e → ∀ u ∈ U, ∀ v ∈ U, a g u ≠ v := by
  classical
  have hW : ∀ g : G, ∃ W : Set T, IsOpen W ∧ x ∈ W ∧
      (g ≠ e → ∀ u ∈ W, ∀ v ∈ W, a g u ≠ v) := by
    intro g
    by_cases hg : g = e
    · exact ⟨univ, isOpen_univ, mem_univ x, fun h => (h hg).elim⟩
    · have hne : a g x ≠ x := fun h => hg (hfree g h)
      obtain ⟨V, W, hV, hW, hx, hx', hd⟩ := t2_separation hne
      refine ⟨W ∩ a g ⁻¹' V, hW.inter (hV.preimage (ha g)), ⟨hx', hx⟩, ?_⟩
      intro _ u hu v hv heq
      exact (Set.disjoint_left.mp hd) hu.2 (heq.symm ▸ hv.1)
  choose W hWopen hWx hWsep using hW
  refine ⟨⋂ g, W g, isOpen_iInter_of_finite hWopen, mem_iInter.mpr hWx, ?_⟩
  intro g hg u hu v hv
  exact hWsep g hg u (mem_iInter.mp hu g) v (mem_iInter.mp hv g)

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {d : ℤ}

/-- On a small open neighbourhood in the actual added-coordinate zero locus,
the footprint is injective. The finite kernel and freeness are the original
atlas data, not a global section of the quotient. -/
theorem footprintInjectiveSlice (A : Atlas X ι d) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) :
    ∃ U : Set ↥(extraZero A.charts I J), IsOpen U ∧
      (⟨z.val, p.mem_extraZero⟩ : ↥(extraZero A.charts I J)) ∈ U ∧
      Set.InjOn (A.transitions.psi I J h) U := by
  classical
  let K := gammaKernel A.lab h
  let a : K → A.charts.space J → A.charts.space J :=
    fun g => A.charts.act J g.val
  let e : K := 1
  have hfree : ∀ g : K, a g z.val = z.val → g = e := by
    intro g hg
    apply Subtype.ext
    exact (A.lifts I J h z.val y.val p y.property).2.2 g.val g.property hg
  obtain ⟨W, hWo, hWz, hWs⟩ :=
    finiteSlice a e z.val (fun g => A.charts.act_continuous J g.val) hfree
  refine ⟨Subtype.val ⁻¹' W, hWo.preimage continuous_subtype_val, hWz, ?_⟩
  intro u hu v hv hp
  obtain ⟨g, hg, heq⟩ := (A.transitions.orbit I J h u v).mp hp
  let γ : K := ⟨g, hg⟩
  by_cases hγ : γ = e
  · have hg1 : g = 1 := congrArg Subtype.val hγ
    subst g
    apply Subtype.ext
    exact (A.charts.act_one J u.val).symm.trans heq
  · exact (hWs γ hγ u.val hu v.val hv heq).elim

/-- The actual footprint restricts to an open embedding of a neighbourhood in
the added-coordinate zero locus into the lower regular chart. Its values are
the original footprint and all points on the source are in the higher
regular locus. -/
theorem footprintOpenSlice (A : Atlas X ι d) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) :
    ∃ U : Set ↥(extraZero A.charts I J), IsOpen U ∧
      (⟨z.val, p.mem_extraZero⟩ : ↥(extraZero A.charts I J)) ∈ U ∧
      (∀ u ∈ U, u.val ∈ A.charts.reg J) ∧
      ∃ f : ↥U → A.Regular I, Topology.IsOpenEmbedding f ∧
        ∀ u : ↥U, (f u).val = (A.transitions.psi I J h u.val).val := by
  classical
  let F : ↥(extraZero A.charts I J) → A.charts.space I :=
    fun u => (A.transitions.psi I J h u).val
  have hFc : Continuous F := continuous_subtype_val.comp (A.transitions.cont I J h)
  have hFo : IsOpenMap F := (A.charts.foot_open I J h).isOpenMap_subtype_val.comp
    (A.transitions.opn I J h)
  have hz : F ⟨z.val, p.mem_extraZero⟩ = y.val := by
    obtain ⟨h', hz', heq⟩ := p
    exact heq
  obtain ⟨V, hVo, hzV, hVi⟩ := footprintInjectiveSlice A I J h y z p
  let U := V ∩ (F ⁻¹' A.charts.reg I)
  have hU : IsOpen U := hVo.inter ((A.reg_open I).preimage hFc)
  have hzU : (⟨z.val, p.mem_extraZero⟩ : ↥(extraZero A.charts I J)) ∈ U :=
    ⟨hzV, by change F ⟨z.val, p.mem_extraZero⟩ ∈ A.charts.reg I; rw [hz]; exact y.property⟩
  let f : ↥U → A.Regular I := fun u => ⟨F u.val, u.property.2⟩
  have hfc : Continuous f := (hFc.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := by
    intro a b heq
    apply Subtype.ext
    apply hVi a.property.1 b.property.1
    exact Subtype.ext (congrArg (fun r : A.Regular I => r.val) heq)
  have hfo : IsOpenMap f := by
    intro O ho
    have H : IsOpen ((F ∘ (Subtype.val : ↥U → _)) '' O) :=
      hFo.comp hU.isOpenMap_subtype_val O ho
    have he : f '' O = Subtype.val ⁻¹' ((F ∘ (Subtype.val : ↥U → _)) '' O) := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, hw⟩
        exact ⟨u, hu, Subtype.ext hw⟩
    rw [he]
    exact H.preimage continuous_subtype_val
  refine ⟨U, hU, hzU, ?_, f, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hfc hfi hfo, fun _ => rfl⟩
  intro u hu
  have hfoot : Foot A.transitions I J u.val (F u) := ⟨h, u.property, rfl⟩
  exact (A.lifts I J h _ _ hfoot hu.2).1

theorem extraZero_iff_added (A : Atlas X ι d) (I J : Finset ι) (w : A.charts.space J) :
    w ∈ extraZero A.charts I J ↔ added A.charts I J w = 0 := by
  constructor
  · intro h
    funext a
    exact h ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ (Finset.mem_sdiff.mp a.property).2
  · intro h a ha
    exact congrFun h ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, ha⟩⟩

/-- The Euclidean local projection gives a product chart on the actual lower
regular chart by reading its zero slice via the free-kernel footprint embedding.
The boundary property follows from equality of the first projection coordinate,
not from a global trivialization. -/
theorem makeNormalModel {M : Type} [TopologicalSpace M]
    (A : Atlas X ι d) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val)
    (e : PartialHomeomorph (A.charts.space J) (M × E A.lab (J \ I)))
    (he : z.val ∈ e.source)
    (hn : ∀ w ∈ e.source, (e w).2 = added A.charts I J w)
    (hb : ∀ u ∈ e.source, ∀ v ∈ e.source, (e u).1 = (e v).1 →
      (u ∈ A.charts.bd J ↔ v ∈ A.charts.bd J)) :
    Nonempty (NormalModel A I J y z) := by
  classical
  obtain ⟨U, hU, hzU, hUr, f, hfe, hf⟩ := footprintOpenSlice A I J h y z p
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  let s : M → M × E A.lab (J \ I) := fun m => (m, 0)
  have hsc : Continuous s := continuous_id.prod_mk continuous_const
  let V : Set M := s ⁻¹' (e.target ∩ e.symm ⁻¹' W)
  have hV : IsOpen V := (e.continuousOn_symm.isOpen_inter_preimage e.open_target hW).preimage hsc
  have hz0 : (e z.val).2 = 0 := (hn z.val he).trans ((extraZero_iff_added A I J z.val).mp p.mem_extraZero)
  have hzpair : s (e z.val).1 = e z.val := Prod.ext rfl hz0.symm
  have hzV : (e z.val).1 ∈ V := by
    change s (e z.val).1 ∈ e.target ∩ e.symm ⁻¹' W
    rw [hzpair]
    refine ⟨e.map_source he, ?_⟩
    change e.symm (e z.val) ∈ W
    rw [e.left_inv he]
    have hz' : (⟨z.val,p.mem_extraZero⟩ : ↥(extraZero A.charts I J)) ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hzU
    exact hz'
  let b : ↥V → ↥(extraZero A.charts I J) := fun v =>
    ⟨e.symm (s v.val), (extraZero_iff_added A I J _).mpr (by
      have ht : s v.val ∈ e.target := v.property.1
      have hsrc := e.map_target ht
      rw [← hn _ hsrc, e.right_inv ht])⟩
  have hbU (v : ↥V) : b v ∈ U := by
    rw [← hWU]
    exact v.property.2
  have hbc : Continuous b := by
    apply Continuous.subtype_mk
    exact e.continuousOn_symm.comp_continuous (hsc.comp continuous_subtype_val) (fun v => v.property.1)
  have hbi : Function.Injective b := by
    intro u v hv
    apply Subtype.ext
    have h0 := congrArg (fun a : ↥(extraZero A.charts I J) => e a.val) hv
    change e (e.symm (s u.val)) = e (e.symm (s v.val)) at h0
    rw [e.right_inv u.property.1, e.right_inv v.property.1] at h0
    exact congrArg Prod.fst h0
  have hbo : IsOpenMap b := by
    intro O hO
    obtain ⟨T, hT, hTO⟩ := isOpen_induced_iff.mp hO
    have hi : b '' O = Subtype.val ⁻¹' (e.source ∩ (fun w => (e w).1) ⁻¹' T ∩ W) := by
      ext w
      constructor
      · rintro ⟨v, hv, heq⟩
        subst w
        have ht : s v.val ∈ e.target := v.property.1
        change e.symm (s v.val) ∈ e.source ∩ (fun w => (e w).1) ⁻¹' T ∩ W
        refine ⟨⟨e.map_target ht, ?_⟩, v.property.2⟩
        change (e (e.symm (s v.val))).1 ∈ T
        rw [e.right_inv ht]
        change v.val ∈ T
        have hv' : v ∈ Subtype.val ⁻¹' T := hTO.symm ▸ hv
        exact hv'
      · intro hw
        have hs : w.val ∈ e.source := hw.1.1
        have hsecond : (e w.val).2 = 0 := (hn _ hs).trans ((extraZero_iff_added A I J _).mp w.property)
        have hpair : s (e w.val).1 = e w.val := Prod.ext rfl hsecond.symm
        have hv : (e w.val).1 ∈ V := by
          change s (e w.val).1 ∈ e.target ∩ e.symm ⁻¹' W
          rw [hpair]
          refine ⟨e.map_source hs, ?_⟩
          change e.symm (e w.val) ∈ W
          rw [e.left_inv hs]
          exact hw.2
        refine ⟨⟨(e w.val).1, hv⟩, hTO ▸ hw.1.2, ?_⟩
        apply Subtype.ext
        change e.symm (s (e w.val).1) = w.val
        rw [hpair, e.left_inv hs]
    rw [hi]
    exact (((continuous_fst.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source hT).inter hW).preimage continuous_subtype_val
  let bU : ↥V → ↥U := fun v => ⟨b v,hbU v⟩
  have hbcU : Continuous bU := hbc.subtype_mk _
  have hbiU : Function.Injective bU := fun u v eq => hbi (congrArg Subtype.val eq)
  have hboU : IsOpenMap bU := by
    intro O ho
    have hi : bU '' O = Subtype.val ⁻¹' (b '' O) := by
      ext w
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,hv,rfl⟩
      · rintro ⟨v,hv,heq⟩
        exact ⟨v,hv,Subtype.ext heq⟩
    rw [hi]
    exact (hbo _ ho).preimage continuous_subtype_val
  let a : ↥V → A.Regular I := f ∘ bU
  have hae : Topology.IsOpenEmbedding a :=
    hfe.comp (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hbcU hbiU hboU)
  letI : Nonempty ↥V := ⟨⟨(e z.val).1,hzV⟩⟩
  letI : Nonempty (A.Regular J) := ⟨z⟩
  have hVe : Topology.IsOpenEmbedding (Subtype.val : ↥V → M) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_subtype_val Subtype.val_injective hV.isOpenMap_subtype_val
  let vInc := hVe.toPartialHomeomorph (Subtype.val : ↥V → M)
  let an := hae.toPartialHomeomorph a
  let ac : PartialHomeomorph M (A.Regular I) := vInc.symm.trans an
  have hacSource : ac.source = V := by
    rw [PartialHomeomorph.trans_source, PartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toPartialHomeomorph_target, Topology.IsOpenEmbedding.toPartialHomeomorph_source]
    simp
  have hacApply (m : M) (hm : m ∈ V) : ac m = a ⟨m,hm⟩ := by
    have H : vInc ⟨m,hm⟩ = m := rfl
    have Hs : (⟨m,hm⟩ : ↥V) ∈ vInc.source := by
      rw [Topology.IsOpenEmbedding.toPartialHomeomorph_source]
      exact mem_univ _
    change an (vInc.symm m) = a ⟨m,hm⟩
    have eq : vInc.symm m = (⟨m,hm⟩ : ↥V) :=
      (congrArg (fun t => vInc.symm t) H.symm).trans (vInc.left_inv Hs)
    rw [eq]
    rfl
  have hrE : Topology.IsOpenEmbedding (Subtype.val : A.Regular J → A.charts.space J) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_subtype_val
      Subtype.val_injective (A.reg_open J).isOpenMap_subtype_val
  let rInc := hrE.toPartialHomeomorph (Subtype.val : A.Regular J → A.charts.space J)
  let chart := (rInc.trans e).trans (ac.prod (PartialHomeomorph.refl (E A.lab (J \ I))))
  have hsource (w : A.Regular J) : w ∈ chart.source ↔
      w.val ∈ e.source ∧ (e w.val).1 ∈ V := by
    have hprod : (ac.prod (PartialHomeomorph.refl (E A.lab (J \ I)))).source = V ×ˢ univ := by
      rw [PartialHomeomorph.prod_source, hacSource, PartialHomeomorph.refl_source]
    have hreg : (rInc.trans e).source = Subtype.val ⁻¹' e.source := by
      rw [PartialHomeomorph.trans_source]
      change (rInc.source ∩ (fun w : A.Regular J => w.val) ⁻¹' e.source) = _
      rw [Topology.IsOpenEmbedding.toPartialHomeomorph_source, univ_inter]
    change w ∈ ((rInc.trans e).trans (ac.prod (PartialHomeomorph.refl (E A.lab (J \ I))))).source ↔ _
    rw [PartialHomeomorph.trans_source, hreg, hprod]
    change (w.val ∈ e.source ∧ e w.val ∈ V ×ˢ univ) ↔ _
    simp
  have hchart (w : A.Regular J) :
      chart w = (ac (e w.val).1,(e w.val).2) := rfl
  have hfzero (w : A.Regular J) (hw : w ∈ chart.source)
      (hzero : w.val ∈ extraZero A.charts I J) :
      Foot A.transitions I J w.val (chart w).1.val := by
    obtain ⟨hs,hbV⟩ := (hsource w).mp hw
    have hp : s (e w.val).1 = e w.val :=
      Prod.ext rfl ((hn _ hs).trans ((extraZero_iff_added A I J _).mp hzero)).symm
    refine ⟨h,hzero,?_⟩
    rw [hchart, hacApply _ hbV]
    -- actual footprint comparison from the open slice
    have hbval : (b ⟨(e w.val).1,hbV⟩).val = w.val := by
      change e.symm (s (e w.val).1) = w.val
      rw [hp, e.left_inv hs]
    have hbe : (b ⟨(e w.val).1,hbV⟩) = ⟨w.val,hzero⟩ := Subtype.ext hbval
    change (A.transitions.psi I J h ⟨w.val,hzero⟩).val = (f (bU ⟨(e w.val).1,hbV⟩)).val
    rw [hf]
    exact congrArg (fun v => (A.transitions.psi I J h v).val) hbe.symm
  refine ⟨{ projection := (A.lifts I J h z.val y.val p y.property).2.1
            chart := chart
            atSource := (hsource z).mpr ⟨he,hzV⟩
            atPoint := ?_
            normal := ?_
            slice := hfzero
            boundary := ?_ }⟩
  · apply Prod.ext
    · apply Subtype.ext
      obtain ⟨h',hz',hp'⟩ := hfzero z ((hsource z).mpr ⟨he,hzV⟩) p.mem_extraZero
      obtain ⟨h'',hz'',hp''⟩ := p
      exact hp'.symm.trans hp''
    · rw [hchart]
      exact hz0
  · intro w hw
    rw [hchart]
    exact hn _ ((hsource w).mp hw).1
  · intro w hw
    obtain ⟨hs,hbV⟩ := (hsource w).mp hw
    let w₀ := b ⟨(e w.val).1,hbV⟩
    have hsrc : w₀.val ∈ e.source := e.map_target (⟨(e w.val).1,hbV⟩ : ↥V).property.1
    have heq : (e w.val).1 = (e w₀.val).1 := by
      change (e w.val).1 = (e (e.symm (s (e w.val).1))).1
      rw [e.right_inv hbV.1]
    have hh : Foot A.transitions I J w₀.val (chart w).1.val := by
      rw [hchart, hacApply _ hbV]
      refine ⟨h,w₀.property,?_⟩
      change (A.transitions.psi I J h w₀).val = (f (bU ⟨(e w.val).1,hbV⟩)).val
      rw [hf]
    exact (hb w.val hs w₀.val hsrc heq).trans (A.compatible.2.2.2.2.2.2 _ _ _ _ hh)

theorem normalModelExistence (A : Atlas X ι d) : NormalModelExistence A := by
  intro I J h y z p
  rcases (A.lifts I J h z.val y.val p y.property).2.1 with
    ⟨m,hm,e,he,hn⟩ | ⟨m,hm,e,he,hz,hn⟩
  · exact makeNormalModel A I J h y z p e he (fun w hw => (hn w hw).1)
      (fun u hu v hv _ => iff_of_false (hn u hu).2 (hn v hv).2)
  · refine makeNormalModel A I J h y z p e he (fun w hw => (hn w hw).1) ?_
    intro u hu v hv heq
    rw [(hn u hu).2, (hn v hv).2, heq]

/-- Full unconditional normal-model existence, obtained from the original atlas axioms. -/
theorem allNormalModels : AllNormalModels := fun _ _ _ _ _ _ _ A => normalModelExistence A

end ImplicitAtlas.Full.GA.Impl.OrientationExistence
end
```

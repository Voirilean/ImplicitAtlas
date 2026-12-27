import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

/-!
# Uniqueness of stabilizations

Two contractions of the same marked nodal curve onto targets without unstable rational
components on which compatible maps are constant have isomorphic targets
(Pardon, arXiv:1309.2370, §9.1; the separation step of McDuff–Salamon Thm. 5.5.3).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

namespace ImplicitAtlas.Impl.Full.GW.GromovSeparated

variable {g n : ℕ}

/-- A component of the normalization is collapsed by `q` when `q ∘ ν` is constant on it. -/
def Collapsed (A B : NodalCurve) (q : A.C → B.C) (x : A.N) : Prop :=
  ∀ x' ∈ connectedComponent x, q (A.ν x') = q (A.ν x)

/-- The structural properties of a contraction. -/
structure Contr (A B : NodalCurve) (q : A.C → B.C) : Prop where
  quot : Topology.IsQuotientMap q
  conn : ∀ y, IsPreconnected (q ⁻¹' {y})
  sect : ∃ (S : Set A.N) (f : A.N → B.N) (j : B.N → A.N),
    IsClopen S ∧ (∀ x ∈ S, Collapsed A B q x) ∧
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f Sᶜ ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j ∧
    (∀ y, j y ∈ Sᶜ ∧ f (j y) = y) ∧
    (∀ x ∈ Sᶜ, j (f x) = x ∧ B.ν (f x) = q (A.ν x))

theorem component_subset_compl {N : Type} [TopologicalSpace N] {S : Set N} (hS : IsClopen S)
    {x : N} (hx : x ∈ Sᶜ) : connectedComponent x ⊆ Sᶜ :=
  isPreconnected_connectedComponent.subset_isClopen hS.compl
    ⟨x, mem_connectedComponent, hx⟩

theorem mem_component_of_mapsTo {N N' : Type} [TopologicalSpace N] [TopologicalSpace N']
    {S : Set N} (hS : IsClopen S) {f : N → N'} (hf : ContinuousOn f Sᶜ) {x x' : N}
    (hx : x ∈ Sᶜ) (hx' : x' ∈ connectedComponent x) : f x' ∈ connectedComponent (f x) :=
  (isPreconnected_connectedComponent.image f (hf.mono (component_subset_compl hS hx)))
    |>.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩ ⟨x', hx', rfl⟩

/-- A component mapped injectively by the section data is not collapsed. -/
theorem not_collapsed_of_section {A B : NodalCurve} {q : A.C → B.C} {S : Set A.N}
    {f : A.N → B.N} {j : B.N → A.N} (hS : IsClopen S)
    (hsec : ∀ x ∈ Sᶜ, j (f x) = x ∧ B.ν (f x) = q (A.ν x)) {x : A.N} (hx : x ∈ Sᶜ) :
    ¬ Collapsed A B q x := by
  intro hc
  have hsub : connectedComponent x ⊆ j '' (B.ν ⁻¹' {q (A.ν x)}) := by
    intro x' hx'
    have h' := hsec x' (component_subset_compl hS hx hx')
    exact ⟨f x', by rw [mem_preimage, mem_singleton_iff, h'.2, hc x' hx'], h'.1⟩
  exact infinite_connectedComponent A.N x (((B.fibre_finite _).image j).subset hsub)

theorem isPreconnected_preimage_of_fibres {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {p : α → β} (hp : IsClosedMap p) (hsurj : Function.Surjective p)
    (hfib : ∀ y, IsPreconnected (p ⁻¹' {y})) {T : Set β} (hT : IsPreconnected T) :
    IsPreconnected (p ⁻¹' T) := by
  intro u v hu hv huv ⟨x, hxT, hxu⟩ ⟨x', hx'T, hx'v⟩
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hone : ∀ y ∈ T, p ⁻¹' {y} ⊆ u ∨ p ⁻¹' {y} ⊆ v := by
    intro y hy
    have hsub : p ⁻¹' {y} ⊆ p ⁻¹' T := preimage_mono (singleton_subset_iff.mpr hy)
    refine (isPreconnected_iff_subset_of_disjoint.mp (hfib y)) u v hu hv (hsub.trans huv) ?_
    exact subset_empty_iff.mp (hemp ▸ inter_subset_inter_left _ hsub)
  have hopen : ∀ w : Set α, IsOpen w → IsOpen (p '' wᶜ)ᶜ := fun w hw =>
    (hp _ hw.isClosed_compl).isOpen_compl
  have hmem : ∀ (w : Set α) (y : β), y ∈ (p '' wᶜ)ᶜ ↔ p ⁻¹' {y} ⊆ w := by
    intro w y
    constructor
    · intro h z hz
      by_contra hzw
      exact h ⟨z, hzw, hz⟩
    · rintro h ⟨z, hzw, hz⟩
      exact hzw (h hz)
  have hside : ∀ z ∈ p ⁻¹' T, z ∈ u → p ⁻¹' {p z} ⊆ u := by
    intro z hz hzu
    rcases hone (p z) hz with h | h
    · exact h
    · exact absurd (show z ∈ p ⁻¹' T ∩ (u ∩ v) from ⟨hz, hzu, h rfl⟩)
        (by rw [hemp]; exact not_mem_empty z)
  have hside' : ∀ z ∈ p ⁻¹' T, z ∈ v → p ⁻¹' {p z} ⊆ v := by
    intro z hz hzv
    rcases hone (p z) hz with h | h
    · exact absurd (show z ∈ p ⁻¹' T ∩ (u ∩ v) from ⟨hz, h rfl, hzv⟩)
        (by rw [hemp]; exact not_mem_empty z)
    · exact h
  have hcover : T ⊆ (p '' uᶜ)ᶜ ∪ (p '' vᶜ)ᶜ := by
    intro y hy
    rcases hone y hy with h | h
    · exact Or.inl ((hmem u y).mpr h)
    · exact Or.inr ((hmem v y).mpr h)
  obtain ⟨y, hyT, hyu, hyv⟩ := hT _ _ (hopen u hu) (hopen v hv) hcover
    ⟨p x, hxT, (hmem u _).mpr (hside x hxT hxu)⟩
    ⟨p x', hx'T, (hmem v _).mpr (hside' x' hx'T hx'v)⟩
  obtain ⟨z, rfl⟩ := hsurj y
  have hz : z ∈ p ⁻¹' T ∩ (u ∩ v) :=
    ⟨hyT, (hmem u _).mp hyu rfl, (hmem v _).mp hyv rfl⟩
  rw [hemp] at hz
  exact hz

theorem Contr.comp {A A₁ B : NodalCurve} {p : A.C → A₁.C} {r : A₁.C → B.C}
    (hp : Contr A A₁ p) (hr : Contr A₁ B r) : Contr A B (r ∘ p) := by
  haveI := A.compactSpace_C
  haveI := A₁.t2Space_C
  refine ⟨hr.quot.comp hp.quot, fun y => ?_, ?_⟩
  · rw [preimage_comp]
    exact isPreconnected_preimage_of_fibres hp.quot.continuous.isClosedMap hp.quot.surjective
      hp.conn (hr.conn y)
  · obtain ⟨S₁, f₁, j₁, hS₁, hc₁, hf₁, hj₁, hs₁, hr₁⟩ := hp.sect
    obtain ⟨S₂, f₂, j₂, hS₂, hc₂, hf₂, hj₂, hs₂, hr₂⟩ := hr.sect
    have hS : (S₁ ∪ (S₁ᶜ ∩ f₁ ⁻¹' S₂))ᶜ = S₁ᶜ ∩ f₁ ⁻¹' S₂ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_inter_iff, mem_preimage, not_or, not_and]
      exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    refine ⟨S₁ ∪ (S₁ᶜ ∩ f₁ ⁻¹' S₂), f₂ ∘ f₁, j₁ ∘ j₂, ?_, ?_, ?_, hj₁.comp hj₂, ?_, ?_⟩
    · refine hS₁.union ⟨?_, ?_⟩
      · exact hf₁.continuousOn.preimage_isClosed_of_isClosed hS₁.compl.isClosed hS₂.isClosed
      · exact hf₁.continuousOn.isOpen_inter_preimage hS₁.compl.isOpen hS₂.isOpen
    · rintro x (hx | ⟨hx, hx₂⟩) x' hx'
      · simp only [Function.comp_apply, hc₁ x hx x' hx']
      · have h' : x' ∈ S₁ᶜ := component_subset_compl hS₁ hx hx'
        simp only [Function.comp_apply]
        rw [← (hr₁ x' h').2, ← (hr₁ x hx).2]
        exact hc₂ _ hx₂ _ (mem_component_of_mapsTo hS₁ hf₁.continuousOn hx hx')
    · rw [hS]
      exact hf₂.comp (hf₁.mono inter_subset_left) (fun x hx => hx.2)
    · intro y
      rw [hS]
      refine ⟨⟨(hs₁ _).1, ?_⟩, ?_⟩
      · show f₁ (j₁ (j₂ y)) ∈ S₂ᶜ
        rw [(hs₁ _).2]
        exact (hs₂ y).1
      · simp only [Function.comp_apply, (hs₁ _).2, (hs₂ y).2]
    · intro x hx
      rw [hS] at hx
      refine ⟨?_, ?_⟩
      · simp only [Function.comp_apply, (hr₂ _ hx.2).1, (hr₁ x hx.1).1]
      · simp only [Function.comp_apply]
        rw [(hr₂ _ hx.2).2, (hr₁ x hx.1).2]

theorem contr_of_iso {A B : MarkedCurve g n} (e : MarkedCurve.Iso A B) :
    Contr A.curve B.curve e.hom := by
  refine ⟨e.toHomeomorph.isQuotientMap, fun y => ?_, ∅, e.lift, e.lift.symm,
    isClopen_empty, fun x hx => absurd hx (not_mem_empty x), e.lift.contMDiff.contMDiffOn,
    e.lift.symm.contMDiff, fun y => ⟨not_mem_empty _, e.lift.apply_symm_apply y⟩,
    fun x _ => ⟨e.lift.symm_apply_apply x, (e.hom_ν x).symm⟩⟩
  have : (e.hom ⁻¹' {y}).Subsingleton := fun a ha b hb =>
    e.hom.injective (ha.trans hb.symm)
  exact this.isPreconnected

theorem contr_of_contractsOne {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C}
    (hp : ContractsOne A B p) : Contr A.curve B.curve p := by
  obtain ⟨hquot, _, K, _, hfib, f, j, hf, hj, hfj, hjf⟩ := hp
  have hE : IsConnected (E A K) := by
    obtain ⟨x, hx⟩ := E_nonempty A K
    rw [E_eq_component A K hx]
    exact isConnected_connectedComponent
  refine ⟨hquot, fun y => ?_, E A K, f, j, isClopen_E A K, ?_, hf, hj, hfj, hjf⟩
  · obtain ⟨x₀, rfl⟩ := hquot.surjective y
    by_cases h₀ : x₀ ∈ A.curve.ν '' E A K
    · have h : p ⁻¹' {p x₀} = A.curve.ν '' E A K := by
        ext x
        rw [mem_preimage, mem_singleton_iff, hfib]
        constructor
        · rintro (rfl | ⟨hx, _⟩)
          · exact h₀
          · exact hx
        · exact fun hx => Or.inr ⟨hx, h₀⟩
      rw [h]
      exact hE.isPreconnected.image _ A.curve.isQuotientMap.continuous.continuousOn
    · have h : p ⁻¹' {p x₀} = {x₀} := by
        ext x
        rw [mem_preimage, mem_singleton_iff, hfib, mem_singleton_iff]
        exact ⟨fun h => h.elim id fun h' => absurd h'.2 h₀, Or.inl⟩
      rw [h]
      exact isPreconnected_singleton
  · intro x hx x' hx'
    have hx'E : x' ∈ E A K := by
      rw [E_eq_component A K hx]
      exact hx'
    exact (hfib _ _).mpr (Or.inr ⟨⟨x', hx'E, rfl⟩, ⟨x, hx, rfl⟩⟩)

theorem contr_of_contraction {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C}
    (hp : Contraction A B p) : Contr A.curve B.curve p := by
  induction hp with
  | iso e => exact contr_of_iso e
  | step h _ ih => exact (contr_of_contractsOne h).comp ih

/-- `w` is not constant on any unstable rational component. -/
def NoConst (D : MarkedCurve g n) {Y : Type} (w : D.curve.C → Y) : Prop :=
  ∀ K, unstableRational D K → ¬ ∀ z z' : D.curve.N, ConnectedComponents.mk z = K →
    ConnectedComponents.mk z' = K → w (D.curve.ν z) = w (D.curve.ν z')

/-- A point of a surviving component whose image is identified with another point is a
branch point. -/
theorem branch_of_fibre {A B : NodalCurve} {q : A.C → B.C} (hq : Contr A B q) {S : Set A.N}
    {f : A.N → B.N} {j : B.N → A.N} (hS : IsClopen S)
    (hsec : ∀ x ∈ Sᶜ, j (f x) = x ∧ B.ν (f x) = q (A.ν x)) {x : A.N} (hx : x ∈ Sᶜ)
    {z : A.C} (hz : z ≠ A.ν x) (hqz : q z = q (A.ν x)) : x ∈ A.branchPoints := by
  by_contra hb
  haveI := A.t2Space_C
  have hinj : ∀ x'' : A.N, A.ν x = A.ν x'' → x'' = x := by
    intro x'' h
    by_contra hne
    exact hb ⟨x'', fun h' => hne h'.symm, h⟩
  let T : Set A.N := j '' (B.ν ⁻¹' {q (A.ν x)})
  have hT : T.Finite := (B.fibre_finite _).image j
  let O : Set A.N := Sᶜ ∩ (T \ {x})ᶜ
  have hO : IsOpen O := hS.compl.isOpen.inter (hT.diff.isClosed.isOpen_compl)
  let W : Set A.C := (A.ν '' Oᶜ)ᶜ
  have hW : IsOpen W := (A.isClosedMap_ν _ hO.isClosed_compl).isOpen_compl
  have hxO : x ∈ O := ⟨hx, fun h => h.2 rfl⟩
  have hxW : A.ν x ∈ W := by
    rintro ⟨x'', hx'', h⟩
    rw [hinj x'' h.symm] at hx''
    exact hx'' hxO
  have hWF : ∀ z' ∈ W, q z' = q (A.ν x) → z' = A.ν x := by
    intro z' hz' hqz'
    obtain ⟨x'', rfl⟩ := A.ν_surjective z'
    have hx'' : x'' ∈ O := by
      by_contra h
      exact hz' ⟨x'', h, rfl⟩
    have h2 := hsec x'' hx''.1
    have hT' : x'' ∈ T := ⟨f x'', by rw [mem_preimage, mem_singleton_iff, h2.2, hqz'], h2.1⟩
    have : x'' = x := by
      by_contra hne
      exact hx''.2 ⟨hT', hne⟩
    rw [this]
  have hF := hq.conn (q (A.ν x))
  obtain ⟨z', hz'F, hz'W, hz'n⟩ := hF W {A.ν x}ᶜ hW isClosed_singleton.isOpen_compl
    (fun z' _ => by
      by_cases h : z' = A.ν x
      · exact Or.inl (h ▸ hxW)
      · exact Or.inr h)
    ⟨A.ν x, rfl, hxW⟩ ⟨z, hqz, hz⟩
  exact hz'n (hWF z' hz'W hz'F)

/-- Every component collapsed by a contraction is collapsed by any other structural
contraction onto a target without constant unstable components. -/
theorem collapsed_of_contraction {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C}
    (hp : Contraction A B p) :
    ∀ (D : MarkedCurve g n) (q : A.curve.C → D.curve.C), Contr A.curve D.curve q →
      (∀ i, q (A.mark i) = D.mark i) → ∀ {Y : Type} (w : D.curve.C → Y), NoConst D w →
      ∀ h : B.curve.C → Y, (∀ z, w (q z) = h (p z)) →
      ∀ x, Collapsed A.curve B.curve p x → Collapsed A.curve D.curve q x := by
  induction hp with
  | iso e =>
      intro D q _ _ Y w _ h _ x hx
      exact absurd hx (not_collapsed_of_section (A := _) (S := ∅) (f := e.lift)
        (j := e.lift.symm) isClopen_empty
        (fun x _ => ⟨e.lift.symm_apply_apply x, (e.hom_ν x).symm⟩) (not_mem_empty x))
  | @step A A₁ B p₁ r hp₁ _ ih =>
      intro D q hq hqm Y w hD h heq x hx
      have hc₁ := contr_of_contractsOne hp₁
      obtain ⟨_, hm₁, K, hK, hfib, f₁, j₁, hf₁, hj₁, hfj, hjf⟩ := hp₁
      obtain ⟨S, f, j, hS, hSc, hf, hj, hsec, hrec⟩ := hq.sect
      have hrec' : ∀ x ∈ Sᶜ, j (f x) = x ∧ D.curve.ν (f x) = q (A.curve.ν x) := hrec
      have hpE : ∀ x x' : A.curve.N, x ∈ E A K → x' ∈ E A K →
          p₁ (A.curve.ν x) = p₁ (A.curve.ν x') := fun x x' hx hx' =>
        (hfib _ _).mpr (Or.inr ⟨⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩⟩)
      have hEq : ∀ x ∈ E A K, Collapsed A.curve D.curve q x := by
        intro x hxE
        by_contra hnc
        have hxS : x ∈ Sᶜ := fun h => hnc (hSc x h)
        have hEx : E A K = connectedComponent x := E_eq_component A K hxE
        have hjW : ∀ y ∈ connectedComponent (f x), j y ∈ connectedComponent x := by
          intro y hy
          have h1 := (hj.continuous.mapsTo_connectedComponent (f x)) hy
          rwa [(hrec x hxS).1] at h1
        refine hD (ConnectedComponents.mk (f x)) ⟨?_, ?_⟩ ?_
        · have hmem : ∀ y : D.curve.N, ConnectedComponents.mk y = ConnectedComponents.mk (f x) →
              ConnectedComponents.mk (j y) = K := by
            intro y hy
            have h1 : j y ∈ E A K := hEx ▸ hjW y (ConnectedComponents.coe_eq_coe'.mp hy)
            exact h1
          have hmem' : ∀ z : A.curve.N, ConnectedComponents.mk z = K →
              ConnectedComponents.mk (f z) = ConnectedComponents.mk (f x) := by
            intro z hz
            have h1 : z ∈ connectedComponent x := hEx ▸ hz
            exact ConnectedComponents.coe_eq_coe'.mpr
              (mem_component_of_mapsTo hS hf.continuousOn hxS h1)
          have hzS : ∀ z : A.curve.N, ConnectedComponents.mk z = K → z ∈ Sᶜ := fun z hz =>
            component_subset_compl hS hxS (show z ∈ connectedComponent x from hEx ▸ hz)
          let φ : ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (f x)} : Set D.curve.N) ≃ₜ
              ↥(ConnectedComponents.mk ⁻¹' {K} : Set A.curve.N) :=
            { toFun := fun y => ⟨j y.1, hmem y.1 y.2⟩
              invFun := fun z => ⟨f z.1, hmem' z.1 z.2⟩
              left_inv := fun y => Subtype.ext (hsec y.1).2
              right_inv := fun z => Subtype.ext (hrec _ (hzS z.1 z.2)).1
              continuous_toFun := (hj.continuous.comp continuous_subtype_val).subtype_mk _
              continuous_invFun := by
                refine Continuous.subtype_mk ?_ _
                exact hf.continuousOn.comp_continuous continuous_subtype_val
                  (fun z => hzS z.1 z.2) }
          have hgen : D.curve.componentGenus (ConnectedComponents.mk (f x)) =
              A.curve.componentGenus K := by
            unfold NodalCurve.componentGenus
            congr 1
            exact ((VFC.rationalH 1).mapIso
              (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) φ)).toLinearEquiv.finrank_eq
          exact hgen.trans hK.1
        · have hsub : specialOn D (ConnectedComponents.mk (f x)) ⊆ f '' specialOn A K := by
            rintro y ⟨hy, hspec⟩
            have hjy : j y ∈ E A K := hEx ▸ hjW y (ConnectedComponents.coe_eq_coe'.mp hy)
            have hjS : j y ∈ Sᶜ := (hsec y).1
            have hν : D.curve.ν y = q (A.curve.ν (j y)) := by
              have h1 := (hrec (j y) hjS).2
              rwa [(hsec y).2] at h1
            refine ⟨j y, ⟨hjy, ?_⟩, (hsec y).2⟩
            rcases hspec with ⟨y', hne, hy'⟩ | ⟨i, hi⟩
            · have hjS' : j y' ∈ Sᶜ := (hsec y').1
              have hν' : D.curve.ν y' = q (A.curve.ν (j y')) := by
                have h1 := (hrec (j y') hjS').2
                rwa [(hsec y').2] at h1
              have hjne : j y ≠ j y' := fun h => hne (by
                have h1 := congrArg f h
                rwa [(hsec y).2, (hsec y').2] at h1)
              by_cases hsame : A.curve.ν (j y') = A.curve.ν (j y)
              · exact Or.inl ⟨j y', hjne, hsame.symm⟩
              · exact Or.inl (branch_of_fibre hq hS hrec' hjS hsame
                  (by rw [← hν', ← hy', hν]))
            · by_cases hsame : A.mark i = A.curve.ν (j y)
              · exact Or.inr ⟨i, hsame⟩
              · exact Or.inl (branch_of_fibre hq hS hrec' hjS hsame
                  (by rw [hqm, hi, hν]))
          exact ⟨(hK.2.1.image f).subset hsub,
            (ncard_le_ncard hsub (hK.2.1.image f)).trans
              ((ncard_image_le hK.2.1).trans hK.2.2)⟩
        · intro z z' hz hz'
          have key : ∀ y : D.curve.N, ConnectedComponents.mk y = ConnectedComponents.mk (f x) →
              w (D.curve.ν y) = h (r (p₁ (A.curve.ν (j y)))) ∧ j y ∈ E A K := by
            intro y hy
            have h1 := (hrec (j y) (hsec y).1).2
            rw [(hsec y).2] at h1
            exact ⟨by rw [h1, heq]; rfl,
              hEx ▸ hjW y (ConnectedComponents.coe_eq_coe'.mp hy)⟩
          rw [(key z hz).1, (key z' hz').1, hpE _ _ (key z hz).2 (key z' hz').2]
      have hES : E A K ⊆ S := by
        intro x hxE
        by_contra hxS
        exact not_collapsed_of_section hS hrec' hxS (hEq x hxE)
      have hqp : ∀ a b : A.curve.C, p₁ a = p₁ b → q a = q b := by
        intro a b hab
        rcases (hfib a b).mp hab with rfl | ⟨⟨xa, hxa, rfl⟩, ⟨xb, hxb, rfl⟩⟩
        · rfl
        · exact hEq xb hxb xa (E_eq_component A K hxb ▸ hxa)
      let q₁ : A₁.curve.C → D.curve.C := fun z => q (Function.surjInv hc₁.quot.surjective z)
      have hq₁ : ∀ z, q₁ (p₁ z) = q z := fun z =>
        hqp _ _ (Function.surjInv_eq hc₁.quot.surjective (p₁ z))
      have hq₁' : q₁ ∘ p₁ = q := funext hq₁
      have hq₁c : Continuous q₁ :=
        hc₁.quot.continuous_iff.mpr (hq₁' ▸ hq.quot.continuous)
      have hν₁ : ∀ x₁ : A₁.curve.N, A₁.curve.ν x₁ = p₁ (A.curve.ν (j₁ x₁)) := by
        intro x₁
        have h1 := (hjf (j₁ x₁) (hfj x₁).1).2
        rwa [(hfj x₁).2] at h1
      have hcontr : Contr A₁.curve D.curve q₁ := by
        refine ⟨?_, fun y => ?_, j₁ ⁻¹' S, f ∘ j₁, f₁ ∘ j, hS.preimage hj₁.continuous,
          ?_, ?_, ?_, ?_, ?_⟩
        · exact Topology.IsQuotientMap.of_comp hc₁.quot.continuous hq₁c (hq₁' ▸ hq.quot)
        · have : q₁ ⁻¹' {y} = p₁ '' (q ⁻¹' {y}) := by
            ext z
            constructor
            · intro hz
              obtain ⟨z₀, rfl⟩ := hc₁.quot.surjective z
              exact ⟨z₀, by rwa [mem_preimage, hq₁] at hz, rfl⟩
            · rintro ⟨z₀, hz₀, rfl⟩
              rwa [mem_preimage, hq₁]
          rw [this]
          exact (hq.conn y).image _ hc₁.quot.continuous.continuousOn
        · intro x₁ hx₁ x₁' hx₁'
          have h1 := (hj₁.continuous.mapsTo_connectedComponent x₁) hx₁'
          rw [hν₁, hν₁, hq₁, hq₁]
          exact hSc _ hx₁ _ h1
        · exact hf.comp hj₁.contMDiffOn (fun _ h => h)
        · exact hf₁.comp_contMDiff hj (fun y h => (hsec y).1 (hES h))
        · intro y
          have h1 : j y ∈ (E A K)ᶜ := fun h => (hsec y).1 (hES h)
          have h2 := (hjf (j y) h1).1
          refine ⟨?_, ?_⟩
          · show j₁ (f₁ (j y)) ∉ S
            rw [h2]
            exact (hsec y).1
          · show f (j₁ (f₁ (j y))) = y
            rw [h2]
            exact (hsec y).2
        · intro x₁ hx₁
          have h1 := hrec (j₁ x₁) hx₁
          refine ⟨?_, ?_⟩
          · show f₁ (j (f (j₁ x₁))) = x₁
            rw [h1.1]
            exact (hfj x₁).2
          · show D.curve.ν (f (j₁ x₁)) = q₁ (A₁.curve.ν x₁)
            rw [hν₁, hq₁]
            exact h1.2
      have hqm₁ : ∀ i, q₁ (A₁.mark i) = D.mark i := by
        intro i
        rw [← hm₁ i, hq₁]
        exact hqm i
      have heq₁ : ∀ z, w (q₁ z) = h (r z) := by
        intro z
        obtain ⟨z₀, rfl⟩ := hc₁.quot.surjective z
        rw [hq₁]
        exact heq z₀
      have hIH := ih D q₁ hcontr hqm₁ w hD h heq₁
      by_cases hxE : x ∈ E A K
      · exact hEq x hxE
      have hE : IsClopen (E A K) := isClopen_E A K
      have hxc : x ∈ (E A K)ᶜ := hxE
      set x₁ := f₁ x with hx₁def
      have hjx₁ : j₁ x₁ = x := (hjf x hxc).1
      have hfmap : ∀ x' ∈ connectedComponent x, f₁ x' ∈ connectedComponent x₁ ∧
          j₁ (f₁ x') = x' := fun x' hx' =>
        ⟨mem_component_of_mapsTo hE hf₁.continuousOn hxc hx',
          (hjf x' (component_subset_compl hE hxc hx')).1⟩
      have hcol₁ : Collapsed A₁.curve B.curve r x₁ := by
        intro x₁' hx₁'
        have h1 : j₁ x₁' ∈ connectedComponent x := by
          have h2 := (hj₁.continuous.mapsTo_connectedComponent x₁) hx₁'
          rwa [hjx₁] at h2
        rw [hν₁, hν₁, hjx₁]
        exact hx _ h1
      intro x' hx'
      have h1 := hIH x₁ hcol₁ (f₁ x') (hfmap x' hx').1
      rw [hν₁, hν₁, hjx₁, (hfmap x' hx').2, hq₁, hq₁] at h1
      exact h1

/-- **Uniqueness of stabilizations.** -/
theorem iso_of_contractions {A B₁ B₂ : MarkedCurve g n} {p₁ : A.curve.C → B₁.curve.C}
    {p₂ : A.curve.C → B₂.curve.C} (h₁ : Contraction A B₁ p₁) (h₂ : Contraction A B₂ p₂)
    {Y : Type} (w₁ : B₁.curve.C → Y) (w₂ : B₂.curve.C → Y) (hB₁ : NoConst B₁ w₁)
    (hB₂ : NoConst B₂ w₂) (heq : ∀ z, w₁ (p₁ z) = w₂ (p₂ z)) :
    ∃ e : MarkedCurve.Iso B₁ B₂, ∀ z, e.hom (p₁ z) = p₂ z := by
  have c₁ := contr_of_contraction h₁
  have c₂ := contr_of_contraction h₂
  have i₁ := collapsed_of_contraction h₁ B₂ p₂ c₂ h₂.marks w₂ hB₂ w₁ (fun z => (heq z).symm)
  have i₂ := collapsed_of_contraction h₂ B₁ p₁ c₁ h₁.marks w₁ hB₁ w₂ heq
  obtain ⟨S₁, f₁, j₁, hS₁, hc₁, hf₁, hj₁, hs₁, hr₁⟩ := c₁.sect
  obtain ⟨S₂, f₂, j₂, hS₂, hc₂, hf₂, hj₂, hs₂, hr₂⟩ := c₂.sect
  have hSS : S₁ = S₂ := by
    ext x
    constructor
    · intro hx
      by_contra hx₂
      exact not_collapsed_of_section hS₂ hr₂ hx₂ (i₁ x (hc₁ x hx))
    · intro hx
      by_contra hx₁
      exact not_collapsed_of_section hS₁ hr₁ hx₁ (i₂ x (hc₂ x hx))
  subst hSS
  have hfac : ∀ z z' : A.curve.C, p₁ z = p₁ z' → p₂ z = p₂ z' := by
    intro z z' hzz
    haveI := B₂.curve.t2Space_C
    haveI := locallyConnected A
    haveI := finite_connectedComponents A.curve.N
    let F := p₁ ⁻¹' {p₁ z}
    have hF : IsPreconnected (p₂ '' F) :=
      (c₁.conn _).image _ c₂.quot.continuous.continuousOn
    have hfin : (p₂ '' F).Finite := by
      let rep : ConnectedComponents A.curve.N → A.curve.N :=
        Function.surjInv ConnectedComponents.surjective_coe
      refine (((B₁.curve.fibre_finite (p₁ z)).image (fun y => p₂ (A.curve.ν (j₁ y)))).union
        (finite_range fun K => p₂ (A.curve.ν (rep K)))).subset ?_
      rintro _ ⟨z'', hz'', rfl⟩
      obtain ⟨x, rfl⟩ := A.curve.ν_surjective z''
      by_cases hx : x ∈ S₁
      · refine Or.inr ⟨ConnectedComponents.mk x, ?_⟩
        have h1 : ConnectedComponents.mk (rep (ConnectedComponents.mk x)) =
            ConnectedComponents.mk x :=
          Function.surjInv_eq ConnectedComponents.surjective_coe _
        have h2 := ConnectedComponents.coe_eq_coe'.mp h1
        exact hc₂ x hx _ h2
      · refine Or.inl ⟨f₁ x, ?_, ?_⟩
        · rw [mem_preimage, mem_singleton_iff, (hr₁ x hx).2]
          exact hz''
        · simp only [(hr₁ x hx).1]
    have hsub : (p₂ '' F).Subsingleton := by
      intro a ha b hb
      by_contra hne
      exact (hF.infinite_of_nontrivial ⟨a, ha, b, hb, hne⟩) hfin
    exact hsub ⟨z, rfl, rfl⟩ ⟨z', hzz.symm, rfl⟩
  have hfac' : ∀ z z' : A.curve.C, p₂ z = p₂ z' → p₁ z = p₁ z' := by
    intro z z' hzz
    haveI := B₁.curve.t2Space_C
    haveI := locallyConnected A
    haveI := finite_connectedComponents A.curve.N
    let F := p₂ ⁻¹' {p₂ z}
    have hF : IsPreconnected (p₁ '' F) :=
      (c₂.conn _).image _ c₁.quot.continuous.continuousOn
    have hfin : (p₁ '' F).Finite := by
      let rep : ConnectedComponents A.curve.N → A.curve.N :=
        Function.surjInv ConnectedComponents.surjective_coe
      refine (((B₂.curve.fibre_finite (p₂ z)).image (fun y => p₁ (A.curve.ν (j₂ y)))).union
        (finite_range fun K => p₁ (A.curve.ν (rep K)))).subset ?_
      rintro _ ⟨z'', hz'', rfl⟩
      obtain ⟨x, rfl⟩ := A.curve.ν_surjective z''
      by_cases hx : x ∈ S₁
      · refine Or.inr ⟨ConnectedComponents.mk x, ?_⟩
        have h1 : ConnectedComponents.mk (rep (ConnectedComponents.mk x)) =
            ConnectedComponents.mk x :=
          Function.surjInv_eq ConnectedComponents.surjective_coe _
        have h2 := ConnectedComponents.coe_eq_coe'.mp h1
        exact hc₁ x hx _ h2
      · refine Or.inl ⟨f₂ x, ?_, ?_⟩
        · rw [mem_preimage, mem_singleton_iff, (hr₂ x hx).2]
          exact hz''
        · simp only [(hr₂ x hx).1]
    have hsub : (p₁ '' F).Subsingleton := by
      intro a ha b hb
      by_contra hne
      exact (hF.infinite_of_nontrivial ⟨a, ha, b, hb, hne⟩) hfin
    exact hsub ⟨z, rfl, rfl⟩ ⟨z', hzz.symm, rfl⟩
  let s₁ := Function.surjInv c₁.quot.surjective
  let s₂ := Function.surjInv c₂.quot.surjective
  have hs₁' : ∀ z, p₁ (s₁ z) = z := Function.surjInv_eq c₁.quot.surjective
  have hs₂' : ∀ z, p₂ (s₂ z) = z := Function.surjInv_eq c₂.quot.surjective
  let hom : B₁.curve.C ≃ B₂.curve.C :=
    { toFun := fun z => p₂ (s₁ z)
      invFun := fun z => p₁ (s₂ z)
      left_inv := fun z => by
        show p₁ (s₂ (p₂ (s₁ z))) = z
        have h1 : p₁ (s₂ (p₂ (s₁ z))) = p₁ (s₁ z) := hfac' _ _ (hs₂' _)
        rw [h1, hs₁']
      right_inv := fun z => by
        show p₂ (s₁ (p₁ (s₂ z))) = z
        have h1 : p₂ (s₁ (p₁ (s₂ z))) = p₂ (s₂ z) := hfac _ _ (hs₁' _)
        rw [h1, hs₂'] }
  have hom_p : ∀ z, hom (p₁ z) = p₂ z := fun z => hfac _ _ (hs₁' _)
  let lift : B₁.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ B₂.curve.N :=
    { toFun := f₂ ∘ j₁
      invFun := f₁ ∘ j₂
      left_inv := fun y => by
        show f₁ (j₂ (f₂ (j₁ y))) = y
        rw [(hr₂ _ (hs₁ y).1).1, (hs₁ y).2]
      right_inv := fun y => by
        show f₂ (j₁ (f₁ (j₂ y))) = y
        rw [(hr₁ _ (hs₂ y).1).1, (hs₂ y).2]
      contMDiff_toFun := hf₂.comp_contMDiff hj₁ (fun y => (hs₁ y).1)
      contMDiff_invFun := hf₁.comp_contMDiff hj₂ (fun y => (hs₂ y).1) }
  have hν : ∀ a : B₁.curve.N, hom (B₁.curve.ν a) = B₂.curve.ν (lift a) := by
    intro a
    have h1 : B₁.curve.ν a = p₁ (A.curve.ν (j₁ a)) := by
      have h2 := (hr₁ (j₁ a) (hs₁ a).1).2
      rwa [(hs₁ a).2] at h2
    rw [h1, hom_p]
    exact ((hr₂ (j₁ a) (hs₁ a).1).2).symm
  refine ⟨⟨lift, hom, hν, fun i => ?_⟩, hom_p⟩
  rw [← h₁.marks i, hom_p, h₂.marks i]

end ImplicitAtlas.Impl.Full.GW.GromovSeparated

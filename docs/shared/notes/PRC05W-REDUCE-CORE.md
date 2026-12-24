# PRC05W-REDUCE-CORE 已编译验证的草稿

`lake lean` 通过（Lean v4.16.0），公理仅 propext / Classical.choice / Quot.sound。认领者可直接放到 `src/ImplicitAtlas/Impl/Full/DM/ForgetReduction/Basic.lean`。

```lean
import ImplicitAtlas.Specs.Full.DM.SingleForgetReduction
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic

/-!
# Forgetting one marked point (Pardon, Def. 9.1.1; Knudsen 1983, Prop. 2.1)

The classification of the stabilization of a stable `(g, n+1)`-curve after forgetting the last
mark, *assuming* that a stable marked nodal curve has no unstable rational component.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Full.DM.Impl.ForgetReduction

open ImplicitAtlas.Full.DM.Impl.ElementaryContraction

/-- A contraction starting at a curve without unstable rational components is an isomorphism. -/
theorem contraction_eq_iso {g n : ℕ} {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C}
    (h : Contraction A B p)
    (hA : ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    ∃ e : MarkedCurve.Iso A B, ∀ x, e.hom x = p x := by
  cases h with
  | iso e => exact ⟨e, fun _ => rfl⟩
  | step hp _ =>
    obtain ⟨-, -, K, hK, -⟩ := hp
    exact absurd hK (hA K)

/-- Forgetting the last mark removes at most its lift from the special points. -/
theorem special_dropAux {g n : ℕ} (A : MarkedCurve g (n+1)) (K : ConnectedComponents A.curve.N)
    (x0 : A.curve.N) (hlast : A.curve.ν x0 = A.mark (Fin.last n))
    (w : A.curve.N) (hw : w ∈ specialOn A K) : w = x0 ∨ w ∈ specialOn (dropAux A) K := by
  obtain ⟨hk, hb | ⟨i, hi⟩⟩ := hw
  · exact Or.inr ⟨hk, Or.inl hb⟩
  · induction i using Fin.lastCases with
    | last =>
      refine Or.inl ?_
      by_contra h
      exact A.legal.2 (Fin.last n) ⟨w, x0, h, hi.symm, hlast⟩
    | cast i => exact Or.inr ⟨hk, Or.inr ⟨i, hi⟩⟩

/-- After contracting the unstable component carrying the forgotten point of a curve without
unstable components, no unstable component remains. -/
theorem noUnstable_after {g n : ℕ} (hg : stableRange g n) (A : MarkedCurve g (n+1))
    (hA : ∀ L : ConnectedComponents A.curve.N, ¬ unstableRational A L)
    (B : MarkedCurve g n) (p : A.curve.C → B.curve.C)
    (pm : ∀ i, p (A.mark (Fin.castSucc i)) = B.mark i)
    (K : ConnectedComponents A.curve.N) (hK : unstableRational (dropAux A) K)
    (x0 : A.curve.N) (hx0 : ConnectedComponents.mk x0 = K)
    (hlast : A.curve.ν x0 = A.mark (Fin.last n))
    (hfib : ∀ x y, p x = p y ↔ x = y ∨ (x ∈ A.curve.ν '' E (dropAux A) K ∧
      y ∈ A.curve.ν '' E (dropAux A) K))
    (f : A.curve.N → B.curve.N) (j : B.curve.N → A.curve.N)
    (hf : ContinuousOn f (E (dropAux A) K)ᶜ) (hj : Continuous j)
    (hfj : ∀ y, j y ∈ (E (dropAux A) K)ᶜ ∧ f (j y) = y)
    (hjf : ∀ x ∈ (E (dropAux A) K)ᶜ, j (f x) = x ∧ B.curve.ν (f x) = p (A.curve.ν x)) :
    ∀ L : ConnectedComponents B.curve.N, ¬ unstableRational B L := by
  intro L hL
  obtain ⟨y0, rfl⟩ := ConnectedComponents.surjective_coe L
  have hE : IsClopen (E (dropAux A) K) := isClopen_E (dropAux A) K
  have hsub : connectedComponent (j y0) ⊆ (E (dropAux A) K)ᶜ :=
    hE.compl.connectedComponent_subset (hfj y0).1
  have hinto : ∀ z ∈ connectedComponent (j y0), f z ∈ connectedComponent y0 := by
    intro z hz
    have h1 : IsPreconnected (f '' connectedComponent (j y0)) :=
      isPreconnected_connectedComponent.image f (hf.mono hsub)
    have h2 : y0 ∈ f '' connectedComponent (j y0) :=
      ⟨j y0, mem_connectedComponent, (hfj y0).2⟩
    exact h1.subset_connectedComponent h2 ⟨z, hz, rfl⟩
  have memA : ∀ z : A.curve.N, ConnectedComponents.mk z = ConnectedComponents.mk (j y0) ↔
      z ∈ connectedComponent (j y0) := fun _ => ConnectedComponents.coe_eq_coe'
  have memB : ∀ z : B.curve.N, ConnectedComponents.mk z = ConnectedComponents.mk y0 ↔
      z ∈ connectedComponent y0 := fun _ => ConnectedComponents.coe_eq_coe'
  let φ : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk y0} : Set B.curve.N) ≃ₜ
      (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (j y0)} : Set A.curve.N) :=
    { toFun := fun x => ⟨j x.val, (memA _).2
        (hj.mapsTo_connectedComponent y0 ((memB _).1 x.property))⟩
      invFun := fun z => ⟨f z.val, (memB _).2 (hinto _ ((memA _).1 z.property))⟩
      left_inv := fun x => Subtype.ext (hfj x.val).2
      right_inv := fun z => Subtype.ext (hjf z.val (hsub ((memA _).1 z.property))).1
      continuous_toFun := (hj.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hf.comp_continuous continuous_subtype_val
        (fun z => hsub ((memA _).1 z.property))).subtype_mk _ }
  have hgen : A.curve.componentGenus (ConnectedComponents.mk (j y0)) =
      B.curve.componentGenus (ConnectedComponents.mk y0) := by
    unfold NodalCurve.componentGenus
    congr 1
    exact (((VFC.rationalH 1).mapIso
      (TopCat.isoOfHomeo φ)).toLinearEquiv.finrank_eq).symm
  have hsp : specialOn A (ConnectedComponents.mk (j y0)) ⊆
      j '' specialOn B (ConnectedComponents.mk y0) := by
    rintro y ⟨hy, hspec⟩
    have hyc : y ∈ connectedComponent (j y0) := (memA _).1 hy
    have hyE : y ∉ E (dropAux A) K := hsub hyc
    refine ⟨f y, ⟨(memB _).2 (hinto y hyc), ?_⟩, (hjf y hyE).1⟩
    have hyν : B.curve.ν (f y) = p (A.curve.ν y) := (hjf y hyE).2
    rcases hspec with hbr | ⟨i, hi⟩
    · obtain ⟨z, hne, hyz⟩ := hbr
      by_cases hz : z ∈ E (dropAux A) K
      · -- `y` is attached to the contracted component
        have hzs : z ∈ specialOn (dropAux A) K := ⟨hz, Or.inl ⟨y, hne.symm, hyz.symm⟩⟩
        have hins : specialOn A K ⊆ insert x0 (specialOn (dropAux A) K) := fun w hw =>
          special_dropAux A K x0 hlast w hw
        have hfinA : (specialOn A K).Finite := (hK.2.1.insert x0).subset hins
        have h3 : 2 < (specialOn A K).ncard := by
          by_contra h
          exact hA K ⟨hK.1, hfinA, not_lt.1 h⟩
        have h2 : 1 < (specialOn (dropAux A) K).ncard := by
          have := (Set.ncard_le_ncard hins (hK.2.1.insert x0)).trans
            (Set.ncard_insert_le x0 (specialOn (dropAux A) K))
          change 2 < (specialOn A K).ncard at h3
          omega
        obtain ⟨w, hw, hwz⟩ := Set.exists_ne_of_one_lt_ncard h2 z
        have hwE : w ∈ E (dropAux A) K := hw.1
        have hzim : A.curve.ν y ∈ A.curve.ν '' E (dropAux A) K := ⟨z, hz, hyz.symm⟩
        have hwim : A.curve.ν w ∈ A.curve.ν '' E (dropAux A) K := ⟨w, hwE, rfl⟩
        have hpw : p (A.curve.ν w) = p (A.curve.ν y) := (hfib _ _).2 (Or.inr ⟨hwim, hzim⟩)
        rcases hw.2 with hwb | ⟨i, hi⟩
        · obtain ⟨w', hne', hww'⟩ := hwb
          have hw'E : w' ∉ E (dropAux A) K := fun h =>
            no_self (dropAux A) K hg hK hwE h hne' hww'
          have hw'y : y ≠ w' := by
            intro h
            have e1 : A.curve.ν w = A.curve.ν y := by rw [h]; exact hww'
            have e2 : A.curve.ν w = A.curve.ν z := e1.trans hyz
            rcases A.curve.fibre_le_two w z y e2 e1 with h' | h' | h'
            · exact hwz h'
            · exact hyE (h' ▸ hwE)
            · exact hne h'.symm
          refine Or.inl ⟨f w', fun h => hw'y ?_, ?_⟩
          · rw [← (hjf y hyE).1, ← (hjf w' hw'E).1, h]
          · rw [hyν, (hjf w' hw'E).2, ← hpw]
            exact congrArg p hww'
        · refine Or.inr ⟨i, ?_⟩
          rw [← pm i, hyν, ← hpw]
          exact congrArg p hi
      · refine Or.inl ⟨f z, fun h => hne ?_, ?_⟩
        · rw [← (hjf y hyE).1, ← (hjf z hz).1, h]
        · rw [hyν, (hjf z hz).2]
          exact congrArg p hyz
    · induction i using Fin.lastCases with
      | last =>
        exfalso
        by_cases h : x0 = y
        · exact hyE (show y ∈ E (dropAux A) K from h ▸ hx0)
        · exact A.legal.2 (Fin.last n) ⟨x0, y, h, hlast, hi.symm⟩
      | cast i =>
        refine Or.inr ⟨i, ?_⟩
        rw [← pm i, hyν]
        exact congrArg p hi
  exact hA (ConnectedComponents.mk (j y0))
    ⟨hgen.trans hL.1, (hL.2.1.image j).subset hsp,
      (Set.ncard_le_ncard hsp (hL.2.1.image j)).trans
        ((Set.ncard_image_le hL.2.1).trans hL.2.2)⟩

/-- The unstable case: one elementary collapse of the branch carrying the forgotten point. -/
theorem collapse_of_contraction {g n : ℕ} (hg : stableRange g n) (A : StableMarked g (n+1))
    (hA : ∀ L : ConnectedComponents A.val.curve.N, ¬ unstableRational A.val L)
    {T : MarkedCurve g n} (hT : IsStable (markedRelation g n) T)
    {c : (dropAux A.val).curve.C → T.curve.C} (h : Contraction (dropAux A.val) T c)
    (hns : ¬ IsStable (markedRelation g n) (dropAux A.val)) :
    ElementaryCollapse (dropAux A.val) T c (lastBranch A) := by
  cases h with
  | iso e =>
    exact absurd (IsStable.congr _ (markedIso_symm (markedIso_iff_nonemptyIso.mpr ⟨e⟩)) hT) hns
  | step hp hq =>
    rename_i B p q
    obtain ⟨-, pm, K, hK, hrest⟩ := hp
    obtain ⟨hfib, f, j, hf, hj, hfj, hjf⟩ := hrest
    have hlast : ConnectedComponents.mk (lastLift A) = K := by
      by_contra hne
      have hsub : specialOn A.val K ⊆ specialOn (dropAux A.val) K := by
        intro w hw
        rcases special_dropAux A.val K (lastLift A) (lastLift_ν A) w hw with h | h
        · exact absurd (h ▸ hw.1) hne
        · exact h
      exact hA K ⟨hK.1, hK.2.1.subset hsub, (Set.ncard_le_ncard hsub hK.2.1).trans hK.2.2⟩
    have hBn : ∀ L : ConnectedComponents B.curve.N, ¬ unstableRational B L :=
      noUnstable_after hg A.val hA B p pm K hK (lastLift A) hlast (lastLift_ν A) hfib f j
        hf.continuousOn hj.continuous hfj hjf
    obtain ⟨e, he⟩ := contraction_eq_iso hq hBn
    have hEb : E (dropAux A.val) K = lastBranch A :=
      E_eq_component (dropAux A.val) K
        (show lastLift A ∈ E (dropAux A.val) K from hlast)
    have hf' : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f (E (dropAux A.val) K)ᶜ := hf
    have hfj' : ∀ y, j y ∈ (E (dropAux A.val) K)ᶜ ∧ f (j y) = y := hfj
    have hjf' : ∀ x ∈ (E (dropAux A.val) K)ᶜ,
        j (f x) = x ∧ B.curve.ν (f x) = p ((dropAux A.val).curve.ν x) := hjf
    have hfib' : ∀ x y, p x = p y ↔ x = y ∨
        (x ∈ (dropAux A.val).curve.ν '' E (dropAux A.val) K ∧
          y ∈ (dropAux A.val).curve.ν '' E (dropAux A.val) K) := hfib
    rw [hEb] at hf' hfj' hjf' hfib'
    refine ⟨fun x y => ?_, e.lift ∘ f, j ∘ e.lift.symm, e.lift.contMDiff.comp_contMDiffOn hf',
      hj.comp e.lift.symm.contMDiff, fun y => ?_, fun x hx => ?_⟩
    · change q (p x) = q (p y) ↔ _
      rw [← he, ← he, e.hom.apply_eq_iff_eq]
      exact hfib' x y
    · refine ⟨(hfj' _).1, ?_⟩
      change e.lift (f (j (e.lift.symm y))) = y
      rw [(hfj' _).2, Diffeomorph.apply_symm_apply]
    · obtain ⟨h1, h2⟩ := hjf' x hx
      constructor
      · change j (e.lift.symm (e.lift (f x))) = x
        rw [Diffeomorph.symm_apply_apply, h1]
      · change T.curve.ν (e.lift (f x)) = q (p ((dropAux A.val).curve.ν x))
        rw [← e.hom_ν, he, h2]

/-- The actual classification of a single forgetful stabilization, assuming that stable marked
nodal curves have no unstable rational component. -/
theorem singleForgetReduction_of_noUnstable
    (H : ∀ (g n : ℕ) (A : MarkedCurve g n), IsStable (markedRelation g n) A →
      ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    SingleForgetReduction := by
  intro g n hg A s
  refine ⟨fun hs => contraction_eq_iso s.contracts (H g n _ hs), fun hns => ?_⟩
  exact collapse_of_contraction hg A (H g (n+1) A.val A.property)
    s.target.property s.contracts hns

end ImplicitAtlas.Full.DM.Impl.ForgetReduction
end
```

import ImplicitAtlas.Specs.Full.DM.SingleForgetReduction
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection

/-- Two quotient presentations with exactly the same fibres yield a commuting bijection. -/
def quotientComparison {C B D : Type} (p : C → B) (q : C → D)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hk : ∀ x y, p x = p y ↔ q x = q y) : B ≃ D := by
  let f : B → D := fun b => q (Classical.choose (hp b))
  have comm : ∀ x, f (p x) = q x := fun x =>
    (hk _ _).1 (Classical.choose_spec (hp (p x)))
  apply Equiv.ofBijective f
  constructor
  · intro b b' h
    obtain ⟨x, rfl⟩ := hp b
    obtain ⟨y, rfl⟩ := hp b'
    exact (hk x y).2 ((comm x).symm.trans (h.trans (comm y)))
  · intro d
    obtain ⟨x, rfl⟩ := hq d
    exact ⟨p x, comm x⟩

theorem quotientComparison_apply {C B D : Type} (p : C → B) (q : C → D)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hk : ∀ x y, p x = p y ↔ q x = q y) (x : C) :
    quotientComparison p q hp hq hk (p x) = q x := by
  exact (hk _ _).1 (Classical.choose_spec (hp (p x)))

/-- The actual comparison of two elementary contractions of the same component:
the surviving normalization maps determine the holomorphic lift, and the quotient
maps determine the downstairs isomorphism. No stability/uniqueness assertion is used. -/
theorem compareCommonCollapse {g n : ℕ} (A B D : MarkedCurve g n)
    (p : A.curve.C → B.curve.C) (q : A.curve.C → D.curve.C)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hk : ∀ x y, p x = p y ↔ q x = q y)
    (pm : ∀ i, p (A.mark i) = B.mark i)
    (qm : ∀ i, q (A.mark i) = D.mark i)
    (E : Set A.curve.N)
    (f : A.curve.N → B.curve.N) (j : B.curve.N → A.curve.N)
    (F : A.curve.N → D.curve.N) (J : D.curve.N → A.curve.N)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f Eᶜ)
    (hj : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j)
    (hfj : ∀ y, j y ∈ Eᶜ ∧ f (j y) = y)
    (hjf : ∀ x ∈ Eᶜ, j (f x) = x ∧ B.curve.ν (f x) = p (A.curve.ν x))
    (hF : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F Eᶜ)
    (hJ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω J)
    (hFJ : ∀ y, J y ∈ Eᶜ ∧ F (J y) = y)
    (hJF : ∀ x ∈ Eᶜ, J (F x) = x ∧ D.curve.ν (F x) = q (A.curve.ν x)) :
    ∃ e : MarkedCurve.Iso B D, ∀ x, e.hom (p x) = q x := by
  let v := quotientComparison p q hp hq hk
  have vc : ∀ x, v (p x) = q x := quotientComparison_apply p q hp hq hk
  let φ : B.curve.N → D.curve.N := F ∘ j
  let ψ : D.curve.N → B.curve.N := f ∘ J
  have l : Function.LeftInverse ψ φ := by
    intro y
    change f (J (F (j y))) = y
    rw [(hJF (j y) (hfj y).1).1, (hfj y).2]
  have r : Function.RightInverse ψ φ := by
    intro y
    change F (j (f (J y))) = y
    rw [(hjf (J y) (hFJ y).1).1, (hFJ y).2]
  have hφ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ := by
    rw [← contMDiffOn_univ]
    exact hF.comp hj.contMDiffOn (fun y _ => (hfj y).1)
  have hψ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ := by
    rw [← contMDiffOn_univ]
    exact hf.comp hJ.contMDiffOn (fun y _ => (hFJ y).1)
  let L : B.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ D.curve.N :=
    { toEquiv := ⟨φ, ψ, l, r⟩
      contMDiff_toFun := hφ
      contMDiff_invFun := hψ }
  let e : MarkedCurve.Iso B D :=
    { lift := L
      hom := v
      hom_ν := by
        intro y
        change v (B.curve.ν y) = D.curve.ν (F (j y))
        have H := (hjf (j y) (hfj y).1).2
        rw [(hfj y).2] at H
        rw [H, vc, (hJF (j y) (hfj y).1).2]
      hom_mark := by
        intro i
        change v (B.mark i) = D.mark i
        rw [← pm i, vc, qm i] }
  exact ⟨e, vc⟩

end ImplicitAtlas.Full.DM.Impl.UniversalProjection

namespace ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW

namespace Impl.UniversalProjection

def dropMarkIso {g n : ℕ} {A B : MarkedCurve g (n+1)} (e : MarkedCurve.Iso A B) :
    MarkedCurve.Iso (dropAux A) (dropAux B) :=
  ⟨e.lift, e.hom, e.hom_ν, fun i => e.hom_mark (Fin.castAdd 1 i)⟩

theorem lastLift_transport {g n : ℕ} {A B : StableMarked g (n+1)}
    (e : MarkedCurve.Iso A.val B.val) :
    e.lift (lastLift A) = lastLift B := by
  by_contra H
  exact B.val.legal.2 (Fin.last n) ⟨_, _, H, by
    rw [← e.hom_ν, lastLift_ν, e.hom_mark], lastLift_ν B⟩

theorem lastBranch_transport {g n : ℕ} {A B : StableMarked g (n+1)}
    (e : MarkedCurve.Iso A.val B.val) (x : A.val.curve.N) :
    e.lift x ∈ lastBranch B ↔ x ∈ lastBranch A := by
  unfold lastBranch
  constructor
  · intro h
    have hc := e.lift.symm.continuous.mapsTo_connectedComponent (lastLift B) h
    rw [← lastLift_transport e, Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply] at hc
    exact hc
  · intro h
    have hc := e.lift.continuous.mapsTo_connectedComponent (lastLift A) h
    rw [lastLift_transport e] at hc
    exact hc

theorem lastBranch_image {g n : ℕ} {A B : StableMarked g (n+1)}
    (e : MarkedCurve.Iso A.val B.val) (x : A.val.curve.C) :
    e.hom x ∈ B.val.curve.ν '' lastBranch B ↔ x ∈ A.val.curve.ν '' lastBranch A := by
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨e.lift.symm z, (lastBranch_transport e _).1 (by simpa using hz), ?_⟩
    apply e.hom.injective
    rw [e.hom_ν, Diffeomorph.apply_symm_apply, he]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e.lift z, (lastBranch_transport e _).2 hz, (e.hom_ν z).symm⟩

/-- All algebraic/analytic comparison once the one-step classification is proved.
This is the exact pointed universal-curve conclusion, not just base curve equivalence. -/
theorem pointedCongr_of_reduction (H : SingleForgetReduction)
    (g n : ℕ) (hg : stableRange g n) (A B : StableMarked g (n+1))
    (s : Stabilization (n := n) (r := 1) A.val)
    (t : Stabilization (n := n) (r := 1) B.val)
    (h : DMcoarsePoint _ A = DMcoarsePoint _ B) :
    Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage A s) =
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage B t) := by
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ A B).mp h)
  let d := dropMarkIso e
  have hs : IsStable (markedRelation g n) (dropAux A.val) ↔
      IsStable (markedRelation g n) (dropAux B.val) :=
    IsStable.congr_iff _ (markedIso_iff_nonemptyIso.mpr ⟨d⟩)
  suffices ∃ k : MarkedCurve.Iso s.target.val t.target.val,
      ∀ x, k.hom (s.contract x) = t.contract (e.hom x) by
    obtain ⟨k, hk⟩ := this
    apply Quotient.sound
    exact ⟨k.hom, iso_mem_iff.mpr ⟨k, rfl⟩, k.hom_mark,
      (hk (A.val.mark (Fin.last n))).trans (congrArg t.contract (e.hom_mark (Fin.last n)))⟩
  by_cases hA : IsStable (markedRelation g n) (dropAux A.val)
  · obtain ⟨a, ha⟩ := (H g n hg A s).1 hA
    obtain ⟨b, hb⟩ := (H g n hg B t).1 (hs.mp hA)
    refine ⟨(a.symm.trans d).trans b, ?_⟩
    intro x
    change b.hom (e.hom (a.hom.symm (s.contract x))) = _
    rw [← ha x, Equiv.symm_apply_apply, hb]
  · obtain ⟨kp, f, j, hf, hj, hfj, hjf⟩ := (H g n hg A s).2 hA
    obtain ⟨kq, F, J, hF, hJ, hFJ, hJF⟩ := (H g n hg B t).2 (fun hb => hA (hs.mpr hb))
    let E := lastBranch A
    let q := t.contract ∘ e.hom
    have hk : ∀ x y, s.contract x = s.contract y ↔ q x = q y := by
      intro x y
      change s.contract x = s.contract y ↔ t.contract (e.hom x) = t.contract (e.hom y)
      rw [kp, kq, e.hom.apply_eq_iff_eq]
      change (x = y ∨ x ∈ A.val.curve.ν '' lastBranch A ∧ y ∈ A.val.curve.ν '' lastBranch A) ↔
        (x = y ∨ e.hom x ∈ B.val.curve.ν '' lastBranch B ∧ e.hom y ∈ B.val.curve.ν '' lastBranch B)
      rw [lastBranch_image e, lastBranch_image e]
    have pm : ∀ i, s.contract ((dropAux A.val).mark i) = s.target.val.mark i :=
      s.contracts.marks
    have qm : ∀ i, q ((dropAux A.val).mark i) = t.target.val.mark i := by
      intro i
      change t.contract (d.hom ((dropAux A.val).mark i)) = _
      rw [d.hom_mark]
      exact t.contracts.marks i
    let F' := F ∘ e.lift
    let J' := e.lift.symm ∘ J
    have hF' : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F' Eᶜ := by
      exact hF.comp e.lift.contMDiff.contMDiffOn
        (fun x hx h => hx ((lastBranch_transport e x).1 h))
    have hJ' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω J' :=
      e.lift.symm.contMDiff.comp hJ
    have hFJ' : ∀ y, J' y ∈ Eᶜ ∧ F' (J' y) = y := by
      intro y
      constructor
      · intro h
        have hh := (lastBranch_transport e (J' y)).2 h
        change e.lift (e.lift.symm (J y)) ∈ lastBranch B at hh
        rw [Diffeomorph.apply_symm_apply] at hh
        exact (hFJ y).1 hh
      · change F (e.lift (e.lift.symm (J y))) = y
        rw [Diffeomorph.apply_symm_apply, (hFJ y).2]
    have hJF' : ∀ x ∈ Eᶜ, J' (F' x) = x ∧
        t.target.val.curve.ν (F' x) = q (A.val.curve.ν x) := by
      intro x hx
      have hn : e.lift x ∈ (lastBranch B)ᶜ := fun h => hx ((lastBranch_transport e x).1 h)
      obtain ⟨he, hh⟩ := hJF (e.lift x) hn
      constructor
      · change e.lift.symm (J (F (e.lift x))) = x
        rw [he, Diffeomorph.symm_apply_apply]
      · change t.target.val.curve.ν (F (e.lift x)) = t.contract (e.hom (A.val.curve.ν x))
        rw [e.hom_ν]
        exact hh
    exact compareCommonCollapse (dropAux A.val) s.target.val t.target.val
      s.contract q s.contracts.onto (t.contracts.onto.comp e.hom.surjective)
      hk pm qm E f j F' J' hf hj hfj hjf hF' hJ' hFJ' hJF'

end Impl.UniversalProjection
end ImplicitAtlas.Full.DM

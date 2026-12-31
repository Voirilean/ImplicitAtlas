import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ChangeLabels
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transfer

/-!
# Local Continuous Remarking Between Arbitrary Holomorphic Curve Patches

Combines `Move.change_labels`, `KSChart.exists_chart`, and `Label.transfer` to produce a
continuous local remarking from any holomorphic curve patch `Q : CurvePatch g (n + ℓ)` to any
holomorphic curve patch `P : CurvePatch g (n + r)` matching a prescribed central isomorphism.
-/

noncomputable section
open Set Filter
open scoped Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Remark

/-- Trivial isomorphism between `A` and `reindex A 1`. -/
def isoReindexOne {g n r : ℕ} (A : MarkedCurve g (n + r)) :
    MarkedCurve.Iso A (reindex (n := n) A 1) where
  lift := (MarkedCurve.Iso.refl A).lift
  hom := Equiv.refl A.curve.C
  hom_ν _ := rfl
  hom_mark k := by
    change A.mark k = A.mark (auxIndex n (1 : Equiv.Perm (Fin r)) k)
    congr 1
    obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective k
    rw [auxIndex_apply]
    cases a <;> rfl

/-- Local continuous remarking from a holomorphic patch `Q : CurvePatch g (n + ℓ)` to a
holomorphic patch `P : CurvePatch g (n + r)` matching a given central isomorphism `iso₀`. -/
theorem exists_local_remarking {g n ℓ r : ℕ}
    (hℓ : stableRange g (n + ℓ)) (hr : stableRange g (n + r))
    (Q : CurvePatch g (n + ℓ)) (hQ : WT.HolomorphicPatch Q)
    (P : CurvePatch g (n + r)) (hP : WT.HolomorphicPatch P)
    (q₀ : Q.B) (y₀ : Fin r → (Q.obj q₀).val.curve.C)
    (hleg₀ : Label.valid (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩)
    (s₀ : P.B)
    (iso₀ : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ hleg₀)
      (P.obj s₀).val) :
    letI : TopologicalSpace (PatchLabels Q r) := Label.labelTop Q r
    ∃ (U : Set (PatchLabels Q r)) (c : PatchLabels Q r → P.B)
      (F : PatchLabels Q r × Q.T → P.T),
      IsOpen U ∧ (⟨q₀, y₀⟩ : PatchLabels Q r) ∈ U ∧
      ContinuousOn c U ∧ ContinuousOn F (Label.domain (P := Q) U) ∧
      c ⟨q₀, y₀⟩ = s₀ ∧
      (∀ x, F (⟨q₀, y₀⟩, (Q.realise q₀ x).val) = (P.realise s₀ (iso₀.hom x)).val) ∧
      ∀ z ∈ U, ∃ hz : Label.valid (n := n) (ℓ := ℓ) (P := Q) z,
        ∃ i : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) z hz) (P.obj (c z)).val,
          ∀ x, F (z, (Q.realise z.1 x).val) = (P.realise (c z) (i.hom x)).val := by
  letI : TopologicalSpace (PatchLabels Q r) := Label.labelTop Q r
  obtain ⟨V, hV, v₀, _, ⟨e₀⟩⟩ := KSChart.exists_chart g (n + r) hr (P.obj s₀)
  let a₀ : LabelLift (n := n) (ℓ := ℓ) (r := r) Q V :=
    { b := q₀
      y := y₀
      legal := hleg₀
      c := v₀
      order := 1
      iso := (iso₀.trans e₀.symm).trans (isoReindexOne (V.obj v₀).val) }
  have hvar : Label.variation (n := n) (ℓ := ℓ) Q r :=
    Move.change_labels hℓ hr Q hQ
  obtain ⟨U₁, s₁, hs₁, ha₁, hcent₁⟩ := Label.transfer hvar hV a₀
  obtain ⟨f, u, hv₀, hf₀, hu_src, _, hfC, _, huC, _, hmid, hend⟩ := hV.2 P hP v₀ s₀ e₀
  let U : Set (PatchLabels Q r) := U₁ ∩ (fun z => (s₁ z).c) ⁻¹' f.source
  have hU_open : IsOpen U := hs₁.2.2.2.1.isOpen_inter_preimage hs₁.1 f.open_source
  have hU_mem : (⟨q₀, y₀⟩ : PatchLabels Q r) ∈ U := by
    refine ⟨ha₁, ?_⟩
    change (s₁ (Label.param a₀)).c ∈ f.source
    rw [hcent₁]
    exact hv₀
  let c : PatchLabels Q r → P.B := fun z => f (s₁ z).c
  let F : PatchLabels Q r × Q.T → P.T := fun p => u (Label.ev (s₁ p.1) p.2)
  have hc_cont : ContinuousOn c U :=
    hfC.continuousOn.comp (hs₁.2.2.2.1.mono inter_subset_left) (fun _ hz => hz.2)
  have hF_maps : Set.MapsTo (fun p : PatchLabels Q r × Q.T => Label.ev (s₁ p.1) p.2)
      (Label.domain (P := Q) U) u.source := by
    rintro ⟨z, p⟩ ⟨hzU, hp⟩
    have hparam : Label.param (s₁ z) = z := hs₁.2.1 z hzU.1
    have hp' : Q.F.proj p = (s₁ z).b := hp.trans (congrArg Sigma.fst hparam).symm
    obtain ⟨x, hx⟩ := (Q.realise (s₁ z).b).surjective ⟨p, hp'⟩
    have hxp : (Q.realise (s₁ z).b x).val = p := congrArg Subtype.val hx
    dsimp only
    rw [← hxp, Label.ev_realise, hu_src, mem_preimage]
    have hproj : V.F.proj (V.realise (s₁ z).c ((s₁ z).iso.hom x)).val = (s₁ z).c :=
      (V.realise _ _).property
    rw [hproj]
    exact hzU.2
  have hF_cont : ContinuousOn F (Label.domain (P := Q) U) :=
    huC.continuousOn.comp
      (hs₁.2.2.2.2.mono (fun _ hp => ⟨hp.1.1, hp.2⟩)) hF_maps
  refine ⟨U, c, F, hU_open, hU_mem, hc_cont, hF_cont, ?_, ?_, ?_⟩
  · change f (s₁ (Label.param a₀)).c = s₀
    rw [hcent₁]
    exact hf₀
  · intro x
    change u (Label.ev (s₁ (Label.param a₀)) (Q.realise a₀.b x).val) = _
    rw [hcent₁, Label.ev_realise]
    dsimp only [a₀, MarkedCurve.Iso.trans, MarkedCurve.Iso.symm, isoReindexOne,
      Equiv.trans_apply, Equiv.refl_apply]
    rw [hmid]
    exact congrArg (fun p => (P.realise s₀ p).val) (e₀.hom.apply_symm_apply (iso₀.hom x))
  · intro z hz
    have hparam : Label.param (s₁ z) = z := hs₁.2.1 z hz.1
    have hord : (s₁ z).order = 1 := hs₁.2.2.1 z hz.1
    obtain ⟨iV, hiV⟩ := hend (s₁ z).c hz.2
    have h_eq : ∀ (a : LabelLift (n := n) (ℓ := ℓ) (r := r) Q V)
        (hp : Label.param a = z) (ho : a.order = 1),
        ∃ hz' : Label.valid (n := n) (ℓ := ℓ) (P := Q) z,
          ∃ i : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) z hz')
            (V.obj a.c).val,
            ∀ x, Label.ev a (Q.realise z.1 x).val = (V.realise a.c (i.hom x)).val := by
      intro a hp ho
      rcases a with ⟨b, y, leg, cV, ord, isoV⟩
      dsimp only [Label.param] at hp
      subst hp
      dsimp only at ho
      subst ho
      refine ⟨leg, isoV.trans (isoReindexOne (V.obj cV).val).symm, ?_⟩
      intro x
      exact Label.ev_realise ⟨b, y, leg, cV, 1, isoV⟩ x
    obtain ⟨hz', iQ, hiQ⟩ := h_eq (s₁ z) hparam hord
    refine ⟨hz', iQ.trans iV, ?_⟩
    intro x
    change u (Label.ev (s₁ z) (Q.realise z.1 x).val) = _
    rw [hiQ x, hiV (iQ.hom x)]
    rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Remark
end

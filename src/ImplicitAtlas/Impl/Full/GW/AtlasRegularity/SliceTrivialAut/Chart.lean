import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ChangeLabels
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AfterNodes

/-!
# A single chart for relabelled curves

Let curves of a patch with auxiliary labels be given, together with new ordered marks which
converge to a stable configuration on the central curve.  Then all these relabelled curves, the
central one included, are members of one versal patch, compatibly with the total spaces.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Chart

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n ℓ r : ℕ}

/-- Legality of the new list of marks. -/
theorem legal_new (A : MarkedCurve g (n+ℓ)) (Y : Fin r → A.curve.C) (hinj : Function.Injective Y)
    (hold : ∀ (i : Fin n) j, A.mark (Fin.castAdd ℓ i) ≠ Y j) (hnode : ∀ j, Y j ∉ A.curve.nodes) :
    legalMarks A.curve.ν (newLabels (n := n) (ℓ := ℓ) A Y) := by
  refine ⟨?_, fun i => ?_⟩
  · refine Function.Injective.comp ?_ finSumFinEquiv.symm.injective
    refine Function.Injective.sum_elim ?_ hinj (fun i j => hold i j)
    intro i j h
    exact Fin.castAdd_injective _ _ (A.legal.1 h)
  · unfold newLabels
    simp only [Function.comp_apply]
    cases finSumFinEquiv.symm i with
    | inl i => exact A.legal.2 (Fin.castAdd ℓ i)
    | inr j => exact hnode j

private theorem auxIndex_refl :
    auxIndex n (1 : Equiv.Perm (Fin r)) = Equiv.refl (Fin (n+r)) := by
  ext i
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  rw [auxIndex_apply]
  cases z <;> rfl

private theorem ev_of_param {P : CurvePatch g (n+ℓ)} {Q : CurvePatch g (n+r)}
    (a : LabelLift (n := n) (ℓ := ℓ) (r := r) P Q)
    (b : P.B) (y : Fin r → (P.obj b).val.curve.C) (hp : Label.param a = ⟨b, y⟩)
    (ho : a.order = 1) :
    ∃ (h : legalMarks (P.obj b).val.curve.ν (newLabels (n := n) (ℓ := ℓ) (P.obj b).val y))
      (κ : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) (P.obj b).val y h) (Q.obj a.c).val),
      ∀ x, Label.ev a (P.realise b x).val = (Q.realise a.c (κ.hom x)).val := by
  rcases a with ⟨b', y', h', c', σ, i⟩
  change (⟨b', y'⟩ : PatchLabels P r) = ⟨b, y⟩ at hp
  cases hp
  change σ = 1 at ho
  subst ho
  refine ⟨h', { lift := i.lift, hom := i.hom, hom_ν := i.hom_ν, hom_mark := fun k => ?_ },
    fun x => Label.ev_realise (⟨b, y, h', c', 1, i⟩ :
      LabelLift (n := n) (ℓ := ℓ) (r := r) P Q) x⟩
  have h := i.hom_mark k
  change _ = (Q.obj c').val.mark (auxIndex n (1 : Equiv.Perm (Fin r)) k) at h
  rw [auxIndex_refl] at h
  exact h

/-- The relabelled curves near a stable central configuration lie in one versal patch. -/
theorem labelled_chart {P : CurvePatch g (n+ℓ)} (hP : WT.HolomorphicPatch P)
    (hℓ : stableRange g (n+ℓ)) (hr : stableRange g (n+r))
    {K : Type} (l : Filter K) (b : K → P.B) (s : P.B) (hb : Tendsto b l (𝓝 s))
    (y : ∀ k, Fin r → (P.obj (b k)).val.curve.C)
    (y₀ : Fin r → (P.obj s).val.curve.C)
    (h₀ : legalMarks (P.obj s).val.curve.ν (newLabels (n := n) (ℓ := ℓ) (P.obj s).val y₀))
    (hconv : ∀ j, Tendsto (fun k => (P.realise (b k) (y k j)).val) l
      (𝓝 (P.realise s (y₀ j)).val))
    (hst : IsStable (markedRelation g (n+r))
      (remarkCurve (n := n) (ℓ := ℓ) (P.obj s).val y₀ h₀)) :
    ∃ (Q : CurvePatch g (n+r)) (_ : VersalPatch Q) (c₀ : Q.B) (c : K → Q.B)
      (ev : K → P.T → Q.T) (ev₀ : P.T → Q.T)
      (κ₀ : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) (P.obj s).val y₀ h₀) (Q.obj c₀).val),
      Tendsto c l (𝓝 c₀) ∧
      (∀ w, ev₀ (P.realise s w).val = (Q.realise c₀ (κ₀.hom w)).val) ∧
      (∀ (p : K → P.T) (q : P.T), P.F.proj q = s → Tendsto p l (𝓝 q) →
        (∀ᶠ k in l, P.F.proj (p k) = b k) → Tendsto (fun k => ev k (p k)) l (𝓝 (ev₀ q))) ∧
      ∀ᶠ k in l, ∃ (h : legalMarks (P.obj (b k)).val.curve.ν
          (newLabels (n := n) (ℓ := ℓ) (P.obj (b k)).val (y k)))
        (κ : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) (P.obj (b k)).val (y k) h)
          (Q.obj (c k)).val),
        ∀ x, ev k (P.realise (b k) x).val = (Q.realise (c k) (κ.hom x)).val := by
  classical
  obtain ⟨Q, hQ, c₀, hc₀⟩ := versal_cover g (n+r) hr
    (DMcoarsePoint (markedRelation g (n+r))
      ⟨remarkCurve (n := n) (ℓ := ℓ) (P.obj s).val y₀ h₀, hst⟩)
  have heq : DMcoarsePoint (markedRelation g (n+r))
      ⟨remarkCurve (n := n) (ℓ := ℓ) (P.obj s).val y₀ h₀, hst⟩ =
      DMcoarsePoint (markedRelation g (n+r)) (Q.obj c₀) := hc₀.symm
  obtain ⟨f, hf, -⟩ := (DMcoarsePoint_eq _ _ _).1 heq
  obtain ⟨e, -⟩ := hf
  let a₀ : LabelLift (n := n) (ℓ := ℓ) (r := r) P Q :=
    { b := s
      y := y₀
      legal := h₀
      c := c₀
      order := 1
      iso :=
        { lift := e.lift
          hom := e.hom
          hom_ν := e.hom_ν
          hom_mark := fun k => by
            change _ = (Q.obj c₀).val.mark (auxIndex n (1 : Equiv.Perm (Fin r)) k)
            rw [auxIndex_refl]
            exact e.hom_mark k } }
  letI := Label.labelTop P r
  obtain ⟨U, sec, ⟨hUo, hpar, hord, hccont, hevcont⟩, hmem, hsec⟩ :=
    Label.transfer (P := P) (Q := Q) (Move.change_labels hℓ hr P hP) hQ a₀
  let z : K → PatchLabels P r := fun k => ⟨b k, y k⟩
  have hz : Tendsto z l (𝓝 (Label.param a₀)) := by
    have hind : Topology.IsInducing
        (fun w : PatchLabels P r => (w.1, fun i => (P.realise w.1 (w.2 i)).val)) := ⟨rfl⟩
    rw [hind.tendsto_nhds_iff]
    exact hb.prod_mk_nhds (tendsto_pi_nhds.2 hconv)
  have hzU : ∀ᶠ k in l, z k ∈ U := hz (hUo.mem_nhds hmem)
  refine ⟨Q, hQ, c₀, fun k => (sec (z k)).c, fun k => Label.ev (sec (z k)), Label.ev a₀, e,
    ?_, ?_, ?_, ?_⟩
  · have h := (hccont.continuousAt (hUo.mem_nhds hmem)).tendsto.comp hz
    rw [hsec] at h
    exact h
  · intro w
    exact Label.ev_realise a₀ w
  · intro p q hq hp hfib
    have hd : (Label.param a₀, q) ∈ Label.domain (P := P) U := ⟨hmem, hq⟩
    have hw : Tendsto (fun k => (z k, p k)) l
        (𝓝[Label.domain (P := P) U] (Label.param a₀, q)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hz.prod_mk_nhds hp, ?_⟩
      filter_upwards [hzU, hfib] with k h1 h2
      exact ⟨h1, h2⟩
    have h := (hevcont _ hd).tendsto.comp hw
    rw [hsec] at h
    exact h
  · filter_upwards [hzU] with k hk
    exact ev_of_param (sec (z k)) (b k) (y k) (hpar _ hk) (hord _ hk)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Chart

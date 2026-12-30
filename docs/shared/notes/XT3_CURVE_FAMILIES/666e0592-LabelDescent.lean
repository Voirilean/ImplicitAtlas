import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LabelGerm

/-! The étale and uniqueness conclusions of (B.1.9) follow from the
existence of continuous local ordered sections with continuous evaluation. -/
noncomputable section
open scoped Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

variable {g n ℓ r : ℕ} {P : CurvePatch g (n+ℓ)} {Q : CurvePatch g (n+r)}
local notation "L" => LabelLift (n := n) (ℓ := ℓ) (r := r) P Q
local notation "Y" => PatchLabels P r
local instance : TopologicalSpace Y := labelTop P r

theorem descend
    (h : ∀ a : L, ∃ (U : Set Y) (s : Y → L),
      sectionOn U s a.order ∧ param a ∈ U ∧ s (param a) = a) :
    localRemarking (n := n) (ℓ := ℓ) (r := r) P Q := by
  choose U s hs hu he using h
  have hU := fun a => (hs a).1
  letI : TopologicalSpace L := Sections.top U s hU
  obtain ⟨hl,hp,ho⟩ := Sections.charts U s hU param hu he (fun a => (hs a).2.1)
    (fun a b _ => germ (hs a) (hs b))
  refine ⟨Sections.top U s hU, hl, uniqueLocalLift_of_etale hl, ?_, ?_, ?_⟩
  · exact Sections.continuous U s hU (fun a => (hs a).2.2.2.1)
  · letI : TopologicalSpace (Equiv.Perm (Fin r)) := ⊥
    apply Sections.continuous U s hU
    intro a
    exact (continuousOn_const (c := a.order)).congr (fun y hy => (hs a).2.2.1 y hy)
  let E := Σ a : L, (P.obj a.b).val.curve.C
  let ι := fun z : E => (z.1, (P.realise z.1.b z.2).val)
  letI : TopologicalSpace E := TopologicalSpace.induced ι inferInstance
  have hι : Continuous ι := continuous_induced_dom
  let f := fun z : E => (param z.1, (P.realise z.1.b z.2).val)
  have hf : Continuous f := (hp.comp hι.fst).prod_mk hι.snd
  refine continuous_iff_continuousAt.2 ?_
  intro z
  let a := z.1
  have ha : z.1 ∈ s a '' U a := ⟨param a,hu a,he a⟩
  have hw : ∀ᶠ w in 𝓝 z, w.1 ∈ s a '' U a :=
    hι.fst.continuousAt ((ho a).mem_nhds ha)
  have hg : ∀ᶠ w in 𝓝 z, param w.1 ∈ U a ∧ s a (param w.1) = w.1 := by
    filter_upwards [hw] with w hw'
    obtain ⟨y,hy,heq⟩ := hw'
    rw [← heq, (hs a).2.1 y hy]
    exact ⟨hy,rfl⟩
  have ht : Tendsto f (𝓝 z) (𝓝[domain (U a)] (f z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt, hg.mono (fun w h =>
      ⟨h.1,(P.realise w.1.b w.2).property⟩)⟩
  have hm : f z ∈ domain (U a) := ⟨hu a,(P.realise z.1.b z.2).property⟩
  have hh := ((hs a).2.2.2.2 _ hm).tendsto.comp ht
  have hvalue : ∀ w : E, s a (param w.1) = w.1 →
      ev (s a (f w).1) (f w).2 = (Q.realise w.1.c (w.1.iso.hom w.2)).val := by
    intro w hw'
    dsimp only [f]
    rw [hw',ev_realise]
  rw [hvalue z (he a)] at hh
  exact hh.congr' (hg.mono (fun w h => hvalue w h.2))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

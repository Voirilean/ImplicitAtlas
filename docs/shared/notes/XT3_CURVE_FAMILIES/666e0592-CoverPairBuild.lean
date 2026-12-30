import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverFitted

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

namespace Pairing

variable {N E : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ,ℂ) ω N] [Finite E]
  (br : E × Bool → N) (hi : Function.Injective br)
  (hc : ConnectedSpace (Base br hi))
  {b : ℕ} (q : Fin b → N) (hq : Function.Injective q)
  (hd : ∀ j, q j ∉ range br)
  (hst : IsStable (markedRelation (genus br hi hc) b) (marked br hi hc q hq hd))

abbrev central := (⟨marked br hi hc q hq hd,hst⟩ : StableMarked (genus br hi hc) b)

theorem build [Nonempty N] {t δ : ℕ} (S : Setup N t) (β : Fin δ ≃ E)
    (hm : 3 ≤ b) (hdim : t + δ = 3 * genus br hi hc + b - 3)
    (ho : ∀ j, q j ∈ S.O) (hb : ∀ j, br j ∈ S.O) :
    ∃ R : Cfg (genus br hi hc) b (central br hi hc q hq hd hst),
      R.ρ < S.ρ / 2 ∧ R.q = q ∧
      ∃ (e : Fin R.δ ≃ E) (p : Fin R.m ≃ Fin t),
        R.S.ρ = S.ρ ∧ (∀ j v, R.br (j,v) = br (e j,v)) ∧
        ∀ j, R.S.p j = S.p (p j) := by
  let a := fun j : Fin δ × Bool => br (β j.1,j.2)
  have ha : Function.Injective a := hi.comp (β.prodCongr (Equiv.refl Bool)).injective
  have ha' : ∀ j, a j ∉ range q := by
    rintro j ⟨k,h⟩
    exact hd k ⟨_,h.symm⟩
  obtain ⟨r,hr,hcap,hdis,hmark⟩ := exists_radius S a ha (fun j => hb _)
    (range q) (finite_range q) ha'
  let ρ := min r (S.ρ/4)
  have hρ : 0 < ρ := lt_min hr (by linarith [S.pos])
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.closedBall 0 r :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have H : Discs S a ρ :=
    ⟨hρ,fun j => hsub.trans (hcap j),
      fun j k h => (hdis h).mono (image_mono hsub) (image_mono hsub),
      fun j => hb _⟩
  obtain ⟨G⟩ := exists_plumb S a ρ hρ H.cap H.disj
  have hbranch : ∀ x ∈ (nodal br hi hc).branchPoints, ∃ j, a j = x := by
    intro x hx
    obtain ⟨⟨k,v⟩,rfl⟩ := (branches br hi hc x).mp hx
    exact ⟨(β.symm k,v),by simp [a]⟩
  let R : Cfg (genus br hi hc) b (central br hi hc q hq hd hst) :=
    { m := t
      δ := δ
      S := S
      br := a
      node := node br hi ∘ β
      ρ := ρ
      H := H
      G := G
      q := q
      hgn := by unfold stableRange;omega
      dim := hdim
      ne := (inferInstance : Nonempty N)
      node_inj := (node_injective br hi).comp β.injective
      br_inj := ha
      br_ν := fun j v => node_eq br hi (β j) v
      branch := hbranch
      q_ν := fun _ => rfl
      q_O := ho
      q_disc := fun i k hk => hmark _ (mem_range_self i) k (image_mono hsub hk) }
  exact ⟨R,(min_le_right r _).trans_lt (by linarith [S.pos]),rfl,β,Equiv.refl _,rfl,
    fun _ _ => rfl,fun _ => rfl⟩

end Pairing

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

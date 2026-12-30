import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCapRecord

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {T : Type} [TopologicalSpace T]
    (g : LiftedSite C D → PartialHomeomorph ℂ T)
variable (hs : ∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1))
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target))
variable [Nonempty T] [T2Space T] [CompactSpace T] [A₀ : ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ,ℂ) ω T] {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

include hs hd in
theorem fit_surface (hc : ConnectedSpace (Pairing.Base (points C D g) (points_inj C hs hd)))
    (φ : Fin n → MarkIndex C D) (hφ : Function.Injective φ)
    {f : PartialHomeomorph M T} {U : Set M} {a : Site C → Fin d → ℂ → M}
    (h : cap_record C f g U a) :
    ∃ (G m l : ℕ) (A : StableMarked G (n+m)) (R : Cfg G (n+m) A)
      (g' : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
      (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
      (f' : PartialHomeomorph M A.val.curve.N),
        fitted C R g' β α φ ∧ cap_record C f' g' U a := by
  classical
  let E := NodeIndex C D
  let δ := Nat.card E
  let p := points C D g
  let hi := points_inj C hs hd
  let G := Pairing.genus p hi hc
  let j := Nat.card (Shift C d)
  obtain ⟨m,q,hm,hq,hp,h₃⟩ := place_marks C g hs hd φ hφ (j+δ)
  let l := 3*G + (n+m) - 3 - δ - j
  let J := Shift C d ⊕ Fin l
  have hd' : Nat.card J + δ = 3*G + (n+m) - 3 := by
    have hj : Nat.card J = j + l := by
      unfold J j
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
    rw [hj]
    unfold l
    omega
  have hcomp : ∀ k, Rechart.compatible (g k).symm := fun k =>
    ⟨(h.2.2.2.1 k).2,(h.2.2.2.1 k).1⟩
  obtain ⟨B,u,hM,ht,hg,hu,hv,hsub,hdis⟩ := Rechart.expand _ _ g
    (speed_ge C D) (radius_ge C D) hs hd hcomp _ (finite_range q) l C.H.pos
  have hcap := transport_caps (A := A₀) C h B ht
  letI := B
  letI : IsManifold 𝓘(ℂ,ℂ) ω T := hM
  let b : Fin (Nat.card J) ≃ J := (Finite.equivFin J).symm
  obtain ⟨S,hρ,hpt,hO,hO'⟩ := pin_setup C g hs hd hg u q hu hv hsub hdis b hp
  have hfree := placed_free C g hs hd hp
  have hm' : 3 ≤ n+m := by omega
  have hst := Pairing.stable p hi hc q hq hfree hm' h₃
  obtain ⟨R,hR,hqR,β,α,hρR,hbR,hpR⟩ :=
    Pairing.build p hi hc q hq hfree hst S (Finite.equivFin E).symm hm' hd' hO hO'
  refine ⟨_,m,l,_,R,g,β,α.trans b,f,?_,hcap⟩
  refine ⟨hρR.trans hρ,by rw [← hρ];exact hR,hs,hg,hd,hbR,?_,?_⟩
  · intro k
    rw [hpR,hpt,← Equiv.trans_apply,(α.trans b).apply_symm_apply]
    rfl
  intro k
  rw [hqR]
  exact hp.1 k

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

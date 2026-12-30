import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Enlarge
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ClassifyAs

/-! Drop a collection of marks in any analytic family when the central result stays stable. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move

variable {g n k m : ℕ}

def restrictIso {A B : MarkedCurve g (n+k)} (e : MarkedCurve.Iso A B) :
    MarkedCurve.Iso (dropAux (n := n) (r := k) A) (dropAux (n := n) (r := k) B) where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := e.hom_mark (Fin.castAdd k i)

theorem drop_locally (h : m = n+k) (hg : stableRange g n)
    (Q : CurveFamilyData g m) (c : Q.B)
    (hs : IsStable (markedRelation g n) (dropAux (n := n) (r := k) (castCurve (Q.obj c).val h))) :
    ∃ (P : CurvePatch g n), VersalPatch P ∧ ∃ (S : Set Q.B) (f : Q.B → P.B) (u : Q.T → P.T),
      IsOpen S ∧ c ∈ S ∧ ContinuousOn f S ∧ ContinuousOn u (Q.F.proj ⁻¹' S) ∧
      ∀ y ∈ S, ∃ i : MarkedCurve.Iso (dropAux (n := n) (r := k) (castCurve (Q.obj y).val h))
          (P.obj (f y)).val,
        ∀ x, u (Q.realise y x).val = (P.realise (f y) (i.hom x)).val := by
  let A := castCurve (Q.obj c).val h
  obtain ⟨P,hP,a,hk,⟨i⟩⟩ := KSChart.exists_chart g n hg ⟨dropAux A,hs⟩
  obtain ⟨G,b,e,d,q,hG,hd,hq,hr⟩ := enlarge (P.toData hP.1) hg A i.symm hk
  obtain ⟨S,f,u,ho,hc,hf,hu,he⟩ := classify_as h (by unfold stableRange at *; omega) G b hG Q c e
  refine ⟨P,hP,S,d ∘ f,q ∘ u,ho,hc,hd.comp_continuousOn hf,hq.comp_continuousOn hu,?_⟩
  intro y hy
  obtain ⟨p,hp⟩ := he y hy
  obtain ⟨r,hrr⟩ := hr (f y)
  exact ⟨(restrictIso (n := n) (k := k) p).trans r,
    fun x => (congrArg q (hp x)).trans (hrr (p.hom x))⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move

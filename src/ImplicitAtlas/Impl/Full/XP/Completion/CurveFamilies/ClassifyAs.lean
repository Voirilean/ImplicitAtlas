import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CastOrder

/-! Classification across the arithmetic identification of two parameter counts. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
variable {g m n : ℕ}

theorem classify_as (h : m = n) (hg : stableRange g n)
    (P : CurveFamilyData g n) (b : P.B) (hk : KSInjective P b)
    (Q : CurveFamilyData g m) (c : Q.B)
    (e : MarkedCurve.Iso (castCurve (Q.obj c).val h) (P.obj b).val) :
    ∃ (S : Set Q.B) (f : Q.B → P.B) (u : Q.T → P.T), IsOpen S ∧ c ∈ S ∧
      ContinuousOn f S ∧ ContinuousOn u (Q.F.proj ⁻¹' S) ∧
      ∀ y ∈ S, ∃ i : MarkedCurve.Iso (castCurve (Q.obj y).val h) (P.obj (f y)).val,
        ∀ x, u (Q.realise y x).val = (P.realise (f y) (i.hom x)).val := by
  subst m
  obtain ⟨L⟩ := KSChart.classify g n hg P b hk Q c e.symm
  exact ⟨L.U,L.f,L.u,L.isOpen,L.mem,L.holBase.continuousOn,L.holTotal.continuousOn,L.fibre⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move

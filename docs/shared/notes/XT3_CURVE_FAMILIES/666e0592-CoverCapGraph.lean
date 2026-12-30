import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCutFill
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCutMeet
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCapConvex
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverConnected

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] {d : ℕ}
    {p : M → RiemannSphere} {D : Decoration C d} {t : Fin C.δ → Fin d → ℂ}
    {a : Site C → Fin d → ℂ → M}

variable {T : Type} [TopologicalSpace T]
  {f : PartialHomeomorph M T} {g : LiftedSite C D → PartialHomeomorph ℂ T}

theorem index_injective (D : Decoration C d) :
    Function.Injective (fun p : NodeIndex C D × Bool => nodeIndex C D p.1 p.2) := by
  rintro ⟨⟨e,k⟩,v⟩ ⟨⟨e',l⟩,v'⟩ h
  have he : (e,v) = (e',v') := Sum.inl.inj (Sum.inr.inj (congrArg Sigma.fst h))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hk : k = l := by
    change (Sigma.mk (.inr (.inl (e,v))) k : LiftedSite C D) =
      Sigma.mk (.inr (.inl (e,v))) l at h
    exact Subtype.ext (congrArg (fun x : LiftedSite C D => x.2.val) h)
  rw [hk]

def points (D : Decoration C d) (g : LiftedSite C D → PartialHomeomorph ℂ T)
    (p : NodeIndex C D × Bool) := g (nodeIndex C D p.1 p.2) 0

theorem points_inj
    (hgs : ∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1))
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target)) :
    Function.Injective (points C D g) :=
  (centres_injective (e := exponent C D) (R := fun k => limitRadius C k.1) (g := g) (fun k => degreeAt_pos (cycles C D k.1) k.2.val)
    (fun k => C.H.pos.trans_le (radius_bounds C k.1).1) hgs hd).comp (index_injective C D)

theorem central_cap_cover (h : atlas_lifts C b i p D t a)
    (hfs : f.source = exterior (centres C) C.ρ (backdrop C b i) p)
    (hgs : ∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1))
    (hfg : ∀ x ∈ exterior (centres C) C.ρ (backdrop C b i) p, ∀ k z,
        z ∈ cap (exponent C D k) (limitRadius C k.1) → (f x = g k z ↔
          z ∈ collar (exponent C D k) (C.ρ/2) (limitRadius C k.1) ∧ a k.1 k.2.val z = x))
    (hcov : f.target ∪ (⋃ k, (g k).target) = univ) :
    univ ⊆ f '' nucleus (centres C) C.ρ (backdrop C b i) p ∪ ⋃ k, (g k).target := by
  intro y hy
  rw [← hcov] at hy
  rcases hy with hy|hy
  · let x := f.symm y
    have hx : x ∈ exterior (centres C) C.ρ (backdrop C b i) p := hfs ▸ f.map_target hy
    by_cases hn : x ∈ nucleus (centres C) C.ρ (backdrop C b i) p
    · exact Or.inl ⟨x,hn,f.right_inv hy⟩
    obtain ⟨k,z,hz,_,he⟩ := rim_fill C.H.pos (fun j => (radius_bounds C j).1)
      (view_match C b i) h.2.2.2 hx hn
    have hm : z ∈ cap (exponent C D k) (limitRadius C k.1) := mem_ball_zero_iff.mpr hz.2.2
    have hh : y = g k z := (f.right_inv hy).symm.trans ((hfg x hx k z hm).mpr ⟨hz,he⟩)
    rw [hh]
    exact Or.inr (mem_iUnion.mpr ⟨k,(g k).map_source ((hgs k).symm ▸ hm)⟩)
  exact Or.inr hy

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

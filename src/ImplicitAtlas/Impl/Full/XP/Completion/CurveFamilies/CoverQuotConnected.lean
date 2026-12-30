import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCapGraph
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPair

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

theorem quotient_connected [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [Nonempty T] (hb : buffered (centres C) C.ρ)
    (hp : Continuous p) (h : atlas_lifts C b i p D t a)
    (hfs : f.source = exterior (centres C) C.ρ (backdrop C b i) p)
    (hgs : ∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1))
    (hfg : ∀ x ∈ exterior (centres C) C.ρ (backdrop C b i) p, ∀ k z,
        z ∈ cap (exponent C D k) (limitRadius C k.1) → (f x = g k z ↔
          z ∈ collar (exponent C D k) (C.ρ/2) (limitRadius C k.1) ∧ a k.1 k.2.val z = x))
    (hcov : f.target ∪ (⋃ k, (g k).target) = univ)
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target)) :
    ConnectedSpace (Pairing.Base (points C D g) (points_inj C hgs hd)) := by
  classical
  let br := points C D g
  let hin := points_inj C hgs hd
  let Q := Pairing.point br hin
  have hc : Continuous Q := (Pairing.quotient_map br hin).continuous
  haveI : Nonempty (Pairing.Base br hin) := Nonempty.map Q inferInstance
  let A := nucleus (centres C) C.ρ (backdrop C b i) p
  have hA : IsCompact A := nucleus_compact hb C.H.pos hp
    ((backdrop_cont C b i).mono (screen_sub C b))
  have hs : A ⊆ f.source := by rw [hfs];exact nucleus_sub C.H.pos
  have hK : ∀ k, (chunk C b D a k).Nonempty := fun k => (cut_nonempty C b D k).image _
  have hHH : ∀ k, IsConnected (Q '' (g k).target) :=
    connected_caps (e := exponent C D) (fun _ => degreeAt_pos _ _)
      (fun k => C.H.pos.trans_le (radius_bounds C k.1).1) hgs hc
  refine connected_transport A (chunk C b D a) (Q ∘ f) (fun k => Q '' (g k).target)
    hA.isClosed (fun k => (chunk_compact C b i h k).isClosed)
    (hc.comp_continuousOn (f.continuousOn.mono hs)) hK hHH (cut_cover C b i h) ?_ ?_ ?_
  · intro y _
    obtain ⟨z,rfl⟩ := (Pairing.quotient_map br hin).surjective y
    rcases central_cap_cover C b i h hfs hgs hfg hcov (mem_univ z) with ⟨x,hx,rfl⟩|hh
    · exact Or.inl ⟨x,hx,rfl⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hh
    exact Or.inr (mem_iUnion.mpr ⟨k,z,hk,rfl⟩)
  · intro k x hx hk
    have hm := nucleus_sub C.H.pos hx
    obtain ⟨z,hz,he⟩ := chunk_overlap C b i hb h k hm hk
    have hm' : z ∈ cap (exponent C D k) (limitRadius C k.1) := mem_ball_zero_iff.mpr hz.2.2
    have heq := (hfg x hm k z hm').mpr ⟨hz,he⟩
    exact ⟨g k z,(g k).map_source ((hgs k).symm ▸ hm'),congrArg Q heq.symm⟩
  intro k l x hx hy
  rcases cut_meet C b i hb h k l hx hy with rfl|⟨e,v,w,rfl,rfl⟩
  · obtain ⟨y,hy'⟩ := (hHH k).1
    exact ⟨y,hy',hy'⟩
  have hmid : ∀ v, Pairing.node br hin e ∈ Q '' (g (nodeIndex C D e v)).target := by
    intro v
    let k := nodeIndex C D e v
    have hm : (0 : ℂ) ∈ (g k).source := by
      rw [hgs]
      exact cap_zero (degreeAt_pos _ _) (C.H.pos.trans_le (radius_bounds C _).1)
    exact ⟨_,(g k).map_source hm,Pairing.node_eq br hin e v⟩
  exact ⟨_,hmid v,hmid w⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

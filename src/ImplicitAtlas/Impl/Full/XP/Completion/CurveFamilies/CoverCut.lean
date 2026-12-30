import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSectorPlace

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

def tip (D : Decoration C d) (a : Site C → Fin d → ℂ → M)
    (k : LiftedSite C D) := a k.1 k.2.val

def chunk (D : Decoration C d) (a : Site C → Fin d → ℂ → M)
    (k : LiftedSite C D) := tip C D a k '' cut C b D k

theorem cut_info (h : atlas_lifts C b i p D t a)
    (k : LiftedSite C D) {z : ℂ} (hz : z ∈ cut C b D k) :
    p (tip C D a k z) = view C b i k.1 (z ^ exponent C D k) ∧
      ContinuousAt (tip C D a k) z := by
  rcases k with ⟨l|⟨e,v⟩|l,k⟩
  · have hd := h.1 l
    have hm : z ∈ cap (degreeAt (1 : Equiv.Perm (Fin d)) k.val) (2*C.ρ) :=
      sector_disc C b hz
    exact ⟨hd.2.1 _ k.property z hm,(hd.1 _ k.property).continuousAt (cap_open.mem_nhds hm)⟩
  · have hn := h.2.2.1 e
    have hs := (sector_node C b hz (punctured C b i e)).1
    have hm : z ∈ neckDomain (C.σ b e) C.ρ (degreeAt (D (.inl e)).1 k.val) := by
      refine ⟨?_,hs⟩
      intro h0
      have hne := ringDomain_nonzero (div_nonneg (norm_nonneg _) C.H.pos.le) hs
      exact hne (by subst z;exact zero_pow (degreeAt_pos (D (.inl e)).1 k.val).ne')
    exact ⟨hn.2.2.2.1 _ _ z hm,(hn.2.2.2.2.1 _ _ z hm).continuousAt⟩
  have hd := (h.2.1 l).1
  have hm : z ∈ cap (degreeAt (D (.inr l)).1 k.val) (2*C.ρ) := sector_disc C b hz
  exact ⟨hd.2.1 _ k.property z hm,(hd.1 _ k.property).continuousAt (cap_open.mem_nhds hm)⟩

theorem chunk_compact (h : atlas_lifts C b i p D t a) (k : LiftedSite C D) :
    IsCompact (chunk C b D a k) :=
  (cut_compact C b D k).image_of_continuousOn
    (fun _ hz => (cut_info C b i h k hz).2.continuousWithinAt)

theorem chunk_overlap (hb : buffered (centres C) C.ρ) (h : atlas_lifts C b i p D t a)
    (k : LiftedSite C D) {x : M} (hx : x ∈ exterior (centres C) C.ρ (backdrop C b i) p)
    (hk : x ∈ chunk C b D a k) :
    ∃ z ∈ collar (exponent C D k) (C.ρ/2) (limitRadius C k.1), tip C D a k z = x := by
  obtain ⟨z,hz,rfl⟩ := hk
  have hm : view C b i k.1 (z ^ exponent C D k) ∈ backdrop C b i '' screen C := by
    rw [← (cut_info C b i h k hz).1]
    exact hx
  exact ⟨z,(collar_mem (degreeAt_pos (cycles C D k.1) k.2.val) (half_pos C.H.pos).le).mpr
    ⟨sector_outer C b i hb hz hm,(sector_small C b hz).trans_le (radius_bounds C _).1⟩,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

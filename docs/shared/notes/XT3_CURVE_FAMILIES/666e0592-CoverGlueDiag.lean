import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSchlicht
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverOuterMap
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverActive
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverValid
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverProjectionTest
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverWarp
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSewHol
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverIsland
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSurface
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeMatch
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeForget
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverFitSurface
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRecordsBound

-- file: CoverLocalAnalytic
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {X Y M : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace M] [ChartedSpace ℂ M]

theorem local_compose {f : X → Y} {g : Y → M} {x : X}
    (hf : schlicht f x) (hg : schlicht g (f x)) : schlicht (g ∘ f) x := by
  obtain ⟨hh,U,hu,hi⟩ := hf
  obtain ⟨hh',V,hv,hj⟩ := hg
  exact ⟨hh'.comp x hh,U ∩ f ⁻¹' V,inter_mem hu (hh.continuousAt.preimage_mem_nhds hv),
    fun _ ha _ hb h => hi ha.1 hb.1 (hj ha.2 hb.2 h)⟩

theorem local_agree {f g : X → M} {x : X}
    (hf : schlicht f x) (he : g =ᶠ[𝓝 x] f) : schlicht g x := by
  obtain ⟨hh,U,hu,hi⟩ := hf
  refine ⟨hh.congr_of_eventuallyEq he,U ∩ {x | g x = f x},inter_mem hu he,?_⟩
  intro a ha b hb h
  exact hi ha.1 hb.1 (ha.2.symm.trans (h.trans hb.2))

theorem local_chart {f : X → M}
    {g : Y → M} (e : PartialHomeomorph X Y)
    (hi : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm e.target)
    (he : ∀ a ∈ e.source, g (e a) = f a) {x : X} (hx : x ∈ e.source)
    (hf : schlicht f x) : schlicht g (e x) := by
  have h := e.map_source hx
  have h' : schlicht f (e.symm (e x)) := by rw [e.left_inv hx]; exact hf
  have hs : schlicht e.symm (e x) :=
    ⟨hi.contMDiffAt (e.open_target.mem_nhds h),_,e.open_target.mem_nhds h,e.symm.injOn⟩
  apply local_agree (local_compose hs h')
  filter_upwards [e.open_target.mem_nhds h] with y hy
  exact (congrArg g (e.right_inv hy).symm).trans (he _ (e.map_target hy))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverExteriorHol
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {U : Set M} {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hf : cap_record C f g U a)
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)

include h ha hf hl in
theorem regular_exterior {x : A.val.curve.N} (hx : x ∈ f.target) :
    schlicht (fun y : Fib R.S (R.t z) => L y) x := by
  have hu : f.symm x ∈ U := by rw [← hf.1];exact f.map_target hx
  have he : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun y : Fib R.S (R.t z) => show A.val.curve.N from y) x := by
    apply exit_unshifted C R g β α h ha
    intro i w hw hwx
    let k := schifferIndex C D i
    have hm : w ∈ cap (exponent C D k) (limitRadius C k.1) := by
      unfold k
      rw [shift_degree]
      change w ^ 1 ∈ Metric.ball (0 : ℂ) (2*C.ρ)
      rw [pow_one,mem_ball_zero_iff]
      linarith [C.H.pos]
    have hc := ((hf.2.2.2.2.1 _ hu k w hm).mp ((f.right_inv hx).trans hwx.symm)).1.2.1
    change C.ρ/2 < ‖w ^ exponent C D (schifferIndex C D i)‖ at hc
    rw [shift_degree,pow_one] at hc
    exact not_le_of_gt hc hw
  have hei : schlicht (fun y : Fib R.S (R.t z) => show A.val.curve.N from y) x :=
    ⟨he,univ,univ_mem,fun _ _ _ _ h => h⟩
  have hes : schlicht f.symm x := ⟨hf.2.2.1.contMDiffAt
    (f.open_target.mem_nhds hx),_,f.open_target.mem_nhds hx,f.symm.injOn⟩
  apply local_agree (local_compose hei hes)
  filter_upwards [f.open_target.mem_nhds hx] with y hy
  exact hl hy

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverNonshift
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {U : Set M} {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hf : cap_record C f g U a)
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)

include h ha hf hl' in
theorem regular_nonshift {k : LiftedSite C D} {w : ℂ}
    (hk : ∀ i, schifferIndex C D i ≠ k) (hw : w ∈ (g k).source)
    (hh : schlicht (tip C D a k) w) :
    schlicht (fun y : Fib R.S (R.t z) => L y) (g k w) := by
  have h1 : schlicht L (g k w) := local_chart (g k) (hf.2.2.2.1 k).2 (hl' k) hw hh
  have h2 : schlicht (fun y : Fib R.S (R.t z) => show A.val.curve.N from y) (g k w) :=
    ⟨exit_nonshift C R g β α h ha hk hw,univ,univ_mem,fun _ _ _ _ he => he⟩
  exact local_compose (X := Fib R.S (R.t z)) (Y := A.val.curve.N) h2 h1

include h ha hf hl' in
theorem regular_mark {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (k : MarkIndex C D) {w : ℂ} (hw : w ∈ (g (markIndex C D k)).source) :
    schlicht (fun y : Fib R.S (R.t z) => L y) (g (markIndex C D k) w) := by
  apply regular_nonshift C R g β α h ha hf hl' (k := markIndex C D k)
    (fun _ hn => Sum.inl_ne_inr (congrArg Sigma.fst hn)) hw
  rw [h.2.2.1] at hw
  exact ⟨(hs.2.1 k.1).2 _ k.2.property _ hw,_,cap_open.mem_nhds hw,
    (hs.2.1 k.1).1.2.2.1 k.2.val k.2.property⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverNodeHol
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {U : Set M} {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hf : cap_record C f g U a)
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)

include h ha in
theorem end_in_neck {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hr' : C.ρ < 1) (j : Fin R.δ) (v : Bool)
    {w : ℂ} (hw : w ∈ (g (nodeIndex C D (β j) v)).source)
    (hx : g (nodeIndex C D (β j) v) w ∈ (R.Q z).f.source) :
    w ∈ neckDomain (C.σ b (β j).1) C.ρ
      (degreeAt (D (.inl (β j).1)).1 (β j).2.val) := by
  have ht : roots C (D := D) b t := fun e => (hs.2.2.1 e).1
  have hne := open_node C R β α ha ht (punctured C b i)
  have he : R.ρ/2 < ‖w‖ := by
    by_contra! hle
    rw [(R.Q z).f_source] at hx
    apply hx
    refine mem_iUnion.mpr ⟨(⟨j,hne j⟩,v),w,mem_closedBall_zero_iff.mpr hle,?_⟩
    exact end_coord C R g β α h j v w
  rw [h.2.2.1] at hw
  exact valid_end hr' R.H.pos (h.2.1.trans (half_lt_self C.H.pos))
    (degreeAt_pos _ _) (power_param C R β α ha ht j) (R.hσ z j) he
    (mem_ball_zero_iff.mp hw)

include h ha hf hl' in
theorem regular_node {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hr' : C.ρ < 1) (j : Fin R.δ) (v : Bool)
    {w : ℂ} (hw : w ∈ (g (nodeIndex C D (β j) v)).source)
    (hx : g (nodeIndex C D (β j) v) w ∈ (R.Q z).f.source) :
    schlicht (fun y : Fib R.S (R.t z) => L y) (g (nodeIndex C D (β j) v) w) := by
  apply regular_nonshift C R g β α h ha hf hl' (k := nodeIndex C D (β j) v)
    (fun _ hn => Sum.inl_ne_inr (congrArg Sigma.fst hn)) hw
  have hm := end_in_neck C R g β α h ha i hs hr' j v hw hx
  have hn := hs.2.2.1 (β j).1
  exact ⟨hn.2.2.2.2.1 _ v _ hm,_,(rootDomain_open (ringDomain_open _ _)).mem_nhds hm,
    hn.2.2.1 _ v⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverMatchedPane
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
  {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ,ℂ) ω T] {m : ℕ} (S : Setup T m) (s : S.B)

theorem matched_pane (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (l : Fin C.m) (j : Fin m) (hρ : S.ρ = C.ρ)
    (ht : s.val j = (C.t b).val l) {x : T} (hx : x ∈ S.D j) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun y : Fib S s => pane C b i (.inl l) (S.uc j y)) x := by
  have hw := warp_compatible C.S S (C.t b) s l j (hρ.trans he.symm) ht hx
  have hx' : ‖S.uc j x‖ < C.ρ := hx.2.trans_eq hρ
  have hs : (show Fib C.S (C.t b) from (C.S.uc l).symm (S.uc j x)) ∈ (C.Q b).f.source :=
    pane_inside C b hb (l := .inl l) (fun _ => Sum.inl_ne_inr)
      (mem_ball_zero_iff.mpr (by linarith [C.H.pos]))
  have hf := (C.Q b).f_hol.contMDiffAt ((C.Q b).f.open_source.mem_nhds hs)
  exact (i.lift.contMDiff _).comp (show Fib S s from x)
    (hf.comp (show Fib S s from x) hw)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {p : M → RiemannSphere} {L : T → M}

theorem on_matched_pane (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (l : Fin C.m) (j : Fin m) (hρ : S.ρ = C.ρ)
    (ht : s.val j = (C.t b).val l) {x : T} (hx : x ∈ S.D j)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)
    {u : ℂ → M} (hc : ContinuousOn u (Metric.ball 0 (2*C.ρ)))
    (hu : InjOn u (Metric.ball 0 (2*C.ρ)))
    (ha : ∀ w ∈ Metric.ball 0 (2*C.ρ), p (u w) = pane C b i (.inl l) w)
    (hl : ∀ y ∈ S.D j, L y = u (S.uc j y)) :
    schlicht (fun y : Fib S s => L y) x := by
  have hi' : MapsTo (S.uc j) (S.D j) (Metric.ball 0 (2*C.ρ)) := by
    intro y hy
    exact mem_ball_zero_iff.mpr (hy.2.trans (by linarith [C.H.pos]))
  have h1 : ContinuousOn L (S.D j) := (hc.comp
    ((S.uc j).continuousOn.mono fun _ hy => hy.1) hi').congr hl
  have h2 : InjOn L (S.D j) := by
    intro y hy w hw hh
    rw [hl _ hy,hl _ hw] at hh
    exact (S.uc j).injOn hy.1 hw.1 (hu (hi' hy) (hi' hw) hh)
  have ho : IsOpen (S.D j) := (S.psi s (.inr j)).open_source
  apply projection_test (Y := Fib S s) (U := S.D j) ho hx h1 h2 hp hfin
  refine (matched_pane C b i S s hb he l j hρ ht hx).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (congrArg p (hl y hy)).trans (ha _ (hi' hy))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverShiftHol
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {U : Set M} {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hf : cap_record C f g U a)
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)

include h ha hl' in
theorem regular_shift [T2Space M]
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (k : Shift C d) {w : ℂ} (hw : ‖w‖ ≤ C.ρ/2) :
    schlicht (fun y : Fib R.S (R.t z) => L y) (g (schifferIndex C D k) w) := by
  let j := α.symm (.inl k)
  have ht : ‖w‖ < R.S.ρ := by rw [h.1];linarith [C.H.pos]
  have hu := uc_target R.S j ht
  have hx : g (schifferIndex C D k) w ∈ R.S.D j := by
    rw [← shift_coord C R g β α h]
    exact ⟨(R.S.uc j).map_target hu,by rw [(R.S.uc j).right_inv hu]; exact ht⟩
  have hh := hs.1 k.1
  have hv := Finset.mem_univ k.2
  have hcap : cap (degreeAt (1 : Equiv.Perm (Fin d)) k.2) (2*C.ρ) =
      Metric.ball 0 (2*C.ρ) := by
    ext x
    change x ^ degreeAt (1 : Equiv.Perm (Fin d)) k.2 ∈ Metric.ball (0 : ℂ) (2*C.ρ) ↔ _
    rw [degree_one,pow_one]
  refine on_matched_pane (L := L) (u := a (.inl k.1) k.2)
    C b i R.S (R.t z) hb he k.1 j h.1 (shift_param C R β α ha k) hx hp hfin ?_ ?_ ?_ ?_
  · rw [← hcap]
    exact hh.1 _ hv
  · rw [← hcap]
    exact hh.2.2.1 _ hv
  · intro y hy
    have hn := hh.2.1 _ hv y (hcap.symm ▸ hy)
    rwa [degree_one,pow_one] at hn
  intro y hy
  have hc : R.S.uc j y ∈ (g (schifferIndex C D k)).source := by
    rw [h.2.2.1,shift_degree]
    change R.S.uc j y ^ 1 ∈ Metric.ball (0 : ℂ) (2*C.ρ)
    rw [pow_one,mem_ball_zero_iff]
    exact hy.2.trans (by rw [h.1];linarith [C.H.pos])
  have hl₀ := hl' (schifferIndex C D k) (R.S.uc j y) hc
  rw [← shift_coord C R g β α h] at hl₀
  exact (congrArg L ((R.S.uc j).left_inv hy.1).symm).trans hl₀

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverRegularOuter
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hf : cap_record C f g (exterior (centres C) C.ρ (backdrop C b i) p) a)
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hr' : C.ρ < 1)

omit [T2Space M] in
include h hs hf hb in
theorem hidden_radius {k : LiftedSite C D} {w : ℂ}
    (hw : w ∈ (g k).source) (hx : g k w ∉ f.target) : ‖w ^ exponent C D k‖ ≤ C.ρ/2 := by
  rw [h.2.2.1] at hw
  by_contra! hlt
  have hm : w ∈ collar (exponent C D k) (C.ρ/2) (limitRadius C k.1) := by
    refine ⟨?_,hlt,mem_ball_zero_iff.mp hw⟩
    rintro rfl
    rw [zero_pow (speed_ge C D k).ne',norm_zero] at hlt
    linarith [C.H.pos]
  obtain ⟨hw₁,hw₂⟩ := rim_project C.H.pos hb (fun j => (radius_bounds C j).2)
    (view_match C b i) hs.2.2.2 k hm
  have hu : tip C D a k w ∈ exterior (centres C) C.ρ (backdrop C b i) p := ⟨_,hw₁,hw₂.symm⟩
  have hfg := (hf.2.2.2.2.1 _ hu k w hw).mpr ⟨hm,rfl⟩
  exact hx (hfg ▸ f.map_source (hf.1.symm ▸ hu))

include h ha hl hl' hs hf hb he hp hfin hr' in
theorem regular_outer (x : Fib R.S (R.t z)) (hx : x ∈ (R.Q z).f.source) :
    schlicht (fun y : Fib R.S (R.t z) => L y) x := by
  by_cases hx' : (show A.val.curve.N from x) ∈ f.target
  · exact regular_exterior C R g β α h ha hf hl hx'
  have hc : (show A.val.curve.N from x) ∈ f.target ∪ ⋃ k, (g k).target := by
    rw [hf.2.2.2.2.2]
    exact mem_univ _
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hc.resolve_left hx')
  rw [← (g k).image_source_eq_target] at hk
  obtain ⟨w,hw,hwx⟩ := hk
  change (show Fib R.S (R.t z) from g k w) = x at hwx
  subst x
  have hw' := hidden_radius C R g β α h i hs hf hb hw hx'
  rcases k with ⟨l|⟨e,v⟩|l,k⟩
  · change ‖w ^ degreeAt (1 : Equiv.Perm (Fin d)) k.val‖ ≤ _ at hw'
    rw [degree_one,pow_one] at hw'
    exact regular_shift C R g β α h ha hl' i hs hb he hp hfin (l,k.val) hw'
  · obtain ⟨j,hj⟩ := β.surjective ⟨e,k⟩
    have hh := regular_node C R g β α h ha hf hl' i hs hr' j v (w := w)
    rw [hj] at hh
    exact hh hw hx
  exact regular_mark C R g β α h ha hf hl' i hs ⟨l,k⟩ hw

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverRestore
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hf : cap_record C f g (exterior (centres C) C.ρ (backdrop C b i) p) a)
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hr' : C.ρ < 1)

def neck_map (a : Site C → Fin d → ℂ → M) (j : Fin R.δ) :=
  tip C D a (nodeIndex C D (β j) true)

def glue_map (z : R.B) (a : Site C → Fin d → ℂ → M)
    (L : A.val.curve.N → M) (x : (R.Q z).Y) : M :=
  Bridge.Sew.glue (R.Q z) (fun y => L y) (neck_map C R β a) x

omit [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M] in
theorem restore_body {x : Fib R.S (R.t z)} (hx : x ∈ (R.Q z).f.source) :
    glue_map C R β z a L ((R.Q z).f x) = L x :=
  Bridge.Sew.glue_f (R.Q z) _ _ hx

include h hr' in
theorem new_neck_cap (j : Fin R.δ) (v : Bool) {w : ℂ} (hw : ‖w‖ < R.ρ) :
    w ∈ (g (nodeIndex C D (β j) v)).source := by
  rw [h.2.2.1]
  apply mem_ball_zero_iff.mpr
  exact small_power hr' (hw.trans (h.2.1.trans (half_lt_self C.H.pos))) (speed_ge C D _)

omit [T2Space M] in
include h ha hs hl' hr' in
theorem restore_neck (j : {e : Fin R.δ // R.σ z e ≠ 0}) {w : ℂ}
    (hw : w ∈ ((R.Q z).h j).source) :
    glue_map C R β z a L ((R.Q z).h j w) = neck_map C R β a j.val w := by
  refine Bridge.Sew.glue_h R.H (R.Q z) (fun y => L y) (neck_map C R β a) ?_ ?_ j hw
  · intro k y _ hy
    exact ((congrArg L (end_coord C R g β α h k true y)).trans
      (hl' _ y (new_neck_cap C R g β α h hr' k true hy))).symm
  intro k y _ hy
  have he := ((congrArg L (end_coord C R g β α h k false y)).trans
    (hl' _ y (new_neck_cap C R g β α h hr' k false hy))).symm
  rw [ha.2]
  exact ((hs.2.2.1 (β k).1).2.1 (β k).2.val y).symm.trans he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverGlueHol
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hf : cap_record C f g (exterior (centres C) C.ρ (backdrop C b i) p) a)
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hr' : C.ρ < 1)

omit [T2Space M] in
include h ha hs hr' in
theorem mapped_annulus (j : {e : Fin R.δ // R.σ z e ≠ 0}) {w : ℂ}
    (hw : w ∈ ((R.Q z).h j).source) :
    w ∈ neckDomain (C.σ b (β j.val).1) C.ρ
      (degreeAt (D (.inl (β j.val).1)).1 (β j.val).2.val) := by
  rw [(R.Q z).h_source] at hw
  have ht : roots C (D := D) b t := fun e => (hs.2.2.1 e).1
  exact valid_annulus hr' R.H.pos (h.2.1.trans (half_lt_self C.H.pos))
    (degreeAt_pos _ _) (power_param C R β α ha ht j.val) hw.1 hw.2

include h ha hl hl' hs hf hb he hp hfin hr' in
theorem regular_glue (x : (R.Q z).Y) : schlicht (glue_map C R β z a L) x := by
  rcases Bridge.Sew.reps (R.Q z) x with hx|⟨j,hx⟩
  · rw [← (R.Q z).f.image_source_eq_target] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact local_chart (f := fun y : Fib R.S (R.t z) => L y)
      (R.Q z).f (R.Q z).f_symm_hol (fun _ => restore_body C R β) hy
      (regular_outer C R g β α h ha hl hl' i hs hf hb he hp hfin hr' y hy)
  rw [← ((R.Q z).h j).image_source_eq_target] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  refine local_chart (f := neck_map C R β a j.val) ((R.Q z).h j)
    ((R.Q z).h_symm_hol j) (fun _ => restore_neck C R g β α h ha hl' i hs hr' j) hw ?_
  have hm := mapped_annulus C R g β α h ha i hs hr' j hw
  have hn := hs.2.2.1 (β j.val).1
  exact ⟨hn.2.2.2.2.1 _ true _ hm,_,(rootDomain_open (ringDomain_open _ _)).mem_nhds hm,
    hn.2.2.1 _ true⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverMarkUnique
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {p : M → RiemannSphere} {a : Site C → Fin d → ℂ → M}
    {t : Fin C.δ → Fin d → ℂ} {D : Decoration C d}
    (hs : atlas_lifts C b i p D t a)

include hs in
theorem mark_exists (h : Function.Surjective p) : Nonempty (MarkIndex C D) := by
  let j : Fin r := ⟨0,by omega⟩
  obtain ⟨x,hx⟩ := h (q j)
  obtain ⟨φ,_,_⟩ := label_marks C b i hs (fun _ : Fin 1 => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ⟨j,hx.symm⟩)
  exact ⟨φ 0⟩

include hs in
theorem mark_value (k : MarkIndex C D) :
    p (tip C D a (markIndex C D k) 0) = q k.1 := by
  have hm := (hs.2.1 k.1).1.2.1 _ k.2.property 0
    (cap_zero (degreeAt_pos _ _) (show 0 < 2*C.ρ by linarith [C.H.pos]))
  rw [zero_pow (degreeAt_pos _ _).ne',pane_origin] at hm
  exact hm

include hs in
theorem mark_edge (k : MarkIndex C D) (l : NodeIndex C D) (v : Bool) {w : ℂ}
    (hw : w ∈ neckDomain (C.σ b l.1) C.ρ (degreeAt (D (.inl l.1)).1 l.2.val)) :
    tip C D a (nodeIndex C D l v) w ≠ tip C D a (markIndex C D k) 0 := by
  intro h
  have hp := (hs.2.2.1 l.1).2.2.2.1 l.2.val v w hw
  have he := hp.symm.trans ((congrArg p h).trans (mark_value C b i hs k))
  let j := edge C b i l.1
  cases v
  · exact band_reg C b i j (band_recip C b j hw.2) ⟨_,he.symm⟩
  exact band_reg C b i j hw.2 ⟨_,he.symm⟩

include hs in
theorem marked_unique (hb : buffered (centres C) C.ρ) (k : MarkIndex C D)
    (l : LiftedSite C D) (hl : ∀ j, l.1 ≠ .inr (.inl j)) {w : ℂ}
    (hw : ‖w ^ exponent C D l‖ ≤ C.ρ/2)
    (he : tip C D a l w = tip C D a (markIndex C D k) 0) :
    markIndex C D k = l ∧ w = 0 := by
  have hu : w ∈ cut C b D l := by
    refine ⟨hw.trans (by linarith [C.H.pos]),?_⟩
    have hh : endWeight C b l.1 = 0 := by
      rcases l with ⟨j|j|j,t⟩
      · rfl
      · exact False.elim (hl j rfl)
      rfl
    rw [hh]
    exact mul_nonneg (half_pos C.H.pos).le (norm_nonneg _)
  have hv : (0 : ℂ) ∈ cut C b D (markIndex C D k) := by
    refine ⟨?_,mul_nonneg (half_pos C.H.pos).le (norm_nonneg _)⟩
    change ‖(0 : ℂ)^exponent C D (markIndex C D k)‖ ≤ _
    rw [zero_pow (speed_ge C D _).ne',norm_zero]
    linarith [C.H.pos]
  have hl' := regular_meet C b i hb hs (markIndex C D k) l
    (fun _ h => Sum.inr_ne_inl (Sum.inr.inj h)) ⟨0,hv,rfl⟩ ⟨w,hu,he⟩
  subst l
  exact ⟨rfl,(hs.2.1 k.1).1.2.2.1 _ k.2.property
    (sector_disc C b hu) (sector_disc C b hv) he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverBodyMark
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hf : cap_record C f g (exterior (centres C) C.ρ (backdrop C b i) p) a)
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hr' : C.ρ < 1)

omit [T2Space M] in
include h ha hl hl' hs hf hb hr' in
theorem body_mark (k : MarkIndex C D) {x : A.val.curve.N}
    (hx : x ∈ (R.Q z).f.source) (heq : L x = tip C D a (markIndex C D k) 0) :
    x = g (markIndex C D k) 0 := by
  have hn : x ∉ f.target := by
    intro hx'
    have hu : f.symm x ∈ exterior (centres C) C.ρ (backdrop C b i) p := by
      rw [← hf.1]
      exact f.map_target hx'
    obtain ⟨y,hy,hy'⟩ := hu
    exact screen_regular C b i hb hy ⟨k.1,((mark_value C b i hs k).symm.trans
      ((congrArg p (heq.symm.trans (hl hx'))).trans hy'.symm))⟩
  have hall : x ∈ f.target ∪ ⋃ j, (g j).target := by
    rw [hf.2.2.2.2.2]
    exact mem_univ _
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hall.resolve_left hn)
  rw [← (g j).image_source_eq_target] at hj
  obtain ⟨w,hw,rfl⟩ := hj
  have he' := (hl' j w hw).symm.trans heq
  by_cases hkey : ∀ l, j.1 ≠ .inr (.inl l)
  · obtain ⟨rfl,rfl⟩ := marked_unique C b i hs hb k j hkey
      (hidden_radius C R g β α h i hs hf hb hw hn) he'
    rfl
  push_neg at hkey
  obtain ⟨⟨e,v⟩,he⟩ := hkey
  rcases j with ⟨j,l⟩
  change j = _ at he
  subst j
  obtain ⟨d,hd⟩ := β.surjective ⟨e,l⟩
  have hm := end_in_neck C R g β α h ha i hs hr' d v (w := w)
  rw [hd] at hm
  exact False.elim (mark_edge C b i hs k ⟨e,l⟩ v (hm hw hx) he')

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverGlueIso
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hf : cap_record C f g (exterior (centres C) C.ρ (backdrop C b i) p) a)
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hr' : C.ρ < 1)

omit [T2Space M] in
include h hr' in
theorem body_origin (z : R.B) (k : MarkIndex C D) :
    g (markIndex C D k) 0 ∈ (R.Q z).f.source := by
  rw [(R.Q z).f_source]
  intro hx
  obtain ⟨⟨j,v⟩,w,hw,hw'⟩ := mem_iUnion.mp hx
  have hrw : ‖w‖ < R.ρ := (mem_closedBall_zero_iff.mp hw).trans_lt (half_lt_self R.H.pos)
  have he := (end_coord C R g β α h j.val v w).symm.trans hw'
  have hn : nodeIndex C D (β j.val) v ≠ markIndex C D k :=
    fun h => Sum.inl_ne_inr (Sum.inr.inj (congrArg Sigma.fst h))
  have hm := new_neck_cap C R g β α h hr' j.val v hrw
  have h0 := origin_in_source C g h.2.2.1 (markIndex C D k)
  exact disjoint_left.mp (h.2.2.2.2.1 hn) ((g _).map_source hm)
    (he.symm ▸ (g _).map_source h0)

include h ha hl hl' hs hf hb hr' in
theorem singleton_glue (k : MarkIndex C D) :
    tip C D a (markIndex C D k) 0 ∈ singletons (glue_map C R β z a L) := by
  have hh := body_origin C R g β α h hr' z k
  refine ⟨(R.Q z).f (g (markIndex C D k) 0),?_,?_⟩
  · exact (restore_body C R β hh).trans
      (hl' _ 0 (origin_in_source C g h.2.2.1 _))
  intro x hL
  rcases Bridge.Sew.reps (R.Q z) x with hx|⟨j,hx⟩
  · rw [← (R.Q z).f.image_source_eq_target] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [restore_body C R β hy] at hL
    exact congrArg (R.Q z).f (body_mark C R g β α h ha hl hl' i hs hf hb hr' k hy hL)
  rw [← ((R.Q z).h j).image_source_eq_target] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  rw [restore_neck C R g β α h ha hl' i hs hr' j hw] at hL
  exact False.elim (mark_edge C b i hs k (β j.val) true
    (mapped_annulus C R g β α h ha i hs hr' j hw) hL)

include h ha hl hl' hs hf hb he hp hfin hr' in
theorem glue_isomorphism [ConnectedSpace M] (hM : Function.Surjective p) :
    ∃ e : (R.Q z).Y ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ M,
      ∀ j, e ((R.Q z).f (R.q (finSumFinEquiv (.inl j : Fin n ⊕ Fin m)))) =
        tip C D a (markIndex C D (φ j)) 0 := by
  obtain ⟨k⟩ := mark_exists C b i hs hM
  have he' := singleton_glue C R g β α h ha hl hl' i hs hf hb hr' k
  obtain ⟨e,hg⟩ := iso_of_single
    (regular_glue C R g β α h ha hl hl' i hs hf hb he hp hfin hr') ⟨_,he'⟩
  refine ⟨e,?_⟩
  intro j
  rw [hg,h.2.2.2.2.2.2.2]
  exact (restore_body C R β (body_origin C R g β α h hr' _ _)).trans
    (hl' _ 0 (origin_in_source C g h.2.2.1 _))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverRecover
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {g n G m : ℕ} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (z : R.B) (Z : StableMarked g n)
    (hn : Z.val.curve.nodes = ∅)

def recovers : Prop :=
  (∀ j, R.σ z j ≠ 0) ∧ ∃ e : (R.Q z).Y ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ Z.val.curve.N,
    ∀ j : Fin n, e ((R.Q z).f (show Fib R.S (R.t z) from R.q (Fin.castAdd m j))) =
      (normalizeSmooth Z.val.curve hn).symm (Z.val.mark j)

theorem smooth_normalization (hn : Z.val.curve.nodes = ∅) : ConnectedSpace Z.val.curve.N := by
  letI := Z.val.curve.connected
  let e := normalizeSmooth Z.val.curve hn
  exact e.symm.surjective.connectedSpace e.symm.continuous

theorem smooth_sewn (hσ : ∀ j, R.σ z j ≠ 0) : (R.obj z).val.curve.nodes = ∅ := by
  apply Subset.antisymm _ (empty_subset _)
  rintro x ⟨u,v,hne,hu,hv⟩
  exact False.elim (hne ((Bridge.νEquiv R z hσ).injective (hu.trans hv.symm)))

theorem recover_genus (h : recovers R z Z hn) : G = g := by
  obtain ⟨hσ,e,_⟩ := h
  have hs := smooth_sewn R z hσ
  have h₁ := geometricGenus (R.obj z) hs (smooth_normalization (R.obj z) hs)
  have h₂ := geometricGenus Z hn (smooth_normalization Z hn)
  change Module.finrank ℚ (VFC.HQ 1 (R.Q z).Y) / 2 = G at h₁
  rw [WT.finrank_HQ_congr e.toHomeomorph] at h₁
  exact h₁.symm.trans h₂

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverStabilize
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {g n m : ℕ} {A : StableMarked g (n+m)}
    (R : Cfg g (n+m) A) (z : R.B) (Z : StableMarked g n)
    (hn : Z.val.curve.nodes = ∅)

theorem recover_stabilization (hg : stableRange g n) (h : recovers R z Z hn) :
    ∃ a : Stabilization (n := n) (r := m) (R.obj z).val, a.target = Z := by
  obtain ⟨hσ,e,he⟩ := h
  let N := normalizeSmooth Z.val.curve hn
  let H := (Bridge.νEquiv R z hσ).symm.trans (e.toEquiv.trans N.toEquiv)
  have hν (x : (R.Q z).Y) : H (R.νfib z x) = N (e x) := by
    change N (e ((Bridge.νEquiv R z hσ).symm (Bridge.νEquiv R z hσ x))) = _
    rw [Equiv.symm_apply_apply]
  let i : MarkedCurve.Iso (dropAux (n := n) (r := m) (R.obj z).val) Z.val :=
    { lift := e
      hom := H
      hom_ν := hν
      hom_mark := fun j => by
        change H (R.fmark z (Fin.castAdd m j)) = Z.val.mark j
        rw [← Bridge.marked_pre,hν,he]
        exact N.apply_symm_apply _ }
  exact ⟨⟨hg,Z,i.hom,Contraction.iso i⟩,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverCentralRecord
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {g n r d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
  {F : Type} (V W : F → Set Γ.val.curve.N) (s : Finset Γ.val.curve.N)
  (c : Records C F s n d)

def central_for (g : ℕ) {G m : ℕ} (A : StableMarked G (n+m))
    (u : LiftedSite C c.1 → PartialHomeomorph ℂ A.val.curve.N) : Prop :=
  ∀ (Z : StableMarked g n) (hn : Z.val.curve.nodes = ∅)
    (b : C.B) (q : Fin r → RiemannSphere) (hi : Function.Injective q) (hr : 3 ≤ r)
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    (p : Z.val.curve.N → RiemannSphere)
    (t : Fin C.δ → Fin d → ℂ) (a : Site C → Fin d → ℂ → Z.val.curve.N)
    (w : F → Fin d → Γ.val.curve.N → Z.val.curve.N),
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p → (∀ y, (p ⁻¹' {y}).Finite) →
    (∀ z : ↥((range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (range q)ᶜ), z ∈ T.baseSet) →
    carries C b i V W s p (fun j => (normalizeSmooth Z.val.curve hn).symm (Z.val.mark j)) c t a w →
    ∃ f : PartialHomeomorph Z.val.curve.N A.val.curve.N,
      cap_record C f u (exterior (centres C) C.ρ (backdrop C b i) p) a

theorem central_record (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hV : catalogue C V W s) (h : Realized C V W s g c) :
    ∃ (G m l : ℕ) (A : StableMarked G (n+m)) (R : Cfg G (n+m) A)
      (u : LiftedSite C c.1 → PartialHomeomorph ℂ A.val.curve.N)
      (β : Fin R.δ ≃ NodeIndex C c.1) (α : Fin R.m ≃ Shift C d ⊕ Fin l),
      fitted C R u β α c.2.1 ∧ central_for C V W s c g A u := by
  obtain ⟨b,x,Z,hn,q,hi,hr,i,p,t,a,w,_,hp,hfin,hps,hT,hc⟩ := h
  haveI := smooth_normalization Z hn
  obtain ⟨T,τ,ht,hk,χ,hM,f,u,hfs,hus,hf,hfi,hu,hfu,hd,hcov⟩ :=
    central_surface C b i hb hp.continuous hps hc.1
  haveI : Nonempty T := Nonempty.map f inferInstance
  have hq := quotient_connected C b i hb hp.continuous hc.1 hfs hus hfu hcov hd
  have hφ : Function.Injective c.2.1 := by
    intro j k hj
    apply (normalizeSmooth Z.val.curve hn).symm.injective.comp Z.val.legal.1
    exact (hc.2.2.1 j).symm.trans ((congrArg (fun z => tip C c.1 a
      (markIndex C c.1 z) 0) hj).trans (hc.2.2.1 k))
  have hcap : cap_record C f u (exterior (centres C) C.ρ (backdrop C b i) p) a :=
    ⟨hfs,hf,hfi,hu,hfu,hcov⟩
  obtain ⟨G,m,l,A,R,v,β,α,k,hfit,hk'⟩ := fit_surface C u hus hd hq c.2.1 hφ hcap
  refine ⟨G,m,l,A,R,v,β,α,hfit,?_⟩
  intro Y hn' b' q' hi' hr' i' p' t' a' w' hp' hfin' hT' hc'
  haveI := smooth_normalization Y hn'
  obtain ⟨k',h₁,h₂,h₃,h₄,h₅⟩ := carry_over C b i i' hb he hV hp hfin hT hp' hfin' hT'
    hc hc' k v hk'.1 hk'.2.1 hk'.2.2.1 hk'.2.2.2.2.1
  refine ⟨k',h₁,h₃,h₄,hk'.2.2.2.1,h₅,?_⟩
  rw [h₂]
  exact hk'.2.2.2.2.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverRecoverRecord
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {g n r d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
  {F : Type} (V W : F → Set Γ.val.curve.N) (s : Finset Γ.val.curve.N)
  (c : Records C F s n d)

theorem recover_record (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ) (hr' : C.ρ < 1)
    (hV : catalogue C V W s) (h : Realized C V W s g c) :
    ∃ U ∈ 𝓝 C.b0, ∃ (G m : ℕ) (A : StableMarked G (n+m)) (R : Cfg G (n+m) A)
      (K : Set R.B), IsCompact K ∧ ∀ b ∈ U, ∀ x : StableClasses g n, tracked C V W s c b x →
      ∃ z ∈ K, ∃ (Z : StableMarked g n) (hn : Z.val.curve.nodes = ∅),
        DMcoarsePoint _ Z = x ∧ recovers R z Z hn := by
  obtain ⟨G,m,l,A,R,u,β,α,hf,hu⟩ := central_record C V W s c hb he hV h
  obtain ⟨U,hU,K,hK,hz⟩ := compact_coordinates C R β α
  refine ⟨U,hU,G,m,A,R,K,hK,?_⟩
  rintro b hbu x ⟨Z,hn,q,hi,hr,i,p,t,a,w,hx,hp,hfin,hps,hT,hc⟩
  haveI := smooth_normalization Z hn
  have ht : roots C (D := c.1) b t := fun e => (hc.1.2.2.1 e).1
  obtain ⟨z,hz',ha⟩ := hz b hbu t ht
  obtain ⟨f,hcap⟩ := hu Z hn b q hi hr i p t a w hp hfin hT hc
  obtain ⟨L,hl,hl'⟩ := outer_map C hcap hf.2.2.1 hf.2.2.2.2.1
  obtain ⟨e,he'⟩ := glue_isomorphism C R u β α hf ha hl hl' i hc.1 hcap hb he hp hfin hr' hps
  refine ⟨z,hz',Z,hn,hx,open_node C R β α ha ht (punctured C b i),e,?_⟩
  intro j
  exact (he' j).trans (hc.2.2.1 j)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverProof
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

theorem prove_record {g n : ℕ} (hg : stableRange g n) (r d : ℕ) : one_record g n r d := by
  intro Γ C hρ he hb F _ V W s hV c h
  obtain ⟨U,hU,G,m,A,R,K,hK,hu⟩ := recover_record C V W s c hb he hρ hV h
  by_cases hG : G = g
  · subst G
    refine ⟨U,hU,m,R.data,K,hK,?_⟩
    intro b hb' x hx
    obtain ⟨z,hz,Z,hn,rfl,hr⟩ := hu b hb' x hx
    obtain ⟨a,ha⟩ := recover_stabilization R z Z hn hg hr
    exact ⟨z,hz,a,congrArg (DMcoarsePoint _) ha⟩
  obtain ⟨_,_,Z,_⟩ := h
  obtain ⟨S,_⟩ := buffered_cfg g n hg Z
  refine ⟨U,hU,0,S.data,∅,isCompact_empty,?_⟩
  intro b hb' x hx
  obtain ⟨z,_,Z',hn,_,hr⟩ := hu b hb' x hx
  exact False.elim (hG (recover_genus R z Z' hn hr))

theorem via_records : ImplicitAtlas.Full.DM.CurveFamilies :=
  after_records fun _ _ hg _ r _ d _ _ _ => prove_record hg r d

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
#print axioms local_compose
#print axioms local_chart
#print axioms regular_exterior
#print axioms regular_nonshift
#print axioms regular_mark
#print axioms regular_node
#print axioms matched_pane
#print axioms on_matched_pane
#print axioms regular_shift
#print axioms hidden_radius
#print axioms regular_outer
#print axioms restore_neck
#print axioms mapped_annulus
#print axioms regular_glue
#print axioms mark_exists
#print axioms mark_edge
#print axioms marked_unique
#print axioms body_mark
#print axioms singleton_glue
#print axioms glue_isomorphism
#print axioms end_in_neck
#print axioms smooth_sewn
#print axioms recover_genus
#print axioms recover_stabilization
#print axioms central_record
#print axioms recover_record
#print axioms prove_record
#print axioms via_records

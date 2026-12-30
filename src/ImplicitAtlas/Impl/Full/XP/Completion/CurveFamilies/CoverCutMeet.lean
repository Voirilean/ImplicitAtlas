import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCutNode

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

theorem neck_meet (h : atlas_lifts C b i p D t a)
    (k l : NodeIndex C D) (v w : Bool) {x : M}
    (hx : x ∈ chunk C b D a (nodeIndex C D k v))
    (hy : x ∈ chunk C b D a (nodeIndex C D l w)) :
    k = l := by
  rcases k with ⟨e,k⟩
  rcases l with ⟨e',l⟩
  obtain ⟨y,h₁,he⟩ := on_base_neck C b i h e v k hx
  obtain ⟨y',h₂,he'⟩ := on_base_neck C b i h e' w l hy
  have heq := i.lift.toEquiv.injective (he.trans he'.symm)
  subst y'
  have hee : e = e' := by
    by_contra hn
    have hne : edge C b i e ≠ edge C b i e' := fun hh => hn (congrArg Subtype.val hh)
    exact disjoint_left.mp ((C.Q b).h_disj hne) h₁ h₂
  subst e'
  have hk : k.val = l.val := by
    by_contra hn
    exact disjoint_left.mp ((h.2.2.1 e).2.2.2.2.2.1 _ k.property _ l.property hn)
      (on_same_neck C b i h e v k hx) (on_same_neck C b i h e w l hy)
  exact congrArg (Sigma.mk e) (Subtype.ext hk)

theorem regular_meet (hb : buffered (centres C) C.ρ) (h : atlas_lifts C b i p D t a)
    (k l : LiftedSite C D) (hn : ∀ e, k.1 ≠ Sum.inr (Sum.inl e))
    {x : M} (hx : x ∈ chunk C b D a k) (hy : x ∈ chunk C b D a l) :
    k = l := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,he⟩ := hy
  have h₁ := (cut_info C b i h k hz).1
  have h₂ := (cut_info C b i h l hw).1
  have hv : visible C b i k.1 (z ^ exponent C D k) := by
    refine ⟨pane_inside C b hb hn (sector_disc C b hz),?_⟩
    rcases k with ⟨j|j|j,k⟩
    · rfl
    · exact False.elim (hn j rfl)
    rfl
  have hj := (visible_same C b i hb hz hw hv
    (h₁.symm.trans ((congrArg p he.symm).trans h₂))).1
  rcases k with ⟨j,k⟩
  rcases l with ⟨j',l⟩
  change j = j' at hj
  subst j'
  have hd : disc_sheets p (2*C.ρ) (pane C b i j) (cycles C D j) (selected C D j) (a j) := by
    rcases j with j|j|j
    · exact h.1 j
    · exact False.elim (hn j rfl)
    exact (h.2.1 j).1
  have hk : k.val = l.val := by
    by_contra hne
    exact disjoint_left.mp (hd.2.2.2.1 _ k.property _ l.property hne)
      ⟨z,sector_disc C b hz,rfl⟩ ⟨w,sector_disc C b hw,he⟩
  exact congrArg (Sigma.mk j) (Subtype.ext hk)

theorem cut_meet (hb : buffered (centres C) C.ρ) (h : atlas_lifts C b i p D t a)
    (k l : LiftedSite C D) {x : M}
    (hx : x ∈ chunk C b D a k) (hy : x ∈ chunk C b D a l) :
    k = l ∨ ∃ e v w, k = nodeIndex C D e v ∧ l = nodeIndex C D e w := by
  have hs : ∀ j : LiftedSite C D, (∀ e, j.1 ≠ Sum.inr (Sum.inl e)) ∨
      ∃ e v, j = nodeIndex C D e v := by
    rintro ⟨j|⟨e,v⟩|j,k⟩
    · exact Or.inl (fun _ => Sum.inl_ne_inr)
    · exact Or.inr ⟨⟨e,k⟩,v,rfl⟩
    exact Or.inl (fun _ h => Sum.inr_ne_inl (Sum.inr.inj h))
  rcases hs k with hk|⟨e,v,rfl⟩
  · exact Or.inl (regular_meet C b i hb h k l hk hx hy)
  rcases hs l with hl|⟨e',w,rfl⟩
  · exact Or.inl (regular_meet C b i hb h l _ hl hy hx).symm
  have he := neck_meet C b i h e e' v w hx hy
  subst e'
  exact Or.inr ⟨e,v,w,rfl,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

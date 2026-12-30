import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit

/-! The node change with a parameter in a complex Banach space is
locally biholomorphic. It sends the hypersurface xy = τ to the hypersurface
with the two axis derivatives absorbed into the smoothing parameter. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "Z" => (ℂ × ℂ) × E

def ch (A B : ℂ × E → ℂ) (p : Z) : Z :=
  ((X (fun z => A (z,p.2)) (fun z => B (z,p.2)) p.1.1 p.1.2,
    X (fun z => B (z,p.2)) (fun z => A (z,p.2)) p.1.2 p.1.1),p.2)

def multiplier (A B : ℂ × E → ℂ) (t : E) : ℂ :=
  c (fun z => A (z,t)) (fun z => B (z,t))

omit [CompleteSpace E] [NormedSpace ℂ E] in
theorem change_zero (A B : ℂ × E → ℂ) : ch A B 0 = 0 := by
  simp [ch,X]

omit [CompleteSpace E] in
theorem mul_deriv {f g : E → ℂ} {p : E} {D : E →L[ℂ] ℂ}
    (hf : HasFDerivAt f D p) (hg : DifferentiableAt ℂ g p)
    (hf0 : f p = 0) (hg0 : g p = 1) :
    HasFDerivAt (fun x => f x * g x) D p := by
  simpa only [hf0,hg0,zero_smul,one_smul,zero_add] using hf.mul hg.hasFDerivAt

omit [CompleteSpace E] in
theorem component (A B : ℂ × E → ℂ) (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0)
    (ha : A 0 = 0) (hb : B 0 = 0) (x y : Z →L[ℂ] ℂ) :
    let f := fun p : Z => X (fun z => A (z,p.2)) (fun z => B (z,p.2)) (x p) (y p)
    AnalyticAt ℂ f 0 ∧ HasFDerivAt f x 0 := by
  let t : Z →L[ℂ] E := ContinuousLinearMap.snd ℂ _ _
  have hu : AnalyticAt ℂ (fun p : Z => A (x p,p.2)) 0 :=
    (show AnalyticAt ℂ A (x 0,t 0) by simpa using hA).comp (f := fun p : Z => (x p,t p))
      ((x.analyticAt _).prod (t.analyticAt _))
  have hv : AnalyticAt ℂ (fun p : Z => B (y p,p.2)) 0 :=
    (show AnalyticAt ℂ B (y 0,t 0) by simpa using hB).comp (f := fun p : Z => (y p,t p))
      ((y.analyticAt _).prod (t.analyticAt _))
  have hw : AnalyticAt ℂ (fun p : Z => B (0,p.2)) 0 :=
    (show AnalyticAt ℂ B (0,t 0) by simpa using hB).comp (f := fun p : Z => (0,t p))
      (analyticAt_const.prod (t.analyticAt _))
  have hr : AnalyticAt ℂ (fun p : Z =>
      (1 - A (x p,p.2)) * (1 - B (0,p.2)) / (1 - B (y p,p.2))) 0 :=
    ((analyticAt_const.sub hu).mul (analyticAt_const.sub hw)).div (analyticAt_const.sub hv)
      (by simp [hb])
  exact ⟨(x.analyticAt _).mul hr,mul_deriv x.hasFDerivAt hr.differentiableAt (map_zero x)
    (by simp [hb,ha])⟩

theorem inv (A B : ℂ × E → ℂ) (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0)
    (ha : A 0 = 0) (hb : B 0 = 0) :
    ∃ H : PartialHomeomorph Z Z, 0 ∈ H.source ∧ 0 ∈ H.target ∧
      (∀ p, H p = ch A B p) ∧ ContDiffAt ℂ ω H 0 ∧ ContDiffAt ℂ ω H.symm 0 := by
  let x := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) E)
  let y := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) E)
  obtain ⟨hx,dx⟩ := component A B hA hB ha hb x y
  obtain ⟨hy,dy⟩ := component B A hB hA hb ha y x
  have h : ContDiffAt ℂ ω (ch A B) 0 :=
    ((hx.prod hy).prod analyticAt_snd).contDiffAt
  have hd : HasFDerivAt (ch A B) (ContinuousLinearEquiv.refl ℂ Z).toContinuousLinearMap 0 :=
    (dx.prod dy).prod hasFDerivAt_snd
  let H := h.toPartialHomeomorph (ch A B) hd le_top
  have hs : 0 ∈ H.source := h.mem_toPartialHomeomorph_source hd le_top
  have h0 : H 0 = 0 := change_zero A B
  refine ⟨H,hs,h0 ▸ H.map_source hs,fun _ => rfl,h,?_⟩
  have hi : ContDiffAt ℂ ω H.symm (ch A B 0) := h.to_localInverse hd le_top
  rwa [change_zero] at hi

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit

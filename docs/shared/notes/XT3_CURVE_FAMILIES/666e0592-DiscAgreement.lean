import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Discs

/-! Compactness promotes all smooth overlap equalities to a common base neighbourhood. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
open Buffer Interpolation Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable (Q : CurveFamilyData g n) (c : Q.B)
    {a : BaseModel g n → BaseModel g n}
    {U : Fin D.m → ℂ × BaseModel g n → ℂ} {A B : Fin D.δ → ℂ × BaseModel g n → ℂ}
    {X Y : Fin D.δ → Q.T → ℂ} {τ : Fin D.δ → Q.B → ℂ}
    {φ : Fin D.m → Q.T → ℂ} {ψ : Fin D.m → ℂ → Q.B → Q.T}
    {V : Set Q.B} {W : Fin D.m → Set Q.T}
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)

set_option maxHeartbeats 750000 in
theorem disc_agreement (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B) 
    (hc : discs D Q c V W φ ψ) (he : matched D Q c e ψ)

    (hr : 3/4 < D.r) (i j : Fin D.m) :
    ∀ᶠ t in 𝓝 c, ∀ z ∈ closedBall (0 : ℂ) (3/4), ∀ w ∈ closedBall (0 : ℂ) (3/4),
      ψ i z t = ψ j w t → imagePoint D Q c a U i z t = imagePoint D Q c a U j w t := by
  haveI := Q.geom.total_hausdorff
  refine uniform₂ (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    (fun z w t => ψ i z t = ψ j w t → imagePoint D Q c a U i z t = imagePoint D Q c a U j w t) ?_
  intro z hz w hw
  have hz' := closedBall_subset_ball hr hz
  have hw' := closedBall_subset_ball hr hw
  let l := fun p : (ℂ × ℂ) × Q.B => (p.1.1,p.2)
  let r := fun p : (ℂ × ℂ) × Q.B => (p.1.2,p.2)
  have hl : Tendsto l (𝓝 ((z,w),c)) (𝓝 (z,c)) :=
    (continuousAt_fst.comp continuousAt_fst).tendsto.prod_mk_nhds continuousAt_snd.tendsto
  have hr' : Tendsto r (𝓝 ((z,w),c)) (𝓝 (w,c)) :=
    (continuousAt_snd.comp continuousAt_fst).tendsto.prod_mk_nhds continuousAt_snd.tendsto
  by_cases hn : ψ i z c = ψ j w c
  · have ht := central_injective D Q c e he i j (D.ball_sub hz') (D.ball_sub hw') hn
    have ho : z ∈ D.Ov i j := ⟨hz',w,hw',ht.symm⟩
    have hm : imagePoint D Q c a U i z c ∈ D.W j := by
      rw [image_central D Q c h i hz',ht]
      exact (D.psi_mem j (D.ball_sub hw')).1
    have hw₁ : Tendsto r (𝓝 ((z,w),c)) (𝓝 (w,c)) := hr'
    have hW := hw₁ ((isOpen_ball.prod hc.1).mem_nhds (mk_mem_prod (D.ball_sub hw') hc.2.1))
    have hM := (image_cont D Q c h i hz').tendsto.comp hl
    filter_upwards [hl.eventually (smooth_read D Q c h i j ho),
      hl.eventually (image_proj D Q c h i hz'),hM ((D.hW j).1.mem_nhds hm),hW]
      with p heq hp hmem hwv hψ
    change D.φ j (imagePoint D Q c a U i p.1.1 p.2) =
      smoothMap Q c (U j) (φ j (ψ i p.1.1 p.2)) p.2 at heq
    have hwφ := ((hc.2.2 j).2.2.2.2.1 _ hwv.1 _ hwv.2).2.2
    rw [hψ] at heq
    have hh := (D.chart_mem j hmem).2
    change D.ψ j (D.φ j (imagePoint D Q c a U i p.1.1 p.2))
      (F.F.proj (imagePoint D Q c a U i p.1.1 p.2)) = imagePoint D Q c a U i p.1.1 p.2 at hh
    change F.F.proj (imagePoint D Q c a U i p.1.1 p.2) = baseMap D Q c a p.2 at hp
    change φ j (ψ j p.1.2 p.2) = p.1.2 at hwφ
    rw [heq,hwφ,hp] at hh
    exact hh.symm
  have hd := ((disc_cont D Q c hc i (D.ball_sub hz')).tendsto.comp hl).prod_mk_nhds
    ((disc_cont D Q c hc j (D.ball_sub hw')).tendsto.comp hr')
  filter_upwards [hd (isClosed_diagonal.isOpen_compl.mem_nhds hn)] with p hp heq
  exact (hp heq).elim

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink

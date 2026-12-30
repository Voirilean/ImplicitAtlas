import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Stage
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Paired

/-! Pulling the actual source charts back along an arbitrary
holomorphic base arc, simultaneously on all three overlap types. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
local notation "E" => BaseModel g n


def arc (Q : CurveFamilyData g n) (c : Q.B) (ψ : Fin D.m → ℂ → Q.B → Q.T)
    (γ : ℂ → E) (i : Fin D.m) (p : ℂ × ℂ) := Ψ' Q c ψ i (p.1,γ p.2)

theorem pull {γ : ℂ → E} {f : ℂ × E → ℂ} {z : ℂ}
    (hγ : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (hf : AnalyticAt ℂ f (z,0)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => f (p.1,γ p.2)) (z,0) := by
  have h : AnalyticAt ℂ f (z,γ 0) := by rwa [h0]
  exact h.comp (f := fun p : ℂ × ℂ => (p.1,γ p.2))
    (analyticAt_fst.prod (hγ.comp (f := Prod.snd) analyticAt_snd))

theorem arc_source (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)
    {O : Fin D.δ → Set Q.T} {X Y : Fin D.δ → Q.T → ℂ}
    (hO : ∀ j, IsOpen (O j))
    (hX : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (O j))
    (hY : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (O j))
    (hmatch : ∀ j, ∀ x : (F.obj b).val.curve.C,
      ((F.realise b x).val ∈ D.Oplus j ↔ (Q.realise c (e.hom x)).val ∈ O j))
    (hcoord : ∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.Oplus j →
      D.X j (F.realise b x).val = X j (Q.realise c (e.hom x)).val ∧
      D.Y j (F.realise b x).val = Y j (Q.realise c (e.hom x)).val)
    {V' : Set Q.B} {W' : Fin D.m → Set Q.T} {φ' : Fin D.m → Q.T → ℂ}
    {ψ' : Fin D.m → ℂ → Q.B → Q.T} (hV' : IsOpen V') (hcV' : c ∈ V')
    (hW' : ∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
      (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y))
    (hψ : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c)
    (γ : ℂ → E) (hγ : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) :
    source D (arc D Q c ψ' γ) φ' X Y := by
  have hn : ∀ i j, ∀ z ∈ D.Dom i j, ψ' i z c ∈ O j ∧
      X j (ψ' i z c) = D.Xb i j z ∧ Y j (ψ' i z c) = D.Yb i j z := by
    intro i j z hz
    have hz1 := D.ball_sub hz.1
    obtain ⟨x,hx⟩ := exists_realise _ (D.psi_mem i hz1).2.1
    have hxo : (F.realise b x).val ∈ D.Oplus j := by rw [hx];exact D.O_subset _ hz.2
    have h1 := (hmatch j x).mp hxo
    have h2 := hcoord j x hxo
    rw [hψ i z hz1 x hx] at h1 h2
    rw [hx] at h2
    exact ⟨h1,h2.1.symm,h2.2.symm⟩
  have hs : ∀ i j, ∀ z ∈ D.Ov i j, AnalyticAt ℂ (φ' j ∘ arc D Q c ψ' γ i) (z,0) ∧
      φ' j (arc D Q c ψ' γ i (z,0)) = D.G i j z := by
    intro i j z hz
    have hz1 := D.ball_sub hz.1
    obtain ⟨h1,h2⟩ := matched_forward D (Q := Q) (e := e) hV' hcV' hW' hψ hz1 (D.Ov_spec hz).1
    exact ⟨pull hγ h0 (analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hW' j).1 (hW' j).2.2.1 hz1 h1),
      by simpa only [arc,h0,Ψ'_apply,coord_zero] using h2⟩
  refine ⟨?_,fun i j z hz => (hs i j z hz).1,?_⟩
  · intro i j z hz
    refine ⟨?_,(hs i j z hz).1.comp (analyticAt_const.prod analyticAt_id),(hs i j z hz).2⟩
    have h : Tendsto (fun t => (z,γ t)) (𝓝 0) (𝓝 (z,0)) := by
      rw [← h0]
      exact (continuousAt_const.prod hγ.continuousAt : ContinuousAt (fun t => (z,γ t)) 0)
    apply h.eventually (p := fun p => Ψ' Q c ψ' j (φ' j (Ψ' Q c ψ' i p),p.2) = Ψ' Q c ψ' i p)
    have hz1 := D.ball_sub hz.1
    have hj := (matched_forward D (Q := Q) (e := e) hV' hcV' hW' hψ hz1 (D.Ov_spec hz).1).1
    have ht : ContinuousAt (Ψ' Q c ψ' i) (z,0) :=
      continuousAt_Ψ' (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV' (hW' i).2.2.2.1 hz1
    have hm : Ψ' Q c ψ' i (z,0) ∈ W' j := by simpa [Ψ',coord_zero] using hj
    have ht2 : Tendsto (fun p : ℂ × E => p.2) (𝓝 (z,0)) (𝓝 0) := continuousAt_snd
    have hp : ∀ᶠ p in 𝓝 (z,(0 : E)), coord Q c p.2 ∈ V' :=
      ht2.eventually (eventually_coordQ_mem (Q := Q) (c := c) hV' hcV')
    filter_upwards [ht ((hW' j).1.mem_nhds hm),hp,continuousAt_fst
      (isOpen_ball.mem_nhds hz1)] with p h1 h2 h3
    have h4 := ((hW' j).2.2.2.2.2 _ h1).2
    have h5 : Q.F.proj (Ψ' Q c ψ' i p) = coord Q c p.2 :=
      ((hW' i).2.2.2.2.1 p.1 h3 _ h2).2.1
    rw [h5] at h4
    exact h4
  intro i j z hz
  have h := hn _ _ _ hz
  exact ⟨pull hγ h0 (analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hO j) (hX j) (D.ball_sub hz.1) h.1),
    by simpa only [arc,h0,Ψ'_apply,coord_zero] using h.2.1,
    pull hγ h0 (analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hO j) (hY j) (D.ball_sub hz.1) h.1),
    by simpa only [arc,h0,Ψ'_apply,coord_zero] using h.2.2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher

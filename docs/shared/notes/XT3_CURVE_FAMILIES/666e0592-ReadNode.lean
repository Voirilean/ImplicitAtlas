import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Discs
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeGraph

/-! A nonzero branch and the common smoothing product determine the whole point. -/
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

    {O : Fin D.δ → Set Q.T} {N : Set Q.B} {s : ℝ}

def linked (O : Fin D.δ → Set Q.T) (X Y : Fin D.δ → Q.T → ℂ) :=
  (∀ j, ∀ x : (F.obj b).val.curve.C,
    (F.realise b x).val ∈ D.Oplus j ↔ (Q.realise c (e.hom x)).val ∈ O j) ∧
  ∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.Oplus j →
    D.X j (F.realise b x).val = X j (Q.realise c (e.hom x)).val ∧
    D.Y j (F.realise b x).val = Y j (Q.realise c (e.hom x)).val

def reads (j : Fin D.δ) (y : F.T) (t : F.B) (x w : ℂ) :=
  y ∈ D.Oplus j ∧ F.F.proj y = t ∧
    ((D.X j y ≠ 0 ∧ D.X j y = x) ∨ (D.Y j y ≠ 0 ∧ D.Y j y = w))

theorem reads.eq (j : Fin D.δ) {y : F.T} {t : F.B} {x w : ℂ} (h : reads D j y t x w)
    (ht : t ∈ D.Vn) (hx : ‖x‖ < D.δrPlus) (hw : ‖w‖ < D.δrPlus)
    (hp : x * w = D.τ j t) : y = D.Z j t x w := by
  obtain ⟨ho,ht',he⟩ := h
  obtain ⟨hz,hz',hx',hw'⟩ := D.hinverse j t ht x w hx hw hp
  have h₀ := D.hprod j y ho
  rw [ht',← hp] at h₀
  have hxy : D.X j y = x ∧ D.Y j y = w := by
    rcases he with ⟨hn,hx⟩|⟨hn,hy⟩
    · rw [← hx] at h₀
      exact ⟨hx,mul_left_cancel₀ hn h₀⟩
    rw [← hy] at h₀
    exact ⟨mul_right_cancel₀ hn h₀,hy⟩
  exact D.hinj j y ho _ hz (ht'.trans hz'.symm) (hxy.1.trans hx'.symm) (hxy.2.trans hw'.symm)

theorem linked.dom (hl : linked D Q c e O X Y) (he : matched D Q c e ψ)
    (i : Fin D.m) (j : Fin D.δ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (ho : ψ i z c ∈ O j) (hx : ‖X j (ψ i z c)‖ < D.δr) (hy : ‖Y j (ψ i z c)‖ < D.δr) :
    z ∈ D.Dom i j := by
  have hz' := D.ball_sub hz
  obtain ⟨x,hx'⟩ := exists_realise (F := F) (b := b) (D.ψ i z b) (D.psi_mem i hz').2.1
  have hm := he i z hz' x hx'
  have hmem := (hl.1 j x).mpr (by rwa [hm])
  obtain ⟨hx₀,hy₀⟩ := hl.2 j x hmem
  refine ⟨hz,?_⟩
  rw [← hx',D.hO_eq]
  exact ⟨hmem,by rwa [hx₀,hm],by rwa [hy₀,hm]⟩

theorem local_read (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (i : Fin D.m) (j : Fin D.δ) {z : ℂ} (hz : z ∈ D.Dom i j) :
    ∀ᶠ p in 𝓝 (z,c), reads D j (imagePoint D Q c a U i p.1 p.2) (baseMap D Q c a p.2)
      (action (A j) (B j) (X j (ψ i p.1 p.2)) (Y j (ψ i p.1 p.2)) (param Q c p.2))
      (action (B j) (A j) (Y j (ψ i p.1 p.2)) (X j (ψ i p.1 p.2)) (param Q c p.2)) := by
  have hm := D.O_subset j hz.2
  have ho : imagePoint D Q c a U i z c ∈ D.Oplus j := by
    rw [image_central D Q c h i hz.1]
    exact hm
  have hc := image_cont D Q c h i hz.1
  have hm' := hc.preimage_mem_nhds ((D.hOplus j).mem_nhds ho)
  have hp := image_proj D Q c h i hz.1
  by_cases hx : D.X j (D.ψ i z b) ≠ 0
  · have hn : D.X j (imagePoint D Q c a U i z c) ≠ 0 := by
      rwa [image_central D Q c h i hz.1]
    have hh := (D.hX j).continuousOn.continuousAt ((D.hOplus j).mem_nhds ho)
    filter_upwards [hm',hp,hc.eventually (hh.eventually_ne hn),
      axis_read D Q c h i j (show z ∈ D.Ax i j from ⟨hz.1,hz.2,hx⟩)] with p h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,Or.inl ⟨h₃,h₄⟩⟩
  have hy : D.Y j (D.ψ i z b) ≠ 0 :=
    fun h => not_node D (D.ball_sub hz.1) hm ⟨not_not.mp hx,h⟩
  have hn : D.Y j (imagePoint D Q c a U i z c) ≠ 0 := by
    rwa [image_central D Q c h i hz.1]
  have hh := (D.hY j).continuousOn.continuousAt ((D.hOplus j).mem_nhds ho)
  filter_upwards [hm',hp,hc.eventually (hh.eventually_ne hn),
    other_read D Q c h i j (show z ∈ D.Ay i j from ⟨hz.1,hz.2,hy⟩)] with p h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,Or.inr ⟨h₃,h₄⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink

import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Slice

/-! Gluing the analytic solution after reparametrizing the original source nodes. -/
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

    {O : Fin D.δ → Set Q.T} {N : Set Q.B}

set_option maxHeartbeats 2600000 in
theorem glue_corrected (hg : stableRange g n) (hne : (F.obj b).val.curve.nodes.Nonempty)
    (h : analyticSolution (outer D) (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (hc : discs D Q c V W φ ψ) (he : matched D Q c e ψ)
    (hl : linked D Q c e O X Y)
    (hN : IsOpen N) (hcN : c ∈ N)
    (hi : Smoothing.inverseData Q N D.δrPlus O X Y τ)
    (hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) N)
    (ho : ∀ j, raw Q (O j) (X j) (Y j) (τ j))
    (hm : marks D Q V W ψ) (hd : apart D Q N O)
    (hsurj : ∀ j, onto Q N D.δrPlus (O j) (X j) (Y j) (τ j)) :
    Nonempty (LocalClassification F Q b c e) := by
  let s := (D.δr + (outer D).δr) / 2
  have hr : 3/4 < (outer D).r := D.r_lo.trans_lt (r_lt D)
  have hrs : D.δr < s := by unfold s; linarith [show D.δr < (outer D).δr from d_lt D]
  have hs : s < (outer D).δr := by unfold s; linarith [show D.δr < (outer D).δr from d_lt D]
  have hs0 := D.hδr.trans hrs
  have hw := works_near (outer D) Q c e h hc he hl hN hcN hi hτ ho hr D.hδr hrs hs
  obtain ⟨L,hL,hLo,hcL⟩ := mem_nhds_iff.mp
    (Filter.Eventually.and (hc.1.mem_nhds hc.2.1) (Filter.Eventually.and (hN.mem_nhds hcN) hw))
  have hLV : L ⊆ V := fun _ ht => (hL ht).1
  have hLN : L ⊆ N := fun _ ht => (hL ht).2.1
  have hW : ∀ t ∈ L, works D Q c O ψ X Y τ a U A B D.δr s t := fun _ ht => (hL ht).2.2
  let P := fun j => patch Q c (O j) L s D.δr (X j) (Y j) (A j) (B j)
  let X' := fun j => change Q c (X j) (Y j) (A j) (B j)
  let Y' := fun j => change Q c (Y j) (X j) (B j) (A j)
  let τ' := fun j => newParameter Q c (τ j) (A j) (B j)
  have hG : ∀ j, good Q c D.δr s (A j) (B j) L := by
    intro j t ht
    have h₀ := (hW t ht).2.2.2.1
    exact ⟨h₀.1,h₀.2 j⟩
  have hE := fun j => central_match D Q c e hl hcL hrs hs j (h.2.2.1 j) (h.2.2.2.1 j)
  refine glue D Q c e (N := L) (O := P) (X := X') (Y := Y') (τ := τ') hg hne hc he hm
    hLo hcL hLV
    (fun j => rechart Q c hs0 hLo (hG j) (ho j))
    (fun j => newParameter_hol Q c hs0 hLo (hG j) ((hτ j).mono hLN))
    (fun j => rechart_onto Q c hs0 (hs.trans (outer D).hδr_lt) (hG j)
      (fun _ ht => hsurj j _ (hLN ht)))
    (fun _ _ hy => hy.1.2.1) (fun _ _ hy => hy.2) ?_
    (fun j x => (hE j x).1) (fun j x => (hE j x).2) (baseMap D Q c a)
    (fun i => smoothMap Q c (U i)) (base_centre D Q c h.1.2)
    (fun t ht => (hW t ht).1) (fun j t ht => (hW t ht).2.2.1 j)
    (fun i t ht => (hW t ht).2.1 i) ?_
    (fun i hmk t => h.2.2.2.2.1 i hmk (param Q c t))
    (fun i j t ht => (hW t ht).2.2.2.2.1 i j) ?_
  · exact fun j k hjk t ht y hy hpy z hz hpz =>
      hd j k hjk t (hLN ht) y hy.1.1 hpy z hz.1.1 hpz
  · intro i z hz
    change U i (z,param Q c c) = z
    rw [param_zero]
    exact (h.2.1 i z (ball_subset_ball hr.le hz)).2
  intro j i y hy hz ht hp
  have hψ := ((hc.2.2 i).2.2.2.2.2 y hy).2
  have hu := (hW _ ht).2.2.2.2.2 i j (φ i y) (ball_subset_closedBall hz)
  rw [hψ] at hu
  exact hu hp.1.1 hp.1.2.2.1 hp.1.2.2.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink

import ImplicitAtlas.Specs.Full.GW.SmoothOrientIndexFrame

noncomputable section
open scoped Topology
open Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
set_option maxHeartbeats 1200000

section AnchorContract
variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Enriched anchor witness at a smooth point `z` for a Fredholm model `a`,
recording the `k`-th order `L²` vertical model, its regular chart, canonical
complex part `C`, and the complex/real exact-sequence data needed for same-point
basis alignment (Pardon B.13). -/
structure AnchorData
    (k : ℕ) (coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α)
    (H0 H1 : Type) [AddCommGroup H0] [Module ℂ H0] [AddCommGroup H1] [Module ℂ H1]
    (z : ↥(locus J β α)) (a : ModelAt m (Module.finrank ℝ (Coeff α))) where
  r : StableThickened J β α
  hclass : r.classOf = z.val
  hnodes : r.val.domain.curve.nodes = ∅
  N : Vertical.Model r.val k 2
  b : Vertical.Chart N
  hreg : b.regular
  P : (Base g n × N.U × N.E × N.E) ≃L[ℝ] a.W
  R : N.Y ≃L[ℝ] a.Y
  hD : ∀ u v e t, a.M.D (P (u, v, e, t)) = R (fderiv ℝ b.F b.center (v, e))
  hC : ∀ w, (2 : ℝ) • a.M.C w = a.M.D w - a.K.J (a.M.D (a.J.J w))
  hJ : ∀ u v e t, ∃ v' : N.U,
    a.J.J (P (u, v, e, t)) = P (Complex.I • u, v', -t, e) ∧
    ∀ c, N.ξ v' c = J.ac.endo (r.val.u c) (N.ξ v c)
  hK : ∀ y x w,
    N.η (R.symm (a.K.J (R y))) x w =
      J.ac.endo (r.val.u (r.val.domain.curve.ν x)) (N.η y x w)
  hFrame00 : ∀ t : Par (Module.finrank ℝ (Coeff α)),
    (a.M.frame (0, 0, t)).val = P (0, 0, 0, N.coeff.symm (coeffBasis t))
  hFrameExtra : ∀ q : Q m (Module.finrank ℝ (Coeff α)),
    (P.symm (a.M.frame q).val).2.2.2 = N.coeff.symm (coeffBasis q.2.2)
  ι : H0 →ₗ[ℂ] Marks
  hι : Function.Injective ι
  ψ : Marks →ₗ[ℂ] Base g n
  h_exM : LinearMap.ker ψ = LinearMap.range ι
  q_map : Base g n →ₗ[ℂ] H1
  hq : Function.Surjective q_map
  h_exB : LinearMap.ker q_map = LinearMap.range ψ
  π : LinearMap.ker (fderiv ℝ b.F b.center).toLinearMap →ₗ[ℝ] Par m
  θ : LinearMap.ker (fderiv ℝ b.F b.center).toLinearMap →ₗ[ℝ] Marks
  r_base : Par m →ₗ[ℝ] Base g n
  h_rel : ∀ w, r_base (π w) + ψ (θ w) = 0
  hFrameBase : ∀ (x : Par m) (p : Marks) (t : Par (Module.finrank ℝ (Coeff α))),
    (P.symm (a.M.frame (x, p, t)).val).1 = r_base x + ψ p
  hFrameKer : ∀ w : LinearMap.ker (fderiv ℝ b.F b.center).toLinearMap,
    (a.M.frame (π w, θ w, 0)).val = P (0, w.1.1, w.1.2, 0)

theorem AnchorData.toAnchored
    {k : ℕ} {coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α}
    {H0 H1 : Type} [AddCommGroup H0] [Module ℂ H0] [AddCommGroup H1] [Module ℂ H1]
    {z : ↥(locus J β α)} {a : ModelAt m (Module.finrank ℝ (Coeff α))}
    (D : AnchorData k coeffBasis H0 H1 z a) : Anchored z a :=
  ⟨D.r, D.hclass, D.hnodes, k, 2, D.N, D.b, D.hreg, D.P, D.R,
    coeffBasis.trans D.N.coeff.symm, D.hD, D.hJ, D.hK, D.hFrame00⟩

/-- Compatibility between two `AnchorData` realisations over the same point `z`
related by transition derivative `L`. -/
def CompatibleAt
    {k : ℕ} {coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α}
    {H0 H1 : Type} [AddCommGroup H0] [Module ℂ H0] [AddCommGroup H1] [Module ℂ H1]
    {z : ↥(locus J β α)} {a₁ a₂ : ModelAt m (Module.finrank ℝ (Coeff α))}
    (D₂ : AnchorData k coeffBasis H0 H1 z a₂)
    (D₁ : AnchorData k coeffBasis H0 H1 z a₁)
    (L : Par m ≃ₗ[ℝ] Par m) : Prop :=
  ∃ iso : ThickenedMap.Iso D₂.r.val D₁.r.val,
    (∀ x : Par m, D₂.q_map (D₂.r_base (L x)) = D₁.q_map (D₁.r_base x)) ∧
    ∀ (w₂ : LinearMap.ker (fderiv ℝ D₂.b.F D₂.b.center).toLinearMap)
      (w₁ : LinearMap.ker (fderiv ℝ D₁.b.F D₁.b.center).toLinearMap),
      (∀ c, D₁.N.ξ w₁.1.1 (iso.hom.hom c) = D₂.N.ξ w₂.1.1 c) →
      D₁.N.coeff w₁.1.2 = D₂.N.coeff w₂.1.2 →
      D₂.π w₂ = L (D₁.π w₁) ∧
        (D₁.π w₁ = 0 → ∃ h : H0, D₂.θ w₂ = D₂.ι h ∧ D₁.θ w₁ = D₁.ι h)

end AnchorContract

section Stages
variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]

/-- Enriched version of `LocalModels` equipping every local family point and
reference anchor with compatible `AnchorData`. -/
def LocalModelsAnchored (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J)
    [TopologicalSpace ↥(locus J β α)] (m : ℕ) : Prop :=
  let d := Module.finrank ℝ (Coeff α)
  ∃ (k : ℕ) (coeffBasis : Par d ≃ₗ[ℝ] Coeff α)
    (r : ∀ z : ↥(locus J β α), Seen z m → ChartOf J β α m)
    (a : ∀ z : ↥(locus J β α), Seen z m → ModelAt m d),
    (∀ z h, SmoothAt (r z h) z ∧ Anchored z (a z h)) ∧
    ∀ e : ChartOf J β α m, ∀ x, SmoothAt e x →
      ∃ (U : Set ↥(locus J β α)), U ∈ 𝓝 x ∧ IsPathConnected U ∧
      ∃ (E H : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
        (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H) (_ : CompleteSpace H)
        (I : ContinuousComplexStruct E) (K : ContinuousComplexStruct H)
        (f : ↥(locus J β α) → Fibre m d E H I K),
        ContinuousOn (fun z => (f z).D) U ∧ ContinuousOn (fun z => (f z).C) U ∧
        (∀ q, ContinuousOn (fun z => ((f z).frame q).val) U) ∧
        ∀ z ∈ U,
          ∃ (H0 H1 : Type) (_ : AddCommGroup H0) (_ : Module ℂ H0)
            (_ : AddCommGroup H1) (_ : Module ℂ H1)
            (D₁ : AnchorData (m := m) k coeffBasis H0 H1 z (ModelAt.mk E H I K (f z))),
            ∀ hz : SmoothAt e z, ∀ L, Between e (r z ⟨e, hz⟩) z L →
              ∃ D₂ : AnchorData (m := m) k coeffBasis H0 H1 z (a z ⟨e, hz⟩),
                CompatibleAt D₂ D₁ L

end Stages

/-- Stage 1: Construct local continuous Fredholm models and reference anchors
carrying compatible `AnchorData`. -/
def LocalStage : Prop := Statement (fun data β D =>
  AtRegular data β D (fun A m τR => letI := τR
    (∀ (e f : ChartOf _ β (FinFam data A) m) z, SmoothAt e z → SmoothAt f z →
      TransitionPoint e f z) → LocalModelsAnchored _ β (FinFam data A) m))

/-- Stage 2: Same-point alignment of any two compatible `AnchorData` models. -/
def AlignStage : Prop :=
  ∀ {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    (_ : ChartObligations J β α)
    (k : ℕ) (coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α)
    {H0 H1 : Type} [AddCommGroup H0] [Module ℂ H0] [AddCommGroup H1] [Module ℂ H1]
    (z : ↥(locus J β α))
    (a₁ a₂ : ModelAt m (Module.finrank ℝ (Coeff α)))
    (D₂ : AnchorData (m := m) k coeffBasis H0 H1 z a₂)
    (D₁ : AnchorData (m := m) k coeffBasis H0 H1 z a₁)
    (L : Par m ≃ₗ[ℝ] Par m),
    CompatibleAt D₂ D₁ L →
    Aligned (a₂.change L) a₁

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages

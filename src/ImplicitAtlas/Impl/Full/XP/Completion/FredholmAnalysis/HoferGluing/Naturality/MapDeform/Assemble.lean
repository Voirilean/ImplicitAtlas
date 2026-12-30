import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Renorm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Endpoint

/-! # Sufficient quantitative estimates for the genuine geometric kernel family -/

noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ m₁' : FloerModelledDatum T p q k δ} {m₂ m₂' : FloerModelledDatum T q r k δ}
  {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
  {S₀ : FloerStabilization d₀} {S₁ : FloerStabilization d₁}
  {t₁ : FloerTransport m₁ m₁'} {t₂ : FloerTransport m₂ m₂'}
  {t₃ : FloerTransport d₀.glued d₁.glued}
  {n₁ n₂ : ℕ} {B₁ : Leg t₁ n₁} {B₂ : Leg t₂ n₂} {B₃ : Leg t₃ (n₁ + n₂)}

theorem assemble
    (H : Ends S₀ S₁ B₁ B₂ B₃)
    {κ₀ : Broken S₀ ≃ₗ[ℝ] stabilizedKernel d₀.glued.op S₀.L₃}
    {κ₁ : Broken S₁ ≃ₗ[ℝ] stabilizedKernel d₁.glued.op S₁.L₃}
    (hκ₀ : S₀.Glued κ₀) (hκ₁ : S₁.Glued κ₁)
    (hl₀ : d₀.L2Sub = ⊤) (hl₁ : d₁.L2Sub = ⊤)
    (I : AuxInnerProduct (n₁ + n₂))
    (hi₀ : ∀ a b, I.inner (auxCast (congrArg₂ (· + ·) H.a H.b) a)
      (auxCast (congrArg₂ (· + ·) H.a H.b) b) = S₀.innerF a b)
    (hi₁ : ∀ a b, I.inner (auxCast (congrArg₂ (· + ·) H.c H.d) a)
      (auxCast (congrArg₂ (· + ·) H.c H.d) b) = S₁.innerF a b)
    (g : (B₁.K × B₂.K) →ₗ[ℝ] Aux (n₁ + n₂) × t₃.W)
    (h₀ : EndpointBounds hl₀ I (congrArg₂ (· + ·) H.a H.b) t₃.entry H.source g (B₃.A 0) B₃.Q)
    (h₁ : EndpointBounds hl₁ I (congrArg₂ (· + ·) H.c H.d) t₃.entry' H.target g (B₃.A 1) B₃.Q) :
    Nonempty (FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃) := by
  letI : FiniteDimensional ℝ B₁.K := B₁.finite
  letI : FiniteDimensional ℝ B₂.K := B₂.finite
  obtain ⟨G, hc, he⟩ := interpolate_in_frame B₃.continuous_A B₃.can g (H.first κ₀) (H.last κ₁)
    (endpoint_compare hl₀ I _ hi₀ t₃.entry κ₀ hκ₀ H.source g (B₃.can 0)
      (B₃.start _ S₀.L₃ H.L₃₀) (fun _ => rfl) h₀)
    (endpoint_compare hl₁ I _ hi₁ t₃.entry' κ₁ hκ₁ H.target g (B₃.can 1)
      (B₃.stop _ S₁.L₃ H.L₃₁) (fun _ => rfl) h₁)
  exact build_family H κ₀ κ₁ G hc he

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end

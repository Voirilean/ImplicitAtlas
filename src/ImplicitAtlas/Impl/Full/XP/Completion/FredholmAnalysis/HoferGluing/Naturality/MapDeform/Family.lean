import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Leg

/-! # Construction of a gluing family from a moving frame in fixed coordinates -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

def prodLE {A B C D : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
    (e : A ≃ₗ[ℝ] B) (f : C ≃ₗ[ℝ] D) : (A × C) ≃ₗ[ℝ] B × D where
  toFun z := (e z.1, f z.2)
  invFun z := (e.symm z.1, f.symm z.2)
  left_inv _ := Prod.ext (e.symm_apply_apply _) (f.symm_apply_apply _)
  right_inv _ := Prod.ext (e.apply_symm_apply _) (f.apply_symm_apply _)
  map_add' x y := Prod.ext (map_add e x.1 y.1) (map_add f x.2 y.2)
  map_smul' a x := Prod.ext (map_smul e a x.1) (map_smul f a x.2)

private theorem bij_congr {A B : Type} {f g : A → B} (hf : Function.Bijective f)
    (h : ∀ x, f x = g x) : Function.Bijective g := by
  rwa [← funext h]

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ m₁' : FloerModelledDatum T p q k δ} {m₂ m₂' : FloerModelledDatum T q r k δ}
  {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
  {S₀ : FloerStabilization d₀} {S₁ : FloerStabilization d₁}
  {t₁ : FloerTransport m₁ m₁'} {t₂ : FloerTransport m₂ m₂'}
  {t₃ : FloerTransport d₀.glued d₁.glued}
  {n₁ n₂ : ℕ} (B₁ : Leg t₁ n₁) (B₂ : Leg t₂ n₂) (B₃ : Leg t₃ (n₁ + n₂))

/-- The endpoint equalities for the three auxiliary maps. -/
structure Ends
    (S₀ : FloerStabilization d₀) (S₁ : FloerStabilization d₁)
    (B₁ : Leg t₁ n₁) (B₂ : Leg t₂ n₂) (B₃ : Leg t₃ (n₁ + n₂)) : Prop where
  a : S₀.n₁ = n₁
  b : S₀.n₂ = n₂
  c : S₁.n₁ = n₁
  d : S₁.n₂ = n₂
  L₁₀ : ∀ x, B₁.L (auxCast a x) = t₁.exit (S₀.L₁ x)
  L₂₀ : ∀ x, B₂.L (auxCast b x) = t₂.exit (S₀.L₂ x)
  L₃₀ : ∀ x, B₃.L (auxCast (congrArg₂ (· + ·) a b) x) = t₃.exit (S₀.L₃ x)
  L₁₁ : ∀ x, B₁.L (auxCast c x) = t₁.exit' (S₁.L₁ x)
  L₂₁ : ∀ x, B₂.L (auxCast d x) = t₂.exit' (S₁.L₂ x)
  L₃₁ : ∀ x, B₃.L (auxCast (congrArg₂ (· + ·) c d) x) = t₃.exit' (S₁.L₃ x)

variable {B₁ B₂ B₃}
  (H : Ends S₀ S₁ B₁ B₂ B₃)
  (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
    stabilizedKernel d₀.glued.op S₀.L₃)
  (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
    stabilizedKernel d₁.glued.op S₁.L₃)

def Ends.source (H : Ends S₀ S₁ B₁ B₂ B₃) :
    (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ] B₁.K × B₂.K :=
  prodLE ((B₁.start H.a S₀.L₁ H.L₁₀).trans (B₁.move 0).symm)
    ((B₂.start H.b S₀.L₂ H.L₂₀).trans (B₂.move 0).symm)

def Ends.target (H : Ends S₀ S₁ B₁ B₂ B₃) :
    (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ] B₁.K × B₂.K :=
  prodLE ((B₁.stop H.c S₁.L₁ H.L₁₁).trans (B₁.move 1).symm)
    ((B₂.stop H.d S₁.L₂ H.L₂₁).trans (B₂.move 1).symm)

def Ends.first (H : Ends S₀ S₁ B₁ B₂ B₃) (κ₀ : (stabilizedKernel m₁.op S₀.L₁ ×
    stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ] stabilizedKernel d₀.glued.op S₀.L₃) :
    (B₁.K × B₂.K) ≃ₗ[ℝ] operatorKernel (B₃.A 0) :=
  H.source.symm.trans (κ₀.trans (B₃.start (congrArg₂ (· + ·) H.a H.b) S₀.L₃ H.L₃₀))

def Ends.last (H : Ends S₀ S₁ B₁ B₂ B₃) (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ ×
    stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ] stabilizedKernel d₁.glued.op S₁.L₃) :
    (B₁.K × B₂.K) ≃ₗ[ℝ] operatorKernel (B₃.A 1) :=
  H.target.symm.trans (κ₁.trans (B₃.stop (congrArg₂ (· + ·) H.c H.d) S₁.L₃ H.L₃₁))

include H in
theorem build_family
    (G : unitInterval → B₁.K × B₂.K →L[ℝ] Aux (n₁ + n₂) × t₃.W)
    (hG : Continuous G)
    (he : ∀ s, ∃ e : (B₁.K × B₂.K) ≃ₗ[ℝ] operatorKernel (B₃.A s),
      (∀ x, G s x = (e x).1) ∧ (∀ x, G 0 x = (H.first κ₀ x).1) ∧
      (∀ x, G 1 x = (H.last κ₁ x).1)) :
    Nonempty (FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃) := by
  let R := B₁.decode.prodMap B₂.decode
  have hmem (s : unitInterval) (z₁ : operatorKernel (B₁.A s)) (z₂ : operatorKernel (B₂.A s)) :
      G s (R (z₁.1, z₂.1)) ∈ LinearMap.ker (B₃.A s).toLinearMap := by
    obtain ⟨e, he', _, _⟩ := he s
    rw [he']
    exact (e _).2
  obtain ⟨_, _, hzero, hone⟩ := he 0
  haveI : T2Space (Aux n₁) := metricT2 _
  haveI : T2Space (Aux n₂) := metricT2 _
  haveI : T2Space (Aux (n₁ + n₂)) := metricT2 _
  refine ⟨{
    n₁ := n₁, n₂ := n₂, hn₁₀ := H.a, hn₂₀ := H.b, hn₁₁ := H.c, hn₂₁ := H.d
    L₁ := fun _ => B₁.L.toContinuousLinearMap
    L₂ := fun _ => B₂.L.toContinuousLinearMap
    L₃ := fun _ => B₃.L.toContinuousLinearMap
    continuous_L₁ := continuous_const
    continuous_L₂ := continuous_const
    continuous_L₃ := continuous_const
    surj₁ := fun s => (B₁.can s).split.onto
    surj₂ := fun s => (B₂.can s).split.onto
    surj₃ := fun s => (B₃.can s).split.onto
    L₁_zero := H.L₁₀, L₂_zero := H.L₂₀, L₃_zero := H.L₃₀
    L₁_one := H.L₁₁, L₂_one := H.L₂₁, L₃_one := H.L₃₁
    G := fun s => (G s).comp R
    continuous_G := hG.clm_comp continuous_const
    G_maps := hmem
    G_bijective := ?_
    G_zero := ?_
    G_one := ?_ }⟩
  · intro s
    obtain ⟨e, hs, _, _⟩ := he s
    let f := (prodLE (B₁.move s).symm (B₂.move s).symm).trans e
    refine bij_congr f.bijective (fun z => Subtype.ext ?_)
    exact (hs (R (z.1.1, z.2.1))).symm
  · intro x y
    change G 0 (H.source (x, y)) = _
    rw [hzero]
    exact congrArg (fun z => (B₃.start (congrArg₂ (· + ·) H.a H.b) S₀.L₃ H.L₃₀ (κ₀ z)).1)
      (H.source.symm_apply_apply (x, y))
  · intro x y
    change G 1 (H.target (x, y)) = _
    rw [hone]
    exact congrArg (fun z => (B₃.stop (congrArg₂ (· + ·) H.c H.d) S₁.L₃ H.L₃₁ (κ₁ z)).1)
      (H.target.symm_apply_apply (x, y))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end

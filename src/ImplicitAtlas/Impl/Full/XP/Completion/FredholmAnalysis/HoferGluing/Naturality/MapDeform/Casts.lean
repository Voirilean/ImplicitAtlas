import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Branch
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}
-- Cast formulas as in Naturality.ModelChange.
theorem auxCast_rfl_apply {n : ℕ} (a : Aux n) : auxCast rfl a = a := by
  funext i
  rfl

theorem auxCast_trans_apply {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (a : Aux n₁) :
    auxCast h₂ (auxCast h₁ a) = auxCast (h₁.trans h₂) a := by
  subst h₁
  subst h₂
  funext i
  rfl

theorem auxCast_apply_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {n n' : ℕ} (hn : n = n') {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y}
    (hL : HEq L L') (a : Aux n) : L' (auxCast hn a) = L a := by
  subst hn
  cases hL
  rw [auxCast_rfl_apply]

theorem auxCast_inner_eq
    {n n' : ℕ} (hn : n = n')
    {I₁ : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ} {I₂ : Aux n' →ₗ[ℝ] Aux n' →ₗ[ℝ] ℝ}
    (hI : HEq I₁ I₂) (a b : Aux n) :
    I₂ (auxCast hn a) (auxCast hn b) = I₁ a b := by
  subst hn
  cases hI
  rw [auxCast_rfl_apply, auxCast_rfl_apply]

theorem auxCast_addCases
    {n₁ n₁' n₂ n₂' : ℕ} (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂')
    (e₁ : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (he₁ : ∀ a₁ a₂ i, e₁.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (e₂ : (Aux n₁' × Aux n₂') ≃ₗ[ℝ] Aux (n₁' + n₂'))
    (he₂ : ∀ a₁ a₂ i, e₂.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (a₁ : Aux n₁) (a₂ : Aux n₂) :
    auxCast (congrArg₂ (· + ·) hn₁ hn₂) (e₁ (a₁, a₂)) =
      e₂ (auxCast hn₁ a₁, auxCast hn₂ a₂) := by
  subst hn₁
  subst hn₂
  rw [auxCast_rfl_apply, auxCast_rfl_apply, auxCast_rfl_apply]
  funext i
  exact (he₁ a₁ a₂ i).trans (he₂ a₁ a₂ i).symm

theorem auxCast_norm {m n : ℕ} (h : m = n) (x : Aux m) : ‖auxCast h x‖ = ‖x‖ := by
  subst h
  rw [auxCast_rfl_apply]

def castJoin {m n i j : ℕ} (h : m = i) (g : n = j)
    (e : (Aux m × Aux n) ≃ₗ[ℝ] Aux (m + n)) :
    (Aux i × Aux j) ≃ₗ[ℝ] Aux (i + j) :=
  (prodLE (auxCast h).symm (auxCast g).symm).trans (e.trans (auxCast (congrArg₂ (· + ·) h g)))

theorem castJoin_apply {m n i j : ℕ} (h : m = i) (g : n = j)
    (e : (Aux m × Aux n) ≃ₗ[ℝ] Aux (m + n))
    (he : ∀ a b l, e.toLinearMap (a,b) l = Fin.addCases a b l) :
    ∀ a b l, (castJoin h g e).toLinearMap (a,b) l = Fin.addCases a b l := by
  subst h; subst g
  exact he

variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {S : FloerStabilization d}
  {C : FloerCompactStabilization m₁} {D : FloerCompactStabilization m₂}
  {I : AuxInnerProduct (C.n+D.n)}

def coordL (h : S.Matches C D I) : Aux (C.n+D.n) →ₗ[ℝ] d.glued.Y :=
  S.L₃.comp (auxCast (congrArg₂ (· + ·) h.1 h.2.1)).symm.toLinearMap

theorem coordL_apply (h : S.Matches C D I) (x : Aux (S.n₁ + S.n₂)) :
    coordL h (auxCast (congrArg₂ (· + ·) h.1 h.2.1) x) = S.L₃ x :=
  congrArg S.L₃ (LinearEquiv.symm_apply_apply _ x)

theorem coordL_glued (h : S.Matches C D I)
    (E : (Aux C.n × Aux D.n) ≃ₗ[ℝ] Aux (C.n+D.n))
    (hE : ∀ a b l, E.toLinearMap (a,b) l = Fin.addCases a b l) :
    IsGluedStab d C D (coordL h) E := by
  refine ⟨fun a => S.away₃ _, hE, ?_⟩
  intro a b η₁ η₂ h₁ h₂
  obtain ⟨x,rfl⟩ := (auxCast h.1).surjective a
  obtain ⟨y,rfl⟩ := (auxCast h.2.1).surjective b
  rw [auxCast_apply_eq h.1 h.2.2.1] at h₁
  rw [auxCast_apply_eq h.2.1 h.2.2.2.1] at h₂
  simp only [LinearEquiv.coe_coe]
  rw [← auxCast_addCases h.1 h.2.1 S.e S.e_apply E hE,coordL_apply]
  exact S.Λ_glued x y η₁ η₂ h₁ h₂

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end

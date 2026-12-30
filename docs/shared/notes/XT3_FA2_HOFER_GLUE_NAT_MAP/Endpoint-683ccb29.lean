import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Family
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit

/-! # Comparing the two actual endpoint gluing maps in split coordinates -/

noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

private def pullB {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] W) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun x := (B (f x)).comp f
  map_add' x y := LinearMap.ext fun z => by
    change B (f (x + y)) (f z) = B (f x) (f z) + B (f y) (f z)
    rw [map_add, map_add, LinearMap.add_apply]
  map_smul' a x := LinearMap.ext fun z => by
    change B (f (a • x)) (f z) = a • B (f x) (f z)
    rw [map_smul, map_smul, LinearMap.smul_apply]

section
variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {S : FloerStabilization d}
  {W Y K : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {n : ℕ}

/-- Orthogonal metric on path coordinates, pulled back from the actual diagram. -/
def endpointB (d : FloerGluingDiagram m₁ m₂) (hd : d.L2Sub = ⊤)
    (I : AuxInnerProduct n) (e : d.glued.W ≃L[ℝ] W) :
    (Aux n × W) →ₗ[ℝ] (Aux n × W) →ₗ[ℝ] ℝ :=
  let f := e.symm.toLinearMap.comp (LinearMap.snd ℝ (Aux n) W)
  pullB I.inner (LinearMap.fst ℝ (Aux n) W) +
    pullB d.inner (f.codRestrict d.L2Sub (fun _ => hd.symm ▸ Submodule.mem_top))

theorem endpointB_apply (hd : d.L2Sub = ⊤)
    (I : AuxInnerProduct n) (e : d.glued.W ≃L[ℝ] W) (v w : Aux n × W) :
    endpointB d hd I e v w = I.inner v.1 w.1 +
      d.inner ⟨e.symm v.2, hd.symm ▸ Submodule.mem_top⟩ ⟨e.symm w.2, hd.symm ▸ Submodule.mem_top⟩ := rfl

def send (hn : S.n₁ + S.n₂ = n) (e : d.glued.W ≃L[ℝ] W) :
    (Aux (S.n₁ + S.n₂) × d.glued.W) ≃ₗ[ℝ] Aux n × W :=
  prodLE (auxCast hn) e.toLinearEquiv

abbrev Broken (S : FloerStabilization d) :=
  stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂

def movingPre (hn : S.n₁ + S.n₂ = n) (e : d.glued.W ≃L[ℝ] W)
    (j : Broken S ≃ₗ[ℝ] K) (x : K) : Aux n × W :=
  send (S := S) hn e (d.preglueKernel S.e S.L₁ S.L₂ (j.symm x))

theorem physical_orthogonality (hd : d.L2Sub = ⊤)
    (I : AuxInnerProduct n) (hn : S.n₁ + S.n₂ = n)
    (hI : ∀ a b, I.inner (auxCast hn a) (auxCast hn b) = S.innerF a b)
    (e : d.glued.W ≃L[ℝ] W)
    (κ : Broken S ≃ₗ[ℝ] stabilizedKernel d.glued.op S.L₃) (hκ : S.Glued κ)
    (x : Broken S) (w : stabilizedKernel d.glued.op S.L₃) :
    endpointB d hd I e
      (send (S := S) hn e (d.preglueKernel S.e S.L₁ S.L₂ x) - send (S := S) hn e (κ x).1)
      (send (S := S) hn e w.1) = 0 := by
  rw [← map_sub, endpointB_apply]
  let v := d.preglueKernel S.e S.L₁ S.L₂ x - (κ x).1
  change I.inner (auxCast hn v.1) (auxCast hn w.1.1) +
    d.inner ⟨e.symm (e v.2), _⟩ ⟨e.symm (e w.1.2), _⟩ = 0
  let inc : d.glued.W → d.L2Sub := fun a => ⟨a, hd.symm ▸ Submodule.mem_top⟩
  change I.inner (auxCast hn v.1) (auxCast hn w.1.1) +
    d.inner (inc (e.symm (e v.2))) (inc (e.symm (e w.1.2))) = 0
  rw [hI, e.symm_apply_apply, e.symm_apply_apply]
  dsimp only [v]
  rw [hκ x]
  exact S.proj_ortho x w

/-- Numerical hypotheses in the physical endpoint metric, involving only
the reference pregluing, the unprojected moving pregluing, and the
augmented operator. -/
def EndpointBounds (hd : d.L2Sub = ⊤) (I : AuxInnerProduct n)
    (hn : S.n₁ + S.n₂ = n) (e : d.glued.W ≃L[ℝ] W)
    (j : Broken S ≃ₗ[ℝ] K) (g : K →ₗ[ℝ] Aux n × W)
    (A : Aux n × W →L[ℝ] Y) (Q : Y →L[ℝ] Aux n × W) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ‖A.comp Q - ContinuousLinearMap.id ℝ Y‖ ≤ 1 / 2 ∧
    (∀ v : Aux n × W, gluedL2NormSq d hd I (v.1, e.symm v.2) ≤ (C * ‖v‖)^2) ∧
    (∀ x, (c * ‖x‖)^2 ≤ gluedL2NormSq d hd I ((g x).1, e.symm (g x).2)) ∧
    (∀ x, C * ‖g x - movingPre hn e j x‖ ≤ c / 16 * ‖x‖) ∧
    (∀ x, C * (2 * ‖Q‖ * ‖A (g x)‖) ≤ c / 16 * ‖x‖)

theorem endpoint_compare [FiniteDimensional ℝ K]
    (hd : d.L2Sub = ⊤) (I : AuxInnerProduct n) (hn : S.n₁ + S.n₂ = n)
    (hI : ∀ a b, I.inner (auxCast hn a) (auxCast hn b) = S.innerF a b)
    (e : d.glued.W ≃L[ℝ] W)
    (κ : Broken S ≃ₗ[ℝ] stabilizedKernel d.glued.op S.L₃) (hκ : S.Glued κ)
    (j : Broken S ≃ₗ[ℝ] K) (g : K →ₗ[ℝ] Aux n × W)
    {A : Aux n × W →L[ℝ] Y} {Q : Y →L[ℝ] Aux n × W} (ha : CanCorrect A Q)
    (ψ : stabilizedKernel d.glued.op S.L₃ ≃ₗ[ℝ] operatorKernel A)
    (hψ : ∀ z, (ψ z).1 = send (S := S) hn e z.1)
    (hb : EndpointBounds hd I hn e j g A Q) :
    ∃ R : K →L[ℝ] K, (∀ x, ‖R x - x‖ ≤ 1 / 2 * ‖x‖) ∧
      (∀ x, proj A Q (g (R x)) = (ψ (κ (j.symm x))).1) ∧
      Function.Bijective (fun x : K => (⟨proj A Q (g x), proj_mem ha _⟩ : operatorKernel A)) := by
  obtain ⟨c, C, hc, hC, hs, hu, hl, hp, he⟩ := hb
  let B := endpointB d hd I e
  have hupper (v : Aux n × W) : Real.sqrt (B v v) ≤ C * ‖v‖ :=
    (Real.sqrt_le_sqrt (hu v)).trans_eq (Real.sqrt_sq (by positivity))
  refine endpoint_frame ha g (movingPre hn e j) (j.symm.trans (κ.trans ψ)) B
    (fun v w => ?_) (fun v => ?_) (fun x w => ?_) hc (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · exact congrArg₂ (· + ·) (I.symm _ _) (d.inner_symm _ _)
  · exact add_nonneg (I.nonneg _) (d.inner_nonneg _)
  · obtain ⟨z, rfl⟩ := ψ.surjective w
    change B (movingPre hn e j x - (ψ (κ (j.symm x))).1) (ψ z).1 = 0
    rw [hψ, hψ]
    exact physical_orthogonality hd I hn hI e κ hκ (j.symm x) z
  · exact (Real.sqrt_sq (mul_nonneg hc.le (norm_nonneg x))).symm.trans_le
      (Real.sqrt_le_sqrt (hl x))
  · exact (hupper _).trans (hp x)
  · exact (hupper _).trans ((mul_le_mul_of_nonneg_left (proj_error ha hs _) hC).trans (he x))

end
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end

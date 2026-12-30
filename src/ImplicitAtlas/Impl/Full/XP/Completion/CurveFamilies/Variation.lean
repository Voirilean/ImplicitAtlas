import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LabelDescent

/-! It suffices to classify one ordinary ordered family in some
holomorphic chart. No choice of central isomorphism, target chart,
or permutation is needed in the geometric input. -/
noncomputable section
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
variable {g n ℓ r : ℕ} {P : CurvePatch g (n+ℓ)} {Q R : CurvePatch g (n+r)}
local notation "Y" => PatchLabels P r
local instance : TopologicalSpace Y := labelTop P r
local notation "L" => LabelLift (n := n) (ℓ := ℓ) (r := r) P Q

def shifted (σ : Equiv.Perm (Fin r)) (y : Y) : Y := ⟨y.1, y.2 ∘ σ⟩

theorem shift_cont (σ : Equiv.Perm (Fin r)) :
    Continuous (shifted (P := P) σ) := by
  have h : Continuous (fun y : Y => (y.1, fun i => (P.realise y.1 (y.2 i)).val)) :=
    continuous_induced_dom
  apply continuous_induced_rng.mpr
  exact h.fst.prod_mk (continuous_pi (fun i => (continuous_apply (σ i)).comp h.snd))

def valid (y : Y) := legalMarks (P.obj y.1).val.curve.ν
    (newLabels (n := n) (ℓ := ℓ) (P.obj y.1).val y.2)

def marked (y : Y) (h : valid y) := remarkCurve (n := n) (ℓ := ℓ) (P.obj y.1).val y.2 h

theorem label_shift (σ : Equiv.Perm (Fin r)) (y : Y) :
    newLabels (n := n) (ℓ := ℓ) (P.obj y.1).val (shifted σ y).2 =
      newLabels (n := n) (ℓ := ℓ) (P.obj y.1).val y.2 ∘ auxIndex n σ⁻¹ := by
  funext i
  obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  simp only [newLabels, Function.comp_apply, Equiv.symm_apply_apply, auxIndex_apply]
  cases k <;> rfl

theorem shift_valid (σ : Equiv.Perm (Fin r)) {y : Y} (h : valid y) : valid (shifted σ y) := by
  change legalMarks (P.obj y.1).val.curve.ν
    (newLabels (n := n) (ℓ := ℓ) (P.obj y.1).val (shifted σ y).2)
  rw [label_shift]
  exact (reindex (marked y h) σ⁻¹).legal

theorem shift_twice (σ : Equiv.Perm (Fin r)) (y : Y) :
    shifted σ⁻¹ (shifted σ y) = y := by
  rcases y with ⟨b,u⟩
  simp [shifted, Function.comp_assoc]
  funext i
  exact congrArg u (σ.apply_symm_apply i)

theorem undo_valid (σ : Equiv.Perm (Fin r)) (y : Y) (h : valid (shifted σ y)) :
    valid y := by
  have hv := shift_valid σ⁻¹ h
  rwa [shift_twice] at hv

def undo_iso (σ : Equiv.Perm (Fin r)) {y : Y} {h : valid (shifted σ y)}
    {B : MarkedCurve g (n+r)} (i : MarkedCurve.Iso (marked (shifted σ y) h) B) :
    MarkedCurve.Iso (marked y (undo_valid σ y h)) (reindex B σ) where
  lift := i.lift
  hom := i.hom
  hom_ν := i.hom_ν
  hom_mark := by
    intro k
    have hw := i.hom_mark (auxIndex n σ k)
    change i.hom (newLabels (n := n) (ℓ := ℓ) (P.obj y.1).val
      (shifted σ y).2 (auxIndex n σ k)) = _ at hw
    rw [label_shift, Function.comp_apply] at hw
    have he : auxIndex n σ⁻¹ (auxIndex n σ k) = k := by
      obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective k
      rw [auxIndex_apply,auxIndex_apply]
      cases a with
      | inl => rfl
      | inr t => exact congrArg (Fin.natAdd n) (σ.apply_symm_apply t)
    rw [he] at hw
    exact hw

def variation (P : CurvePatch g (n+ℓ)) (r : ℕ) : Prop :=
  letI := labelTop P r
  ∀ (y : PatchLabels P r) (h : valid (n := n) (ℓ := ℓ) y),
    IsStable (markedRelation g (n+r)) (marked y h) →
    ∃ (R : CurvePatch g (n+r)), WT.HolomorphicPatch R ∧
      ∃ (U : Set (PatchLabels P r)) (c : PatchLabels P r → R.B)
        (f : PatchLabels P r × P.T → R.T), IsOpen U ∧ y ∈ U ∧ ContinuousOn c U ∧
        ContinuousOn f (domain U) ∧ ∀ z ∈ U, ∃ h : valid (n := n) (ℓ := ℓ) z,
          ∃ i : MarkedCurve.Iso (marked z h) (R.obj (c z)).val,
            ∀ x, f (z,(P.realise z.1 x).val) = (R.realise (c z) (i.hom x)).val
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

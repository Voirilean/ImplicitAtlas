import ImplicitAtlas.Specs.Full.GW.AtlasCoverage

/-!
# Transport of the incidence condition along isomorphisms of marked curves

The fibre identification `φ_α : C → C_α` of Pardon, *Implicit atlases and virtual
fundamental cycles* (arXiv:1309.2370v6), Definition 9.2.3, only depends on the isomorphism
class of the marked domain curve together with the map `u`.  This file records the two
transport lemmas needed for the footprint axioms of §9.2.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasLaws

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]

/-- The derivative at a point of a curve, computed on the chosen branch. -/
theorem curveDerivative_apply (A : MarkedCurve g n) (u : A.curve.C → X) (z : A.curve.C)
    (t : branchTangent A z) :
    HEq (curveDerivative (V := V) A u z t)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (branchAt A z) t) := by
  have aux : ∀ (x y : A.curve.C) (_ : x = y)
      (d : branchTangent A z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u x))
      (d' : branchTangent A z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u y)), HEq d' d → HEq (d' t) (d t) := by
    intro x y e d d' h
    subst e
    rw [eq_of_heq h]
  refine aux _ _ (branchAt_spec A z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (branchAt A z)).toLinearMap
    (curveDerivative (V := V) A u z) ?_
  unfold curveDerivative
  dsimp only
  exact HEq.rfl

/-- The same statement with both sides read in the model space `V`. -/
theorem curveDerivative_apply' (A : MarkedCurve g n) (u : A.curve.C → X) (z : A.curve.C)
    (t : branchTangent A z) :
    (curveDerivative (V := V) A u z t : V) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (branchAt A z) t :=
  eq_of_heq (curveDerivative_apply A u z t)

/-- The incidence condition is invariant under isomorphisms of the marked domain. -/
theorem meetsExactly_comp (D : IncidenceDivisor V X) {A B : MarkedCurve g n}
    (f : MarkedCurve.Iso A B) (uB : B.curve.C → X) (r : ℕ) (h : MeetsExactly D B uB r) :
    MeetsExactly D A (uB ∘ f.hom) r := by
  rw [meetsExactly_iff] at h ⊢
  obtain ⟨⟨hsm, hbd, htr⟩, ⟨e⟩⟩ := h
  refine ⟨⟨f.isSmooth_comp 𝓘(ℝ, V) hsm, ?_, ?_⟩,
    ⟨(f.hom.subtypeEquiv fun _ => Iff.rfl).trans e⟩⟩
  · rw [Set.preimage_comp, hbd, Set.preimage_empty]
  · intro z hz
    obtain ⟨hsp, hsur⟩ := htr (f.hom z) hz
    have hsp' : z ∉ specialPoints A := by
      rintro (hn | ⟨i, hi⟩)
      · exact hsp (Or.inl ((f.mem_nodes_iff z).2 hn))
      · exact hsp (Or.inr ⟨i, by rw [← hi, f.hom_mark]⟩)
    refine ⟨hsp', ?_⟩
    rw [normalDerivative_surjective_iff] at hsur ⊢
    have ha : branchAt B (f.hom z) = f.lift (branchAt A z) :=
      branchAt_unique B (f.hom z) hsp _ (by rw [← f.hom_ν, branchAt_spec])
    have hfun : (uB ∘ f.hom) ∘ A.curve.ν = (uB ∘ B.curve.ν) ∘ f.lift := by
      funext a
      exact congrArg uB (f.hom_ν a)
    have hlift : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.lift :=
      (contMDiff_real_of_complex f.lift.contMDiff).mdifferentiable (by simp)
    have hlift' : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.lift.symm :=
      (contMDiff_real_of_complex f.lift.symm.contMDiff).mdifferentiable (by simp)
    have hu : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (uB ∘ B.curve.ν) :=
      hsm.mdifferentiable (by simp)
    have key : LinearMap.range (curveDerivative (V := V) B uB (f.hom z)) ≤
        LinearMap.range (curveDerivative (V := V) A (uB ∘ f.hom) z) := by
      rintro v ⟨t, rfl⟩
      let a := branchAt A z
      let s : TangentSpace 𝓘(ℝ, ℂ) a :=
        (show TangentSpace 𝓘(ℝ, ℂ) (f.lift.symm (f.lift a)) from
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.lift.symm (f.lift a)
            (show TangentSpace 𝓘(ℝ, ℂ) (f.lift a) from (t : ℂ)))
      refine ⟨s, ?_⟩
      have h1 := curveDerivative_apply' (V := V) A (uB ∘ f.hom) z s
      have h2 := curveDerivative_apply' (V := V) B uB (f.hom z) t
      refine h1.trans (Eq.trans ?_ h2.symm)
      rw [hfun, ha]
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, V))
        (f := f.lift) (g := uB ∘ B.curve.ν) a (hu _) (hlift _)
      have hinv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.lift a s = (t : ℂ) := by
        have hid : (f.lift ∘ f.lift.symm) = id := by
          funext p
          exact f.lift.apply_symm_apply p
        have hc2 := mfderiv_comp_of_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
          (f := f.lift.symm) (g := f.lift) (x := f.lift a) (y := f.lift.symm (f.lift a))
          (hlift _) (hlift' _) rfl
        rw [hid, mfderiv_id] at hc2
        have key2 : ∀ p : A.curve.N, p = f.lift.symm (f.lift a) →
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.lift p s = (t : ℂ) := by
          intro p hp
          subst hp
          exact (DFunLike.congr_fun hc2 (t : ℂ)).symm
        exact key2 a (f.lift.symm_apply_apply a).symm
      have := DFunLike.congr_fun hcomp s
      refine this.trans ?_
      exact congrArg (fun w : ℂ => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (uB ∘ B.curve.ν) (f.lift a) w) hinv
    exact eq_top_iff.2 (le_trans (le_of_eq hsur.symm) (sup_le_sup_right key _))

variable {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W}

/-- A fibre identification can be pulled back along an isomorphism of marked domains. -/
theorem identification_of_iso (α : ThickeningDatum g n atlas J) {A B : MarkedCurve g n}
    (f : MarkedCurve.Iso A B) (uA : A.curve.C → X) (uB : B.curve.C → X)
    (hu : ∀ x, uA x = uB (f.hom x))
    (h : ∃ hb : α.incident B uB, ∃ φ, α.IsFibreIdentification B uB hb φ) :
    ∃ ha : α.incident A uA, ∃ φ, α.IsFibreIdentification A uA ha φ := by
  obtain rfl : uA = uB ∘ f.hom := funext hu
  obtain ⟨hb, φ, e, m, σ, ι, hφ⟩ := h
  have ha : α.incident A (uB ∘ f.hom) := meetsExactly_comp α.D f uB α.r hb
  let e' : ↥((uB ∘ f.hom) ⁻¹' α.D.carrier) ≃ Fin α.r :=
    (f.hom.subtypeEquiv fun _ => Iff.rfl).trans e
  let κ : MarkedCurve.Iso (α.withIntersections ha e') (α.withIntersections hb e) :=
    { lift := f.lift
      hom := f.hom
      hom_ν := f.hom_ν
      hom_mark := by
        intro i
        change f.hom (Fin.append A.mark (α.extra (A := A) (u := uB ∘ f.hom) e') i) =
          Fin.append B.mark (α.extra (A := B) (u := uB) e) i
        refine Fin.addCases (fun k => ?_) (fun j => ?_) i
        · rw [Fin.append_left, Fin.append_left]
          exact f.hom_mark k
        · rw [Fin.append_right, Fin.append_right]
          exact f.hom.apply_symm_apply _ }
  exact ⟨ha, φ ∘ f.hom, e', m, σ, κ.trans ι, fun x => hφ (f.hom x)⟩

end ImplicitAtlas.Impl.Full.GW.AtlasLaws

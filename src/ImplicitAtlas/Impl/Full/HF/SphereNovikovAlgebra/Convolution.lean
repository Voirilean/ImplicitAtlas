import ImplicitAtlas.Impl.Full.FA.NovikovNerve.Convolution
import ImplicitAtlas.Impl.Full.FA.NovikovNerve.Graded

noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
open FA

section Algebra
variable {G : Type} [CommGroup G] (Γ : GradedActionGroup G)

theorem hfConvComm (u v : NovikovRing ℚ Γ) : u * v = v * u := by
  apply Subtype.ext
  funext t
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight t)
  change (∑ᶠ g, u.val g * v.val (g⁻¹ * t)) = ∑ᶠ g, v.val g * u.val (g⁻¹ * t)
  rw [← finsum_comp_equiv e (f := fun g => v.val g * u.val (g⁻¹ * t))]
  have he (g : G) : (e g)⁻¹ * t = g := by
    change (g⁻¹ * t)⁻¹ * t = g
    simp [mul_comm, mul_left_comm, mul_assoc]
  simp only [he]
  exact congrArg finsum (funext fun g => mul_comm _ _)

def hfGrading (Γ : GradedActionGroup G) : GradedRingStr (NovikovRing ℚ Γ) where
  piece i := ((novikovPiece ℚ Γ.gr Γ.a i).comap
    (novikovSubmodule ℚ Γ.gr Γ.a).subtype).toAddSubgroup
  isInternal := novikovGraded (R := ℚ) Γ.gr Γ.a
  one_mem := by
    refine ⟨novikovOne_mem Γ, ?_⟩
    intro t ht
    have h : Γ.gr 1 = 0 := by
      have h := Γ.gr_mul 1 1
      rw [one_mul] at h
      omega
    change (novikovOne t : ℚ) = 0
    have hn : t ≠ 1 := fun e => ht ((congrArg Γ.gr e).trans h)
    simp [novikovOne, hn]
  mul_mem := by
    intro i j u v hu hv
    exact ⟨(u * v).property, novikovConvGraded Γ i j u.val v.val u.property hu.2 v.property hv.2⟩

def hfDelta (g : G) : NovikovRing ℚ Γ :=
  ⟨fun t => if t = g then 1 else 0, by
    refine ⟨(Set.finite_singleton (Γ.gr g)).subset ?_, fun M =>
      (Set.finite_singleton g).subset ?_⟩
    · rintro n ⟨t, ht, rfl⟩
      by_cases h : t = g
      · exact congrArg Γ.gr h
      · exact False.elim (ht (if_neg h))
    · rintro t ⟨ht, _⟩
      exact by_contra fun h => ht (if_neg h)⟩

theorem hfDelta_mul (g h : G) : hfDelta Γ g * hfDelta Γ h = hfDelta Γ (g * h) := by
  apply Subtype.ext
  funext t
  rw [NovikovRing.coe_mul]
  unfold novikovConv
  rw [finsum_eq_single _ g]
  · simp [hfDelta, inv_mul_eq_iff_eq_mul]
  · intro b hb
    simp [hfDelta, hb]

end Algebra
end ImplicitAtlas.Full.HF
end

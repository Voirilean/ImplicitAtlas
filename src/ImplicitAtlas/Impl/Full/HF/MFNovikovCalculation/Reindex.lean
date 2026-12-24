import ImplicitAtlas.Specs.Full.HF.SphereNovikovAlgebra

noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.HF
open FA

variable {H K : Type} [CommGroup H] [CommGroup K] (e : H ≃* K)
  (Γ : GradedActionGroup K)

/-- Pull the periods back through the actual group isomorphism, before
forming the completion. This does not identify spherical classes which
have equal periods. -/
def hfPullGrading : GradedActionGroup H where
  gr h := Γ.gr (e h)
  a h := Γ.a (e h)
  gr_mul g h := by
    change Γ.gr (e (g*h)) = Γ.gr (e g) + Γ.gr (e h)
    rw [map_mul, Γ.gr_mul]
  a_mul g h := by
    change Γ.a (e (g*h)) = Γ.a (e g) + Γ.a (e h)
    rw [map_mul, Γ.a_mul]

theorem hfPullSeries (f : K → ℚ) (hf : f ∈ novikovSeries Γ.gr Γ.a) :
    (fun h => f (e h)) ∈ novikovSeries (hfPullGrading e Γ).gr (hfPullGrading e Γ).a := by
  refine ⟨hf.1.subset ?_, fun M => ?_⟩
  · rintro n ⟨t,ht,he⟩
    exact ⟨e t,ht,he⟩
  · exact (hf.2 M).preimage e.injective.injOn

def hfPullNovikov : NovikovRing ℚ Γ ≃+* NovikovRing ℚ (hfPullGrading e Γ) where
  toFun f := ⟨fun h => f.val (e h), hfPullSeries e Γ _ f.property⟩
  invFun f := ⟨fun k => f.val (e.symm k), by
    refine ⟨f.property.1.subset ?_, fun M => ?_⟩
    · rintro n ⟨t,ht,he⟩
      exact ⟨e.symm t, ht, by simpa [hfPullGrading] using he⟩
    · apply ((f.property.2 M).preimage e.symm.injective.injOn).subset
      intro t ht
      exact ⟨ht.1, by simpa [hfPullGrading] using ht.2⟩⟩
  left_inv f := by apply Subtype.ext; funext k; simp
  right_inv f := by apply Subtype.ext; funext h; simp
  map_add' f g := rfl
  map_mul' f g := by
    apply Subtype.ext
    funext h
    change (∑ᶠ k, f.val k * g.val (k⁻¹ * e h)) =
      ∑ᶠ t, f.val (e t) * g.val (e (t⁻¹ * h))
    rw [← finsum_comp_equiv e.toEquiv (f := fun k => f.val k * g.val (k⁻¹ * e h))]
    simp only [Function.comp_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_mul, map_inv]

theorem hfPullNovikov_degree (n : ℤ) (f : NovikovRing ℚ Γ) :
    f ∈ (hfGrading Γ).piece n ↔
      hfPullNovikov e Γ f ∈ (hfGrading (hfPullGrading e Γ)).piece n := by
  constructor
  · intro hf
    exact ⟨(hfPullNovikov e Γ f).property, fun h hh => hf.2 (e h) hh⟩
  · intro hf
    refine ⟨f.property, fun k hk => ?_⟩
    have h := hf.2 (e.symm k) (by simpa [hfPullGrading] using hk)
    simpa [hfPullNovikov] using h

/-- The coefficient at an actual group element is carried to its actual
inverse image, including when different classes have the same periods. -/
theorem hfPullNovikov_delta (g : K) :
    hfPullNovikov e Γ (hfDelta Γ g) =
      hfDelta (hfPullGrading e Γ) (e.symm g) := by
  apply Subtype.ext
  funext h
  change (if e h = g then (1 : ℚ) else 0) =
    (if h = e.symm g then 1 else 0)
  by_cases he : e h = g
  · have hs : h = e.symm g := e.injective (he.trans (e.apply_symm_apply g).symm)
    simp [he,hs]
  · have hs : h ≠ e.symm g := fun h => he ((congrArg e h).trans (e.apply_symm_apply g))
    simp [he,hs]

end ImplicitAtlas.Full.HF
end


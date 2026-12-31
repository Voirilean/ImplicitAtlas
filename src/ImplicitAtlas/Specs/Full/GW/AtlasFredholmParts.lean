import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-! Pardon arXiv:1309.2370v6, B.5 and B.7. The inputs of the Fredholm step
(`AtlasFamily.Fredholm`) which are proved separately. Site selection (B.7.3)
and the index structure of the neck family are linear algebra over these. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set Topology Filter
namespace ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open AN EL DM
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Unique continuation for a first order system whose principal part is the
Cauchy-Riemann operator of a C¹ almost complex structure on the domain disc. -/
def UniqueContinuation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set ℂ) (J : ℂ → E →L[ℝ] E) (v : ℂ → E) (C : ℝ),
    IsOpen Ω → IsPreconnected Ω → ContDiffOn ℝ 1 J Ω →
    (∀ z ∈ Ω, ∀ x, J z (J z x) = -x) → ContDiffOn ℝ 1 v Ω →
    (∀ z ∈ Ω, ‖fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)‖ ≤ C * ‖v z‖) →
    ∀ z₀ ∈ Ω, (∀ᶠ z in 𝓝 z₀, v z = 0) → ∀ z ∈ Ω, v z = 0

/-- The preglued maps on the nearby fibres still represent the given class. -/
def PregluingClass : Prop :=
  ∀ (I : Context) (g : G I), g.Good → ∀ᶠ p in 𝓝 (0 : g.D.P),
    (g.D.norm p).surface.PushesFundamentalClass (g.u p ∘ (g.D.norm p).ν) I.β

/-- Kernel elements of the central operator are smooth on the normalization. -/
def CentralSmooth {I : Context} {g : G I} (w : W g) : Prop :=
  letI := I.J.ac.manifold
  ∀ κ : w.K, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V).tangent ∞
    (fun z : g.D.Riem 0 => let q := (g.D.norm 0).ν z;
                            (⟨g.u 0 q,w.fld 0 κ.val q⟩ : I.TX))

/-- A central kernel element without perturbation coefficient which vanishes on
the fixed compact part is zero. -/
def CentralUnique {I : Context} {g : G I} (w : W g) : Prop :=
  ∀ κ : w.K, w.coeff 0 κ.val = 0 →
    (∀ z : ↥g.fixed, w.fld 0 κ.val (g.c.pos 0 z.val.1 z.val.2) = 0) → κ = 0

def CentralKernel : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → CentralSmooth w ∧ CentralUnique w

/-- Fredholm property and real index of all nearby linearized operators. -/
def NearbyIndex : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), IsFredholmOperator (w.f p).D ∧
      operatorIndex (w.f p).D = (1 - (I.g : ℤ)) * Module.finrank ℝ I.V + 2 * I.c +
        Module.finrank ℝ g.D.S.E - 2 * g.D.S.stab.ℓ

/-- The central operator stays surjective together with the outer coefficients. -/
def CentralSurjective : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    Function.Surjective (fun ξ => ((w.f 0).D ξ, g.q (w.coeff 0 ξ)))

/-- At a small true solution, surjectivity in the weighted model implies
surjectivity of an ordinary chart at the same point. -/
def Stabilization : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      ξ ∈ w.dom p → (w.f p).F ξ = 0 → ∀ y : ↥g.D.U, y.val.val = w.tuple p ξ →
      Function.Surjective (fderiv ℝ (w.f p).F ξ) →
      ∃ a : StableThickened I.J I.β (FinFam I.data I.B), a.classOf = (g.D.e y).val ∧
        ∃ k p', ∃ (M : Model a.val k p') (b : Chart M),
          Function.Surjective (fderiv ℝ b.F b.center)

end ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
end

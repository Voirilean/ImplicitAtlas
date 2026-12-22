import Mathlib
import ImplicitAtlas.Specs.Full.GA.QuotientFootprints

/-!
# Footprint maps as quotients by `Γ_{J\I}` (card GA03, proofs)

Consequences of the axioms packaged in `Footprints C` (Pardon, Def. 3.1.1 (v)–(vi)):

* `Footprints.quotLift`: the map induced by `ψ_{IJ}` on the orbit quotient
  `(s_{J\I}|X_J)⁻¹(0) / ker (Γ J → Γ I)` is a continuous open bijection, hence a homeomorphism
  (`footprintQuotientHomeo`), with no global section chosen.
* `gammaKernelEquiv`: `ker (Γ J → Γ I) ≃* Γ_{J\I}` (extension by the unit on `I`).
* `Foot.mem_foot`, `Foot.fibre`: the graph of `ψ_{IJ}` lies over the footprint, and its fibres are
  the orbits of the kernel group.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

universe u v w

variable {ι : Type u} {L : Labels.{u, v} ι} {C : Charts.{u, v, w} L} (P : Footprints C)

/-- The map induced by `ψ_{IJ}` on the orbit quotient of `ker (Γ J → Γ I)`. -/
def Footprints.quotLift {I J : Finset ι} (h : I ⊆ J) :
    Quotient (kernelOrbitSetoid C h) → ↥(C.foot I J) :=
  Quotient.lift (P.psi I J h) (fun y z hyz => (P.orbit I J h y z).2 hyz)

theorem Footprints.quotLift_mk {I J : Finset ι} (h : I ⊆ J) (y : ↥(extraZero C I J)) :
    P.quotLift h (Quotient.mk (kernelOrbitSetoid C h) y) = P.psi I J h y := rfl

theorem Footprints.quotLift_injective {I J : Finset ι} (h : I ⊆ J) :
    Function.Injective (P.quotLift h) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ y =>
    induction b using Quotient.inductionOn with
    | _ z =>
      exact Quotient.sound ((P.orbit I J h y z).1 hab)

theorem Footprints.quotLift_surjective {I J : Finset ι} (h : I ⊆ J) :
    Function.Surjective (P.quotLift h) := by
  intro x
  obtain ⟨y, hy⟩ := P.surj I J h x
  exact ⟨Quotient.mk (kernelOrbitSetoid C h) y, hy⟩

theorem Footprints.continuous_quotLift {I J : Finset ι} (h : I ⊆ J) :
    Continuous (P.quotLift h) :=
  (P.cont I J h).quotient_lift _

theorem Footprints.isOpenMap_quotLift {I J : Finset ι} (h : I ⊆ J) :
    IsOpenMap (P.quotLift h) := by
  intro U hU
  have himg : P.quotLift h '' U =
      P.psi I J h '' (Quotient.mk (kernelOrbitSetoid C h) ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Quotient.inductionOn with
      | _ y => exact ⟨y, hq, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Quotient.mk (kernelOrbitSetoid C h) y, hy, rfl⟩
  rw [himg]
  exact P.opn I J h _ (hU.preimage continuous_quot_mk)

/-- **Homeomorphism axiom (v)**: `ψ_{IJ}` induces a homeomorphism from the orbit quotient of
`ker (Γ J → Γ I)` on the zero set of the added coordinates onto the footprint `U_{IJ}`. -/
theorem footprintQuotientHomeo {I J : Finset ι} (h : I ⊆ J) : FootprintQuotientHomeo P h := by
  refine ⟨Homeomorph.homeomorphOfContinuousOpen
    (Equiv.ofBijective (P.quotLift h) ⟨P.quotLift_injective h, P.quotLift_surjective h⟩)
    (P.continuous_quotLift h) (P.isOpenMap_quotLift h), ?_⟩
  intro y
  rfl

/-! ### The kernel of the restriction is `Γ_{J\I}` -/

theorem mem_gammaKernel_iff {I J : Finset ι} (h : I ⊆ J) (k : Gamma L J) :
    k ∈ gammaKernel L h ↔ ∀ a : ↥I, k ⟨a.val, h a.property⟩ = 1 := by
  simp only [gammaKernel, MonoidHom.mem_ker]
  constructor
  · intro hk a
    exact congrFun hk a
  · intro hk
    funext a
    exact hk a

/-- `ker (Γ J → Γ I) ≃* Γ_{J\I}`: elements of the kernel are determined by their components
on `J \ I`. -/
theorem gammaKernelEquiv [DecidableEq ι] {I J : Finset ι} (h : I ⊆ J) :
    GammaKernelEquiv L h := by
  let ext : Gamma L (J \ I) → Gamma L J := fun g b =>
    if hb : b.val ∈ I then 1 else g ⟨b.val, Finset.mem_sdiff.2 ⟨b.property, hb⟩⟩
  have extmem : ∀ g, ext g ∈ gammaKernel L h := by
    intro g
    rw [mem_gammaKernel_iff]
    intro a
    simp [ext, a.property]
  have extmul : ∀ g g', ext (g * g') = ext g * ext g' := by
    intro g g'
    funext b
    by_cases hb : b.val ∈ I
    · simp [ext, hb]
    · simp [ext, hb]
  refine ⟨{ toFun := fun g => ⟨ext g, extmem g⟩
            invFun := fun k b => k.1 ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }, ?_⟩
  · intro g
    funext b
    show ext g ⟨b.val, _⟩ = g b
    simp only [ext]
    rw [dif_neg (Finset.mem_sdiff.1 b.property).2]
  · intro k
    apply Subtype.ext
    funext b
    show ext (fun b' => k.1 ⟨b'.val, (Finset.mem_sdiff.1 b'.property).1⟩) b = k.1 b
    simp only [ext]
    by_cases hb : b.val ∈ I
    · rw [dif_pos hb]
      exact ((mem_gammaKernel_iff h k.1).1 k.2 ⟨b.val, hb⟩).symm
    · rw [dif_neg hb]
  · intro g g'
    apply Subtype.ext
    exact extmul g g'
  · intro g b
    rfl

/-! ### The graph of the footprint maps -/

theorem Foot.mem_foot {I J : Finset ι} {y : C.space J} {x : C.space I}
    (hf : Foot P I J y x) : x ∈ C.foot I J := by
  obtain ⟨h, z, hx⟩ := hf
  rw [← hx]
  exact (P.psi I J h ⟨y, z⟩).2

/-- The fibres of the graph of `ψ_{IJ}` are the orbits of `ker (Γ J → Γ I)`. -/
theorem Foot.fibre {I J : Finset ι} (h : I ⊆ J) {y z : C.space J} {x : C.space I}
    (hf : Foot P I J y x) :
    Foot P I J z x ↔ ∃ g : Gamma L J, gammaRes L h g = gammaOne L I ∧ C.act J g y = z := by
  obtain ⟨h', yz, hy⟩ := hf
  constructor
  · rintro ⟨h'', zz, hz⟩
    exact (P.orbit I J h ⟨y, yz⟩ ⟨z, zz⟩).1 (Subtype.ext (hy.trans hz.symm))
  · rintro ⟨g, hg, hact⟩
    have zz : z ∈ extraZero C I J := hact ▸ act_mem_extraZero C g yz
    refine ⟨h, zz, ?_⟩
    have := (P.orbit I J h ⟨y, yz⟩ ⟨z, zz⟩).2 ⟨g, hg, hact⟩
    rw [← this]
    exact hy

end ImplicitAtlas.Full.GA

end

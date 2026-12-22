import Mathlib
import ImplicitAtlas.Specs.Full.GA.Thickenings

/-!
# Footprint maps over the quotient by the added coordinate groups (card GA03)

Pardon, arXiv:1309.2370v6, Definition 3.1.1 (vi) and the compatibility axioms (i)–(v)
(pp. 31–32) and Definition 3.2.1 (i) (p. 33), over the equivariant thickenings `Charts L` of GA02.

* (vi) Footprint maps: for `I ⊆ J` a `Γ J`-equivariant function
  `ψ_{IJ} : (s_{J\I}|X_J)⁻¹(0) → U_{IJ}` (`Footprints.psi`), where `Γ J` acts on `U_{IJ} ⊆ X_I`
  through the restriction `Γ J → Γ I` (`Charts.resAct`).  Following the homeomorphism axiom (v),
  `ψ_{IJ}` is a continuous open surjection whose fibres are exactly the orbits of
  `Γ_{J\I} = ker (Γ J → Γ I)` (`Footprints.orbit`); no continuous global section is chosen.
* The comparison with the orbit quotient is stated, not assumed:
  `FootprintQuotientHomeo` says that `ψ_{IJ}` induces a homeomorphism
  `(s_{J\I}|X_J)⁻¹(0)/Γ_{J\I} ≃ₜ U_{IJ}`; it is proved in `Impl/Full/GA/QuotientFootprints/`.
* The graph `Foot P I J y x` of `ψ_{IJ}` (as in D01) expresses the compatibility axioms
  (i) `ψ_{II} = id`, `ψ_{IJ} ψ_{JK} = ψ_{IK}`, (ii) `s_I ψ_{IJ} = s_I`, (iii) `U_{II} = X_I`,
  `U_{IJ₁} ∩ U_{IJ₂} = U_{I,J₁∪J₂}`, (iv) `ψ_{IJ}⁻¹(U_{IK}) = U_{JK} ∩ zero set`, and Def. 3.2.1 (i)
  `ψ_{IJ}⁻¹(∂X_I) = (s_{J\I}|∂X_J)⁻¹(0)` (`Compatible`, seven clauses).
* Interfaces for downstream: `Foot.act` (equivariance of the graph), `Footprints.regPre`
  (`ψ_{IJ}⁻¹(X_I^reg)`) and its `Γ J`-invariance.
-/

noncomputable section

-- See `Labels.lean`: the monoid structure on `E a →L[ℝ] E a` needs room in instance synthesis.
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

universe u v w

variable {ι : Type u} {L : Labels.{u, v} ι}

/-- The identity of the product group `Γ I`. -/
def gammaOne (L : Labels.{u, v} ι) (I : Finset ι) : Gamma L I := 1

/-- The kernel of the restriction `Γ J → Γ I` (`I ⊆ J`); it is the copy of `Γ_{J \ I}` inside `Γ J`
that acts on the added coordinates (`GammaKernelEquiv`). -/
def gammaKernel (L : Labels.{u, v} ι) {I J : Finset ι} (h : I ⊆ J) : Subgroup (Gamma L J) :=
  (gammaRes L h).ker

/-- **Statement**: the kernel of the restriction `Γ J → Γ I` is `Γ_{J \ I}`, via extension by the
unit on `I` (inverse to `gammaCompl`). -/
def GammaKernelEquiv (L : Labels.{u, v} ι) {I J : Finset ι} (h : I ⊆ J) [DecidableEq ι] : Prop :=
  ∃ e : Gamma L (J \ I) ≃* ↥(gammaKernel L h),
    ∀ g : Gamma L (J \ I), ∀ b : ↥J, ((e g : Gamma L J) b) =
      if hb : b.val ∈ I then 1 else g ⟨b.val, Finset.mem_sdiff.2 ⟨b.property, hb⟩⟩

/-- **Definition 3.1.1 (vi)** (with the homeomorphism axiom (v)): footprint maps
`ψ_{IJ} : (s_{J\I}|X_J)⁻¹(0) → U_{IJ}` for `I ⊆ J`.  Each is a continuous open surjection,
`Γ J`-equivariant for the action of `Γ J` on `X_I` through `Γ J → Γ I`, whose fibres are exactly
the orbits of `ker (Γ J → Γ I) = Γ_{J\I}`. -/
structure Footprints (C : Charts.{u, v, w} L) where
  psi : ∀ I J : Finset ι, I ⊆ J → ↥(extraZero C I J) → ↥(C.foot I J)
  cont : ∀ (I J : Finset ι) (h : I ⊆ J), Continuous (psi I J h)
  opn : ∀ (I J : Finset ι) (h : I ⊆ J), IsOpenMap (psi I J h)
  surj : ∀ (I J : Finset ι) (h : I ⊆ J), Function.Surjective (psi I J h)
  /-- The fibres of `ψ_{IJ}` are the orbits of the kernel of `Γ J → Γ I`. -/
  orbit : ∀ (I J : Finset ι) (h : I ⊆ J) (y z : ↥(extraZero C I J)),
    psi I J h y = psi I J h z ↔
      ∃ g : Gamma L J, gammaRes L h g = gammaOne L I ∧ C.act J g y.val = z.val
  /-- `Γ J`-equivariance: `ψ(g y) = res(g) ψ(y)`. -/
  equivariant : ∀ (I J : Finset ι) (h : I ⊆ J) (g : Gamma L J) (y : ↥(extraZero C I J)),
    (psi I J h ⟨C.act J g y.val, act_mem_extraZero C g y.property⟩).val =
      C.resAct h g (psi I J h y).val

variable {C : Charts.{u, v, w} L} (P : Footprints C)

/-- The graph of the footprint maps: `Foot P I J y x` iff `I ⊆ J`, `y` lies in the zero set of the
added coordinates and `ψ_{IJ}(y) = x`. -/
def Foot (I J : Finset ι) (y : C.space J) (x : C.space I) : Prop :=
  ∃ (h : I ⊆ J) (z : y ∈ extraZero C I J), (P.psi I J h ⟨y, z⟩).val = x

/-- **Compatibility axioms (i)–(v) and Def. 3.2.1 (i)**, written on the graphs of the footprint
maps (as in D01): (1) `ψ_{II} = id`; (2) `ψ_{IJ} ψ_{JK} = ψ_{IK}`; (3) `s_I ψ_{IJ} = s_I`;
(4) `U_{II} = X_I`; (5) `U_{IJ} ∩ U_{IK} = U_{I,J∪K}`; (6) `ψ_{IJ}⁻¹(U_{IK}) = U_{JK} ∩ zero set`;
(7) `ψ_{IJ}⁻¹(∂X_I) = (s_{J\I}|∂X_J)⁻¹(0)`. -/
def Compatible [DecidableEq ι] : Prop :=
  (∀ I (x y : C.space I), Foot P I I y x ↔ x = y) ∧
  (∀ I J K : Finset ι, I ⊆ J → J ⊆ K → ∀ z x,
    Foot P I K z x ↔ ∃ y, Foot P J K z y ∧ Foot P I J y x) ∧
  (∀ (I J : Finset ι) (h : I ⊆ J) y x, Foot P I J y x → ∀ a : ↥I,
    C.coord I a x = C.coord J ⟨a.val, h a.property⟩ y) ∧
  (∀ I, C.foot I I = Set.univ) ∧
  (∀ I J K : Finset ι, I ⊆ J → I ⊆ K → C.foot I J ∩ C.foot I K = C.foot I (J ∪ K)) ∧
  (∀ I J K : Finset ι, J ⊆ K → ∀ y x, Foot P I J y x → (x ∈ C.foot I K ↔ y ∈ C.foot J K)) ∧
  (∀ (I J : Finset ι) (y : C.space J) (x : C.space I), Foot P I J y x →
    (y ∈ C.bd J ↔ x ∈ C.bd I))

/-! ### The orbit quotient and the comparison statement -/

/-- The orbit relation of `ker (Γ J → Γ I)` on the zero set of the added coordinates. -/
def kernelOrbitSetoid (C : Charts.{u, v, w} L) {I J : Finset ι} (h : I ⊆ J) :
    Setoid ↥(extraZero C I J) where
  r y z := ∃ g : Gamma L J, gammaRes L h g = gammaOne L I ∧ C.act J g y.val = z.val
  iseqv :=
    { refl := fun y => ⟨1, by simp [gammaOne], C.act_one J y.val⟩
      symm := by
        rintro y z ⟨g, hg, hact⟩
        refine ⟨g⁻¹, by simp [map_inv, hg, gammaOne], ?_⟩
        rw [← hact]
        exact C.act_inv_act J g y.val
      trans := by
        rintro y z w ⟨g, hg, hact⟩ ⟨g', hg', hact'⟩
        refine ⟨g' * g, by simp [map_mul, hg, hg', gammaOne], ?_⟩
        rw [C.act_mul, hact, hact'] }

/-- **Statement** (homeomorphism axiom (v)): `ψ_{IJ}` induces a homeomorphism
`(s_{J\I}|X_J)⁻¹(0) / Γ_{J\I} ≃ₜ U_{IJ}` (compatible with `ψ_{IJ}`).  No section of the quotient
map is chosen. -/
def FootprintQuotientHomeo {I J : Finset ι} (h : I ⊆ J) : Prop :=
  ∃ e : Quotient (kernelOrbitSetoid C h) ≃ₜ ↥(C.foot I J),
    ∀ y : ↥(extraZero C I J), e (Quotient.mk (kernelOrbitSetoid C h) y) = P.psi I J h y

/-! ### Interfaces for the regular locus and equivariance -/

/-- `ψ_{IJ}⁻¹(X_I^reg)`: the zeros lying over the regular locus of `X_I`. -/
def Footprints.regPre {I J : Finset ι} (h : I ⊆ J) : Set ↥(extraZero C I J) :=
  {y | (P.psi I J h y).val ∈ C.reg I}

theorem Foot.mem_extraZero {I J : Finset ι} {y : C.space J} {x : C.space I}
    (hf : Foot P I J y x) : y ∈ extraZero C I J :=
  hf.choose_spec.choose

/-- The graph of `ψ_{IJ}` is `Γ J`-equivariant for the action on `X_I` through `Γ J → Γ I`. -/
theorem Foot.act {I J : Finset ι} (h : I ⊆ J) {y : C.space J} {x : C.space I}
    (hf : Foot P I J y x) (g : Gamma L J) :
    Foot P I J (C.act J g y) (C.resAct h g x) := by
  obtain ⟨h', z, hψ⟩ := hf
  refine ⟨h, act_mem_extraZero C g z, ?_⟩
  rw [P.equivariant I J h g ⟨y, z⟩, hψ]

/-- `ψ_{IJ}⁻¹(X_I^reg)` is `Γ J`-invariant. -/
theorem Footprints.act_mem_regPre {I J : Finset ι} (h : I ⊆ J) (g : Gamma L J)
    {y : ↥(extraZero C I J)} (hy : y ∈ P.regPre h) :
    (⟨C.act J g y.val, act_mem_extraZero C g y.property⟩ : ↥(extraZero C I J)) ∈
      P.regPre h := by
  show (P.psi I J h ⟨C.act J g y.val, act_mem_extraZero C g y.property⟩).val ∈ C.reg I
  rw [P.equivariant I J h g y]
  exact C.reg_act I _ _ hy

end ImplicitAtlas.Full.GA

end

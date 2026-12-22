import Mathlib

/-!
# FA05 · Pardon, §7.4 (pp. 59–63): cofibrant flows — the two definitions locked by the target

Pardon, "An algebraic approach to virtual fundamental cycles on moduli spaces of pseudo-holomorphic curves" (arXiv:1309.2370v6), §7.4.

This is the sink of the FA05 card DAG.  It holds the two definitions locked by `Targets/FA05.lean`:
Def. 7.4.1's notion of cofibration for maps of modules (`flowCofibration`) and the term of the
mapping cylinder (7.4.7) (`cylinderTerm`).  The following modules depend on this file:

* `FlowCofibration` (FA05A): cofibrant complexes, cofibrations of complexes, cofibrant F-modules
  and the truncated-boundary colimit condition (Defs. 7.4.1–7.4.2, Lemmas 7.4.3–7.4.4);
* `MappingCylinderTerm` (FA05B): the mapping cylinder (7.4.7) and the cofibrant replacement
  `Q_W` of Def. 7.4.5;
* `Impl.Full.FA.CofibrantFlow.Replacement`: (7.4.7) on the actual boundary diagrams,
  with functoriality and the properties of Q stated separately;
* `Impl.Full.FA.CofibrantFlow.Integral`: Lemmas 7.4.6–7.4.11, with chain degree j
  read as cochain degree −j and the prescribed lift on homology in (7.4.11).
-/

noncomputable section

namespace ImplicitAtlas.Full.FA

/-- Def. 7.4.1: a map `f : M → N` of `R`-modules is a *cofibration* iff it is injective with
projective cokernel (for modules, "injective with cofibrant cokernel" is exactly this). -/
def flowCofibration {R M N : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) : Prop :=
  Function.Injective f ∧ Module.Projective R (N ⧸ LinearMap.range f)

/-- Term template for the mapping cylinder, with A the shifted source and B the target:
`A(i) × A(i−1) × B(i)` (so that the `i`-th term of the mapping cylinder of `K → L` is
`K(i+1) × K(i) × L(i)`, (7.4.7)). -/
def cylinderTerm (A B : ℤ → Type u) (i : ℤ) : Type u := A i × A (i - 1) × B i

end ImplicitAtlas.Full.FA

end

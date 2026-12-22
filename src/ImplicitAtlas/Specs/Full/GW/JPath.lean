import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional

/-!
# GW08B · Lemma 9.3.2: the parameterised moduli space over a path of tame structures

Pardon, *Implicit atlas with boundary*, §9.3 (pp. 98–100).  Given a path `p : [0,1] → 𝒥_ω(X)` of
smooth ω-tame structures from `J₀` to `J₁` (GW01 `TamePathStatement`), the space
`M̄^β_{g,n}(X)` over the path is a compact Hausdorff space with boundary carrying a finite implicit
atlas with boundary (§4.4, §5.2), whose boundary is the union of the two ends (each clopen in the
boundary).  Its orientation system, virtual class `v` and boundary class `w` exist (Prop. 9.2.6,
Theorem 9.2.10 with parameters) and satisfy the cobordism relation (Remark 5.2.7, Lemmas 5.2.4–5.2.5,
VA `CobordismStatement`); the end inclusions are continuous; and the classes `v₀`, `v₁` of the two
ends are the restrictions of `v` (Lemma 5.2.3).  This file states the atlas part; GW08C combines it
with Def. 9.3.1 into the J-independence of the Gromov–Witten classes.

Degree convention.  The integer `d` is the degree (9.2.4) of the end classes, i.e. the virtual
dimension of `M̄^β_{g,n}(X, J)` for a fixed `J` (GW08A `gwDegree`).  The parameterised space
`M̄^β_{g,n}(X, J_{[0,1]})` carries the `[0,1]`-parameter as one extra dimension, so its implicit
atlas with boundary has virtual dimension `d + 1`, its boundary atlas (the two ends) has virtual
dimension `d`, agreeing with `A^GW` on the ends exactly as in the proof of Lemma 9.3.2, the middle
class `v` lives in degree `d + 1` and the boundary class `w` in degree `d`.
-/

namespace ImplicitAtlas.Full.GW

open DM
noncomputable section

/-- The initial end `0 ∈ [0,1]` of a path of tame structures. -/
def jPathTimeZero : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩

/-- The terminal end `1 ∈ [0,1]` of a path of tame structures. -/
def jPathTimeOne : Set.Icc (0 : ℝ) 1 := ⟨1, by simp⟩

section Moduli
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  {M : ClosedSymplectic E X}

/-- The parameterised moduli space over a path `p` of ω-tame structures: a time `s ∈ [0,1]`
together with a class of `p.value s`-holomorphic stable maps of class `β` (Lemma 9.3.2). -/
abbrev ParameterizedStableMapSpace (p : TamePath M) (β : H₂ X) (g n : ℕ) : Type 1 :=
  Σ s : Set.Icc (0 : ℝ) 1, StableMapSpace (p.value s) β g n

/-- A small model of the parameterised moduli space (as GW07's `ChartSpace`): implicit atlases
live on small spaces, so a smallness hypothesis on the parameterised space is part of Lemma 9.3.2. -/
def jPathSpace (p : TamePath M) (β : H₂ X) (g n : ℕ)
    [Small.{0} (ParameterizedStableMapSpace p β g n)] : Type :=
  Shrink.{0} (ParameterizedStableMapSpace p β g n)

/-- The canonical bijection between the small model and the parameterised moduli space. -/
def jPathPt (p : TamePath M) (β : H₂ X) (g n : ℕ) [Small.{0} (ParameterizedStableMapSpace p β g n)] :
    jPathSpace p β g n ≃ ParameterizedStableMapSpace p β g n :=
  (equivShrink (ParameterizedStableMapSpace p β g n)).symm

/-- Inclusion of the fibre over time `s`; `s = 0, 1` give the two ends of the parameterised space. -/
def jPathEndIncl (p : TamePath M) (β : H₂ X) (g n : ℕ) (s : Set.Icc (0 : ℝ) 1) :
    StableMapSpace (p.value s) β g n → ParameterizedStableMapSpace p β g n :=
  fun x => ⟨s, x⟩

theorem jPathEndIncl_apply (p : TamePath M) (β : H₂ X) (g n : ℕ) (s : Set.Icc (0 : ℝ) 1)
    (x : StableMapSpace (p.value s) β g n) : jPathEndIncl p β g n s x = ⟨s, x⟩ := rfl

/-- **Lemma 9.3.2**, atlas part.  Over a path `p` from `J₀ = p.value 0` to `J₁ = p.value 1` the
parameterised moduli space carries a compact Hausdorff topology and a finite implicit atlas `A`
with boundary of virtual dimension `d + 1`, where `d` is the degree (9.2.4); the `[0,1]`-parameter
contributes the extra dimension, so the boundary atlas has virtual dimension `d`, agreeing with
`A^GW` on the two ends.  The boundary of `A` is the union of the two ends (clopen in the boundary).
By Prop. 9.2.6 and Theorem 9.2.10 (with parameters) the atlas has an orientation system, a virtual
class `v` (degree `d + 1`) and a boundary virtual class `w` (degree `d`); the cobordism relation of
Remark 5.2.7 holds (`VA.CobordismStatement`, Lemmas 5.2.4, 5.2.5); the two end inclusions are
continuous for topologies on the end fibres; and by Lemma 5.2.3 with Lemma 5.2.4 (whose connecting
homomorphism is the one of §4.4, Proposition 4.4.2) the virtual classes `v₀`, `v₁` of the two ends
(degree `d`, carried by rational vector spaces `W₀`, `W₁`) are the restrictions of `v` along linear
maps `j₀`, `j₁`.  Consequently — which is what Lemma 9.3.2 needs — the classes obtained by pushing
`v₀` and `v₁` forward along pullbacks `pull₀`, `pull₁` on the Čech cohomology of `Y` (defined on
presheaves identified by `hGG`) are equal: the Gromov–Witten classes of Def. 9.3.1 at `J₀` and `J₁`
coincide. -/
def JPathAtlasData (p : TamePath M) (β : H₂ X) (g n : ℕ) (d : ℤ) (ι : Type) [hdec : DecidableEq ι]
    [hfint : Fintype ι] [hsmall : Small.{0} (ParameterizedStableMapSpace p β g n)]
    (t : TopologicalSpace (jPathSpace p β g n)) (hc : @CompactSpace _ t) (ht : @T2Space _ t)
    (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {W₀ : Type} [AddCommGroup W₀] [Module ℚ W₀] (v₀ : W₀ →ₗ[ℚ] ℚ)
    {W₁ : Type} [AddCommGroup W₁] [Module ℚ W₁] (v₁ : W₁ →ₗ[ℚ] ℚ)
    {G₀ G₁ : KPresheaf Y} (hGG : G₀ = G₁) (pull₀ : CechH G₀ d →ₗ[ℚ] W₀) (pull₁ : CechH G₁ d →ₗ[ℚ] W₁) :
    Prop :=
  letI := t
  letI := hc
  letI := ht
  ∃ (t₀ : TopologicalSpace (StableMapSpace (p.value jPathTimeZero) β g n))
    (t₁ : TopologicalSpace (StableMapSpace (p.value jPathTimeOne) β g n)),
    @Continuous _ _ t₀ t ((jPathPt p β g n).symm ∘ jPathEndIncl p β g n jPathTimeZero) ∧
    @Continuous _ _ t₁ t ((jPathPt p β g n).symm ∘ jPathEndIncl p β g n jPathTimeOne) ∧
    ∃ (A : GA.Atlas (jPathSpace p β g n) ι (d + 1)) (hb : GA.BoundaryRestrictionValid A),
      A.boundary = {y : jPathSpace p β g n | (jPathPt p β g n y).1 = jPathTimeZero ∨
        (jPathPt p β g n y).1 = jPathTimeOne} ∧
      IsClopen {y : ↥A.boundary | (jPathPt p β g n y).1 = jPathTimeZero} ∧
      ∃ (hO : GA.UnitsAt A.lab ℚ) (O : GA.OrientationSystem _ ℚ)
        (Obd : GA.OrientationSystem ↥A.boundary ℚ)
        (e : GA.ChartIdentification A ℚ O) (he : GA.CompatibleIdentification A ℚ O e)
        (eb : GA.ChartIdentification (GA.boundaryAtlas A hb) ℚ Obd)
        (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) ℚ Obd eb)
        (v : HA.compactCechH (VA.orientationComplex O A.boundary) (d + 1) →ₗ[ℚ] ℚ)
        (w : HA.compactCechH (VA.orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d + 1 - 1)
          →ₗ[ℚ] ℚ),
        GA.IsOrientation A ℚ O ∧
        VA.IsVFCWith A ℚ hO O e v ∧
        VA.IsVFCWith (GA.boundaryAtlas A hb) ℚ hO Obd eb w ∧
        VA.CobordismStatement A ℚ hO O hb Obd e he eb heb ∧
        ∃ (j₀ : W₀ →ₗ[ℚ] HA.compactCechH (VA.orientationComplex O A.boundary) (d + 1))
          (j₁ : W₁ →ₗ[ℚ] HA.compactCechH (VA.orientationComplex O A.boundary) (d + 1)),
          v₀ = LinearMap.comp v j₀ ∧ v₁ = LinearMap.comp v j₁ ∧
          cast (congrArg (fun G : KPresheaf Y => CechH G d →ₗ[ℚ] ℚ) hGG.symm)
            (LinearMap.comp v₁ pull₁) = LinearMap.comp v₀ pull₀

/-- **Lemma 9.3.2**, atlas part: the compact Hausdorff topology and the atlas with boundary exist
on the (small) parameterised moduli space. -/
def JPathAtlasStatement (p : TamePath M) (β : H₂ X) (g n : ℕ) (d : ℤ) (ι : Type)
    [hdec : DecidableEq ι] [hfint : Fintype ι] [hsmall : Small.{0} (ParameterizedStableMapSpace p β g n)]
    (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {W₀ : Type} [AddCommGroup W₀] [Module ℚ W₀] (v₀ : W₀ →ₗ[ℚ] ℚ)
    {W₁ : Type} [AddCommGroup W₁] [Module ℚ W₁] (v₁ : W₁ →ₗ[ℚ] ℚ)
    {G₀ G₁ : KPresheaf Y} (hGG : G₀ = G₁) (pull₀ : CechH G₀ d →ₗ[ℚ] W₀) (pull₁ : CechH G₁ d →ₗ[ℚ] W₁) :
    Prop :=
  ∃ (t : TopologicalSpace (jPathSpace p β g n)) (hc : @CompactSpace _ t) (ht : @T2Space _ t),
    JPathAtlasData p β g n d ι t hc ht Y v₀ v₁ hGG pull₀ pull₁

end Moduli

end
end ImplicitAtlas.Full.GW

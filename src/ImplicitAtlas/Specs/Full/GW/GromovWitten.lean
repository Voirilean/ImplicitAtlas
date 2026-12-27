import ImplicitAtlas.Specs.Full.GW.GWClass
import ImplicitAtlas.Specs.Full.GW.JPath
import ImplicitAtlas.Impl.Full.GW.GromovWitten.Pullback
import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement

/-!
# GW08 · Pardon §9: Gromov–Witten classes and `J`-independence (`GromovWitten : Prop`)

Pardon, *Implicit atlases and virtual fundamental cycles* (arXiv:1309.2370v6), §9 (pp. 94–100),
Appendix B (pp. 137–164), and §5.2 (Lemmas 5.2.3–5.2.5, Remark 5.2.7).

This is the group-sink SPEC file for the GW group (`ImplicitAtlas.Full.GW.GromovWitten : Prop`),
re-exporting `tautological`, `pushedFunctional`, `gwDegree`, `tautologicalMap`, and the
parameterised path definitions from `GWClass` / `JPath`, while constructing the **actual**
rational Čech cohomology pullback `actualPullback` (via `HA.CompactCech.pullback` and
`HA.CompactCech.coefficient` in `Impl/Full/GW/GromovWitten/Pullback.lean`) induced by the
continuous tautological map `τ : M̄^β_{g,n}(X) → M̄_{g,n} × Xⁿ` and a global orientation
trivialization `θ : ℚ_M ≅ O.openModule`.

In particular, `actualGWClass` is canonically determined by the actual tautological map, virtual
fundamental class, and orientation trivialization (no unconstrained pullback linear map is taken
as input).  `GromovWitten` is a parameter-free, transparent proposition gathering:
1. `tamePath`: path connectedness of smooth `ω`-tame almost complex structures (§9.1, Lemma 9.3.2);
2. `firstChern`: integral first Chern class pairing and `J`-independence ((9.2.4));
3. `stableMapTopology`: Gromov topology, compactness and Hausdorffness (Def. 9.1.3);
4. `curveTopology`, `arithmeticGenusNonneg`, `isoLiftUnique`: nodal curve foundations (Def. 9.1.1);
5. `atlasTheorem`: domain stabilization, covering, regularity, gluing and GW implicit atlas (§9.2,
   Lemmas 9.2.7–9.2.9, Thm. 9.2.10);
6. `virtualCycle`: virtual fundamental cycle theory (`VA.VirtualCycle`, §§4–6);
7. `gwClass`: Def. 9.3.1 — in the stable range `2g + n > 2`, every GW implicit atlas of §9.2
   carries an orientation system with global trivialization isomorphism, virtual fundamental class,
   and continuous tautological map yielding the rational homology class (9.3.1) of degree (9.2.4)
   via `actualGWClass`;
8. `jIndependent`: Lemma 9.3.2 (via Lemmas 5.2.3, 5.2.5, Remark 5.2.7) — along a smooth `ω`-tame
   path `p` from `J₀` to `J₁`, the parameterised moduli space carries a finite implicit atlas with
   boundary of virtual dimension `d + 1` (boundary equal to the clopen union of the two ends), a
   continuous extension of the tautological map, orientation and cobordism data satisfying
   `VA.CobordismStatement`, and compatible endpoint orientation trivialization isomorphisms under
   which the pushed-forward Gromov–Witten classes of any endpoint virtual fundamental classes agree.
-/

open CategoryTheory
open scoped Manifold ContDiff
noncomputable section

namespace ImplicitAtlas.Full.GW

/-- `pt` comes from the Deligne–Mumford coarse space (Definition 9.1.1): it identifies
isomorphic stable curves and is continuous along every holomorphic curve chart. Equivalently
`pt = q ∘ DMcoarsePoint` with `q` continuous for the coarse moduli topology.
The hypothesis on `P` in the second clause is `WT.HolomorphicPatch P`, which cannot be
imported here because `WT.StableInput` imports this file. -/
def IsDMCoarseTarget {g n : ℕ} {Dm : Type} [TopologicalSpace Dm]
    (pt : DM.StableMarked g n → Dm) : Prop :=
  (∀ A B : DM.StableMarked g n, Nonempty (MarkedCurve.Iso A.val B.val) → pt A = pt B) ∧
  ∀ P : DM.CurvePatch g n,
    (∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, DM.TotalModel g n) ω
      (fun z => ((P.geom.norm b).ν z).val)) →
    Continuous (fun b => pt (P.obj b))

section Statements
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] (M : ClosedSymplectic E X)

/-- **Definition 9.3.1 (actual pushforward statement)**: for a closed symplectic manifold `M`,
stable range `2g + n > 2`, homology class `β`, first Chern number `c`, a coarse curve space `Dm`
with stabilization map `pt`, and a topology `t` presenting the Gromov topology `PresentsGromov`,
every thickening family satisfying the §9.2 hypotheses carries:
- a continuous tautological map `f` on the empty-index chart space descending from `tautologicalMap`,
- an orientation system `O` with compatible chart identifications `e` and global trivialization
  isomorphism `θ : ℚ_M ≅ O.openModule` (Prop. 9.2.6),
- a virtual fundamental class `v` (Thm. 9.2.10, `VA.IsVFCWith`) in degree `gwDegree g n (dim X) c`,
defining the Gromov–Witten rational homology class `actualGWClass f O hbd θ.hom v`. -/
def ActualGWClassStatement (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X) (g n : ℕ)
    (_hstab : 2 * g + n > 2) (D : GraphMetrics X) (c : ℤ) (_hc₁ : FirstChernNumber J β c)
    (Dm : Type) [TopologicalSpace Dm] [CompactSpace Dm] [T2Space Dm]
    (pt : DM.StableMarked g n → Dm) (t : TopologicalSpace (StableMapSpace J β g n))
    (_ht : PresentsGromov D J β g n t) : Prop :=
  letI := M.compact
  letI := M.hausdorff
  let d : ℤ := gwDegree g n (Module.finrank ℝ E) c
  IsDMCoarseTarget pt →
  D.DMCompatible →
  ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
    (∀ I, Vertical.TopologyFor D (τ I)) →
    Vertical.RegularityPackage data β D →
    ∀ (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)) (h : ChartLaws data β hs τ)
      (hst : ForgetStableStatement data β) (hb : ForgetBijection hst)
      (hf : FootLaws data β hs h hst hb)
      (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf) d)
      (hcompact : @CompactSpace _ (chartTop data β hs τ ∅)) (hc : Covering data β hst),
      letI := chartTop data β hs τ ∅
      haveI := hcompact
      haveI := h.t2 ∅
      let A := gwAtlas data β hs h hst hb hf d hA hc hcompact
      ∃ (coarse : StableMapSpace J β g n → Dm)
        (f : C(ChartSpace data β hs ∅, Dm × (Fin n → X)))
        (hO : GA.UnitsAt A.lab ℚ)
        (O : GA.OrientationSystem (ChartSpace data β hs ∅) ℚ)
        (e : GA.ChartIdentification A ℚ O)
        (v : HA.compactCechH (VA.orientationComplex O A.boundary) d →ₗ[ℚ] ℚ),
        (∀ a : StableMap J β g n,
          ∃ s : DM.Stabilization (g := g) (n := n) (r := 0) a.domain, coarse a.classOf = pt s.target) ∧
        (∀ x, f x = tautologicalMap coarse (chartToStableMap data hs x)) ∧
        Nonempty ((HA.constantOpen (X := ChartSpace data β hs ∅) (ModuleCat.of ℚ ℚ)).diagram ≅
          O.openModule.diagram) ∧
        GA.CompatibleIdentification A ℚ O e ∧
        GA.IsOrientation A ℚ O ∧
        VA.IsVFCWith A ℚ hO O e v ∧
        @Continuous _ _ t _ (tautologicalMap coarse)

/-- Endpoint Gromov–Witten class equality for two boundary-free implicit atlases `A₀, A₁`
mapped continuously to a common compact Hausdorff target `Y`: there exist compatible orientation
systems `O₀, O₁` and global trivialization isomorphisms `θ₀, θ₁` such that for every pair of
endpoint virtual fundamental classes `v₀, v₁`, the actual Čech pushforward classes coincide.

`θ₀`, `θ₁` are arbitrary isomorphisms from the constant sheaf to the orientation sheaf, so
each is determined only up to a locally constant nonzero rational factor. This statement is
therefore weaker than Pardon Lemma 9.3.2: it compares the end classes only up to
componentwise rational multiples. The version with the complex orientation is `WT.GWFull`. -/
def SameActualGWClass {M₀ M₁ Y : Type}
    [TopologicalSpace M₀] [CompactSpace M₀] [T2Space M₀]
    [TopologicalSpace M₁] [CompactSpace M₁] [T2Space M₁]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι₀ ι₁ : Type} [DecidableEq ι₀] [DecidableEq ι₁] {d : ℤ}
    (A₀ : GA.Atlas M₀ ι₀ d) (hbd₀ : A₀.boundary = ∅) (f₀ : C(M₀, Y))
    (A₁ : GA.Atlas M₁ ι₁ d) (hbd₁ : A₁.boundary = ∅) (f₁ : C(M₁, Y)) : Prop :=
  ∃ (hO₀ : GA.UnitsAt A₀.lab ℚ)
    (O₀ : GA.OrientationSystem M₀ ℚ)
    (e₀_id : GA.ChartIdentification A₀ ℚ O₀)
    (θ₀ : (HA.constantOpen (X := M₀) (ModuleCat.of ℚ ℚ)).diagram ≅ O₀.openModule.diagram)
    (hO₁ : GA.UnitsAt A₁.lab ℚ)
    (O₁ : GA.OrientationSystem M₁ ℚ)
    (e₁_id : GA.ChartIdentification A₁ ℚ O₁)
    (θ₁ : (HA.constantOpen (X := M₁) (ModuleCat.of ℚ ℚ)).diagram ≅ O₁.openModule.diagram),
    GA.CompatibleIdentification A₀ ℚ O₀ e₀_id ∧
    GA.IsOrientation A₀ ℚ O₀ ∧
    GA.CompatibleIdentification A₁ ℚ O₁ e₁_id ∧
    GA.IsOrientation A₁ ℚ O₁ ∧
    ∀ (v₀ : HA.compactCechH (VA.orientationComplex O₀ A₀.boundary) d →ₗ[ℚ] ℚ)
      (v₁ : HA.compactCechH (VA.orientationComplex O₁ A₁.boundary) d →ₗ[ℚ] ℚ),
      VA.IsVFCWith A₀ ℚ hO₀ O₀ e₀_id v₀ →
      VA.IsVFCWith A₁ ℚ hO₁ O₁ e₁_id v₁ →
      actualGWClass f₁ O₁ hbd₁ θ₁.hom v₁ = actualGWClass f₀ O₀ hbd₀ θ₀.hom v₀

/-- **Lemma 9.3.2 (cobordism and `J`-independence with actual Čech pullback)**:
along any smooth `ω`-tame path `p` from `J₀` to `J₁`, given stable range `2g + n > 2`, first
Chern number `c`, coarse curve space `(Dm, pt)`, Gromov-presenting topologies `t₀, t₁`, §9.2
thickening families assembling the endpoint atlases `A₀, A₁`, and continuous tautological maps
`f₀, f₁` on the endpoint chart spaces:
1. the parameterised moduli space `jPathSpace p β g n` carries a compact Hausdorff topology and a
   finite implicit atlas with boundary `A_p` of virtual dimension `d + 1`, whose boundary is the
   clopen union of the two ends `t = 0` and `t = 1`;
2. the endpoint inclusions `e₀, e₁` are continuous and the tautological maps extend to a continuous
   map `f_p : C(jPathSpace p β g n, Dm × (Fin n → X))` satisfying `f_p ∘ e₀ = f₀` and `f_p ∘ e₁ = f₁`;
3. `A_p` and its boundary atlas carry orientation systems, virtual fundamental classes `v_p, w_p`
   and satisfy `VA.CobordismStatement` (Remark 5.2.7, Lemmas 5.2.4–5.2.5);
4. there are endpoint orientation systems and global trivialization **isomorphisms** `θ₀, θ₁` such
   that for **every** pair of endpoint virtual fundamental classes `v₀, v₁` (`VA.IsVFCWith`), the
   actual Gromov–Witten pushforward classes of (9.3.1) coincide:
   `actualGWClass f₁ O₁ hbd₁ θ₁.hom v₁ = actualGWClass f₀ O₀ hbd₀ θ₀.hom v₀`. -/
def ActualJPathStatement (J₀ J₁ : TameJ M) (p : TamePath M)
    (_hp₀ : p.value jPathTimeZero = J₀) (_hp₁ : p.value jPathTimeOne = J₁)
    (β : H₂ X) (g n : ℕ) (_hstab : 2 * g + n > 2) (D : GraphMetrics X) (c : ℤ)
    (_hc₀ : FirstChernNumber J₀ β c) (_hc₁ : FirstChernNumber J₁ β c)
    (Dm : Type) [TopologicalSpace Dm] [CompactSpace Dm] [T2Space Dm]
    (pt : DM.StableMarked g n → Dm)
    (t₀ : TopologicalSpace (StableMapSpace J₀ β g n)) (_ht₀ : PresentsGromov D J₀ β g n t₀)
    (t₁ : TopologicalSpace (StableMapSpace J₁ β g n)) (_ht₁ : PresentsGromov D J₁ β g n t₁)
    (atlas₀ atlas₁ : ThickeningAtlas) : Prop :=
  letI := M.compact
  letI := M.hausdorff
  let d : ℤ := gwDegree g n (Module.finrank ℝ E) c
  IsDMCoarseTarget pt →
  D.DMCompatible →
  ∀ (Idx₀ : Type) [DecidableEq Idx₀] (data₀ : Idx₀ → ThickeningDatum g n atlas₀ J₀)
    (τ₀ : ∀ I : Finset Idx₀, TopologicalSpace (GWSpace data₀ β I)),
    (∀ I, Vertical.TopologyFor D (τ₀ I)) →
    Vertical.RegularityPackage data₀ β D →
    ∀ (hs₀ : ∀ I : Finset Idx₀, Small.{0} (GWSpace data₀ β I)) (h₀ : ChartLaws data₀ β hs₀ τ₀)
      (hst₀ : ForgetStableStatement data₀ β) (hb₀ : ForgetBijection hst₀)
      (hf₀ : FootLaws data₀ β hs₀ h₀ hst₀ hb₀)
      (hA₀ : AtlasLaws data₀ β hs₀ h₀ (gwFootprints data₀ β hs₀ h₀ hst₀ hb₀ hf₀) d)
      (hcompact₀ : @CompactSpace _ (chartTop data₀ β hs₀ τ₀ ∅)) (hcov₀ : Covering data₀ β hst₀),
    ∀ (Idx₁ : Type) [DecidableEq Idx₁] (data₁ : Idx₁ → ThickeningDatum g n atlas₁ J₁)
      (τ₁ : ∀ I : Finset Idx₁, TopologicalSpace (GWSpace data₁ β I)),
      (∀ I, Vertical.TopologyFor D (τ₁ I)) →
      Vertical.RegularityPackage data₁ β D →
      ∀ (hs₁ : ∀ I : Finset Idx₁, Small.{0} (GWSpace data₁ β I)) (h₁ : ChartLaws data₁ β hs₁ τ₁)
        (hst₁ : ForgetStableStatement data₁ β) (hb₁ : ForgetBijection hst₁)
        (hf₁ : FootLaws data₁ β hs₁ h₁ hst₁ hb₁)
        (hA₁ : AtlasLaws data₁ β hs₁ h₁ (gwFootprints data₁ β hs₁ h₁ hst₁ hb₁ hf₁) d)
        (hcompact₁ : @CompactSpace _ (chartTop data₁ β hs₁ τ₁ ∅)) (hcov₁ : Covering data₁ β hst₁),
      letI top₀ := chartTop data₀ β hs₀ τ₀ ∅
      haveI := hcompact₀
      haveI := h₀.t2 ∅
      letI top₁ := chartTop data₁ β hs₁ τ₁ ∅
      haveI := hcompact₁
      haveI := h₁.t2 ∅
      let A₀ := gwAtlas data₀ β hs₀ h₀ hst₀ hb₀ hf₀ d hA₀ hcov₀ hcompact₀
      let A₁ := gwAtlas data₁ β hs₁ h₁ hst₁ hb₁ hf₁ d hA₁ hcov₁ hcompact₁
      let hbd₀ : A₀.boundary = ∅ :=
        gwAtlas_boundary_eq_empty data₀ hs₀ h₀ hst₀ hb₀ hf₀ d hA₀ hcov₀ hcompact₀
      let hbd₁ : A₁.boundary = ∅ :=
        gwAtlas_boundary_eq_empty data₁ hs₁ h₁ hst₁ hb₁ hf₁ d hA₁ hcov₁ hcompact₁
      ∀ (coarse₀ : StableMapSpace J₀ β g n → Dm)
        (_ : ∀ a : StableMap J₀ β g n,
          ∃ s : DM.Stabilization (g := g) (n := n) (r := 0) a.domain, coarse₀ a.classOf = pt s.target)
        (f₀ : C(ChartSpace data₀ β hs₀ ∅, Dm × (Fin n → X)))
        (_ : ∀ x, f₀ x = tautologicalMap coarse₀ (chartToStableMap data₀ hs₀ x))
        (coarse₁ : StableMapSpace J₁ β g n → Dm)
        (_ : ∀ a : StableMap J₁ β g n,
          ∃ s : DM.Stabilization (g := g) (n := n) (r := 0) a.domain, coarse₁ a.classOf = pt s.target)
        (f₁ : C(ChartSpace data₁ β hs₁ ∅, Dm × (Fin n → X)))
        (_ : ∀ x, f₁ x = tautologicalMap coarse₁ (chartToStableMap data₁ hs₁ x)),
        ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι)
          (hsmall : Small.{0} (ParameterizedStableMapSpace p β g n))
          (t_p : TopologicalSpace (jPathSpace p β g n))
          (hcp : @CompactSpace _ t_p) (htp : @T2Space _ t_p),
          letI := t_p
          haveI := hcp
          haveI := htp
          ∃ (e₀ : C(ChartSpace data₀ β hs₀ ∅, jPathSpace p β g n))
            (e₁ : C(ChartSpace data₁ β hs₁ ∅, jPathSpace p β g n))
            (f_p : C(jPathSpace p β g n, Dm × (Fin n → X)))
            (A_p : GA.Atlas (jPathSpace p β g n) ι (d + 1))
            (hb_p : GA.BoundaryRestrictionValid A_p),
            (∀ x, (jPathPt p β g n (e₀ x)).1 = jPathTimeZero) ∧
            (∀ x, (jPathPt p β g n (e₁ x)).1 = jPathTimeOne) ∧
            (∀ x, f_p (e₀ x) = f₀ x) ∧
            (∀ x, f_p (e₁ x) = f₁ x) ∧
            A_p.boundary = {y : jPathSpace p β g n |
              (jPathPt p β g n y).1 = jPathTimeZero ∨ (jPathPt p β g n y).1 = jPathTimeOne} ∧
            IsClopen {y : ↥A_p.boundary | (jPathPt p β g n y).1 = jPathTimeZero} ∧
            ∃ (hO_p : GA.UnitsAt A_p.lab ℚ)
              (O_p : GA.OrientationSystem (jPathSpace p β g n) ℚ)
              (Obd : GA.OrientationSystem ↥A_p.boundary ℚ)
              (e_p : GA.ChartIdentification A_p ℚ O_p)
              (he_p : GA.CompatibleIdentification A_p ℚ O_p e_p)
              (eb : GA.ChartIdentification (GA.boundaryAtlas A_p hb_p) ℚ Obd)
              (heb : GA.CompatibleIdentification (GA.boundaryAtlas A_p hb_p) ℚ Obd eb)
              (v_p : HA.compactCechH (VA.orientationComplex O_p A_p.boundary) (d + 1) →ₗ[ℚ] ℚ)
              (w_p : HA.compactCechH
                (VA.orientationComplex Obd (GA.boundaryAtlas A_p hb_p).boundary) (d + 1 - 1) →ₗ[ℚ] ℚ),
              GA.IsOrientation A_p ℚ O_p ∧
              VA.IsVFCWith A_p ℚ hO_p O_p e_p v_p ∧
              VA.IsVFCWith (GA.boundaryAtlas A_p hb_p) ℚ hO_p Obd eb w_p ∧
              VA.CobordismStatement A_p ℚ hO_p O_p hb_p Obd e_p he_p eb heb ∧
              SameActualGWClass A₀ hbd₀ f₀ A₁ hbd₁ f₁

end Statements

/-- **Pardon §9 (Gromov–Witten invariants via implicit atlases)**:
the parameter-free, transparent acceptance statement for the GW group (`ImplicitAtlas.Full.GW`).
Every clause quantifies the raw mathematical inputs and places all geometric constructions,
regularity, orientation, virtual fundamental class, actual pushforward (Def. 9.3.1), and
`J`-independence (Lemma 9.3.2 via Lemmas 5.2.3 and 5.2.5) on the conclusion side. -/
def GromovWitten : Prop :=
  (∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X), TamePathStatement (M := M)) ∧
  (∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X), FirstChernStatement M) ∧
  (∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X), StableMapTopologyStatement M) ∧
  CurveTopologyStatement ∧
  ArithmeticGenusNonnegStatement ∧
  IsoLiftUniqueStatement ∧
  (∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X)
    (D : GraphMetrics X) (g n : ℕ), AtlasTheorem (W := M) atlas J β D g n) ∧
  VA.VirtualCycle ∧
  (∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X) (g n : ℕ)
    (hstab : 2 * g + n > 2) (D : GraphMetrics X) (c : ℤ) (hc₁ : FirstChernNumber J β c)
    (Dm : Type) [TopologicalSpace Dm] [CompactSpace Dm] [T2Space Dm]
    (pt : DM.StableMarked g n → Dm) (t : TopologicalSpace (StableMapSpace J β g n))
    (ht : PresentsGromov D J β g n t),
    ActualGWClassStatement M atlas J β g n hstab D c hc₁ Dm pt t ht) ∧
  (∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (J₀ J₁ : TameJ M) (p : TamePath M)
    (hp₀ : p.value jPathTimeZero = J₀) (hp₁ : p.value jPathTimeOne = J₁)
    (β : H₂ X) (g n : ℕ) (hstab : 2 * g + n > 2) (D : GraphMetrics X) (c : ℤ)
    (hc₀ : FirstChernNumber J₀ β c) (hc₁ : FirstChernNumber J₁ β c)
    (Dm : Type) [TopologicalSpace Dm] [CompactSpace Dm] [T2Space Dm]
    (pt : DM.StableMarked g n → Dm)
    (t₀ : TopologicalSpace (StableMapSpace J₀ β g n)) (ht₀ : PresentsGromov D J₀ β g n t₀)
    (t₁ : TopologicalSpace (StableMapSpace J₁ β g n)) (ht₁ : PresentsGromov D J₁ β g n t₁)
    (atlas₀ atlas₁ : ThickeningAtlas),
    ActualJPathStatement M J₀ J₁ p hp₀ hp₁ β g n hstab D c hc₀ hc₁ Dm pt t₀ ht₀ t₁ ht₁
      atlas₀ atlas₁)

/-! ### Projections onto every clause of `GromovWitten` -/

theorem GromovWitten.tamePath (H : GromovWitten) {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X) :
    TamePathStatement (M := M) :=
  H.1 M

theorem GromovWitten.firstChern (H : GromovWitten) {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X) :
    FirstChernStatement M :=
  H.2.1 M

theorem GromovWitten.stableMapTopology (H : GromovWitten) {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X) :
    StableMapTopologyStatement M :=
  H.2.2.1 M

theorem GromovWitten.curveTopology (H : GromovWitten) : CurveTopologyStatement :=
  H.2.2.2.1

theorem GromovWitten.arithmeticGenusNonneg (H : GromovWitten) : ArithmeticGenusNonnegStatement :=
  H.2.2.2.2.1

theorem GromovWitten.isoLiftUnique (H : GromovWitten) : IsoLiftUniqueStatement :=
  H.2.2.2.2.2.1

theorem GromovWitten.atlasTheorem (H : GromovWitten) {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X)
    (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X) (D : GraphMetrics X) (g n : ℕ) :
    AtlasTheorem (W := M) atlas J β D g n :=
  H.2.2.2.2.2.2.1 M atlas J β D g n

theorem GromovWitten.virtualCycle (H : GromovWitten) : VA.VirtualCycle :=
  H.2.2.2.2.2.2.2.1

theorem GromovWitten.gwClass (H : GromovWitten) {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X)
    (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X) (g n : ℕ) (hstab : 2 * g + n > 2)
    (D : GraphMetrics X) (c : ℤ) (hc₁ : FirstChernNumber J β c)
    (Dm : Type) [TopologicalSpace Dm] [CompactSpace Dm] [T2Space Dm]
    (pt : DM.StableMarked g n → Dm) (t : TopologicalSpace (StableMapSpace J β g n))
    (ht : PresentsGromov D J β g n t) :
    ActualGWClassStatement M atlas J β g n hstab D c hc₁ Dm pt t ht :=
  H.2.2.2.2.2.2.2.2.1 M atlas J β g n hstab D c hc₁ Dm pt t ht

theorem GromovWitten.jIndependent (H : GromovWitten) {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X)
    (J₀ J₁ : TameJ M) (p : TamePath M)
    (hp₀ : p.value jPathTimeZero = J₀) (hp₁ : p.value jPathTimeOne = J₁)
    (β : H₂ X) (g n : ℕ) (hstab : 2 * g + n > 2) (D : GraphMetrics X) (c : ℤ)
    (hc₀ : FirstChernNumber J₀ β c) (hc₁ : FirstChernNumber J₁ β c)
    (Dm : Type) [TopologicalSpace Dm] [CompactSpace Dm] [T2Space Dm]
    (pt : DM.StableMarked g n → Dm)
    (t₀ : TopologicalSpace (StableMapSpace J₀ β g n)) (ht₀ : PresentsGromov D J₀ β g n t₀)
    (t₁ : TopologicalSpace (StableMapSpace J₁ β g n)) (ht₁ : PresentsGromov D J₁ β g n t₁)
    (atlas₀ atlas₁ : ThickeningAtlas) :
    ActualJPathStatement M J₀ J₁ p hp₀ hp₁ β g n hstab D c hc₀ hc₁ Dm pt t₀ ht₀ t₁ ht₁
      atlas₀ atlas₁ :=
  H.2.2.2.2.2.2.2.2.2 M J₀ J₁ p hp₀ hp₁ β g n hstab D c hc₀ hc₁ Dm pt t₀ ht₀ t₁ ht₁
    atlas₀ atlas₁

end ImplicitAtlas.Full.GW
end

import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibres

/-!
# Split Interface for `AtlasFamilyFibres.SpacesExist` (Pardon B.4)

Decomposes `ImplicitAtlas.Full.GW.AtlasFamilyFibres.SpacesExist` into three independent sub-problems:
1. `SourceSpacesExist`: weighted Sobolev source Banach spaces `X p` with `fld`, `coeff`, and `SourceFiberSpaces.At`.
2. `TargetSpacesExist`: weighted Sobolev target Banach spaces `H p` with `form` and `TargetFiberSpaces.At`.
3. `UniformSobolevBound`: uniform-in-`p` 2D Sobolev embedding (`W^{k,2} ↪ C^{k-2}`) on `disk 1`
   and exponential neck decay on `bubbleEnd`/`bubbleNeck`, stated directly in terms of `g.SourceSq`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces

/-- Weighted Sobolev source Banach spaces `X p` with field and coefficient realizations. -/
structure SourceFiberSpaces {I : Context} (g : G I) : Type 1 where
  X : g.D.P → Type
  [normX : ∀ p, NormedAddCommGroup (X p)]
  [spaceX : ∀ p, NormedSpace ℝ (X p)]
  [completeX : ∀ p, CompleteSpace (X p)]
  fld : ∀ p, X p →ₗ[ℝ] g.Field p
  coeff : ∀ p, X p →L[ℝ] g.D.S.E

attribute [instance] SourceFiberSpaces.normX SourceFiberSpaces.spaceX SourceFiberSpaces.completeX

/-- Exact source Sobolev range, norm equality, and faithfulness at parameter `p`. -/
def SourceFiberSpaces.At {I : Context} {g : G I} (S : SourceFiberSpaces g) (p : g.D.P) : Prop :=
  (∀ v e, (∃ ξ, S.fld p ξ = v ∧ S.coeff p ξ = e) ↔ ∃ r, g.SourceSq p v e r) ∧
  (∀ ξ, g.SourceSq p (S.fld p ξ) (S.coeff p ξ) (‖ξ‖ ^ 2)) ∧
  Function.Injective (fun ξ => (S.fld p ξ, S.coeff p ξ))

/-- Weighted Sobolev target Banach spaces `H p` with form realization. -/
structure TargetFiberSpaces {I : Context} (g : G I) : Type 1 where
  H : g.D.P → Type
  [normH : ∀ p, NormedAddCommGroup (H p)]
  [spaceH : ∀ p, NormedSpace ℝ (H p)]
  [completeH : ∀ p, CompleteSpace (H p)]
  form : ∀ p, H p →ₗ[ℝ] g.Form p

attribute [instance] TargetFiberSpaces.normH TargetFiberSpaces.spaceH TargetFiberSpaces.completeH

/-- Exact target Sobolev range, norm equality, and faithfulness at parameter `p`. -/
def TargetFiberSpaces.At {I : Context} {g : G I} (S : TargetFiberSpaces g) (p : g.D.P) : Prop :=
  (∀ h, h ∈ range (S.form p) ↔ ∃ r, g.TargetSq p h r) ∧
  (∀ η, g.TargetSq p (S.form p η) (‖η‖ ^ 2)) ∧
  Function.Injective (S.form p)

/-- Sub-card 1: complete weighted Sobolev source spaces `X p` realizing `SourceSq` near `0`. -/
def SourceSpacesExist : Prop :=
  ∀ (I : Context) (g : G I), g.Good →
    ∃ S : SourceFiberSpaces g, ∀ᶠ p in 𝓝 (0 : g.D.P), S.At p

/-- Sub-card 2: complete weighted Sobolev target spaces `H p` realizing `TargetSq` near `0`. -/
def TargetSpacesExist : Prop :=
  ∀ (I : Context) (g : G I), g.Good →
    ∃ S : TargetFiberSpaces g, ∀ᶠ p in 𝓝 (0 : g.D.P), S.At p

/-- Sub-card 3: uniform-in-`p` 2D Sobolev embedding and exponential neck decay directly on `SourceSq`. -/
def UniformSobolevBound : Prop :=
  ∀ (I : Context) (g : G I), g.Good →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
        let n := Real.sqrt r
        ‖e‖ ≤ C * n ∧
        (∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (g.coreField p w i) z‖ ≤ C * n) ∧
        ∀ j, let a := p.1 j
             let f := g.neckField p w j
             let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
             ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C * n ∧
               ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
                 ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
                   C * Real.exp (-g.D.δ * kind.region.distance y) * n

end ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces

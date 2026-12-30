# XT3_FLOER_KAN Audit: Proposition 7.5.5 (`boundaryLifting` and `hornLifting`)

Session: `8a0198dd-7864-45ae-9ded-3176fd92556f` (worker `w3k`)

## 1. Truth Value & Subtle Obstruction (`Odd (E.gen.gr g)`)

The locked target `verify_XT3_FLOER_KAN` asks for:
```lean
∃ F : ResolutionFaceData E A ω R, ∃ π : SemiMap (resolutionSemiBase F) X.toSemiBase,
  (∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
    π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) ∧
  boundaryLifting π ∧ hornLifting π
```
under `Nonempty (X.cell 0)` and `(∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R)`.

### Finding A: `boundaryLifting π → hornLifting π` holds universally
For any `SemiMap π : T → Z`, `boundaryLifting π` implies `hornLifting π` by first filling the missing codimension-1 face `Fin.succAbove k` at dimension `n - 1` and then filling the full `n`-simplex. Implemented in `ResolutionKan/HornOfBoundary.lean`.

### Finding B: Literal face restriction `F.face` FAILS when `∃ g : H, Odd (E.gen.gr g)`
Pardon Definition 7.2.1(viii) omits `Even (gr g)` (which holds in Floer theory where `gr = 2 c_1`).
In `XT3_FLOER_RESOLUTION`, `OddOmega` bypassed this because constructing a *single* resolution from scratch allowed setting `λ_t = 0` and `λ̃_t = 0` whenever `ω_t = 0`.
In `XT3_FLOER_KAN`, `boundaryLifting` takes an arbitrary `b : LiftBoundary π σ`.

**Explicit counterexample to literal face restriction `F.face`:**
- `X = Δ²` (standard simplicial 2-simplex: monotone maps `Fin (n+1) → Fin 3`).
- `H = Multiplicative ℤ`, `Γ.gr (ofAdd k) = k` (`g = ofAdd 1` has `gr g = 1`, odd), `Γ.a _ = 0`.
- `P.gen v = ℤ`, `P.grade v p = p`, `P.action v p = 0`, `E.gen.act v (ofAdd g) p = g + p` (free).
- `R = ℤ` (`UnitsAt` holds for trivial covering groups `PUnit`).
- `X(02, p, p) = {a, b}` (2 points, `vdim = 0`), `X(012, p, p) = [0, 1]` (`vdim = 1`, inner face `d_1 : {a, b} ↪ [0, 1]`), all other `X(σ, p, q) = ∅`.
- `ω = 0` everywhere (valid `EquivariantCoherentOrientation`).
- On the 1-simplex `02`, construct `e₁ : ResolutionData E A ω ℤ 1` with:
  - `λ(02, p, p) = 0`, `μ = 0` (satisfies `pair_class` since `ω = 0`),
  - `Q(02, p, p) = mappingCylinder (0 : ℤ[0] → W(02, p, p))`,
  - `λ̃(02, p, p) = (1, 0, 0) ∈ (Q(02, p, p)).X 0`, constant in `p` (hence `H`-invariant, `d = 0`, `π = 0 = s_*(0)`).
- On the 2-simplex `012`, ANY `τ : ResolutionData E A ω ℤ 2` satisfies at `T_p = (012, p, p)`:
  `d(λ̃(T_p)) = - flowSign 1 p • Q.faceMap(λ̃(02, p, p))`.
  Applying `replacementAct (ofAdd 1)` using `lamTilde_invariant` and `replacementAct_face` flips `flowSign 1 p`, forcing:
  `2 • Q.faceMap(λ̃(02, p+1, p+1)) = 0`.
  By `Q.IsCofibrant`, `(Q.obj T_{p+1}).X 0` is projective over `ℤ` (hence torsion-free) and `Q.faceMap` (= `Q.boundaryMap T_{p+1}`, since `∂S_Q(T_{p+1})` is a singleton) is injective, forcing `τ.lamTilde (02, p+1, p+1) = 0 ≠ (1, 0, 0)`.

### Finding C: Why this does NOT refute the locked target `verify_XT3_FLOER_KAN`
`ResolutionFaceData` is existentially quantified and only pins `toSemiMap` and `twistedCoefficientAt` (NOT `lamTilde` or `chainSystem`). On the counterexample above, `twistedCoefficientAt e₁ = 0` (since `(1, 0, 0) = d_{-1}(0, 1, 0)` is a boundary in `mappingCylinder 0`, killed by `fundamentalMap`). No contradiction on `twistedCoefficientAt` was found (even over `R = ℤ/4ℤ` or `R = ℤ[x]/(2x)`).

## 2. Roadmap for Proof
Under `∀ g : H, Even (E.gen.gr g)` (or `2 = 0` in `R`), literal restriction `F.face` works via:
1. `HornOfBoundary.lean`: `boundaryLifting π → hornLifting π` (universal).
2. `FaceRestrict.lean`: literal restriction `F.face ρ g hg` + `face_id` + `face_comp` + `twistedCoefficientAt_face` using `ResolutionPullback.main` and `ResolutionPullback.tatlas_proved`.
3. Relative gluing on `Δⁿ` extending `b : LiftBoundary π σ` from `t.n < n` to `t.n = n`:
   - `GlueAtlas.lean`: `B`, `subAtlasB`, `obsLabel`, `cycle`, `augData`, `augCoh/Obs/Push`, `faceData`, `prodData`.
   - `GlueModules.lean`: `relFModule`, `bdFModule`, `bdArrow`, `obstruction`, `sStarData`, `const`, `relAct`.
   - `GlueLambda.lean`: `chainSystem`, `mu`, `coneIso`, `pair_class` using `AugmentedCoherence.augBoundaryExtendSigned`.
   - `GlueCofibrant.lean`: relative cofibrant replacement `Q` and `replacementAct` extending `b.part.replacement` on `t.n < n`.
   - `GlueLift.lean`: relative `lamSystem` extending `b.part.lamSystem` via `SystemLift.lift_step`.
   - `GlueFund.lean`: relative `fundamentalMap` extending `b.part.fundamentalMap` via `AugFund`'s induction step.
4. For `∃ g : H, Odd (E.gen.gr g)` with `2 ≠ 0` in `R`: either a `MAINTENANCE` card adds `∀ g : H, Even (E.gen.gr g)` to `XT3_FLOER_KAN`/`FloerTheory` (matching symplectic Floer theory), or a non-literal `F.face` encoding `(λ, μ, λ̃)` into `Cone(id_M)` summands of supported top triples `Q.obj T` is needed.

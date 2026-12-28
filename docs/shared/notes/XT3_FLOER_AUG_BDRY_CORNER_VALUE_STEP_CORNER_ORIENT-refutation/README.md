# Refutation Note: `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT`

## Summary

The target statement `StepCornerOrientStatement` in
`src/ImplicitAtlas/Specs/Full/FA/AugCornerStepCornerParts.lean` (lines 172–206) is **FALSE as stated**
over any coefficient ring `R` where `2 ≠ 0` (in particular `R = ℤ`), due to a **missing minus sign**
in the definition of `CornerSplitRel` (lines 73–93 of the same file).

Moreover, the **exact same missing minus sign** in `CornerSplitRel` also makes the sibling card
`StepCornerChainStatement` (lines 207–270) **FALSE as stated**.

This is a pure sign defect introduced when splitting `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER`
into `StepCornerExcise` / `StepCornerOrient` / `StepCornerChain` via the intermediate relation
`CornerSplitRel`. The parent `StepCornerStatement` itself is unaffected, and a 1-character fix in
`CornerSplitRel` makes all three child statements true.

---

## 1. Exact Location of the Bug

In `src/ImplicitAtlas/Specs/Full/FA/AugCornerStepCornerParts.lean`, lines 73–93:

```lean
def CornerSplitRel (R : Type) [CommRing R]
    {Y M0 A : Type} [TopologicalSpace Y] [TopologicalSpace M0] [TopologicalSpace A]
    (y1 : Y) (y0 : M0) (a0 : A)
    (f0 : C(M0, Y)) (hf0 : Set.MapsTo f0 ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y))
    (i0 : C(A, M0)) (hi0 : Set.MapsTo i0 ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0))
    (G : Set Y) (n1 n0 : ℕ)
    (c1 : (HA.singularPair R ({y1}ᶜ : Set Y)).homology n1)
    (c0 : (HA.singularPair R ({a0}ᶜ : Set A)).homology n0) : Prop :=
  ∃ (z1 : (HA.singularPair R ({y1}ᶜ : Set Y)).cycles n1)
    (a : (HA.singularPair R ({y0}ᶜ : Set M0)).X n1)
    (b : (HA.singularPair R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G)).X n1)
    (z0 : (HA.singularPair R ({a0}ᶜ : Set A)).cycles n0),
    ((HA.singularPair R ({y1}ᶜ : Set Y)).homologyπ n1).hom z1 = c1 ∧
    ((HA.singularPair R ({a0}ᶜ : Set A)).homologyπ n0).hom z0 = c0 ∧
    ((HA.singularPair R ({y1}ᶜ : Set Y)).iCycles n1).hom z1 =
      ((HA.pairMap R ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y) f0 hf0).f n1).hom a +
      ((HA.pairMap R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({y1}ᶜ : Set Y)
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h)).f n1).hom b ∧
    ((HA.singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a =
      ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
        (((HA.singularPair R ({a0}ᶜ : Set A)).iCycles n0).hom z0)
```

Lines 91–93 require:
$$\partial a = +(i_0)_*(z_0) \quad \text{in } C_{n_0}(M_0, M_0 \setminus \{y_0\}; R),$$
whereas **both** the relief-cycle boundary-orientation convention (`GA`) and the mapping-cone
differential convention (`HA` / `VA`) produce:
$$\partial a = -(i_0)_*(z_0).$$

---

## 2. Why Both `StepCornerOrientStatement` and `StepCornerChainStatement` Are False

### 2.1 Relief-cycle sign convention (`StepCornerOrientStatement`)

1. **Relief cycles (`GA`)**: In `src/ImplicitAtlas/Specs/Full/GA/OrientationSheafIdentification.lean`
   (lines 229–236) and `src/ImplicitAtlas/Impl/Full/GA/ReliefStalk/{Basic,Sheaf,Model}.lean`
   (`Data`, `exists_bdStalk`), a relief cycle $(a_0, b_0)$ on a manifold with boundary $(M_0, B_0)$
   satisfies the mapping-cone cycle equation (HA01 (A.0.2)):
   $$\partial b_0 + (j_{B_0})_*(a_0) \in \mathrm{supp}(N^c), \qquad \text{i.e., } \partial b_0 = -(j_{B_0})_*(a_0) \text{ near } y_0.$$
2. **Boundary germ compatibility (`CoherentOrientationCore.Pinned.boundary_value`)**:
   In `src/ImplicitAtlas/Specs/Full/FA/CoherentOrientation.lean` (lines 98–108, 261, 338–360) and
   `AugCornerStepParts.lean` (`RefBdValue`, lines 148–179), `GermBoundary` asserts that at interior
   points $y' \in M_0 \setminus \partial M_0$ near $y_0$,
   $$(f_0)_*([b_0]_{y'}) = +[a_1]_{f_0(y')}$$
   with a **plus** sign. Neither `c.ω.boundaryReadout`, `RefBdValue`, nor `boundaryLineMap`
   introduces a minus sign.
3. **Consequence**: If `BaseCornerRel SA hv R t s hts I y0 c1 c0` holds (where $c_1 = [a_1]$ and
   $c_0 = [a_0]$ satisfy `GermBoundary`), then the chain $a$ in `CornerSplitRel` satisfies:
   - $(f_0)_*(a) + b = z_1$ with $[z_1] = [a_1]$, and since $b$ is supported on $G = \mathrm{otherFaces}$
     (disjoint from $f_0(M_0 \setminus \partial M_0)$) and $f_0$ induces a local excision isomorphism
     at interior points $y' \in M_0 \setminus \partial M_0$ near $y_0$, we get
     $$[a]_{y'} = +[b_0]_{y'} \quad \text{for all } y' \in N \setminus \partial M_0.$$
   - By lines 91–93 of `CornerSplitRel`, $\partial a = +(j_{B_0})_*(z_0)$, i.e.
     $$\partial a + (j_{B_0})_*(-z_0) = 0 \quad \text{near } y_0.$$
     So $(-z_0, a)$ is a `ReliefStalk.Data` pair with the **same** interior germs as $(a_0, b_0)$!
   - By uniqueness of the boundary stalk (`ReliefStalk.exists_bdStalk`), this forces
     $$[a_0] = [-z_0] = -[z_0] = -c_0, \qquad \text{hence } c_0 + c_0 = 0.$$
   - Therefore, whenever $2 \cdot c_0 \neq 0$ (for example, $R = \mathbb{Z}$ and $c_0$ a generator of
     the rank-1 free $\mathbb{Z}$-module `boundaryLine` at a codimension-2 corner), `BaseCornerRel`
     holds for `(σ • c1, -c0)` and **fails** for `(σ • c1, c0)`!

### 2.2 Concrete 2D corner counterexample

Consider the standard 2D corner $[0, \infty)^2$ with boundary
$$Y = \{(x, y) \in [0, \infty)^2 \mid x = 0 \lor y = 0\}, \quad
  M_0 = \{0\} \times [0, \infty), \quad
  G = [0, \infty) \times \{0\}, \quad
  A = \{(0, 0)\}$$
over $R = \mathbb{Z}$. Let $\sigma_0 : \Delta^1 \to M_0$ be the segment $[(0,0), (0,1)]$ and
$\sigma_1 : \Delta^1 \to G$ be the segment $[(0,0), (1,0)]$. Then:
- $\partial \sigma_0 = [(0,1)] - [(0,0)] \equiv -[(0,0)] \pmod{M_0 \setminus \{(0,0)\}}$, so
  $(a_0, b_0) = ([(0,0)], \sigma_0)$ is a relief cycle on $M_0$ (with $\partial b_0 + i_0(a_0) = [(0,1)] \in \mathrm{supp}(\{0\}^c)$).
- $a_1 = f_0(\sigma_0) - \sigma_1$ is a relative 1-cycle in $(Y, Y \setminus \{(0,0)\})$ with
  $(f_0)_*([b_0]_{y'}) = +[a_1]_{f_0(y')}$ at all interior points $y' = (0, t)$ ($0 < t < 1$).
- With $c_1 = [a_1] \in H_1(Y, Y \setminus \{(0,0)\}; \mathbb{Z})$ and
  $c_0 = [[(0,0)]] \in H_0(A, \emptyset; \mathbb{Z}) \cong \mathbb{Z}$:
  - `CornerSplitRel ℤ ... 1 0 c1 (-c0)` **HOLDS** (witnessed by $a = \sigma_0$, $b = -\sigma_1$, $z_0 = -[(0,0)]$).
  - `CornerSplitRel ℤ ... 1 0 c1 c0` **FAILS** (since it implies $c_0 + c_0 = 0$, contradicting $2 \neq 0$ in $\mathbb{Z}$).

### 2.3 Identical sign contradiction in `StepCornerChainStatement`

In `src/ImplicitAtlas/Specs/Full/HA/GradedCoefficients.lean` (lines 242–246) and
`src/ImplicitAtlas/Specs/Full/VA/BoundaryPartial.lean` (lines 63–68), the cone differential is
$$d_{\mathrm{cone}}(W_0.1, W_0.2) = (-d W_0.1,\; u(W_0.1) + d W_0.2).$$
Thus a cone cycle $W_0 = (W_0.1, W_0.2)$ satisfies $d(W_0.2) = -u(W_0.1)$ (minus sign!).
Combined with `HasCornerBdDecomp` (`AugCornerStepParts.lean` lines 399–421),
$$W_1.1 = \sigma \cdot \mathrm{pushBdy}(W_0.2) + \sum_{\text{other faces}},$$
multiplying by $\sigma$ ($\sigma^2 = 1$) gives
$$\sigma \cdot W_1.1 = \mathrm{pushBdy}(W_0.2) + \sigma \cdot \sum_{\text{other faces}}, \qquad d(W_0.2) = -i_0(W_0.1).$$
So the geometric cone chains in `StepCornerChainStatement` **also** satisfy
`ProdCornerRel ... (σ • α1) (-α0)`, and **not** `ProdCornerRel ... (σ • α1) α0`!

Notice how the two minus signs cancel in the parent `StepCornerStatement`:
- Orientation side produces `BaseCornerRel ... (σ • c1) (-c0)` $\implies$ `ProdCornerRel ... (σ • α1) (-α0)`.
- Chain side produces `ProdCornerRel ... (σ • α1) (-α0')`.
- Uniqueness of the second argument in `ProdCornerRel` gives `-α0 = -α0'`, hence `α0 = α0'`.

---

## 3. Machine-Checked Lean Verification

A self-contained, sorry-free, axiom-free Lean proof is provided alongside this note in
`docs/shared/notes/XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT-refutation/SignContradiction.lean`
(SHA-256 `31230714373890e2df5a0ccf7c30e0b97e5f39817dc710a7e63c802ca921f5c0`;
remotely checked on `scratch/SignContradiction.lean` via job `57a37b09-f5ce-495b-ab34-525ae3a44e47`,
state `PASSED`, runtime `30.871s`, zero warnings/errors; `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]` for all three main theorems).

It proves:
1. `SignContradiction.baseCornerRel_relief_two_torsion`:
   For **any** `StratifiedAtlas SA`, saturated codimension-1 face `t < s`, commutative ring `R`,
   and relief cycles `(a0, b0)` on `closedAtlas SA hv t` and `a1` on `∂(closedAtlas SA hv s)`
   satisfying the `GermBoundary` relation `(faceIncl)_* [b0]_{y'} = +[a1]_{faceIncl y'}` near `y0`:
   $$\mathrm{BaseCornerRel}\; \mathrm{SA}\; \mathrm{hv}\; R\; t\; s\; h_{ts}\; I\; y_0\; c_1\; c_0 \implies c_0 + c_0 = 0.$$
2. `SignContradiction.concrete_2d_corner_neg_holds`:
   On the concrete 2D corner $[0, \infty)^2$ over $\mathbb{Z}$,
   $$\mathrm{CornerSplitRel}\; \mathbb{Z}\; \dots\; 1\; 0\; c_1\; (-c_0).$$
3. `SignContradiction.two_c0Class_ne_zero` and `SignContradiction.concrete_2d_corner_pos_false`:
   $$c_0 + c_0 \neq 0 \qquad \text{and} \qquad \neg\, \mathrm{CornerSplitRel}\; \mathbb{Z}\; \dots\; 1\; 0\; c_1\; c_0.$$

---

## 4. Other Checks on `StepCornerOrientStatement`

No other missing hypotheses or type errors were found in `StepCornerOrientStatement`:
- Restricting `IsCornerRefMap` from `s1` to `s0` works via `c.Atl.identification.restr t s0 u hs0`
  and `restr_trans`.
- `FaceIncidence t s0 s1` is already derivable from `hlt : s0 < s1` and `hcodim : s0.codim = s1.codim + 1`
  via `CoherenceFace.elementary_of_codim`.

---

## 5. Suggested Fix (for a future user-approved `MAINTENANCE` card)

In `src/ImplicitAtlas/Specs/Full/FA/AugCornerStepCornerParts.lean`, lines 91–93 of `CornerSplitRel`,
add a single unary minus sign so it matches `ReliefCycle.boundary_eq` and `HA.cone`:

```diff
     ((HA.singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a =
-      ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
+      - ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
         (((HA.singularPair R ({a0}ᶜ : Set A)).iCycles n0).hom z0)
```

With this 1-character fix:
- `StepCornerExciseStatement` remains unchanged and true (its proof only changes by `-` on `d a`).
- `StepCornerOrientStatement` becomes true.
- `StepCornerChainStatement` becomes true.
- The parent `StepCornerStatement` and its reduction require **zero** changes.

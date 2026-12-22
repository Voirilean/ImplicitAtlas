import ImplicitAtlas.Specs.Full.AN.Floer.SubcurvePieces

/-! Pardon, Def. 10.3.2 (iii)–(v) (p. 104) and Appendix C.1.3–C.1.4 (pp. 167–168).
The marked subcurves `(C_α)_β` of a glued curve, the two block ends and the `r_β` extra marks,
the fibres of the source map to `C_α` and the branches of `C_α`.

`C_α` is the quotient `D.GluedCurve α` of the retained part of the normalization
(`D.Kept α`); there is a node whenever a gluing parameter is zero, and a subcurve
`(C_α)_β` for every block `r = S.block β` of the stratum. Everything is stated on the quotient
that already exists in `CylinderDeformation`; no map `φ_β` to a moduli space of marked spheres,
no contraction and no stabilization is used here. -/
noncomputable section
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

section Subcurve
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
  {u : FloerSmoothBuilding σ T p γminus γplus} {Dm : FloerMorseDeformation σ.Orbit p u.orbit st}
  {ι : Type} [Fintype ι]

/-- **The marked subcurves of the glued curves** (Pardon Def. 10.3.2 (iii)–(v), C.1.3–C.1.4).
Over the parameters `z` of `domain` (a relative neighbourhood of the origin of
`LambdaCoordinates`, on which the gluing is small and the extra marks descend), with
`α(z) = S.gluing D z _`:

* `subcurve z hz β = (C_α)_β`: the image in the glued quotient of the retained points of the
  block `S.block β` (`subcurve_image`);
* `endMark` are the two marked ends `x⁻, x⁺` of that block (`Dm.blockEndClass`), and `mark` the
  `r_β = S.obstructionRanks β` extra marks, the classes of `S.movingMark D z β a`;
* the marks lie in the subcurve, the extra marks are smooth points (not nodes), the extra marks
  of one `β` are pairwise different and different from the ends, the ends are different;
  the marks of different `β` are *not* required to be different;
* the fibres of the quotient map have at most two points, and over a zero parameter the node is
  still a node with the two original preimages (`node_fibre`, `mainNode_fibre`);
* `branchRel z hz` is the relation `neckRel` of branches joined by *nonzero* gluing parameters
  (the branches of `C_α`); it is trivial at the origin and preserves the block membership, so every
  `(C_α)_β` is a union of whole branches.

All the fields are statements about the data above; none of them has been assumed: the canonical
instance `FloerSlices.subcurveGluing` is constructed in `Impl`. -/
structure FloerSubcurveGluing (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p) where
  domain : Set (S.LambdaCoordinates D)
  domain_mem : ∀ z, z ∈ domain → z ∈ S.lambdaDomain D
  origin_mem : S.lambdaOrigin D ∈ domain
  small : ∀ z (hz : z ∈ domain), D.Small (S.gluing D z (domain_mem z hz))
  subcurve : ∀ z (hz : z ∈ domain) (_ : ι), Set (D.GluedCurve (S.gluing D z (domain_mem z hz)))
  subcurve_image : ∀ z (hz : z ∈ domain) (β : ι)
    (x : D.GluedCurve (S.gluing D z (domain_mem z hz))),
    x ∈ subcurve z hz β ↔ ∃ (q : T.Preimage) (hk : D.Kept (S.gluing D z (domain_mem z hz)) q),
      q ∈ Dm.fit.subcurve T (S.block β) ∧
        Quotient.mk (D.sourceSetoid (S.gluing D z (domain_mem z hz))) ⟨q, hk⟩ = x
  endMark : ∀ z (hz : z ∈ domain) (_ : ι), Fin 2 → D.GluedCurve (S.gluing D z (domain_mem z hz))
  endMark_eq : ∀ z (hz : z ∈ domain) (β : ι) (s : Fin 2),
    endMark z hz β s =
      Dm.blockEndClass D (S.gluing D z (domain_mem z hz)) (domain_mem z hz).1 (S.block β) s
  mark : ∀ z (hz : z ∈ domain) (β : ι), Fin (S.obstructionRanks β) →
    D.GluedCurve (S.gluing D z (domain_mem z hz))
  mark_eq : ∀ z (hz : z ∈ domain) (β : ι) (a : Fin (S.obstructionRanks β)),
    ∃ hk : D.Kept (S.gluing D z (domain_mem z hz)) (S.movingMark D z β a),
      mark z hz β a =
        Quotient.mk (D.sourceSetoid (S.gluing D z (domain_mem z hz))) ⟨S.movingMark D z β a, hk⟩
  endMark_mem : ∀ z (hz : z ∈ domain) (β : ι) (s : Fin 2),
    endMark z hz β s ∈ subcurve z hz β
  mark_mem : ∀ z (hz : z ∈ domain) (β : ι) (a : Fin (S.obstructionRanks β)),
    mark z hz β a ∈ subcurve z hz β
  mark_injective : ∀ z (hz : z ∈ domain) (β : ι), Function.Injective (mark z hz β)
  mark_ne_endMark : ∀ z (hz : z ∈ domain) (β : ι) (a : Fin (S.obstructionRanks β)) (s : Fin 2),
    mark z hz β a ≠ endMark z hz β s
  endMark_injective : ∀ z (hz : z ∈ domain) (β : ι), Function.Injective (endMark z hz β)
  mark_smooth : ∀ z (_ : z ∈ domain) (β : ι) (a : Fin (S.obstructionRanks β)),
    T.IsSmoothPoint (S.movingMark D z β a)
  fibre_eq_iff : ∀ z (hz : z ∈ domain)
    (x y : {q // D.Kept (S.gluing D z (domain_mem z hz)) q}),
    Quotient.mk (D.sourceSetoid (S.gluing D z (domain_mem z hz))) x =
        Quotient.mk (D.sourceSetoid (S.gluing D z (domain_mem z hz))) y ↔
      x.val = y.val ∨ D.Partner (S.gluing D z (domain_mem z hz)) x.val y.val
  fibre_le_two : ∀ z (hz : z ∈ domain) (x : D.GluedCurve (S.gluing D z (domain_mem z hz))),
    (gluedFibre D (S.gluing D z (domain_mem z hz)) x).Finite ∧
      (gluedFibre D (S.gluing D z (domain_mem z hz)) x).ncard ≤ 2
  node_fibre : ∀ z (hz : z ∈ domain) (r : Fin T.nBubble),
    (S.gluing D z (domain_mem z hz)).bubble r = 0 →
    ∃ (h : D.Kept (S.gluing D z (domain_mem z hz)) (T.bubbleNode r 0))
      (h' : D.Kept (S.gluing D z (domain_mem z hz)) (T.bubbleNode r 1)),
      gluedFibre D (S.gluing D z (domain_mem z hz))
          (Quotient.mk (D.sourceSetoid (S.gluing D z (domain_mem z hz))) ⟨T.bubbleNode r 0, h⟩) =
        {⟨T.bubbleNode r 0, h⟩, ⟨T.bubbleNode r 1, h'⟩}
  mainNode_fibre : ∀ z (hz : z ∈ domain) (j : Fin (k - 1)),
    (S.gluing D z (domain_mem z hz)).main j = 0 →
    ∃ (h : D.Kept (S.gluing D z (domain_mem z hz)) (T.posPoint (leftCopy j)))
      (h' : D.Kept (S.gluing D z (domain_mem z hz)) (T.negPoint (rightCopy j))),
      gluedFibre D (S.gluing D z (domain_mem z hz))
          (Quotient.mk (D.sourceSetoid (S.gluing D z (domain_mem z hz)))
            ⟨T.posPoint (leftCopy j), h⟩) =
        {⟨T.posPoint (leftCopy j), h⟩, ⟨T.negPoint (rightCopy j), h'⟩}
  branchRel : ∀ z (_ : z ∈ domain), T.Branch → T.Branch → Prop
  branchRel_eq : ∀ z (hz : z ∈ domain),
    branchRel z hz = T.neckRel (S.gluing D z (domain_mem z hz))
  branchRel_equiv : ∀ z (hz : z ∈ domain), Equivalence (branchRel z hz)
  branchRel_origin : ∀ c c' : T.Branch, branchRel (S.lambdaOrigin D) origin_mem c c' ↔ c = c'
  branchRel_block : ∀ z (hz : z ∈ domain) (r : Fin st.blocks) (c c' : T.Branch),
    branchRel z hz c c' → (Dm.fit.InBlock r (T.pieceOf c) ↔ Dm.fit.InBlock r (T.pieceOf c'))

namespace FloerSubcurveGluing
variable {S : FloerSlices u Dm ι} {D : FloerCylinderDeformation T p}

/-- The points of `C_α` lying under the image of the original branch `c`. -/
def onBranch (G : FloerSubcurveGluing S D) (z : S.LambdaCoordinates D) (hz : z ∈ G.domain)
    (c : T.Branch) : Set (D.GluedCurve (S.gluing D z (G.domain_mem z hz))) :=
  {x | ∃ (q : T.Preimage) (hk : D.Kept (S.gluing D z (G.domain_mem z hz)) q), q.1 = c ∧
    Quotient.mk (D.sourceSetoid (S.gluing D z (G.domain_mem z hz))) ⟨q, hk⟩ = x}

/-- The fibre fields assembled into `GluingFibres`. -/
theorem gluingFibres (G : FloerSubcurveGluing S D) (z : S.LambdaCoordinates D)
    (hz : z ∈ G.domain) : D.GluingFibres (S.gluing D z (G.domain_mem z hz)) :=
  ⟨G.fibre_eq_iff z hz, G.fibre_le_two z hz, G.node_fibre z hz, G.mainNode_fibre z hz⟩

/-- A mark is the class of its retained representative, for every proof of retention. -/
theorem mark_eq' (G : FloerSubcurveGluing S D) (z : S.LambdaCoordinates D) (hz : z ∈ G.domain)
    (β : ι) (a : Fin (S.obstructionRanks β))
    (hk : D.Kept (S.gluing D z (G.domain_mem z hz)) (S.movingMark D z β a)) :
    G.mark z hz β a =
      Quotient.mk (D.sourceSetoid (S.gluing D z (G.domain_mem z hz))) ⟨S.movingMark D z β a, hk⟩ :=
  (G.mark_eq z hz β a).choose_spec

/-- The class of every point of the retained block lies in `(C_α)_β`. -/
theorem mem_subcurve_of_mem (G : FloerSubcurveGluing S D) (z : S.LambdaCoordinates D)
    (hz : z ∈ G.domain) (β : ι) (q : T.Preimage)
    (hk : D.Kept (S.gluing D z (G.domain_mem z hz)) q) (hq : q ∈ Dm.fit.subcurve T (S.block β)) :
    Quotient.mk (D.sourceSetoid (S.gluing D z (G.domain_mem z hz))) ⟨q, hk⟩ ∈
      G.subcurve z hz β :=
  (G.subcurve_image z hz β _).mpr ⟨q, hk, hq, rfl⟩

end FloerSubcurveGluing
end Subcurve
end ImplicitAtlas.Full.AN

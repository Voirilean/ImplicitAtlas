import ImplicitAtlas.Specs.Full.AN.Floer.SubcurveContraction
import ImplicitAtlas.Impl.Full.AN.Floer.SubcurveContraction.SubcurveContraction

/-! Pardon, Def. 10.3.2 (iii)–(v) (p. 104), Def. 10.6.1 (p. 108), Prop. 10.3.3 and Prop. 10.6.2
(pp. 108–109), and Appendix C.1.3–C.1.4 (pp. 165, 168): the marked subcurves `(C_α)_β` of the glued
curves together with the contraction of their unstable components, assembled into one object.

`FloerMarkedSubcurve S D` is the sink of the two earlier modules `SubcurveGluing` and
`SubcurveContraction`.  It consists of the marked subcurves `gluing : FloerSubcurveGluing S D` (the
subcurves `(C_α)_β` of the glued quotient `C_α = D.GluedCurve α(z)`, their two block ends, their
`r_β = S.obstructionRanks β` extra marks and the branches of `C_α`) and, on top of them, of
`contraction : FloerSubcurveContraction S D gluing` (which branches are contracted, the stabilized
quotient `((C_α)_β)^st`, and the facts of Prop. 10.3.3 and Prop. 10.6.2).  The public interface is
`subcurve`, `mark`, `contracts`, `stabilized`; all the facts are restated for it.  The canonical
instance `FloerSlices.markedSubcurve` is assembled from the two canonical instances of the earlier
modules, so the premise of Def. 10.6.1 (every unstable branch over the block of `β` is mapped by
`u₀` to a Morse flow line) is its hypothesis `hM`.  No map `φ_β` to a moduli space of marked spheres
and no stability theorem (Lemma 10.3.4, Lemma 10.6.4) is derived. -/

noncomputable section
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

section Marked
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
  {u : FloerSmoothBuilding σ T p γminus γplus} {Dm : FloerMorseDeformation σ.Orbit p u.orbit st}
  {ι : Type} [Fintype ι]

/-- **The marked subcurves of the glued curves with their stabilization** (Pardon Def. 10.3.2 (iii)–(v),
Def. 10.6.1, Prop. 10.3.3, Prop. 10.6.2, C.1.3–C.1.4): the marked subcurves of the glued curve and,
on top of them, the contraction of their unstable components.  See the module docstring. -/
structure FloerMarkedSubcurve (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p) where
  /-- The marked subcurves `(C_α)_β ⊆ C_α` of the glued curve, with their two block ends, their
  `r_β` extra marks and the branches of `C_α`. -/
  gluing : FloerSubcurveGluing S D
  /-- The contraction of the unstable components of `(C_α)_β` (Def. 10.6.1) and the stabilized
  quotient `((C_α)_β)^st` (Prop. 10.6.2). -/
  contraction : FloerSubcurveContraction S D gluing

namespace FloerMarkedSubcurve
variable {S : FloerSlices u Dm ι} {D : FloerCylinderDeformation T p} (C : FloerMarkedSubcurve S D)

/-! #### Parameters -/

/-- The relative neighbourhood of the origin of `LambdaCoordinates` on which the subcurves, the
marks and the contraction are defined. -/
abbrev domain : Set (S.LambdaCoordinates D) := C.gluing.domain

theorem domain_mem (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) : z ∈ S.lambdaDomain D :=
  C.gluing.domain_mem z hz

theorem origin_mem : S.lambdaOrigin D ∈ C.domain := C.gluing.origin_mem

/-- The gluing parameters `α(z)` of the glued curve `C_α` at `z`. -/
abbrev alpha (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) : GluingParams T.nBubble k :=
  S.gluing D z (C.domain_mem z hz)

/-- The gluing is small on the domain. -/
theorem small (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) : D.Small (C.alpha z hz) :=
  C.gluing.small z hz

/-! #### The marked subcurves (Def. 10.3.2 (iii)–(v), C.1.3–C.1.4) -/

/-- `(C_α)_β`: the marked subcurve of the glued curve `C_α = D.GluedCurve α(z)`. -/
abbrev subcurve (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) :
    Set (D.GluedCurve (C.alpha z hz)) := C.gluing.subcurve z hz β

/-- The two marked ends `x⁻_β, x⁺_β` of the block `S.block β`, given by the cut. -/
abbrev endMark (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (s : Fin 2) :
    D.GluedCurve (C.alpha z hz) := C.gluing.endMark z hz β s

/-- The `r_β = S.obstructionRanks β` extra marks of `(C_α)_β`, coming from the reindexing
`S.intersection.index`. -/
abbrev mark (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (a : Fin (S.obstructionRanks β)) :
    D.GluedCurve (C.alpha z hz) := C.gluing.mark z hz β a

/-- The points of `C_α` lying under the original branch `c` of `C₀`. -/
abbrev onBranch (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (c : T.Branch) :
    Set (D.GluedCurve (C.alpha z hz)) := C.gluing.onBranch z hz c

/-- The branches `c`, `c'` of `C₀` joined in `C_α` by nonzero gluing parameters. -/
abbrev branchRel (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) : T.Branch → T.Branch → Prop :=
  C.gluing.branchRel z hz

theorem subcurve_image (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (x : D.GluedCurve (C.alpha z hz)) : x ∈ C.subcurve z hz β ↔
      ∃ (q : T.Preimage) (hk : D.Kept (C.alpha z hz) q), q ∈ Dm.fit.subcurve T (S.block β) ∧
        Quotient.mk (D.sourceSetoid (C.alpha z hz)) ⟨q, hk⟩ = x :=
  C.gluing.subcurve_image z hz β x

/-- The class of every retained point of the block `S.block β` lies on `(C_α)_β`. -/
theorem mem_subcurve_of_mem (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (q : T.Preimage)
    (hk : D.Kept (C.alpha z hz) q) (hq : q ∈ Dm.fit.subcurve T (S.block β)) :
    Quotient.mk (D.sourceSetoid (C.alpha z hz)) ⟨q, hk⟩ ∈ C.subcurve z hz β :=
  C.gluing.mem_subcurve_of_mem z hz β q hk hq

theorem endMark_eq (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (s : Fin 2) :
    C.endMark z hz β s = Dm.blockEndClass D (C.alpha z hz) (C.domain_mem z hz).1 (S.block β) s :=
  C.gluing.endMark_eq z hz β s

theorem mark_eq (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (a : Fin (S.obstructionRanks β)) : ∃ hk : D.Kept (C.alpha z hz) (S.movingMark D z β a),
      C.mark z hz β a = Quotient.mk (D.sourceSetoid (C.alpha z hz)) ⟨S.movingMark D z β a, hk⟩ :=
  C.gluing.mark_eq z hz β a

/-- A mark is the class of its retained representative, for every proof of retention. -/
theorem mark_eq' (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (a : Fin (S.obstructionRanks β)) (hk : D.Kept (C.alpha z hz) (S.movingMark D z β a)) :
    C.mark z hz β a = Quotient.mk (D.sourceSetoid (C.alpha z hz)) ⟨S.movingMark D z β a, hk⟩ :=
  C.gluing.mark_eq' z hz β a hk

theorem endMark_mem (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (s : Fin 2) :
    C.endMark z hz β s ∈ C.subcurve z hz β := C.gluing.endMark_mem z hz β s

theorem mark_mem (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (a : Fin (S.obstructionRanks β)) : C.mark z hz β a ∈ C.subcurve z hz β :=
  C.gluing.mark_mem z hz β a

/-- The extra marks of one `β` are pairwise different (marks of different `β` need not be). -/
theorem mark_injective (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) :
    Function.Injective (C.mark z hz β) := C.gluing.mark_injective z hz β

/-- No extra mark is one of the two ends of its block. -/
theorem mark_ne_endMark (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (a : Fin (S.obstructionRanks β)) (s : Fin 2) : C.mark z hz β a ≠ C.endMark z hz β s :=
  C.gluing.mark_ne_endMark z hz β a s

theorem endMark_injective (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) :
    Function.Injective (C.endMark z hz β) := C.gluing.endMark_injective z hz β

/-- Every extra mark is represented by a smooth (non-nodal, non-end) point of the normalization. -/
theorem mark_smooth (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (a : Fin (S.obstructionRanks β)) : T.IsSmoothPoint (S.movingMark D z β a) :=
  C.gluing.mark_smooth z hz β a

/-- Two retained points have the same image in `C_α` iff they are equal or paired across a neck. -/
theorem fibre_eq_iff (z : S.LambdaCoordinates D) (hz : z ∈ C.domain)
    (x y : {q // D.Kept (C.alpha z hz) q}) :
    Quotient.mk (D.sourceSetoid (C.alpha z hz)) x = Quotient.mk (D.sourceSetoid (C.alpha z hz)) y ↔
      x.val = y.val ∨ D.Partner (C.alpha z hz) x.val y.val := C.gluing.fibre_eq_iff z hz x y

/-- The fibres of the quotient map have at most two points. -/
theorem fibre_le_two (z : S.LambdaCoordinates D) (hz : z ∈ C.domain)
    (x : D.GluedCurve (C.alpha z hz)) :
    (gluedFibre D (C.alpha z hz) x).Finite ∧ (gluedFibre D (C.alpha z hz) x).ncard ≤ 2 :=
  C.gluing.fibre_le_two z hz x

/-- An unresolved bubble node (zero gluing parameter) is still a node, with its two original sides. -/
theorem node_fibre (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (r : Fin T.nBubble)
    (hr : (C.alpha z hz).bubble r = 0) :
    ∃ (h : D.Kept (C.alpha z hz) (T.bubbleNode r 0)) (h' : D.Kept (C.alpha z hz) (T.bubbleNode r 1)),
      gluedFibre D (C.alpha z hz)
          (Quotient.mk (D.sourceSetoid (C.alpha z hz)) ⟨T.bubbleNode r 0, h⟩) =
        {⟨T.bubbleNode r 0, h⟩, ⟨T.bubbleNode r 1, h'⟩} := C.gluing.node_fibre z hz r hr

/-- An unresolved main node (zero cut parameter) is still a node. -/
theorem mainNode_fibre (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (j : Fin (k - 1))
    (hj : (C.alpha z hz).main j = 0) :
    ∃ (h : D.Kept (C.alpha z hz) (T.posPoint (leftCopy j)))
      (h' : D.Kept (C.alpha z hz) (T.negPoint (rightCopy j))),
      gluedFibre D (C.alpha z hz)
          (Quotient.mk (D.sourceSetoid (C.alpha z hz)) ⟨T.posPoint (leftCopy j), h⟩) =
        {⟨T.posPoint (leftCopy j), h⟩, ⟨T.negPoint (rightCopy j), h'⟩} :=
  C.gluing.mainNode_fibre z hz j hj

theorem branchRel_eq (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) :
    C.branchRel z hz = T.neckRel (C.alpha z hz) := C.gluing.branchRel_eq z hz

theorem branchRel_equiv (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) :
    Equivalence (C.branchRel z hz) := C.gluing.branchRel_equiv z hz

/-- At the base point no two different branches are joined. -/
theorem branchRel_origin (c c' : T.Branch) :
    C.branchRel (S.lambdaOrigin D) C.origin_mem c c' ↔ c = c' := C.gluing.branchRel_origin c c'

/-- Branches joined in `C_α` lie over the same block: every `(C_α)_β` is a union of whole branches
of `C_α`. -/
theorem branchRel_block (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (r : Fin st.blocks)
    (c c' : T.Branch) : C.branchRel z hz c c' →
      (Dm.fit.InBlock r (T.pieceOf c) ↔ Dm.fit.InBlock r (T.pieceOf c')) :=
  C.gluing.branchRel_block z hz r c c'

/-! #### The contraction and the stabilized quotient (Def. 10.6.1, Prop. 10.3.3, Prop. 10.6.2) -/

/-- Def. 10.6.1: the branch `c` of `C_α` lies under a contracted component of `(C_α)_β`. -/
abbrev contracts (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) : T.Branch → Prop :=
  C.contraction.contracts z hz β

/-- `((C_α)_β)^st`: the stabilized quotient of `(C_α)_β`. -/
abbrev stabilized (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) : Type :=
  C.contraction.stabilized z hz β

/-- The contraction map `(C_α)_β → ((C_α)_β)^st`. -/
abbrev quot (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) :
    ↥(C.subcurve z hz β) → C.stabilized z hz β := C.contraction.quot z hz β

/-- The premise of Def. 10.6.1: the unstable branches over the block of `β` are mapped by `u₀` to
Morse flow lines (`u₀` does not depend on the angle on the main cylinder). -/
theorem morse_of_unstable (C : FloerMarkedSubcurve S D) (β : ι) (c : T.Branch) (hb : Dm.fit.InBlock (S.block β) (T.pieceOf c))
    (hu : S.unstable β c) : u.IsMorseMain c := C.contraction.morse_of_unstable β c hb hu

/-- Contraction is a property of the branch of `C_α`, not of the original branch of `C₀`. -/
theorem contracts_class (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (c c' : T.Branch)
    (h : C.branchRel z hz c c') : C.contracts z hz β c ↔ C.contracts z hz β c' :=
  C.contraction.contracts_class z hz β c c' h

/-- At the base point exactly the unstable branches are contracted (Def. 10.6.1). -/
theorem contracts_origin (β : ι) (c : T.Branch) :
    C.contracts (S.lambdaOrigin D) C.origin_mem β c ↔ S.unstable β c :=
  C.contraction.contracts_origin β c

/-- C.1.4: a nearby branch is contracted iff each of its original constituent branches is
contracted at the base point. -/
theorem contracts_iff (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (c : T.Branch) :
    C.contracts z hz β c ↔ ∀ c', C.branchRel z hz c c' →
      C.contracts (S.lambdaOrigin D) C.origin_mem β c' := C.contraction.contracts_iff z hz β c

/-- The explicit meaning of the contraction: a branch of `C_α` is contracted iff every original
branch joined to it by nonzero gluing parameters is unstable at the base point. -/
theorem contracts_iff_unstable (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (c : T.Branch) : C.contracts z hz β c ↔ ∀ c', C.branchRel z hz c c' → S.unstable β c' := by
  rw [C.contracts_iff z hz β c]
  exact forall_congr' fun c' => imp_congr_right fun _ => C.contracts_origin β c'

/-- Prop. 10.3.3: if nothing is unstable, nothing is contracted. -/
theorem no_contraction (h : ∀ (β : ι) (c : T.Branch), ¬ S.unstable β c) (z : S.LambdaCoordinates D)
    (hz : z ∈ C.domain) (β : ι) (c : T.Branch) : ¬ C.contracts z hz β c :=
  C.contraction.no_contraction h z hz β c

/-- The quotient map is constant on the points of a contracted branch. -/
theorem quot_constant (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (c : T.Branch)
    (hc : C.contracts z hz β c) (x x' : ↥(C.subcurve z hz β))
    (hx : (x : D.GluedCurve (C.alpha z hz)) ∈ C.onBranch z hz c)
    (hx' : (x' : D.GluedCurve (C.alpha z hz)) ∈ C.onBranch z hz c) : C.quot z hz β x = C.quot z hz β x' :=
  C.contraction.quot_constant z hz β c hc x x' hx hx'

/-- The `r_β` extra marks stay pairwise different after the contraction. -/
theorem mark_descends (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) : Function.Injective
    (fun a : Fin (S.obstructionRanks β) => C.quot z hz β ⟨C.mark z hz β a, C.mark_mem z hz β a⟩) :=
  C.contraction.mark_descends z hz β

/-- The two marked ends of the block stay different after the contraction. -/
theorem endMark_descends (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) :
    C.quot z hz β ⟨C.endMark z hz β 0, C.endMark_mem z hz β 0⟩ ≠
      C.quot z hz β ⟨C.endMark z hz β 1, C.endMark_mem z hz β 1⟩ :=
  C.contraction.endMark_descends z hz β

/-- Prop. 10.3.3 case: without contracted branches the quotient is the subcurve itself. -/
theorem stabilized_equiv (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (h : ∀ c : T.Branch, ¬ C.contracts z hz β c) :
    Nonempty (↥(C.subcurve z hz β) ≃ C.stabilized z hz β) :=
  C.contraction.stabilized_equiv z hz β h

/-! #### Consequences of the assembly -/

/-- Prop. 10.3.3: if nothing is unstable, the stabilized quotient is `(C_α)_β` itself. -/
theorem stabilized_equiv_of_no_unstable (h : ∀ (β : ι) (c : T.Branch), ¬ S.unstable β c)
    (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) :
    Nonempty (↥(C.subcurve z hz β) ≃ C.stabilized z hz β) :=
  C.stabilized_equiv z hz β (C.no_contraction h z hz β)

/-- Every retained point of a branch of the block `S.block β` lies on `(C_α)_β`. -/
theorem onBranch_subset (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) (c : T.Branch)
    (hb : Dm.fit.InBlock (S.block β) (T.pieceOf c)) : C.onBranch z hz c ⊆ C.subcurve z hz β := by
  intro x hx
  obtain ⟨q, hk, hq1, hqx⟩ := hx
  have hq : q ∈ Dm.fit.subcurve T (S.block β) := by
    show Dm.fit.InBlock (S.block β) (T.pieceOf q.1)
    rw [hq1]; exact hb
  rw [← hqx]
  exact C.mem_subcurve_of_mem z hz β q hk hq

/-- `(C_α)_β` is nonempty: it contains its two ends. -/
theorem nonempty_subcurve (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) :
    Nonempty ↥(C.subcurve z hz β) := ⟨⟨C.endMark z hz β 0, C.endMark_mem z hz β 0⟩⟩

/-- `((C_α)_β)^st` is nonempty. -/
theorem nonempty_stabilized (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι) :
    Nonempty (C.stabilized z hz β) :=
  ⟨C.quot z hz β ⟨C.endMark z hz β 0, C.endMark_mem z hz β 0⟩⟩

/-- No extra mark lies under a contracted branch: a branch carrying an extra mark is stable, and so
is the main branch of its piece (`not_unstable_of_mark`). -/
theorem mark_not_onBranch (z : S.LambdaCoordinates D) (hz : z ∈ C.domain) (β : ι)
    (a : Fin (S.obstructionRanks β)) (c : T.Branch) (hc : C.contracts z hz β c) :
    C.mark z hz β a ∉ C.onBranch z hz c := by
  intro hx
  exact mark_not_contracted C.contraction.morse_of_unstable z hz β a c
    ((C.contracts_iff_unstable z hz β c).mp hc) hx

end FloerMarkedSubcurve

/-! #### The canonical instance -/

namespace FloerSlices
variable (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p)
  (hM : ∀ (β : ι) (c : T.Branch), Dm.fit.InBlock (S.block β) (T.pieceOf c) →
    S.unstable β c → u.IsMorseMain c)

/-- **The canonical marked subcurves with their stabilization** (Pardon C.1.4, Def. 10.6.1,
Prop. 10.6.2): assembled from the canonical instances `FloerSlices.subcurveGluing` and
`FloerSlices.subcurveContraction` of the two earlier modules.  The hypothesis `hM` is the premise of
Def. 10.6.1: every unstable branch over the block of `β` is mapped by `u₀` to a Morse flow line. -/
def markedSubcurve : FloerMarkedSubcurve S D where
  gluing := S.subcurveGluing D
  contraction := S.subcurveContraction D (S.subcurveGluing D) hM

variable {S D}

theorem markedSubcurve_gluing : (S.markedSubcurve D hM).gluing = S.subcurveGluing D := rfl

theorem markedSubcurve_contraction :
    (S.markedSubcurve D hM).contraction = S.subcurveContraction D (S.subcurveGluing D) hM := rfl

/-- The domain of the canonical marked subcurves is the set of parameters in `MarkRegion`
(small gluing, extra marks smooth, retained, separated and unpaired). -/
theorem markedSubcurve_domain : (S.markedSubcurve D hM).domain = {z | S.MarkRegion D z} := rfl

/-- The gluing parameters of the canonical instance. -/
theorem markedSubcurve_alpha (z : S.LambdaCoordinates D) (hz : z ∈ (S.markedSubcurve D hM).domain) :
    (S.markedSubcurve D hM).alpha z hz = S.gluing D z (hz : S.MarkRegion D z).mem := rfl

/-- The extra marks of the canonical instance are the classes of the reindexed moving points. -/
theorem markedSubcurve_mark (z : S.LambdaCoordinates D) (hz : z ∈ (S.markedSubcurve D hM).domain)
    (β : ι) (a : Fin (S.obstructionRanks β)) :
    (S.markedSubcurve D hM).mark z hz β a =
      Quotient.mk (D.sourceSetoid (S.gluing D z (hz : S.MarkRegion D z).mem))
        ⟨S.movingMark D z β a, (hz : S.MarkRegion D z).kept β a⟩ := rfl

/-- The branches of the canonical instance are joined by the gluing parameters `α(z)`. -/
theorem markedSubcurve_branchRel (z : S.LambdaCoordinates D)
    (hz : z ∈ (S.markedSubcurve D hM).domain) :
    (S.markedSubcurve D hM).branchRel z hz = T.neckRel (S.gluing D z (hz : S.MarkRegion D z).mem) :=
  rfl

/-- In the canonical instance a branch is contracted iff all the original branches joined to it
by nonzero gluing parameters are unstable. -/
theorem markedSubcurve_contracts (z : S.LambdaCoordinates D)
    (hz : z ∈ (S.markedSubcurve D hM).domain) (β : ι) (c : T.Branch) :
    (S.markedSubcurve D hM).contracts z hz β c ↔
      ∀ c', T.neckRel (S.gluing D z (hz : S.MarkRegion D z).mem) c c' → S.unstable β c' := by
  rw [(S.markedSubcurve D hM).contracts_iff_unstable z hz β c, markedSubcurve_branchRel]

/-- The stabilized quotient of the canonical instance is the quotient by the equivalence relation
generated by "both points lie under one contracted branch". -/
theorem markedSubcurve_stabilized (z : S.LambdaCoordinates D)
    (hz : z ∈ (S.markedSubcurve D hM).domain) (β : ι) :
    (S.markedSubcurve D hM).stabilized z hz β =
      Quotient (contractSetoid S D (S.subcurveGluing D) z hz β) := rfl

/-- The contraction map of the canonical instance is the quotient map. -/
theorem markedSubcurve_quot (z : S.LambdaCoordinates D) (hz : z ∈ (S.markedSubcurve D hM).domain)
    (β : ι) :
    (S.markedSubcurve D hM).quot z hz β = Quotient.mk (contractSetoid S D (S.subcurveGluing D) z hz β) :=
  rfl

end FloerSlices
end Marked
end ImplicitAtlas.Full.AN
end
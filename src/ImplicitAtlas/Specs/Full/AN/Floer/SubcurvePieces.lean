import ImplicitAtlas.Specs.Full.AN.Floer.FloerObstruction

/-! Pardon, Def. 10.3.2 and C.1.3–4. The two parts of the gluing relation,
its fibres and the ordered block of components. -/
noncomputable section
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

variable {n k : ℕ} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
  (D : FloerCylinderDeformation T p) (α : GluingParams T.nBubble k)

def gluedFibre (x : D.GluedCurve α) : Set {q // D.Kept α q} :=
  {q | Quotient.mk (D.sourceSetoid α) q = x}

namespace FloerCylinderDeformation

def bubblePair (x z : T.Preimage) : Prop :=
  (∃ r, α.bubble r = 0 ∧ x = T.bubbleNode r 0 ∧ z = T.bubbleNode r 1) ∨
  (∃ r, ∃ q ∈ bubbleTruncated (α.bubble r),
    x = ((T.bubbleNode r 0).1, D.bubbleEnd r 0 q) ∧
    z = ((T.bubbleNode r 1).1, D.bubbleEnd r 1 (bubbleGlue (α.bubble r) q)))

def mainPair (x z : T.Preimage) : Prop :=
  (∃ i, α.main i = 0 ∧ x = T.posPoint (leftCopy i) ∧ z = T.negPoint (rightCopy i)) ∨
  (∃ i, x.1 = T.main (leftCopy i) ∧ z.1 = T.main (rightCopy i) ∧
    x.2 ∈ T.retainedDomain D.bubbleEnd D.N α x.1 ∧
    z.2 ∈ T.retainedDomain D.bubbleEnd D.N α z.1 ∧
    T.cylinder (leftCopy i) x.1 x.2 ∈ mainTruncated (α.main i) D.N ∧
    mainGlue (α.main i) (T.cylinder (leftCopy i) x.1 x.2) = T.cylinder (rightCopy i) z.1 z.2)

theorem identification_iff_pair (x z : T.Preimage) :
    D.Identification α x z ↔ D.bubblePair α x z ∨ D.mainPair α x z := by
  constructor
  · rintro (b | m | b | m)
    · exact Or.inl (Or.inl b)
    · exact Or.inr (Or.inl m)
    · exact Or.inl (Or.inr b)
    · exact Or.inr (Or.inr m)
  · rintro ((b | b) | (m | m))
    · exact Or.inl b
    · exact Or.inr (Or.inr (Or.inl b))
    · exact Or.inr (Or.inl m)
    · exact Or.inr (Or.inr (Or.inr m))

def BubblePartner (x y : T.Preimage) := D.bubblePair α x y ∨ D.bubblePair α y x

def MainPartner (x y : T.Preimage) := D.mainPair α x y ∨ D.mainPair α y x

def Partner (x y : T.Preimage) := D.Identification α x y ∨ D.Identification α y x

theorem partner_iff (x y : T.Preimage) :
    D.Partner α x y ↔ D.BubblePartner α x y ∨ D.MainPartner α x y := by
  unfold Partner BubblePartner MainPartner
  rw [identification_iff_pair, identification_iff_pair]
  tauto

/-- Each bubble pairing is confined to its two disjoint disks. -/
structure BubbleMatching : Prop where
  inside : ∀ {x y}, D.BubblePartner α x y → ∃ e, x ∈ bubbleDisk T D.bubbleEnd e
  unique : ∀ {x y z}, D.BubblePartner α x y → D.BubblePartner α x z → y = z

/-- Each main pairing lies outside all bubble disks. -/
structure MainMatching : Prop where
  outside : ∀ {x y}, D.MainPartner α x y → ∀ e, x ∉ bubbleDisk T D.bubbleEnd e
  unique : ∀ {x y z}, D.MainPartner α x y → D.MainPartner α x z → y = z

theorem partner_unique (hb : D.BubbleMatching α) (hm : D.MainMatching α)
    {x y z : T.Preimage} (h : D.Partner α x y) (h' : D.Partner α x z) : y = z := by
  rcases (D.partner_iff α x y).mp h with b | m <;>
    rcases (D.partner_iff α x z).mp h' with b' | m'
  · exact hb.unique b b'
  · obtain ⟨e, he⟩ := hb.inside b
    exact (hm.outside m' e he).elim
  · obtain ⟨e, he⟩ := hb.inside b'
    exact (hm.outside m e he).elim
  · exact hm.unique m m'

/-- The fibre descriptions include existence of both retained representatives. -/
structure GluingFibres : Prop where
  eq_iff : ∀ x y : {q // D.Kept α q},
    Quotient.mk (D.sourceSetoid α) x = Quotient.mk (D.sourceSetoid α) y ↔
      x.val = y.val ∨ D.Partner α x.val y.val
  le_two : ∀ x, (gluedFibre D α x).Finite ∧ (gluedFibre D α x).ncard ≤ 2
  node : ∀ r, α.bubble r = 0 →
    ∃ (h : D.Kept α (T.bubbleNode r 0)) (h' : D.Kept α (T.bubbleNode r 1)),
      gluedFibre D α (Quotient.mk (D.sourceSetoid α) ⟨T.bubbleNode r 0, h⟩) =
        {⟨T.bubbleNode r 0, h⟩, ⟨T.bubbleNode r 1, h'⟩}
  mainNode : ∀ j, α.main j = 0 →
    ∃ (h : D.Kept α (T.posPoint (leftCopy j))) (h' : D.Kept α (T.negPoint (rightCopy j))),
      gluedFibre D α (Quotient.mk (D.sourceSetoid α) ⟨T.posPoint (leftCopy j), h⟩) =
        {⟨T.posPoint (leftCopy j), h⟩, ⟨T.negPoint (rightCopy j), h'⟩}

end FloerCylinderDeformation

namespace FloerCylinderTree
variable (T : FloerCylinderTree k) (a : GluingParams T.nBubble k)

/-- Only nonzero parameters join entire branches. A zero parameter
identifies a pair of points without merging their two components. -/
def neckEdge (c c' : T.Branch) : Prop :=
  (∃ r, a.bubble r ≠ 0 ∧ c = (T.bubbleNode r 0).1 ∧ c' = (T.bubbleNode r 1).1) ∨
  (∃ j, a.main j ≠ 0 ∧ c = T.main (leftCopy j) ∧ c' = T.main (rightCopy j))

def neckRel : T.Branch → T.Branch → Prop := Relation.EqvGen (T.neckEdge a)

theorem neckRel_equiv : Equivalence (T.neckRel a) :=
  ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

theorem neckRel_zero (hb : a.bubble = 0) (hm : a.main = 0) (x y : T.Branch) :
    T.neckRel a x y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ (T.neckRel_equiv a).refl x⟩
  induction h with
  | rel _ _ h => simp [neckEdge, hb, hm] at h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
end FloerCylinderTree

namespace FloerMorseDeformation
variable {Orbit : Fin (n+1) → Type} {γ : ∀ i : Fin (k+1), Orbit (p.vertex i)}
  {st : FloerStratum n Orbit} (F : FloerMorseDeformation Orbit p γ st)

theorem cut_not_crossed (ha : α.main ∈ F.breakParams) (j : Fin (k-1))
    (hj : α.main j ≠ 0) (r : Fin (st.blocks+1)) :
    (F.fit.cut r).val ≠ j.val + 1 := by
  intro he
  apply hj
  apply ha.2 j
  refine ⟨r, ?_, ?_, he⟩
  · rintro rfl
    rw [F.fit.cut_first] at he
    simp at he
  · rintro rfl
    rw [F.fit.cut_last, Fin.val_last] at he
    omega

theorem neckRel_block (ha : α.main ∈ F.breakParams) (r : Fin st.blocks)
    {x y : T.Branch} (h : T.neckRel α x y) :
    F.fit.InBlock r (T.pieceOf x) ↔ F.fit.InBlock r (T.pieceOf y) := by
  induction h with
  | rel _ _ h =>
    rcases h with ⟨i, _, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · rw [T.bubbleNode_piece i]
    · rw [T.main_piece, T.main_piece]
      have h₁ := F.cut_not_crossed α ha j hj r.castSucc
      have h₂ := F.cut_not_crossed α ha j hj r.succ
      simp only [FloerStratumFit.InBlock, leftCopy, rightCopy]
      omega
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem cut_lt (r : Fin st.blocks) : (F.fit.cut r.castSucc).val < (F.fit.cut r.succ).val :=
  F.fit.cut_strictMono (Fin.castSucc_lt_succ r)

def firstPiece (r : Fin st.blocks) : Fin k :=
  ⟨(F.fit.cut r.castSucc).val, by have := F.cut_lt r; have := (F.fit.cut r.succ).isLt; omega⟩

def lastPiece (r : Fin st.blocks) : Fin k :=
  ⟨(F.fit.cut r.succ).val - 1, by have hl := F.cut_lt r; have := (F.fit.cut r.succ).isLt; omega⟩

def blockEnd (A : FloerCylinderTree k) (r : Fin st.blocks) (s : Fin 2) : A.Preimage :=
  if s = 0 then A.negPoint (F.firstPiece r) else A.posPoint (F.lastPiece r)

theorem blockEnd_mem (r : Fin st.blocks) (s : Fin 2) :
    F.blockEnd T r s ∈ F.fit.subcurve T r := by
  have hl := F.cut_lt r
  change F.fit.InBlock r (T.pieceOf (F.blockEnd T r s).1)
  unfold blockEnd
  split <;> simp only [FloerCylinderTree.negPoint, FloerCylinderTree.posPoint,
    FloerCylinderTree.main_piece, FloerStratumFit.InBlock, firstPiece, lastPiece] <;> omega

theorem blockEnd_kept (ha : α.main ∈ F.breakParams) (r : Fin st.blocks) (s : Fin 2) :
    D.Kept α (F.blockEnd T r s) := by
  have hl := F.cut_lt r
  unfold blockEnd
  split
  · refine Or.inr (Or.inl ⟨F.firstPiece r, rfl, ?_⟩)
    intro j hj
    by_contra h
    exact F.cut_not_crossed α ha j h r.castSucc (congrArg Fin.val hj.symm)
  · refine Or.inr (Or.inr ⟨F.lastPiece r, rfl, ?_⟩)
    intro j hj
    by_contra h
    apply F.cut_not_crossed α ha j h r.succ
    have hv := congrArg Fin.val hj
    simp only [leftCopy, lastPiece] at hv
    omega

def blockEndClass (ha : α.main ∈ F.breakParams) (r : Fin st.blocks) (s : Fin 2) :
    D.GluedCurve α :=
  Quotient.mk (D.sourceSetoid α) ⟨F.blockEnd T r s, F.blockEnd_kept D α ha r s⟩

end FloerMorseDeformation

namespace FloerSlices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
  {u : FloerSmoothBuilding σ T p γminus γplus} {Dm : FloerMorseDeformation σ.Orbit p u.orbit st}
  {ι : Type} [Fintype ι] (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p)

/-- Relative parameter range for the marked subcurves, C.1.4. Require distinct
marks not to form a pair in one neck. A single mark may lie in the neck.
No disjointness between different thickenings is imposed. -/
structure MarkRegion (z : S.LambdaCoordinates D) : Prop where
  mem : z ∈ S.lambdaDomain D
  small : D.Small (S.gluing D z mem)
  smooth : ∀ β a, T.IsSmoothPoint (S.movingMark D z β a)
  kept : ∀ β a, D.Kept (S.gluing D z mem) (S.movingMark D z β a)
  separate : ∀ β, Function.Injective (S.movingMark D z β)
  unpaired : ∀ β a b, a ≠ b →
    ¬D.Partner (S.gluing D z mem) (S.movingMark D z β a) (S.movingMark D z β b)

theorem movingMark_mem (z : S.LambdaCoordinates D) (β : ι) (a : Fin (S.obstructionRanks β)) :
    S.movingMark D z β a ∈ Dm.fit.subcurve T (S.block β) :=
  S.intersection.point_mem β a

def markClass (z : S.LambdaCoordinates D) (h : S.MarkRegion D z) (β : ι)
    (a : Fin (S.obstructionRanks β)) : D.GluedCurve (S.gluing D z h.mem) :=
  Quotient.mk _ ⟨S.movingMark D z β a, h.kept β a⟩

theorem markClass_injective (z : S.LambdaCoordinates D) (h : S.MarkRegion D z)
    (hf : D.GluingFibres (S.gluing D z h.mem)) (β : ι) :
    Function.Injective (S.markClass D z h β) := by
  intro a b hab
  rcases (hf.eq_iff ⟨_, h.kept β a⟩ ⟨_, h.kept β b⟩).mp hab with heq | he
  · exact h.separate β heq
  · exact Classical.byContradiction fun hn => h.unpaired β a b hn he


theorem markRegion_origin : S.MarkRegion D (S.lambdaOrigin D) := by
  have smooth : ∀ β a, T.IsSmoothPoint (S.movingMark D (S.lambdaOrigin D) β a) := by
    intro β a
    rw [movingMark_origin]
    exact S.intersection.point_smooth β a
  have zero : ∀ i, (S.gluing D (S.lambdaOrigin D) (S.lambdaOrigin_mem D)).main i = 0 :=
    fun _ => rfl
  have zerob : ∀ r, (S.gluing D (S.lambdaOrigin D) (S.lambdaOrigin_mem D)).bubble r = 0 :=
    fun _ => rfl
  refine ⟨S.lambdaOrigin_mem D, ⟨?_, ?_⟩, smooth, ?_, ?_, ?_⟩
  · exact fun r h => (h (zerob r)).elim
  · intro i hi
    rw [zero] at hi
    exact (lt_irrefl _ hi).elim
  · intro β a
    refine Or.inl ⟨⟨?_, ?_⟩, ?_⟩
    · intro e _ he
      exact he.1 (zerob _)
    · exact (T.mem_cylinderDomain_iff _ _ rfl _).mpr (smooth β a).1
    · intro j hj
      rw [zero] at hj
      exact (lt_irrefl _ hj).elim
  · intro β a b h
    rw [movingMark_origin, movingMark_origin] at h
    exact S.intersection.point_injective β h
  · intro β a b _
    have hpair : ∀ a b, ¬D.Identification (S.gluing D (S.lambdaOrigin D) (S.lambdaOrigin_mem D))
        (S.movingMark D (S.lambdaOrigin D) β a) (S.movingMark D (S.lambdaOrigin D) β b) := by
      intro i j h
      rcases h with ⟨r, _, e, _⟩ | ⟨k', _, e, _⟩ | ⟨r, q, hq, _⟩ |
        ⟨k', _, _, _, _, hp, _⟩
      · exact (smooth β i).2 r 0 e
      · have hs := (smooth β i).1
        rw [e] at hs
        simp [FloerCylinderTree.puncturedNorm, FloerCylinderTree.posPoint, T.main_piece] at hs
      · exact hq.1 (zerob _)
      · exact (ne_of_gt hp.1) (zero _)
    exact fun h => h.elim (hpair a b) (hpair b a)

end FloerSlices
end ImplicitAtlas.Full.AN

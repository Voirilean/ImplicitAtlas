import ImplicitAtlas.Impl.Full.DM.ForgetStabilize.Basic

/-!
## Forgetting and stabilizing (Pardon §§9.1–2 and (B.1.9))

The coarse forgetful morphism contracts unstable components. The different
operation of replacing auxiliary sections in a chart keeps the actual fibre.
-/
noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.DM
open GW

variable {g n r ℓ : ℕ}

def stableRange (g n : ℕ) : Prop := 2 * g + n > 2

theorem twoEndedRange : ¬ stableRange 0 2 := by unfold stableRange; decide

/-- The uncontracted domain in §10.2 requires no stable two-pointed sphere. -/
def twoEndedDomain (A : MarkedCurve 0 (2+r)) : MarkedCurve 0 2 := dropAux A

/-- Special points counted on the normalization: each side of a self-node
counts separately. Only the labels still present count. -/
def specialOn (A : MarkedCurve g n) (K : ConnectedComponents A.curve.N) :
    Set A.curve.N :=
  {x | ConnectedComponents.mk x = K ∧
    (x ∈ A.curve.branchPoints ∨ A.curve.ν x ∈ Set.range A.mark)}

def unstableRational (A : MarkedCurve g n) (K : ConnectedComponents A.curve.N) : Prop :=
  A.curve.componentGenus K = 0 ∧ (specialOn A K).Finite ∧ (specialOn A K).ncard ≤ 2

/-- An elementary contraction collapses exactly one unstable rational component,
with a biholomorphism on the surviving normalization. The quotient condition
includes the attachment points and creates a node for a rational bridge. -/
def ContractsOne (A B : MarkedCurve g n) (p : A.curve.C → B.curve.C) : Prop :=
  Topology.IsQuotientMap p ∧ (∀ i, p (A.mark i) = B.mark i) ∧
    ∃ K : ConnectedComponents A.curve.N, unstableRational A K ∧
      let E := {x : A.curve.N | ConnectedComponents.mk x = K}
      (∀ x y, p x = p y ↔ x = y ∨ (x ∈ A.curve.ν '' E ∧ y ∈ A.curve.ν '' E)) ∧
      ∃ (f : A.curve.N → B.curve.N) (j : B.curve.N → A.curve.N),
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f Eᶜ ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j ∧
        (∀ y, j y ∈ Eᶜ ∧ f (j y) = y) ∧
        (∀ x ∈ Eᶜ, j (f x) = x ∧ B.curve.ν (f x) = p (A.curve.ν x))

/-- Recompute stability after each contraction. The final change of representative
is a marked isomorphism, also accounting for a zero-step contraction. -/
inductive Contraction : (A B : MarkedCurve g n) → (A.curve.C → B.curve.C) → Prop
  | iso {A B} (e : MarkedCurve.Iso A B) : Contraction A B e.hom
  | step {A B D} {p : A.curve.C → B.curve.C} {q : B.curve.C → D.curve.C}
      (hp : ContractsOne A B p) (hq : Contraction B D q) : Contraction A D (q ∘ p)

theorem Contraction.marks {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C}
    (h : Contraction A B p) (i : Fin n) : p (A.mark i) = B.mark i := by
  induction h with
  | iso e => exact e.hom_mark i
  | step hp _ ih => rw [Function.comp_apply, hp.2.1, ih]

theorem Contraction.onto {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C}
    (h : Contraction A B p) : Function.Surjective p := by
  induction h with
  | iso e => exact e.hom.surjective
  | step hp _ ih => exact ih.comp hp.1.surjective

/-- The pointwise contraction underlying a stable family after forgetting r labels. -/
structure Stabilization (A : MarkedCurve g (n+r)) where
  range_ok : stableRange g n
  target : StableMarked g n
  contract : A.curve.C → target.val.curve.C
  contracts : Contraction (dropAux (n := n) A) target.val contract

theorem Stabilization.retains {A : MarkedCurve g (n+r)} (s : Stabilization (n := n) (r := r) A) :
    retained (n := n) (r := r) (A.mark ∘ finSumFinEquiv) s.contract = s.target.val.mark := by
  funext i
  exact s.contracts.marks i

/-- A family over S, with actual total spaces, not fibres modulo automorphisms. -/
structure CurveFamily (g n : ℕ) (S : Type) [TopologicalSpace S] where
  obj : S → MarkedCurve g n
  space : TopologicalSpace (Σ s : S, (obj s).curve.C)
  proj_cont : @Continuous _ _ space _ Sigma.fst
  fibre_top : ∀ s, @Topology.IsEmbedding _ _ _ space (Sigma.mk (β := fun t => (obj t).curve.C) s)
  sections : ∀ i, @Continuous _ _ _ space (fun s => Sigma.mk (β := fun t => (obj t).curve.C) s ((obj s).mark i))

variable {S : Type} [TopologicalSpace S]

structure FamilyStabilization (A : CurveFamily g (n+r) S) where
  stab : ∀ s, Stabilization (n := n) (r := r) (A.obj s)
  result : CurveFamily g n S
  fibre_eq : ∀ s, result.obj s = (stab s).target.val
  continuous_map : @Continuous _ _ A.space result.space (fun z =>
    ⟨z.1, Equiv.cast (congrArg (fun a : MarkedCurve g n => a.curve.C) (fibre_eq z.1).symm)
      ((stab z.1).contract z.2)⟩)

/-- The graph of the forgetful map on the auxiliary quotient. -/
def ForgetGraph (x : AuxiliaryQuotient g n r) (y : StableClasses g n) : Prop :=
  ∃ (A : StableMarked g (n+r)) (s : Stabilization (n := n) (r := r) A.val),
    auxiliaryClass A = x ∧ DMcoarsePoint _ s.target = y

def ForgetStabilizeStatement (g n r : ℕ) : Prop :=
  stableRange g n →
    (∀ x : AuxiliaryQuotient g n r, ∃! y, ForgetGraph x y) ∧
    ∀ (A : StableMarked g (n+r)), ∃ s : Stabilization (n := n) (r := r) A.val,
      ∀ t : Stabilization (n := n) (r := r) A.val,
        ∃! e : MarkedCurve.Iso s.target.val t.target.val, e.hom ∘ s.contract = t.contract

/-- Def. 9.1.1: retain the image of the forgotten section, even when it
lands on a node or on another mark. -/
def lastImage (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val) :
    UniversalCurve (markedRelation g n) :=
  ⟨s.target, s.contract (A.val.mark (Fin.last n))⟩

def UniversalProjectionStatement (g n : ℕ) : Prop :=
  stableRange g n →
  ∃ e : StableClasses g (n+1) ≃ Quotient (UniversalCurve.setoid (markedRelation g n)),
    ∀ A : StableMarked g (n+1),
      Nonempty (Stabilization (n := n) (r := 1) A.val) ∧
      ∀ s : Stabilization (n := n) (r := 1) A.val,
        e (DMcoarsePoint _ A) = Quotient.mk _ (lastImage A s) ∧
        UniversalCurve.coarseProjQuot _ (e (DMcoarsePoint _ A)) = DMcoarsePoint _ s.target

theorem chartProjection {P : OrbifoldChart (markedRelation g n)}
    (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val)
    (z : P.total) (h : P.toUniversal z = lastImage A s) :
    P.classOf (Quotient.mk _ (P.proj z)) = DMcoarsePoint _ s.target := by
  rw [← P.toUniversal_coarse z, h]
  rfl

/-! ### The pointed lift (B.1.9) -/

/-- A local section at the specified point, unique as a germ. -/
def UniqueLocalLift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (π : X → Y) (x : X) : Prop :=
  ∃ (U : Set Y) (s : Y → X), IsOpen U ∧ π x ∈ U ∧ ContinuousOn s U ∧
    s (π x) = x ∧ (∀ y ∈ U, π (s y) = y) ∧
    ∀ (V : Set Y) (t : Y → X), IsOpen V → π x ∈ V → ContinuousOn t V →
      t (π x) = x → (∀ y ∈ V, π (t y) = y) →
      ∃ W : Set Y, IsOpen W ∧ π x ∈ W ∧ W ⊆ U ∩ V ∧ Set.EqOn s t W

theorem uniqueLocalLift_of_etale {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (h : IsLocalHomeomorph π) (x : X) : UniqueLocalLift π x := by
  obtain ⟨e, hx, rfl⟩ := h x
  refine ⟨e.target, e.symm, e.open_target, e.map_source hx, e.continuousOn_symm,
    e.left_inv hx, fun _ hy => e.right_inv hy, ?_⟩
  intro V t hv hy ht he hright
  have hc : ContinuousAt t (e x) := ht.continuousAt (hv.mem_nhds hy)
  have hm : t (e x) ∈ e.source := he.symm ▸ hx
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx))
      (Filter.inter_mem (hv.mem_nhds hy) (hc (e.open_source.mem_nhds hm))))
  refine ⟨W, ho, hw, fun y h => ⟨(hW h).1, (hW h).2.1⟩, ?_⟩
  intro y h
  exact (congrArg (fun z => e.symm z) (hright y (hW h).2.1)).symm.trans
    (e.left_inv (hW h).2.2)

/-- Replace the last ℓ labels by y, checking distinctness and the node
condition after the old auxiliary labels have been erased. -/
def newLabels (A : MarkedCurve g (n+ℓ)) (y : Fin r → A.curve.C) :
    Fin (n+r) → A.curve.C :=
  Sum.elim (dropAux (n := n) A).mark y ∘ finSumFinEquiv.symm

def remarkCurve (A : MarkedCurve g (n+ℓ)) (y : Fin r → A.curve.C)
    (hy : legalMarks A.curve.ν (newLabels (n := n) (ℓ := ℓ) A y)) :
    MarkedCurve g (n+r) :=
  ⟨A.curve, newLabels (n := n) (ℓ := ℓ) A y, hy, A.genus_eq⟩

theorem remarkCurve_old (A : MarkedCurve g (n+ℓ)) (y : Fin r → A.curve.C)
    (hy : legalMarks A.curve.ν (newLabels (n := n) (ℓ := ℓ) A y)) (i : Fin n) :
    (remarkCurve (n := n) (ℓ := ℓ) A y hy).mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin r)) =
      A.mark (Fin.castAdd ℓ i) := by
  simp [remarkCurve, newLabels, dropAux]

theorem remarkCurve_new (A : MarkedCurve g (n+ℓ)) (y : Fin r → A.curve.C)
    (hy : legalMarks A.curve.ν (newLabels (n := n) (ℓ := ℓ) A y)) (j : Fin r) :
    (remarkCurve (n := n) (ℓ := ℓ) A y hy).mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin r)) =
      y j := by
  simp [remarkCurve, newLabels]

abbrev DMChart (g n : ℕ) := OrbifoldChart (markedRelation g n)

/-- The r-fold fibre product over the source chart, including the base when r=0. -/
abbrev LabelParameters (P : DMChart g (n+ℓ)) (r : ℕ) :=
  Σ m : P.M, Fin r → (P.fibre m).val.curve.C

/-- Total-space realization of a point on an actual chart fibre (footnote 32). -/
def inFamily {k : ℕ} {P : DMChart g k} {L : P.EquivariantLift}
    (F : PullbackFamily P L) (m : P.M) (x : (P.fibre m).val.curve.C) : F.C :=
  ((F.fibreEquiv m).symm x).val

variable {P : DMChart g (n+ℓ)} {Q : DMChart g (n+r)}
  {L : P.EquivariantLift} {L' : Q.EquivariantLift}

def labelTopology (F : PullbackFamily P L) (r : ℕ) :
    TopologicalSpace (LabelParameters (n := n) (ℓ := ℓ) P r) :=
  TopologicalSpace.induced (fun z => (z.1, fun i => inFamily F z.1 (z.2 i))) inferInstance

/-- The fibre product with an ordered chart above the auxiliary quotient.
An ordering comparison is recorded, so the last labels need only match as a set. -/
structure RemarkPoint (P : DMChart g (n+ℓ)) (Q : DMChart g (n+r)) where
  source_range : stableRange g (n+ℓ)
  target_range : stableRange g (n+r)
  params : LabelParameters (n := n) (ℓ := ℓ) P r
  legal : legalMarks (P.fibre params.1).val.curve.ν
    (newLabels (n := n) (ℓ := ℓ) (P.fibre params.1).val params.2)
  q : Q.M
  order : Equiv.Perm (Fin r)
  iso : MarkedCurve.Iso
    (remarkCurve (n := n) (ℓ := ℓ) (P.fibre params.1).val params.2 legal)
    (reindex (Q.fibre q).val order)

/-- The last variable of (B.1.9), before restriction to the smooth locus. -/
abbrev EvaluationDomain (P : DMChart g (n+ℓ)) (Q : DMChart g (n+r)) :=
  Σ a : RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q,
    (P.fibre a.params.1).val.curve.C

def remarkEval (G : PullbackFamily Q L')
    (z : EvaluationDomain (n := n) (ℓ := ℓ) (r := r) P Q) : G.C :=
  inFamily G z.1.q (z.1.iso.hom z.2)

/-- The precise geometry to establish for the chart base change. On this
space the actual curve isomorphism varies continuously, not just its orbit. -/
def RemarkEtale (F : PullbackFamily P L) (G : PullbackFamily Q L')
    (t : TopologicalSpace (RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q)) : Prop :=
  letI : TopologicalSpace (LabelParameters (n := n) (ℓ := ℓ) P r) := labelTopology F r
  letI := t
  letI : TopologicalSpace (EvaluationDomain (n := n) (ℓ := ℓ) (r := r) P Q) :=
    TopologicalSpace.induced (fun z => (z.1, inFamily F z.1.params.1 z.2)) inferInstance
  IsLocalHomeomorph (fun a : RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q => a.params) ∧
  Continuous (fun a : RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q => a.q) ∧
  Continuous (remarkEval (P := P) (n := n) (ℓ := ℓ) (r := r) G)

/-- The pointed isomorphism at the centre is part of a. The section's value
at z classifies the remarked curve and acts on the last variable by its iso. -/
def RemarkLiftStatement (F : PullbackFamily P L)
    (t : TopologicalSpace (RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q)) : Prop :=
  letI : TopologicalSpace (LabelParameters (n := n) (ℓ := ℓ) P r) := labelTopology F r
  letI := t
  ∀ a : RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q,
    UniqueLocalLift (fun b : RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q => b.params) a

theorem remarkLift_of_etale (F : PullbackFamily P L) (G : PullbackFamily Q L')
    (t : TopologicalSpace (RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q))
    (h : RemarkEtale F G t) : RemarkLiftStatement F t := by
  letI : TopologicalSpace (LabelParameters (n := n) (ℓ := ℓ) P r) := labelTopology F r
  letI := t
  exact fun a => uniqueLocalLift_of_etale h.1 a


/-- Equality in the quotient means exactly an isomorphism after an
auxiliary permutation. In particular, all original labels are respected. -/
theorem auxiliaryClass_eq_iff (A B : StableMarked g (n+r)) :
    auxiliaryClass (n := n) (r := r) A = auxiliaryClass B ↔
    ∃ σ : Equiv.Perm (Fin r), Nonempty (MarkedCurve.Iso (reindex B.val σ) A.val) := by
  letI := auxAction g n r
  constructor
  · intro h
    have hrel := Quotient.exact h
    obtain ⟨σ, he⟩ := hrel
    exact ⟨σ, markedIso_iff_nonemptyIso.mp
      ((DMcoarsePoint_eq _ (reindexStable B σ) A).mp he)⟩
  · rintro ⟨σ, he⟩
    apply Quotient.sound
    exact ⟨σ, (DMcoarsePoint_eq _ (reindexStable B σ) A).mpr
      (markedIso_iff_nonemptyIso.mpr he)⟩

/-- Evaluation on a continuous family of pointed lifts with a continuously
varying last point. Use in particular with the open local section of (B.1.9). -/
theorem remarkEval_continuous (F : PullbackFamily P L) (G : PullbackFamily Q L')
    (t : TopologicalSpace (RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q))
    (h : RemarkEtale F G t) {Z : Type*} [TopologicalSpace Z]
    (a : Z → RemarkPoint (n := n) (ℓ := ℓ) (r := r) P Q)
    (x : ∀ z : Z, (P.fibre (a z).params.1).val.curve.C)
    (ha : @Continuous _ _ _ t a) (hx : Continuous (fun z => inFamily F (a z).params.1 (x z))) :
    Continuous (fun z => inFamily G (a z).q ((a z).iso.hom (x z))) := by
  letI := t
  letI : TopologicalSpace (EvaluationDomain (n := n) (ℓ := ℓ) (r := r) P Q) :=
    TopologicalSpace.induced (fun z => (z.1, inFamily F z.1.params.1 z.2)) inferInstance
  have hc : Continuous (fun z : Z => (⟨a z, x z⟩ :
      EvaluationDomain (n := n) (ℓ := ℓ) (r := r) P Q)) :=
    continuous_induced_rng.mpr (ha.prod_mk hx)
  exact h.2.2.comp hc

/-- The graph's unique value, when the DM stabilization theorem has been proved. -/
def forgetStable (hg : stableRange g n) (h : ForgetStabilizeStatement g n r)
    (x : AuxiliaryQuotient g n r) : StableClasses g n :=
  ((h hg).1 x).exists.choose

theorem forgetStable_apply (hg : stableRange g n) (h : ForgetStabilizeStatement g n r)
    (A : StableMarked g (n+r)) (s : Stabilization (n := n) (r := r) A.val) :
    forgetStable hg h (auxiliaryClass A) = DMcoarsePoint _ s.target :=
  ((h hg).1 _).unique ((h hg).1 _).exists.choose_spec ⟨A, s, rfl, rfl⟩

end ImplicitAtlas.Full.DM

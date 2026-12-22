import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-! Pardon, Defs. 9.1.2–3 (p. 95). The automorphisms used for
stability preserve the map. The normalization itself may be disconnected. -/
noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW

def mapStable {C X : Type*} {n : ℕ} (aut : Set (Equiv.Perm C)) (l : Fin n → C) (u : C → X) : Prop :=
  {e : Equiv.Perm C | e ∈ aut ∧ (∀ i, e (l i) = l i) ∧ ∀ z, u (e z) = u z}.Finite

def graph {C X U : Type*} (u : C → X) (ι : C → U) : Set (X × U) :=
  Set.range fun z => (u z, ι z)

def graphClose {Y : Type*} [MetricSpace Y] (A B : Set Y) (ε : ℝ) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, dist a b < ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist b a < ε)

/-- Compactness permits a single strict bound on all the distances. -/
theorem graphClose_iff {Y : Type*} [MetricSpace Y] {A B : Set Y} {ε : ℝ}
    (ha : IsCompact A) (hb : IsCompact B) (na : A.Nonempty) (nb : B.Nonempty) :
    graphClose A B ε ↔ Metric.hausdorffDist A B < ε := by
  constructor
  · rintro ⟨hab, hba⟩
    obtain ⟨x,hx,hm⟩ := ha.exists_isMaxOn na (Metric.continuous_infDist_pt B).continuousOn
    obtain ⟨y,hy,hn⟩ := hb.exists_isMaxOn nb (Metric.continuous_infDist_pt A).continuousOn
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_infDist
      (show 0 ≤ max (Metric.infDist x B) (Metric.infDist y A) from
        le_max_of_le_left Metric.infDist_nonneg) (fun _ h => le_max_of_le_left (hm h))
        (fun _ h => le_max_of_le_right (hn h))) ?_
    exact max_lt ((Metric.infDist_lt_iff nb).mpr (hab _ hx))
      ((Metric.infDist_lt_iff na).mpr (hba _ hy))
  · intro h
    refine ⟨fun _ hx => Metric.exists_dist_lt_of_hausdorffDist_lt hx h
      (Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded na nb ha.isBounded hb.isBounded),
      fun _ hy => Metric.exists_dist_lt_of_hausdorffDist_lt hy ?_
        (Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded nb na hb.isBounded ha.isBounded)⟩
    rwa [Metric.hausdorffDist_comm]

def NodalCurve.surface (A : NodalCurve) : AN.NormalizingSurface where
  carrier := A.N
  nonempty := by
    letI := A.connected
    exact (Set.univ_nonempty (α := A.C)).elim fun c _ =>
      (A.ν_surjective c).elim fun z _ => ⟨z⟩
  smooth := by
    apply isManifold_of_contDiffOn
    intro e f he hf
    have h := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ℂ)) he hf
    exact (h.1.restrict_scalars ℝ).of_le le_top

/-- Descents of unmarked analytic automorphisms, before imposing either
the marking or map constraint. -/
def NodalCurve.analyticAut (A : NodalCurve) : Set (Equiv.Perm A.C) :=
  {e | ∃ φ : A.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.N, ∀ z, e (A.ν z) = A.ν (φ z)}

variable {g n : ℕ}

theorem mapStable_iff_DM {X : Type} (A : MarkedCurve g n) (u : A.curve.C → X) :
    mapStable A.curve.analyticAut A.mark u ↔ DM.IsStableMap (DM.markedRelation g n) A u := by
  let G := DM.mapAutomorphismSubgroup (DM.markedRelation g n) A u
  let S := {e : Equiv.Perm A.curve.C | e ∈ A.curve.analyticAut ∧
    (∀ i, e (A.mark i) = A.mark i) ∧ ∀ z, u (e z) = u z}
  let F : ↥S ≃ ↥G := {
    toFun := fun e => ⟨⟨e.val, ⟨⟨e.property.1.choose,e.val,e.property.1.choose_spec,
      e.property.2.1⟩,rfl⟩,e.property.2.1⟩, e.property.2.2⟩
    invFun := fun σ => ⟨σ.val.val, by
      obtain ⟨φ,hφ⟩ := DM.iso_mem_iff.mp σ.val.property.1
      exact ⟨φ.lift,by rw [← hφ]; exact φ.hom_ν⟩, σ.val.property.2,σ.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Set.finite_coe_iff.symm.trans F.finite_iff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- The fixed-class locus before dividing by isomorphisms. -/
structure StableMap (J : TameJ M) (β : H₂ X) (g n : ℕ) where
  domain : MarkedCurve g n
  u : domain.curve.C → X
  hol : IsHolomorphicOnNormalization J domain.curve.surface domain.curve.ν u
  represents : PushesCurveClass domain.curve.surface domain.curve.ν u β
  stable : mapStable domain.curve.analyticAut domain.mark u

variable {J : TameJ M} {β : H₂ X}

theorem StableMap.continuous (a : StableMap J β g n) : Continuous a.u :=
  a.domain.curve.isQuotientMap.continuous_iff.mpr a.hol.1.continuous

def StableMap.Isomorphic (a b : StableMap J β g n) : Prop :=
  ∃ e : MarkedCurve.Iso a.domain b.domain, ∀ x, a.u x = b.u (e.hom x)

def stableMapSetoid (J : TameJ M) (β : H₂ X) (g n : ℕ) : Setoid (StableMap J β g n) where
  r := StableMap.Isomorphic
  iseqv := by
    refine ⟨fun a => ⟨MarkedCurve.Iso.refl _, fun _ => rfl⟩, ?_, ?_⟩
    · rintro a b ⟨e,h⟩
      refine ⟨e.symm, fun y => ?_⟩
      change b.u y = a.u (e.hom.symm y)
      rw [h, Equiv.apply_symm_apply]
    · rintro a b c ⟨e,h⟩ ⟨f,k⟩
      exact ⟨e.trans f, fun z => (h z).trans (k _)⟩

abbrev StableMapSpace (J : TameJ M) (β : H₂ X) (g n : ℕ) := Quotient (stableMapSetoid J β g n)

def StableMap.classOf (a : StableMap J β g n) : StableMapSpace J β g n :=
  Quotient.mk (stableMapSetoid J β g n) a

theorem StableMap.classOf_eq (a b : StableMap J β g n) :
    a.classOf = b.classOf ↔ a.Isomorphic b := by
  unfold classOf
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := stableMapSetoid J β g n) (a := a) (b := b) h⟩

/-- Evaluation descends even when the unmarked curve has continuous symmetries. -/
def stableEvaluation (i : Fin n) : StableMapSpace J β g n → X :=
  Quotient.lift (fun a => a.u (a.domain.mark i)) (by
    rintro a b ⟨e,h⟩
    exact (h _).trans (congrArg b.u (e.hom_mark i)))

end ImplicitAtlas.Full.GW
end

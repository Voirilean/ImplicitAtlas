import ImplicitAtlas.Impl.Full.AN.Floer.MarkedRelabel.Action
import ImplicitAtlas.Impl.Full.AN.Floer.MarkedStableCurve.Lift

/-!
# Universal marked curves for Floer thickenings

Pardon, Def. 10.3.1(ii),(iv), Def. 10.3.2(v) and Appendix C.1.4.
The geometric candidate, its classifying property, and existence of a
representing family are separate. The group acts on the extra labels only.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.AN

variable {r : ℕ} {M C B D : Type}
  [TopologicalSpace M] [TopologicalSpace C] [TopologicalSpace B] [TopologicalSpace D]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM M] [ChartedSpace HC C]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
  {ED : Type} [NormedAddCommGroup ED] [NormedSpace ℝ ED] {HD : Type} [TopologicalSpace HD]
  {IB : ModelWithCorners ℝ EB HB} {ID : ModelWithCorners ℝ ED HD}
  [ChartedSpace HB B] [ChartedSpace HD D]

/-- Candidate family for (C.1.5). The smooth finite dimensional models,
ordinary node charts, and normalizations are in `geometry`. Stability
and the rational tree condition apply to every fibre. -/
structure FloerUniversalCurve (r : ℕ) (M C : Type) [TopologicalSpace M] [TopologicalSpace C]
    (IM : ModelWithCorners ℝ EM HM) (IC : ModelWithCorners ℝ EC HC)
    [ChartedSpace HM M] [ChartedSpace HC C] where
  positive : 1 ≤ r
  family : MarkedNodalFamily r M C
  geometry : NodalGeometry family.family IM IC
  stable : family.IsStableGenusZero geometry
  relabel : MarkedRelabelAction family geometry

namespace FloerUniversalCurve

variable (U : FloerUniversalCurve r M C IM IC)

/-- The locus to avoid in the universal curve in Def. 10.3.1(iv). -/
def special : Set C := {c | c ∉ U.family.family.smoothLocus IM IC ∨
    c = U.family.end0 (U.family.proj c) ∨ c = U.family.end1 (U.family.proj c) ∨
    ∃ i, c = U.family.extra i (U.family.proj c)}

theorem special_relabel (σ : Equiv.Perm (Fin r)) (c : C) (hc : c ∈ U.special) :
    U.relabel.total σ c ∈ U.special := by
  rcases hc with h | h | h | ⟨i, h⟩
  · exact Or.inl (fun k => h ((U.relabel.smoothLocus σ c).mpr k))
  · right; left
    rw [U.relabel.proj]
    exact (congrArg (U.relabel.total σ) h).trans (U.relabel.end0 σ _)
  · right; right; left
    rw [U.relabel.proj]
    exact (congrArg (U.relabel.total σ) h).trans (U.relabel.end1 σ _)
  · right; right; right
    refine ⟨σ i, ?_⟩
    rw [U.relabel.proj]
    exact (congrArg (U.relabel.total σ) h).trans (U.relabel.extra σ _ _)

theorem special_relabel_iff (σ : Equiv.Perm (Fin r)) (c : C) :
    U.relabel.total σ c ∈ U.special ↔ c ∈ U.special := by
  refine ⟨fun h => ?_, U.special_relabel σ c⟩
  simpa only [MarkedRelabelAction.total_inv_apply] using U.special_relabel σ⁻¹ _ h

/-- Vertical derivative available for pulling back relative forms. -/
abbrev verticalMap (σ : Equiv.Perm (Fin r)) (c : C) := U.relabel.verticalMap σ c

theorem verticalMap_j (σ : Equiv.Perm (Fin r)) (c : C)
    (h : c ∈ U.family.family.smoothLocus IM IC) :
    (U.verticalMap σ c).comp (U.geometry.j c h) =
      (U.geometry.j (U.relabel.total σ c) ((U.relabel.smoothLocus σ c).mp h)).comp
        (U.verticalMap σ c) :=
  U.relabel.verticalMap_j σ c h

variable (F : MarkedNodalFamily r B D) (G : NodalGeometry F.family IB ID)

/-- A pair of maps classifies a family if it exhibits the marked pullback
square, with holomorphic identification of the normalizations in both
directions. Lifts are witnesses, not part of the pair to be classified. -/
def Classifies (p : (B → M) × (D → C)) : Prop :=
  ∃ (hb : Continuous p.1) (e : U.family.BiholoOver U.geometry F G p.1 hb),
    ∀ d, (e.toFun d).val.2 = p.2 d

/-- Universal property in the category of continuous families with
fibrewise biholomorphic marked identifications. The smooth nodal families
used as tests have the same number of extra sections, with no chosen
group action required on the test family. -/
def IsUniversal : Prop :=
  ∀ {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
    {ED : Type} [NormedAddCommGroup ED] [NormedSpace ℝ ED] {HD : Type} [TopologicalSpace HD]
    {IB : ModelWithCorners ℝ EB HB} {ID : ModelWithCorners ℝ ED HD}
    [ChartedSpace HB B] [ChartedSpace HD D]
    (F : MarkedNodalFamily r B D) (G : NodalGeometry F.family IB ID),
    F.IsStableGenusZero G → ∃! p, U.Classifies F G p

variable {U F G} {p : (B → M) × (D → C)}

theorem Classifies.commutes (h : U.Classifies F G p) (d : D) :
    U.family.proj (p.2 d) = p.1 (F.proj d) := by
  obtain ⟨hb, e, he⟩ := h
  rw [← he]
  exact (e.toFun d).property.trans (congrArg p.1 (e.proj d))

theorem Classifies.mark (h : U.Classifies F G p) (i : Fin (2 + r)) (b : B) :
    p.2 (F.family.mark i b) = U.family.family.mark i (p.1 b) := by
  obtain ⟨hb, e, he⟩ := h
  rw [← he, e.mark]
  rfl

theorem Classifies.continuous (h : U.Classifies F G p) : Continuous p.2 := by
  obtain ⟨hb, e, he⟩ := h
  exact (continuous_snd.comp (continuous_subtype_val.comp e.continuous_toFun)).congr he

/-- Fibre identification, including at the nodal points, from the
pullback homeomorphism. Its forward map is the specified total map. -/
theorem Classifies.fibre (h : U.Classifies F G p) (b : B) :
    ∃ φ : F.family.fibre b ≃ₜ U.family.family.fibre (p.1 b),
      ∀ d, (φ d).val = p.2 d.val := by
  obtain ⟨hb, e, he⟩ := h
  let send : U.family.family.fibre (p.1 b) → {q : B × C // U.family.proj q.2 = p.1 q.1} :=
    fun c => ⟨(b, c.val), c.property⟩
  have hsend : Continuous send :=
    (continuous_const.prod_mk continuous_subtype_val).subtype_mk _
  have proj (d : F.family.fibre b) : (e.toFun d.val).val.1 = b :=
    (e.proj d.val).trans d.property
  have iproj (c : U.family.family.fibre (p.1 b)) : F.proj (e.invFun (send c)) = b := by
    rw [← e.proj, e.right_inv]
    rfl
  refine ⟨{
    toFun := fun d => ⟨(e.toFun d.val).val.2,
      (e.toFun d.val).property.trans (congrArg p.1 (proj d))⟩
    invFun := fun c => ⟨e.invFun (send c), iproj c⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun :=
      (continuous_snd.comp (continuous_subtype_val.comp
        (e.continuous_toFun.comp continuous_subtype_val))).subtype_mk _
    continuous_invFun := (e.continuous_invFun.comp hsend).subtype_mk iproj
  }, fun d => he d.val⟩
  · intro d
    have eq : send ⟨(e.toFun d.val).val.2,
        (e.toFun d.val).property.trans (congrArg p.1 (proj d))⟩ = e.toFun d.val :=
      Subtype.ext (Prod.ext (proj d).symm rfl)
    exact Subtype.ext ((congrArg e.invFun eq).trans (e.left_inv d.val))
  · intro c
    exact Subtype.ext (congrArg (fun q => q.val.2) (e.right_inv (send c)))

/-- Branch stability is detected on the pullback via the normalized lift. -/
theorem Classifies.stableAt (h : U.Classifies F G p) (b : B) : F.IsStableAt G b := by
  obtain ⟨hb, e, _⟩ := h
  exact (e.stable_iff b).mpr (U.stable.1 (p.1 b))

/-- The pullback of a marked point inside a fixed fibre is exactly the
specified source section, even if the classifying base map is not injective. -/
theorem Classifies.mark_iff (h : U.Classifies F G p) (d : D) (i : Fin (2 + r)) :
    p.2 d = U.family.family.mark i (p.1 (F.proj d)) ↔ d = F.family.mark i (F.proj d) := by
  obtain ⟨φ, hφ⟩ := h.fibre (F.proj d)
  let x : F.family.fibre (F.proj d) := ⟨d, rfl⟩
  let y : F.family.fibre (F.proj d) :=
    ⟨F.family.mark i (F.proj d), F.family.mark_section _ _⟩
  rw [← h.mark i (F.proj d)]
  change p.2 x.val = p.2 y.val ↔ x.val = y.val
  rw [← hφ x, ← hφ y, Subtype.val_inj, φ.injective.eq_iff, Subtype.val_inj]

theorem IsUniversal.unique_base (h : U.IsUniversal) (hs : F.IsStableGenusZero G) :
    ∃! b : B → M, ∃ hb : Continuous b, Nonempty (U.family.BiholoOver U.geometry F G b hb) := by
  obtain ⟨p, ⟨hp, e, _⟩, hu⟩ := h F G hs
  refine ⟨p.1, ⟨hp, ⟨e⟩⟩, ?_⟩
  rintro b ⟨hb, ⟨f⟩⟩
  exact congrArg Prod.fst (hu (b, fun d => (f.toFun d).val.2) ⟨hb, f, fun _ => rfl⟩)

end FloerUniversalCurve
end ImplicitAtlas.Full.AN

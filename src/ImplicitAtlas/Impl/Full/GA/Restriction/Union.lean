import Mathlib
import ImplicitAtlas.Specs.Full.GA.Restriction

/-!
# Disjoint unions of atlases over the same labels (card GA05, proofs)

Pardon Lemma 5.2.3: the atlas axioms hold on `X ⊔ Y` exactly when they hold on `X` and on `Y`.
The footprint graph of `P ⊔ Q` relates `inl` points to `inl` points and `inr` points to `inr`
points only (`foot_sum_inl`, `foot_sum_inr`, `foot_sum_inl_inr`, `foot_sum_inr_inl`); the local
product models transfer along the open embeddings `inl` and `inr`
(`localProjection_embed`, from `localModel_pullback` and `localModel_extend`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

section Generic

variable {α γ T : Type} [TopologicalSpace α] [TopologicalSpace γ] [TopologicalSpace T]

theorem localModel_pullback {f : α → γ} (hf : Topology.IsOpenEmbedding f) [Nonempty α]
    (e' : PartialHomeomorph γ T) :
    ∃ e : PartialHomeomorph α T, ∀ a, (a ∈ e.source ↔ f a ∈ e'.source) ∧ e a = e' (f a) := by
  refine ⟨(hf.toPartialHomeomorph f).trans e', fun a => ⟨?_, ?_⟩⟩
  · simp [PartialHomeomorph.trans_source]
  · simp

theorem localModel_extend {f : α → γ} (hf : Topology.IsOpenEmbedding f) [Nonempty α]
    (e : PartialHomeomorph α T) :
    ∃ e' : PartialHomeomorph γ T, (∀ z ∈ e'.source, z ∈ Set.range f) ∧
      ∀ a, (f a ∈ e'.source ↔ a ∈ e.source) ∧ e' (f a) = e a := by
  have key : ∀ a, (hf.toPartialHomeomorph f).symm (f a) = a := fun a =>
    (hf.toPartialHomeomorph f).left_inv (x := a) (by simp)
  refine ⟨(hf.toPartialHomeomorph f).symm.trans e, ?_, fun a => ⟨?_, ?_⟩⟩
  · intro z hz
    have hz1 : z ∈ (hf.toPartialHomeomorph f).symm.source := hz.1
    simpa using hz1
  · simp [PartialHomeomorph.trans_source, key]
  · simp [key]

end Generic

section LocalProjectionEmbed

variable {ι : Type} [DecidableEq ι] {lab : Labels.{0, 0} ι}

/-- Local product models are invariant under open embeddings of thickenings compatible with the
coordinates and the boundary. -/
theorem localProjection_embed {C₁ C₂ : Charts.{0, 0, 0} lab} {d : ℤ} {I J : Finset ι}
    (f : C₁.space J → C₂.space J) (hf : Topology.IsOpenEmbedding f)
    (hbd : ∀ a, f a ∈ C₂.bd J ↔ a ∈ C₁.bd J)
    (hadd : ∀ a, added C₂ I J (f a) = added C₁ I J a) (y : C₁.space J) :
    LocalProjection C₂ d I J (f y) ↔ LocalProjection C₁ d I J y := by
  haveI : Nonempty (C₁.space J) := ⟨y⟩
  constructor
  · rintro (⟨m, hm, e, he, h⟩ | ⟨m, hm, e, he, hb, h⟩)
    · obtain ⟨e₁, he₁⟩ := localModel_pullback hf e
      refine Or.inl ⟨m, hm, e₁, ((he₁ y).1).2 he, fun z hz => ?_⟩
      have hz' : f z ∈ e.source := ((he₁ z).1).1 hz
      obtain ⟨h1, h2⟩ := h (f z) hz'
      refine ⟨?_, fun hzb => h2 ((hbd z).2 hzb)⟩
      rw [(he₁ z).2, h1, hadd]
    · obtain ⟨e₁, he₁⟩ := localModel_pullback hf e
      refine Or.inr ⟨m, hm, e₁, ((he₁ y).1).2 he, (hbd y).1 hb, fun z hz => ?_⟩
      have hz' : f z ∈ e.source := ((he₁ z).1).1 hz
      obtain ⟨h1, h2⟩ := h (f z) hz'
      refine ⟨?_, ?_⟩
      · rw [(he₁ z).2, h1, hadd]
      · rw [← hbd z, h2, (he₁ z).2]
  · rintro (⟨m, hm, e, he, h⟩ | ⟨m, hm, e, he, hb, h⟩)
    · obtain ⟨e₂, hr, he₂⟩ := localModel_extend hf e
      refine Or.inl ⟨m, hm, e₂, ((he₂ y).1).2 he, fun z hz => ?_⟩
      obtain ⟨a, rfl⟩ := hr z hz
      have ha : a ∈ e.source := ((he₂ a).1).1 hz
      obtain ⟨h1, h2⟩ := h a ha
      refine ⟨?_, fun hzb => h2 ((hbd a).1 hzb)⟩
      rw [(he₂ a).2, h1, hadd]
    · obtain ⟨e₂, hr, he₂⟩ := localModel_extend hf e
      refine Or.inr ⟨m, hm, e₂, ((he₂ y).1).2 he, (hbd y).2 hb, fun z hz => ?_⟩
      obtain ⟨a, rfl⟩ := hr z hz
      have ha : a ∈ e.source := ((he₂ a).1).1 hz
      obtain ⟨h1, h2⟩ := h a ha
      refine ⟨?_, ?_⟩
      · rw [(he₂ a).2, h1, hadd]
      · rw [hbd a, h2, (he₂ a).2]

end LocalProjectionEmbed

section UnionValid

variable {ι : Type} [DecidableEq ι] {lab : Labels.{0, 0} ι} {C D : Charts.{0, 0, 0} lab}
  (P : Footprints C) (Q : Footprints D)

theorem foot_sum_inl {I J : Finset ι} (y : C.space J) (x : C.space I) :
    Foot (P.sum Q) I J (Sum.inl y) (Sum.inl x) ↔ Foot P I J y x := by
  constructor
  · rintro ⟨h, z, hψ⟩
    have h1 : (P.psi I J h ⟨y, z⟩).val = x := Sum.inl.inj hψ
    exact ⟨h, z, h1⟩
  · rintro ⟨h, z, hψ⟩
    exact ⟨h, z, congrArg Sum.inl hψ⟩

theorem foot_sum_inr {I J : Finset ι} (y : D.space J) (x : D.space I) :
    Foot (P.sum Q) I J (Sum.inr y) (Sum.inr x) ↔ Foot Q I J y x := by
  constructor
  · rintro ⟨h, z, hψ⟩
    have h1 : (Q.psi I J h ⟨y, z⟩).val = x := Sum.inr.inj hψ
    exact ⟨h, z, h1⟩
  · rintro ⟨h, z, hψ⟩
    exact ⟨h, z, congrArg Sum.inr hψ⟩

theorem not_foot_sum_inl_inr {I J : Finset ι} (y : C.space J) (x : D.space I) :
    ¬ Foot (P.sum Q) I J (Sum.inl y) (Sum.inr x) := by
  rintro ⟨h, z, hψ⟩
  have h1 : (Sum.inl (P.psi I J h ⟨y, z⟩).val : C.space I ⊕ D.space I) = Sum.inr x := hψ
  exact Sum.inl_ne_inr h1

theorem not_foot_sum_inr_inl {I J : Finset ι} (y : D.space J) (x : C.space I) :
    ¬ Foot (P.sum Q) I J (Sum.inr y) (Sum.inl x) := by
  rintro ⟨h, z, hψ⟩
  have h1 : (Sum.inr (Q.psi I J h ⟨y, z⟩).val : C.space I ⊕ D.space I) = Sum.inl x := hψ
  exact Sum.inr_ne_inl h1

theorem compatible_sum_left (h : Compatible (P.sum Q)) : Compatible P := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    have := c1 I (Sum.inl x) (Sum.inl y)
    rw [foot_sum_inl] at this
    exact this.trans Sum.inl_injective.eq_iff
  · intro I J K hIJ hJK z x
    have := c2 I J K hIJ hJK (Sum.inl z) (Sum.inl x)
    rw [foot_sum_inl] at this
    rw [this]
    constructor
    · rintro ⟨y', h1, h2⟩
      rcases y' with y | y
      · exact ⟨y, (foot_sum_inl P Q _ _).1 h1, (foot_sum_inl P Q _ _).1 h2⟩
      · exact absurd h1 (not_foot_sum_inl_inr P Q _ _)
    · rintro ⟨y, h1, h2⟩
      exact ⟨Sum.inl y, (foot_sum_inl P Q _ _).2 h1, (foot_sum_inl P Q _ _).2 h2⟩
  · intro I J h y x hf a
    exact c3 I J h (Sum.inl y) (Sum.inl x) ((foot_sum_inl P Q y x).2 hf) a
  · intro I
    exact Set.eq_univ_of_forall fun x => (Set.ext_iff.1 (c4 I) (Sum.inl x)).2 (Set.mem_univ _)
  · intro I J K hIJ hIK
    ext x
    exact Set.ext_iff.1 (c5 I J K hIJ hIK) (Sum.inl x)
  · intro I J K hJK y x hf
    exact c6 I J K hJK (Sum.inl y) (Sum.inl x) ((foot_sum_inl P Q y x).2 hf)
  · intro I J y x hf
    exact c7 I J (Sum.inl y) (Sum.inl x) ((foot_sum_inl P Q y x).2 hf)

theorem compatible_sum_right (h : Compatible (P.sum Q)) : Compatible Q := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    have := c1 I (Sum.inr x) (Sum.inr y)
    rw [foot_sum_inr] at this
    exact this.trans Sum.inr_injective.eq_iff
  · intro I J K hIJ hJK z x
    have := c2 I J K hIJ hJK (Sum.inr z) (Sum.inr x)
    rw [foot_sum_inr] at this
    rw [this]
    constructor
    · rintro ⟨y', h1, h2⟩
      rcases y' with y | y
      · exact absurd h1 (not_foot_sum_inr_inl P Q _ _)
      · exact ⟨y, (foot_sum_inr P Q _ _).1 h1, (foot_sum_inr P Q _ _).1 h2⟩
    · rintro ⟨y, h1, h2⟩
      exact ⟨Sum.inr y, (foot_sum_inr P Q _ _).2 h1, (foot_sum_inr P Q _ _).2 h2⟩
  · intro I J h y x hf a
    exact c3 I J h (Sum.inr y) (Sum.inr x) ((foot_sum_inr P Q y x).2 hf) a
  · intro I
    exact Set.eq_univ_of_forall fun x => (Set.ext_iff.1 (c4 I) (Sum.inr x)).2 (Set.mem_univ _)
  · intro I J K hIJ hIK
    ext x
    exact Set.ext_iff.1 (c5 I J K hIJ hIK) (Sum.inr x)
  · intro I J K hJK y x hf
    exact c6 I J K hJK (Sum.inr y) (Sum.inr x) ((foot_sum_inr P Q y x).2 hf)
  · intro I J y x hf
    exact c7 I J (Sum.inr y) (Sum.inr x) ((foot_sum_inr P Q y x).2 hf)

theorem compatible_sum (hP : Compatible P) (hQ : Compatible Q) : Compatible (P.sum Q) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    rcases x with x | x <;> rcases y with y | y
    · exact (foot_sum_inl P Q _ _).trans ((p1 I x y).trans Sum.inl_injective.eq_iff.symm)
    · exact ⟨fun h => absurd h (not_foot_sum_inr_inl P Q _ _), fun h => absurd h Sum.inl_ne_inr⟩
    · exact ⟨fun h => absurd h (not_foot_sum_inl_inr P Q _ _), fun h => absurd h Sum.inr_ne_inl⟩
    · exact (foot_sum_inr P Q _ _).trans ((q1 I x y).trans Sum.inr_injective.eq_iff.symm)
  · intro I J K hIJ hJK z x
    rcases z with z | z <;> rcases x with x | x
    · rw [foot_sum_inl, p2 I J K hIJ hJK z x]
      constructor
      · rintro ⟨y, h1, h2⟩
        exact ⟨Sum.inl y, (foot_sum_inl P Q _ _).2 h1, (foot_sum_inl P Q _ _).2 h2⟩
      · rintro ⟨y', h1, h2⟩
        rcases y' with y | y
        · exact ⟨y, (foot_sum_inl P Q _ _).1 h1, (foot_sum_inl P Q _ _).1 h2⟩
        · exact absurd h1 (not_foot_sum_inl_inr P Q _ _)
    · constructor
      · intro h
        exact absurd h (not_foot_sum_inl_inr P Q _ _)
      · rintro ⟨y', h1, h2⟩
        rcases y' with y | y
        · exact absurd h2 (not_foot_sum_inl_inr P Q _ _)
        · exact absurd h1 (not_foot_sum_inl_inr P Q _ _)
    · constructor
      · intro h
        exact absurd h (not_foot_sum_inr_inl P Q _ _)
      · rintro ⟨y', h1, h2⟩
        rcases y' with y | y
        · exact absurd h1 (not_foot_sum_inr_inl P Q _ _)
        · exact absurd h2 (not_foot_sum_inr_inl P Q _ _)
    · rw [foot_sum_inr, q2 I J K hIJ hJK z x]
      constructor
      · rintro ⟨y, h1, h2⟩
        exact ⟨Sum.inr y, (foot_sum_inr P Q _ _).2 h1, (foot_sum_inr P Q _ _).2 h2⟩
      · rintro ⟨y', h1, h2⟩
        rcases y' with y | y
        · exact absurd h1 (not_foot_sum_inr_inl P Q _ _)
        · exact ⟨y, (foot_sum_inr P Q _ _).1 h1, (foot_sum_inr P Q _ _).1 h2⟩
  · intro I J h y x hf a
    rcases y with y | y <;> rcases x with x | x
    · exact p3 I J h y x ((foot_sum_inl P Q y x).1 hf) a
    · exact absurd hf (not_foot_sum_inl_inr P Q _ _)
    · exact absurd hf (not_foot_sum_inr_inl P Q _ _)
    · exact q3 I J h y x ((foot_sum_inr P Q y x).1 hf) a
  · intro I
    refine Set.eq_univ_of_forall fun x => ?_
    rcases x with x | x
    · exact (Set.ext_iff.1 (p4 I) x).2 (Set.mem_univ _)
    · exact (Set.ext_iff.1 (q4 I) x).2 (Set.mem_univ _)
  · intro I J K hIJ hIK
    ext x
    rcases x with x | x
    · exact Set.ext_iff.1 (p5 I J K hIJ hIK) x
    · exact Set.ext_iff.1 (q5 I J K hIJ hIK) x
  · intro I J K hJK y x hf
    rcases y with y | y <;> rcases x with x | x
    · exact p6 I J K hJK y x ((foot_sum_inl P Q y x).1 hf)
    · exact absurd hf (not_foot_sum_inl_inr P Q _ _)
    · exact absurd hf (not_foot_sum_inr_inl P Q _ _)
    · exact q6 I J K hJK y x ((foot_sum_inr P Q y x).1 hf)
  · intro I J y x hf
    rcases y with y | y <;> rcases x with x | x
    · exact p7 I J y x ((foot_sum_inl P Q y x).1 hf)
    · exact absurd hf (not_foot_sum_inl_inr P Q _ _)
    · exact absurd hf (not_foot_sum_inr_inl P Q _ _)
    · exact q7 I J y x ((foot_sum_inr P Q y x).1 hf)

/-- The regular lifts of one footprint family (the third axiom group of `PreAtlas.Valid`). -/
def LiftsAt {C : Charts.{0, 0, 0} lab} (P : Footprints C) (d : ℤ) : Prop :=
  ∀ (I J : Finset ι) (h : I ⊆ J) (y : C.space J) (x : C.space I), Foot P I J y x →
    x ∈ C.reg I → y ∈ C.reg J ∧ LocalProjection C d I J y ∧
      ∀ g : Gamma lab J, gammaRes lab h g = gammaOne lab I → C.act J g y = y →
        g = gammaOne lab J

theorem lifts_sum_left {d : ℤ} (h : LiftsAt (P.sum Q) d) : LiftsAt P d := by
  intro I J hIJ y x hf hx
  obtain ⟨h1, h2, h3⟩ := h I J hIJ (Sum.inl y) (Sum.inl x) ((foot_sum_inl P Q y x).2 hf) hx
  refine ⟨h1, ?_, fun g hg hact => h3 g hg (congrArg Sum.inl hact)⟩
  exact (localProjection_embed (C₁ := C) (C₂ := C.sum D) Sum.inl Topology.IsOpenEmbedding.inl
    (fun _ => Iff.rfl) (fun _ => rfl) y).1 h2

theorem lifts_sum_right {d : ℤ} (h : LiftsAt (P.sum Q) d) : LiftsAt Q d := by
  intro I J hIJ y x hf hx
  obtain ⟨h1, h2, h3⟩ := h I J hIJ (Sum.inr y) (Sum.inr x) ((foot_sum_inr P Q y x).2 hf) hx
  refine ⟨h1, ?_, fun g hg hact => h3 g hg (congrArg Sum.inr hact)⟩
  exact (localProjection_embed (C₁ := D) (C₂ := C.sum D) Sum.inr Topology.IsOpenEmbedding.inr
    (fun _ => Iff.rfl) (fun _ => rfl) y).1 h2

theorem lifts_sum {d : ℤ} (hP : LiftsAt P d) (hQ : LiftsAt Q d) : LiftsAt (P.sum Q) d := by
  intro I J hIJ y x hf hx
  rcases y with y | y <;> rcases x with x | x
  · obtain ⟨h1, h2, h3⟩ := hP I J hIJ y x ((foot_sum_inl P Q y x).1 hf) hx
    refine ⟨h1, ?_, fun g hg hact => h3 g hg (Sum.inl.inj hact)⟩
    exact (localProjection_embed (C₁ := C) (C₂ := C.sum D) Sum.inl Topology.IsOpenEmbedding.inl
      (fun _ => Iff.rfl) (fun _ => rfl) y).2 h2
  · exact absurd hf (not_foot_sum_inl_inr P Q _ _)
  · exact absurd hf (not_foot_sum_inr_inl P Q _ _)
  · obtain ⟨h1, h2, h3⟩ := hQ I J hIJ y x ((foot_sum_inr P Q y x).1 hf) hx
    refine ⟨h1, ?_, fun g hg hact => h3 g hg (Sum.inr.inj hact)⟩
    exact (localProjection_embed (C₁ := D) (C₂ := C.sum D) Sum.inr Topology.IsOpenEmbedding.inr
      (fun _ => Iff.rfl) (fun _ => rfl) y).2 h2

end UnionValid

section UnionStructure

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type} [DecidableEq ι]
  {lab : Labels.{0, 0} ι}

/-- **Pardon Lemma 5.2.3**: over the same labels, the disjoint union satisfies the atlas axioms
exactly when both summands do. -/
theorem disjointUnionStructure (d : ℤ) (P : PreAtlas X lab) (Q : PreAtlas Y lab) :
    DisjointUnionStructure d P Q := by
  constructor
  · rintro ⟨hc, hr, hl, hcov⟩
    refine ⟨⟨compatible_sum_left P.transitions Q.transitions hc,
      fun I => (isOpen_sum_iff.1 (hr I)).1, lifts_sum_left P.transitions Q.transitions hl,
      fun x => ?_⟩,
      ⟨compatible_sum_right P.transitions Q.transitions hc,
      fun I => (isOpen_sum_iff.1 (hr I)).2, lifts_sum_right P.transitions Q.transitions hl,
      fun x => ?_⟩⟩
    · obtain ⟨I, y, hy, hf⟩ := hcov (Sum.inl x)
      rcases y with y | y
      · exact ⟨I, y, hy, (foot_sum_inl P.transitions Q.transitions _ _).1 hf⟩
      · exact absurd hf (not_foot_sum_inr_inl P.transitions Q.transitions _ _)
    · obtain ⟨I, y, hy, hf⟩ := hcov (Sum.inr x)
      rcases y with y | y
      · exact absurd hf (not_foot_sum_inl_inr P.transitions Q.transitions _ _)
      · exact ⟨I, y, hy, (foot_sum_inr P.transitions Q.transitions _ _).1 hf⟩
  · rintro ⟨⟨hcP, hrP, hlP, hcovP⟩, ⟨hcQ, hrQ, hlQ, hcovQ⟩⟩
    refine ⟨compatible_sum P.transitions Q.transitions hcP hcQ,
      fun I => isOpen_sum_iff.2 ⟨hrP I, hrQ I⟩,
      lifts_sum P.transitions Q.transitions hlP hlQ, fun x => ?_⟩
    rcases x with x | x
    · obtain ⟨I, y, hy, hf⟩ := hcovP x
      exact ⟨I, Sum.inl y, hy, (foot_sum_inl P.transitions Q.transitions _ _).2 hf⟩
    · obtain ⟨I, y, hy, hf⟩ := hcovQ x
      exact ⟨I, Sum.inr y, hy, (foot_sum_inr P.transitions Q.transitions _ _).2 hf⟩

end UnionStructure

section UnionOfAtlasesProofs

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι : Type} [DecidableEq ι] {d : ℤ}

/-- **Pardon Lemma 5.2.3**: the disjoint union of two atlases over the same labels and of the same
virtual dimension is an atlas. -/
theorem atlasUnionValid (A : Atlas X ι d) (B : Atlas Y ι d) (h : B.lab = A.lab) :
    AtlasUnionValid A B h := by
  have hB : ∀ (l : Labels.{0, 0} ι) (hl : B.lab = l), (hl ▸ B.toPre).Valid d := by
    intro l hl
    subst hl
    exact B.toPre_valid
  exact (disjointUnionStructure d A.toPre (h ▸ B.toPre)).2 ⟨A.toPre_valid, hB A.lab h⟩

/-- The disjoint union atlas on `X ⊔ Y`. -/
def Atlas.disjointUnion (A : Atlas X ι d) (B : Atlas Y ι d) (h : B.lab = A.lab) :
    Atlas (X ⊕ Y) ι d :=
  A.union B h (atlasUnionValid A B h)

end UnionOfAtlasesProofs

end ImplicitAtlas.Full.GA

end

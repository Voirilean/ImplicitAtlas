import ImplicitAtlas.Specs.Full.GW.TameGeometry
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.UnitInterval

/-!
# Pointwise close maps into a closed manifold are homotopic

Chart by chart, the first point of a pair is pushed along the straight segment of the chart
towards the second point, with a Urysohn weight. After finitely many charts it has arrived.
-/

noncomputable section
open Set Topology Filter
open scoped unitInterval

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCloseMaps

variable {X : Type} [TopologicalSpace X]

/-- A deformation of pairs near the diagonal which moves the first point towards the second. -/
structure Deform (X : Type) [TopologicalSpace X] where
  W : Set (X × X)
  isOpen : IsOpen W
  diag : ∀ y, (y, y) ∈ W
  G : (X × X) × I → X
  cont : ContinuousOn G (W ×ˢ univ)
  zero : ∀ p ∈ W, G (p, 0) = p.1
  self : ∀ y t, G ((y, y), t) = y

theorem isOpen_forall_unit {Z : Type*} [TopologicalSpace Z] {O : Set (Z × I)} (hO : IsOpen O) :
    IsOpen {z : Z | ∀ s : I, (z, s) ∈ O} := by
  have h : {z : Z | ∀ s : I, (z, s) ∈ O} = (Prod.fst '' Oᶜ)ᶜ := by
    ext z
    constructor
    · rintro hz ⟨⟨z', s⟩, hs, rfl⟩
      exact hs (hz s)
    · intro hz s
      by_contra hs
      exact hz ⟨(z, s), hs, rfl⟩
  rw [h]
  exact (isClosedMap_fst_of_compactSpace _ hO.isClosed_compl).isOpen_compl

/-- The deformation which does not move. -/
def Deform.refl : Deform X where
  W := univ
  isOpen := isOpen_univ
  diag _ := mem_univ _
  G q := q.1.1
  cont := (continuous_fst.comp continuous_fst).continuousOn
  zero _ _ := rfl
  self _ _ := rfl

/-- First apply `A`, then `B` to the moved point. -/
def Deform.comp (A B : Deform X) : Deform X where
  W := {p | ∀ s : I, (p, s) ∈ (A.W ×ˢ univ) ∩ (fun q => (A.G q, q.1.2)) ⁻¹' B.W}
  isOpen := by
    refine isOpen_forall_unit ?_
    refine ContinuousOn.isOpen_inter_preimage ?_ (A.isOpen.prod isOpen_univ) B.isOpen
    exact A.cont.prod (continuous_snd.comp continuous_fst).continuousOn
  diag y s := by
    refine ⟨⟨A.diag y, mem_univ _⟩, ?_⟩
    show (A.G ((y, y), s), y) ∈ B.W
    rw [A.self]
    exact B.diag y
  G q := B.G ((A.G q, q.1.2), q.2)
  cont := by
    refine B.cont.comp (g := B.G) (f := fun q => ((A.G q, q.1.2), q.2)) ?_ ?_
    · refine ContinuousOn.prod (ContinuousOn.prod ?_
        (continuous_snd.comp continuous_fst).continuousOn) continuous_snd.continuousOn
      exact A.cont.mono fun q hq => (hq.1 q.2).1
    · exact fun q hq => ⟨(hq.1 q.2).2, mem_univ _⟩
  zero p hp := by
    have h0 : (A.G (p, 0), p.2) ∈ B.W := (hp 0).2
    show B.G ((A.G (p, 0), p.2), 0) = p.1
    rw [B.zero _ h0]
    exact A.zero p (hp 0).1.1
  self y t := by
    show B.G ((A.G ((y, y), t), y), t) = y
    rw [A.self, B.self]

/-- The deformation inside one chart: it reaches the second point when that point is close
to the centre of the chart. -/
theorem exists_chartStep (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [CompactSpace X] [T2Space X] (c : X) :
    ∃ V : Set X, IsOpen V ∧ c ∈ V ∧
      ∃ B : Deform X, ∀ p ∈ B.W, p.2 ∈ V → B.G (p, 1) = p.2 := by
  let φ := chartAt E c
  obtain ⟨C, hC, hCc, hCs⟩ := exists_mem_nhds_isClosed_subset
    (φ.open_source.mem_nhds (mem_chart_source E c))
  obtain ⟨C', hC', hCc', hCs'⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hC)
  obtain ⟨w, hw0, hw1, hwI⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := C)).isClosed_compl hCc'
    (disjoint_left.2 fun x hx hx' => hx (hCs' hx'))
  have hwC : ∀ y ∉ C, w y = 0 := fun y hy => hw0 fun h => hy (interior_subset h)
  let seg : (X × X) × I → E := fun q => φ q.1.1 + (q.2 : ℝ) • (φ q.1.2 - φ q.1.1)
  let F : (X × X) × I → X := fun q =>
    φ.symm (φ q.1.1 + ((q.2 : ℝ) * w q.1.2) • (φ q.1.2 - φ q.1.1))
  let U2 : Set ((X × X) × I) := (φ.source ×ˢ φ.source) ×ˢ univ
  have hU2 : IsOpen U2 := (φ.open_source.prod φ.open_source).prod isOpen_univ
  have h1 : ContinuousOn (fun q : (X × X) × I => φ q.1.1) U2 :=
    φ.continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn fun q hq => hq.1.1
  have h2 : ContinuousOn (fun q : (X × X) × I => φ q.1.2) U2 :=
    φ.continuousOn.comp (continuous_snd.comp continuous_fst).continuousOn fun q hq => hq.1.2
  have hseg : ContinuousOn seg U2 :=
    h1.add ((continuous_subtype_val.comp continuous_snd).continuousOn.smul (h2.sub h1))
  let O : Set ((X × X) × I) := U2 ∩ seg ⁻¹' φ.target
  have hO : IsOpen O := hseg.isOpen_inter_preimage hU2 φ.open_target
  let Q : Set (X × X) := {p | ∀ s : I, (p, s) ∈ O}
  have hQ : IsOpen Q := isOpen_forall_unit hO
  have hQs : ∀ p ∈ Q, p.1 ∈ φ.source ∧ p.2 ∈ φ.source := fun p hp => (hp 0).1.1
  have hFt : ∀ p ∈ Q, ∀ t : I,
      φ p.1 + ((t : ℝ) * w p.2) • (φ p.2 - φ p.1) ∈ φ.target := fun p hp t =>
    (hp ⟨(t : ℝ) * w p.2, unitInterval.mul_mem t.2 (hwI p.2)⟩).2
  have hF : ContinuousOn F (Q ×ˢ univ) := by
    have hsub : Q ×ˢ (univ : Set I) ⊆ U2 := fun q hq => ⟨hQs q.1 hq.1, mem_univ _⟩
    refine φ.continuousOn_symm.comp (f := fun q : (X × X) × I =>
      φ q.1.1 + ((q.2 : ℝ) * w q.1.2) • (φ q.1.2 - φ q.1.1)) ?_ fun q hq => hFt q.1 hq.1 q.2
    refine (h1.mono hsub).add (ContinuousOn.smul ?_ ((h2.mono hsub).sub (h1.mono hsub)))
    exact ((continuous_subtype_val.comp continuous_snd).mul
      (w.continuous.comp (continuous_snd.comp continuous_fst))).continuousOn
  let W : Set (X × X) := {p | p.2 ∉ C} ∪ Q
  have hW : IsOpen W := (hCc.isOpen_compl.preimage continuous_snd).union hQ
  classical
  let G : (X × X) × I → X := fun q => if q.1.2 ∈ C then F q else q.1.1
  have hGQ : ∀ q : (X × X) × I, q.1 ∈ Q → G q = F q := by
    intro q hq
    by_cases h : q.1.2 ∈ C
    · exact if_pos h
    · have : F q = q.1.1 := by
        simp only [F, hwC _ h, mul_zero, zero_smul, add_zero]
        exact φ.left_inv (hQs _ hq).1
      rw [this]
      exact if_neg h
  have hWQ : ∀ p ∈ W, p.2 ∈ C → p ∈ Q := fun p hp h => hp.resolve_left fun h' => h' h
  refine ⟨interior C', isOpen_interior, mem_interior_iff_mem_nhds.2 hC',
    ⟨W, hW, ?_, G, ?_, ?_, ?_⟩, ?_⟩
  · intro y
    by_cases h : y ∈ C
    · refine Or.inr fun s => ⟨⟨⟨hCs h, hCs h⟩, mem_univ _⟩, ?_⟩
      show φ y + (s : ℝ) • (φ y - φ y) ∈ φ.target
      rw [sub_self, smul_zero, add_zero]
      exact φ.map_source (hCs h)
    · exact Or.inl h
  · intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    rcases hq.1 with h | h
    · have hn : ∀ᶠ z in 𝓝 q, z.1.2 ∉ C :=
        (continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds
          (hCc.isOpen_compl.mem_nhds h)
      refine (continuous_fst.comp continuous_fst).continuousAt.congr ?_
      exact hn.mono fun z hz => (if_neg hz).symm
    · have hn : Q ×ˢ (univ : Set I) ∈ 𝓝 q := (hQ.prod isOpen_univ).mem_nhds ⟨h, mem_univ _⟩
      refine (hF.continuousAt hn).congr ?_
      filter_upwards [hn] with z hz
      exact (hGQ z hz.1).symm
  · intro p hp
    by_cases h : p.2 ∈ C
    · rw [hGQ (p, 0) (hWQ p hp h)]
      show φ.symm (φ p.1 + ((0 : ℝ) * w p.2) • (φ p.2 - φ p.1)) = p.1
      rw [zero_mul, zero_smul, add_zero]
      exact φ.left_inv (hQs p (hWQ p hp h)).1
    · exact if_neg h
  · intro y t
    by_cases h : y ∈ C
    · show (if y ∈ C then F ((y, y), t) else y) = y
      rw [if_pos h]
      show φ.symm (φ y + ((t : ℝ) * w y) • (φ y - φ y)) = y
      rw [sub_self, smul_zero, add_zero]
      exact φ.left_inv (hCs h)
    · exact if_neg h
  · intro p hp hV
    have h' : p.2 ∈ C' := interior_subset hV
    have h : p.2 ∈ C := interior_subset (hCs' h')
    have h1' : w p.2 = 1 := hw1 h'
    show G (p, 1) = p.2
    rw [hGQ (p, 1) (hWQ p hp h)]
    show φ.symm (φ p.1 + ((1 : ℝ) * w p.2) • (φ p.2 - φ p.1)) = p.2
    rw [h1', one_mul, one_smul, add_sub_cancel]
    exact φ.left_inv (hCs h)

theorem exists_deform (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [CompactSpace X] [T2Space X] :
    ∃ A : Deform X, ∀ p ∈ A.W, A.G (p, 1) = p.2 := by
  choose V hVo hcV B hB using fun c : X => exists_chartStep E c
  have key : ∀ l : Finset X, ∃ A : Deform X,
      ∀ p ∈ A.W, (∃ c ∈ l, p.2 ∈ V c) → A.G (p, 1) = p.2 := by
    classical
    intro l
    induction l using Finset.induction with
    | empty => exact ⟨Deform.refl, fun p _ ⟨c, hc, _⟩ => absurd hc (Finset.not_mem_empty c)⟩
    | @insert c l _ ih =>
      obtain ⟨A, hA⟩ := ih
      refine ⟨A.comp (B c), fun p hp h => ?_⟩
      show (B c).G ((A.G (p, 1), p.2), 1) = p.2
      have hm : (A.G (p, 1), p.2) ∈ (B c).W := (hp 1).2
      by_cases hc : p.2 ∈ V c
      · exact hB c _ hm hc
      · obtain ⟨c', hc', hV⟩ := h
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact absurd hV hc
        · rw [hA p (hp 1).1.1 ⟨c', hc', hV⟩]
          exact (B c).self _ _
  obtain ⟨l, hl⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ => mem_iUnion.2 ⟨x, hcV x⟩)
  obtain ⟨A, hA⟩ := key l
  refine ⟨A, fun p hp => hA p hp ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hl (mem_univ p.2))
  obtain ⟨hc, hV⟩ := mem_iUnion.1 hc
  exact ⟨c, hc, hV⟩

open ImplicitAtlas.Full ImplicitAtlas.Full.GW in
theorem Basic.proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X),
      ∃ N : Set (X × X), IsOpen N ∧ Set.diagonal X ⊆ N ∧
        ∀ {Y : Type} [TopologicalSpace Y] (f g : C(Y, X)),
          (∀ y : Y, (f y, g y) ∈ N) → ContinuousMap.Homotopic f g := by
  intro E X _ _ _ _ M
  haveI := M.compact
  haveI := M.hausdorff
  obtain ⟨A, hA⟩ := exists_deform (X := X) E
  refine ⟨A.W, A.isOpen, fun p hp => ?_, fun {Y} _ f g h => ⟨?_⟩⟩
  · obtain ⟨x, y⟩ := p
    obtain rfl : x = y := hp
    exact A.diag x
  · refine
      { toFun := fun q => A.G ((f q.2, g q.2), q.1)
        continuous_toFun := ?_
        map_zero_left := fun y => A.zero _ (h y)
        map_one_left := fun y => hA _ (h y) }
    exact A.cont.comp_continuous
      (((f.continuous.comp continuous_snd).prod_mk (g.continuous.comp continuous_snd)).prod_mk
        continuous_fst) fun q => ⟨h q.2, mem_univ _⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCloseMaps
end

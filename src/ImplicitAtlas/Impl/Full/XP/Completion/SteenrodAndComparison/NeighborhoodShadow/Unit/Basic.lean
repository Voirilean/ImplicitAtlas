import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.Basic

/-! (5.0.2) on a point: the unit normalization. A partition of a point has one
nonempty piece, so every nerve is a single vertex. -/

noncomputable section
open CategoryTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Unit

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem point_polyhedron : FinitePolyhedron _root_.Unit := by
  refine ⟨1, Set.univ, fun _ _ _ _ => Set.mem_univ _, ⟨?_⟩⟩
  letI : Unique {w : Fin 1 → ℝ // (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      {i | w i ≠ 0} ∈ (Set.univ : Set (Set (Fin 1)))} :=
    { default := ⟨fun _ => 1, fun _ => zero_le_one, by simp, Set.mem_univ _⟩
      uniq := fun w => by
        apply Subtype.ext
        funext i
        have h := w.2.2.1
        rw [Fin.sum_univ_one] at h
        rw [Subsingleton.elim i 0]
        exact h }
  exact Homeomorph.homeomorphOfUnique _ _

/-- The partition with one piece. -/
def whole : Pieces _root_.Unit where
  parts := {Set.univ}
  pairwiseDisjoint := by
    intro E hE F hF h
    exact (h ((Finset.mem_singleton.1 hE).trans (Finset.mem_singleton.1 hF).symm)).elim
  covers x := ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ _⟩

theorem face_mem {P : Pieces _root_.Unit} {E : ↥P.parts} {x : _root_.Unit} (h : x ∈ closure E.val) :
    () ∈ E.val := by
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, h⟩
  exact hy

theorem part_unique {P : Pieces _root_.Unit} {E F : ↥P.parts} (hE : () ∈ E.val) (hF : () ∈ F.val) :
    E = F := by
  by_contra h
  exact Set.disjoint_left.1 (P.pairwiseDisjoint E.2 F.2 (fun e => h (Subtype.ext e))) hE hF

theorem mem_label (P : Pieces _root_.Unit) : () ∈ (Shadow.label P ()).val :=
  (P.covers ()).choose_spec.2

theorem no_faces (P : Pieces _root_.Unit) (p : ℕ) : IsEmpty (nerveFaces P (p+1)) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨x, hx⟩ := T.2.2
  have h1 : 1 < T.1.card := by
    rw [T.2.1]
    omega
  obtain ⟨E, hE, F, hF, hne⟩ := Finset.one_lt_card.1 h1
  exact hne (part_unique (face_mem (hx E hE)) (face_mem (hx F hF)))

theorem group_eq_zero (P : Pieces _root_.Unit) (p : ℕ) (x : NerveGroup ℚ P (p+1)) : x = 0 := by
  haveI := no_faces P p
  exact Subsingleton.elim _ _

theorem column_eq_zero (P : Pieces _root_.Unit) (n : ℤ) (p : ℕ) (hn : n = -((p+1 : ℕ) : ℤ))
    (x : ((nerveSystem ℚ _root_.Unit).obj P).X n) : x = 0 := by
  subst hn
  apply (nerveBasis ℚ _root_.Unit P (p+1)).injective
  rw [map_zero]
  exact group_eq_zero P p _

/-- The unique vertex of the nerve. -/
def vtx (P : Pieces _root_.Unit) : nerveFaces P 0 :=
  ⟨{Shadow.label P ()}, Finset.card_singleton _, (), fun E hE => by
    rw [Finset.mem_singleton.1 hE]
    exact subset_closure (mem_label P)⟩

theorem vtx_unique (P : Pieces _root_.Unit) (v : nerveFaces P 0) : v = vtx P := by
  apply Subtype.ext
  obtain ⟨x, hx⟩ := v.2.2
  obtain ⟨E, hE⟩ := Finset.card_eq_one.1 (show v.val.card = 1 from v.2.1)
  have : E = Shadow.label P () :=
    part_unique (face_mem (hx E (by rw [hE]; exact Finset.mem_singleton_self _))) (mem_label P)
  change v.val = {Shadow.label P ()}
  rw [hE, this]

/-- A simplex with one vertex carries the positive sign. -/
theorem pullSign_one {I J : Type} [LinearOrder I] [LinearOrder J] (g : I → J) (S : Finset I)
    (h : ∀ a ∈ S, ∀ b ∈ S, a = b) : pullSign g S = 1 := by
  unfold pullSign inversions
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_), pow_zero]
  rintro ⟨a, b⟩ hab ⟨hlt, -⟩
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
  exact (ne_of_lt hlt) (h a ha b hb)

/-! ### The Steenrod unit -/

abbrev L := derivedLimit (nerveSystem ℚ _root_.Unit)

/-- The cochain with the vertex in column zero and nothing else. -/
def unitCochain : L.X (-(0 : ℤ)) := fun q σ =>
  match q, σ with
  | 0, σ => (nerveBasis ℚ _root_.Unit (σ 0) 0).symm (Finsupp.single (vtx (σ 0)) 1)
  | _+1, _ => 0

theorem chain_const (σ : Fin 1 →o Pieces _root_.Unit) (P : Pieces _root_.Unit) (h : σ 0 = P) :
    σ = OrderHom.const _ P := by
  apply DFunLike.ext
  intro i
  rw [Subsingleton.elim i 0]
  exact h

theorem column_one (x : L.X (-(0 : ℤ) - 1)) : x = 0 := by
  funext q σ
  exact column_eq_zero (σ 0) _ q (by push_cast; ring) _

theorem cycle_unique (b b' : L.cycles (-(0 : ℤ)))
    (h : L.homologyπ (-(0 : ℤ)) b = L.homologyπ (-(0 : ℤ)) b') : b = b' := by
  have ex : (ShortComplex.mk (L.toCycles (-(0 : ℤ) - 1) (-(0 : ℤ)))
      (L.homologyπ (-(0 : ℤ)))
      (L.toCycles_comp_homologyπ (-(0 : ℤ) - 1) (-(0 : ℤ)))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      (L.homologyIsCokernel (-(0 : ℤ) - 1) (-(0 : ℤ)) (by simp))
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex (b - b')
    (show L.homologyπ (-(0 : ℤ)) (b - b') = 0 by rw [map_sub, h, sub_self])
  replace hc : L.toCycles (-(0 : ℤ) - 1) (-(0 : ℤ)) c = b - b' := hc
  have hc0 : c = 0 := column_one c
  rw [hc0, map_zero] at hc
  exact sub_eq_zero.1 hc.symm

theorem unitCochain_closed (j : ℤ) (hj : j = -(0 : ℤ) + 1) :
    L.d (-(0 : ℤ)) j unitCochain = 0 := by
  subst hj
  funext q σ
  cases q with
  | zero =>
    have h : ∀ y : ((nerveSystem ℚ _root_.Unit).obj (σ 0)).X (-(0 : ℤ) + 1 - ((0 : ℕ) : ℤ)),
        y = 0 := fun y => by
      haveI : Subsingleton (((nerveSystem ℚ _root_.Unit).obj (σ 0)).X 1) :=
        nerveComplex_positive ℚ (σ 0) 1 one_pos
      exact Subsingleton.elim (α := ((nerveSystem ℚ _root_.Unit).obj (σ 0)).X 1) _ _
    exact h _
  | succ q =>
    cases q with
    | zero =>
      rw [derivedLimit_d_succ]
      have h1 : unitCochain 1 σ = 0 := rfl
      have key : (∑ k : Fin 2, (-1 : ℚ) ^ (k : ℕ) •
          (((nerveSystem ℚ _root_.Unit).step (σ.mono (Fin.le_def.2 (Nat.zero_le (k.succAbove 0)) :
            (0 : Fin 2) ≤ k.succAbove 0))).f (-(0 : ℤ) - ((0 : ℕ) : ℤ))
              (unitCochain 0 (faceChain σ k)))) = 0 := by
        have hstep : ∀ (P Q : Pieces _root_.Unit) (h : P ≤ Q),
            ((nerveSystem ℚ _root_.Unit).step h).f (-((0 : ℕ) : ℤ))
              ((nerveBasis ℚ _root_.Unit Q 0).symm (Finsupp.single (vtx Q) 1)) =
            (nerveBasis ℚ _root_.Unit P 0).symm (Finsupp.single (vtx P) 1) := by
          intro P Q h
          apply (nerveBasis ℚ _root_.Unit P 0).injective
          rw [nerveBasis_step, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          have hinj : Set.InjOn (NerveArrow.refine h).vertex (vtx Q).val := by
            intro a ha b hb _
            rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
          unfold ImplicitAtlas.Full.SA.nerveMap
          rw [Finsupp.linearCombination_single, one_smul, dif_pos hinj,
            vtx_unique P ((NerveArrow.refine h).imageFace (vtx Q) hinj)]
          congr 1
          letI := nerveOrder Q
          letI := nerveOrder P
          have : pullSign (NerveArrow.refine h).vertex (vtx Q).val = 1 :=
            pullSign_one _ _ fun a ha b hb => by
              rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
          rw [this, Int.cast_one]
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
        rw [← sub_eq_add_neg, sub_eq_zero]
        exact (hstep _ _ _).trans (hstep _ _ _).symm
      have hd : ((nerveSystem ℚ _root_.Unit).obj (σ 0)).d (-(0 : ℤ) - ((0+1 : ℕ) : ℤ))
          (-(0 : ℤ) - ((0+1 : ℕ) : ℤ) + 1) (unitCochain (0+1) σ) = 0 := by
        rw [h1]
        exact map_zero _
      erw [hd, key, smul_zero]
      refine (congrArg _ (zero_add _)).trans ?_
      rfl
    | succ q =>
      rw [derivedLimit_d_succ]
      have h1 : unitCochain (q+2) σ = 0 := rfl
      have h2 : ∀ τ : Fin (q+2) →o Pieces _root_.Unit, unitCochain (q+1) τ = 0 := fun _ => rfl
      simp only [h1, h2, map_zero, smul_zero, Finset.sum_const_zero, zero_add]
      rfl

theorem exists_unit_cycle : ∃ b : L.cycles (-(0 : ℤ)), L.iCycles (-(0 : ℤ)) b = unitCochain :=
  ⟨L.cyclesMk unitCochain (-(0 : ℤ) + 1) (by simp) (unitCochain_closed _ rfl),
    L.i_cyclesMk unitCochain (-(0 : ℤ) + 1) (by simp) (unitCochain_closed _ rfl)⟩

def b0 : L.cycles (-(0 : ℤ)) := exists_unit_cycle.choose

theorem projection_b0 (P : Pieces _root_.Unit) :
    Shadow.projection P 0 b0 = Finsupp.single (vtx P) 1 := by
  have h : L.iCycles (-(0 : ℤ)) b0 = unitCochain := exists_unit_cycle.choose_spec
  change nerveBasis ℚ _root_.Unit P 0 (L.iCycles (-(0 : ℤ)) b0 0 (OrderHom.const _ P)) = _
  rw [h]
  exact (nerveBasis ℚ _root_.Unit P 0).apply_symm_apply _

/-- A cycle with unit projections is the unit cycle. -/
theorem eq_b0 (b : L.cycles (-(0 : ℤ)))
    (hb : ∀ P : Pieces _root_.Unit, ∃ v : nerveFaces P 0,
      Shadow.projection P 0 b = Finsupp.single v 1) : b = b0 := by
  have hmono : Function.Injective (L.iCycles (-(0 : ℤ))) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hmono
  funext q σ
  cases q with
  | zero =>
    have hσ : σ = OrderHom.const _ (σ 0) := chain_const σ _ rfl
    have key : ∀ P : Pieces _root_.Unit,
        L.iCycles (-(0 : ℤ)) b 0 (OrderHom.const _ P) =
          L.iCycles (-(0 : ℤ)) b0 0 (OrderHom.const _ P) := by
      intro P
      obtain ⟨v, hv⟩ := hb P
      rw [vtx_unique P v, ← projection_b0 P] at hv
      exact (nerveBasis ℚ _root_.Unit P 0).injective hv
    rw [hσ]
    exact key (σ 0)
  | succ q =>
    have h : ∀ y z : ((nerveSystem ℚ _root_.Unit).obj (σ 0)).X (-(0 : ℤ) - ((q+1 : ℕ) : ℤ)),
        y = z := fun y z => by
      rw [column_eq_zero (σ 0) _ q (by push_cast; ring) y,
        column_eq_zero (σ 0) _ q (by push_cast; ring) z]
    exact h _ _

theorem steenrod_unit_iff (z : SteenrodH ℚ _root_.Unit 0) :
    Shadow.SteenrodUnit z ↔ L.homologyπ (-(0 : ℤ)) b0 = z := by
  constructor
  · rintro ⟨b, hb, hP⟩
    rw [eq_b0 b hP] at hb
    exact hb
  · intro h
    exact ⟨b0, h, fun P => ⟨vtx P, projection_b0 P⟩⟩

/-! ### The singular unit -/

abbrev S := singularChainComplex ℚ _root_.Unit

abbrev pt : Shadow.Simplex _root_.Unit 0 := ContinuousMap.const _ ()

instance : Unique (Shadow.Simplex _root_.Unit 0) :=
  { default := pt
    uniq := fun _ => ContinuousMap.ext fun _ => rfl }

theorem exists_point_cycle : ∃ a : S.cycles 0, Shadow.coefficients 0 a = Finsupp.single pt 1 := by
  have h : S.d 0 0 = 0 := S.shape 0 0 (by simp)
  have hx : (S.d 0 0) (Finsupp.single pt (1 : ℚ)) = 0 := by
    rw [h]
    rfl
  exact ⟨S.cyclesMk (Finsupp.single pt (1 : ℚ)) 0 (by simp) hx,
    S.i_cyclesMk (Finsupp.single pt (1 : ℚ)) 0 (by simp) hx⟩

def a0 : S.cycles 0 := exists_point_cycle.choose

theorem coefficients_a0 : Shadow.coefficients 0 a0 = Finsupp.single pt 1 :=
  exists_point_cycle.choose_spec

theorem singular_unit_unique : ∃! y, Shadow.SingularUnit y := by
  refine ⟨S.homologyπ 0 a0, ⟨a0, rfl, coefficients_a0⟩, ?_⟩
  rintro y ⟨a, ha, hc⟩
  have hmono : Function.Injective (S.iCycles 0) := (ModuleCat.mono_iff_injective _).1 inferInstance
  have : a = a0 := hmono (hc.trans coefficients_a0.symm)
  rw [← ha, this]

theorem simplexImage_pt (P : Pieces _root_.Unit) :
    Shadow.simplexImage P 0 pt = Finsupp.single (vtx P) 1 := by
  unfold Shadow.simplexImage
  letI := nerveOrder P
  have hT : Finset.univ.image (fun i : Fin (0+1) => Shadow.label P (pt (Shadow.vertex 0 i))) =
      {Shadow.label P ()} := by
    ext E
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hc : (Finset.univ.image (fun i : Fin (0+1) =>
        Shadow.label P (pt (Shadow.vertex 0 i)))).card = 0+1 ∧
      ∃ x : _root_.Unit, ∀ E ∈ Finset.univ.image (fun i : Fin (0+1) =>
        Shadow.label P (pt (Shadow.vertex 0 i))), x ∈ closure E.val := by
    rw [hT]
    exact ⟨Finset.card_singleton _, (vtx P).2.2⟩
  have hs : pullSign (fun i : Fin (0+1) => Shadow.label P (pt (Shadow.vertex 0 i)))
      Finset.univ = 1 :=
    pullSign_one _ _ fun a _ b _ => Subsingleton.elim (α := Fin 1) a b
  dsimp only
  split_ifs with h
  · rw [hs, Int.cast_one]
    congr 1
  · exact absurd (by convert hc) h

theorem nerveImage_eq (P : Pieces _root_.Unit) (a : S.cycles 0) :
    Shadow.nerveImage P 0 a =
      Shadow.coefficients 0 a pt • Finsupp.single (vtx P) 1 := by
  unfold Shadow.nerveImage
  have h : Shadow.coefficients 0 a = Finsupp.single pt (Shadow.coefficients 0 a pt) :=
    Finsupp.unique_single _
  conv_lhs => rw [h]
  rw [Finsupp.linearCombination_single, simplexImage_pt]

theorem matches_a0 : Shadow.Matches 0 (L.homologyπ (-(0 : ℤ)) b0) (S.homologyπ 0 a0) := by
  intro P
  refine ⟨⟨a0, rfl,
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.small_zero
      P a0⟩, fun a ha hsm b hb => ?_⟩
  have hb' : b = b0 := cycle_unique b b0 hb
  obtain ⟨e, he⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.compare
      P 0 a0 a
      (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.small_zero
        P a0) hsm ha.symm
  refine ⟨e, ?_⟩
  rw [← he, hb', projection_b0, nerveImage_eq P a0, coefficients_a0, Finsupp.single_eq_same,
    one_smul]

theorem unit_of_matches (y : VFC.HQ 0 _root_.Unit)
    (h : Shadow.Matches 0 (L.homologyπ (-(0 : ℤ)) b0) y) : Shadow.SingularUnit y := by
  obtain ⟨⟨a, ha, hsm⟩, hall⟩ := h whole
  obtain ⟨e, he⟩ := hall a ha hsm b0 rfl
  rw [group_eq_zero whole 0 e, map_zero, sub_eq_zero, projection_b0, nerveImage_eq] at he
  have h1 : Shadow.coefficients 0 a pt = 1 := by
    have := DFunLike.congr_fun he (vtx whole)
    rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
    exact this.symm
  refine ⟨a, ha, ?_⟩
  rw [← h1]
  exact Finsupp.unique_single _

theorem proved : ∃ h : FinitePolyhedron _root_.Unit,
    (∃! z, Shadow.SteenrodUnit z) ∧ (∃! y, Shadow.SingularUnit y) ∧
    ∀ z, Shadow.SteenrodUnit z →
      Shadow.SingularUnit (polyhedralImage _root_.Unit h 0 z) := by
  refine ⟨point_polyhedron, ⟨L.homologyπ (-(0 : ℤ)) b0, (steenrod_unit_iff _).2 rfl,
    fun z hz => ((steenrod_unit_iff z).1 hz).symm⟩, singular_unit_unique, fun z hz => ?_⟩
  rw [steenrod_unit_iff] at hz
  subst hz
  exact unit_of_matches _ (Classical.epsilon_spec
    (p := Shadow.Matches 0 (L.homologyπ (-(0 : ℤ)) b0)) ⟨_, matches_a0⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Unit
end

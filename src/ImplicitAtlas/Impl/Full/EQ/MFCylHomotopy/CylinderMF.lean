import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.Main
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push
import ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.ProdCells

/-!
# Cylinder MF-set `Y ⊔ (Y × Δ¹)`

For any MF-set `Y : MFSet I`, constructs the cylinder MF-set `cylMF Y : MFSet (I ⊕ I)` whose
members are `M_i` (on `.inl i`) and `M_i × Δ¹` (on `.inr i`), where the two end faces
`M_i × {v₀}` and `M_i × {v₁}` are identified with `M_i` (at `.inl i`), and the side faces
`M_i^{≤s} × Δ¹` are identified with `M_{child i s} × Δ¹` (at `.inr (child i s)`).
The inclusion `cylInlHom Y : Y → cylMF Y` is valid and injective on indices.
-/

noncomputable section

open Set Filter Topology Classical

namespace ImplicitAtlas.Full.EQ.MFCylHomotopy

open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFSimplex.Cells

/-! ### The standard simplex MF-set and endpoints of `Δ¹` -/

/-- The standard simplex MF-set `Δ` with `toFaceIndex = simplexFaceIndex`. -/
def stdSimplexMF : MFSet ℕ :=
  ⟨simplexFaceIndex, simplexMFSetValid.1, simplexMFSetValid.2⟩

/-- Vertex `0` of `Δ¹`: `(1, 0)`. -/
def v0 : (simplexCells 1).space :=
  ⟨fun i => if i = 0 then 1 else 0, by
    refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]⟩

/-- Vertex `1` of `Δ¹`: `(0, 1)`. -/
def v1 : (simplexCells 1).space :=
  ⟨fun i => if i = 1 then 1 else 0, by
    refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]⟩

/-- The `0`-th face of `Δ¹` (opposite vertex `0`), supported on `{1}`. -/
def face1_0 : (simplexCells 1).S :=
  ⟨Finset.univ.erase 0, ⟨1, by simp⟩⟩

/-- The `1`-st face of `Δ¹` (opposite vertex `1`), supported on `{0}`. -/
def face1_1 : (simplexCells 1).S :=
  ⟨Finset.univ.erase 1, ⟨0, by simp⟩⟩

/-- Coordinate map `Δ¹ → [0, 1]` sending `v0 ↦ 0` and `v1 ↦ 1`. -/
def tMap : C((simplexCells 1).space, unitInterval) where
  toFun x := ⟨x.1 1, ⟨x.2.1 1, by
    have hsum : x.1 0 + x.1 1 = 1 := by
      have := x.2.2
      rwa [Fin.sum_univ_two] at this
    have h0 : 0 ≤ x.1 0 := x.2.1 0
    linarith⟩⟩
  continuous_toFun :=
    ((continuous_apply (1 : Fin 2)).comp
      (continuous_induced_dom : Continuous (simplexCells 1).emb)).subtype_mk _

@[simp] theorem tMap_v0 : tMap v0 = 0 := by
  apply Subtype.ext; simp [tMap, v0]

@[simp] theorem tMap_v1 : tMap v1 = 1 := by
  apply Subtype.ext; simp [tMap, v1]

/-- Test whether a stratum of `Δ¹` is the top stratum. -/
def isTop1 (t : (simplexCells 1).S) : Bool :=
  decide (t = (simplexCells 1).top)

theorem isTop1_eq_true_iff (t : (simplexCells 1).S) :
    isTop1 t = true ↔ t = (simplexCells 1).top := by
  simp [isTop1]

theorem isTop1_eq_false_iff (t : (simplexCells 1).S) :
    isTop1 t = false ↔ t ≠ (simplexCells 1).top := by
  simp [isTop1]

/-- Endpoint of `Δ¹` associated to a proper stratum `t` of `Δ¹`. -/
def endPt (t : (simplexCells 1).S) : (simplexCells 1).space :=
  if (0 : Fin 2) ∈ t.1 then v0 else v1

theorem ne_top_cases (t : (simplexCells 1).S) (ht : t ≠ (simplexCells 1).top) :
    t = face1_1 ∨ t = face1_0 := by
  have hsub : t.1 ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => ht (Subtype.ext h)⟩
  have hcard_lt : t.1.card < 2 := by
    have := Finset.card_lt_card hsub
    simpa using this
  have hcard_pos : 0 < t.1.card := Finset.card_pos.2 t.2
  have hcard : t.1.card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
  fin_cases a
  · left; apply Subtype.ext; rw [ha]; ext x; fin_cases x <;> simp [face1_1]
  · right; apply Subtype.ext; rw [ha]; ext x; fin_cases x <;> simp [face1_0]

@[simp] theorem endPt_face1_1 : endPt face1_1 = v0 := by
  simp [endPt, face1_1]

@[simp] theorem endPt_face1_0 : endPt face1_0 = v1 := by
  simp [endPt, face1_0]

theorem strat_v0 : (simplexCells 1).strat v0 = face1_1 := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [simplexCells, v0, face1_1]

theorem strat_v1 : (simplexCells 1).strat v1 = face1_0 := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [simplexCells, v1, face1_0]

theorem strat_endPt {t : (simplexCells 1).S} (ht : t ≠ (simplexCells 1).top) :
    (simplexCells 1).strat (endPt t) = t := by
  rcases ne_top_cases t ht with rfl | rfl
  · rw [endPt_face1_1, strat_v0]
  · rw [endPt_face1_0, strat_v1]

theorem closedFace_ne_top {t : (simplexCells 1).S} (ht : t ≠ (simplexCells 1).top)
    (y : (simplexCells 1).space) :
    y ∈ (simplexCells 1).closedFace t ↔ y = endPt t := by
  constructor
  · intro hy
    rcases ne_top_cases t ht with rfl | rfl
    · rw [endPt_face1_1]
      apply Subtype.ext; funext i
      have h1 : y.1 1 = 0 := by
        by_contra hne
        have hmem : (1 : Fin 2) ∈ ((simplexCells 1).strat y).1 :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
        have := hy hmem
        simp [face1_1] at this
      have hsum : y.1 0 + y.1 1 = 1 := by
        have := y.2.2; rwa [Fin.sum_univ_two] at this
      fin_cases i
      · simp [v0]; linarith
      · simp [v0, h1]
    · rw [endPt_face1_0]
      apply Subtype.ext; funext i
      have h0 : y.1 0 = 0 := by
        by_contra hne
        have hmem : (0 : Fin 2) ∈ ((simplexCells 1).strat y).1 :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
        have := hy hmem
        simp [face1_0] at this
      have hsum : y.1 0 + y.1 1 = 1 := by
        have := y.2.2; rwa [Fin.sum_univ_two] at this
      fin_cases i
      · simp [v1, h0]
      · simp [v1]; linarith
  · rintro rfl
    change (simplexCells 1).strat (endPt t) ≤ t
    rw [strat_endPt ht]

theorem le_ne_top_iff {t : (simplexCells 1).S} (ht : t ≠ (simplexCells 1).top)
    (t' : (simplexCells 1).S) : t' ≤ t ↔ t' = t := by
  constructor
  · intro hle
    rcases ne_top_cases t ht with rfl | rfl
    · apply Subtype.ext
      obtain ⟨a, ha⟩ := t'.2
      have ha' := hle ha
      have ha0 : a = 0 := by fin_cases a <;> simp [face1_1] at ha' ⊢
      subst ha0
      ext x; fin_cases x
      · exact iff_of_true ha (by decide)
      · exact iff_of_false (fun h1 => by have := hle h1; simp [face1_1] at this) (by decide)
    · apply Subtype.ext
      obtain ⟨a, ha⟩ := t'.2
      have ha' := hle ha
      have ha1 : a = 1 := by fin_cases a <;> simp [face1_0] at ha' ⊢
      subst ha1
      ext x; fin_cases x
      · exact iff_of_false (fun h0 => by have := hle h0; simp [face1_0] at this) (by decide)
      · exact iff_of_true ha (by decide)
  · rintro rfl; exact le_rfl

theorem dim_ne_top {t : (simplexCells 1).S} (ht : t ≠ (simplexCells 1).top) :
    (simplexCells 1).dim t = 0 := by
  rcases ne_top_cases t ht with rfl | rfl <;> decide

theorem topDim_simplex1 : (simplexCells 1).topDim = 1 := by
  change (Finset.univ : Finset (Fin 2)).card - 1 = 1
  simp

/-! ### Construction of `cylMF Y` -/

section Cylinder

variable {I : Type} (Y : MFSet I)

/-- Objects of the cylinder MF-set on `I ⊕ I`. -/
def cylObj : I ⊕ I → PLCellsData
  | .inl i => Y.toFaceIndex.obj i
  | .inr i => (Y.toFaceIndex.obj i).prod (simplexCells 1)

/-- Child index on the cylinder summand, parametrized by `b = isTop1 t`. -/
def cylChildBool (i : I) (s : (Y.toFaceIndex.obj i).S) : Bool → I ⊕ I
  | true => .inr (Y.toFaceIndex.child i s)
  | false => .inl (Y.toFaceIndex.child i s)

/-- Inclusion map on the cylinder summand, parametrized by `b = isTop1 t`. -/
def cylInclBool (i : I) (s : (Y.toFaceIndex.obj i).S) (t : (simplexCells 1).S) :
    (b : Bool) → (cylObj Y (cylChildBool Y i s b)).space → (cylObj Y (.inr i)).space
  | true => fun x => (Y.toFaceIndex.incl i s x.1, x.2)
  | false => fun x => (Y.toFaceIndex.incl i s x, endPt t)

/-- Parent-face map on the cylinder summand, parametrized by `b = isTop1 t`. -/
def cylParentFaceBool (i : I) (s : (Y.toFaceIndex.obj i).S) (t : (simplexCells 1).S) :
    (b : Bool) → (cylObj Y (cylChildBool Y i s b)).S → (cylObj Y (.inr i)).S
  | true => fun u => (Y.toFaceIndex.parentFace i s u.1, u.2)
  | false => fun u => (Y.toFaceIndex.parentFace i s u, t)

/-- Child index map of the cylinder MF-set. -/
def cylChild : (j : I ⊕ I) → (cylObj Y j).S → I ⊕ I
  | .inl i, s => .inl (Y.toFaceIndex.child i s)
  | .inr i, (s, t) => cylChildBool Y i s (isTop1 t)

/-- Inclusion maps of the cylinder MF-set. -/
def cylIncl : (j : I ⊕ I) → (p : (cylObj Y j).S) →
    (cylObj Y (cylChild Y j p)).space → (cylObj Y j).space
  | .inl i, s => Y.toFaceIndex.incl i s
  | .inr i, (s, t) => cylInclBool Y i s t (isTop1 t)

/-- Parent-face maps of the cylinder MF-set. -/
def cylParentFace : (j : I ⊕ I) → (p : (cylObj Y j).S) →
    (cylObj Y (cylChild Y j p)).S → (cylObj Y j).S
  | .inl i, s => Y.toFaceIndex.parentFace i s
  | .inr i, (s, t) => cylParentFaceBool Y i s t (isTop1 t)

/-- The `FaceIndex` of the cylinder `Y ⊔ (Y × Δ¹)`. -/
def cylFaceIndex : FaceIndex (I ⊕ I) where
  obj := cylObj Y
  child := cylChild Y
  incl := cylIncl Y
  parentFace := cylParentFace Y

private theorem isFaceIdentification_cylBool (i : I) (s : (Y.toFaceIndex.obj i).S)
    (t : (simplexCells 1).S) (b : Bool) (hb : isTop1 t = b) :
    IsFaceIdentification (cylObj Y (.inr i)) (cylObj Y (cylChildBool Y i s b)) (s, t)
      (cylInclBool Y i s t b) (cylParentFaceBool Y i s t b) := by
  obtain ⟨hinj, hrange, ⟨eY, heY⟩, hstrat, hdim, hpl_fwd, gY, hgY_inv, hpl_bwd⟩ := Y.valid.2 i s
  have hM_pl : IsPLMap (simplexCells 1).emb (simplexCells 1).emb :=
    isPLMap_emb stdSimplexMF 1
  cases b
  · -- `b = false`, i.e. `t ≠ top`
    have hne : t ≠ (simplexCells 1).top := (isTop1_eq_false_iff t).1 hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ h
      exact hinj (congrArg Prod.fst h)
    · ext ⟨m, y⟩
      simp only [mem_range, PLCellsData.closedFace, mem_setOf_eq]
      change (∃ x, (Y.toFaceIndex.incl i s x, endPt t) = (m, y)) ↔
        m ∈ (Y.toFaceIndex.obj i).closedFace s ∧ y ∈ (simplexCells 1).closedFace t
      rw [closedFace_ne_top hne]
      constructor
      · rintro ⟨x, hxy⟩
        have hm : Y.toFaceIndex.incl i s x = m := congrArg Prod.fst hxy
        have hy : endPt t = y := congrArg Prod.snd hxy
        exact ⟨by rw [← hrange]; exact ⟨x, hm⟩, hy.symm⟩
      · rintro ⟨hm, rfl⟩
        rw [← hrange] at hm
        obtain ⟨x, rfl⟩ := hm
        exact ⟨x, rfl⟩
    · refine ⟨{
        toFun := fun u => ⟨((eY u : (Y.toFaceIndex.obj i).S), t), ⟨(eY u).2, le_rfl⟩⟩
        invFun := fun v => eY.symm ⟨v.1.1, v.2.1⟩
        left_inv := fun u => by simp
        right_inv := fun v => by
          apply Subtype.ext; apply Prod.ext
          · simp
          · exact ((le_ne_top_iff hne v.1.2).1 v.2.2).symm
        map_rel_iff' := by
          intro u₁ u₂
          change ((eY u₁ : (Y.toFaceIndex.obj i).S), t) ≤
            ((eY u₂ : (Y.toFaceIndex.obj i).S), t) ↔ u₁ ≤ u₂
          simp [Prod.mk_le_mk]
      }, fun u => by simp [heY, cylParentFaceBool]⟩
    · intro x
      exact Prod.ext (hstrat x) (strat_endPt hne)
    · intro u
      change (Y.toFaceIndex.obj i).dim (Y.toFaceIndex.parentFace i s u) +
        (simplexCells 1).dim t = (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).dim u
      rw [hdim u, dim_ne_top hne, add_zero]
    · obtain ⟨T, hcov, hT⟩ := hpl_fwd
      refine ⟨T, hcov, fun τ hτ => ?_⟩
      obtain ⟨L, hL⟩ := hT τ hτ
      let A : Euc (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).amb →ᵃ[ℝ]
          Euc ((Y.toFaceIndex.obj i).amb + 2) :=
        ((appendL (Y.toFaceIndex.obj i).amb 2).comp
          (LinearMap.inl ℝ _ _)).toAffineMap.comp L +
        AffineMap.const ℝ _ (appendL (Y.toFaceIndex.obj i).amb 2 (0, (endPt t).1))
      refine ⟨A, fun x hx => ?_⟩
      have h1 : (Y.toFaceIndex.obj i).emb (Y.toFaceIndex.incl i s x) =
          L ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).emb x) := hL x hx
      show appendL (Y.toFaceIndex.obj i).amb 2
          ((Y.toFaceIndex.obj i).emb (Y.toFaceIndex.incl i s x), (endPt t).1) =
        appendL (Y.toFaceIndex.obj i).amb 2
          (L ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).emb x), 0) +
        appendL (Y.toFaceIndex.obj i).amb 2 (0, (endPt t).1)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, h1]
    · refine ⟨fun p => gY p.1, fun x => hgY_inv x, ?_⟩
      obtain ⟨T, hcov, hT⟩ := hpl_bwd
      let proj : Euc ((Y.toFaceIndex.obj i).amb + 2) →ₗ[ℝ] Euc (Y.toFaceIndex.obj i).amb :=
        LinearMap.funLeft ℝ ℝ (Fin.castAdd 2)
      let inlL : Euc (Y.toFaceIndex.obj i).amb →ₗ[ℝ] Euc ((Y.toFaceIndex.obj i).amb + 2) :=
        (appendL (Y.toFaceIndex.obj i).amb 2).comp (LinearMap.inl ℝ _ _)
      let c0 : Euc ((Y.toFaceIndex.obj i).amb + 2) :=
        appendL (Y.toFaceIndex.obj i).amb 2 (0, (endPt t).1)
      let lift : Euc (Y.toFaceIndex.obj i).amb →ᵃ[ℝ] Euc ((Y.toFaceIndex.obj i).amb + 2) :=
        inlL.toAffineMap + AffineMap.const ℝ _ c0
      refine ⟨T.image (fun τ => τ.image lift), ?_, fun ρ hρ => ?_⟩
      · rintro _ ⟨⟨⟨m, y⟩, hmy⟩, rfl⟩
        have hy : y = endPt t := (closedFace_ne_top hne y).1 hmy.2
        have hm : (Y.toFaceIndex.obj i).emb m ∈ ⋃ τ ∈ T, convexHull ℝ (τ : Set _) :=
          hcov ⟨⟨m, hmy.1⟩, rfl⟩
        simp only [mem_iUnion] at hm ⊢
        obtain ⟨τ, hτ, hmτ⟩ := hm
        refine ⟨τ.image lift, Finset.mem_image_of_mem _ hτ, ?_⟩
        rw [Finset.coe_image]
        erw [← lift.image_convexHull]
        refine ⟨(Y.toFaceIndex.obj i).emb m, hmτ, ?_⟩
        rw [hy]
        show appendL _ 2 ((Y.toFaceIndex.obj i).emb m, 0) +
            appendL _ 2 (0, (endPt t).1) =
          appendL _ 2 ((Y.toFaceIndex.obj i).emb m, (endPt t).1)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hρ
        obtain ⟨L, hL⟩ := hT τ hτ
        refine ⟨L.comp proj.toAffineMap, fun p hp => ?_⟩
        have hproj : proj (((Y.toFaceIndex.obj i).prod (simplexCells 1)).emb p.1) =
            (Y.toFaceIndex.obj i).emb p.1.1 :=
          funext fun k => Fin.append_left _ _ k
        rw [Finset.coe_image] at hp
        erw [← lift.image_convexHull] at hp
        obtain ⟨u, hu, hup⟩ := hp
        have hu_eq : u = (Y.toFaceIndex.obj i).emb p.1.1 := by
          have hpu : proj (lift u) = u := by
            have hsum : lift u = appendL (Y.toFaceIndex.obj i).amb 2 (u, (endPt t).1) := by
              show appendL _ 2 (u, 0) + appendL _ 2 (0, (endPt t).1) = _
              rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
            rw [hsum]
            funext k
            exact Fin.append_left _ _ k
          have h2 := congrArg proj hup
          rw [hpu] at h2
          exact h2.trans hproj
        have h1 := hL ⟨p.1.1, p.2.1⟩ (by simpa only [← hu_eq] using hu)
        exact h1.trans (congrArg L hproj.symm)
  · -- `b = true`, i.e. `t = top`
    have htop : t = (simplexCells 1).top := (isTop1_eq_true_iff t).1 hb
    subst htop
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      dsimp only [cylInclBool] at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (hinj h1) h2
    · ext ⟨m, y⟩
      simp only [mem_range, PLCellsData.closedFace, mem_setOf_eq]
      change (∃ p : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).space × (simplexCells 1).space,
          (Y.toFaceIndex.incl i s p.1, p.2) = (m, y)) ↔
        m ∈ (Y.toFaceIndex.obj i).closedFace s ∧ y ∈ (simplexCells 1).closedFace (simplexCells 1).top
      constructor
      · rintro ⟨⟨x, y'⟩, hxy⟩
        exact ⟨by rw [← hrange]; exact ⟨x, congrArg Prod.fst hxy⟩,
          Finset.subset_univ _⟩
      · rintro ⟨hm, -⟩
        rw [← hrange] at hm
        obtain ⟨x, rfl⟩ := hm
        exact ⟨(x, y), rfl⟩
    · refine ⟨{
        toFun := fun u => ⟨((eY u.1 : (Y.toFaceIndex.obj i).S), u.2),
          ⟨(eY u.1).2, Finset.subset_univ _⟩⟩
        invFun := fun v => (eY.symm ⟨v.1.1, v.2.1⟩, v.1.2)
        left_inv := fun u => by simp
        right_inv := fun v => by apply Subtype.ext; apply Prod.ext <;> simp
        map_rel_iff' := by
          intro u₁ u₂
          change ((eY u₁.1 : (Y.toFaceIndex.obj i).S), u₁.2) ≤
            ((eY u₂.1 : (Y.toFaceIndex.obj i).S), u₂.2) ↔ u₁ ≤ u₂
          simp [Prod.mk_le_mk]
          exact Prod.le_def.symm
      }, fun u => by simp [heY, cylParentFaceBool]⟩
    · intro x
      exact Prod.ext (hstrat x.1) rfl
    · intro u
      change (Y.toFaceIndex.obj i).dim (Y.toFaceIndex.parentFace i s u.1) +
        (simplexCells 1).dim u.2 =
        (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).dim u.1 + (simplexCells 1).dim u.2
      rw [hdim u.1]
    · exact IsPLMap.prod hpl_fwd hM_pl
    · refine ⟨fun p => (gY p.1, p.2), fun x => Prod.ext (hgY_inv x.1) rfl, ?_⟩
      have hprod := IsPLMap.prod hpl_bwd hM_pl
      obtain ⟨T, hcov, hT⟩ := hprod
      refine ⟨T, ?_, fun ρ hρ => ?_⟩
      · rintro _ ⟨⟨⟨m, y⟩, hmy⟩, rfl⟩
        exact hcov ⟨(⟨m, hmy.1⟩, y), rfl⟩
      · obtain ⟨L, hL⟩ := hT ρ hρ
        refine ⟨L, fun p hp => ?_⟩
        exact hL (⟨p.1.1, p.2.1⟩, p.1.2) hp

theorem cylFaceIndex_valid : (cylFaceIndex Y).Valid := by
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    · exact Y.valid.1 i
    · exact isPLCells_prod_mf Y stdSimplexMF i 1
  · rintro (i | i) p
    · exact Y.valid.2 i p
    · rcases p with ⟨s, t⟩
      exact isFaceIdentification_cylBool Y i s t (isTop1 t) rfl

private theorem cast_cylObj_inr_space {i₁ i₂ : I} (h : i₁ = i₂)
    (x : ((Y.toFaceIndex.obj i₁).prod (simplexCells 1)).space) :
    cast (congrArg (cylFaceIndex Y).cell (congrArg Sum.inr h)) x =
      (cast (congrArg Y.toFaceIndex.cell h) x.1, x.2) := by
  subst h; rfl

private theorem cast_cylObj_inr_face {i₁ i₂ : I} (h : i₁ = i₂)
    (u : ((Y.toFaceIndex.obj i₁).prod (simplexCells 1)).S) :
    cast (congrArg (cylFaceIndex Y).face (congrArg Sum.inr h)) u =
      (cast (congrArg Y.toFaceIndex.face h) u.1, u.2) := by
  subst h; rfl

private theorem strict_inr_max (i : I) (s : (Y.toFaceIndex.obj i).S)
    (t : (simplexCells 1).S) (b : Bool) (hb : isTop1 t = b) (htop : t = (simplexCells 1).top)
    (hs : IsMax s) :
    ∃ h : cylChildBool Y i s b = .inr i,
      (∀ x : (cylFaceIndex Y).cell (cylChildBool Y i s b),
        cylInclBool Y i s t b x = cast (congrArg (cylFaceIndex Y).cell h) x) ∧
      (∀ u : (cylFaceIndex Y).face (cylChildBool Y i s b),
        cylParentFaceBool Y i s t b u = cast (congrArg (cylFaceIndex Y).face h) u) := by
  have hbtrue : b = true := by rw [← hb, isTop1_eq_true_iff]; exact htop
  subst hbtrue
  obtain ⟨h, hx, hu⟩ := Y.strict.1 i s hs
  refine ⟨congrArg Sum.inr h, fun x => ?_, fun u => ?_⟩
  · change (Y.toFaceIndex.incl i s x.1, x.2) = _
    rw [cast_cylObj_inr_space Y h x]
    exact Prod.ext (hx x.1) rfl
  · change (Y.toFaceIndex.parentFace i s u.1, u.2) = _
    rw [cast_cylObj_inr_face Y h u]
    exact Prod.ext (hu u.1) rfl

private theorem strict_inr_child (i : I) (s : (Y.toFaceIndex.obj i).S)
    (t : (simplexCells 1).S) (b : Bool) (hb : isTop1 t = b)
    (q : (cylFaceIndex Y).face (cylChildBool Y i s b)) :
    (cylFaceIndex Y).child (cylChildBool Y i s b) q =
      (cylFaceIndex Y).child (.inr i) (cylParentFaceBool Y i s t b q) := by
  cases b
  · change Sum.inl (Y.toFaceIndex.child (Y.toFaceIndex.child i s) q) =
      cylChildBool Y i (Y.toFaceIndex.parentFace i s q) (isTop1 t)
    rw [hb]
    exact congrArg Sum.inl (Y.strict.2.1 i s q)
  · rcases q with ⟨u, t'⟩
    change cylChildBool Y (Y.toFaceIndex.child i s) u (isTop1 t') =
      cylChildBool Y i (Y.toFaceIndex.parentFace i s u) (isTop1 t')
    cases isTop1 t'
    · exact congrArg Sum.inl (Y.strict.2.1 i s u)
    · exact congrArg Sum.inr (Y.strict.2.1 i s u)

private theorem strict_inr_incl_false_step (i : I) (s : (Y.toFaceIndex.obj i).S)
    (t : (simplexCells 1).S) (q : Y.toFaceIndex.face (Y.toFaceIndex.child i s))
    (b' : Bool) (hb' : b' = false)
    (h : Sum.inl (Y.toFaceIndex.child (Y.toFaceIndex.child i s) q) =
      cylChildBool Y i (Y.toFaceIndex.parentFace i s q) b')
    (x : Y.toFaceIndex.cell (Y.toFaceIndex.child (Y.toFaceIndex.child i s) q)) :
    (Y.toFaceIndex.incl i s (Y.toFaceIndex.incl (Y.toFaceIndex.child i s) q x), endPt t) =
      cylInclBool Y i (Y.toFaceIndex.parentFace i s q) t b'
        (cast (congrArg (cylFaceIndex Y).cell h) x) := by
  subst hb'
  have hY := Y.strict.2.1 i s q
  exact Prod.ext (Y.strict.2.2.1 i s q hY x) rfl

private theorem strict_inr_incl_true_step (i : I) (s : (Y.toFaceIndex.obj i).S)
    (u : Y.toFaceIndex.face (Y.toFaceIndex.child i s)) (t' : (simplexCells 1).S)
    (b' : Bool)
    (h : cylChildBool Y (Y.toFaceIndex.child i s) u b' =
      cylChildBool Y i (Y.toFaceIndex.parentFace i s u) b')
    (x : (cylFaceIndex Y).cell (cylChildBool Y (Y.toFaceIndex.child i s) u b')) :
    (Y.toFaceIndex.incl i s (cylInclBool Y (Y.toFaceIndex.child i s) u t' b' x).1,
        (cylInclBool Y (Y.toFaceIndex.child i s) u t' b' x).2) =
      cylInclBool Y i (Y.toFaceIndex.parentFace i s u) t' b'
        (cast (congrArg (cylFaceIndex Y).cell h) x) := by
  cases b'
  · have hY := Y.strict.2.1 i s u
    exact Prod.ext (Y.strict.2.2.1 i s u hY x) rfl
  · have hY := Y.strict.2.1 i s u
    have hc := cast_cylObj_inr_space Y hY x
    dsimp only [cylInclBool]
    rw [hc]
    exact Prod.ext (Y.strict.2.2.1 i s u hY x.1) rfl

private theorem strict_inr_incl_aux (i : I) (s : (Y.toFaceIndex.obj i).S)
    (t : (simplexCells 1).S) (b : Bool) (hb : isTop1 t = b)
    (q : (cylFaceIndex Y).face (cylChildBool Y i s b))
    (h : (cylFaceIndex Y).child (cylChildBool Y i s b) q =
      (cylFaceIndex Y).child (.inr i) (cylParentFaceBool Y i s t b q))
    (x : (cylFaceIndex Y).cell ((cylFaceIndex Y).child (cylChildBool Y i s b) q)) :
    cylInclBool Y i s t b ((cylFaceIndex Y).incl (cylChildBool Y i s b) q x) =
      (cylFaceIndex Y).incl (.inr i) (cylParentFaceBool Y i s t b q)
        (cast (congrArg (cylFaceIndex Y).cell h) x) := by
  cases b
  · exact strict_inr_incl_false_step Y i s t q (isTop1 t) hb h x
  · rcases q with ⟨u, t'⟩
    exact strict_inr_incl_true_step Y i s u t' (isTop1 t') h x

private theorem strict_inr_parent_false_step (i : I) (s : (Y.toFaceIndex.obj i).S)
    (t : (simplexCells 1).S) (q : Y.toFaceIndex.face (Y.toFaceIndex.child i s))
    (b' : Bool) (hb' : b' = false)
    (h : Sum.inl (Y.toFaceIndex.child (Y.toFaceIndex.child i s) q) =
      cylChildBool Y i (Y.toFaceIndex.parentFace i s q) b')
    (v : Y.toFaceIndex.face (Y.toFaceIndex.child (Y.toFaceIndex.child i s) q)) :
    (Y.toFaceIndex.parentFace i s (Y.toFaceIndex.parentFace (Y.toFaceIndex.child i s) q v), t) =
      cylParentFaceBool Y i (Y.toFaceIndex.parentFace i s q) t b'
        (cast (congrArg (cylFaceIndex Y).face h) v) := by
  subst hb'
  have hY := Y.strict.2.1 i s q
  exact Prod.ext (Y.strict.2.2.2 i s q hY v) rfl

private theorem strict_inr_parent_true_step (i : I) (s : (Y.toFaceIndex.obj i).S)
    (u : Y.toFaceIndex.face (Y.toFaceIndex.child i s)) (t' : (simplexCells 1).S)
    (b' : Bool)
    (h : cylChildBool Y (Y.toFaceIndex.child i s) u b' =
      cylChildBool Y i (Y.toFaceIndex.parentFace i s u) b')
    (v : (cylFaceIndex Y).face (cylChildBool Y (Y.toFaceIndex.child i s) u b')) :
    (Y.toFaceIndex.parentFace i s
          (cylParentFaceBool Y (Y.toFaceIndex.child i s) u t' b' v).1,
        (cylParentFaceBool Y (Y.toFaceIndex.child i s) u t' b' v).2) =
      cylParentFaceBool Y i (Y.toFaceIndex.parentFace i s u) t' b'
        (cast (congrArg (cylFaceIndex Y).face h) v) := by
  cases b'
  · have hY := Y.strict.2.1 i s u
    exact Prod.ext (Y.strict.2.2.2 i s u hY v) rfl
  · have hY := Y.strict.2.1 i s u
    have hc := cast_cylObj_inr_face Y hY v
    dsimp only [cylParentFaceBool]
    rw [hc]
    exact Prod.ext (Y.strict.2.2.2 i s u hY v.1) rfl

private theorem strict_inr_parent_aux (i : I) (s : (Y.toFaceIndex.obj i).S)
    (t : (simplexCells 1).S) (b : Bool) (hb : isTop1 t = b)
    (q : (cylFaceIndex Y).face (cylChildBool Y i s b))
    (h : (cylFaceIndex Y).child (cylChildBool Y i s b) q =
      (cylFaceIndex Y).child (.inr i) (cylParentFaceBool Y i s t b q))
    (v : (cylFaceIndex Y).face ((cylFaceIndex Y).child (cylChildBool Y i s b) q)) :
    cylParentFaceBool Y i s t b ((cylFaceIndex Y).parentFace (cylChildBool Y i s b) q v) =
      (cylFaceIndex Y).parentFace (.inr i) (cylParentFaceBool Y i s t b q)
        (cast (congrArg (cylFaceIndex Y).face h) v) := by
  cases b
  · exact strict_inr_parent_false_step Y i s t q (isTop1 t) hb h v
  · rcases q with ⟨u, t'⟩
    exact strict_inr_parent_true_step Y i s u t' (isTop1 t') h v

theorem cylFaceIndex_strict : strictFaces (cylFaceIndex Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | i) p hmax
    · obtain ⟨h, hx, ht⟩ := Y.strict.1 i p hmax
      exact ⟨congrArg Sum.inl h, fun x => hx x, fun t => ht t⟩
    · rcases p with ⟨s, t⟩
      have hs : IsMax s := fun s' hs' => (hmax (b := (s', t)) ⟨hs', le_rfl⟩).1
      have htop : t = (simplexCells 1).top :=
        le_antisymm (Finset.subset_univ _) (hmax (b := (s, (simplexCells 1).top))
          ⟨le_rfl, Finset.subset_univ _⟩).2
      exact strict_inr_max Y i s t (isTop1 t) rfl htop hs
  · rintro (i | i) p q
    · exact congrArg Sum.inl (Y.strict.2.1 i p q)
    · rcases p with ⟨s, t⟩
      exact strict_inr_child Y i s t (isTop1 t) rfl q
  · rintro (i | i) p q h x
    · exact Y.strict.2.2.1 i p q (Y.strict.2.1 i p q) x
    · rcases p with ⟨s, t⟩
      exact strict_inr_incl_aux Y i s t (isTop1 t) rfl q h x
  · rintro (i | i) p q h v
    · exact Y.strict.2.2.2 i p q (Y.strict.2.1 i p q) v
    · rcases p with ⟨s, t⟩
      exact strict_inr_parent_aux Y i s t (isTop1 t) rfl q h v

/-- The cylinder MF-set `Y ⊔ (Y × Δ¹)`. -/
def cylMF : MFSet (I ⊕ I) where
  toFaceIndex := cylFaceIndex Y
  valid := cylFaceIndex_valid Y
  strict := cylFaceIndex_strict Y

/-- The inclusion morphism `Y → cylMF Y` onto the `.inl` summand. -/
def cylInlHom : Y.toFaceIndex.Hom (cylMF Y).toFaceIndex where
  toFun := Sum.inl
  cellMap := fun _ => Equiv.refl _
  stratMap := fun _ => OrderIso.refl _

theorem cylInlHom_valid : (cylInlHom Y).Valid :=
  ⟨fun i => ⟨isPLMap_emb Y i, isPLMap_emb Y i, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩⟩

theorem cylInlHom_injective : Function.Injective (cylInlHom Y).toFun :=
  Sum.inl_injective

end Cylinder

end ImplicitAtlas.Full.EQ.MFCylHomotopy

end

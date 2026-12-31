import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Forget
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForward
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardFour
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplit

set_option synthInstance.maxHeartbeats 200000

/-!
# Continuity of `clutchClass` (`ClutchingClassCont`)

Proves `continuous_clutchClass`: for any `Genus0DMData C A` and `1 ≤ r_a`, `1 ≤ r_b`,
the clutching map `clutchClass : StableClasses 0 (2 + r_a) × StableClasses 0 (2 + r_b) →
StableClasses 0 (2 + (r_a + r_b))` is continuous, via the closed-graph theorem using
`forgetOpen`, `hData.reorder`, `clutchCurve_stabilize_left/right/four`, and
`exists_split_of_four_delta`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplitIso
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingContr
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardBase
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForward
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardFour
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingClassCont

/-- Closed-graph theorem into a compact target space. -/
private theorem continuous_of_isClosed_graph {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [CompactSpace β] {g : α → β}
    (hclosed : IsClosed {p : α × β | g p.1 = p.2}) : Continuous g := by
  rw [continuous_iff_isClosed]
  intro K hK
  have heq : g ⁻¹' K = Prod.fst '' ({p : α × β | g p.1 = p.2} ∩ (Set.univ ×ˢ K)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_prod, Set.mem_univ, true_and, Prod.exists]
    exact ⟨fun hx => ⟨x, g x, ⟨rfl, hx⟩, rfl⟩, fun ⟨_, y, ⟨hy, hyK⟩, rfl⟩ => hy ▸ hyK⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (hclosed.inter (isClosed_univ.prod hK))

/-- Any injection `Fin m ↪ Fin n` (`m ≤ n`) extends to a permutation of `Fin n`. -/
private theorem exists_perm_of_emb {m n : ℕ} (hmn : m ≤ n) (ι : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin m, σ.symm ⟨k.val, by omega⟩ = ι k := by
  let S : Set (Fin n) := {j | j.val < m}
  let T : Set (Fin n) := Set.range ι
  let e1 : S ≃ T :=
    { toFun := fun j => ⟨ι ⟨j.1.val, j.2⟩, ⟨⟨j.1.val, j.2⟩, rfl⟩⟩
      invFun := fun y => ⟨⟨y.2.choose.val, by omega⟩, y.2.choose.isLt⟩
      left_inv := fun j => by
        apply Subtype.ext; apply Fin.ext; dsimp only
        have h := ι.injective (⟨⟨j.1.val, j.2⟩, rfl⟩ : ι ⟨j.1.val, j.2⟩ ∈ T).choose_spec
        exact congrArg Fin.val h
      right_inv := fun y => Subtype.ext y.2.choose_spec }
  have hcard : Fintype.card (Sᶜ : Set (Fin n)) = Fintype.card (Tᶜ : Set (Fin n)) := by
    have h1 := Fintype.card_compl_set S
    have h2 := Fintype.card_compl_set T
    have h3 : Fintype.card S = Fintype.card T := Fintype.card_congr e1
    omega
  let e2 : (Sᶜ : Set (Fin n)) ≃ (Tᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcard
  let e : Equiv.Perm (Fin n) :=
    { toFun := fun j => if hj : j.val < m then ι ⟨j.val, hj⟩ else (e2 ⟨j, by simpa [S] using hj⟩).1
      invFun := fun y => if hy : y ∈ T then ⟨hy.choose.val, by omega⟩ else (e2.symm ⟨y, hy⟩).1
      left_inv := fun j => by
        by_cases hj : j.val < m
        · simp only [dif_pos hj]
          have hmem : ι ⟨j.val, hj⟩ ∈ T := ⟨⟨j.val, hj⟩, rfl⟩
          simp only [dif_pos hmem]
          exact Fin.ext (by simpa using congrArg Fin.val (ι.injective hmem.choose_spec))
        · simp only [dif_neg hj]
          have hnot : (e2 ⟨j, by simpa [S] using hj⟩).1 ∉ T := (e2 ⟨j, by simpa [S] using hj⟩).2
          simp only [dif_neg hnot]
          exact congrArg Subtype.val (e2.symm_apply_apply ⟨j, by simpa [S] using hj⟩)
      right_inv := fun y => by
        by_cases hy : y ∈ T
        · simp only [dif_pos hy, dif_pos hy.choose.isLt]
          exact hy.choose_spec
        · simp only [dif_neg hy]
          have hnot : ¬ (e2.symm ⟨y, hy⟩).1.val < m := (e2.symm ⟨y, hy⟩).2
          simp only [dif_neg hnot]
          exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, hy⟩) }
  exact ⟨e.symm, fun k => by simp [e, k.isLt]⟩

/-- Homeomorphism casting `StableClasses 0 a` to `StableClasses 0 b` along `a = b`. -/
def castStableClasses (C : DM.CurveMetrics) {a b : ℕ} (h : a = b) :
    @Homeomorph (StableClasses 0 a) (StableClasses 0 b)
      (C.curves 0 a).toUniformSpace.toTopologicalSpace
      (C.curves 0 b).toUniformSpace.toTopologicalSpace := by
  subst h; letI := C.curves 0 a; exact Homeomorph.refl _

def castStableMarked {a b : ℕ} (h : a = b) (W : StableMarked 0 a) : StableMarked 0 b := by
  subst h; exact W

theorem castStableClasses_mk (C : DM.CurveMetrics) {a b : ℕ} (h : a = b)
    (W : StableMarked 0 a) :
    castStableClasses C h (DMcoarsePoint _ W) = DMcoarsePoint _ (castStableMarked h W) := by
  subst h; rfl

private theorem auxIndex_castAdd {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin 2) :
    auxIndex 2 σ (Fin.castAdd n i) = Fin.castAdd n i := by
  rw [← finSumFinEquiv_apply_left, auxIndex_apply]; rfl

private theorem auxIndex_natAdd {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    auxIndex 2 σ (Fin.natAdd 2 j) = Fin.natAdd 2 (σ.symm j) := by
  rw [← finSumFinEquiv_apply_right, auxIndex_apply]; rfl

private theorem auxIndex_eq_emb {m n : ℕ} (hmn : m ≤ n) (ι : Fin (2 + m) ↪ Fin (2 + n))
    (h0 : ι (Fin.castAdd m ⟨0, by decide⟩) = Fin.castAdd n ⟨0, by decide⟩)
    (h1 : ι (Fin.castAdd m ⟨1, by decide⟩) = Fin.castAdd n ⟨1, by decide⟩)
    (hge2 : ∀ k : Fin m, 2 ≤ (ι (Fin.natAdd 2 k)).val)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ j : Fin m, σ.symm (Fin.castLE hmn j) =
      ⟨(ι (Fin.natAdd 2 j)).val - 2, by
        have := (ι (Fin.natAdd 2 j)).isLt; have := hge2 j; omega⟩)
    (k : Fin (2 + m)) :
    auxIndex 2 σ (Fin.castLE (Nat.add_le_add_left hmn 2) k) = ι k := by
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 =>
    change auxIndex 2 σ (Fin.castAdd n ⟨0, by decide⟩) = ι (Fin.castAdd m ⟨0, by decide⟩)
    rw [auxIndex_castAdd, h0]
  | 1 =>
    change auxIndex 2 σ (Fin.castAdd n ⟨1, by decide⟩) = ι (Fin.castAdd m ⟨1, by decide⟩)
    rw [auxIndex_castAdd, h1]
  | kv' + 2 =>
    let j : Fin m := ⟨kv', by omega⟩
    have hkj : (⟨kv' + 2, hkv⟩ : Fin (2 + m)) = Fin.natAdd 2 j := Fin.ext (by simp [Fin.natAdd, j]; omega)
    have harg : Fin.castLE (Nat.add_le_add_left hmn 2) ⟨kv' + 2, hkv⟩ =
        Fin.natAdd 2 (Fin.castLE hmn j) := Fin.ext (by simp [Fin.natAdd, j]; omega)
    rw [harg, auxIndex_natAdd, hσ j, hkj]
    exact Fin.ext (Nat.add_sub_of_le (hge2 j))

private theorem dropAux_castStableMarked {a d b : ℕ} (hEq : b = a + d)
    (U : StableMarked 0 b) (W : MarkedCurve 0 b) (hcurve : U.val.curve = W.curve)
    (ι : Fin a ↪ Fin b)
    (hmark : ∀ k : Fin a, U.val.mark ⟨k.val, by omega⟩ =
      cast (congrArg NodalCurve.C hcurve.symm) (W.mark (ι k))) :
    dropAux (n := a) (r := d) (castStableMarked hEq U).val =
      ClutchingContr.restrictMarks W ι := by
  subst hEq
  cases U with | mk Uv hUs =>
    cases Uv with | mk Uc Um =>
      cases W with | mk Wc Wm =>
        dsimp only at hcurve hmark
        subst hcurve
        unfold castStableMarked dropAux ClutchingContr.restrictMarks
        dsimp only; congr 1; funext k; exact hmark k

private theorem exists_contraction_of_eq {k : ℕ} {A B C : MarkedCurve 0 k} (h : A = B) :
    (∃ p : A.curve.C → C.curve.C, Contraction A C p) ↔
    (∃ p : B.curve.C → C.curve.C, Contraction B C p) := by
  subst h; exact Iff.rfl

/-- Any order-preserving-on-`{0,1}` mark embedding `ι : Fin (2 + m) ↪ Fin (2 + n)` (`1 ≤ m ≤ n`)
induces a continuous forgetful map on genus-0 `StableClasses` characterized by contractions. -/
theorem exists_forgetEmb (C : DM.CurveMetrics) (A : DM.CurveCharts) (hData : Genus0DMData C A)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (ι : Fin (2 + m) ↪ Fin (2 + n))
    (h0 : ι ⟨0, by omega⟩ = ⟨0, by omega⟩) (h1 : ι ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    letI := C.curves 0 (2 + n)
    letI := C.curves 0 (2 + m)
    ∃ f : StableClasses 0 (2 + n) → StableClasses 0 (2 + m), Continuous f ∧
      ∀ (W : StableMarked 0 (2 + n)) (T : StableMarked 0 (2 + m)),
        f (DMcoarsePoint _ W) = DMcoarsePoint _ T ↔
          ∃ p : W.val.curve.C → T.val.curve.C,
            Contraction (ClutchingContr.restrictMarks W.val ι) T.val p := by
  letI := C.curves 0 (2 + n)
  letI := C.curves 0 (2 + m)
  have hge2 : ∀ k : Fin m, 2 ≤ (ι ⟨2 + k.val, by omega⟩).val := by
    intro k
    have hne0 : ι ⟨2 + k.val, by omega⟩ ≠ ⟨0, by omega⟩ := fun h => by
      have := congrArg Fin.val (ι.injective (h.trans h0.symm)); dsimp at this; omega
    have hne1 : ι ⟨2 + k.val, by omega⟩ ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val (ι.injective (h.trans h1.symm)); dsimp at this; omega
    have h0' : (ι ⟨2 + k.val, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
    have h1' : (ι ⟨2 + k.val, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
    omega
  let ι_aux : Fin m ↪ Fin n :=
    { toFun := fun k => ⟨(ι ⟨2 + k.val, by omega⟩).val - 2, by omega⟩
      inj' := fun k₁ k₂ h => by
        have hval := congrArg Fin.val h; dsimp only at hval
        have h1' := hge2 k₁; have h2' := hge2 k₂
        have heq : ι ⟨2 + k₁.val, by omega⟩ = ι ⟨2 + k₂.val, by omega⟩ := Fin.ext (by omega)
        have h3 := congrArg Fin.val (ι.injective heq); dsimp at h3
        exact Fin.ext (by omega) }
  obtain ⟨σ, hσ⟩ := exists_perm_of_emb hmn ι_aux
  have ha : ∀ k (h : stableRange 0 k), atlasComparison C (A 0 k h) := by
    intro k hk
    rcases Nat.exists_eq_add_of_le (show 2 ≤ k by unfold stableRange at hk; omega) with ⟨r, rfl⟩
    exact hData.atlas r hk
  have hl : ∀ k, stableRange 0 k → lastSectionComparison C 0 k := by
    intro k hk
    rcases Nat.exists_eq_add_of_le (show 2 ≤ k by unfold stableRange at hk; omega) with ⟨r, rfl⟩
    exact hData.lastSection r hk
  let d := n - m
  have hEq : (2 + m) + d = 2 + n := by omega
  letI := C.curves 0 ((2 + m) + d)
  have hsr_m : stableRange 0 (2 + m) := by unfold stableRange; omega
  obtain ⟨f₀, hf₀_cont, _, hf₀_eq⟩ := forgetOpen ha hl hsr_m d
  have hreord : @Continuous _ _ (C.curves 0 (2 + n)).toUniformSpace.toTopologicalSpace
      (C.curves 0 (2 + n)).toUniformSpace.toTopologicalSpace (reorderClass (g := 0) (n := 2) σ) :=
    hData.reorder 0 n σ (by unfold stableRange; omega)
  let eCast := castStableClasses C hEq.symm
  have hcomp : @Continuous _ _ (C.curves 0 (2 + n)).toUniformSpace.toTopologicalSpace
      (C.curves 0 (2 + m)).toUniformSpace.toTopologicalSpace
      (f₀ ∘ (eCast ∘ reorderClass (g := 0) (n := 2) σ)) :=
    @Continuous.comp _ _ _ (C.curves 0 (2 + n)).toUniformSpace.toTopologicalSpace
      (C.curves 0 ((2 + m) + d)).toUniformSpace.toTopologicalSpace
      (C.curves 0 (2 + m)).toUniformSpace.toTopologicalSpace _ _ hf₀_cont
      (@Continuous.comp _ _ _ (C.curves 0 (2 + n)).toUniformSpace.toTopologicalSpace
        (C.curves 0 (2 + n)).toUniformSpace.toTopologicalSpace
        (C.curves 0 ((2 + m) + d)).toUniformSpace.toTopologicalSpace _ _
        eCast.continuous_toFun hreord)
  refine ⟨f₀ ∘ eCast ∘ reorderClass (g := 0) (n := 2) σ, hcomp, fun W T => ?_⟩
  let W' : StableMarked 0 ((2 + m) + d) := castStableMarked hEq.symm (reindexStable W σ)
  have haux_eq : ∀ k : Fin (2 + m), auxIndex 2 σ ⟨k.val, by omega⟩ = ι k :=
    auxIndex_eq_emb hmn ι h0 h1 hge2 σ hσ
  have hdrop : dropAux (n := 2 + m) (r := d) W'.val = ClutchingContr.restrictMarks W.val ι :=
    dropAux_castStableMarked hEq.symm (reindexStable W σ) W.val rfl ι
      (fun k => congrArg W.val.mark (haux_eq k))
  have hf_W : (f₀ ∘ eCast ∘ reorderClass (g := 0) (n := 2) σ) (DMcoarsePoint _ W) =
      f₀ (DMcoarsePoint _ W') := by
    change f₀ (eCast (DMcoarsePoint _ (reindexStable W σ))) = f₀ (DMcoarsePoint _ W')
    rw [castStableClasses_mk]
  rw [hf_W]
  constructor
  · intro heq
    obtain ⟨s⟩ := stabilize hl hsr_m d W'
    have hst : DMcoarsePoint _ s.target = DMcoarsePoint _ T := (hf₀_eq W' s).symm.trans heq
    obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ _ _).mp hst)
    exact (exists_contraction_of_eq hdrop).mp
      ⟨e.hom ∘ s.contract, contraction_trans s.contracts (Contraction.iso e)⟩
  · intro hex
    obtain ⟨p, hp⟩ := (exists_contraction_of_eq hdrop).mpr hex
    exact hf₀_eq W' ⟨hsr_m, T, p, hp⟩

/-- Main theorem: `clutchClass` is continuous for `1 ≤ r_a` and `1 ≤ r_b`. -/
theorem continuous_clutchClass (C : DM.CurveMetrics) (A : DM.CurveCharts) (hData : Genus0DMData C A)
    {r_a r_b : ℕ} (hr_a : 1 ≤ r_a) (hr_b : 1 ≤ r_b) :
    letI := C.curves 0 (2 + r_a)
    letI := C.curves 0 (2 + r_b)
    letI := C.curves 0 (2 + (r_a + r_b))
    Continuous (clutchClass (r_a := r_a) (r_b := r_b)) := by
  letI := C.curves 0 (2 + r_a)
  letI := C.curves 0 (2 + r_b)
  letI := C.curves 0 (2 + (r_a + r_b))
  letI := C.curves 0 4
  haveI : CompactSpace (StableClasses 0 (2 + (r_a + r_b))) :=
    (hData.atlas (r_a + r_b) (by unfold stableRange; omega)).1
  haveI : T2Space (StableClasses 0 (2 + r_a)) :=
    (hData.atlas r_a (by unfold stableRange; omega)).2.1
  haveI : T2Space (StableClasses 0 (2 + r_b)) :=
    (hData.atlas r_b (by unfold stableRange; omega)).2.1
  haveI : T2Space (StableClasses 0 4) :=
    (hData.atlas 2 (by unfold stableRange; omega)).2.1
  obtain ⟨fL, hfL_cont, hfL_iff⟩ := exists_forgetEmb C A hData hr_a (by omega)
    (leftMarkEmb r_a r_b) (by ext; simp [leftMarkEmb]) (by ext; simp [leftMarkEmb])
  obtain ⟨fR, hfR_cont, hfR_iff⟩ := exists_forgetEmb C A hData hr_b (by omega)
    (rightMarkEmb r_a r_b) (by ext; simp [rightMarkEmb]) (by ext; simp [rightMarkEmb])
  have hf4_all : ∀ (i : Fin r_a) (j : Fin r_b),
      ∃ f : StableClasses 0 (2 + (r_a + r_b)) → StableClasses 0 4, Continuous f ∧
        ∀ (W : StableMarked 0 (2 + (r_a + r_b))) (T : StableMarked 0 4),
          f (DMcoarsePoint _ W) = DMcoarsePoint _ T ↔
            ∃ p, Contraction (ClutchingContr.restrictMarks W.val (fourMarkEmb r_a r_b i j)) T.val p :=
    fun i j => exists_forgetEmb C A hData (m := 2) (by omega) (by omega)
      (fourMarkEmb r_a r_b i j) (by ext; simp [fourMarkEmb]) (by ext; simp [fourMarkEmb])
  let f4 : Fin r_a → Fin r_b → StableClasses 0 (2 + (r_a + r_b)) → StableClasses 0 4 :=
    fun i j => (hf4_all i j).choose
  have hf4_cont : ∀ i j, Continuous (f4 i j) := fun i j => (hf4_all i j).choose_spec.1
  have hf4_iff : ∀ i j W T, f4 i j (DMcoarsePoint _ W) = DMcoarsePoint _ T ↔
      ∃ p, Contraction (ClutchingContr.restrictMarks W.val (fourMarkEmb r_a r_b i j)) T.val p :=
    fun i j => (hf4_all i j).choose_spec.2
  have hL_clutch : ∀ (X : StableMarked 0 (2 + r_a)) (Y : StableMarked 0 (2 + r_b)),
      fL (DMcoarsePoint _ (clutchStable X Y)) = DMcoarsePoint _ X := by
    intro X Y
    obtain ⟨B, hB⟩ := Quotient.exists_rep (fL (DMcoarsePoint _ (clutchStable X Y)))
    obtain ⟨p, hp⟩ := (hfL_iff (clutchStable X Y) B).mp hB.symm
    obtain ⟨e⟩ := clutchCurve_stabilize_left hr_a X Y B hp
    rw [← hB]
    exact (DMcoarsePoint_eq _ _ _).mpr (markedIso_iff_nonemptyIso.mpr ⟨e.symm⟩)
  have hR_clutch : ∀ (X : StableMarked 0 (2 + r_a)) (Y : StableMarked 0 (2 + r_b)),
      fR (DMcoarsePoint _ (clutchStable X Y)) = DMcoarsePoint _ Y := by
    intro X Y
    obtain ⟨B, hB⟩ := Quotient.exists_rep (fR (DMcoarsePoint _ (clutchStable X Y)))
    obtain ⟨p, hp⟩ := (hfR_iff (clutchStable X Y) B).mp hB.symm
    obtain ⟨e⟩ := clutchCurve_stabilize_right hr_b X Y B hp
    rw [← hB]
    exact (DMcoarsePoint_eq _ _ _).mpr (markedIso_iff_nonemptyIso.mpr ⟨e.symm⟩)
  have h4_clutch : ∀ (X : StableMarked 0 (2 + r_a)) (Y : StableMarked 0 (2 + r_b))
      (i : Fin r_a) (j : Fin r_b),
      f4 i j (DMcoarsePoint _ (clutchStable X Y)) = DMcoarsePoint _ delta02_13 := by
    intro X Y i j
    obtain ⟨B, hB⟩ := Quotient.exists_rep (f4 i j (DMcoarsePoint _ (clutchStable X Y)))
    obtain ⟨p, hp⟩ := (hf4_iff i j (clutchStable X Y) B).mp hB.symm
    obtain ⟨e⟩ := clutchCurve_stabilize_four X Y i j B hp
    rw [← hB]
    exact (DMcoarsePoint_eq _ _ _).mpr (markedIso_iff_nonemptyIso.mpr ⟨e⟩)
  apply continuous_of_isClosed_graph
  have hgraph : {q : (StableClasses 0 (2 + r_a) × StableClasses 0 (2 + r_b)) ×
      StableClasses 0 (2 + (r_a + r_b)) | clutchClass q.1 = q.2} =
      {q | fL q.2 = q.1.1} ∩ {q | fR q.2 = q.1.2} ∩
      ⋂ (i : Fin r_a) (j : Fin r_b), {q | f4 i j q.2 = DMcoarsePoint _ delta02_13} := by
    ext ⟨⟨x, y⟩, w⟩
    obtain ⟨X, rfl⟩ := Quotient.exists_rep x
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep y
    obtain ⟨W, rfl⟩ := Quotient.exists_rep w
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      have h' : DMcoarsePoint _ (clutchStable X Y) = DMcoarsePoint _ W := h
      change (fL (DMcoarsePoint _ W) = DMcoarsePoint _ X ∧ fR (DMcoarsePoint _ W) = DMcoarsePoint _ Y) ∧
        ∀ i j, f4 i j (DMcoarsePoint _ W) = DMcoarsePoint _ delta02_13
      rw [← h']
      exact ⟨⟨hL_clutch X Y, hR_clutch X Y⟩, fun i j => h4_clutch X Y i j⟩
    · rintro ⟨⟨hL, hR⟩, h4⟩
      change fL (DMcoarsePoint _ W) = DMcoarsePoint _ X at hL
      change fR (DMcoarsePoint _ W) = DMcoarsePoint _ Y at hR
      have h4' : ∀ (i : Fin r_a) (j : Fin r_b),
          ∃ p, Contraction (ClutchingContr.restrictMarks W.val (fourMarkEmb r_a r_b i j))
            delta02_13.val p := fun i j => (hf4_iff i j W delta02_13).mp (h4 i j)
      obtain ⟨D⟩ := exists_split_of_four_delta hr_a hr_b W h4'
      have hW_eq : DMcoarsePoint _ W = DMcoarsePoint _ (clutchStable (splitLeft D) (splitRight D)) :=
        (DMcoarsePoint_eq _ _ _).mpr (markedIso_iff_nonemptyIso.mpr ⟨splitIso D⟩)
      have hX_eq : DMcoarsePoint _ (splitLeft D) = DMcoarsePoint _ X := by
        rw [← hL, hW_eq, hL_clutch]
      have hY_eq : DMcoarsePoint _ (splitRight D) = DMcoarsePoint _ Y := by
        rw [← hR, hW_eq, hR_clutch]
      change clutchClass (DMcoarsePoint _ X, DMcoarsePoint _ Y) = DMcoarsePoint _ W
      rw [← hX_eq, ← hY_eq, hW_eq]; rfl
  rw [hgraph]
  refine ((isClosed_eq (hfL_cont.comp continuous_snd) (continuous_fst.comp continuous_fst)).inter
    (isClosed_eq (hfR_cont.comp continuous_snd) (continuous_snd.comp continuous_fst))).inter ?_
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((hf4_cont i j).comp continuous_snd) continuous_const

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingClassCont
end

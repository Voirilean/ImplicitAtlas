import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFPLTriRel.Main
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL
import ImplicitAtlas.Impl.Full.EQ.MFProductOrient.Proof
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.Main

/-!
Coherent ordered PL triangulations of all members of an MF-set (Pardon, Lemma 8.7.7).

The members are triangulated by induction on their dimension.  A member which is the image of a
standard simplex gets the images of all faces of that simplex.  Every other member receives on
its proper faces the triangulations already chosen for the lower dimensional members; strict
transitivity of the face identifications makes these agree on overlaps, and the relative
triangulation lemma extends them over the whole member.
-/

open Set
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFTriCoherent

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

/-! ### Simplices and triangulations -/

abbrev Δ (n : ℕ) : Type := (simplexCells n).space

abbrev Par (X : Type) : Type := (n : ℕ) × (Δ n → X)

/-- `T` is an ordered PL triangulation of the part `B` of `M`. -/
def Tri (M : PLCellsData) (B : Set M.space) (T : Set (Par M.space)) : Prop :=
  T.Finite ∧
  (∀ p ∈ T, Function.Injective p.2 ∧ Set.range p.2 ⊆ B ∧
    IsPLMap (simplexCells p.1).emb (fun v => M.emb (p.2 v)) ∧
    (∃ g : M.space → (simplexCells p.1).space,
      (∀ v, g (p.2 v) = v) ∧
      IsPLMap (fun x : Set.range p.2 => M.emb x.val)
        (fun x => (simplexCells p.1).emb (g x.val))) ∧
    ∀ s : (simplexCells p.1).S,
      (⟨simplexFaceIndex.child p.1 s, p.2 ∘ simplexFaceIndex.incl p.1 s⟩ ∈ T)) ∧
  ∀ x ∈ B, ∃! p, p ∈ T ∧ ∃ v : (simplexCells p.1).space,
    (∀ j, 0 < v.val j) ∧ p.2 v = x

/-- The barycentre of the standard simplex. -/
def bary (n : ℕ) : Δ n :=
  ⟨fun _ => ((n : ℝ) + 1)⁻¹, ⟨fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)⟩⟩

lemma bary_pos (n : ℕ) : ∀ j, 0 < (bary n).val j := by
  intro j
  show (0 : ℝ) < ((n : ℝ) + 1)⁻¹
  positivity

lemma dense_open (n : ℕ) (v : Δ n) : v ∈ closure {w : Δ n | ∀ j, 0 < w.val j} := by
  have hle : ∀ k : ℕ, (1 : ℝ) / (k + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  have hmem : ∀ k : ℕ, (1 - (1 : ℝ) / (k + 1)) • v.val + ((1 : ℝ) / (k + 1)) • (bary n).val ∈
      stdSimplex ℝ (Fin (n + 1)) := fun k =>
    convex_stdSimplex ℝ (Fin (n + 1)) v.2 (bary n).2 (by linarith [hle k]) (hpos k).le (by ring)
  let γ : ℕ → Δ n := fun k => ⟨_, hmem k⟩
  refine mem_closure_of_tendsto (f := γ) (b := Filter.atTop) ?_
    (Filter.Eventually.of_forall fun k j => ?_)
  · apply tendsto_subtype_rng.2
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul
      (tendsto_const_nhds (x := v.val))).add (h0.smul (tendsto_const_nhds (x := (bary n).val)))
    simpa [γ] using h1
  · have h1 : 0 ≤ (1 - (1 : ℝ) / (k + 1)) * v.val j :=
      mul_nonneg (by linarith [hle k]) (v.2.1 j)
    have h2 : 0 < (1 : ℝ) / (k + 1) * (bary n).val j := mul_pos (hpos k) (bary_pos n j)
    exact add_pos_of_nonneg_of_pos h1 h2

/-- A PL simplex whose open part lies in a closed set lies in that set. -/
lemma range_subset_of_open {M : PLCellsData} {n : ℕ} {q : Δ n → M.space}
    (hq : IsPLMap (simplexCells n).emb (fun v => M.emb (q v))) {F : Set M.space} (hF : IsClosed F)
    (h : ∀ v : Δ n, (∀ j, 0 < v.val j) → q v ∈ F) : range q ⊆ F := by
  have hc : Continuous q := by
    have := MFChainOps.IsPLMap.continuous_induced hq
    exact continuous_induced_rng.2 this
  rintro _ ⟨v, rfl⟩
  have : closure {w : Δ n | ∀ j, 0 < w.val j} ⊆ q ⁻¹' F :=
    closure_minimal h (hF.preimage hc)
  exact this (dense_open n v)

lemma isClosed_closedFace {M : PLCellsData} (hM : M.IsPLCells) (t : M.S) :
    IsClosed (M.closedFace t) := by
  rw [← isOpen_compl_iff]
  have h : (M.closedFace t)ᶜ = ⋃ u ∈ {u : M.S | ¬ u ≤ t}, {x | u ≤ M.strat x} := by
    ext x
    simp only [PLCellsData.closedFace, mem_compl_iff, mem_setOf_eq, mem_iUnion, exists_prop]
    constructor
    · intro hx; exact ⟨M.strat x, hx, le_rfl⟩
    · rintro ⟨u, hu, hux⟩ hx; exact hu (le_trans hux hx)
  rw [h]
  exact isOpen_biUnion fun u _ => hM.2.2.1 u

/-- A triangulation is exhausted by any of its parts which already covers by open parts. -/
lemma tri_eq_of_cover {M : PLCellsData} {U S : Set (Par M.space)} (hU : Tri M univ U) (hSU : S ⊆ U)
    (hS : ∀ x : M.space, ∃ p ∈ S, ∃ v : Δ p.1, (∀ j, 0 < v.val j) ∧ p.2 v = x) : U = S := by
  refine Subset.antisymm (fun p hp => ?_) hSU
  obtain ⟨q, hq, v, hv, hqv⟩ := hS (p.2 (bary p.1))
  have huniq := hU.2.2 (p.2 (bary p.1)) (mem_univ _)
  have : p = q := huniq.unique ⟨hp, bary p.1, bary_pos _, rfl⟩ ⟨hSU hq, v, hv, hqv⟩
  exact this ▸ hq

lemma isPLMap_restrict {X Z : Type*} {a b : ℕ} {e : X → Euc a} {f : X → Euc b} (hf : IsPLMap e f)
    (j : Z → X) : IsPLMap (fun z => e (j z)) (fun z => f (j z)) := by
  obtain ⟨T, hcov, hT⟩ := hf
  refine ⟨T, (range_comp_subset_range j e).trans hcov, fun σ hσ => ?_⟩
  obtain ⟨A, hA⟩ := hT σ hσ
  exact ⟨A, fun z hz => hA (j z) hz⟩

lemma par_cast {X : Type} {a b : ℕ} (h : a = b) (f : Δ b → X) :
    (⟨a, fun v => f (cast (congrArg Δ h) v)⟩ : Par X) = ⟨b, f⟩ := by
  subst h; rfl

/-! ### Faces of MF-sets -/

section Faces

variable {J : Type} (Z : MFSet J) (i : J) (s : Z.face i)

lemma parent_le (t : Z.face (Z.child i s)) : Z.parentFace i s t ≤ s := by
  obtain ⟨e, he⟩ := (Z.valid.2 i s).2.2.1
  rw [← he t]; exact (e t).2

lemma parent_surj (u : Z.face i) (hu : u ≤ s) : ∃ t, Z.parentFace i s t = u := by
  obtain ⟨e, he⟩ := (Z.valid.2 i s).2.2.1
  refine ⟨e.symm ⟨u, hu⟩, ?_⟩
  rw [← he, OrderIso.apply_symm_apply]

lemma parent_top : Z.parentFace i s (Z.obj (Z.child i s)).top = s := by
  refine le_antisymm (parent_le Z i s _) ?_
  obtain ⟨t, ht⟩ := parent_surj Z i s s le_rfl
  obtain ⟨e, he⟩ := (Z.valid.2 i s).2.2.1
  have h1 : e t ≤ e (Z.obj (Z.child i s)).top := e.monotone ((Z.valid.1 _).2.2.2.1 t)
  have h2 := Subtype.coe_le_coe.2 h1
  rwa [he, he, ht] at h2

lemma parent_eq_self (t : Z.face (Z.child i s)) (h : Z.parentFace i s t = s) :
    t = (Z.obj (Z.child i s)).top := by
  obtain ⟨e, he⟩ := (Z.valid.2 i s).2.2.1
  refine e.injective (Subtype.ext ?_)
  rw [he, he, h, parent_top]

lemma strat_incl (x : Z.cell (Z.child i s)) :
    (Z.obj i).strat (Z.incl i s x) = Z.parentFace i s ((Z.obj (Z.child i s)).strat x) :=
  (Z.valid.2 i s).2.2.2.1 x

lemma range_incl : range (Z.incl i s) = (Z.obj i).closedFace s :=
  (Z.valid.2 i s).2.1

/-- A cell of a face, viewed in the ambient member. -/
def push (p : Par (Z.cell (Z.child i s))) : Par (Z.cell i) :=
  ⟨p.1, fun v => Z.incl i s (p.2 v)⟩

/-- Transport a cell along an equality of indices. -/
def recast {j k : J} (h : j = k) (r : Par (Z.cell j)) : Par (Z.cell k) :=
  ⟨r.1, fun v => cast (congrArg Z.cell h) (r.2 v)⟩

lemma mem_recast (L : ∀ j, Set (Par (Z.cell j))) {j k : J} (h : j = k) {r : Par (Z.cell j)}
    (hr : r ∈ L j) : recast Z h r ∈ L k := by
  subst h; exact hr

lemma push_push (t : Z.face (Z.child i s)) (r : Par (Z.cell (Z.child (Z.child i s) t))) :
    push Z i s (push Z (Z.child i s) t r) =
      push Z i (Z.parentFace i s t) (recast Z (Z.strict.2.1 i s t) r) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun v => ?_))
  exact Z.strict.2.2.1 i s t (Z.strict.2.1 i s t) (r.2 v)

lemma image_push_reindex (L : ∀ j, Set (Par (Z.cell j))) {k : J} (h : Z.child i s = k) :
    push Z i s '' L (Z.child i s) =
      (fun p : Par (Z.cell k) =>
        (⟨p.1, fun v => Z.incl i s (cast (congrArg Z.cell h.symm) (p.2 v))⟩ : Par (Z.cell i))) ''
        L k := by
  subst h; rfl

lemma image_push_max (L : ∀ j, Set (Par (Z.cell j))) (hs : IsMax s) :
    push Z i s '' L (Z.child i s) = L i := by
  obtain ⟨h, hincl, -⟩ := Z.strict.1 i s hs
  rw [image_push_reindex Z i s L h]
  have : (fun p : Par (Z.cell i) =>
      (⟨p.1, fun v => Z.incl i s (cast (congrArg Z.cell h.symm) (p.2 v))⟩ : Par (Z.cell i))) =
      id := by
    funext p
    refine Sigma.ext rfl (heq_of_eq (funext fun v => ?_))
    show Z.incl i s (cast (congrArg Z.cell h.symm) (p.2 v)) = p.2 v
    rw [hincl, cast_cast, cast_eq]
  rw [this, image_id]

end Faces

/-! ### The standard simplices -/

@[reducible] def ΔY : MFSet ℕ :=
  { toFaceIndex := simplexFaceIndex
    valid := MFSimplex.Cells.simplexMFSetValid.1
    strict := MFSimplex.Cells.simplexMFSetValid.2 }

lemma strat_open {n : ℕ} {v : Δ n} (hv : ∀ j, 0 < v.val j) :
    (simplexCells n).strat v = (simplexCells n).top := by
  apply Subtype.ext
  show Finset.univ.filter (fun j => v.1 j ≠ 0) = Finset.univ
  exact Finset.filter_true_of_mem fun j _ => (hv j).ne'

lemma open_of_strat {n : ℕ} {v : Δ n} (h : (simplexCells n).strat v = (simplexCells n).top) :
    ∀ j, 0 < v.val j := by
  intro j
  have h' : Finset.univ.filter (fun j => v.1 j ≠ 0) = Finset.univ := congrArg Subtype.val h
  have hj : j ∈ Finset.univ.filter (fun j => v.1 j ≠ 0) := by
    rw [h']; exact Finset.mem_univ j
  exact lt_of_le_of_ne (v.2.1 j) (Finset.mem_filter.1 hj).2.symm

lemma strat_incl_open (n : ℕ) (u : (simplexCells n).S) (z : Δ (u.1.card - 1))
    (hz : ∀ j, 0 < z.val j) :
    (simplexCells n).strat (simplexFaceIndex.incl n u z) = u := by
  refine (strat_incl ΔY n u z).trans ?_
  rw [show (ΔY.obj (ΔY.child n u)).strat z = (ΔY.obj (ΔY.child n u)).top from strat_open hz]
  exact parent_top ΔY n u

/-- Every point of a simplex lies in the open part of one of its faces. -/
lemma simplex_cover (n : ℕ) (y : Δ n) : ∃ u : (simplexCells n).S, ∃ z : Δ (u.1.card - 1),
    (∀ j, 0 < z.val j) ∧ simplexFaceIndex.incl n u z = y := by
  have hy : y ∈ (simplexCells n).closedFace ((simplexCells n).strat y) := by
    show (simplexCells n).strat y ≤ (simplexCells n).strat y
    exact le_rfl
  obtain ⟨z, hz⟩ := (Set.ext_iff.1 (range_incl ΔY n ((simplexCells n).strat y)) y).2 hy
  refine ⟨(simplexCells n).strat y, z, open_of_strat ?_, hz⟩
  have h1 := strat_incl ΔY n ((simplexCells n).strat y) z
  rw [hz] at h1
  exact parent_eq_self ΔY n _ _ h1.symm

lemma face_face {X : Type} (n : ℕ) (u : (simplexCells n).S) (t : (simplexCells (u.1.card - 1)).S)
    (f : Δ n → X) :
    (⟨t.1.card - 1, fun v => f (simplexFaceIndex.incl n u
        (simplexFaceIndex.incl (u.1.card - 1) t v))⟩ : Par X) =
      ⟨(ΔY.parentFace n u t).1.card - 1,
        fun v => f (simplexFaceIndex.incl n (ΔY.parentFace n u t) v)⟩ := by
  have h : t.1.card - 1 = (ΔY.parentFace n u t).1.card - 1 := ΔY.strict.2.1 n u t
  have hx : ∀ x : Δ (t.1.card - 1),
      simplexFaceIndex.incl n u (simplexFaceIndex.incl (u.1.card - 1) t x) =
        simplexFaceIndex.incl n (ΔY.parentFace n u t) (cast (congrArg Δ h) x) :=
    fun x => ΔY.strict.2.2.1 n u t h x
  refine Eq.trans ?_ (par_cast h _)
  exact congrArg (Sigma.mk _) (funext fun x => congrArg f (hx x))

/-! ### Members of an MF-set -/

section Members

variable {I : Type} (Y : MFSet I) (φ : simplexFaceIndex.Hom Y.toFaceIndex)

/-- `U` is a good triangulation of the member `i`, given triangulations `L` of the members. -/
structure Good (L : ∀ j, Set (Par (Y.cell j))) (i : I) (U : Set (Par (Y.cell i))) : Prop where
  tri : Tri (Y.obj i) univ U
  strat : ∀ p ∈ U, ∃ s : Y.face i, ∀ v : Δ p.1, (∀ j, 0 < v.val j) → (Y.obj i).strat (p.2 v) = s
  face : ∀ s : Y.face i, s ≠ (Y.obj i).top →
    push Y i s '' L (Y.child i s) = {p ∈ U | range p.2 ⊆ (Y.obj i).closedFace s}
  mark : ∀ (n : ℕ) (h : φ.toFun n = i),
    (⟨n, fun v : Δ n => cast (congrArg Y.cell h) (φ.cellMap n v)⟩ : Par (Y.cell i)) ∈ U

/-- The image of a face of the standard simplex. -/
def mcell (n : ℕ) (u : (simplexCells n).S) : Par (Y.cell (φ.toFun n)) :=
  ⟨u.1.card - 1, fun v => φ.cellMap n (simplexFaceIndex.incl n u v)⟩

/-- The triangulation of a member which is the image of a standard simplex. -/
def mset (n : ℕ) : Set (Par (Y.cell (φ.toFun n))) :=
  range (mcell Y φ n)

lemma mset_cover (n : ℕ) (x : Y.cell (φ.toFun n)) :
    ∃ p ∈ mset Y φ n, ∃ v : Δ p.1, (∀ j, 0 < v.val j) ∧ p.2 v = x := by
  obtain ⟨u, z, hz, hu⟩ := simplex_cover n ((φ.cellMap n).symm x)
  refine ⟨mcell Y φ n u, ⟨u, rfl⟩, z, hz, ?_⟩
  show φ.cellMap n (simplexFaceIndex.incl n u z) = x
  rw [hu]; exact (φ.cellMap n).apply_symm_apply x

lemma face_all {L : ∀ j, Set (Par (Y.cell j))} {j : I} (hL : Good Y φ L j (L j)) (t : Y.face j) :
    push Y j t '' L (Y.child j t) = {p ∈ L j | range p.2 ⊆ (Y.obj j).closedFace t} := by
  by_cases ht : t = (Y.obj j).top
  · have hmax : IsMax t := fun u _ => by rw [ht]; exact (Y.valid.1 j).2.2.2.1 u
    have hcl : (Y.obj j).closedFace t = univ := eq_univ_of_forall fun x => by
      show (Y.obj j).strat x ≤ t
      rw [ht]; exact (Y.valid.1 j).2.2.2.1 _
    rw [image_push_max Y j t L hmax, hcl]
    ext p
    simp
  · exact hL.face t ht

lemma good_congr {L L' : ∀ j, Set (Par (Y.cell j))} {i : I} {U : Set (Par (Y.cell i))}
    (h : Good Y φ L i U) (hL : ∀ s : Y.face i, s ≠ (Y.obj i).top → L' (Y.child i s) = L (Y.child i s)) :
    Good Y φ L' i U :=
  ⟨h.tri, h.strat, fun s hs => by rw [hL s hs]; exact h.face s hs, h.mark⟩

lemma topDim_toFun (hφ : φ.Valid) (n : ℕ) : (Y.obj (φ.toFun n)).topDim = n := by
  have htop : φ.stratMap n (simplexCells n).top = (Y.obj (φ.toFun n)).top := by
    refine le_antisymm ((Y.valid.1 _).2.2.2.1 _) ?_
    have h1 : (φ.stratMap n).symm (Y.obj (φ.toFun n)).top ≤ (simplexCells n).top :=
      (MFSimplex.Cells.isPLCells_simplexCells n).2.2.2.1 _
    have h2 := (φ.stratMap n).monotone h1
    rwa [OrderIso.apply_symm_apply] at h2
  have hd := (hφ.1 n).2.2.2 (simplexCells n).top
  unfold PLCellsData.topDim
  rw [← htop]
  refine hd.trans ?_
  show (Finset.univ : Finset (Fin (n + 1))).card - 1 = n
  simp

/-- The members which are images of standard simplices. -/
lemma step_marked (hφ : φ.Valid) (L : ∀ j, Set (Par (Y.cell j))) (n : ℕ)
    (hlow : ∀ s : Y.face (φ.toFun n), s ≠ (Y.obj (φ.toFun n)).top →
      Good Y φ L (Y.child (φ.toFun n) s) (L (Y.child (φ.toFun n) s))) :
    Good Y φ L (φ.toFun n) (mset Y φ n) := by
  have hstrat : ∀ (u : (simplexCells n).S) (v : Δ (u.1.card - 1)), (∀ j, 0 < v.val j) →
      (Y.obj (φ.toFun n)).strat (φ.cellMap n (simplexFaceIndex.incl n u v)) =
        φ.stratMap n u := by
    intro u v hv
    refine ((hφ.1 n).2.2.1 _).trans ?_
    exact congrArg (φ.stratMap n) (strat_incl_open n u v hv)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have : Finite (simplexCells n).S := (MFSimplex.Cells.isPLCells_simplexCells n).2.1
    exact finite_range _
  · rintro _ ⟨u, rfl⟩
    have hF := ΔY.valid.2 n u
    refine ⟨?_, subset_univ _, ?_, ?_, ?_⟩
    · exact (φ.cellMap n).injective.comp hF.1
    · have h1 : IsPLMap (simplexCells (u.1.card - 1)).emb
          (fun v => (simplexCells n).emb (simplexFaceIndex.incl n u v)) := hF.2.2.2.2.2.1
      have h2 : IsPLMap (simplexCells n).emb
          (fun y => (Y.obj (φ.toFun n)).emb (φ.cellMap n y)) := (hφ.1 n).1
      exact MFChainOps.IsPLMap.comp (h := fun v => simplexFaceIndex.incl n u v) h1 h2
    · obtain ⟨g, hg, hgPL⟩ := hF.2.2.2.2.2.2
      refine ⟨fun y => g ((φ.cellMap n).symm y), fun v => ?_, ?_⟩
      · show g ((φ.cellMap n).symm (φ.cellMap n (simplexFaceIndex.incl n u v))) = v
        rw [Equiv.symm_apply_apply]
        exact hg v
      · have hmem : ∀ x : range (mcell Y φ n u).2,
            (φ.cellMap n).symm x.1 ∈ (simplexCells n).closedFace u := by
          rintro ⟨x, v, rfl⟩
          show (φ.cellMap n).symm (φ.cellMap n (simplexFaceIndex.incl n u v)) ∈
            (simplexCells n).closedFace u
          rw [Equiv.symm_apply_apply]
          exact (Set.ext_iff.1 (range_incl ΔY n u) _).1 ⟨v, rfl⟩
        have h1 := isPLMap_restrict (hφ.1 n).2.1
          (Subtype.val : range (mcell Y φ n u).2 → Y.cell (φ.toFun n))
        exact MFChainOps.IsPLMap.comp
          (h := fun x : range (mcell Y φ n u).2 =>
            (⟨(φ.cellMap n).symm x.1, hmem x⟩ : (simplexCells n).closedFace u)) h1 hgPL
    · intro t
      have h := face_face n u t (fun y => φ.cellMap n y)
      exact ⟨_, h.symm⟩
  · intro x _
    obtain ⟨p, hp, v, hv, hpv⟩ := mset_cover Y φ n x
    refine ⟨p, ⟨hp, v, hv, hpv⟩, ?_⟩
    rintro q ⟨⟨u, rfl⟩, w, hw, hqw⟩
    obtain ⟨u', rfl⟩ := hp
    have h3 : simplexFaceIndex.incl n u w = simplexFaceIndex.incl n u' v :=
      (φ.cellMap n).injective (hqw.trans hpv.symm)
    have : u = u' := (strat_incl_open n u w hw).symm.trans
      ((congrArg (simplexCells n).strat h3).trans (strat_incl_open n u' v hv))
    rw [this]
  · rintro _ ⟨u, rfl⟩
    exact ⟨φ.stratMap n u, fun v hv => hstrat u v hv⟩
  · intro s hs
    obtain ⟨s', rfl⟩ := (φ.stratMap n).surjective s
    obtain ⟨h, hpt, -⟩ := hφ.2 n s'
    have hg := hlow _ hs
    rw [h] at hg
    have hk : L (φ.toFun (simplexFaceIndex.child n s')) =
        mset Y φ (simplexFaceIndex.child n s') := by
      refine tri_eq_of_cover hg.tri ?_ (mset_cover Y φ _)
      rintro _ ⟨u, rfl⟩
      exact (hg.tri.2.1 _ (hg.mark _ rfl)).2.2.2.2 u
    have h1 : push Y (φ.toFun n) (φ.stratMap n s') '' L (Y.child (φ.toFun n) (φ.stratMap n s')) =
        range (fun t : (simplexCells (s'.1.card - 1)).S =>
          mcell Y φ n (ΔY.parentFace n s' t)) := by
      rw [image_push_reindex Y _ _ L h, hk]
      unfold mset
      rw [← range_comp]
      refine congrArg range (funext fun t => ?_)
      refine Eq.trans ?_ (face_face n s' t (fun y => φ.cellMap n y))
      exact congrArg (Sigma.mk _) (funext fun v => (hpt _).symm)
    have h2 : ∀ u : (simplexCells n).S,
        range (mcell Y φ n u).2 ⊆ (Y.obj (φ.toFun n)).closedFace (φ.stratMap n s') ↔ u ≤ s' := by
      intro u
      constructor
      · intro hr
        have h4 : (Y.obj (φ.toFun n)).strat (φ.cellMap n (simplexFaceIndex.incl n u (bary _))) ≤
            φ.stratMap n s' := hr ⟨bary _, rfl⟩
        exact (φ.stratMap n).le_iff_le.1 (le_of_eq_of_le (hstrat u _ (bary_pos _)).symm h4)
      · rintro hus _ ⟨v, rfl⟩
        show (Y.obj (φ.toFun n)).strat (φ.cellMap n (simplexFaceIndex.incl n u v)) ≤
          φ.stratMap n s'
        have h5 : (simplexCells n).strat (simplexFaceIndex.incl n u v) ≤ u :=
          (Set.ext_iff.1 (range_incl ΔY n u) _).1 ⟨v, rfl⟩
        have h6 := (φ.stratMap n).monotone (le_trans h5 hus)
        exact le_of_eq_of_le ((hφ.1 n).2.2.1 _) h6
    rw [h1]
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨_, rfl⟩, (h2 _).2 (parent_le ΔY n s' t)⟩
    · rintro ⟨⟨u, rfl⟩, hr⟩
      obtain ⟨t, ht⟩ := parent_surj ΔY n s' u ((h2 u).1 hr)
      exact ⟨t, congrArg (mcell Y φ n) ht⟩
  · intro n' h
    have hn : n' = n := (topDim_toFun Y φ hφ n').symm.trans
      ((congrArg (fun j => (Y.obj j).topDim) h).trans (topDim_toFun Y φ hφ n))
    subst hn
    refine ⟨(simplexCells n').top, ?_⟩
    obtain ⟨h', hincl, -⟩ := ΔY.strict.1 n' (simplexCells n').top
      (fun u _ => (MFSimplex.Cells.isPLCells_simplexCells n').2.2.2.1 u)
    refine Eq.trans ?_ (par_cast h' _)
    exact congrArg (Sigma.mk _) (funext fun v => congrArg (φ.cellMap n') (hincl v))

/-- Extension of the triangulations of the proper faces over a member. -/
lemma step_free (L : ∀ j, Set (Par (Y.cell j))) (i : I) (hi : ∀ n, φ.toFun n ≠ i)
    (hlow : ∀ s : Y.face i, s ≠ (Y.obj i).top →
      Good Y φ L (Y.child i s) (L (Y.child i s))) :
    ∃ U, Good Y φ L i U := by
  have hM := Y.valid.1 i
  have htop : ∀ t : Y.face i, t ≤ (Y.obj i).top := hM.2.2.2.1
  let B : Set (Y.obj i).space := {x | (Y.obj i).strat x ≠ (Y.obj i).top}
  let D : Set (Par (Y.cell i)) :=
    {p | ∃ s : Y.face i, s ≠ (Y.obj i).top ∧ ∃ q ∈ L (Y.child i s), push Y i s q = p}
  have hinB : ∀ (s : Y.face i), s ≠ (Y.obj i).top → ∀ x : Y.cell i,
      x ∈ (Y.obj i).closedFace s → x ∈ B := by
    intro s hs x hx h
    exact hs (le_antisymm (htop s) (h ▸ hx))
  have hlift : ∀ (s1 : Y.face i), s1 ≠ (Y.obj i).top → ∀ q ∈ L (Y.child i s1),
      ∀ v : Δ q.1, (∀ j, 0 < v.val j) → ∀ u : Y.face i,
        (Y.obj i).strat (Y.incl i s1 (q.2 v)) = u →
          ∃ r ∈ L (Y.child i u), push Y i u r = push Y i s1 q := by
    intro s1 hs1 q hq v hv u hu
    have hg := hlow s1 hs1
    obtain ⟨t1, ht1⟩ := hg.strat q hq
    have hu' : Y.parentFace i s1 t1 = u := by
      rw [← hu, strat_incl, ht1 v hv]
    have hrange : range q.2 ⊆ (Y.obj (Y.child i s1)).closedFace t1 :=
      range_subset_of_open (hg.tri.2.1 q hq).2.2.1
        (isClosed_closedFace (Y.valid.1 _) t1) (fun w hw => le_of_eq (ht1 w hw))
    have hmem : q ∈ push Y (Y.child i s1) t1 '' L (Y.child (Y.child i s1) t1) := by
      rw [face_all Y φ hg t1]
      exact ⟨hq, hrange⟩
    obtain ⟨r, hr, hrq⟩ := hmem
    subst hu'
    refine ⟨recast Y (Y.strict.2.1 i s1 t1) r, mem_recast Y L _ hr, ?_⟩
    rw [← hrq, push_push]
  have hDtri : Tri (Y.obj i) B D := by
    refine ⟨?_, ?_, ?_⟩
    · have : Finite (Y.face i) := hM.2.1
      have hD : D = ⋃ s ∈ {s : Y.face i | s ≠ (Y.obj i).top},
          push Y i s '' L (Y.child i s) := by
        ext p
        simp only [D, mem_setOf_eq, mem_iUnion, mem_image, exists_prop]
      rw [hD]
      exact (Set.toFinite _).biUnion fun s hs => ((hlow s hs).tri.1).image _
    · rintro _ ⟨s, hs, q, hq, rfl⟩
      have hF := Y.valid.2 i s
      have hQ := (hlow s hs).tri.2.1 q hq
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact hF.1.comp hQ.1
      · rintro _ ⟨v, rfl⟩
        exact hinB s hs _ ((Set.ext_iff.1 (range_incl Y i s) _).1 ⟨q.2 v, rfl⟩)
      · have h1 := MFChainOps.IsPLMap.comp (h := fun v => q.2 v) hQ.2.2.1 hF.2.2.2.2.2.1
        exact h1
      · obtain ⟨gi, hgi, hgiPL⟩ := hF.2.2.2.2.2.2
        obtain ⟨gq, hgq, hgqPL⟩ := hQ.2.2.2.1
        refine ⟨fun x => gq (gi x), fun v => ?_, ?_⟩
        · show gq (gi (Y.incl i s (q.2 v))) = v
          rw [hgi, hgq]
        · have hmem : ∀ x : range (push Y i s q).2,
              x.1 ∈ (Y.obj i).closedFace s ∧ gi x.1 ∈ range q.2 := by
            rintro ⟨x, v, rfl⟩
            refine ⟨(Set.ext_iff.1 (range_incl Y i s) _).1 ⟨q.2 v, rfl⟩, v, ?_⟩
            show q.2 v = gi (Y.incl i s (q.2 v))
            rw [hgi]
          have h1 := isPLMap_restrict hgiPL
            (fun x : range (push Y i s q).2 =>
              (⟨x.1, (hmem x).1⟩ : (Y.obj i).closedFace s))
          exact MFChainOps.IsPLMap.comp
            (h := fun x : range (push Y i s q).2 =>
              (⟨gi x.1, (hmem x).2⟩ : range q.2)) h1 hgqPL
      · intro t
        exact ⟨s, hs, _, hQ.2.2.2.2 t, rfl⟩
    · intro x hx
      have hu : (Y.obj i).strat x ≠ (Y.obj i).top := hx
      have hxu : x ∈ (Y.obj i).closedFace ((Y.obj i).strat x) := by
        show (Y.obj i).strat x ≤ (Y.obj i).strat x
        exact le_rfl
      obtain ⟨y, hy⟩ := (Set.ext_iff.1 (range_incl Y i ((Y.obj i).strat x)) x).2 hxu
      obtain ⟨q, ⟨hq, v, hv, hqv⟩, -⟩ := (hlow _ hu).tri.2.2 y (mem_univ _)
      refine ⟨push Y i _ q, ⟨⟨_, hu, q, hq, rfl⟩, v, hv, ?_⟩, ?_⟩
      · show Y.incl i _ (q.2 v) = x
        rw [hqv, hy]
      rintro p ⟨⟨s1, hs1, q1, hq1, rfl⟩, v1, hv1, hx1⟩
      have hx1' : Y.incl i s1 (q1.2 v1) = x := hx1
      obtain ⟨r1, hr1, e1⟩ := hlift s1 hs1 q1 hq1 v1 hv1 ((Y.obj i).strat x)
        (congrArg (Y.obj i).strat hx1')
      have h1 : ∃ w : Δ (push Y i _ r1).1, (∀ j, 0 < w.val j) ∧ (push Y i _ r1).2 w = x := by
        rw [e1]
        exact ⟨v1, hv1, hx1⟩
      obtain ⟨w1, hw1, hy1⟩ := h1
      have hy1' : r1.2 w1 = y := (Y.valid.2 i _).1 (hy1.trans hy.symm)
      have : r1 = q := ((hlow _ hu).tri.2.2 y (mem_univ _)).unique
        ⟨hr1, w1, hw1, hy1'⟩ ⟨hq, v, hv, hqv⟩
      rw [← e1, this]
  obtain ⟨U, hU, hsub, hrel⟩ := MFPLTriRel.proved (Y.obj i) hM D hDtri
  refine ⟨U, hU, ?_, ?_, fun n h => absurd h (hi n)⟩
  · intro p hp
    by_cases h : ∃ v : Δ p.1, (∀ j, 0 < v.val j) ∧ p.2 v ∈ B
    · obtain ⟨s, hs, q, hq, rfl⟩ := hrel p hp h
      obtain ⟨t1, ht1⟩ := (hlow s hs).strat q hq
      refine ⟨Y.parentFace i s t1, fun v hv => ?_⟩
      show (Y.obj i).strat (Y.incl i s (q.2 v)) = _
      rw [strat_incl, ht1 v hv]
    · refine ⟨(Y.obj i).top, fun v hv => ?_⟩
      by_contra hne
      exact h ⟨v, hv, hne⟩
  · intro s hs
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨hsub ⟨s, hs, q, hq, rfl⟩, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact (Set.ext_iff.1 (range_incl Y i s) _).1 ⟨q.2 v, rfl⟩
    · rintro p ⟨hp, hr⟩
      have hpB : ∀ v, p.2 v ∈ B := fun v => hinB s hs _ (hr ⟨v, rfl⟩)
      have hpD : p ∈ D := hrel p hp ⟨bary _, bary_pos _, hpB _⟩
      have hx : p.2 (bary p.1) ∈ (Y.obj i).closedFace s := hr ⟨_, rfl⟩
      obtain ⟨y, hy⟩ := (Set.ext_iff.1 (range_incl Y i s) _).2 hx
      obtain ⟨q, ⟨hq, v, hv, hqv⟩, -⟩ := (hlow s hs).tri.2.2 y (mem_univ _)
      refine ⟨q, hq, ?_⟩
      have h1 : push Y i s q ∈ D := ⟨s, hs, q, hq, rfl⟩
      have h2 : (push Y i s q).2 v = p.2 (bary p.1) := by
        show Y.incl i s (q.2 v) = _
        rw [hqv, hy]
      exact (hDtri.2.2 _ (hpB (bary p.1))).unique ⟨h1, v, hv, h2⟩
        ⟨hpD, bary _, bary_pos _, rfl⟩

/-! ### Induction on the dimension -/

lemma topDim_child_lt (i : I) (s : Y.face i) (hs : s ≠ (Y.obj i).top) :
    (Y.obj (Y.child i s)).topDim < (Y.obj i).topDim := by
  have h := MFProductOrient.dim_le_and_eq (Y.valid.1 i) s
  have h' : (Y.obj (Y.child i s)).topDim = (Y.obj i).dim s := MFChainOps.topDim_child Y i s
  rw [h']
  exact lt_of_le_of_ne h.1 (fun e => hs (h.2 e))

lemma extend (hφ : φ.Valid) (m : ℕ) (L : ∀ j, Set (Par (Y.cell j)))
    (hL : ∀ j, (Y.obj j).topDim < m → Good Y φ L j (L j)) :
    ∃ L' : ∀ j, Set (Par (Y.cell j)),
      (∀ j, (Y.obj j).topDim < m + 1 → Good Y φ L' j (L' j)) ∧
      ∀ j, (Y.obj j).topDim < m → L' j = L j := by
  have hex : ∀ j, (Y.obj j).topDim = m → ∃ U, Good Y φ L j U := by
    intro j hj
    have hlow : ∀ s : Y.face j, s ≠ (Y.obj j).top →
        Good Y φ L (Y.child j s) (L (Y.child j s)) := fun s hs =>
      hL _ (hj ▸ topDim_child_lt Y j s hs)
    by_cases h : ∃ n, φ.toFun n = j
    · obtain ⟨n, rfl⟩ := h
      exact ⟨_, step_marked Y φ hφ L n hlow⟩
    · exact step_free Y φ L j (not_exists.1 h) hlow
  choose U hU using hex
  let L' : ∀ j, Set (Par (Y.cell j)) := fun j =>
    if h : (Y.obj j).topDim = m then U j h else L j
  have hLL : ∀ k, (Y.obj k).topDim < m → L' k = L k := fun k hk => by
    simp only [L', dif_neg (Nat.ne_of_lt hk)]
  refine ⟨L', fun j hj => ?_, hLL⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
  · rw [hLL j hlt]
    exact good_congr Y φ (hL j hlt) fun s hs =>
      hLL _ (lt_trans (topDim_child_lt Y j s hs) hlt)
  · have h1 : L' j = U j heq := by simp only [L', dif_pos heq]
    rw [h1]
    exact good_congr Y φ (hU j heq) fun s hs => hLL _ (heq ▸ topDim_child_lt Y j s hs)

/-- Compatible choices of triangulations of all members of dimension below `m`. -/
def lev (hφ : φ.Valid) : (m : ℕ) →
    {L : ∀ j, Set (Par (Y.cell j)) // ∀ j, (Y.obj j).topDim < m → Good Y φ L j (L j)}
  | 0 => ⟨fun _ => ∅, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | m + 1 =>
    ⟨(extend Y φ hφ m (lev hφ m).1 (lev hφ m).2).choose,
      (extend Y φ hφ m (lev hφ m).1 (lev hφ m).2).choose_spec.1⟩

lemma lev_succ (hφ : φ.Valid) (m : ℕ) (j : I) (hj : (Y.obj j).topDim < m) :
    (lev Y φ hφ (m + 1)).1 j = (lev Y φ hφ m).1 j :=
  (extend Y φ hφ m (lev Y φ hφ m).1 (lev Y φ hφ m).2).choose_spec.2 j hj

lemma lev_stable (hφ : φ.Valid) (j : I) (m : ℕ) (hm : (Y.obj j).topDim + 1 ≤ m) :
    (lev Y φ hφ m).1 j = (lev Y φ hφ ((Y.obj j).topDim + 1)).1 j := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (lev_succ Y φ hφ m j (by omega)).trans ih

end Members

theorem proved :
  let Tri := fun (M : PLCellsData) (B : Set M.space)
      (T : Set ((n : ℕ) × ((simplexCells n).space → M.space))) =>
    T.Finite ∧
    (∀ p ∈ T, Function.Injective p.2 ∧ Set.range p.2 ⊆ B ∧
      IsPLMap (simplexCells p.1).emb (fun v => M.emb (p.2 v)) ∧
      (∃ g : M.space → (simplexCells p.1).space,
        (∀ v, g (p.2 v) = v) ∧
        IsPLMap (fun x : Set.range p.2 => M.emb x.val)
          (fun x => (simplexCells p.1).emb (g x.val))) ∧
      ∀ s : (simplexCells p.1).S,
        (⟨simplexFaceIndex.child p.1 s, p.2 ∘ simplexFaceIndex.incl p.1 s⟩ ∈ T)) ∧
    ∀ x ∈ B, ∃! p, p ∈ T ∧ ∃ v : (simplexCells p.1).space,
      (∀ j, 0 < v.val j) ∧ p.2 v = x
  ∀ {I : Type} (Y : MFSet I) (φ : simplexFaceIndex.Hom Y.toFaceIndex), φ.Valid →
    ∃ T : ∀ i : I, Set ((n : ℕ) × ((simplexCells n).space → Y.toFaceIndex.cell i)),
      (∀ i, Tri (Y.obj i) Set.univ (T i)) ∧
      (∀ i, ∀ p ∈ T i, ∃ s : Y.toFaceIndex.face i,
        ∀ v : (simplexCells p.1).space, (∀ j, 0 < v.val j) → (Y.obj i).strat (p.2 v) = s) ∧
      (∀ i (s : Y.toFaceIndex.face i),
        (fun p : (n : ℕ) × ((simplexCells n).space → Y.toFaceIndex.cell (Y.child i s)) =>
          (⟨p.1, Y.incl i s ∘ p.2⟩ : (n : ℕ) × ((simplexCells n).space → Y.toFaceIndex.cell i))) ''
          (T (Y.child i s)) = {p ∈ T i | Set.range p.2 ⊆ (Y.obj i).closedFace s}) ∧
      ∀ n, (⟨n, ⇑(φ.cellMap n)⟩ ∈ T (φ.toFun n)) := by
  intro Tri' I Y φ hφ
  have hG : ∀ i, Good Y φ (lev Y φ hφ ((Y.obj i).topDim + 1)).1 i
      ((lev Y φ hφ ((Y.obj i).topDim + 1)).1 i) := fun i =>
    (lev Y φ hφ ((Y.obj i).topDim + 1)).2 i (Nat.lt_succ_self _)
  refine ⟨fun i => (lev Y φ hφ ((Y.obj i).topDim + 1)).1 i, fun i => (hG i).tri,
    fun i p hp => (hG i).strat p hp, fun i s => ?_, fun n => (hG (φ.toFun n)).mark n rfl⟩
  have hle : (Y.obj (Y.child i s)).topDim + 1 ≤ (Y.obj i).topDim + 1 := by
    have h' : (Y.obj (Y.child i s)).topDim = (Y.obj i).dim s := MFChainOps.topDim_child Y i s
    rw [h']
    exact Nat.succ_le_succ (MFProductOrient.dim_le_and_eq (Y.valid.1 i) s).1
  have hst := lev_stable Y φ hφ (Y.child i s) ((Y.obj i).topDim + 1) hle
  have h := face_all Y φ (hG i) s
  rw [hst] at h
  exact h

end ImplicitAtlas.Full.EQ.MFTriCoherent

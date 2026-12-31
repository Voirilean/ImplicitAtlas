import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFTriPrism.Transfer
import ImplicitAtlas.Impl.Full.EQ.MFSatExtendHom.Main
import ImplicitAtlas.Impl.Full.EQ.MFSaturate.Geometry
import ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.ProdCells
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push

/-!
The compatible cylinder with a triangulated top (Pardon, Lemma 8.7.7, (8.7.3)–(8.7.5)).

A coherent PL triangulation of the members of a saturated MF-set `Y` gives, over every member,
a cylinder whose closed faces are the bottom faces, the side faces (cylinders over the faces) and
the simplices of the top.  These cylinders form an MF-set containing `Y`, so saturation realizes
them inside `Y`.
-/

open Set Filter Topology
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFTriPrism

open ImplicitAtlas.Full.EQ.MFTriCoherent

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

/-! ### The data of a coherent triangulation -/

/-- A coherent ordered PL triangulation of all members of `Y`, containing the images of the
standard simplices under `φ`. -/
structure TData {I : Type} (Y : MFSet I) (φ : simplexFaceIndex.Hom Y.toFaceIndex) where
  T : ∀ i : I, Set (Par (Y.cell i))
  tri : ∀ i, Tri (Y.obj i) univ (T i)
  strat : ∀ i, ∀ p ∈ T i, ∃ s : Y.face i, ∀ v : Δ p.1, (∀ j, 0 < v.val j) →
    (Y.obj i).strat (p.2 v) = s
  face : ∀ i (s : Y.face i),
    (fun p : Par (Y.cell (Y.child i s)) => (⟨p.1, Y.incl i s ∘ p.2⟩ : Par (Y.cell i))) ''
      T (Y.child i s) = {p ∈ T i | range p.2 ⊆ (Y.obj i).closedFace s}
  mark : ∀ n, (⟨n, ⇑(φ.cellMap n)⟩ : Par (Y.cell (φ.toFun n))) ∈ T (φ.toFun n)
  hφ : φ.Valid

variable {I : Type} {Y : MFSet I} {φ : simplexFaceIndex.Hom Y.toFaceIndex} (D : TData Y φ)

/-- The simplices of the triangulation of the member `i`. -/
abbrev Sm (i : I) : Type := ↥(D.T i)

lemma finite_Sm (i : I) : Finite (Sm D i) := (D.tri i).1.to_subtype

/-- The simplex whose open part contains `x`. -/
def cellOf (i : I) (x : Y.cell i) : Sm D i :=
  ⟨((D.tri i).2.2 x (mem_univ x)).exists.choose,
    ((D.tri i).2.2 x (mem_univ x)).exists.choose_spec.1⟩

lemma cellOf_open (i : I) (x : Y.cell i) :
    ∃ v : Δ (cellOf D i x).1.1, (∀ j, 0 < v.val j) ∧ (cellOf D i x).1.2 v = x :=
  ((D.tri i).2.2 x (mem_univ x)).exists.choose_spec.2

lemma cellOf_eq (i : I) (x : Y.cell i) (a : Sm D i) (v : Δ a.1.1) (hv : ∀ j, 0 < v.val j)
    (hx : a.1.2 v = x) : cellOf D i x = a :=
  Subtype.ext (((D.tri i).2.2 x (mem_univ x)).unique
    ((D.tri i).2.2 x (mem_univ x)).exists.choose_spec ⟨a.2, v, hv, hx⟩)

lemma sm_inj (i : I) (a : Sm D i) : Function.Injective a.1.2 := ((D.tri i).2.1 a.1 a.2).1

lemma sm_pl (i : I) (a : Sm D i) :
    IsPLMap (simplexCells a.1.1).emb (fun v => (Y.obj i).emb (a.1.2 v)) :=
  ((D.tri i).2.1 a.1 a.2).2.2.1

/-- A face of a simplex of the triangulation. -/
def fc (i : I) (a : Sm D i) (u : (simplexCells a.1.1).S) : Sm D i :=
  ⟨⟨simplexFaceIndex.child a.1.1 u, a.1.2 ∘ simplexFaceIndex.incl a.1.1 u⟩,
    ((D.tri i).2.1 a.1 a.2).2.2.2.2 u⟩

lemma range_fc (i : I) (a : Sm D i) (u : (simplexCells a.1.1).S) :
    range (fc D i a u).1.2 = a.1.2 '' (simplexCells a.1.1).closedFace u := by
  show range (a.1.2 ∘ simplexFaceIndex.incl a.1.1 u) = _
  rw [range_comp]
  exact congrArg (a.1.2 '' ·) (range_incl ΔY a.1.1 u)

lemma fc_top (i : I) (a : Sm D i) : fc D i a (simplexCells a.1.1).top = a := by
  obtain ⟨h, hincl, -⟩ := ΔY.strict.1 a.1.1 (simplexCells a.1.1).top
    (fun u _ => (MFSimplex.Cells.isPLCells_simplexCells _).2.2.2.1 u)
  apply Subtype.ext
  refine Eq.trans ?_ (par_cast h a.1.2)
  exact congrArg (Sigma.mk _) (funext fun v => congrArg a.1.2 (hincl v))

lemma face_of_range (i : I) (a b : Sm D i) (h : range b.1.2 ⊆ range a.1.2) :
    ∃ u, b = fc D i a u := by
  obtain ⟨w, hw⟩ := h ⟨bary b.1.1, rfl⟩
  obtain ⟨u, z, hz, hu⟩ := simplex_cover a.1.1 w
  refine ⟨u, ?_⟩
  have h1 : cellOf D i (b.1.2 (bary b.1.1)) = b := cellOf_eq D i _ b _ (bary_pos _) rfl
  have h2 : cellOf D i (b.1.2 (bary b.1.1)) = fc D i a u :=
    cellOf_eq D i _ (fc D i a u) z hz (by
      show a.1.2 (simplexFaceIndex.incl a.1.1 u z) = _
      rw [hu, hw])
  exact h1.symm.trans h2

lemma simplex_card_le {n : ℕ} (u : (simplexCells n).S) : u.1.card - 1 ≤ n := by
  have h : u.1.card ≤ n + 1 := by
    have := Finset.card_le_univ u.1
    rwa [Fintype.card_fin] at this
  omega

lemma simplex_eq_top {n : ℕ} (u : (simplexCells n).S) (h : u.1.card - 1 = n) :
    u = (simplexCells n).top := by
  apply Subtype.ext
  show u.1 = Finset.univ
  apply Finset.eq_univ_of_card
  have := Finset.card_pos.2 u.2
  rw [Fintype.card_fin]
  omega

lemma dim_of_range (i : I) (a b : Sm D i) (h : range b.1.2 ⊆ range a.1.2) : b.1.1 ≤ a.1.1 := by
  obtain ⟨u, rfl⟩ := face_of_range D i a b h
  exact simplex_card_le u

lemma sm_antisymm (i : I) (a b : Sm D i) (hab : range a.1.2 ⊆ range b.1.2)
    (hba : range b.1.2 ⊆ range a.1.2) : a = b := by
  have h1 := dim_of_range D i b a hab
  have h2 := dim_of_range D i a b hba
  obtain ⟨u, hu⟩ := face_of_range D i a b hba
  have h3 : b.1.1 = u.1.card - 1 := congrArg (fun c : Sm D i => c.1.1) hu
  have h4 : u = (simplexCells a.1.1).top := simplex_eq_top u (by omega)
  rw [h4, fc_top] at hu
  exact hu.symm

lemma cellOf_apply (i : I) (a : Sm D i) (v : Δ a.1.1) :
    cellOf D i (a.1.2 v) = fc D i a ((simplexCells a.1.1).strat v) := by
  obtain ⟨u, z, hz, hu⟩ := simplex_cover a.1.1 v
  have h1 : (simplexCells a.1.1).strat v = u := by
    rw [← hu]; exact strat_incl_open _ u z hz
  rw [h1]
  exact cellOf_eq D i _ (fc D i a u) z hz (by
    show a.1.2 (simplexFaceIndex.incl a.1.1 u z) = _
    rw [hu])

lemma mem_closedFace_iff (i : I) (x : Y.cell i) (s : Y.face i) :
    x ∈ (Y.obj i).closedFace s ↔ range (cellOf D i x).1.2 ⊆ (Y.obj i).closedFace s := by
  obtain ⟨v, hv, hx⟩ := cellOf_open D i x
  constructor
  · intro h
    obtain ⟨u, hu⟩ := D.strat i _ (cellOf D i x).2
    have h0 : (Y.obj i).strat x = u := by
      have := hu v hv
      rwa [hx] at this
    have hus : u ≤ s := le_of_eq_of_le h0.symm h
    exact range_subset_of_open (sm_pl D i _) (isClosed_closedFace (Y.valid.1 i) s)
      (fun w hw => le_of_eq_of_le (hu w hw) hus)
  · intro h
    exact h ⟨v, hx⟩

lemma mem_simplex_iff (i : I) (x : Y.cell i) (a : Sm D i) :
    x ∈ range a.1.2 ↔ range (cellOf D i x).1.2 ⊆ range a.1.2 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [cellOf_apply, range_fc]
    exact image_subset_range _ _
  · intro h
    obtain ⟨v, -, hx⟩ := cellOf_open D i x
    exact h ⟨v, hx⟩

/-- A simplex of a face, viewed in the member. -/
def pushT (i : I) (s : Y.face i) (a : Sm D (Y.child i s)) : Sm D i :=
  ⟨⟨a.1.1, Y.incl i s ∘ a.1.2⟩, ((Set.ext_iff.1 (D.face i s) _).1 ⟨a.1, a.2, rfl⟩).1⟩

lemma range_pushT (i : I) (s : Y.face i) (a : Sm D (Y.child i s)) :
    range (pushT D i s a).1.2 = Y.incl i s '' range a.1.2 := by
  show range (Y.incl i s ∘ a.1.2) = Y.incl i s '' range a.1.2
  exact range_comp _ _

lemma range_pushT_subset (i : I) (s : Y.face i) (a : Sm D (Y.child i s)) :
    range (pushT D i s a).1.2 ⊆ (Y.obj i).closedFace s :=
  ((Set.ext_iff.1 (D.face i s) _).1 ⟨a.1, a.2, rfl⟩).2

lemma pushT_surj (i : I) (s : Y.face i) (b : Sm D i)
    (h : range b.1.2 ⊆ (Y.obj i).closedFace s) : ∃ a, pushT D i s a = b := by
  obtain ⟨a, ha, hab⟩ := (Set.ext_iff.1 (D.face i s) b.1).2 ⟨b.2, h⟩
  exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

lemma cellOf_incl (i : I) (s : Y.face i) (x : Y.cell (Y.child i s)) :
    cellOf D i (Y.incl i s x) = pushT D i s (cellOf D (Y.child i s) x) := by
  obtain ⟨v, hv, hx⟩ := cellOf_open D (Y.child i s) x
  exact cellOf_eq D i _ (pushT D i s _) v hv (congrArg (Y.incl i s) hx)

lemma incl_inj (i : I) (s : Y.face i) : Function.Injective (Y.incl i s) := (Y.valid.2 i s).1

lemma parent_le_iff (i : I) (s : Y.face i) (t t' : Y.face (Y.child i s)) :
    Y.parentFace i s t ≤ Y.parentFace i s t' ↔ t ≤ t' := by
  obtain ⟨e, he⟩ := (Y.valid.2 i s).2.2.1
  rw [← he t, ← he t', Subtype.coe_le_coe, e.le_iff_le]

lemma closedFace_parent (i : I) (s : Y.face i) (t : Y.face (Y.child i s))
    (x : Y.cell (Y.child i s)) :
    Y.incl i s x ∈ (Y.obj i).closedFace (Y.parentFace i s t) ↔
      x ∈ (Y.obj (Y.child i s)).closedFace t := by
  show (Y.obj i).strat (Y.incl i s x) ≤ Y.parentFace i s t ↔
    (Y.obj (Y.child i s)).strat x ≤ t
  rw [strat_incl, parent_le_iff]

/-! ### The cylinder over a member -/

/-- The strata of the cylinder: bottom strata, side strata and the simplices of the top. -/
inductive PSt (F S : Type) : Type where
  | bot (s : F) : PSt F S
  | side (s : F) : PSt F S
  | cap (a : S) : PSt F S

instance {F S : Type} [Finite F] [Finite S] : Finite (PSt F S) :=
  Finite.of_surjective (fun x : F ⊕ F ⊕ S => match x with
    | Sum.inl s => PSt.bot s
    | Sum.inr (Sum.inl s) => PSt.side s
    | Sum.inr (Sum.inr a) => PSt.cap a) (fun y => by
      cases y with
      | bot s => exact ⟨Sum.inl s, rfl⟩
      | side s => exact ⟨Sum.inr (Sum.inl s), rfl⟩
      | cap a => exact ⟨Sum.inr (Sum.inr a), rfl⟩)

@[reducible] def pOrder (i : I) : PartialOrder (PSt (Y.face i) (Sm D i)) where
  le x y := match x, y with
    | PSt.bot s, PSt.bot t => s ≤ t
    | PSt.bot s, PSt.side t => s ≤ t
    | PSt.side s, PSt.side t => s ≤ t
    | PSt.cap a, PSt.cap b => range a.1.2 ⊆ range b.1.2
    | PSt.cap a, PSt.side t => range a.1.2 ⊆ (Y.obj i).closedFace t
    | _, _ => False
  le_refl x := by
    cases x with
    | bot s => exact le_refl (α := Y.face i) s
    | side s => exact le_refl (α := Y.face i) s
    | cap a => exact Subset.rfl
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact le_trans (α := Y.face i) h1 h2
        | exact Subset.trans h1 h2
        | exact fun w hw => le_trans (α := Y.face i) (h1 hw) h2
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact congrArg PSt.bot (le_antisymm (α := Y.face i) h1 h2)
        | exact congrArg PSt.side (le_antisymm (α := Y.face i) h1 h2)
        | exact congrArg PSt.cap (sm_antisymm D i _ _ h1 h2)

def pDim (i : I) : PSt (Y.face i) (Sm D i) → ℕ
  | PSt.bot s => (Y.obj i).dim s
  | PSt.side s => (Y.obj i).dim s + 1
  | PSt.cap a => a.1.1

def pStrat (i : I) (x : Y.cell i) (t : unitInterval) : PSt (Y.face i) (Sm D i) :=
  if t = 0 then PSt.bot ((Y.obj i).strat x)
  else if t = 1 then PSt.cap (cellOf D i x)
  else PSt.side ((Y.obj i).strat x)

/-- The cylinder over the member `i`, with time as the first coordinate. -/
@[reducible] def pObj (i : I) : PLCellsData where
  amb := (Y.obj i).amb + 1
  space := Y.cell i × unitInterval
  emb := fun z => (Fin.cons (z.2.val : ℝ) ((Y.obj i).emb z.1) : Euc ((Y.obj i).amb + 1))
  S := PSt (Y.face i) (Sm D i)
  order := pOrder D i
  strat := fun z => pStrat D i z.1 z.2
  dim := pDim D i
  top := PSt.side (Y.obj i).top

lemma zero_ne_oneI : (0 : unitInterval) ≠ 1 := fun h =>
  zero_ne_one (congrArg Subtype.val h : (0 : ℝ) = 1)

lemma pStrat_zero (i : I) (x : Y.cell i) : pStrat D i x 0 = PSt.bot ((Y.obj i).strat x) :=
  if_pos rfl

lemma pStrat_one (i : I) (x : Y.cell i) : pStrat D i x 1 = PSt.cap (cellOf D i x) := by
  unfold pStrat
  rw [if_neg zero_ne_oneI.symm, if_pos rfl]

lemma pStrat_mid (i : I) (x : Y.cell i) {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    pStrat D i x t = PSt.side ((Y.obj i).strat x) := by
  unfold pStrat
  rw [if_neg h0, if_neg h1]

lemma cl_bot (i : I) (s : Y.face i) (z : (pObj D i).space) :
    z ∈ (pObj D i).closedFace (PSt.bot s) ↔ z.2 = 0 ∧ z.1 ∈ (Y.obj i).closedFace s := by
  show (pOrder D i).le (pStrat D i z.1 z.2) (PSt.bot s) ↔ _
  unfold pStrat
  split_ifs with h0 h1
  · exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩
  · exact ⟨fun h => False.elim h, fun h => absurd h.1 h0⟩
  · exact ⟨fun h => False.elim h, fun h => absurd h.1 h0⟩

lemma cl_side (i : I) (s : Y.face i) (z : (pObj D i).space) :
    z ∈ (pObj D i).closedFace (PSt.side s) ↔ z.1 ∈ (Y.obj i).closedFace s := by
  show (pOrder D i).le (pStrat D i z.1 z.2) (PSt.side s) ↔ _
  unfold pStrat
  split_ifs with h0 h1
  · exact Iff.rfl
  · exact (mem_closedFace_iff D i z.1 s).symm
  · exact Iff.rfl

lemma cl_cap (i : I) (a : Sm D i) (z : (pObj D i).space) :
    z ∈ (pObj D i).closedFace (PSt.cap a) ↔ z.2 = 1 ∧ z.1 ∈ range a.1.2 := by
  show (pOrder D i).le (pStrat D i z.1 z.2) (PSt.cap a) ↔ _
  unfold pStrat
  split_ifs with h0 h1
  · exact ⟨fun h => False.elim h, fun h => absurd (h0.symm.trans h.1) zero_ne_oneI⟩
  · exact ⟨fun h => ⟨h1, (mem_simplex_iff D i z.1 a).2 h⟩,
      fun h => (mem_simplex_iff D i z.1 a).1 h.2⟩
  · exact ⟨fun h => False.elim h, fun h => absurd h.1 h1⟩

lemma p_le_top (i : I) (v : PSt (Y.face i) (Sm D i)) :
    (pOrder D i).le v (PSt.side (Y.obj i).top) := by
  cases v with
  | bot s => exact (Y.valid.1 i).2.2.2.1 s
  | side s => exact (Y.valid.1 i).2.2.2.1 s
  | cap a => exact fun x _ => (Y.valid.1 i).2.2.2.1 _

lemma pemb_inj (i : I) : Function.Injective (pObj D i).emb := by
  intro z w h
  have h' : (Fin.cons (z.2.val : ℝ) ((Y.obj i).emb z.1) : Euc ((Y.obj i).amb + 1)) =
      Fin.cons (w.2.val : ℝ) ((Y.obj i).emb w.1) := h
  obtain ⟨h0, h1⟩ := Fin.cons_injective2 h'
  exact Prod.ext ((Y.valid.1 i).1 h1) (Subtype.ext h0)

lemma poly_face {M : PLCellsData} (hM : M.IsPLCells) (t : M.S) :
    IsCompactPolyhedron (M.emb '' M.closedFace t) := (hM.2.2.2.2 t).2.2.1.1

lemma pl_fst (i : I) {S : Set (pObj D i).space}
    (hS : IsCompactPolyhedron ((pObj D i).emb '' S)) :
    IsPLMap (fun y : S => (pObj D i).emb y.1) (fun y => (Y.obj i).emb y.1.1) := by
  have h := isPLMap_post (isPLMap_selfOn hS) (tailAff (Y.obj i).amb)
  have e : (fun y : S => tailAff (Y.obj i).amb ((pObj D i).emb y.1)) =
      fun y : S => (Y.obj i).emb y.1.1 := funext fun y => tailAff_cons _ _ _
  exact (congrArg (fun g => IsPLMap _ g) e).mp h

/-! ### The standard 1-simplex as the time interval -/

def timeI (v : Δ 1) : unitInterval := ⟨v.1 1, v.2.1 1, by
  have h := v.2.2
  rw [Fin.sum_univ_two] at h
  have h0 : 0 ≤ v.1 0 := v.2.1 0
  show v.1 1 ≤ 1
  linarith⟩

def vtx (t : unitInterval) : Δ 1 := ⟨![1 - t.val, t.val], ⟨fun j => by
  fin_cases j
  · exact sub_nonneg.2 t.2.2
  · exact t.2.1, by
  rw [Fin.sum_univ_two]
  show 1 - t.val + t.val = 1
  ring⟩⟩

lemma timeI_vtx (t : unitInterval) : timeI (vtx t) = t := Subtype.ext rfl

lemma vtx_timeI (v : Δ 1) : vtx (timeI v) = v := by
  apply Subtype.ext
  funext j
  have h := v.2.2
  rw [Fin.sum_univ_two] at h
  fin_cases j
  · show 1 - v.1 1 = v.1 0
    linarith
  · rfl

lemma strat_top_iff (v : Δ 1) :
    (simplexCells 1).strat v = (simplexCells 1).top ↔ timeI v ≠ 0 ∧ timeI v ≠ 1 := by
  have h := v.2.2
  rw [Fin.sum_univ_two] at h
  constructor
  · intro hs
    have ho := open_of_strat hs
    have h0 : 0 < v.1 0 := ho 0
    have h1 : 0 < v.1 1 := ho 1
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have : v.1 1 = 0 := congrArg Subtype.val e
      linarith
    · have : v.1 1 = 1 := congrArg Subtype.val e
      linarith
  · rintro ⟨h0, h1⟩
    apply strat_open
    intro j
    fin_cases j
    · show 0 < v.1 0
      refine lt_of_le_of_ne (v.2.1 0) fun e => h1 (Subtype.ext ?_)
      show v.1 1 = 1
      linarith
    · show 0 < v.1 1
      exact lt_of_le_of_ne (v.2.1 1) fun e => h0 (Subtype.ext e.symm)

def affA (a : ℕ) : Euc (a + 2) →ᵃ[ℝ] Euc (a + 1) :=
  (LinearMap.pi (fun k : Fin (a + 1) =>
    Fin.cases (motive := fun _ => Euc (a + 2) →ₗ[ℝ] ℝ)
      (LinearMap.proj (Fin.natAdd a (1 : Fin 2)))
      (fun i => LinearMap.proj (Fin.castAdd 2 i)) k)).toAffineMap

lemma affA_append (a : ℕ) (y : Euc a) (w : Euc 2) :
    affA a (Fin.append y w) = Fin.cons (w 1) y := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · show Fin.append y w (Fin.natAdd a (1 : Fin 2)) = w 1
    exact Fin.append_right _ _ _
  · show Fin.append y w (Fin.castAdd 2 i) = y i
    exact Fin.append_left _ _ _

def affB (a : ℕ) : Euc (a + 1) →ᵃ[ℝ] Euc (a + 2) :=
  (LinearMap.pi (fun k : Fin (a + 2) =>
    Fin.addCases (m := a) (n := 2) (motive := fun _ => Euc (a + 1) →ₗ[ℝ] ℝ)
      (fun i => LinearMap.proj (Fin.succ i))
      (fun j => if j = 0 then -LinearMap.proj 0 else LinearMap.proj 0) k)).toAffineMap +
    AffineMap.const ℝ (Euc (a + 1)) (Fin.append (0 : Euc a) ![1, 0])

lemma affB_cons (a : ℕ) (t : ℝ) (y : Euc a) :
    affB a (Fin.cons t y) = Fin.append y ![1 - t, t] := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [affB, Fin.addCases_left, Fin.append_left]
  · fin_cases j <;> simp [affB, Fin.addCases_right, Fin.append_right] <;> ring

/-! ### The cylinder is a PL manifold with cells -/

lemma face_cond (i : I) (u : PSt (Y.face i) (Sm D i)) :
    IsConnected ((pObj D i).emb '' (pObj D i).closedFace u) ∧
      Nonempty (Orientation ((pObj D i).emb '' (pObj D i).closedFace u)) ∧
      IsPLManifold (pDim D i u) ((pObj D i).emb '' (pObj D i).closedFace u) ∧
      ∀ y, (y ∈ (pObj D i).closedFace u ∧ IsPLInteriorPoint (pDim D i u)
        ((pObj D i).emb '' (pObj D i).closedFace u) ((pObj D i).emb y)) ↔
          (pObj D i).strat y = u := by
  cases u with
  | bot s =>
    have hN := Y.valid.1 i
    have hf : ∀ x ∈ (Y.obj i).closedFace s,
        ((x, 0) : (pObj D i).space) ∈ (pObj D i).closedFace (PSt.bot s) :=
      fun x hx => (cl_bot D i s _).2 ⟨rfl, hx⟩
    have hg : ∀ z ∈ (pObj D i).closedFace (PSt.bot s), z.1 ∈ (Y.obj i).closedFace s :=
      fun z hz => ((cl_bot D i s z).1 hz).2
    have hfg : ∀ z ∈ (pObj D i).closedFace (PSt.bot s),
        ((z.1, 0) : (pObj D i).space) = z :=
      fun z hz => Prod.ext rfl ((cl_bot D i s z).1 hz).1.symm
    have hplf : IsPLMap (fun x : (Y.obj i).closedFace s => (Y.obj i).emb x.1)
        (fun x => (pObj D i).emb (x.1, 0)) :=
      isPLMap_cons (isPLMap_selfOn (poly_face hN s)) (AffineMap.const ℝ _ (0 : ℝ))
    have hpoly := image_poly (eP := (pObj D i).emb) (f := fun x => ((x, 0) : (pObj D i).space))
      hN.1 (poly_face hN s) hf (fun z hz => ⟨z.1, hg z hz, hfg z hz⟩) hplf
    exact face_transfer (Y.obj i) (pObj D i) hN (pemb_inj D i) s (PSt.bot s) rfl
      (fun x => (x, 0)) (fun z => z.1) hf hg (fun x _ => rfl) hfg hplf (pl_fst D i hpoly)
      (fun x _ => by
        show (Y.obj i).strat x = s ↔ pStrat D i x 0 = PSt.bot s
        rw [pStrat_zero]
        exact ⟨fun h => congrArg PSt.bot h, fun h => PSt.bot.inj h⟩)
  | side s =>
    have hN : ((Y.obj i).prod (simplexCells 1)).IsPLCells :=
      MFCylHomotopy.isPLCells_prod_mf Y ΔY i 1
    have hcl : ∀ z : ((Y.obj i).prod (simplexCells 1)).space,
        z ∈ ((Y.obj i).prod (simplexCells 1)).closedFace (s, (simplexCells 1).top) ↔
          z.1 ∈ (Y.obj i).closedFace s := fun z =>
      ⟨fun h => h.1, fun h => ⟨h, (MFSimplex.Cells.isPLCells_simplexCells 1).2.2.2.1 _⟩⟩
    have hf : ∀ x ∈ ((Y.obj i).prod (simplexCells 1)).closedFace (s, (simplexCells 1).top),
        ((x.1, timeI x.2) : (pObj D i).space) ∈ (pObj D i).closedFace (PSt.side s) :=
      fun x hx => (cl_side D i s _).2 ((hcl x).1 hx)
    have hg : ∀ z ∈ (pObj D i).closedFace (PSt.side s),
        ((z.1, vtx z.2) : ((Y.obj i).prod (simplexCells 1)).space) ∈
          ((Y.obj i).prod (simplexCells 1)).closedFace (s, (simplexCells 1).top) :=
      fun z hz => (hcl _).2 ((cl_side D i s z).1 hz)
    have hfg : ∀ z ∈ (pObj D i).closedFace (PSt.side s),
        ((z.1, timeI (vtx z.2)) : (pObj D i).space) = z :=
      fun z _ => Prod.ext rfl (timeI_vtx _)
    have hplf : IsPLMap
        (fun x : ((Y.obj i).prod (simplexCells 1)).closedFace (s, (simplexCells 1).top) =>
          ((Y.obj i).prod (simplexCells 1)).emb x.1)
        (fun x => (pObj D i).emb (x.1.1, timeI x.1.2)) := by
      have h := isPLMap_post (isPLMap_selfOn (poly_face hN (s, (simplexCells 1).top)))
        (affA (Y.obj i).amb)
      have e : (fun x : ((Y.obj i).prod (simplexCells 1)).closedFace (s, (simplexCells 1).top) =>
          affA (Y.obj i).amb (((Y.obj i).prod (simplexCells 1)).emb x.1)) =
          fun x => (pObj D i).emb (x.1.1, timeI x.1.2) :=
        funext fun x => affA_append _ _ _
      exact (congrArg (fun g => IsPLMap _ g) e).mp h
    have hpoly := image_poly (eP := (pObj D i).emb)
      (f := fun x : ((Y.obj i).prod (simplexCells 1)).space =>
        ((x.1, timeI x.2) : (pObj D i).space))
      hN.1 (poly_face hN (s, (simplexCells 1).top)) hf
      (fun z hz => ⟨(z.1, vtx z.2), hg z hz, hfg z hz⟩) hplf
    have hplg : IsPLMap (fun y : (pObj D i).closedFace (PSt.side s) => (pObj D i).emb y.1)
        (fun y => ((Y.obj i).prod (simplexCells 1)).emb (y.1.1, vtx y.1.2)) := by
      have h := isPLMap_post (isPLMap_selfOn hpoly) (affB (Y.obj i).amb)
      have e : (fun y : (pObj D i).closedFace (PSt.side s) =>
          affB (Y.obj i).amb ((pObj D i).emb y.1)) =
          fun y => ((Y.obj i).prod (simplexCells 1)).emb (y.1.1, vtx y.1.2) :=
        funext fun y => affB_cons _ _ _
      exact (congrArg (fun g => IsPLMap _ g) e).mp h
    refine face_transfer ((Y.obj i).prod (simplexCells 1)) (pObj D i) hN (pemb_inj D i)
      (s, (simplexCells 1).top) (PSt.side s) ?_
      (fun x => (x.1, timeI x.2)) (fun z => (z.1, vtx z.2)) hf hg
      (fun x _ => Prod.ext rfl (vtx_timeI _)) hfg hplf hplg (fun x _ => ?_)
    · show (Y.obj i).dim s + 1 =
        (Y.obj i).dim s + ((Finset.univ : Finset (Fin 2)).card - 1)
      simp
    · show (((Y.obj i).strat x.1, (simplexCells 1).strat x.2) =
          (s, (simplexCells 1).top)) ↔ pStrat D i x.1 (timeI x.2) = PSt.side s
      rw [Prod.mk.injEq, strat_top_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rw [pStrat_mid D i x.1 h2 h3, h1]
      · intro h
        by_cases h0 : timeI x.2 = 0
        · rw [h0, pStrat_zero] at h
          exact PSt.noConfusion h
        by_cases h1 : timeI x.2 = 1
        · rw [h1, pStrat_one] at h
          exact PSt.noConfusion h
        rw [pStrat_mid D i x.1 h0 h1] at h
        exact ⟨PSt.side.inj h, h0, h1⟩
  | cap a =>
    have hN := MFSimplex.Cells.isPLCells_simplexCells a.1.1
    obtain ⟨g, hg, hgPL⟩ := ((D.tri i).2.1 a.1 a.2).2.2.2.1
    have hf : ∀ v ∈ (simplexCells a.1.1).closedFace (simplexCells a.1.1).top,
        ((a.1.2 v, 1) : (pObj D i).space) ∈ (pObj D i).closedFace (PSt.cap a) :=
      fun v _ => (cl_cap D i a _).2 ⟨rfl, v, rfl⟩
    have hg' : ∀ z ∈ (pObj D i).closedFace (PSt.cap a),
        g z.1 ∈ (simplexCells a.1.1).closedFace (simplexCells a.1.1).top :=
      fun z _ => hN.2.2.2.1 _
    have hfg : ∀ z ∈ (pObj D i).closedFace (PSt.cap a),
        ((a.1.2 (g z.1), 1) : (pObj D i).space) = z := by
      intro z hz
      obtain ⟨h1, v, hv⟩ := (cl_cap D i a z).1 hz
      refine Prod.ext ?_ h1.symm
      show a.1.2 (g z.1) = z.1
      rw [← hv, hg]
    have hplf : IsPLMap
        (fun v : (simplexCells a.1.1).closedFace (simplexCells a.1.1).top =>
          (simplexCells a.1.1).emb v.1)
        (fun v => (pObj D i).emb (a.1.2 v.1, 1)) :=
      isPLMap_cons (isPLMap_restrict (sm_pl D i a)
        (Subtype.val : (simplexCells a.1.1).closedFace (simplexCells a.1.1).top →
          (simplexCells a.1.1).space)) (AffineMap.const ℝ _ (1 : ℝ))
    have hpoly := image_poly (eP := (pObj D i).emb)
      (f := fun v : (simplexCells a.1.1).space => ((a.1.2 v, 1) : (pObj D i).space))
      hN.1 (poly_face hN (simplexCells a.1.1).top) hf
      (fun z hz => ⟨g z.1, hg' z hz, hfg z hz⟩) hplf
    have hplg : IsPLMap (fun y : (pObj D i).closedFace (PSt.cap a) => (pObj D i).emb y.1)
        (fun y => (simplexCells a.1.1).emb (g y.1.1)) :=
      MFChainOps.IsPLMap.comp (h := fun y => y) (pl_fst D i hpoly)
        (isPLMap_restrict hgPL (fun y : (pObj D i).closedFace (PSt.cap a) =>
          (⟨y.1.1, ((cl_cap D i a y.1).1 y.2).2⟩ : range a.1.2)))
    refine face_transfer (simplexCells a.1.1) (pObj D i) hN (pemb_inj D i)
      (simplexCells a.1.1).top (PSt.cap a) ?_
      (fun v => (a.1.2 v, 1)) (fun z => g z.1) hf hg' (fun v _ => hg v) hfg hplf hplg
      (fun v _ => ?_)
    · show a.1.1 = (Finset.univ : Finset (Fin (a.1.1 + 1))).card - 1
      simp
    · show (simplexCells a.1.1).strat v = (simplexCells a.1.1).top ↔
        pStrat D i (a.1.2 v) 1 = PSt.cap a
      rw [pStrat_one]
      constructor
      · intro h
        exact congrArg PSt.cap (cellOf_eq D i _ a v (open_of_strat h) rfl)
      · intro h
        have key : ∀ b : Sm D i, b = a →
            (∃ w : Δ b.1.1, (∀ j, 0 < w.val j) ∧ b.1.2 w = a.1.2 v) →
            (simplexCells a.1.1).strat v = (simplexCells a.1.1).top := by
          intro b hb
          subst b
          rintro ⟨w, hw, hwa⟩
          rw [sm_inj D i a hwa] at hw
          exact strat_open hw
        exact key _ (PSt.cap.inj h) (cellOf_open D i _)

lemma isOpen_up (M : PLCellsData) [Finite M.S] (hinj : Function.Injective M.emb)
    (hpoly : ∀ v, IsCompactPolyhedron (M.emb '' M.closedFace v)) (s : M.S) :
    IsOpen {x : M.space | s ≤ M.strat x} := by
  have hcl : ∀ v, IsClosed (M.closedFace v) := by
    intro v
    rw [← preimage_image_eq (M.closedFace v) hinj]
    exact (isCompact_of_poly (hpoly v)).isClosed.preimage continuous_induced_dom
  rw [← isClosed_compl_iff]
  have : {x : M.space | s ≤ M.strat x}ᶜ = ⋃ v ∈ {v : M.S | ¬ s ≤ v}, M.closedFace v := by
    ext x
    simp only [PLCellsData.closedFace, mem_compl_iff, mem_setOf_eq, mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨M.strat x, h, le_rfl⟩, fun ⟨v, hv, hx⟩ h => hv (le_trans h hx)⟩
  rw [this]
  exact (Set.toFinite _).isClosed_biUnion fun v _ => hcl v

theorem isPLCells_pObj (i : I) : (pObj D i).IsPLCells := by
  have : Finite (Y.face i) := (Y.valid.1 i).2.1
  have : Finite (Sm D i) := finite_Sm D i
  have hfin : Finite (pObj D i).S := (inferInstance : Finite (PSt (Y.face i) (Sm D i)))
  exact ⟨pemb_inj D i, hfin,
    fun s => isOpen_up (pObj D i) (pemb_inj D i) (fun v => (face_cond D i v).2.2.1.1) s,
    fun v => p_le_top D i v, fun v => face_cond D i v⟩

lemma pl_fst_univ (i : I) :
    IsPLMap (pObj D i).emb (fun z : (pObj D i).space => (Y.obj i).emb z.1) := by
  have h := isPLMap_post (MFSat.isPLMap_emb (isPLCells_pObj D i)) (tailAff (Y.obj i).amb)
  have e : (fun z : (pObj D i).space => tailAff (Y.obj i).amb ((pObj D i).emb z)) =
      fun z => (Y.obj i).emb z.1 := funext fun z => tailAff_cons _ _ _
  exact (congrArg (fun g => IsPLMap _ g) e).mp h

/-! ### Face identifications of the cylinder -/

lemma iso_of {α β : Type*} [PartialOrder α] [PartialOrder β] (b : β) (σ : α → β)
    (hle : ∀ t t', σ t ≤ σ t' ↔ t ≤ t') (hmem : ∀ t, σ t ≤ b)
    (hsurj : ∀ u, u ≤ b → ∃ t, σ t = u) : ∃ e : α ≃o Set.Iic b, ∀ t, (e t : β) = σ t := by
  have hinj : Function.Injective σ := fun t t' h =>
    le_antisymm ((hle _ _).1 h.le) ((hle _ _).1 h.ge)
  let E : α ≃ Set.Iic b := Equiv.ofBijective (fun t => (⟨σ t, hmem t⟩ : Set.Iic b))
    ⟨fun t t' h => hinj (Subtype.ext_iff.1 h), fun u => by
      obtain ⟨t, ht⟩ := hsurj u.1 u.2
      exact ⟨t, Subtype.ext ht⟩⟩
  exact ⟨{ toEquiv := E, map_rel_iff' := fun {t t'} => hle t t' }, fun t => rfl⟩

lemma id_bot (i : I) (s : Y.face i) :
    IsFaceIdentification (pObj D i) (Y.obj (Y.child i s)) (PSt.bot s)
      (fun x => (Y.incl i s x, 0)) (fun t => PSt.bot (Y.parentFace i s t)) := by
  have h := Y.valid.2 i s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y e
    exact incl_inj i s (Prod.ext_iff.1 e).1
  · ext z
    rw [cl_bot, ← range_incl Y i s]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨rfl, x, rfl⟩
    · rintro ⟨h0, x, hx⟩
      exact ⟨x, Prod.ext hx h0.symm⟩
  · exact @iso_of _ _ (Y.obj (Y.child i s)).order (pOrder D i) (PSt.bot s)
      (fun t => PSt.bot (Y.parentFace i s t)) (fun t t' => parent_le_iff i s t t')
      (fun t => parent_le Y i s t)
      (fun u hu => by
        cases u with
        | bot u =>
          obtain ⟨t, ht⟩ := parent_surj Y i s u hu
          exact ⟨t, congrArg PSt.bot ht⟩
        | side u => exact False.elim hu
        | cap a => exact False.elim hu)
  · intro x
    show pStrat D i (Y.incl i s x) 0 =
      PSt.bot (Y.parentFace i s ((Y.obj (Y.child i s)).strat x))
    rw [pStrat_zero, strat_incl]
  · intro t
    exact h.2.2.2.2.1 t
  · exact isPLMap_cons h.2.2.2.2.2.1 (AffineMap.const ℝ _ (0 : ℝ))
  · obtain ⟨g, hg, hgPL⟩ := h.2.2.2.2.2.2
    refine ⟨fun z => g z.1, hg, ?_⟩
    have hS := (face_cond D i (PSt.bot s)).2.2.1.1
    exact MFChainOps.IsPLMap.comp (h := fun y => y) (pl_fst D i hS)
      (isPLMap_restrict hgPL (fun y : (pObj D i).closedFace (PSt.bot s) =>
        (⟨y.1.1, ((cl_bot D i s y.1).1 y.2).2⟩ : (Y.obj i).closedFace s)))

/-- The map of strata of a side face. -/
def sideMap (i : I) (s : Y.face i) :
    PSt (Y.face (Y.child i s)) (Sm D (Y.child i s)) → PSt (Y.face i) (Sm D i)
  | PSt.bot t => PSt.bot (Y.parentFace i s t)
  | PSt.side t => PSt.side (Y.parentFace i s t)
  | PSt.cap a => PSt.cap (pushT D i s a)

lemma sideMap_le_iff (i : I) (s : Y.face i)
    (a b : PSt (Y.face (Y.child i s)) (Sm D (Y.child i s))) :
    (pOrder D i).le (sideMap D i s a) (sideMap D i s b) ↔
      (pOrder D (Y.child i s)).le a b := by
  cases a with
  | bot a =>
    cases b with
    | bot b => exact parent_le_iff i s a b
    | side b => exact parent_le_iff i s a b
    | cap b => exact Iff.rfl
  | side a =>
    cases b with
    | bot b => exact Iff.rfl
    | side b => exact parent_le_iff i s a b
    | cap b => exact Iff.rfl
  | cap a =>
    cases b with
    | bot b => exact Iff.rfl
    | side b =>
      show range (pushT D i s a).1.2 ⊆ (Y.obj i).closedFace (Y.parentFace i s b) ↔
        range a.1.2 ⊆ (Y.obj (Y.child i s)).closedFace b
      rw [range_pushT, image_subset_iff]
      exact ⟨fun h x hx => (closedFace_parent i s b x).1 (h hx),
        fun h x hx => (closedFace_parent i s b x).2 (h hx)⟩
    | cap b =>
      show range (pushT D i s a).1.2 ⊆ range (pushT D i s b).1.2 ↔ range a.1.2 ⊆ range b.1.2
      rw [range_pushT, range_pushT, image_subset_image_iff (incl_inj i s)]

lemma id_side (i : I) (s : Y.face i) :
    IsFaceIdentification (pObj D i) (pObj D (Y.child i s)) (PSt.side s)
      (fun z => (Y.incl i s z.1, z.2)) (sideMap D i s) := by
  have h := Y.valid.2 i s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (incl_inj i s e1) e2
  · ext z
    rw [cl_side, ← range_incl Y i s]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨(x, z.2), Prod.ext hx rfl⟩
  · exact @iso_of _ _ (pOrder D (Y.child i s)) (pOrder D i) (PSt.side s) (sideMap D i s)
      (sideMap_le_iff D i s)
      (fun t => by
        cases t with
        | bot t => exact parent_le Y i s t
        | side t => exact parent_le Y i s t
        | cap a => exact range_pushT_subset D i s a)
      (fun u hu => by
        cases u with
        | bot u =>
          obtain ⟨t, ht⟩ := parent_surj Y i s u hu
          exact ⟨PSt.bot t, congrArg PSt.bot ht⟩
        | side u =>
          obtain ⟨t, ht⟩ := parent_surj Y i s u hu
          exact ⟨PSt.side t, congrArg PSt.side ht⟩
        | cap b =>
          obtain ⟨a, ha⟩ := pushT_surj D i s b hu
          exact ⟨PSt.cap a, congrArg PSt.cap ha⟩)
  · intro z
    show pStrat D i (Y.incl i s z.1) z.2 = sideMap D i s (pStrat D (Y.child i s) z.1 z.2)
    by_cases h0 : z.2 = 0
    · rw [h0, pStrat_zero, pStrat_zero, strat_incl]
      rfl
    by_cases h1 : z.2 = 1
    · rw [h1, pStrat_one, pStrat_one, cellOf_incl]
      rfl
    rw [pStrat_mid D _ _ h0 h1, pStrat_mid D _ _ h0 h1, strat_incl]
    rfl
  · intro t
    cases t with
    | bot t => exact h.2.2.2.2.1 t
    | side t => exact congrArg (· + 1) (h.2.2.2.2.1 t)
    | cap a => rfl
  · have h1 : IsPLMap (pObj D (Y.child i s)).emb
        (fun z => (Y.obj i).emb (Y.incl i s z.1)) :=
      MFChainOps.IsPLMap.comp (h := fun z : (pObj D (Y.child i s)).space => z.1)
        (pl_fst_univ D (Y.child i s)) h.2.2.2.2.2.1
    exact isPLMap_cons h1 (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0).toAffineMap
  · obtain ⟨g, hg, hgPL⟩ := h.2.2.2.2.2.2
    refine ⟨fun z => (g z.1, z.2), fun z => Prod.ext (hg z.1) rfl, ?_⟩
    have hS := (face_cond D i (PSt.side s)).2.2.1.1
    have h1 : IsPLMap (fun y : (pObj D i).closedFace (PSt.side s) => (pObj D i).emb y.1)
        (fun y => (Y.obj (Y.child i s)).emb (g y.1.1)) :=
      MFChainOps.IsPLMap.comp (h := fun y => y) (pl_fst D i hS)
        (isPLMap_restrict hgPL (fun y : (pObj D i).closedFace (PSt.side s) =>
          (⟨y.1.1, (cl_side D i s y.1).1 y.2⟩ : (Y.obj i).closedFace s)))
    exact isPLMap_cons h1 (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0).toAffineMap

lemma simplex_closedFace_le {n : ℕ} (u u' : (simplexCells n).S) :
    (simplexCells n).closedFace u ⊆ (simplexCells n).closedFace u' ↔ u ≤ u' := by
  constructor
  · intro h
    have h1 : simplexFaceIndex.incl n u (bary _) ∈ (simplexCells n).closedFace u :=
      (Set.ext_iff.1 (range_incl ΔY n u) _).1 ⟨_, rfl⟩
    have h2 := h h1
    exact le_of_eq_of_le (strat_incl_open n u _ (bary_pos _)).symm h2
  · exact fun h x hx => le_trans hx h

lemma id_cap (i : I) (a : Sm D i) :
    IsFaceIdentification (pObj D i) (Y.obj (φ.toFun a.1.1)) (PSt.cap a)
      (fun y => (a.1.2 ((φ.cellMap a.1.1).symm y), 1))
      (fun t => PSt.cap (fc D i a ((φ.stratMap a.1.1).symm t))) := by
  have hφn := D.hφ.1 a.1.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y e
    exact (φ.cellMap a.1.1).symm.injective (sm_inj D i a (Prod.ext_iff.1 e).1)
  · ext z
    rw [cl_cap]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨rfl, _, rfl⟩
    · rintro ⟨h1, v, hv⟩
      refine ⟨φ.cellMap a.1.1 v, Prod.ext ?_ h1.symm⟩
      show a.1.2 ((φ.cellMap a.1.1).symm (φ.cellMap a.1.1 v)) = z.1
      rw [Equiv.symm_apply_apply]
      exact hv
  · refine @iso_of _ _ (Y.obj (φ.toFun a.1.1)).order (pOrder D i) (PSt.cap a)
      (fun t => PSt.cap (fc D i a ((φ.stratMap a.1.1).symm t)))
      (fun t t' => ?_) (fun t => ?_) (fun u hu => ?_)
    · show range (fc D i a ((φ.stratMap a.1.1).symm t)).1.2 ⊆
        range (fc D i a ((φ.stratMap a.1.1).symm t')).1.2 ↔ t ≤ t'
      rw [range_fc, range_fc, image_subset_image_iff (sm_inj D i a)]
      exact (simplex_closedFace_le _ _).trans (φ.stratMap a.1.1).symm.le_iff_le
    · show range (fc D i a ((φ.stratMap a.1.1).symm t)).1.2 ⊆ range a.1.2
      rw [range_fc]
      exact image_subset_range _ _
    · cases u with
      | bot u => exact False.elim hu
      | side u => exact False.elim hu
      | cap b =>
        obtain ⟨v, hv⟩ := face_of_range D i a b hu
        refine ⟨φ.stratMap a.1.1 v, ?_⟩
        show PSt.cap (fc D i a ((φ.stratMap a.1.1).symm (φ.stratMap a.1.1 v))) = PSt.cap b
        rw [OrderIso.symm_apply_apply, hv]
  · intro y
    have h1 : (Y.obj (φ.toFun a.1.1)).strat y =
        φ.stratMap a.1.1 ((simplexCells a.1.1).strat ((φ.cellMap a.1.1).symm y)) := by
      have := hφn.2.2.1 ((φ.cellMap a.1.1).symm y)
      rwa [Equiv.apply_symm_apply] at this
    show pStrat D i (a.1.2 ((φ.cellMap a.1.1).symm y)) 1 =
      PSt.cap (fc D i a ((φ.stratMap a.1.1).symm ((Y.obj (φ.toFun a.1.1)).strat y)))
    rw [pStrat_one, cellOf_apply, h1, OrderIso.symm_apply_apply]
  · intro t
    show (fc D i a ((φ.stratMap a.1.1).symm t)).1.1 = (Y.obj (φ.toFun a.1.1)).dim t
    have h1 : (Y.obj (φ.toFun a.1.1)).dim (φ.stratMap a.1.1 ((φ.stratMap a.1.1).symm t)) =
        (simplexCells a.1.1).dim ((φ.stratMap a.1.1).symm t) :=
      hφn.2.2.2 ((φ.stratMap a.1.1).symm t)
    rw [OrderIso.apply_symm_apply] at h1
    exact h1.symm
  · have h1 : IsPLMap (Y.obj (φ.toFun a.1.1)).emb
        (fun y => (Y.obj i).emb (a.1.2 ((φ.cellMap a.1.1).symm y))) :=
      MFChainOps.IsPLMap.comp (h := fun y => (φ.cellMap a.1.1).symm y) hφn.2.1 (sm_pl D i a)
    exact isPLMap_cons h1 (AffineMap.const ℝ _ (1 : ℝ))
  · obtain ⟨g, hg, hgPL⟩ := ((D.tri i).2.1 a.1 a.2).2.2.2.1
    refine ⟨fun z => φ.cellMap a.1.1 (g z.1), fun y => ?_, ?_⟩
    · show φ.cellMap a.1.1 (g (a.1.2 ((φ.cellMap a.1.1).symm y))) = y
      rw [hg, Equiv.apply_symm_apply]
    · have hS := (face_cond D i (PSt.cap a)).2.2.1.1
      have h1 : IsPLMap (fun z : (pObj D i).closedFace (PSt.cap a) => (pObj D i).emb z.1)
          (fun z => (simplexCells a.1.1).emb (g z.1.1)) :=
        MFChainOps.IsPLMap.comp (h := fun y => y) (pl_fst D i hS)
          (isPLMap_restrict hgPL (fun z : (pObj D i).closedFace (PSt.cap a) =>
            (⟨z.1.1, ((cl_cap D i a z.1).1 z.2).2⟩ : range a.1.2)))
      exact MFChainOps.IsPLMap.comp
        (h := fun z : (pObj D i).closedFace (PSt.cap a) => g z.1.1) h1 hφn.1

/-! ### The MF-set of members and cylinders -/

@[reducible] def vObj : I ⊕ I → PLCellsData
  | Sum.inl i => Y.obj i
  | Sum.inr i => pObj D i

def vChild : (j : I ⊕ I) → (vObj D j).S → I ⊕ I
  | Sum.inl i, s => Sum.inl (Y.child i s)
  | Sum.inr i, PSt.bot s => Sum.inl (Y.child i s)
  | Sum.inr i, PSt.side s => Sum.inr (Y.child i s)
  | Sum.inr _, PSt.cap a => Sum.inl (φ.toFun a.1.1)

def vIncl : (j : I ⊕ I) → (s : (vObj D j).S) → (vObj D (vChild D j s)).space →
    (vObj D j).space
  | Sum.inl i, s => fun x => Y.incl i s x
  | Sum.inr i, PSt.bot s => fun x => (Y.incl i s x, 0)
  | Sum.inr i, PSt.side s => fun z => (Y.incl i s z.1, z.2)
  | Sum.inr _, PSt.cap a => fun y => (a.1.2 ((φ.cellMap a.1.1).symm y), 1)

def vPar : (j : I ⊕ I) → (s : (vObj D j).S) → (vObj D (vChild D j s)).S → (vObj D j).S
  | Sum.inl i, s => fun t => Y.parentFace i s t
  | Sum.inr i, PSt.bot s => fun t => PSt.bot (Y.parentFace i s t)
  | Sum.inr i, PSt.side s => fun t => sideMap D i s t
  | Sum.inr i, PSt.cap a => fun t => PSt.cap (fc D i a ((φ.stratMap a.1.1).symm t))

lemma vValid (j : I ⊕ I) (s : (vObj D j).S) :
    IsFaceIdentification (vObj D j) (vObj D (vChild D j s)) s (vIncl D j s) (vPar D j s) := by
  match j, s with
  | Sum.inl i, s => exact Y.valid.2 i s
  | Sum.inr i, PSt.bot s => exact id_bot D i s
  | Sum.inr i, PSt.side s => exact id_side D i s
  | Sum.inr i, PSt.cap a => exact id_cap D i a

lemma cast_pair {j k : I} (h : j = k) (z : Y.cell j × unitInterval) :
    cast (congrArg (fun j => Y.cell j × unitInterval) h) z =
      (cast (congrArg Y.cell h) z.1, z.2) := by
  subst h; rfl

lemma cast_pbot {j k : I} (h : j = k) (t : Y.face j) :
    cast (congrArg (fun j => PSt (Y.face j) (Sm D j)) h) (PSt.bot t) =
      PSt.bot (cast (congrArg Y.face h) t) := by
  subst h; rfl

lemma cast_pside {j k : I} (h : j = k) (t : Y.face j) :
    cast (congrArg (fun j => PSt (Y.face j) (Sm D j)) h) (PSt.side t) =
      PSt.side (cast (congrArg Y.face h) t) := by
  subst h; rfl

lemma cast_pcap {j k : I} (h : j = k) (a : Sm D j) :
    cast (congrArg (fun j => PSt (Y.face j) (Sm D j)) h) (PSt.cap a) =
      PSt.cap (cast (congrArg (Sm D) h) a) := by
  subst h; rfl

lemma val_cast {j k : I} (h : j = k) (a : Sm D j) :
    (cast (congrArg (Sm D) h) a).1 = recast Y h a.1 := by
  subst h; rfl

lemma pushT_pushT (i : I) (s : Y.face i) (t : Y.face (Y.child i s))
    (b : Sm D (Y.child (Y.child i s) t))
    (h : Y.child (Y.child i s) t = Y.child i (Y.parentFace i s t)) :
    pushT D i s (pushT D (Y.child i s) t b) =
      pushT D i (Y.parentFace i s t) (cast (congrArg (Sm D) h) b) := by
  apply Subtype.ext
  show push Y i s (push Y (Y.child i s) t b.1) =
    push Y i (Y.parentFace i s t) (cast (congrArg (Sm D) h) b).1
  rw [val_cast D h, push_push]

lemma fc_fc (i : I) (a : Sm D i) (u : (simplexCells a.1.1).S)
    (w : (simplexCells (u.1.card - 1)).S) :
    fc D i (fc D i a u) w = fc D i a (simplexFaceIndex.parentFace a.1.1 u w) :=
  Subtype.ext (face_face a.1.1 u w a.1.2)

include D in
lemma child_phi (n : ℕ) (t : Y.face (φ.toFun n)) :
    Y.child (φ.toFun n) t =
      φ.toFun (simplexFaceIndex.child n ((φ.stratMap n).symm t)) := by
  obtain ⟨u, rfl⟩ := (φ.stratMap n).surjective t
  obtain ⟨h, -, -⟩ := D.hφ.2 n u
  rw [OrderIso.symm_apply_apply]
  exact h

include D in
lemma phi_incl (n : ℕ) (u u' : (simplexCells n).S) (hu : u' = u)
    (x : Y.cell (Y.child (φ.toFun n) (φ.stratMap n u)))
    (h : Y.child (φ.toFun n) (φ.stratMap n u) = φ.toFun (simplexFaceIndex.child n u')) :
    (φ.cellMap n).symm (Y.incl (φ.toFun n) (φ.stratMap n u) x) =
      simplexFaceIndex.incl n u'
        ((φ.cellMap (simplexFaceIndex.child n u')).symm (cast (congrArg Y.cell h) x)) := by
  subst u'
  obtain ⟨h', hpt, -⟩ := D.hφ.2 n u
  apply (φ.cellMap n).injective
  rw [Equiv.apply_symm_apply, hpt]
  refine congrArg _ ?_
  rw [Equiv.apply_symm_apply, cast_cast, cast_eq]

include D in
lemma phi_parent (n : ℕ) (u u' : (simplexCells n).S) (hu : u' = u)
    (v : Y.face (Y.child (φ.toFun n) (φ.stratMap n u)))
    (h : Y.child (φ.toFun n) (φ.stratMap n u) = φ.toFun (simplexFaceIndex.child n u')) :
    (φ.stratMap n).symm (Y.parentFace (φ.toFun n) (φ.stratMap n u) v) =
      simplexFaceIndex.parentFace n u'
        ((φ.stratMap (simplexFaceIndex.child n u')).symm (cast (congrArg Y.face h) v)) := by
  subst u'
  obtain ⟨h', -, hst⟩ := D.hφ.2 n u
  apply (φ.stratMap n).injective
  rw [OrderIso.apply_symm_apply, hst]
  refine congrArg _ ?_
  rw [OrderIso.apply_symm_apply, cast_cast, cast_eq]

lemma strict1 (j : I ⊕ I) (s : (vObj D j).S) (hs : IsMax s) :
    ∃ h : vChild D j s = j,
      (∀ x : (vObj D (vChild D j s)).space,
        vIncl D j s x = cast (congrArg (fun j => (vObj D j).space) h) x) ∧
      (∀ t : (vObj D (vChild D j s)).S,
        vPar D j s t = cast (congrArg (fun j => (vObj D j).S) h) t) := by
  match j, s, hs with
  | Sum.inl i, s, hs =>
    obtain ⟨h, h1, h2⟩ := Y.strict.1 i s hs
    exact ⟨congrArg Sum.inl h, fun x => h1 x, fun t => h2 t⟩
  | Sum.inr i, PSt.bot s, hs =>
    exact False.elim (hs (show (pOrder D i).le (PSt.bot s) (PSt.side s) from
      le_refl (α := Y.face i) s))
  | Sum.inr i, PSt.side s, hs =>
    have hs' : IsMax s := fun t hst =>
      hs (show (pOrder D i).le (PSt.side s) (PSt.side t) from hst)
    obtain ⟨h, h1, h2⟩ := Y.strict.1 i s hs'
    refine ⟨congrArg Sum.inr h, fun z => ?_, fun t => ?_⟩
    · show (Y.incl i s z.1, z.2) = cast (congrArg (fun j => Y.cell j × unitInterval) h) z
      rw [cast_pair h]
      exact Prod.ext (h1 z.1) rfl
    · show sideMap D i s t = cast (congrArg (fun j => PSt (Y.face j) (Sm D j)) h) t
      cases t with
      | bot t =>
        rw [cast_pbot D h]
        exact congrArg PSt.bot (h2 t)
      | side t =>
        rw [cast_pside D h]
        exact congrArg PSt.side (h2 t)
      | cap a =>
        rw [cast_pcap D h]
        refine congrArg PSt.cap (Subtype.ext ?_)
        rw [val_cast D h]
        exact congrArg (Sigma.mk _) (funext fun v => h1 _)
  | Sum.inr i, PSt.cap a, hs =>
    exact False.elim (hs (show (pOrder D i).le (PSt.cap a) (PSt.side (Y.obj i).top) from
      fun x _ => (Y.valid.1 i).2.2.2.1 _))

lemma strict2 (j : I ⊕ I) (s : (vObj D j).S) (t : (vObj D (vChild D j s)).S) :
    vChild D (vChild D j s) t = vChild D j (vPar D j s t) := by
  match j, s, t with
  | Sum.inl i, s, t => exact congrArg Sum.inl (Y.strict.2.1 i s t)
  | Sum.inr i, PSt.bot s, t => exact congrArg Sum.inl (Y.strict.2.1 i s t)
  | Sum.inr i, PSt.side s, PSt.bot t => exact congrArg Sum.inl (Y.strict.2.1 i s t)
  | Sum.inr i, PSt.side s, PSt.side t => exact congrArg Sum.inr (Y.strict.2.1 i s t)
  | Sum.inr i, PSt.side s, PSt.cap a => exact rfl
  | Sum.inr i, PSt.cap a, t => exact congrArg Sum.inl (child_phi D a.1.1 t)

lemma strict3 (j : I ⊕ I) (s : (vObj D j).S) (t : (vObj D (vChild D j s)).S)
    (h : vChild D (vChild D j s) t = vChild D j (vPar D j s t))
    (x : (vObj D (vChild D (vChild D j s) t)).space) :
    vIncl D j s (vIncl D (vChild D j s) t x) =
      vIncl D j (vPar D j s t) (cast (congrArg (fun j => (vObj D j).space) h) x) := by
  match j, s, t, h, x with
  | Sum.inl i, s, t, h, x => exact Y.strict.2.2.1 i s t (Sum.inl.inj h) x
  | Sum.inr i, PSt.bot s, t, h, x =>
    exact Prod.ext (Y.strict.2.2.1 i s t (Sum.inl.inj h) x) rfl
  | Sum.inr i, PSt.side s, PSt.bot t, h, x =>
    exact Prod.ext (Y.strict.2.2.1 i s t (Sum.inl.inj h) x) rfl
  | Sum.inr i, PSt.side s, PSt.side t, h, x =>
    have h' : Y.child (Y.child i s) t = Y.child i (Y.parentFace i s t) := Sum.inr.inj h
    have e : cast (congrArg (fun j => (vObj D j).space) h) x =
        (cast (congrArg Y.cell h') x.1, x.2) := cast_pair h' x
    rw [e]
    exact Prod.ext (Y.strict.2.2.1 i s t h' x.1) rfl
  | Sum.inr i, PSt.side s, PSt.cap a, h, x => exact rfl
  | Sum.inr i, PSt.cap a, t, h, x =>
    obtain ⟨u, rfl⟩ := (φ.stratMap a.1.1).surjective t
    exact Prod.ext (congrArg a.1.2
      (phi_incl D a.1.1 u _ (OrderIso.symm_apply_apply _ _) x (Sum.inl.inj h))) rfl

lemma strict4 (j : I ⊕ I) (s : (vObj D j).S) (t : (vObj D (vChild D j s)).S)
    (h : vChild D (vChild D j s) t = vChild D j (vPar D j s t))
    (w : (vObj D (vChild D (vChild D j s) t)).S) :
    vPar D j s (vPar D (vChild D j s) t w) =
      vPar D j (vPar D j s t) (cast (congrArg (fun j => (vObj D j).S) h) w) := by
  match j, s, t, h, w with
  | Sum.inl i, s, t, h, w => exact Y.strict.2.2.2 i s t (Sum.inl.inj h) w
  | Sum.inr i, PSt.bot s, t, h, w =>
    exact congrArg PSt.bot (Y.strict.2.2.2 i s t (Sum.inl.inj h) w)
  | Sum.inr i, PSt.side s, PSt.bot t, h, w =>
    exact congrArg PSt.bot (Y.strict.2.2.2 i s t (Sum.inl.inj h) w)
  | Sum.inr i, PSt.side s, PSt.side t, h, w =>
    have h' : Y.child (Y.child i s) t = Y.child i (Y.parentFace i s t) := Sum.inr.inj h
    show sideMap D i s (sideMap D (Y.child i s) t w) =
      sideMap D i (Y.parentFace i s t)
        (cast (congrArg (fun j => PSt (Y.face j) (Sm D j)) h') w)
    cases w with
    | bot w =>
      rw [cast_pbot D h']
      exact congrArg PSt.bot (Y.strict.2.2.2 i s t h' w)
    | side w =>
      rw [cast_pside D h']
      exact congrArg PSt.side (Y.strict.2.2.2 i s t h' w)
    | cap b =>
      rw [cast_pcap D h']
      exact congrArg PSt.cap (pushT_pushT D i s t b h')
  | Sum.inr i, PSt.side s, PSt.cap a, h, w => exact rfl
  | Sum.inr i, PSt.cap a, t, h, w =>
    obtain ⟨u, rfl⟩ := (φ.stratMap a.1.1).surjective t
    have e := phi_parent D a.1.1 u _ (OrderIso.symm_apply_apply _ _) w (Sum.inl.inj h)
    refine (congrArg (fun z => PSt.cap (fc D i a z)) e).trans ?_
    exact congrArg PSt.cap (fc_fc D i a _ _).symm

/-- The members of `Y` together with the cylinders over them. -/
def vSet : MFSet (I ⊕ I) where
  obj := vObj D
  child := vChild D
  incl := vIncl D
  parentFace := vPar D
  valid := ⟨fun j => by
    match j with
    | Sum.inl i => exact Y.valid.1 i
    | Sum.inr i => exact isPLCells_pObj D i, fun j s => vValid D j s⟩
  strict := ⟨strict1 D, strict2 D, strict3 D, strict4 D⟩

def uHom : Y.toFaceIndex.Hom (vSet D).toFaceIndex where
  toFun := Sum.inl
  cellMap := fun _ => Equiv.refl _
  stratMap := fun _ => OrderIso.refl _

lemma uHom_valid : (uHom D).Valid :=
  ⟨fun i => ⟨MFChainOps.isPLMap_emb Y i, MFChainOps.isPLMap_emb Y i, fun _ => rfl,
    fun _ => rfl⟩, fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩⟩

lemma hom_at {J K : Type} {Z : FaceIndex J} {Z' : FaceIndex K} {f g : Z.Hom Z'} (h : f = g)
    (j : J) (x : Z.cell j) : HEq (f.cellMap j x) (g.cellMap j x) := by
  subst h; rfl

/-! ### The realization of the cylinders inside `Y` -/

section Extend

variable (ψ : (vSet D).toFaceIndex.Hom Y.toFaceIndex) (hψ : ψ.Valid)
  (hid : FaceIndex.Hom.comp ψ (uHom D) = FaceIndex.Hom.id Y.toFaceIndex)

include hid in
lemma psi_inl (j : I) : ψ.toFun (Sum.inl j) = j :=
  congrFun (congrArg FaceIndex.Hom.toFun hid) j

include hid in
lemma psi_cell (j : I) (x : Y.cell j) : HEq (ψ.cellMap (Sum.inl j) x) x :=
  hom_at hid j x

include hψ in
lemma bdry (i : I) (w : PSt (Y.face i) (Sm D i)) :
    ∃ h : Y.child (ψ.toFun (Sum.inr i)) (ψ.stratMap (Sum.inr i) w) =
        ψ.toFun (vChild D (Sum.inr i) w),
      ∀ x, ψ.cellMap (Sum.inr i) (vIncl D (Sum.inr i) w x) =
        Y.incl (ψ.toFun (Sum.inr i)) (ψ.stratMap (Sum.inr i) w)
          (cast (congrArg Y.cell h.symm) (ψ.cellMap (vChild D (Sum.inr i) w) x)) := by
  obtain ⟨h, h1, -⟩ := hψ.2 (Sum.inr i) w
  exact ⟨h, h1⟩

include hψ in
lemma bdry_symm (i : I) (w : PSt (Y.face i) (Sm D i))
    (x : Y.cell (Y.child (ψ.toFun (Sum.inr i)) (ψ.stratMap (Sum.inr i) w)))
    (y : (vObj D (vChild D (Sum.inr i) w)).space)
    (hy : HEq (ψ.cellMap (vChild D (Sum.inr i) w) y) x) :
    (ψ.cellMap (Sum.inr i)).symm
        (Y.incl (ψ.toFun (Sum.inr i)) (ψ.stratMap (Sum.inr i) w) x) =
      vIncl D (Sum.inr i) w y := by
  obtain ⟨h, h1⟩ := bdry D ψ hψ i w
  refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (h1 y).symm)
  exact congrArg _ (eq_of_heq (hy.symm.trans (cast_heq _ _).symm))

end Extend

lemma mark_unique (n : ℕ) (a : Sm D (φ.toFun n)) (ha : a.1.1 = n) :
    a = ⟨⟨n, ⇑(φ.cellMap n)⟩, D.mark n⟩ := by
  set a₀ : Sm D (φ.toFun n) := ⟨⟨n, ⇑(φ.cellMap n)⟩, D.mark n⟩ with ha₀
  have h1 : range a.1.2 ⊆ range a₀.1.2 := fun x _ =>
    ⟨(φ.cellMap n).symm x, (φ.cellMap n).apply_symm_apply x⟩
  obtain ⟨u, hu⟩ := face_of_range D _ a₀ a h1
  have h2 : a.1.1 = u.1.card - 1 := congrArg (fun c : Sm D (φ.toFun n) => c.1.1) hu
  have h3 : u = (simplexCells a₀.1.1).top := simplex_eq_top (n := n) u (by omega)
  rw [h3] at hu
  exact hu.trans (fc_top D _ a₀)

theorem proved :
    ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
      ∀ (φ : simplexFaceIndex.Hom Y.toFaceIndex), φ.Valid →
        let Fac := fun i => {s : Y.toFaceIndex.face i //
          (Y.obj (Y.child i s)).topDim + 1 = (Y.obj i).topDim}
        ∃ (r : I → I) (e : ∀ i, PLEquiv (Y.obj (r i)).emb
          (fun z : Y.toFaceIndex.cell i × unitInterval =>
            (Fin.cons (z.2.val : ℝ) ((Y.obj i).emb z.1) : Euc ((Y.obj i).amb + 1)))),
          ∀ i, (Y.obj (r i)).topDim = (Y.obj i).topDim + 1 ∧
            ∃ (b : Fac (r i)) (side : Fac i ↪ Fac (r i)),
              b ∉ Set.range side ∧
              (∃ h : Y.child (r i) b.val = i,
                ∀ x, (e i).toEquiv (Y.incl (r i) b.val x) =
                  (cast (congrArg Y.toFaceIndex.cell h) x, 0)) ∧
              (∀ s : Fac i, ∃ h : Y.child (r i) (side s).val = r (Y.child i s.val),
                ∀ x,
                  let y := (e (Y.child i s.val)).toEquiv (cast (congrArg Y.toFaceIndex.cell h) x)
                  (e i).toEquiv (Y.incl (r i) (side s).val x) = (Y.incl i s.val y.1, y.2)) ∧
              (let cap := fun t : Fac (r i) => t ≠ b ∧ t ∉ Set.range side
               (∀ t, cap t → Y.child (r i) t.val ∈ Set.range φ.toFun) ∧
               (i ∈ Set.range φ.toFun →
                  (∃! t, cap t) ∧
                  ∀ t, cap t → ∃ h : Y.child (r i) t.val = i,
                    ∀ x, (e i).toEquiv (Y.incl (r i) t.val x) =
                      (cast (congrArg Y.toFaceIndex.cell h) x, 1))) := by
  intro I Y hsat φ hφ Fac
  obtain ⟨T, h1, h2, h3, h4⟩ := MFTriCoherent.proved Y φ hφ
  let D : TData Y φ := ⟨T, h1, h2, h3, h4, hφ⟩
  obtain ⟨ψ, hψ, hid⟩ := MFSatExtendHom.proved Y (vSet D) Y hsat (uHom D)
    (FaceIndex.Hom.id Y.toFaceIndex) (uHom_valid D) (fun _ _ h => Sum.inl.inj h)
    (MFChainOps.valid_id Y)
  refine ⟨fun i => ψ.toFun (Sum.inr i),
    fun i => ⟨(ψ.cellMap (Sum.inr i)).symm, (hψ.1 (Sum.inr i)).2.1, (hψ.1 (Sum.inr i)).1⟩,
    fun i => ?_⟩
  have htop : ψ.stratMap (Sum.inr i) (PSt.side (Y.obj i).top) =
      (Y.obj (ψ.toFun (Sum.inr i))).top := by
    refine le_antisymm ((Y.valid.1 _).2.2.2.1 _) ?_
    have h := (ψ.stratMap (Sum.inr i)).monotone
      (show (pOrder D i).le ((ψ.stratMap (Sum.inr i)).symm (Y.obj (ψ.toFun (Sum.inr i))).top)
        (PSt.side (Y.obj i).top) from p_le_top D i _)
    rwa [OrderIso.apply_symm_apply] at h
  have hdim : ∀ w : PSt (Y.face i) (Sm D i),
      (Y.obj (ψ.toFun (Sum.inr i))).dim (ψ.stratMap (Sum.inr i) w) = pDim D i w :=
    fun w => (hψ.1 (Sum.inr i)).2.2.2 w
  have htd : (Y.obj (ψ.toFun (Sum.inr i))).topDim = (Y.obj i).topDim + 1 := by
    show (Y.obj (ψ.toFun (Sum.inr i))).dim (Y.obj (ψ.toFun (Sum.inr i))).top = _
    rw [← htop]
    exact hdim _
  have hFac : ∀ w : PSt (Y.face i) (Sm D i), pDim D i w = (Y.obj i).topDim →
      (Y.obj (Y.child (ψ.toFun (Sum.inr i)) (ψ.stratMap (Sum.inr i) w))).topDim + 1 =
        (Y.obj (ψ.toFun (Sum.inr i))).topDim := by
    intro w hw
    rw [MFChainOps.topDim_child, hdim, hw, htd]
  have hside : ∀ s : Fac i, pDim D i (PSt.side s.1) = (Y.obj i).topDim := fun s => by
    show (Y.obj i).dim s.1 + 1 = _
    rw [← MFChainOps.topDim_child Y i s.1]
    exact s.2
  let b : Fac (ψ.toFun (Sum.inr i)) :=
    ⟨ψ.stratMap (Sum.inr i) (PSt.bot (Y.obj i).top), hFac _ rfl⟩
  let side : Fac i ↪ Fac (ψ.toFun (Sum.inr i)) :=
    ⟨fun s => ⟨ψ.stratMap (Sum.inr i) (PSt.side s.1), hFac _ (hside s)⟩, fun s s' h => by
      have := (ψ.stratMap (Sum.inr i)).injective (Subtype.ext_iff.1 h)
      exact Subtype.ext (PSt.side.inj this)⟩
  have hb : b ∉ Set.range side := by
    rintro ⟨s, hs⟩
    have := (ψ.stratMap (Sum.inr i)).injective (Subtype.ext_iff.1 hs)
    exact PSt.noConfusion this
  have hbot : ∃ h : Y.child (ψ.toFun (Sum.inr i)) b.1 = i,
      ∀ x, (ψ.cellMap (Sum.inr i)).symm (Y.incl (ψ.toFun (Sum.inr i)) b.1 x) =
        (cast (congrArg Y.toFaceIndex.cell h) x, 0) := by
    obtain ⟨h, -⟩ := bdry D ψ hψ i (PSt.bot (Y.obj i).top)
    obtain ⟨hc, hincl, -⟩ := Y.strict.1 i (Y.obj i).top (fun u _ => (Y.valid.1 i).2.2.2.1 u)
    have h' : Y.child (ψ.toFun (Sum.inr i)) b.1 = Y.child i (Y.obj i).top :=
      h.trans (psi_inl D ψ hid _)
    refine ⟨h'.trans hc, fun x => ?_⟩
    refine (bdry_symm D ψ hψ i (PSt.bot (Y.obj i).top) x (cast (congrArg Y.cell h') x)
      ((psi_cell D ψ hid _ _).trans (cast_heq _ _))).trans ?_
    refine Prod.ext ?_ rfl
    show Y.incl i (Y.obj i).top (cast (congrArg Y.cell h') x) = cast _ x
    rw [hincl, cast_cast]
  have hsides : ∀ s : Fac i, ∃ h : Y.child (ψ.toFun (Sum.inr i)) (side s).1 =
        ψ.toFun (Sum.inr (Y.child i s.1)),
      ∀ x, let y := (ψ.cellMap (Sum.inr (Y.child i s.1))).symm
              (cast (congrArg Y.toFaceIndex.cell h) x)
        (ψ.cellMap (Sum.inr i)).symm (Y.incl (ψ.toFun (Sum.inr i)) (side s).1 x) =
          (Y.incl i s.1 y.1, y.2) := by
    intro s
    obtain ⟨h, -⟩ := bdry D ψ hψ i (PSt.side s.1)
    refine ⟨h, fun x => ?_⟩
    intro y
    exact bdry_symm D ψ hψ i (PSt.side s.1) x y (by
      show HEq (ψ.cellMap (Sum.inr (Y.child i s.1)) y) x
      rw [Equiv.apply_symm_apply]
      exact cast_heq _ _)
  have hclass : ∀ t : Fac (ψ.toFun (Sum.inr i)), t ≠ b ∧ t ∉ Set.range side →
      ∃ a : Sm D i, a.1.1 = (Y.obj i).topDim ∧ t.1 = ψ.stratMap (Sum.inr i) (PSt.cap a) := by
    rintro t ⟨htb, hts⟩
    have key : ∀ w : PSt (Y.face i) (Sm D i), ψ.stratMap (Sum.inr i) w = t.1 →
        ∃ a : Sm D i, a.1.1 = (Y.obj i).topDim ∧
          t.1 = ψ.stratMap (Sum.inr i) (PSt.cap a) := by
      intro w hw
      have hwd : pDim D i w = (Y.obj i).topDim := by
        have h : (Y.obj (Y.child (ψ.toFun (Sum.inr i)) t.1)).topDim + 1 =
            (Y.obj i).topDim + 1 := t.2.trans htd
        rw [MFChainOps.topDim_child, ← hw, hdim] at h
        omega
      cases w with
      | bot s =>
        refine absurd ?_ htb
        have hs : s = (Y.obj i).top := (MFProductOrient.dim_le_and_eq (Y.valid.1 i) s).2 hwd
        apply Subtype.ext
        rw [← hw, hs]
      | side s =>
        refine absurd ?_ hts
        have hs : (Y.obj (Y.child i s)).topDim + 1 = (Y.obj i).topDim := by
          rw [MFChainOps.topDim_child]
          exact hwd
        exact ⟨⟨s, hs⟩, Subtype.ext hw⟩
      | cap a => exact ⟨a, hwd, hw.symm⟩
    obtain ⟨w, hw⟩ := (ψ.stratMap (Sum.inr i)).surjective t.1
    exact key w hw
  have hcap1 : ∀ t : Fac (ψ.toFun (Sum.inr i)), t ≠ b ∧ t ∉ Set.range side →
      Y.child (ψ.toFun (Sum.inr i)) t.1 ∈ Set.range φ.toFun := by
    intro t ht
    obtain ⟨a, -, hta⟩ := hclass t ht
    obtain ⟨h, -⟩ := bdry D ψ hψ i (PSt.cap a)
    rw [hta]
    exact ⟨a.1.1, (h.trans (psi_inl D ψ hid _)).symm⟩
  have hcap2 : i ∈ Set.range φ.toFun → (∃! t, t ≠ b ∧ t ∉ Set.range side) ∧
      ∀ t : Fac (ψ.toFun (Sum.inr i)), t ≠ b ∧ t ∉ Set.range side →
        ∃ h : Y.child (ψ.toFun (Sum.inr i)) t.1 = i,
          ∀ x, (ψ.cellMap (Sum.inr i)).symm (Y.incl (ψ.toFun (Sum.inr i)) t.1 x) =
            (cast (congrArg Y.toFaceIndex.cell h) x, 1) := by
    intro hi
    have key : ∀ n, φ.toFun n = i → (∃! t, t ≠ b ∧ t ∉ Set.range side) ∧
        ∀ t : Fac (ψ.toFun (Sum.inr i)), t ≠ b ∧ t ∉ Set.range side →
          ∃ h : Y.child (ψ.toFun (Sum.inr i)) t.1 = i,
            ∀ x, (ψ.cellMap (Sum.inr i)).symm (Y.incl (ψ.toFun (Sum.inr i)) t.1 x) =
              (cast (congrArg Y.toFaceIndex.cell h) x, 1) := by
      intro n hni
      have hn : (Y.obj i).topDim = n := hni ▸ MFTriCoherent.topDim_toFun Y φ hφ n
      have ha : ∃ a₀ : Sm D i, a₀.1.1 = (Y.obj i).topDim ∧
          (∀ a : Sm D i, a.1.1 = (Y.obj i).topDim → a = a₀) ∧
          ∀ y : Y.cell i, ∃ z : Y.cell (φ.toFun a₀.1.1), HEq z y ∧
            a₀.1.2 ((φ.cellMap a₀.1.1).symm z) = y := by
        subst hni
        refine ⟨⟨⟨n, ⇑(φ.cellMap n)⟩, D.mark n⟩, hn.symm,
          fun a ha => mark_unique D n a (ha.trans hn), fun y => ⟨y, HEq.rfl, ?_⟩⟩
        exact (φ.cellMap n).apply_symm_apply y
      obtain ⟨a₀, ha0, huniq, hpt⟩ := ha
      let t₀ : Fac (ψ.toFun (Sum.inr i)) :=
        ⟨ψ.stratMap (Sum.inr i) (PSt.cap a₀), hFac _ ha0⟩
      have ht₀ : t₀ ≠ b ∧ t₀ ∉ Set.range side := by
        refine ⟨fun h => ?_, fun ⟨s, hs⟩ => ?_⟩
        · exact PSt.noConfusion ((ψ.stratMap (Sum.inr i)).injective (Subtype.ext_iff.1 h))
        · exact PSt.noConfusion ((ψ.stratMap (Sum.inr i)).injective (Subtype.ext_iff.1 hs))
      have hall : ∀ t : Fac (ψ.toFun (Sum.inr i)), t ≠ b ∧ t ∉ Set.range side →
          t.1 = ψ.stratMap (Sum.inr i) (PSt.cap a₀) := by
        intro t ht
        obtain ⟨a, haa, hta⟩ := hclass t ht
        rw [hta, huniq a haa]
      refine ⟨⟨t₀, ht₀, fun t ht => Subtype.ext (hall t ht)⟩, fun t ht => ?_⟩
      rw [hall t ht]
      obtain ⟨h, -⟩ := bdry D ψ hψ i (PSt.cap a₀)
      have h' : Y.child (ψ.toFun (Sum.inr i)) (ψ.stratMap (Sum.inr i) (PSt.cap a₀)) =
          φ.toFun a₀.1.1 := h.trans (psi_inl D ψ hid _)
      have h'' : φ.toFun a₀.1.1 = i := (congrArg φ.toFun (ha0.trans hn)).trans hni
      refine ⟨h'.trans h'', fun x => ?_⟩
      obtain ⟨z, hz, hza⟩ := hpt (cast (congrArg Y.cell (h'.trans h'')) x)
      refine (bdry_symm D ψ hψ i (PSt.cap a₀) x z
        ((psi_cell D ψ hid _ _).trans (hz.trans (cast_heq _ _)))).trans ?_
      exact Prod.ext hza rfl
    obtain ⟨n, hni⟩ := hi
    exact key n hni
  exact ⟨htd, b, side, hb, hbot, hsides, hcap1, hcap2⟩

end ImplicitAtlas.Full.EQ.MFTriPrism

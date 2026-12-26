import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Thick

/-!
# Restriction of thickened cochains to a closed subspace

The restriction `ρ` factors as `tMap (capR G)` (restriction of coefficients to the closed
subspace) followed by `tr` (passage to thickenings of the subspace).  The second map is
surjective, surjective on cocycles and injective on homology: thickenings of the ambient space
are cofinal, and two maps of labels induce homotopic restrictions.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.DR.CompactDual.RelativeDuality

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Refinements -/

section Partitions
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem shrunk_cover (N : X → Set X) (hN : ∀ x, IsOpen (N x)) (hx : ∀ x, x ∈ N x) :
    ∃ (κ : Type) (_ : Finite κ) (pt : κ → X) (Q : κ → Set X),
      (∀ i, closure (Q i) ⊆ N (pt i)) ∧ ∀ y, ∃ i, y ∈ Q i := by
  have h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ N x := by
    intro x
    obtain ⟨V, hV, hxV, hVN⟩ := normal_exists_closure_subset (isClosed_singleton (x := x))
      (hN x) (Set.singleton_subset_iff.mpr (hx x))
    exact ⟨V, hV, Set.singleton_subset_iff.mp hxV, hVN⟩
  choose V hV hxV hVN using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hxV y⟩)
  refine ⟨t, inferInstance, Subtype.val, fun i => V i.1, fun i => hVN _, fun y => ?_⟩
  obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  exact ⟨⟨i, hi⟩, hy⟩

/-- The partition into the intersections of the pieces of `P` with the fibres of `m`. -/
def joinPieces (P : Pieces X) {κ : Type} [Finite κ] (m : X → κ) : Pieces X where
  parts := (Set.finite_range fun v : PieceLabel P × κ =>
    {x : X | PieceLabel.of P x = v.1 ∧ m x = v.2}).toFinset
  pairwiseDisjoint := by
    intro E hE F hF hne
    obtain ⟨v, rfl⟩ := (Set.Finite.mem_toFinset _).mp hE
    obtain ⟨w, rfl⟩ := (Set.Finite.mem_toFinset _).mp hF
    refine Set.disjoint_left.mpr fun x hx hy => hne ?_
    have e : v = w := Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2)
    rw [e]
  covers x := ⟨_, (Set.Finite.mem_toFinset _).mpr ⟨(PieceLabel.of P x, m x), rfl⟩, rfl, rfl⟩

theorem joinPieces_same (P : Pieces X) {κ : Type} [Finite κ] (m : X → κ)
    (v : PieceLabel (joinPieces P m)) {x y : X} (hx : x ∈ v.vertex.val) (hy : y ∈ v.vertex.val) :
    PieceLabel.of P x = PieceLabel.of P y ∧ m x = m y := by
  obtain ⟨w, hw⟩ := (Set.Finite.mem_toFinset _).mp v.vertex.2
  rw [← hw] at hx hy
  exact ⟨hx.1.trans hy.1.symm, hx.2.trans hy.2.symm⟩

theorem le_joinPieces (P : Pieces X) {κ : Type} [Finite κ] (m : X → κ) : P ≤ joinPieces P m := by
  intro E hE
  obtain ⟨v, rfl⟩ := (Set.Finite.mem_toFinset _).mp hE
  exact ⟨v.1.vertex.val, v.1.vertex.2, fun x hx => hx.1 ▸ PieceLabel.mem_of P x⟩

theorem refine_thick (a0 : SA.Thickening X) {κ : Type} [Finite κ] (m : X → κ)
    (W : PieceLabel (joinPieces a0.base m) → Set X) (hW : ∀ v, IsOpen (W v))
    (h : ∀ v : PieceLabel (joinPieces a0.base m), closure v.vertex.val ⊆ W v) :
    ∃ b : SA.Thickening X, a0 ≤ b ∧ ∃ e : b.base = joinPieces a0.base m,
      ∀ v : PieceLabel b.base, closure (b.U v : Set X) ⊆ W (e ▸ v) := by
  have hU : ∀ v : PieceLabel (joinPieces a0.base m), ∃ V : Set X, IsOpen V ∧
      closure v.vertex.val ⊆ V ∧ closure V ⊆
        W v ∩ a0.U (PieceLabel.coarse (le_joinPieces a0.base m) v) := by
    intro v
    refine normal_exists_closure_subset isClosed_closure ((hW v).inter (a0.U _).isOpen)
      (Set.subset_inter (h v) ?_)
    exact (closure_mono (PieceLabel.subset_coarse _ v)).trans (a0.sub _)
  choose V hV hvV hVW using hU
  refine ⟨⟨joinPieces a0.base m, fun v => ⟨V v, hV v⟩, hvV⟩,
    ⟨le_joinPieces a0.base m, fun v => ?_⟩, rfl, fun v => ?_⟩
  · intro x hx
    exact ((hVW v) (subset_closure hx)).2
  · exact (hVW v).trans Set.inter_subset_left

end Partitions

/-! ## The closed subspace -/

section Cap
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {B : Set X} (hB : IsClosed B)

def capK (K : KSet X) : KSet X := ⟨K.1 ∩ B, K.2.inter_right hB⟩

/-- Coefficients restricted to `B`. -/
def capC (G : HA.KComplex R X) : HA.KComplex R X where
  obj K := G.obj (capK hB K)
  res K L h := G.res (capK hB K) (capK hB L) (Set.inter_subset_inter_left B h)
  res_id K := G.res_id (capK hB K)
  res_comp K L M h g := G.res_comp _ _ _ _ _

def capR (G : HA.KComplex R X) : HA.KArrow G (capC hB G) where
  app K := G.res K (capK hB K) Set.inter_subset_left
  naturality K L h := by
    change G.res K L h ≫ G.res L (capK hB L) _ =
      G.res K (capK hB K) _ ≫ G.res (capK hB K) (capK hB L) _
    rw [G.res_comp, G.res_comp]

end Cap

section Pair
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule R X} (p : DR.ClosedPair F) [CompactSpace ↥p.Y]

theorem sub_mono {I : Type} (φ : Finset I → KSet ↥p.Y)
    (hφ : ∀ S T : Finset I, S ⊆ T → (φ T).1 ⊆ (φ S).1) (S T : Finset I) (h : S ⊆ T) :
    (DR.subspaceMap p.Y (φ T)).1 ⊆ (DR.subspaceMap p.Y (φ S)).1 :=
  Set.image_mono (hφ S T h)

theorem cap_mono {I : Type} (φ : Finset I → KSet X)
    (hφ : ∀ S T : Finset I, S ⊆ T → (φ T).1 ⊆ (φ S).1) (S T : Finset I) (h : S ⊆ T) :
    (capK p.closed (φ T)).1 ⊆ (capK p.closed (φ S)).1 :=
  Set.inter_subset_inter_left _ (hφ S T h)

/-- The faces of a thickening of `X`, cut down to the subspace. -/
abbrev capFace (a : SA.Thickening X) : Finset (PieceLabel a.base) → KSet X :=
  fun S => capK p.closed (thickFace a S)

theorem capFace_mono (a : SA.Thickening X) (S T : Finset (PieceLabel a.base)) (h : S ⊆ T) :
    (capFace p a T).1 ⊆ (capFace p a S).1 := cap_mono p (thickFace a) (thickFace_mono a) S T h

/-- The faces of a thickening of the subspace, as compact subsets of `X`. -/
abbrev subFace (c : SA.Thickening ↥p.Y) : Finset (PieceLabel c.base) → KSet X :=
  fun S => DR.subspaceMap p.Y (thickFace c S)

theorem subFace_mono (c : SA.Thickening ↥p.Y) (S T : Finset (PieceLabel c.base)) (h : S ⊆ T) :
    (subFace p c T).1 ⊆ (subFace p c S).1 := sub_mono p (thickFace c) (thickFace_mono c) S T h

theorem tr_face (a : SA.Thickening X) (S : Finset (PieceLabel (thickRestr p a).base)) :
    (subFace p (thickRestr p a) S).1 ⊆ (capFace p a (S.image (labelRestr p a.base))).1 := by
  refine Set.subset_inter (thickRestr_face p a S) ?_
  rintro _ ⟨y, _, rfl⟩
  exact y.2

theorem cap_cap (a : SA.Thickening X) (S T : Finset (PieceLabel a.base)) :
    (capFace p a S).1 ∩ (capFace p a T).1 ⊆ (capFace p a (S ∪ T)).1 := by
  rintro x ⟨⟨hS, hB⟩, ⟨hT, _⟩⟩
  refine ⟨(mem_thickFace a _ x).mpr fun v hv => ?_, hB⟩
  rcases Finset.mem_union.mp hv with h | h
  · exact (mem_thickFace a _ x).mp hS v h
  · exact (mem_thickFace a _ x).mp hT v h

abbrev G0 : HA.KComplex R X := RigidCech.singleK F

abbrev G1 : HA.KComplex R ↥p.Y := RigidCech.singleK p.source

def trAt (a : SA.Thickening X) :
    thickCech (capC p.closed (G0 (F := F))) a ⟶ thickCech (G1 p) (thickRestr p a) :=
  pb (G0 (F := F)) (subFace p (thickRestr p a)) (subFace_mono p _) (capFace p a) (capFace_mono p a)
    (labelRestr p a.base) (tr_face p a)

theorem step_tr {a b : SA.Thickening X} (h : a ≤ b) :
    thickStep (capC p.closed (G0 (F := F))) h ≫ trAt p b =
      trAt p a ≫ thickStep (G1 p) (thickRestr_mono p h) := by
  have e := labelRestr_coarse p h.choose (thickRestr_mono p h).choose
  have hk : ∀ S : Finset (PieceLabel (thickRestr p b).base),
      (subFace p (thickRestr p b) S).1 ⊆
        (capFace p a (S.image (PieceLabel.coarse h.choose ∘ labelRestr p b.base))).1 := by
    intro S
    rw [← Finset.image_image]
    exact (tr_face p b S).trans (Set.inter_subset_inter_left _ (thickFace_coarse h _))
  have hk' : ∀ S : Finset (PieceLabel (thickRestr p b).base),
      (subFace p (thickRestr p b) S).1 ⊆ (capFace p a (S.image
        (labelRestr p a.base ∘ PieceLabel.coarse (thickRestr_mono p h).choose))).1 := by
    rw [← e]
    exact hk
  have l : thickStep (capC p.closed (G0 (F := F))) h ≫ trAt p b =
      pb (G0 (F := F)) (subFace p (thickRestr p b)) (subFace_mono p _) (capFace p a)
        (capFace_mono p a) (PieceLabel.coarse h.choose ∘ labelRestr p b.base) hk :=
    faceDatum_comp (G0 (F := F)) (capFace p b) (capFace_mono p b) (subFace p (thickRestr p b))
      (subFace_mono p _) (capFace p a) (capFace_mono p a) (labelRestr p b.base)
      (PieceLabel.coarse h.choose) _ rfl (tr_face p b)
      (fun S => Set.inter_subset_inter_left _ (thickFace_coarse h S)) hk
  have r : trAt p a ≫ thickStep (G1 p) (thickRestr_mono p h) =
      pb (G0 (F := F)) (subFace p (thickRestr p b)) (subFace_mono p _) (capFace p a)
        (capFace_mono p a)
        (labelRestr p a.base ∘ PieceLabel.coarse (thickRestr_mono p h).choose) hk' :=
    faceDatum_comp (G0 (F := F)) (subFace p (thickRestr p a)) (subFace_mono p _)
      (subFace p (thickRestr p b)) (subFace_mono p _) (capFace p a) (capFace_mono p a)
      (PieceLabel.coarse (thickRestr_mono p h).choose) (labelRestr p a.base) _ rfl
      (fun S => Set.image_mono (thickFace_coarse (thickRestr_mono p h) S)) (tr_face p a) hk'
  rw [l, r]
  exact pb_congr _ _ _ _ _ e hk hk'

def tr : thickColim (capC p.closed (G0 (F := F))) ⟶ thickColim (G1 p) :=
  colimit.desc (thickFunctor (capC p.closed (G0 (F := F))))
    { pt := thickColim (G1 p)
      ι :=
        { app := fun a => trAt p a ≫ thickIn (G1 p) (thickRestr p a)
          naturality := fun a b f => by
            change thickStep (capC p.closed (G0 (F := F))) (leOfHom f) ≫ trAt p b ≫
                thickIn (G1 p) (thickRestr p b) =
              (trAt p a ≫ thickIn (G1 p) (thickRestr p a)) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, step_tr, Category.assoc, thickIn_step] } }

theorem tr_in (a : SA.Thickening X) :
    thickIn (capC p.closed (G0 (F := F))) a ≫ tr p = trAt p a ≫ thickIn (G1 p) (thickRestr p a) :=
  colimit.ι_desc _ _

theorem tr_f (a : SA.Thickening X) (n : ℤ)
    (y : (thickCech (capC p.closed (G0 (F := F))) a).X n) :
    (tr p).f n ((thickIn (capC p.closed (G0 (F := F))) a).f n y) =
      (thickIn (G1 p) (thickRestr p a)).f n ((trAt p a).f n y) :=
  congrArg (fun f : thickCech (capC p.closed (G0 (F := F))) a ⟶ thickColim (G1 p) => f.f n y)
    (tr_in p a)

theorem rho_tr : DR.CompactDual.RelativeDuality.rhoThick p =
    tMap (capR p.closed (G0 (F := F))) ≫ tr p := by
  refine colimit.hom_ext fun a => ?_
  change thickIn (G0 (F := F)) a ≫ DR.CompactDual.RelativeDuality.rhoThick p =
    thickIn (G0 (F := F)) a ≫ tMap (capR p.closed (G0 (F := F))) ≫ tr p
  rw [thickIn_rho, ← Category.assoc, tMap_in, Category.assoc, tr_in, ← Category.assoc]
  congr 1
  have e := PullDatum.pullback_natural
    (alongDatum (idCoeff p) (thickFace a) (thickFace_mono a) (thickFace (thickRestr p a))
      (thickFace_mono _) (labelRestr p a.base) (thickRestr_face p a))
    (faceDatum (G0 (F := F)) (capFace p a) (capFace_mono p a) (subFace p (thickRestr p a))
      (subFace_mono p _) (labelRestr p a.base) (tr_face p a))
    (FaceSystem.Hom.id (faceSys (G1 p) (thickFace (thickRestr p a)) (thickFace_mono _)))
    (faceMap (capR p.closed (G0 (F := F))) (thickFace a) (thickFace_mono a)) (fun S => by
      change sg.map (F.res _ _ _ ≫ 𝟙 _) ≫ 𝟙 _ = sg.map (F.res _ _ _) ≫ sg.map (F.res _ _ _)
      rw [Category.comp_id, Category.comp_id, ← Functor.map_comp, F.res_comp])
  rw [FaceSystem.Hom.total_id, Category.comp_id] at e
  exact e.symm

/-- Thickenings of `X` are cofinal among those of the closed subspace. -/
theorem cofinal (a0 : SA.Thickening X) (c : SA.Thickening ↥p.Y) [Nonempty (PieceLabel c.base)] :
    ∃ (a : SA.Thickening X) (_ : a0 ≤ a) (hle : c ≤ thickRestr p a)
      (lam : PieceLabel a.base → PieceLabel c.base),
      (∀ v (y : ↥p.Y), y.val ∈ closure (a.U v : Set X) → y ∈ c.U (lam v)) ∧
      lam ∘ labelRestr p a.base = PieceLabel.coarse hle.choose := by
  classical
  have hOD : ∀ D : PieceLabel c.base, ∃ t : Set X, IsOpen t ∧
      (Subtype.val : ↥p.Y → X) ⁻¹' t = (c.U D : Set ↥p.Y) := fun D =>
    isOpen_induced_iff.mp (c.U D).isOpen
  choose OD hODo hOD using hOD
  have memOD : ∀ (D : PieceLabel c.base) (y : ↥p.Y), y.val ∈ OD D → y ∈ c.U D := fun D y h => by
    have : y ∈ (Subtype.val : ↥p.Y → X) ⁻¹' OD D := h
    rwa [hOD] at this
  have ofOD : ∀ (D : PieceLabel c.base) (y : ↥p.Y), y ∈ c.U D → y.val ∈ OD D := fun D y h => by
    have : y ∈ (Subtype.val : ↥p.Y → X) ⁻¹' OD D := by rw [hOD]; exact h
    exact this
  let N : X → Set X := fun x =>
    if h : x ∈ p.Y then OD (PieceLabel.of c.base ⟨x, h⟩) else p.Yᶜ
  have hNo : ∀ x, IsOpen (N x) := fun x => by
    dsimp only [N]
    split
    · exact hODo _
    · exact p.closed.isOpen_compl
  have hNx : ∀ x, x ∈ N x := fun x => by
    dsimp only [N]
    split
    · next h => exact ofOD _ ⟨x, h⟩ (c.sub _ (subset_closure (PieceLabel.mem_of c.base ⟨x, h⟩)))
    · next h => exact h
  obtain ⟨κ, _, pt, Q, hQ, hcov⟩ := shrunk_cover N hNo hNx
  choose i hi using hcov
  let cl : X → Option (PieceLabel c.base) := fun x =>
    if h : x ∈ p.Y then some (PieceLabel.of c.base ⟨x, h⟩) else none
  haveI : Finite (PieceLabel c.base) := inferInstance
  let m : X → κ × Option (PieceLabel c.base) := fun x => (i x, cl x)
  have pick : ∀ v : PieceLabel (joinPieces a0.base m), ∃ z, z ∈ v.vertex.val := fun v => v.nonempty
  choose z hz using pick
  have hm : ∀ (v : PieceLabel (joinPieces a0.base m)) x, x ∈ v.vertex.val → m x = m (z v) :=
    fun v x hx => (joinPieces_same a0.base m v hx (hz v)).2
  let W : PieceLabel (joinPieces a0.base m) → Set X := fun v =>
    match cl (z v) with
    | some D => OD D
    | none => N (pt (i (z v)))
  have hWo : ∀ v, IsOpen (W v) := fun v => by
    dsimp only [W]
    split
    · exact hODo _
    · exact hNo _
  have hvW : ∀ v : PieceLabel (joinPieces a0.base m), closure v.vertex.val ⊆ W v := by
    intro v
    dsimp only [W]
    split
    · next D hD =>
      have hsub : v.vertex.val ⊆ Subtype.val '' closure D.vertex.val := by
        intro x hx
        have e : cl x = some D := (congrArg Prod.snd (hm v x hx)).trans hD
        dsimp only [cl] at e
        split at e
        · next h =>
          have e' := Option.some.inj e
          exact ⟨⟨x, h⟩, subset_closure (e' ▸ PieceLabel.mem_of c.base ⟨x, h⟩), rfl⟩
        · exact absurd e (by simp)
      have hcl : IsClosed (Subtype.val '' closure D.vertex.val : Set X) :=
        p.closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
      refine (closure_minimal hsub hcl).trans ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ofOD D y (c.sub D hy)
    · next hD =>
      refine (closure_mono fun x hx => ?_).trans (hQ (i (z v)))
      have e : i x = i (z v) := congrArg Prod.fst (hm v x hx)
      exact e ▸ hi x
  obtain ⟨a, h0, ea, ha⟩ := refine_thick a0 m W hWo hvW
  obtain ⟨b, U, sub⟩ := a
  dsimp only at ea
  subst ea
  let lam : PieceLabel (joinPieces a0.base m) → PieceLabel c.base := fun v =>
    match cl (z v) with
    | some D => D
    | none => if h : pt (i (z v)) ∈ p.Y then PieceLabel.of c.base ⟨_, h⟩ else Classical.arbitrary _
  have H : ∀ v (y : ↥p.Y), y.val ∈ closure (U v : Set X) → y ∈ c.U (lam v) := by
    intro v y hy
    have hy' : y.val ∈ W v := ha v hy
    dsimp only [W, lam] at hy' ⊢
    split
    · next D hD =>
      rw [hD] at hy'
      exact memOD D y hy'
    · next hD =>
      rw [hD] at hy'
      change y.val ∈ N (pt (i (z v))) at hy'
      dsimp only [N] at hy'
      split at hy'
      · next h => rw [dif_pos h]; exact memOD _ y hy'
      · exact absurd y.2 hy'
  have h2 : ∀ (v : PieceLabel (joinPieces a0.base m)) (y : ↥p.Y), y.val ∈ v.vertex.val →
      lam v = PieceLabel.of c.base y := by
    intro v y hy
    have e : cl (z v) = some (PieceLabel.of c.base y) := by
      refine (congrArg Prod.snd (hm v y.val hy)).symm.trans ?_
      change cl y.val = _
      dsimp only [cl]
      rw [dif_pos y.2]
    dsimp only [lam]
    rw [e]
  have hbase : c.base ≤ Pieces.restrict p.Y (joinPieces a0.base m) := by
    intro E hE
    obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hE
    by_cases hne : ((Subtype.val : ↥p.Y → X) ⁻¹' E').Nonempty
    · obtain ⟨y, hy⟩ := hne
      let v : PieceLabel (joinPieces a0.base m) := ⟨⟨E', hE'⟩, ⟨y.val, hy⟩⟩
      refine ⟨(PieceLabel.of c.base y).vertex.val, (PieceLabel.of c.base y).vertex.2,
        fun y' hy' => ?_⟩
      have e : PieceLabel.of c.base y' = PieceLabel.of c.base y :=
        (h2 v y' hy').symm.trans (h2 v y hy)
      exact e ▸ PieceLabel.mem_of c.base y'
    · let w := Classical.arbitrary (PieceLabel c.base)
      exact ⟨w.vertex.val, w.vertex.2, fun y hy => absurd ⟨y, hy⟩ hne⟩
  have hlr : ∀ (w : PieceLabel (Pieces.restrict p.Y (joinPieces a0.base m))) (y : ↥p.Y),
      y ∈ w.vertex.val → lam (labelRestr p (joinPieces a0.base m) w) =
        PieceLabel.coarse hbase w := by
    intro w y hy
    rw [h2 _ y (mem_labelRestr p _ w y hy)]
    exact PieceLabel.eq_of_mem (PieceLabel.mem_of c.base y)
      (PieceLabel.subset_coarse hbase w hy)
  have hle : c ≤ thickRestr p ⟨joinPieces a0.base m, U, sub⟩ := by
    refine ⟨hbase, fun w y hy => ?_⟩
    obtain ⟨y0, hy0⟩ := w.nonempty
    have e := hlr w y0 hy0
    exact e ▸ H _ y (subset_closure hy)
  refine ⟨⟨joinPieces a0.base m, U, sub⟩, h0, hle, lam, H, funext fun w => ?_⟩
  obtain ⟨y, hy⟩ := w.nonempty
  exact hlr w y hy

theorem s_face {a : SA.Thickening X} {c : SA.Thickening ↥p.Y}
    (lam : PieceLabel a.base → PieceLabel c.base)
    (H : ∀ v (y : ↥p.Y), y.val ∈ closure (a.U v : Set X) → y ∈ c.U (lam v))
    (S : Finset (PieceLabel a.base)) :
    (capFace p a S).1 ⊆ (subFace p c (S.image lam)).1 := by
  rintro x ⟨hx, hB⟩
  refine ⟨⟨x, hB⟩, (mem_thickFace c _ _).mpr fun w hw => ?_, rfl⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact subset_closure (H v ⟨x, hB⟩ ((mem_thickFace a _ _).mp hx v hv))

theorem s_tr {a : SA.Thickening X} {c : SA.Thickening ↥p.Y} (hle : c ≤ thickRestr p a)
    (lam : PieceLabel a.base → PieceLabel c.base)
    (H : ∀ v (y : ↥p.Y), y.val ∈ closure (a.U v : Set X) → y ∈ c.U (lam v))
    (e : lam ∘ labelRestr p a.base = PieceLabel.coarse hle.choose) :
    pb (G0 (F := F)) (capFace p a) (capFace_mono p a) (subFace p c) (subFace_mono p c) lam
        (s_face p lam H) ≫ trAt p a = thickStep (G1 p) hle :=
  faceDatum_comp (G0 (F := F)) (capFace p a) (capFace_mono p a) (subFace p (thickRestr p a))
    (subFace_mono p _) (subFace p c) (subFace_mono p c) (labelRestr p a.base) lam
    (PieceLabel.coarse hle.choose) e (tr_face p a) (s_face p lam H)
    (fun S => Set.image_mono (thickFace_coarse hle S))

theorem labels_empty (h : ¬ p.Y.Nonempty) (c : SA.Thickening ↥p.Y) :
    IsEmpty (PieceLabel c.base) := ⟨fun v => by
  obtain ⟨y, _⟩ := v.nonempty
  exact h ⟨y.val, y.2⟩⟩

theorem colim_empty (h : ¬ p.Y.Nonempty) (n : ℤ) (y : (thickColim (G1 p)).X n) : y = 0 := by
  obtain ⟨c, y0, rfl⟩ := tc_rep (G1 p) n y
  have := labels_empty p h c
  have e : (show (faceSys (G1 p) (thickFace c) (thickFace_mono c)).Cochains n from y0) = 0 := by
    refine DFinsupp.ext fun q => funext fun T => ?_
    have h1 : T.val = ∅ := Finset.eq_empty_of_isEmpty _
    have h2 := T.2
    rw [h1, Finset.card_empty] at h2
    omega
  have e' : y0 = 0 := e
  rw [e', map_zero]

/-- Cochains of the subspace lift along `tr`, cocycles to cocycles. -/
theorem tr_lift (n : ℤ) (y : (thickColim (G1 p)).X n) :
    ∃ x, (tr p).f n x = y ∧ ((thickColim (G1 p)).d n (n + 1) y = 0 →
      (thickColim (capC p.closed (G0 (F := F)))).d n (n + 1) x = 0) := by
  by_cases hY : p.Y.Nonempty
  swap
  · refine ⟨0, ?_, fun _ => map_zero _⟩
    rw [map_zero, colim_empty p hY n y]
  have key : ∀ (c : SA.Thickening ↥p.Y) (y0 : (thickCech (G1 p) c).X n),
      ∃ (a : SA.Thickening X) (s : thickCech (G1 p) c ⟶
          thickCech (capC p.closed (G0 (F := F))) a),
        (tr p).f n ((thickIn (capC p.closed (G0 (F := F))) a).f n (s.f n y0)) =
          (thickIn (G1 p) c).f n y0 := by
    intro c y0
    obtain ⟨y1, hy1⟩ := hY
    have : Nonempty (PieceLabel c.base) := ⟨PieceLabel.of c.base ⟨y1, hy1⟩⟩
    obtain ⟨a, _, hle, lam, H, e⟩ := cofinal p (Classical.arbitrary _) c
    refine ⟨a, pb (G0 (F := F)) (capFace p a) (capFace_mono p a) (subFace p c) (subFace_mono p c)
      lam (s_face p lam H), ?_⟩
    rw [tr_f]
    have h := congrArg (fun f : thickCech (G1 p) c ⟶ thickCech (G1 p) (thickRestr p a) => f.f n y0)
      (s_tr p hle lam H e)
    exact (congrArg _ h).trans (tc_step (G1 p) hle n y0)
  by_cases hy : (thickColim (G1 p)).d n (n + 1) y = 0
  · obtain ⟨c, y0, rfl, h0⟩ := tc_cycle (G1 p) n y hy
    obtain ⟨a, s, h⟩ := key c y0
    refine ⟨_, h, fun _ => ?_⟩
    rw [HA.differential_map_int, HA.differential_map_int, h0, map_zero, map_zero]
  · obtain ⟨c, y0, rfl⟩ := tc_rep (G1 p) n y
    obtain ⟨a, s, h⟩ := key c y0
    exact ⟨_, h, fun h0 => absurd h0 hy⟩

/-- `tr` is injective on homology. -/
theorem tr_boundary (hF : ∀ L : KSet X, L.1 = ∅ → ∀ a : F.obj L, a = 0) (n : ℤ)
    (z : (thickColim (capC p.closed (G0 (F := F)))).X n)
    (hz : (thickColim (capC p.closed (G0 (F := F)))).d n (n + 1) z = 0)
    (h : (tr p).f n z = 0) :
    ∃ w, (thickColim (capC p.closed (G0 (F := F)))).d (n - 1) n w = z := by
  obtain ⟨a0, z0, rfl, hz0⟩ := tc_cycle _ n z hz
  by_cases hY : p.Y.Nonempty
  swap
  · have e : (show (faceSys (G0 (F := F)) (capFace p a0) (capFace_mono p a0)).Cochains n from z0)
        = 0 := by
      refine DFinsupp.ext fun q => funext fun T => sg_zero (hF _ ?_) _ _
      refine Set.eq_empty_iff_forall_not_mem.mpr fun x hx => hY ⟨x, hx.2⟩
    have e' : z0 = 0 := e
    exact ⟨0, by rw [e', map_zero, map_zero]⟩
  obtain ⟨y1, hy1⟩ := hY
  rw [tr_f] at h
  obtain ⟨c, hab, hc⟩ := tc_zero _ _ _ _ h
  have : Nonempty (PieceLabel c.base) := ⟨PieceLabel.of c.base ⟨y1, hy1⟩⟩
  obtain ⟨a, h0, hle, lam, H, e⟩ := cofinal p a0 c
  let g2 : PieceLabel a.base → PieceLabel a0.base :=
    (labelRestr p a0.base ∘ PieceLabel.coarse hab.choose) ∘ lam
  have hm : ∀ S : Finset (PieceLabel c.base),
      (subFace p c S).1 ⊆
        (capFace p a0 (S.image (labelRestr p a0.base ∘ PieceLabel.coarse hab.choose))).1 := by
    intro S
    rw [← Finset.image_image]
    exact (Set.image_mono (thickFace_coarse hab S)).trans (tr_face p a0 _)
  have h2 : ∀ S : Finset (PieceLabel a.base),
      (capFace p a S).1 ⊆ (capFace p a0 (S.image g2)).1 := by
    intro S
    dsimp only [g2]
    rw [← Finset.image_image]
    exact (s_face p lam H S).trans (hm _)
  have c1 : trAt p a0 ≫ thickStep (G1 p) hab =
      pb (G0 (F := F)) (subFace p c) (subFace_mono p c) (capFace p a0) (capFace_mono p a0)
        (labelRestr p a0.base ∘ PieceLabel.coarse hab.choose) hm :=
    faceDatum_comp (G0 (F := F)) (subFace p (thickRestr p a0)) (subFace_mono p _)
      (subFace p c) (subFace_mono p c) (capFace p a0) (capFace_mono p a0)
      (PieceLabel.coarse hab.choose) (labelRestr p a0.base) _ rfl
      (fun S => Set.image_mono (thickFace_coarse hab S)) (tr_face p a0) hm
  have c2 : (trAt p a0 ≫ thickStep (G1 p) hab) ≫
        pb (G0 (F := F)) (capFace p a) (capFace_mono p a) (subFace p c) (subFace_mono p c) lam
          (s_face p lam H) =
      pb (G0 (F := F)) (capFace p a) (capFace_mono p a) (capFace p a0) (capFace_mono p a0) g2 h2 := by
    rw [c1]
    exact faceDatum_comp (G0 (F := F)) (subFace p c) (subFace_mono p c) (capFace p a)
      (capFace_mono p a) (capFace p a0) (capFace_mono p a0) lam
      (labelRestr p a0.base ∘ PieceLabel.coarse hab.choose) g2 rfl (s_face p lam H) hm h2
  obtain ⟨w, hw⟩ := join_homotopy (G0 (F := F)) (capFace p a0) (capFace_mono p a0)
    (capFace p a) (capFace_mono p a) (cap_cap p a0) (PieceLabel.coarse h0.choose) g2
    (fun S => Set.inter_subset_inter_left _ (thickFace_coarse h0 S)) h2 n z0 hz0
  have z2 : (pb (G0 (F := F)) (capFace p a) (capFace_mono p a) (capFace p a0) (capFace_mono p a0)
      g2 h2).f n z0 = 0 := by
    have q := congrArg (fun f : thickCech (capC p.closed (G0 (F := F))) a0 ⟶
      thickCech (capC p.closed (G0 (F := F))) a => f.f n z0) c2
    refine q.symm.trans ?_
    change (pb (G0 (F := F)) (capFace p a) (capFace_mono p a) (subFace p c) (subFace_mono p c) lam
      (s_face p lam H)).f n ((thickStep (G1 p) hab).f n ((trAt p a0).f n z0)) = 0
    rw [hc, map_zero]
  rw [z2, sub_zero] at hw
  refine ⟨(thickIn (capC p.closed (G0 (F := F))) a).f (n - 1) w, ?_⟩
  rw [HA.differential_map_int, ← tc_step (capC p.closed (G0 (F := F))) h0 n z0]
  exact congrArg _ hw

/-- Restriction of coefficients is surjective once sections extend from the subspace. -/
theorem capR_surjective
    (ext : ∀ (Λ : Type) [Finite Λ] (K : Λ → KSet X) (c : ∀ l, F.obj (capK p.closed (K l))),
      ∃ N : X → Set X, (∀ y, IsOpen (N y)) ∧ (∀ y, y ∈ N y) ∧
        ∀ (L : KSet X) (y : X), L.1 ⊆ N y → ∀ l (hL : L.1 ⊆ (K l).1),
          ∃ a : F.obj L, F.res L (capK p.closed L) Set.inter_subset_left a =
            F.res (capK p.closed (K l)) (capK p.closed L)
              (Set.inter_subset_inter_left p.Y hL) (c l))
    (n : ℤ) (w : (thickColim (capC p.closed (G0 (F := F)))).X n) :
    ∃ u, (tMap (capR p.closed (G0 (F := F)))).f n u = w := by
  classical
  obtain ⟨a0, w0, rfl⟩ := tc_rep _ n w
  let Λ := Σ q : ℕ, {S : Finset (PieceLabel a0.base) // S.card = q + 1}
  have : Finite Λ := Finite.of_injective (fun l : Λ => l.2.val) (by
    rintro ⟨q, S, hS⟩ ⟨q', S', hS'⟩ e
    dsimp only at e
    subst e
    obtain rfl : q = q' := by omega
    rfl)
  let z : ∀ l : Λ, ((G0 (F := F)).obj (capFace p a0 l.2.val)).X (n - (l.1 : ℤ)) := fun l =>
    (show (faceSys (G0 (F := F)) (capFace p a0) (capFace_mono p a0)).Cochains n from w0) l.1 l.2
  let c : ∀ l : Λ, F.obj (capK p.closed (thickFace a0 l.2.val)) := fun l =>
    if h : n - (l.1 : ℤ) = 0 then
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (F.obj (capK p.closed (thickFace a0 l.2.val))) _ h).hom (z l)
    else 0
  obtain ⟨N, hNo, hNx, hext⟩ := ext Λ (fun l => thickFace a0 l.2.val) c
  obtain ⟨κ, _, pt, Q, hQ, hcov⟩ := shrunk_cover N hNo hNx
  choose i hi using hcov
  have pick : ∀ v : PieceLabel (joinPieces a0.base i), ∃ x, x ∈ v.vertex.val := fun v => v.nonempty
  choose pz hpz using pick
  obtain ⟨b, h0, eb, hb⟩ := refine_thick a0 i (fun v => N (pt (i (pz v)))) (fun v => hNo _)
    (fun v => by
      refine (closure_mono fun x hx => ?_).trans (hQ (i (pz v)))
      have e : i x = i (pz v) := (joinPieces_same a0.base i v hx (hpz v)).2
      exact e ▸ hi x)
  have hmem := faceT_mem (thickFace b) (thickFace_mono b) (capR p.closed (G0 (F := F))) n
    ((thickStep (capC p.closed (G0 (F := F))) h0).f n w0) (fun q T => ?_)
  · obtain ⟨u0, hu0⟩ := hmem
    refine ⟨(thickIn (G0 (F := F)) b).f n u0, ?_⟩
    rw [tMap_f, ← tc_step (capC p.closed (G0 (F := F))) h0 n w0]
    exact congrArg _ hu0
  · let D := faceDatum (capC p.closed (G0 (F := F))) (thickFace a0) (thickFace_mono a0)
      (thickFace b) (thickFace_mono b) (PieceLabel.coarse h0.choose) (thickFace_coarse h0)
    have hcol : (show (faceSys (capC p.closed (G0 (F := F))) (thickFace b)
          (thickFace_mono b)).Cochains n from
          (thickStep (capC p.closed (G0 (F := F))) h0).f n w0) q T =
        D.column q (n - (q : ℤ))
          ((show (faceSys (capC p.closed (G0 (F := F))) (thickFace a0)
            (thickFace_mono a0)).Cochains n from w0) q) T :=
      congrFun (pullbackMap_apply D n _ q) T
    rw [hcol, PullDatum.column_apply]
    split
    swap
    · exact ⟨0, map_zero _⟩
    next e =>
    have key : ∃ a : ((G0 (F := F)).obj (thickFace b T.val)).X (n - (q : ℤ)),
        ((capR p.closed (G0 (F := F))).app (thickFace b T.val)).f (n - (q : ℤ)) a =
          (D.app T.val).f (n - (q : ℤ))
            (z ⟨q, ⟨T.val.image (PieceLabel.coarse h0.choose), e⟩⟩) := by
      set l : Λ := ⟨q, ⟨T.val.image (PieceLabel.coarse h0.choose), e⟩⟩ with hl
      rcases sg_rep (F.obj (capK p.closed (thickFace a0 l.2.val))) (n - (q : ℤ)) (z l) with
        h | ⟨h, x, hx⟩
      · exact ⟨0, by rw [h, map_zero, map_zero]⟩
      have hT : T.val.Nonempty := Finset.card_pos.mp (by rw [T.2]; omega)
      obtain ⟨v, hv⟩ := hT
      have hLN : (thickFace b T.val).1 ⊆ N (pt (i (pz (eb ▸ v)))) := fun x hx =>
        hb v ((mem_thickFace b _ x).mp hx v hv)
      have hLK : (thickFace b T.val).1 ⊆ (thickFace a0 l.2.val).1 := thickFace_coarse h0 T.val
      obtain ⟨a, ha⟩ := hext (thickFace b T.val) _ hLN l hLK
      have hc : c l = x := by
        have h' : n - (l.1 : ℤ) = 0 := h
        dsimp only [c]
        rw [dif_pos h', hx]
        exact sg_hom_inv _ _ h x
      refine ⟨(HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (F.obj (thickFace b T.val)) _ h).inv a, ?_⟩
      rw [hx]
      change (sg.map (F.res (thickFace b T.val) (capK p.closed (thickFace b T.val)) _)).f _ _ =
        (sg.map (F.res (capK p.closed (thickFace a0 l.2.val))
          (capK p.closed (thickFace b T.val)) _)).f _ _
      rw [sg_map_inv, sg_map_inv, ha, hc]
    obtain ⟨a, ha⟩ := key
    refine ⟨pullSign (PieceLabel.coarse h0.choose) T.val • a, ?_⟩
    refine (map_zsmul _ _ _).trans ?_
    rw [ha]
    rfl

end Pair

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

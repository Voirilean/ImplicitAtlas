import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFTriPrism.Main
import ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.Main
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ExternalNatural
import Batteries.Tactic.OpenPrivate

/-!
# The chain level retraction onto the standard simplices (Pardon §8.7, Lemma 8.7.7)

For a saturated MF-set `Y` with a valid map `φ` from the standard simplices, the prisms
`r i ≅ i × [0,1]` of `MFTriPrism.proved` give the homotopy `H n [p] = (-1)^n [r p]`, and
`R = id + ∂H + H∂` is the signed sum of the top faces of the prisms.  These faces lie in the image
of `φ`, and on that image there is exactly one of them.
-/

open Set
open scoped TensorProduct
set_option maxHeartbeats 4000000

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFTriRetract

open Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFCylHomotopy

open private faceOr_cyl_side faceOr_cyl_end plId castOrMod evalSimplex0 simplex0Chart
  topDim_prod_simplex1 from ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.Main

/-! ### The time coordinate on the standard 1-simplex -/

def sig (t : unitInterval) : (simplexCells 1).space :=
  ⟨![1 - (t : ℝ), (t : ℝ)], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simpa using sub_nonneg.2 t.2.2
      · simpa using t.2.1
    · simp [Fin.sum_univ_two]⟩

theorem tMap_sig (t : unitInterval) : tMap (sig t) = t := Subtype.ext rfl

theorem sig_tMap (y : (simplexCells 1).space) : sig (tMap y) = y := by
  apply Subtype.ext
  funext i
  fin_cases i
  · show 1 - y.1 1 = y.1 0
    have h := y.2.2
    rw [Fin.sum_univ_two] at h
    linarith
  · rfl

theorem sig_zero : sig 0 = endPt face1_1 := by
  rw [endPt_face1_1]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [sig, v0]

theorem sig_one : sig 1 = endPt face1_0 := by
  rw [endPt_face1_0]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [sig, v1]

/-! ### The comparison of `i × [0,1]` with `i × Δ¹` -/

theorem isPLMap_affine_of_cover {α : Type*} {a b : ℕ} {f : α → Euc a} {g : α → Euc b}
    (h : ∃ T : Finset (Finset (Euc a)), range f ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc a)))
    (L : Euc a →ᵃ[ℝ] Euc b) (hL : ∀ x, g x = L (f x)) : IsPLMap f g := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT, fun σ _ => ⟨L, fun x _ => hL x⟩⟩

def prismLin (a : ℕ) : Euc (a + 1) →ₗ[ℝ] Euc (a + 2) where
  toFun w := Fin.append (Fin.tail w) ![-w 0, w 0]
  map_add' x y := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [Fin.append_left, Fin.tail]
    · fin_cases j <;> simp [Fin.append_right, add_comm]
  map_smul' c x := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [Fin.append_left, Fin.tail]
    · fin_cases j <;> simp [Fin.append_right]

def prismLin' (a : ℕ) : Euc (a + 2) →ₗ[ℝ] Euc (a + 1) where
  toFun v := Fin.cons (v (Fin.natAdd a 1)) (fun j => v (Fin.castAdd 2 j))
  map_add' x y := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  map_smul' c x := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp

def prismChart (M : PLCellsData)
    (hcov : ∃ T : Finset (Finset (Euc (M.amb + 1))),
      range (fun z : M.space × unitInterval => (Fin.cons (z.2.val : ℝ) (M.emb z.1) : Euc (M.amb + 1)))
        ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc (M.amb + 1))))
    (hcov' : ∃ T : Finset (Finset (Euc (M.amb + 2))),
      range (fun w : M.space × (simplexCells 1).space =>
          (Fin.append (M.emb w.1) w.2.1 : Euc (M.amb + 2)))
        ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc (M.amb + 2)))) :
    PLEquiv (fun z : M.space × unitInterval =>
        (Fin.cons (z.2.val : ℝ) (M.emb z.1) : Euc (M.amb + 1)))
      (M.prod (simplexCells 1)).emb where
  toEquiv :=
    { toFun := fun z => (z.1, sig z.2)
      invFun := fun w => (w.1, tMap w.2)
      left_inv := fun z => Prod.ext rfl (tMap_sig z.2)
      right_inv := fun w => Prod.ext rfl (sig_tMap w.2) }
  pl := by
    refine isPLMap_affine_of_cover hcov
      ((prismLin M.amb).toAffineMap + AffineMap.const ℝ _ (Fin.append (0 : Euc M.amb) ![1, 0]))
      (fun z => ?_)
    show Fin.append (M.emb z.1) ![1 - (z.2 : ℝ), (z.2 : ℝ)] =
      Fin.append (Fin.tail (Fin.cons (z.2 : ℝ) (M.emb z.1) : Euc (M.amb + 1)))
        ![-(Fin.cons (z.2 : ℝ) (M.emb z.1) : Euc (M.amb + 1)) 0,
          (Fin.cons (z.2 : ℝ) (M.emb z.1) : Euc (M.amb + 1)) 0]
        + Fin.append (0 : Euc M.amb) ![1, 0]
    rw [Fin.tail_cons, Fin.cons_zero]
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [Fin.append_left]
    · fin_cases j <;> simp [Fin.append_right, sub_eq_neg_add]
  pl_symm := by
    refine isPLMap_affine_of_cover hcov' (prismLin' M.amb).toAffineMap (fun w => ?_)
    show (Fin.cons (w.2.1 1) (M.emb w.1) : Euc (M.amb + 1)) =
      Fin.cons ((Fin.append (M.emb w.1) w.2.1 : Euc (M.amb + 2)) (Fin.natAdd M.amb 1))
        (fun j => (Fin.append (M.emb w.1) w.2.1 : Euc (M.amb + 2)) (Fin.castAdd 2 j))
    simp only [Fin.append_left, Fin.append_right]

/-! ### General facts about orientations and generators -/

theorem cast_cast_self {α β : Type} (h : α = β) (h' : β = α) (x : α) : cast h' (cast h x) = x := by
  subst h
  rfl

theorem PLEquiv_ext {X Y : Type*} {a b : ℕ} {e : X → Euc a} {e' : Y → Euc b}
    (E F : PLEquiv e e') (h : E.toEquiv = F.toEquiv) : E = F := by
  cases E
  cases F
  cases h
  rfl

theorem orLift_transport_refl {M : PLCellsData} (E : PLEquiv M.emb M.emb)
    (h : E.toEquiv = Equiv.refl _) (hM : Function.Injective M.emb) (δ : OrMod M.carrier) :
    orLift (transport E hM hM) (transport_neg _ _ _) δ = δ := by
  have : orLift (transport E hM hM) (transport_neg _ _ _) = LinearMap.id := by
    refine orMod_hom_ext _ _ fun o => ?_
    rw [orLift_gen, transport_self E h, LinearMap.id_apply]
  rw [this, LinearMap.id_apply]

/-- A face orientation formula is carried along a PL isomorphism of members. -/
theorem faceOr_transport_form {J K : Type} (U : MFSet J) (V : MFSet K) (u : J)
    (s : U.toFaceIndex.face u) (v : K) (s' : V.toFaceIndex.face v)
    (E : PLEquiv (U.toFaceIndex.obj u).emb (V.toFaceIndex.obj v).emb)
    (hdim : (U.toFaceIndex.obj (U.toFaceIndex.child u s)).topDim + 1 =
      (U.toFaceIndex.obj u).topDim)
    (hdim' : (V.toFaceIndex.obj (V.toFaceIndex.child v s')).topDim + 1 =
      (V.toFaceIndex.obj v).topDim)
    {M : PLCellsData} (hM : Function.Injective M.emb)
    (E_U : PLEquiv M.emb (U.toFaceIndex.obj (U.toFaceIndex.child u s)).emb)
    (E_V : PLEquiv M.emb (V.toFaceIndex.obj (V.toFaceIndex.child v s')).emb)
    (hcomm : ∀ x : M.space, E.toEquiv (U.toFaceIndex.incl u s (E_U.toEquiv x)) =
      V.toFaceIndex.incl v s' (E_V.toEquiv x))
    (ω : MFOr U.toFaceIndex u) (c : ℤ) (δ : OrMod M.carrier)
    (h : faceOr U.toFaceIndex u s ω =
      c • orLift (transport E_U hM (obj_emb_injective U _)) (transport_neg _ _ _) δ) :
    faceOr V.toFaceIndex v s'
        (orLift (transport E (obj_emb_injective U u) (obj_emb_injective V v))
          (transport_neg _ _ _) ω) =
      c • orLift (transport E_V hM (obj_emb_injective V _)) (transport_neg _ _ _) δ := by
  have hFWP : FaceOrientationWellPosed := MFWellPosed.proved.1
  let E₀ := plTrans (plSymm E_U) E_V
  have hcomm' : ∀ y, E.toEquiv (U.toFaceIndex.incl u s y) =
      V.toFaceIndex.incl v s' (E₀.toEquiv y) := by
    intro y
    have := hcomm (E_U.toEquiv.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hsq : (faceOr V.toFaceIndex v s').comp
        (orLift (transport E (obj_emb_injective U u) (obj_emb_injective V v))
          (transport_neg _ _ _)) =
      (orLift (transport E₀ (obj_emb_injective U _) (obj_emb_injective V _))
        (transport_neg _ _ _)).comp (faceOr U.toFaceIndex u s) := by
    refine orMod_hom_ext _ _ fun o => ?_
    obtain ⟨o', ho'⟩ := (hFWP U u s hdim o).exists
    have h2 := isFaceOrientation_transport E (obj_emb_injective U u) (obj_emb_injective V v) E₀
      (obj_emb_injective U _) (obj_emb_injective V _) (U.toFaceIndex.incl u s)
      (V.toFaceIndex.incl v s') hcomm' o o' ho'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, orLift_gen,
      faceOr_gen hFWP U u s hdim o o' ho', orLift_gen]
    exact faceOr_gen hFWP V v s' hdim' _ _ h2
  have h3 := LinearMap.congr_fun hsq ω
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h3
  rw [h3, h, map_zsmul]
  congr 1
  have htr := LinearMap.congr_fun (orLift_transport_trans E_U E₀ hM (obj_emb_injective U _)
    (obj_emb_injective V _)) δ
  rw [LinearMap.comp_apply] at htr
  rw [← htr]
  have hE : plTrans E_U E₀ = E_V := by
    refine PLEquiv_ext _ _ (Equiv.ext fun x => ?_)
    show E_V.toEquiv (E_U.toEquiv.symm (E_U.toEquiv x)) = E_V.toEquiv x
    rw [Equiv.symm_apply_apply]
  simp only [hE]

theorem lof_transport_plOfEq {J : Type} (Y : MFSet J) {X : Type} [TopologicalSpace X] {n : ℕ}
    {j j' : J} (h : j' = j) {M : PLCellsData} (hM : Function.Injective M.emb)
    (E : PLEquiv M.emb (Y.toFaceIndex.obj j).emb)
    (f : C(Y.toFaceIndex.cell j', X)) (g : C(Y.toFaceIndex.cell j, X))
    (hfg : ∀ x, f x = g (cast (congrArg Y.toFaceIndex.cell h) x))
    (hf : (Y.toFaceIndex.obj j').topDim = n) (hg : (Y.toFaceIndex.obj j).topDim = n)
    (δ : OrMod M.carrier) :
    DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1) ⟨⟨j', f⟩, hf⟩
        (orLift (transport (plOfEq Y.toFaceIndex E h) hM (obj_emb_injective Y j'))
          (transport_neg _ _ _) δ) =
      DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1) ⟨⟨j, g⟩, hg⟩
        (orLift (transport E hM (obj_emb_injective Y j)) (transport_neg _ _ _) δ) := by
  subst h
  have : f = g := ContinuousMap.ext hfg
  subst this
  rfl

theorem lof_fun_congr {J : Type} (Z : FaceIndex J) {X : Type} [TopologicalSpace X] {n : ℕ} (j : J)
    (f g : C(Z.cell j, X)) (hfg : ∀ x, f x = g x) (hf : (Z.obj j).topDim = n) (ω : MFOr Z j) :
    DirectSum.lof ℤ (MFGen Z X n) (fun q => MFOr Z q.1.1) ⟨⟨j, f⟩, hf⟩ ω =
      DirectSum.lof ℤ (MFGen Z X n) (fun q => MFOr Z q.1.1) ⟨⟨j, g⟩, hf⟩ ω := by
  have : f = g := ContinuousMap.ext hfg
  subst this
  rfl

theorem sum_subtype_of_zero {α β : Type*} [Fintype α] [AddCommMonoid β] (P : α → Prop)
    [Fintype {a // P a}] (f : α → β) (h : ∀ a, ¬ P a → f a = 0) :
    ∑ a, f a = ∑ t : {a // P a}, f t.val := by
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := P) (f := f)
    (fun a _ ha => by_contra fun hP => ha (h a hP))]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp) f

theorem sum_split {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [AddCommMonoid γ]
    (b : α) (side : β ↪ α) (hb : b ∉ Set.range side) (f : α → γ) :
    ∑ t, f t = f b + ∑ s, f (side s) +
      ∑ t ∈ Finset.univ.filter (fun t => t ≠ b ∧ t ∉ Set.range side), f t := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t => t ≠ b ∧ t ∉ Set.range side) f, add_comm]
  congr 1
  have h : Finset.univ.filter (fun t => ¬(t ≠ b ∧ t ∉ Set.range side)) =
      insert b (Finset.univ.map side) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    constructor
    · intro h
      by_cases hbt : t = b
      · exact Or.inl hbt
      · right
        by_contra hc
        exact h ⟨hbt, fun ⟨s, hs⟩ => hc ⟨s, hs⟩⟩
    · rintro (rfl | ⟨s, rfl⟩) h
      · exact h.1 rfl
      · exact h.2 ⟨s, rfl⟩
  rw [h, Finset.sum_insert, Finset.sum_map]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  rintro ⟨s, hs⟩
  exact hb ⟨s, hs⟩

/-! ### The vertical differential on generators -/

local instance faceFintype {J : Type} (Y : MFSet J) (i : J) : Fintype (Y.toFaceIndex.face i) :=
  letI : Finite (Y.toFaceIndex.face i) := (Y.valid.1 i).2.1
  Fintype.ofFinite _

def bd {J : Type} (Y : MFSet J) {X : Type} [TopologicalSpace X] (n : ℕ)
    (q : MFGen Y.toFaceIndex X (n+1)) (ω : MFOr Y.toFaceIndex q.1.1)
    (s : Y.toFaceIndex.face q.1.1) : mfChain Y.toFaceIndex X n :=
  if h : (Y.toFaceIndex.obj (Y.toFaceIndex.child q.1.1 s)).topDim = n then
    DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1)
      ⟨⟨Y.toFaceIndex.child q.1.1 s, ⟨restrictCell Y.toFaceIndex q.1.1 s ⇑q.1.2,
        q.1.2.continuous.comp (incl_continuous Y q.1.1 s)⟩⟩, h⟩
      (faceOr Y.toFaceIndex q.1.1 s ω)
  else 0

theorem mfDiff_lof {J : Type} (Y : MFSet J) {X : Type} [TopologicalSpace X] (n : ℕ)
    (q : MFGen Y.toFaceIndex X (n+1)) (ω : MFOr Y.toFaceIndex q.1.1) :
    mfDiff Y.toFaceIndex X n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (n+1))
        (fun q => MFOr Y.toFaceIndex q.1.1) q ω) = ∑ s, bd Y n q ω s := by
  simp only [mfDiff, DirectSum.toModule_lof, mfDiffGen]
  rw [finsum_eq_sum_of_fintype, LinearMap.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcont : Continuous (restrictCell Y.toFaceIndex q.1.1 s ⇑q.1.2) :=
    q.1.2.continuous.comp (incl_continuous Y q.1.1 s)
  have hiff : ((Y.toFaceIndex.obj (Y.toFaceIndex.child q.1.1 s)).topDim + 1 =
        (Y.toFaceIndex.obj q.1.1).topDim ∧
        Continuous (restrictCell Y.toFaceIndex q.1.1 s ⇑q.1.2)) ↔
      (Y.toFaceIndex.obj (Y.toFaceIndex.child q.1.1 s)).topDim = n := by
    rw [q.2]
    exact ⟨fun h => Nat.succ.inj h.1, fun h => ⟨congrArg (· + 1) h, hcont⟩⟩
  unfold bd
  by_cases hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child q.1.1 s)).topDim = n
  · rw [dif_pos (hiff.2 hdim), dif_pos hdim]
    rfl
  · rw [dif_neg (mt hiff.1 hdim), dif_neg hdim, LinearMap.zero_apply]

/-! ### The inclusions of the faces of `i × Δ¹` -/

variable {I : Type} (Y : MFSet I)

abbrev Fac (i : I) :=
  {s : Y.toFaceIndex.face i //
    (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 = (Y.toFaceIndex.obj i).topDim}

theorem cylChild_end (i : I) (u : (simplexCells 1).S) (hu : u ≠ (simplexCells 1).top) :
    (cylMF Y).toFaceIndex.child (.inr i) ((Y.toFaceIndex.obj i).top, u) = .inl i := by
  have hfalse : isTop1 u = false := (isTop1_eq_false_iff u).2 hu
  have hYtop : IsMax (Y.toFaceIndex.obj i).top := fun b _ => (Y.valid.1 i).2.2.2.1 b
  obtain ⟨hYchild, _, _⟩ := Y.strict.1 i (Y.toFaceIndex.obj i).top hYtop
  change cylChildBool Y i (Y.toFaceIndex.obj i).top (isTop1 u) = .inl i
  rw [hfalse]
  exact congrArg Sum.inl hYchild

theorem cylIncl_end (i : I) (u : (simplexCells 1).S) (hu : u ≠ (simplexCells 1).top)
    (hchild : (cylMF Y).toFaceIndex.child (.inr i) ((Y.toFaceIndex.obj i).top, u) = .inl i)
    (x : (Y.toFaceIndex.obj i).space) :
    (cylMF Y).toFaceIndex.incl (.inr i) ((Y.toFaceIndex.obj i).top, u)
        (cast (congrArg (cylFaceIndex Y).cell hchild.symm) x) =
      ((x, endPt u) : (Y.toFaceIndex.obj i).space × (simplexCells 1).space) := by
  have hfalse : isTop1 u = false := (isTop1_eq_false_iff u).2 hu
  have hYtop : IsMax (Y.toFaceIndex.obj i).top := fun b _ => (Y.valid.1 i).2.2.2.1 b
  obtain ⟨hYchild, hYincl, _⟩ := Y.strict.1 i (Y.toFaceIndex.obj i).top hYtop
  change cylInclBool Y i (Y.toFaceIndex.obj i).top u (isTop1 u)
    (cast (congrArg (cylFaceIndex Y).cell hchild.symm) x) = (x, endPt u)
  generalize_proofs hp1
  revert hp1
  rw [hfalse]
  intro hp1
  change (Y.toFaceIndex.incl i (Y.toFaceIndex.obj i).top
    (cast (congrArg Y.toFaceIndex.cell hYchild.symm) x), endPt u) = (x, endPt u)
  rw [hYincl]
  exact Prod.ext (cast_cast_self _ _ x) rfl

theorem cylChild_side (i : I) (s : Y.toFaceIndex.face i) :
    (cylMF Y).toFaceIndex.child (.inr i) (s, (simplexCells 1).top) =
      .inr (Y.toFaceIndex.child i s) := by
  have htop : isTop1 (simplexCells 1).top = true := (isTop1_eq_true_iff _).2 rfl
  change cylChildBool Y i s (isTop1 (simplexCells 1).top) = .inr _
  rw [htop]
  rfl

theorem cylIncl_side (i : I) (s : Y.toFaceIndex.face i)
    (hchild : (cylMF Y).toFaceIndex.child (.inr i) (s, (simplexCells 1).top) =
      .inr (Y.toFaceIndex.child i s))
    (x : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).space × (simplexCells 1).space) :
    (cylMF Y).toFaceIndex.incl (.inr i) (s, (simplexCells 1).top)
        (cast (congrArg (cylFaceIndex Y).cell hchild.symm) x) =
      ((Y.toFaceIndex.incl i s x.1, x.2) :
        (Y.toFaceIndex.obj i).space × (simplexCells 1).space) := by
  have htop : isTop1 (simplexCells 1).top = true := (isTop1_eq_true_iff _).2 rfl
  change cylInclBool Y i s (simplexCells 1).top (isTop1 (simplexCells 1).top)
    (cast (congrArg (cylFaceIndex Y).cell hchild.symm) x) = (Y.toFaceIndex.incl i s x.1, x.2)
  generalize_proofs hp1
  revert hp1
  rw [htop]
  intro hp1
  rfl

/-! ### The prisms -/

variable (r : I → I)
  (e : ∀ i, PLEquiv (Y.toFaceIndex.obj (r i)).emb
    (fun z : Y.toFaceIndex.cell i × unitInterval =>
      (Fin.cons (z.2.val : ℝ) ((Y.toFaceIndex.obj i).emb z.1) :
        Euc ((Y.toFaceIndex.obj i).amb + 1))))

include e in
theorem cover_cons (i : I) : ∃ T : Finset (Finset (Euc ((Y.toFaceIndex.obj i).amb + 1))),
    range (fun z : (Y.toFaceIndex.obj i).space × unitInterval =>
      (Fin.cons (z.2.val : ℝ) ((Y.toFaceIndex.obj i).emb z.1) :
        Euc ((Y.toFaceIndex.obj i).amb + 1)))
      ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc ((Y.toFaceIndex.obj i).amb + 1))) := by
  obtain ⟨T, hT, _⟩ := (e i).pl_symm
  exact ⟨T, hT⟩

theorem cover_prod (i : I) : ∃ T : Finset (Finset (Euc ((Y.toFaceIndex.obj i).amb + 2))),
    range (fun w : (Y.toFaceIndex.obj i).space × (simplexCells 1).space =>
      (Fin.append ((Y.toFaceIndex.obj i).emb w.1) w.2.1 : Euc ((Y.toFaceIndex.obj i).amb + 2)))
      ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc ((Y.toFaceIndex.obj i).amb + 2))) := by
  obtain ⟨T, hT, _⟩ := isPLMap_emb (cylMF Y) (Sum.inr i)
  exact ⟨T, hT⟩

/-- The PL isomorphism `i × Δ¹ ≅ r i`. -/
def F (i : I) : PLEquiv ((Y.toFaceIndex.obj i).prod (simplexCells 1)).emb
    (Y.toFaceIndex.obj (r i)).emb :=
  plSymm (plTrans (e i) (prismChart (Y.toFaceIndex.obj i) (cover_cons Y r e i) (cover_prod Y i)))

theorem F_apply (i : I) (y : Y.toFaceIndex.cell (r i)) (a : Y.toFaceIndex.cell i)
    (t : unitInterval) (h : (e i).toEquiv y = (a, t)) : (F Y r e i).toEquiv (a, sig t) = y := by
  show (e i).toEquiv.symm (a, tMap (sig t)) = y
  rw [tMap_sig, ← h, Equiv.symm_apply_apply]

theorem prod_inj (i : I) :
    Function.Injective ((Y.toFaceIndex.obj i).prod (simplexCells 1)).emb :=
  prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 1).1

/-- The orientation of the prism over `i`. -/
def K (o1 : MFOr stdSimplexMF.toFaceIndex 1) (i : I) :
    MFOr Y.toFaceIndex i →ₗ[ℤ] MFOr Y.toFaceIndex (r i) :=
  (orLift (transport (F Y r e i) (prod_inj Y i) (obj_emb_injective Y (r i)))
      (transport_neg _ _ _)).comp
    ((prodOr (Y.toFaceIndex.obj i) (simplexCells 1)).comp
      ((TensorProduct.mk ℤ (MFOr Y.toFaceIndex i) (MFOr stdSimplexMF.toFaceIndex 1)).flip o1))

include e in
theorem pl_base (i : I) : IsPLMap (Y.toFaceIndex.obj (r i)).emb
    (fun y => (Y.toFaceIndex.obj i).emb ((e i).toEquiv y).1) := by
  have hg : IsPLMap (fun z : (Y.toFaceIndex.obj i).space × unitInterval =>
      (Fin.cons (z.2.val : ℝ) ((Y.toFaceIndex.obj i).emb z.1) :
        Euc ((Y.toFaceIndex.obj i).amb + 1))) (fun z => (Y.toFaceIndex.obj i).emb z.1) := by
    refine isPLMap_affine_of_cover (cover_cons Y r e i)
      (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin (Y.toFaceIndex.obj i).amb →
        Fin ((Y.toFaceIndex.obj i).amb + 1))).toAffineMap (fun z => ?_)
    rfl
  exact IsPLMap.comp (h := (e i).toEquiv) (g := fun z => (Y.toFaceIndex.obj i).emb z.1) (e i).pl hg

def cylMap {X : Type} [TopologicalSpace X] (i : I) (α : C(Y.toFaceIndex.cell i, X)) :
    C(Y.toFaceIndex.cell (r i), X) :=
  ⟨fun y => α ((e i).toEquiv y).1,
    α.continuous.comp (continuous_induced_rng.2 (IsPLMap.continuous_induced (pl_base Y r e i)))⟩

variable (he1 : ∀ i, (Y.toFaceIndex.obj (r i)).topDim = (Y.toFaceIndex.obj i).topDim + 1)

def Q {X : Type} [TopologicalSpace X] (n : ℕ) (p : MFGen Y.toFaceIndex X n) :
    MFGen Y.toFaceIndex X (n+1) :=
  ⟨⟨r p.1.1, cylMap Y r e p.1.1 p.1.2⟩, by
    show (Y.toFaceIndex.obj (r p.1.1)).topDim = n + 1
    rw [he1 p.1.1, p.2]⟩

def Ho (o1 : MFOr stdSimplexMF.toFaceIndex 1) (X : Type) [TopologicalSpace X] (n : ℕ) :
    mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex X (n+1) :=
  DirectSum.toModule ℤ (MFGen Y.toFaceIndex X n) (mfChain Y.toFaceIndex X (n+1)) (fun p =>
    ((-1 : ℤ) ^ n) • ((DirectSum.lof ℤ (MFGen Y.toFaceIndex X (n+1))
      (fun q => MFOr Y.toFaceIndex q.1.1) (Q Y r e he1 n p)).comp (K Y r e o1 p.1.1)))

theorem Ho_lof (o1 : MFOr stdSimplexMF.toFaceIndex 1) {X : Type} [TopologicalSpace X] (n : ℕ)
    (p : MFGen Y.toFaceIndex X n) (ω : MFOr Y.toFaceIndex p.1.1) :
    Ho Y r e he1 o1 X n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
        (fun q => MFOr Y.toFaceIndex q.1.1) p ω) =
      ((-1 : ℤ) ^ n) • DirectSum.lof ℤ (MFGen Y.toFaceIndex X (n+1))
        (fun q => MFOr Y.toFaceIndex q.1.1) (Q Y r e he1 n p) (K Y r e o1 p.1.1 ω) := by
  rw [Ho, DirectSum.toModule_lof]
  rfl

/-! ### The faces of the prisms -/

/-- The two ends of a prism. -/
theorem end_face (orient : ∀ n, MFOr simplexFaceIndex n)
    (o₀ : Orientation (simplexCells 0).carrier) (ho₀ : ∀ c, o₀.sign c = 1)
    (hor0 : orient 0 = OrMod.gen o₀)
    {X : Type} [TopologicalSpace X] (n : ℕ) (p : MFGen Y.toFaceIndex X n)
    (ω : MFOr Y.toFaceIndex p.1.1) (t : Y.toFaceIndex.face (r p.1.1))
    (hchild : Y.toFaceIndex.child (r p.1.1) t = p.1.1)
    (u : (simplexCells 1).S) (hu : u ≠ (simplexCells 1).top) (hcard : u.1.card - 1 = 0)
    (τ : unitInterval) (hτ : sig τ = endPt u)
    (heq : ∀ x, (e p.1.1).toEquiv (Y.toFaceIndex.incl (r p.1.1) t x) =
      (cast (congrArg Y.toFaceIndex.cell hchild) x, τ))
    (j : ℕ) (hj : faceOr stdSimplexMF.toFaceIndex 1 u (orient 1) =
      (-1 : ℤ) ^ j • orient (u.1.card - 1)) :
    bd Y n (Q Y r e he1 n p) (K Y r e (orient 1) p.1.1 ω) t =
      ((-1 : ℤ) ^ n * (-1) ^ j) • DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
        (fun q => MFOr Y.toFaceIndex q.1.1) p ω := by
  have hdimc : (Y.toFaceIndex.obj (Y.toFaceIndex.child (r p.1.1) t)).topDim = n := by
    rw [hchild]; exact p.2
  have hcast : ∀ (k : ℕ) (hk : k = 0), castOrMod hk (orient k) = orient 0 := by
    intro k hk
    subst hk
    rfl
  have heval : evalSimplex0 (castOrMod hcard (faceOr stdSimplexMF.toFaceIndex 1 u (orient 1))) =
      (-1 : ℤ) ^ j := by
    have h1 : evalSimplex0 (orient 0) = 1 := by
      rw [hor0]
      refine (orLiftTo_gen _ _ o₀).trans ?_
      rw [ho₀]
      rfl
    have h2 : castOrMod hcard (faceOr stdSimplexMF.toFaceIndex 1 u (orient 1)) =
        (-1 : ℤ) ^ j • orient 0 := by
      rw [hj, map_zsmul]
      exact congrArg _ (hcast _ hcard)
    rw [h2, map_zsmul, h1, smul_eq_mul, mul_one]
  have hchild_end := cylChild_end Y p.1.1 u hu
  have hplId := Y.valid.1 p.1.1
  have hfo := faceOr_transport_form (cylMF Y) Y (Sum.inr p.1.1)
    ((Y.toFaceIndex.obj p.1.1).top, u) (r p.1.1) t (F Y r e p.1.1)
    (by
      rw [hchild_end]
      exact (topDim_prod_simplex1 (Y.toFaceIndex.obj p.1.1)).symm)
    (by rw [hchild, he1])
    (obj_emb_injective Y p.1.1)
    (plOfEq (cylMF Y).toFaceIndex (show PLEquiv (Y.toFaceIndex.obj p.1.1).emb
      ((cylMF Y).toFaceIndex.obj (.inl p.1.1)).emb from plId (Y.toFaceIndex.obj p.1.1) hplId)
      hchild_end)
    (plOfEq Y.toFaceIndex (plId (Y.toFaceIndex.obj p.1.1) hplId) hchild)
    (fun x => by
      rw [plOfEq_apply, plOfEq_apply]
      change (F Y r e p.1.1).toEquiv ((cylMF Y).toFaceIndex.incl (.inr p.1.1)
          ((Y.toFaceIndex.obj p.1.1).top, u)
          (cast (congrArg (cylFaceIndex Y).cell hchild_end.symm) x)) =
        Y.toFaceIndex.incl (r p.1.1) t (cast (congrArg Y.toFaceIndex.cell hchild.symm) x)
      rw [cylIncl_end Y p.1.1 u hu hchild_end x, ← hτ]
      refine F_apply Y r e p.1.1 _ x τ ?_
      rw [heq, cast_cast_self])
    (prodOr (Y.toFaceIndex.obj p.1.1) (simplexCells 1) (ω ⊗ₜ orient 1)) _ ω
    (faceOr_cyl_end Y p.1.1 u hu hcard hchild_end o₀ ho₀ ω (orient 1))
  rw [heval] at hfo
  unfold bd
  refine (dif_pos hdimc).trans ?_
  change DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1)
    ⟨⟨Y.toFaceIndex.child (r p.1.1) t, ⟨restrictCell Y.toFaceIndex (r p.1.1) t
      ⇑(cylMap Y r e p.1.1 p.1.2),
      (cylMap Y r e p.1.1 p.1.2).continuous.comp (incl_continuous Y (r p.1.1) t)⟩⟩, hdimc⟩
    (faceOr Y.toFaceIndex (r p.1.1) t (orLift (transport (F Y r e p.1.1) (prod_inj Y p.1.1)
      (obj_emb_injective Y (r p.1.1))) (transport_neg _ _ _)
      (prodOr (Y.toFaceIndex.obj p.1.1) (simplexCells 1) (ω ⊗ₜ orient 1)))) = _
  refine (congrArg _ hfo).trans ?_
  rw [map_zsmul]
  have htop : (Y.toFaceIndex.obj p.1.1).topDim = n := p.2
  rw [htop]
  congr 1
  refine (lof_transport_plOfEq Y hchild (obj_emb_injective Y p.1.1)
    (plId (Y.toFaceIndex.obj p.1.1) hplId) _ p.1.2 (fun x => ?_) hdimc p.2 ω).trans ?_
  · show p.1.2 ((e p.1.1).toEquiv (Y.toFaceIndex.incl (r p.1.1) t x)).1 = _
    rw [heq]
  · rw [orLift_transport_refl (plId (Y.toFaceIndex.obj p.1.1) hplId) rfl]
    rfl

/-- The side faces of the prism over `i` are the prisms over the faces of `i`. -/
theorem side_face (o1 : MFOr stdSimplexMF.toFaceIndex 1)
    {X : Type} [TopologicalSpace X] (m : ℕ) (p : MFGen Y.toFaceIndex X (m+1))
    (ω : MFOr Y.toFaceIndex p.1.1) (s : Fac Y p.1.1) (t : Fac Y (r p.1.1))
    (h : Y.toFaceIndex.child (r p.1.1) t.val = r (Y.toFaceIndex.child p.1.1 s.val))
    (heq : ∀ x, (e p.1.1).toEquiv (Y.toFaceIndex.incl (r p.1.1) t.val x) =
      (Y.toFaceIndex.incl p.1.1 s.val
        ((e (Y.toFaceIndex.child p.1.1 s.val)).toEquiv
          (cast (congrArg Y.toFaceIndex.cell h) x)).1,
        ((e (Y.toFaceIndex.child p.1.1 s.val)).toEquiv
          (cast (congrArg Y.toFaceIndex.cell h) x)).2)) :
    Ho Y r e he1 o1 X m (bd Y m p ω s.val) =
      ((-1 : ℤ) ^ m) • bd Y (m+1) (Q Y r e he1 (m+1) p) (K Y r e o1 p.1.1 ω) t.val := by
  have hdc : (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s.val)).topDim = m := by
    exact Nat.succ.inj (s.2.trans p.2)
  have hdt : (Y.toFaceIndex.obj (Y.toFaceIndex.child (r p.1.1) t.val)).topDim = m+1 := by
    rw [h, he1, hdc]
  have hchild_cyl := cylChild_side Y p.1.1 s.val
  have hM_pl := isPLCells_prod_mf Y stdSimplexMF (Y.toFaceIndex.child p.1.1 s.val) 1
  have hfo := faceOr_transport_form (cylMF Y) Y (Sum.inr p.1.1)
    (s.val, (simplexCells 1).top) (r p.1.1) t.val (F Y r e p.1.1)
    (by
      rw [hchild_cyl]
      change ((Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s.val)).prod
          (simplexCells 1)).topDim + 1 =
        ((Y.toFaceIndex.obj p.1.1).prod (simplexCells 1)).topDim
      rw [topDim_prod_simplex1, topDim_prod_simplex1, s.2])
    t.2
    (prod_inj Y (Y.toFaceIndex.child p.1.1 s.val))
    (plOfEq (cylMF Y).toFaceIndex (show PLEquiv
      ((Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s.val)).prod (simplexCells 1)).emb
      ((cylMF Y).toFaceIndex.obj (.inr (Y.toFaceIndex.child p.1.1 s.val))).emb from
      plId _ hM_pl) hchild_cyl)
    (plOfEq Y.toFaceIndex (F Y r e (Y.toFaceIndex.child p.1.1 s.val)) h)
    (fun x => by
      rw [plOfEq_apply, plOfEq_apply]
      change (F Y r e p.1.1).toEquiv ((cylMF Y).toFaceIndex.incl (.inr p.1.1)
          (s.val, (simplexCells 1).top)
          (cast (congrArg (cylFaceIndex Y).cell hchild_cyl.symm) x)) =
        Y.toFaceIndex.incl (r p.1.1) t.val (cast (congrArg Y.toFaceIndex.cell h.symm)
          ((F Y r e (Y.toFaceIndex.child p.1.1 s.val)).toEquiv x))
      rw [cylIncl_side Y p.1.1 s.val hchild_cyl x]
      conv_lhs => rw [← sig_tMap x.2]
      refine F_apply Y r e p.1.1 _ _ _ ?_
      rw [heq, cast_cast_self]
      have h2 : (e (Y.toFaceIndex.child p.1.1 s.val)).toEquiv
          ((F Y r e (Y.toFaceIndex.child p.1.1 s.val)).toEquiv x) = (x.1, tMap x.2) :=
        (e (Y.toFaceIndex.child p.1.1 s.val)).toEquiv.apply_symm_apply (x.1, tMap x.2)
      rw [h2])
    (prodOr (Y.toFaceIndex.obj p.1.1) (simplexCells 1) (ω ⊗ₜ o1)) 1
    (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s.val)) (simplexCells 1)
      (faceOr Y.toFaceIndex p.1.1 s.val ω ⊗ₜ o1))
    (by
      rw [one_smul]
      exact faceOr_cyl_side Y p.1.1 s.val s.2 hchild_cyl ω o1)
  rw [one_smul] at hfo
  have hL : bd Y m p ω s.val = DirectSum.lof ℤ (MFGen Y.toFaceIndex X m)
      (fun q => MFOr Y.toFaceIndex q.1.1)
      ⟨⟨Y.toFaceIndex.child p.1.1 s.val, ⟨restrictCell Y.toFaceIndex p.1.1 s.val ⇑p.1.2,
        p.1.2.continuous.comp (incl_continuous Y p.1.1 s.val)⟩⟩, hdc⟩
      (faceOr Y.toFaceIndex p.1.1 s.val ω) := by
    unfold bd
    exact dif_pos hdc
  rw [hL, Ho_lof]
  congr 1
  symm
  unfold bd
  refine (dif_pos hdt).trans ?_
  change DirectSum.lof ℤ (MFGen Y.toFaceIndex X (m+1)) (fun q => MFOr Y.toFaceIndex q.1.1)
    ⟨⟨Y.toFaceIndex.child (r p.1.1) t.val, ⟨restrictCell Y.toFaceIndex (r p.1.1) t.val
      ⇑(cylMap Y r e p.1.1 p.1.2),
      (cylMap Y r e p.1.1 p.1.2).continuous.comp (incl_continuous Y (r p.1.1) t.val)⟩⟩, hdt⟩
    (faceOr Y.toFaceIndex (r p.1.1) t.val (orLift (transport (F Y r e p.1.1) (prod_inj Y p.1.1)
      (obj_emb_injective Y (r p.1.1))) (transport_neg _ _ _)
      (prodOr (Y.toFaceIndex.obj p.1.1) (simplexCells 1) (ω ⊗ₜ o1)))) = _
  refine (congrArg _ hfo).trans ?_
  refine lof_transport_plOfEq Y h (prod_inj Y (Y.toFaceIndex.child p.1.1 s.val))
    (F Y r e (Y.toFaceIndex.child p.1.1 s.val)) _
    (cylMap Y r e (Y.toFaceIndex.child p.1.1 s.val)
      ⟨restrictCell Y.toFaceIndex p.1.1 s.val ⇑p.1.2,
        p.1.2.continuous.comp (incl_continuous Y p.1.1 s.val)⟩)
    (fun x => ?_) hdt (by rw [he1, hdc]) _
  show p.1.2 ((e p.1.1).toEquiv (Y.toFaceIndex.incl (r p.1.1) t.val x)).1 =
    p.1.2 (Y.toFaceIndex.incl p.1.1 s.val
      ((e (Y.toFaceIndex.child p.1.1 s.val)).toEquiv (cast (congrArg Y.toFaceIndex.cell h) x)).1)
  rw [heq]

/-! ### Generators in the image of `φ` -/

theorem lof_mem_range (φ : simplexFaceIndex.Hom Y.toFaceIndex) (hφ : φ.Valid)
    {X : Type} [TopologicalSpace X] (n : ℕ) (q : MFGen Y.toFaceIndex X n)
    (hq : q.1.1 ∈ Set.range φ.toFun) (ω : MFOr Y.toFaceIndex q.1.1) :
    DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1) q ω
      ∈ LinearMap.range (mfPush X φ n) := by
  obtain ⟨⟨j, β⟩, hj⟩ := q
  obtain ⟨k, hk⟩ := hq
  dsimp only at hk ω hj
  subst hk
  let E := cellEquiv (Y := stdSimplexMF) φ hφ k
  have hc : Continuous (⇑β ∘ φ.cellMap k) := β.continuous.comp (plHomeo E).continuous
  have hd : (simplexFaceIndex.obj k).topDim = n :=
    (topDim_toFun (Y := stdSimplexMF) φ hφ k).symm.trans hj
  let ω₀ := orLift (transport (plSymm E) (obj_emb_injective Y _) (obj_emb_injective stdSimplexMF k))
    (transport_neg _ _ _) ω
  have hω : pushOr (Y := stdSimplexMF) φ hφ k ω₀ = ω := by
    have h1 : (pushOr (Y := stdSimplexMF) φ hφ k).comp
        (orLift (transport (plSymm E) (obj_emb_injective Y _)
          (obj_emb_injective stdSimplexMF k)) (transport_neg _ _ _)) = LinearMap.id := by
      refine orMod_hom_ext _ _ fun o => ?_
      rw [LinearMap.comp_apply, pushOr, orLift_gen, orLift_gen, transport_transport_symm,
        LinearMap.id_apply]
    exact LinearMap.congr_fun h1 ω
  refine ⟨DirectSum.lof ℤ (MFGen simplexFaceIndex X n) (fun q => MFOr simplexFaceIndex q.1.1)
    ⟨⟨k, ⟨⇑β ∘ φ.cellMap k, hc⟩⟩, hd⟩ ω₀, ?_⟩
  rw [mfPush, DirectSum.toModule_lof]
  have hc' : Continuous ((⇑β ∘ φ.cellMap k) ∘ (φ.cellMap k).symm) ∧
      (Y.toFaceIndex.obj (φ.toFun k)).topDim = n := by
    refine ⟨?_, hj⟩
    have : (⇑β ∘ φ.cellMap k) ∘ (φ.cellMap k).symm = ⇑β := by
      funext x
      simp
    rw [this]
    exact β.continuous
  unfold mfPushGen
  rw [dif_pos]
  swap
  · exact hc'
  change DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1)
    ⟨⟨φ.toFun k, ⟨(⇑β ∘ φ.cellMap k) ∘ (φ.cellMap k).symm, hc'.1⟩⟩, hc'.2⟩
    (specLinearMap (IsTransportedOrientation (φ.cellMap k)) ω₀) = _
  have hs := LinearMap.congr_fun (specLinearMap_cellMap (Y := stdSimplexMF) φ hφ k) ω₀
  refine (congrArg _ (hs.trans hω)).trans ?_
  exact lof_fun_congr Y.toFaceIndex (φ.toFun k) _ β (fun x => by simp) hj ω

/-! ### The theorem -/

theorem proved :
    ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
      ∀ (φ : simplexFaceIndex.Hom Y.toFaceIndex), φ.Valid →
        ∀ (X : Type) [TopologicalSpace X],
          ∃ (H : ∀ n, mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex X (n+1))
            (R : ∀ n, mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex X n),
            R 0 = LinearMap.id + (mfDiff Y.toFaceIndex X 0).comp (H 0) ∧
            (∀ n, R (n+1) = LinearMap.id + (mfDiff Y.toFaceIndex X (n+1)).comp (H (n+1))
              + (H n).comp (mfDiff Y.toFaceIndex X n)) ∧
            (∀ n, LinearMap.range (R n) ≤ LinearMap.range (mfPush X φ n)) ∧
            (∀ n, (R n).comp (mfPush X φ n) = mfPush X φ n) := by
  intro I Y hsat φ hφ X _
  obtain ⟨r, e, he⟩ := MFTriPrism.proved Y hsat φ hφ
  have he1 : ∀ i, (Y.toFaceIndex.obj (r i)).topDim = (Y.toFaceIndex.obj i).topDim + 1 :=
    fun i => (he i).1
  choose b side hb hbot hside hcaps using fun i => (he i).2
  choose hbchild hbincl using hbot
  choose hs_h hs_eq using hside
  obtain ⟨orient, ⟨o₀, ho₀, hor0⟩, hor_face⟩ :=
    MFSimplex.Orient.simplexStandardOrient stdSimplexMF.valid stdSimplexMF.strict
  let H := fun n => Ho Y r e he1 (orient 1) X n
  let R : ∀ n, mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex X n := fun n =>
    match n with
    | 0 => LinearMap.id + (mfDiff Y.toFaceIndex X 0).comp (H 0)
    | n+1 => LinearMap.id + (mfDiff Y.toFaceIndex X (n+1)).comp (H (n+1))
        + (H n).comp (mfDiff Y.toFaceIndex X n)
  let caps : ∀ i, Finset (Fac Y (r i)) := fun i =>
    Finset.univ.filter (fun t => t ≠ b i ∧ t ∉ Set.range (side i))
  have hj1 : faceOr stdSimplexMF.toFaceIndex 1 face1_1 (orient 1) =
      (-1 : ℤ) ^ 1 • orient (face1_1.1.card - 1) := hor_face 0 face1_1 1 rfl
  have hj0 : faceOr stdSimplexMF.toFaceIndex 1 face1_0 (orient 1) =
      (-1 : ℤ) ^ 0 • orient (face1_0.1.card - 1) := hor_face 0 face1_0 0 rfl
  have hne1 : face1_1 ≠ (simplexCells 1).top := by
    intro h
    have h' : (Finset.univ.erase (1 : Fin 2)) = Finset.univ := congrArg Subtype.val h
    have h2 := Finset.mem_univ (1 : Fin 2)
    rw [← h'] at h2
    exact Finset.not_mem_erase _ _ h2
  have hne0 : face1_0 ≠ (simplexCells 1).top := by
    intro h
    have h' : (Finset.univ.erase (0 : Fin 2)) = Finset.univ := congrArg Subtype.val h
    have h2 := Finset.mem_univ (0 : Fin 2)
    rw [← h'] at h2
    exact Finset.not_mem_erase _ _ h2
  have hcard1 : face1_1.1.card - 1 = 0 := by simp [face1_1]
  have hcard0 : face1_0.1.card - 1 = 0 := by simp [face1_0]
  have hdiff : ∀ (n : ℕ) (p : MFGen Y.toFaceIndex X n) (ω : MFOr Y.toFaceIndex p.1.1),
      mfDiff Y.toFaceIndex X n (H n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
        (fun q => MFOr Y.toFaceIndex q.1.1) p ω)) =
      ((-1 : ℤ) ^ n) •
        (bd Y n (Q Y r e he1 n p) (K Y r e (orient 1) p.1.1 ω) (b p.1.1).val
          + ∑ s, bd Y n (Q Y r e he1 n p) (K Y r e (orient 1) p.1.1 ω) (side p.1.1 s).val
          + ∑ t ∈ caps p.1.1,
              bd Y n (Q Y r e he1 n p) (K Y r e (orient 1) p.1.1 ω) t.val) := by
    intro n p ω
    show mfDiff Y.toFaceIndex X n (Ho Y r e he1 (orient 1) X n _) = _
    rw [Ho_lof, map_zsmul, mfDiff_lof]
    congr 1
    refine (sum_subtype_of_zero (fun s : Y.toFaceIndex.face (r p.1.1) =>
      (Y.toFaceIndex.obj (Y.toFaceIndex.child (r p.1.1) s)).topDim + 1 =
        (Y.toFaceIndex.obj (r p.1.1)).topDim) _ (fun s hs => ?_)).trans ?_
    · unfold bd
      refine dif_neg (fun h => hs ?_)
      change (Y.toFaceIndex.obj (Y.toFaceIndex.child (r p.1.1) s)).topDim = n at h
      rw [h, he1, p.2]
    · exact sum_split (b p.1.1) (side p.1.1) (hb p.1.1) _
  have hbottom : ∀ (n : ℕ) (p : MFGen Y.toFaceIndex X n) (ω : MFOr Y.toFaceIndex p.1.1),
      bd Y n (Q Y r e he1 n p) (K Y r e (orient 1) p.1.1 ω) (b p.1.1).val =
        ((-1 : ℤ) ^ n * (-1) ^ 1) • DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
          (fun q => MFOr Y.toFaceIndex q.1.1) p ω := by
    intro n p ω
    exact end_face Y r e he1 orient o₀ ho₀ hor0 n p ω (b p.1.1).val (hbchild p.1.1) face1_1 hne1
      hcard1 0 sig_zero (hbincl p.1.1) 1 hj1
  have hsign : ∀ n : ℕ, ((-1 : ℤ) ^ n) * ((-1) ^ n) = 1 := by
    intro n
    rw [← mul_pow]
    simp
  have hR : ∀ (n : ℕ) (p : MFGen Y.toFaceIndex X n) (ω : MFOr Y.toFaceIndex p.1.1),
      R n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
        (fun q => MFOr Y.toFaceIndex q.1.1) p ω) =
      ((-1 : ℤ) ^ n) • ∑ t ∈ caps p.1.1,
        bd Y n (Q Y r e he1 n p) (K Y r e (orient 1) p.1.1 ω) t.val := by
    intro n p ω
    cases n with
    | zero =>
      show DirectSum.lof ℤ (MFGen Y.toFaceIndex X 0) (fun q => MFOr Y.toFaceIndex q.1.1) p ω
          + mfDiff Y.toFaceIndex X 0 (H 0 (DirectSum.lof ℤ (MFGen Y.toFaceIndex X 0)
            (fun q => MFOr Y.toFaceIndex q.1.1) p ω)) = _
      have hempty : IsEmpty (Fac Y p.1.1) := ⟨fun s => by
        have h1 := s.2.trans p.2
        omega⟩
      rw [hdiff, hbottom, Fintype.sum_empty]
      simp only [pow_zero, one_smul, one_mul, pow_one, neg_smul, add_zero, add_neg_cancel_left]
    | succ m =>
      show DirectSum.lof ℤ (MFGen Y.toFaceIndex X (m+1)) (fun q => MFOr Y.toFaceIndex q.1.1) p ω
          + mfDiff Y.toFaceIndex X (m+1) (H (m+1) (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (m+1))
            (fun q => MFOr Y.toFaceIndex q.1.1) p ω))
          + H m (mfDiff Y.toFaceIndex X m (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (m+1))
            (fun q => MFOr Y.toFaceIndex q.1.1) p ω)) = _
      have hside_sum : H m (mfDiff Y.toFaceIndex X m (DirectSum.lof ℤ
          (MFGen Y.toFaceIndex X (m+1)) (fun q => MFOr Y.toFaceIndex q.1.1) p ω)) =
          ((-1 : ℤ) ^ m) • ∑ s, bd Y (m+1) (Q Y r e he1 (m+1) p)
            (K Y r e (orient 1) p.1.1 ω) (side p.1.1 s).val := by
        rw [mfDiff_lof]
        have h1 : ∑ s, bd Y m p ω s = ∑ s : Fac Y p.1.1, bd Y m p ω s.val := by
          refine sum_subtype_of_zero (fun s : Y.toFaceIndex.face p.1.1 =>
            (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 =
              (Y.toFaceIndex.obj p.1.1).topDim) _ (fun s hs => ?_)
          unfold bd
          refine dif_neg (fun h => hs ?_)
          exact (congrArg (· + 1) h).trans p.2.symm
        rw [h1, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        exact side_face Y r e he1 (orient 1) m p ω s (side p.1.1 s) (hs_h p.1.1 s)
          (hs_eq p.1.1 s)
      rw [hdiff, hbottom, hside_sum, smul_add, smul_add]
      have hc := hsign m
      have hpow : (-1 : ℤ) ^ (m+1) = -((-1) ^ m) := by
        rw [pow_succ]
        ring
      rw [hpow, pow_one]
      have h2 : (-((-1 : ℤ) ^ m)) • ((-((-1 : ℤ) ^ m) * (-1)) •
          DirectSum.lof ℤ (MFGen Y.toFaceIndex X (m+1))
            (fun q => MFOr Y.toFaceIndex q.1.1) p ω) =
          -DirectSum.lof ℤ (MFGen Y.toFaceIndex X (m+1))
            (fun q => MFOr Y.toFaceIndex q.1.1) p ω := by
        rw [smul_smul, show -((-1 : ℤ) ^ m) * (-((-1) ^ m) * (-1)) =
          -(((-1) ^ m) * ((-1) ^ m)) by ring, hc, neg_smul, one_smul]
      rw [h2]
      simp only [neg_smul]
      abel
  refine ⟨H, R, rfl, fun n => rfl, fun n => ?_, fun n => ?_⟩
  · rintro _ ⟨x, rfl⟩
    induction x using DirectSum.induction_on with
    | H_zero =>
      rw [map_zero]
      exact zero_mem _
    | H_basic p ω =>
      rw [← DirectSum.lof_eq_of ℤ, hR]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
      have ht' := (Finset.mem_filter.1 ht).2
      have hmem : Y.toFaceIndex.child (r p.1.1) t.val ∈ Set.range φ.toFun :=
        (hcaps p.1.1).1 t ht'
      unfold bd
      split_ifs with h
      · exact lof_mem_range Y φ hφ n _ hmem _
      · exact zero_mem _
    | H_plus x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  · have hfix : ∀ (q : MFGen Y.toFaceIndex X n), q.1.1 ∈ Set.range φ.toFun →
        ∀ ω : MFOr Y.toFaceIndex q.1.1,
          R n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
            (fun q => MFOr Y.toFaceIndex q.1.1) q ω) =
          DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
            (fun q => MFOr Y.toFaceIndex q.1.1) q ω := by
      intro q hq ω
      obtain ⟨⟨t₀, ht₀, huniq⟩, htop⟩ := (hcaps q.1.1).2 hq
      have hcaps_eq : caps q.1.1 = {t₀} := by
        ext t
        rw [Finset.mem_singleton]
        constructor
        · intro ht
          exact huniq t (Finset.mem_filter.1 ht).2
        · rintro rfl
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht₀⟩
      obtain ⟨hch, hinc⟩ := htop t₀ ht₀
      rw [hR, hcaps_eq, Finset.sum_singleton,
        end_face Y r e he1 orient o₀ ho₀ hor0 n q ω t₀.val hch face1_0 hne0 hcard0 1 sig_one
          hinc 0 hj0,
        smul_smul, pow_zero, mul_one, hsign, one_smul]
    refine DirectSum.linearMap_ext ℤ fun p' => LinearMap.ext fun ω₀ => ?_
    simp only [LinearMap.comp_apply]
    rw [mfPush, DirectSum.toModule_lof]
    unfold mfPushGen
    split_ifs with h
    · rw [LinearMap.comp_apply]
      exact hfix _ ⟨_, rfl⟩ _
    · rw [LinearMap.zero_apply, map_zero]

end ImplicitAtlas.Full.EQ.MFTriRetract

end

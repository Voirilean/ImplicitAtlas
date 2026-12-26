import ImplicitAtlas.Impl.Full.EQ.MFChainOps.External

/-!
# The external product: the vertical differential and naturality

* `augmentedDiff_extCross*`: the Leibniz rule for the vertical differential.  These are the only
  statements about the external product with premises: `FaceOrientationWellPosed`,
  `ProductOrientationWellPosed` and `ProductFaceWellPosed`.
* `augmentedPush_extCross`: naturality for morphisms out of the target MF-set `Z`.
* `extCross_augmentedPush`: naturality for MF-morphisms of the two factors and maps of the two
  spaces.

The naturality statements have no premise.
-/

open Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical

/-! ### Orientation maps -/

theorem orLift_transport_trans {M M' M'' : PLCellsData} (E : PLEquiv M.emb M'.emb)
    (F : PLEquiv M'.emb M''.emb) (hM : Function.Injective M.emb)
    (hM' : Function.Injective M'.emb) (hM'' : Function.Injective M''.emb) :
    orLift (transport (plTrans E F) hM hM'') (transport_neg _ _ _) =
      (orLift (transport F hM' hM'') (transport_neg _ _ _)).comp
        (orLift (transport E hM hM') (transport_neg _ _ _)) := by
  refine orMod_hom_ext _ _ fun o => ?_
  rw [LinearMap.comp_apply, orLift_gen, orLift_gen, orLift_gen, transport_trans E F hM hM' hM'']

/-- The induced orientation of a codimension-one face, on generators. -/
theorem faceOr_gen {I : Type} (hF : FaceOrientationWellPosed) (Y : MFSet I) (i : I)
    (s : Y.toFaceIndex.face i)
    (hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
      (Y.toFaceIndex.obj i).topDim)
    (ε : Orientation (Y.toFaceIndex.obj i).carrier)
    (ε' : Orientation (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).carrier)
    (h : IsFaceOrientation (Y.toFaceIndex.incl i s) ε ε') :
    faceOr Y.toFaceIndex i s (OrMod.gen ε) = OrMod.gen ε' := by
  choose T hT hTu using fun o => hF Y i s hdim o
  have hTn : ∀ o, T (-o) = -T o := fun o =>
    (hTu (-o) _ (isFaceOrientation_neg (hT o))).symm
  have e : faceOr Y.toFaceIndex i s = orLift T hTn :=
    specLinearMap_eq_orLift _ T hTn hT hTu
  rw [e, orLift_gen, hTu ε ε' h]

/-! ### The vertical differential -/

section Vertical

variable {I I' K : Type} {Y : MFSet I} {Y' : MFSet I'} {Z : MFSet K} {A B X X' : Type}
  [TopologicalSpace X] [TopologicalSpace X']
  (μ : (Y.toFaceIndex.prod Y'.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem cellMap_prod_left (j j₀ : I) (h : j = j₀) (a' : I') (u : Y.toFaceIndex.cell j₀)
    (v : Y'.toFaceIndex.cell a') :
    μ.cellMap (j, a') (cast (congrArg Y.toFaceIndex.cell h).symm u, v) =
      cast (congrArg (fun m => Z.toFaceIndex.cell (μ.toFun (m, a'))) h).symm
        (μ.cellMap (j₀, a') (u, v)) := by
  subst h
  rfl

theorem cellMap_prod_right (a : I) (j j₀ : I') (h : j = j₀) (u : Y.toFaceIndex.cell a)
    (v : Y'.toFaceIndex.cell j₀) :
    μ.cellMap (a, j) (u, cast (congrArg Y'.toFaceIndex.cell h).symm v) =
      cast (congrArg (fun m => Z.toFaceIndex.cell (μ.toFun (a, m))) h).symm
        (μ.cellMap (a, j₀) (u, v)) := by
  subst h
  rfl

theorem isMax_top (Y : MFSet I) (i : I) : IsMax (Y.toFaceIndex.obj i).top :=
  fun s _ => (Y.valid.1 i).2.2.2.1 s

theorem not_codim1_top (Y : MFSet I) (i : I) : ¬ Codim1 Y i (Y.toFaceIndex.obj i).top := by
  unfold Codim1
  rw [topDim_child]
  exact Nat.succ_ne_self _

/-- The face `s × M'` of `Z`. -/
private theorem diff_term_left (hF : FaceOrientationWellPosed) (hP : ProductOrientationWellPosed)
    (hW : ProductFaceWellPosed) (n : ℕ) (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X')
    (x : AugmentedOr Y A X g) (x' : AugmentedOr Y' B X' g') (s : Y.toFaceIndex.face g.i)
    (hs : Codim1 Y g.i s)
    (hz : Codim1 Z (extG μ hμ g g').i
      (μ.stratMap (g.i, g'.i) (s, (Y'.toFaceIndex.obj g'.i).top))) :
    augGen n (vface (extG μ hμ g g')
          (μ.stratMap (g.i, g'.i) (s, (Y'.toFaceIndex.obj g'.i).top)))
        (faceOr Z.toFaceIndex (extG μ hμ g g').i
          (μ.stratMap (g.i, g'.i) (s, (Y'.toFaceIndex.obj g'.i).top))
          (extOr μ hμ g.i g'.i (x ⊗ₜ x'))) =
      augGen n (extG μ hμ (vface g s) g')
        (extOr μ hμ (Y.toFaceIndex.child g.i s) g'.i (faceOr Y.toFaceIndex g.i s x ⊗ₜ x')) := by
  obtain ⟨h, hincl, _⟩ := hμ.2 (g.i, g'.i) (s, (Y'.toFaceIndex.obj g'.i).top)
  obtain ⟨h', htop, _⟩ := Y'.strict.1 g'.i _ (isMax_top Y' g'.i)
  have hi : Z.toFaceIndex.child (μ.toFun (g.i, g'.i))
        (μ.stratMap (g.i, g'.i) (s, (Y'.toFaceIndex.obj g'.i).top)) =
      μ.toFun (Y.toFaceIndex.child g.i s, g'.i) :=
    h.trans (congrArg (fun j => μ.toFun (Y.toFaceIndex.child g.i s, j)) h')
  set σ := μ.stratMap (g.i, g'.i) (s, (Y'.toFaceIndex.obj g'.i).top) with hσ
  set E := extEquiv μ hμ (Y.toFaceIndex.child g.i s) g'.i with hE
  set E₀ := plOfEq Z.toFaceIndex E hi with hE₀
  have hcomm : ∀ w : (Y.toFaceIndex.obj (Y.toFaceIndex.child g.i s)).space ×
        (Y'.toFaceIndex.obj g'.i).space,
      μ.cellMap (g.i, g'.i) (Y.toFaceIndex.incl g.i s w.1, w.2) =
        Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ (E₀.toEquiv w) := by
    intro w
    have h1 : Y'.toFaceIndex.incl g'.i (Y'.toFaceIndex.obj g'.i).top
        (cast (congrArg Y'.toFaceIndex.cell h').symm w.2) = w.2 := by
      rw [htop, cast_cast, cast_eq]
    have h2 := hincl (w.1, cast (congrArg Y'.toFaceIndex.cell h').symm w.2)
    have h3 : (Y.toFaceIndex.prod Y'.toFaceIndex).incl (g.i, g'.i)
        (s, (Y'.toFaceIndex.obj g'.i).top)
          (w.1, cast (congrArg Y'.toFaceIndex.cell h').symm w.2) =
        (Y.toFaceIndex.incl g.i s w.1, w.2) := Prod.ext rfl h1
    rw [h3] at h2
    refine h2.trans (congrArg (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ) ?_)
    have h4 := cellMap_prod_right μ (Y.toFaceIndex.child g.i s) _ _ h' w.1 w.2
    refine (congrArg _ h4).trans ?_
    rw [hE₀, plOfEq_apply, cast_cast]
    rfl
  have hM : Function.Injective ((Y.toFaceIndex.obj g.i).prod (Y'.toFaceIndex.obj g'.i)).emb :=
    prod_emb_injective (obj_emb_injective Y g.i) (obj_emb_injective Y' g'.i)
  have hN : Function.Injective
      ((Y.toFaceIndex.obj (Y.toFaceIndex.child g.i s)).prod (Y'.toFaceIndex.obj g'.i)).emb :=
    prod_emb_injective (obj_emb_injective Y _) (obj_emb_injective Y' g'.i)
  have key : (faceOr Z.toFaceIndex (μ.toFun (g.i, g'.i)) σ).comp (extOr μ hμ g.i g'.i) =
      (orLift (transport E₀ hN (obj_emb_injective Z _)) (transport_neg _ _ _)).comp
        ((prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child g.i s)) (Y'.toFaceIndex.obj g'.i)).comp
          (TensorProduct.map (faceOr Y.toFaceIndex g.i s) LinearMap.id)) := by
    refine TensorProduct.ext ?_
    refine orMod_hom_ext _ _ fun ε => orMod_hom_ext _ _ fun ε' => ?_
    obtain ⟨εs, hεs, -⟩ := hF Y g.i s hs ε
    obtain ⟨εp, hεp, -⟩ :=
      hP _ _ (Y.valid.1 g.i) (Y'.valid.1 g'.i) ε ε'
    obtain ⟨η, hη, -⟩ :=
      hP _ _ (Y.valid.1 (Y.toFaceIndex.child g.i s)) (Y'.valid.1 g'.i) εs ε'
    have hfo := hW.2.1 Y Y' g.i g'.i s hs ε ε' εs εp η hεs hεp hη
    have htr := isFaceOrientation_transport (extEquiv μ hμ g.i g'.i) hM (obj_emb_injective Z _)
      E₀ hN (obj_emb_injective Z _) (fun w => (Y.toFaceIndex.incl g.i s w.1, w.2))
      (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ) hcomm εp η hfo
    show faceOr Z.toFaceIndex (μ.toFun (g.i, g'.i)) σ
        (orLift (transport (extEquiv μ hμ g.i g'.i) hM (obj_emb_injective Z _))
          (transport_neg _ _ _)
          (prodOr _ _ (OrMod.gen ε ⊗ₜ OrMod.gen ε'))) =
      orLift (transport E₀ hN (obj_emb_injective Z _)) (transport_neg _ _ _)
        (prodOr _ _ (faceOr Y.toFaceIndex g.i s (OrMod.gen ε) ⊗ₜ OrMod.gen ε'))
    rw [prodOr_gen (hP _ _ (Y.valid.1 g.i) (Y'.valid.1 g'.i)) _ _ _ hεp, orLift_gen,
      faceOr_gen hF Y g.i s hs ε εs hεs,
      prodOr_gen (hP _ _ (Y.valid.1 _) (Y'.valid.1 g'.i)) _ _ _ hη, orLift_gen]
    exact faceOr_gen hF Z _ σ hz _ _ htr
  have h5 : faceOr Z.toFaceIndex (μ.toFun (g.i, g'.i)) σ (extOr μ hμ g.i g'.i (x ⊗ₜ x')) =
      orLift (transport E₀ hN (obj_emb_injective Z _)) (transport_neg _ _ _)
        (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child g.i s)) (Y'.toFaceIndex.obj g'.i)
          (faceOr Y.toFaceIndex g.i s x ⊗ₜ x')) :=
    LinearMap.congr_fun key (x ⊗ₜ x')
  refine (congrArg (augGen n (vface (extG μ hμ g g') σ)) h5).trans ?_
  refine augGen_transport_member hi hN E n (extK g.k g'.k) (vface (extG μ hμ g g') σ).f
    (extG μ hμ (vface g s) g').f (fun u v => ?_) (vface (extG μ hμ g g') σ).cont
    (extG μ hμ (vface g s) g').cont _
  set w := (μ.cellMap (Y.toFaceIndex.child g.i s, g'.i)).symm
    (cast (congrArg Z.toFaceIndex.cell hi) u) with hw
  have h6 : (μ.cellMap (g.i, g'.i)).symm (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ u) =
      (Y.toFaceIndex.incl g.i s (Prod.fst (α := (Y.toFaceIndex.obj _).space)
          (β := (Y'.toFaceIndex.obj g'.i).space) w),
        Prod.snd (α := (Y.toFaceIndex.obj (Y.toFaceIndex.child g.i s)).space)
          (β := (Y'.toFaceIndex.obj g'.i).space) w) := by
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (hcomm w).symm
    refine congrArg _ ?_
    rw [hE₀, plOfEq_apply]
    show u = cast _ (μ.cellMap (Y.toFaceIndex.child g.i s, g'.i) w)
    erw [hw, Equiv.apply_symm_apply, cast_cast, cast_eq]
  show (g.f ((((μ.cellMap (g.i, g'.i)).symm
          (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ u))).1, fun a => v (toLex (Sum.inl a))),
      g'.f ((((μ.cellMap (g.i, g'.i)).symm
          (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ u))).2, fun b => v (toLex (Sum.inr b)))) =
    (g.f (Y.toFaceIndex.incl g.i s w.1, fun a => v (toLex (Sum.inl a))),
      g'.f (w.2, fun b => v (toLex (Sum.inr b))))
  rw [h6]

/-- The face `M × s'` of `Z`. -/
private theorem diff_term_right (hF : FaceOrientationWellPosed) (hP : ProductOrientationWellPosed)
    (hW : ProductFaceWellPosed) (n : ℕ) (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X')
    (x : AugmentedOr Y A X g) (x' : AugmentedOr Y' B X' g') (s' : Y'.toFaceIndex.face g'.i)
    (hs : Codim1 Y' g'.i s')
    (hz : Codim1 Z (extG μ hμ g g').i
      (μ.stratMap (g.i, g'.i) ((Y.toFaceIndex.obj g.i).top, s'))) :
    augGen n (vface (extG μ hμ g g')
          (μ.stratMap (g.i, g'.i) ((Y.toFaceIndex.obj g.i).top, s')))
        (faceOr Z.toFaceIndex (extG μ hμ g g').i
          (μ.stratMap (g.i, g'.i) ((Y.toFaceIndex.obj g.i).top, s'))
          (extOr μ hμ g.i g'.i (x ⊗ₜ x'))) =
      (-1 : ℤ) ^ (Y.toFaceIndex.obj g.i).topDim •
        augGen n (extG μ hμ g (vface g' s'))
          (extOr μ hμ g.i (Y'.toFaceIndex.child g'.i s')
            (x ⊗ₜ faceOr Y'.toFaceIndex g'.i s' x')) := by
  obtain ⟨h, hincl, _⟩ := hμ.2 (g.i, g'.i) ((Y.toFaceIndex.obj g.i).top, s')
  obtain ⟨h', htop, _⟩ := Y.strict.1 g.i _ (isMax_top Y g.i)
  have hi : Z.toFaceIndex.child (μ.toFun (g.i, g'.i))
        (μ.stratMap (g.i, g'.i) ((Y.toFaceIndex.obj g.i).top, s')) =
      μ.toFun (g.i, Y'.toFaceIndex.child g'.i s') :=
    h.trans (congrArg (fun j => μ.toFun (j, Y'.toFaceIndex.child g'.i s')) h')
  set σ := μ.stratMap (g.i, g'.i) ((Y.toFaceIndex.obj g.i).top, s') with hσ
  set E := extEquiv μ hμ g.i (Y'.toFaceIndex.child g'.i s') with hE
  set E₀ := plOfEq Z.toFaceIndex E hi with hE₀
  have hcomm : ∀ w : (Y.toFaceIndex.obj g.i).space ×
        (Y'.toFaceIndex.obj (Y'.toFaceIndex.child g'.i s')).space,
      μ.cellMap (g.i, g'.i) (w.1, Y'.toFaceIndex.incl g'.i s' w.2) =
        Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ (E₀.toEquiv w) := by
    intro w
    have h1 : Y.toFaceIndex.incl g.i (Y.toFaceIndex.obj g.i).top
        (cast (congrArg Y.toFaceIndex.cell h').symm w.1) = w.1 := by
      rw [htop, cast_cast, cast_eq]
    have h2 := hincl (cast (congrArg Y.toFaceIndex.cell h').symm w.1, w.2)
    have h3 : (Y.toFaceIndex.prod Y'.toFaceIndex).incl (g.i, g'.i)
        ((Y.toFaceIndex.obj g.i).top, s')
          (cast (congrArg Y.toFaceIndex.cell h').symm w.1, w.2) =
        (w.1, Y'.toFaceIndex.incl g'.i s' w.2) := Prod.ext h1 rfl
    rw [h3] at h2
    refine h2.trans (congrArg (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ) ?_)
    have h4 := cellMap_prod_left μ _ _ h' (Y'.toFaceIndex.child g'.i s') w.1 w.2
    refine (congrArg _ h4).trans ?_
    rw [hE₀, plOfEq_apply, cast_cast]
    rfl
  have hM : Function.Injective ((Y.toFaceIndex.obj g.i).prod (Y'.toFaceIndex.obj g'.i)).emb :=
    prod_emb_injective (obj_emb_injective Y g.i) (obj_emb_injective Y' g'.i)
  have hN : Function.Injective
      ((Y.toFaceIndex.obj g.i).prod (Y'.toFaceIndex.obj (Y'.toFaceIndex.child g'.i s'))).emb :=
    prod_emb_injective (obj_emb_injective Y g.i) (obj_emb_injective Y' _)
  have key : (faceOr Z.toFaceIndex (μ.toFun (g.i, g'.i)) σ).comp (extOr μ hμ g.i g'.i) =
      (-1 : ℤ) ^ (Y.toFaceIndex.obj g.i).topDim •
        (orLift (transport E₀ hN (obj_emb_injective Z _)) (transport_neg _ _ _)).comp
          ((prodOr (Y.toFaceIndex.obj g.i)
            (Y'.toFaceIndex.obj (Y'.toFaceIndex.child g'.i s'))).comp
            (TensorProduct.map LinearMap.id (faceOr Y'.toFaceIndex g'.i s'))) := by
    refine TensorProduct.ext ?_
    refine orMod_hom_ext _ _ fun ε => orMod_hom_ext _ _ fun ε' => ?_
    obtain ⟨εs, hεs, -⟩ := hF Y' g'.i s' hs ε'
    obtain ⟨εp, hεp, -⟩ :=
      hP _ _ (Y.valid.1 g.i) (Y'.valid.1 g'.i) ε ε'
    obtain ⟨η, hη, -⟩ :=
      hP _ _ (Y.valid.1 g.i) (Y'.valid.1 (Y'.toFaceIndex.child g'.i s')) ε εs
    have hfo := hW.2.2 Y Y' g.i g'.i s' hs ε ε' εs εp η hεs hεp hη
    have htr := isFaceOrientation_transport (extEquiv μ hμ g.i g'.i) hM (obj_emb_injective Z _)
      E₀ hN (obj_emb_injective Z _) (fun w => (w.1, Y'.toFaceIndex.incl g'.i s' w.2))
      (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ) hcomm εp _ hfo
    show faceOr Z.toFaceIndex (μ.toFun (g.i, g'.i)) σ
        (orLift (transport (extEquiv μ hμ g.i g'.i) hM (obj_emb_injective Z _))
          (transport_neg _ _ _)
          (prodOr _ _ (OrMod.gen ε ⊗ₜ OrMod.gen ε'))) =
      (-1 : ℤ) ^ (Y.toFaceIndex.obj g.i).topDim •
        orLift (transport E₀ hN (obj_emb_injective Z _)) (transport_neg _ _ _)
          (prodOr _ _ (OrMod.gen ε ⊗ₜ faceOr Y'.toFaceIndex g'.i s' (OrMod.gen ε')))
    rw [prodOr_gen (hP _ _ (Y.valid.1 g.i) (Y'.valid.1 g'.i)) _ _ _ hεp, orLift_gen,
      faceOr_gen hF Y' g'.i s' hs ε' εs hεs,
      prodOr_gen (hP _ _ (Y.valid.1 g.i) (Y'.valid.1 _)) _ _ _ hη, orLift_gen,
      faceOr_gen hF Z _ σ hz _ _ htr]
    by_cases he : Even (Y.toFaceIndex.obj g.i).topDim
    · rw [if_pos he, he.neg_one_pow, one_smul]
    · rw [if_neg he, (Nat.not_even_iff_odd.1 he).neg_one_pow, neg_one_smul, transport_neg,
        orMod_gen_neg]
  have h5 : faceOr Z.toFaceIndex (μ.toFun (g.i, g'.i)) σ (extOr μ hμ g.i g'.i (x ⊗ₜ x')) =
      (-1 : ℤ) ^ (Y.toFaceIndex.obj g.i).topDim •
        orLift (transport E₀ hN (obj_emb_injective Z _)) (transport_neg _ _ _)
          (prodOr (Y.toFaceIndex.obj g.i)
            (Y'.toFaceIndex.obj (Y'.toFaceIndex.child g'.i s'))
            (x ⊗ₜ faceOr Y'.toFaceIndex g'.i s' x')) :=
    LinearMap.congr_fun key (x ⊗ₜ x')
  refine (congrArg (augGen n (vface (extG μ hμ g g') σ)) h5).trans ?_
  refine (map_smul _ _ _).trans ?_
  refine congrArg (fun t => (-1 : ℤ) ^ (Y.toFaceIndex.obj g.i).topDim • t) ?_
  refine augGen_transport_member hi hN E n (extK g.k g'.k) (vface (extG μ hμ g g') σ).f
    (extG μ hμ g (vface g' s')).f (fun u v => ?_) (vface (extG μ hμ g g') σ).cont
    (extG μ hμ g (vface g' s')).cont _
  set w := (μ.cellMap (g.i, Y'.toFaceIndex.child g'.i s')).symm
    (cast (congrArg Z.toFaceIndex.cell hi) u) with hw
  have h6 : (μ.cellMap (g.i, g'.i)).symm (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ u) =
      (Prod.fst (α := (Y.toFaceIndex.obj g.i).space)
          (β := (Y'.toFaceIndex.obj (Y'.toFaceIndex.child g'.i s')).space) w,
        Y'.toFaceIndex.incl g'.i s' (Prod.snd (α := (Y.toFaceIndex.obj g.i).space)
          (β := (Y'.toFaceIndex.obj (Y'.toFaceIndex.child g'.i s')).space) w)) := by
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (hcomm w).symm
    refine congrArg _ ?_
    rw [hE₀, plOfEq_apply]
    show u = cast _ (μ.cellMap (g.i, Y'.toFaceIndex.child g'.i s') w)
    erw [hw, Equiv.apply_symm_apply, cast_cast, cast_eq]
  show (g.f ((((μ.cellMap (g.i, g'.i)).symm
          (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ u))).1, fun a => v (toLex (Sum.inl a))),
      g'.f ((((μ.cellMap (g.i, g'.i)).symm
          (Z.toFaceIndex.incl (μ.toFun (g.i, g'.i)) σ u))).2, fun b => v (toLex (Sum.inr b)))) =
    (g.f (w.1, fun a => v (toLex (Sum.inl a))),
      g'.f (Y'.toFaceIndex.incl g'.i s' w.2, fun b => v (toLex (Sum.inr b))))
  rw [h6]

/-- The codimension-one faces of a product of generators. -/
theorem augmentedDiff_extGen (hF : FaceOrientationWellPosed) (hP : ProductOrientationWellPosed)
    (hW : ProductFaceWellPosed) (n : ℕ) (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X')
    (x : AugmentedOr Y A X g) (x' : AugmentedOr Y' B X' g')
    [Fintype (Y.toFaceIndex.face g.i)] [Fintype (Y'.toFaceIndex.face g'.i)] :
    augmentedDiff Z (A ⊕ₗ B) (X × X') n (extGen μ hμ (n + 1) g g' (x ⊗ₜ x')) =
      (∑ s : Y.toFaceIndex.face g.i,
        if Codim1 Y g.i s then
          extGen μ hμ n (vface g s) g' (faceOr Y.toFaceIndex g.i s x ⊗ₜ x') else 0) +
      (-1 : ℤ) ^ (AugmentedGen.degree Y A g) •
        ∑ s' : Y'.toFaceIndex.face g'.i,
          if Codim1 Y' g'.i s' then
            extGen μ hμ n g (vface g' s') (x ⊗ₜ faceOr Y'.toFaceIndex g'.i s' x') else 0 := by
  letI := Fintype.ofFinite (Z.toFaceIndex.face (μ.toFun (g.i, g'.i)))
  letI : Fintype (Z.toFaceIndex.face (extG μ hμ g g').i) := this
  rw [extGen_apply, map_smul, augmentedDiff_augGen]
  have hcod : ∀ (s : Y.toFaceIndex.face g.i) (s' : Y'.toFaceIndex.face g'.i),
      Codim1 Z (extG μ hμ g g').i (μ.stratMap (g.i, g'.i) (s, s')) ↔
        (Y.toFaceIndex.obj g.i).dim s + (Y'.toFaceIndex.obj g'.i).dim s' + 1 =
          (Y.toFaceIndex.obj g.i).topDim + (Y'.toFaceIndex.obj g'.i).topDim := by
    intro s s'
    have h1 : (Z.toFaceIndex.obj (μ.toFun (g.i, g'.i))).dim (μ.stratMap (g.i, g'.i) (s, s')) =
        (Y.toFaceIndex.obj g.i).dim s + (Y'.toFaceIndex.obj g'.i).dim s' :=
      (hμ.1 (g.i, g'.i)).2.2.2 (s, s')
    unfold Codim1
    show (Z.toFaceIndex.obj (Z.toFaceIndex.child (μ.toFun (g.i, g'.i))
        (μ.stratMap (g.i, g'.i) (s, s')))).topDim + 1 =
        (Z.toFaceIndex.obj (μ.toFun (g.i, g'.i))).topDim ↔ _
    rw [topDim_child, h1, topDim_ext μ hμ]
  have hcY : ∀ s, Codim1 Y g.i s ↔
      (Y.toFaceIndex.obj g.i).dim s + 1 = (Y.toFaceIndex.obj g.i).topDim := by
    intro s
    unfold Codim1
    rw [topDim_child]
  have hcY' : ∀ s', Codim1 Y' g'.i s' ↔
      (Y'.toFaceIndex.obj g'.i).dim s' + 1 = (Y'.toFaceIndex.obj g'.i).topDim := by
    intro s'
    unfold Codim1
    rw [topDim_child]
  have hsum : (∑ p : Y.toFaceIndex.face g.i × Y'.toFaceIndex.face g'.i,
      if Codim1 Z (extG μ hμ g g').i (μ.stratMap (g.i, g'.i) p) then
        augGen n (vface (extG μ hμ g g') (μ.stratMap (g.i, g'.i) p))
          (faceOr Z.toFaceIndex (extG μ hμ g g').i (μ.stratMap (g.i, g'.i) p)
            (extOr μ hμ g.i g'.i (x ⊗ₜ x')))
      else (0 : augmentedChain Z (A ⊕ₗ B) (X × X') n)) =
      (∑ s : Y.toFaceIndex.face g.i,
        if Codim1 Y g.i s then
          augGen n (extG μ hμ (vface g s) g')
            (extOr μ hμ (Y.toFaceIndex.child g.i s) g'.i (faceOr Y.toFaceIndex g.i s x ⊗ₜ x'))
        else 0) +
      (-1 : ℤ) ^ (Y.toFaceIndex.obj g.i).topDim •
        ∑ s' : Y'.toFaceIndex.face g'.i,
          if Codim1 Y' g'.i s' then
            augGen n (extG μ hμ g (vface g' s'))
              (extOr μ hμ g.i (Y'.toFaceIndex.child g'.i s')
                (x ⊗ₜ faceOr Y'.toFaceIndex g'.i s' x'))
          else 0 := by
    have hpt : ∀ (s : Y.toFaceIndex.face g.i) (s' : Y'.toFaceIndex.face g'.i),
        (if Codim1 Z (extG μ hμ g g').i (μ.stratMap (g.i, g'.i) (s, s')) then
          augGen n (vface (extG μ hμ g g') (μ.stratMap (g.i, g'.i) (s, s')))
            (faceOr Z.toFaceIndex (extG μ hμ g g').i (μ.stratMap (g.i, g'.i) (s, s'))
              (extOr μ hμ g.i g'.i (x ⊗ₜ x')))
        else (0 : augmentedChain Z (A ⊕ₗ B) (X × X') n)) =
        (if s' = (Y'.toFaceIndex.obj g'.i).top then
          (if Codim1 Y g.i s then
            augGen n (extG μ hμ (vface g s) g')
              (extOr μ hμ (Y.toFaceIndex.child g.i s) g'.i
                (faceOr Y.toFaceIndex g.i s x ⊗ₜ x'))
          else 0) else 0) +
        (if s = (Y.toFaceIndex.obj g.i).top then
          (if Codim1 Y' g'.i s' then
            (-1 : ℤ) ^ (Y.toFaceIndex.obj g.i).topDim •
              augGen n (extG μ hμ g (vface g' s'))
                (extOr μ hμ g.i (Y'.toFaceIndex.child g'.i s')
                  (x ⊗ₜ faceOr Y'.toFaceIndex g'.i s' x'))
          else 0) else 0) := by
      intro s s'
      by_cases hz : Codim1 Z (extG μ hμ g g').i (μ.stratMap (g.i, g'.i) (s, s'))
      · rw [if_pos hz]
        rcases hW.1 Y Y' g.i g'.i s s' ((hcod s s').1 hz) with ⟨h1, rfl⟩ | ⟨rfl, h1⟩
        · have hs : Codim1 Y g.i s := (hcY s).2 h1
          have hne : s ≠ (Y.toFaceIndex.obj g.i).top := fun h => not_codim1_top Y g.i (h ▸ hs)
          rw [if_pos rfl, if_pos hs, if_neg hne, add_zero]
          exact diff_term_left μ hμ hF hP hW n g g' x x' s hs hz
        · have hs : Codim1 Y' g'.i s' := (hcY' s').2 h1
          have hne : s' ≠ (Y'.toFaceIndex.obj g'.i).top := fun h =>
            not_codim1_top Y' g'.i (h ▸ hs)
          rw [if_neg hne, zero_add, if_pos rfl, if_pos hs]
          exact diff_term_right μ hμ hF hP hW n g g' x x' s' hs hz
      · rw [if_neg hz]
        have z1 : (if s' = (Y'.toFaceIndex.obj g'.i).top then
            (if Codim1 Y g.i s then
              augGen n (extG μ hμ (vface g s) g')
                (extOr μ hμ (Y.toFaceIndex.child g.i s) g'.i
                  (faceOr Y.toFaceIndex g.i s x ⊗ₜ x'))
            else 0) else (0 : augmentedChain Z (A ⊕ₗ B) (X × X') n)) = 0 := by
          split_ifs with h1 h2
          · refine absurd ((hcod s s').2 ?_) hz
            have h3 := (hcY s).1 h2
            rw [h1]
            show _ + (Y'.toFaceIndex.obj g'.i).topDim + 1 = _
            omega
          · rfl
          · rfl
        have z2 : (if s = (Y.toFaceIndex.obj g.i).top then
            (if Codim1 Y' g'.i s' then
              (-1 : ℤ) ^ (Y.toFaceIndex.obj g.i).topDim •
                augGen n (extG μ hμ g (vface g' s'))
                  (extOr μ hμ g.i (Y'.toFaceIndex.child g'.i s')
                    (x ⊗ₜ faceOr Y'.toFaceIndex g'.i s' x'))
            else 0) else (0 : augmentedChain Z (A ⊕ₗ B) (X × X') n)) = 0 := by
          split_ifs with h1 h2
          · refine absurd ((hcod s s').2 ?_) hz
            have h3 := (hcY' s').1 h2
            rw [h1]
            show (Y.toFaceIndex.obj g.i).topDim + _ + 1 = _
            omega
          · rfl
          · rfl
        rw [z1, z2, add_zero]
    rw [Finset.sum_congr rfl fun p _ => hpt p.1 p.2, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite_eq']
      exact if_pos (Finset.mem_univ _)
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [Finset.sum_ite_eq']
      refine (if_pos (Finset.mem_univ _)).trans ?_
      split_ifs
      · rfl
      · rw [smul_zero]
  -- reindex the faces of the member of `Z` by pairs of faces
  refine (congrArg (fun t => extSign g g' • t)
    ((Equiv.sum_comp (μ.stratMap (g.i, g'.i)).toEquiv _).symm.trans hsum)).trans ?_
  dsimp only
  rw [smul_add, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => ?_) ?_
  · split_ifs
    · rfl
    · rw [smul_zero]
  · rw [smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs with hs
    swap
    · rw [smul_zero, smul_zero]
    rw [extGen_apply, smul_smul]
    refine congrArg (fun t : ℤ => t • augGen n (extG μ hμ g (vface g' s')) _) ?_
    have ht : (Y'.toFaceIndex.obj (Y'.toFaceIndex.child g'.i s')).topDim + 1 =
        (Y'.toFaceIndex.obj g'.i).topDim := hs
    show (-1 : ℤ) ^ (g.k.sum (fun _ n => n) * (Y'.toFaceIndex.obj g'.i).topDim) *
        (-1) ^ (Y.toFaceIndex.obj g.i).topDim =
      (-1) ^ ((Y.toFaceIndex.obj g.i).topDim + g.k.sum (fun _ n => n)) *
        (-1) ^ (g.k.sum (fun _ n => n) *
          (Y'.toFaceIndex.obj (Y'.toFaceIndex.child g'.i s')).topDim)
    simp only [← pow_add]
    congr 1
    rw [← ht]
    ring

private theorem diff_left (p q M : ℕ) (g : AugmentedGen Y A X)
    (hg : AugmentedGen.degree Y A g = p + 1) (x : AugmentedOr Y A X g) (g' : AugmentedGen Y' B X')
    (hg' : AugmentedGen.degree Y' B g' = q) (x' : AugmentedOr Y' B X' g')
    [Fintype (Y.toFaceIndex.face g.i)] :
    extCross μ hμ p q M (augmentedDiff Y A X p (augGen (p + 1) g x)) (augGen q g' x') =
      ∑ s : Y.toFaceIndex.face g.i,
        if Codim1 Y g.i s then
          extGen μ hμ M (vface g s) g' (faceOr Y.toFaceIndex g.i s x ⊗ₜ x') else 0 := by
  rw [augmentedDiff_augGen, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · rw [extCross_augGen]
    · have := degree_vface g s hs
      omega
    · exact hg'
  · rw [map_zero, LinearMap.zero_apply]

private theorem diff_right (p q M : ℕ) (g : AugmentedGen Y A X)
    (hg : AugmentedGen.degree Y A g = p) (x : AugmentedOr Y A X g) (g' : AugmentedGen Y' B X')
    (hg' : AugmentedGen.degree Y' B g' = q + 1) (x' : AugmentedOr Y' B X' g')
    [Fintype (Y'.toFaceIndex.face g'.i)] :
    extCross μ hμ p q M (augGen p g x) (augmentedDiff Y' B X' q (augGen (q + 1) g' x')) =
      ∑ s' : Y'.toFaceIndex.face g'.i,
        if Codim1 Y' g'.i s' then
          extGen μ hμ M g (vface g' s') (x ⊗ₜ faceOr Y'.toFaceIndex g'.i s' x') else 0 := by
  rw [augmentedDiff_augGen, map_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  split_ifs with hs
  · rw [extCross_augGen]
    · exact hg
    · have := degree_vface g' s' hs
      omega
  · rw [map_zero]

/-- A generator of degree zero has no codimension-one faces. -/
theorem sum_codim1_degree_zero {I₀ : Type} {Y₀ : MFSet I₀} {A₀ X₀ P : Type} [TopologicalSpace X₀]
    [AddCommMonoid P] (g : AugmentedGen Y₀ A₀ X₀) (hg : AugmentedGen.degree Y₀ A₀ g = 0)
    [Fintype (Y₀.toFaceIndex.face g.i)] (F : Y₀.toFaceIndex.face g.i → P) :
    (∑ s, if Codim1 Y₀ g.i s then F s else 0) = 0 := by
  refine Finset.sum_eq_zero fun s _ => if_neg fun hs => ?_
  unfold Codim1 at hs
  unfold AugmentedGen.degree augmentedDegree at hg
  omega

/-- **Leibniz rule for the vertical differential** (conditional on the three well-posedness
statements). -/
theorem augmentedDiff_extCross (hF : FaceOrientationWellPosed) (hP : ProductOrientationWellPosed)
    (hW : ProductFaceWellPosed) (p q M : ℕ) (c : augmentedChain Y A X (p + 1))
    (c' : augmentedChain Y' B X' (q + 1)) :
    augmentedDiff Z (A ⊕ₗ B) (X × X') M (extCross μ hμ (p + 1) (q + 1) (M + 1) c c') =
      extCross μ hμ p (q + 1) M (augmentedDiff Y A X p c) c' +
        (-1 : ℤ) ^ (p + 1) • extCross μ hμ (p + 1) q M c (augmentedDiff Y' B X' q c') := by
  have key : (extCross μ hμ (p + 1) (q + 1) (M + 1)).compr₂
        (augmentedDiff Z (A ⊕ₗ B) (X × X') M) =
      (extCross μ hμ p (q + 1) M).comp (augmentedDiff Y A X p) +
        (-1 : ℤ) ^ (p + 1) • (extCross μ hμ (p + 1) q M).compl₂ (augmentedDiff Y' B X' q) := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
    letI := Fintype.ofFinite (Y'.toFaceIndex.face g'.i)
    simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.compl₂_apply]
    rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', augmentedDiff_extGen μ hμ hF hP hW,
      diff_left μ hμ p (q + 1) M g hg x g' hg' x',
      diff_right μ hμ (p + 1) q M g hg x g' hg' x', hg]
  exact LinearMap.congr_fun₂ key c c'

theorem augmentedDiff_extCross_zero_left (hF : FaceOrientationWellPosed)
    (hP : ProductOrientationWellPosed) (hW : ProductFaceWellPosed) (q M : ℕ)
    (c : augmentedChain Y A X 0) (c' : augmentedChain Y' B X' (q + 1)) :
    augmentedDiff Z (A ⊕ₗ B) (X × X') M (extCross μ hμ 0 (q + 1) (M + 1) c c') =
      extCross μ hμ 0 q M c (augmentedDiff Y' B X' q c') := by
  have key : (extCross μ hμ 0 (q + 1) (M + 1)).compr₂ (augmentedDiff Z (A ⊕ₗ B) (X × X') M) =
      (extCross μ hμ 0 q M).compl₂ (augmentedDiff Y' B X' q) := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
    letI := Fintype.ofFinite (Y'.toFaceIndex.face g'.i)
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply]
    rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', augmentedDiff_extGen μ hμ hF hP hW,
      diff_right μ hμ 0 q M g hg x g' hg' x', sum_codim1_degree_zero g hg, hg, zero_add,
      pow_zero, one_smul]
  exact LinearMap.congr_fun₂ key c c'

theorem augmentedDiff_extCross_zero_right (hF : FaceOrientationWellPosed)
    (hP : ProductOrientationWellPosed) (hW : ProductFaceWellPosed) (p M : ℕ)
    (c : augmentedChain Y A X (p + 1)) (c' : augmentedChain Y' B X' 0) :
    augmentedDiff Z (A ⊕ₗ B) (X × X') M (extCross μ hμ (p + 1) 0 (M + 1) c c') =
      extCross μ hμ p 0 M (augmentedDiff Y A X p c) c' := by
  have key : (extCross μ hμ (p + 1) 0 (M + 1)).compr₂ (augmentedDiff Z (A ⊕ₗ B) (X × X') M) =
      (extCross μ hμ p 0 M).comp (augmentedDiff Y A X p) := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
    letI := Fintype.ofFinite (Y'.toFaceIndex.face g'.i)
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply]
    rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', augmentedDiff_extGen μ hμ hF hP hW,
      diff_left μ hμ p 0 M g hg x g' hg' x', sum_codim1_degree_zero g' hg', smul_zero, add_zero]
  exact LinearMap.congr_fun₂ key c c'

theorem augmentedDiff_extCross_zero_zero (hF : FaceOrientationWellPosed)
    (hP : ProductOrientationWellPosed) (hW : ProductFaceWellPosed) (M : ℕ)
    (c : augmentedChain Y A X 0) (c' : augmentedChain Y' B X' 0) :
    augmentedDiff Z (A ⊕ₗ B) (X × X') M (extCross μ hμ 0 0 (M + 1) c c') = 0 := by
  have key : (extCross μ hμ 0 0 (M + 1)).compr₂ (augmentedDiff Z (A ⊕ₗ B) (X × X') M) = 0 := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
    letI := Fintype.ofFinite (Y'.toFaceIndex.face g'.i)
    simp only [LinearMap.compr₂_apply, LinearMap.zero_apply]
    rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', augmentedDiff_extGen μ hμ hF hP hW,
      sum_codim1_degree_zero g hg, sum_codim1_degree_zero g' hg', smul_zero, add_zero]
  exact LinearMap.congr_fun₂ key c c'

end Vertical

/-! ### Products of morphisms -/

section ProductHom

variable {I I' J J' : Type} {Y : FaceIndex I} {Y' : FaceIndex I'} {W : FaceIndex J}
  {W' : FaceIndex J'}

/-- The product of two morphisms. -/
def prodHom (α : W.Hom Y) (β : W'.Hom Y') : (W.prod W').Hom (Y.prod Y') where
  toFun p := (α.toFun p.1, β.toFun p.2)
  cellMap p := Equiv.prodCongr (α.cellMap p.1) (β.cellMap p.2)
  stratMap p :=
    { Equiv.prodCongr (α.stratMap p.1).toEquiv (β.stratMap p.2).toEquiv with
      map_rel_iff' := by
        intro s t
        show (α.stratMap p.1 s.1, β.stratMap p.2 s.2) ≤ (α.stratMap p.1 t.1, β.stratMap p.2 t.2) ↔
          s ≤ t
        simp only [Prod.mk_le_mk, OrderIso.le_iff_le]
        exact Iff.rfl }

theorem prod_cell_cast (Y : FaceIndex I) (Y' : FaceIndex I') {j₁ j₂ : I} {j₁' j₂' : I'}
    (h1 : j₁ = j₂) (h2 : j₁' = j₂') (h : ((j₁, j₁') : I × I') = (j₂, j₂'))
    (u : Y.cell j₁) (v : Y'.cell j₁') :
    cast (congrArg (Y.prod Y').cell h) (u, v) =
      (cast (congrArg Y.cell h1) u, cast (congrArg Y'.cell h2) v) := by
  subst h1
  subst h2
  rfl

theorem prod_face_cast (Y : FaceIndex I) (Y' : FaceIndex I') {j₁ j₂ : I} {j₁' j₂' : I'}
    (h1 : j₁ = j₂) (h2 : j₁' = j₂') (h : ((j₁, j₁') : I × I') = (j₂, j₂'))
    (u : Y.face j₁) (v : Y'.face j₁') :
    cast (congrArg (Y.prod Y').face h) (u, v) =
      (cast (congrArg Y.face h1) u, cast (congrArg Y'.face h2) v) := by
  subst h1
  subst h2
  rfl

theorem valid_prodHom (α : W.Hom Y) (β : W'.Hom Y') (hα : α.Valid) (hβ : β.Valid) :
    (prodHom α β).Valid := by
  refine ⟨fun p => ⟨IsPLMap.prod (hα.1 p.1).1 (hβ.1 p.2).1,
    IsPLMap.prod (hα.1 p.1).2.1 (hβ.1 p.2).2.1,
    fun x => Prod.ext ((hα.1 p.1).2.2.1 x.1) ((hβ.1 p.2).2.2.1 x.2),
    fun s => congrArg₂ (· + ·) ((hα.1 p.1).2.2.2 s.1) ((hβ.1 p.2).2.2.2 s.2)⟩, fun p s => ?_⟩
  obtain ⟨h1, hc1, ht1⟩ := hα.2 p.1 s.1
  obtain ⟨h2, hc2, ht2⟩ := hβ.2 p.2 s.2
  refine ⟨Prod.ext h1 h2, fun x => ?_, fun t => ?_⟩
  · have e := prod_cell_cast Y Y' h1.symm h2.symm (Prod.ext h1 h2).symm
      (α.cellMap (W.child p.1 s.1) x.1) (β.cellMap (W'.child p.2 s.2) x.2)
    refine Eq.trans ?_ (congrArg ((Y.prod Y').incl ((prodHom α β).toFun p)
      ((prodHom α β).stratMap p s)) e).symm
    exact Prod.ext (hc1 x.1) (hc2 x.2)
  · have e := prod_face_cast Y Y' h1.symm h2.symm (Prod.ext h1 h2).symm
      (α.stratMap (W.child p.1 s.1) t.1) (β.stratMap (W'.child p.2 s.2) t.2)
    refine Eq.trans ?_ (congrArg ((Y.prod Y').parentFace ((prodHom α β).toFun p)
      ((prodHom α β).stratMap p s)) e).symm
    exact Prod.ext (ht1 t.1) (ht2 t.2)

end ProductHom

/-! ### Naturality -/

section Natural

variable {I I' K K₂ : Type} {Y : MFSet I} {Y' : MFSet I'} {Z : MFSet K} {Z₂ : MFSet K₂}
  {A B X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  (μ : (Y.toFaceIndex.prod Y'.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

/-- **Naturality in the target MF-set.** -/
theorem augmentedPush_extCross (ψ : Z.toFaceIndex.Hom Z₂.toFaceIndex) (hψ : ψ.Valid)
    (p q n : ℕ) (c : augmentedChain Y A X p) (c' : augmentedChain Y' B X' q) :
    augmentedPush Z Z₂ (A ⊕ₗ B) (X × X') (X × X') ψ id n (extCross μ hμ p q n c c') =
      extCross (ψ.comp μ) (valid_comp hψ hμ) p q n c c' := by
  have key : (extCross μ hμ p q n (A := A) (B := B) (X := X) (X' := X')).compr₂
        (augmentedPush Z Z₂ (A ⊕ₗ B) (X × X') (X × X') ψ id n) =
      extCross (ψ.comp μ) (valid_comp hψ hμ) p q n := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    rw [LinearMap.compr₂_apply, extCross_augGen μ hμ _ _ _ g hg x g' hg' x',
      extCross_augGen (ψ.comp μ) (valid_comp hψ hμ) _ _ _ g hg x g' hg' x', extGen_apply,
      extGen_apply, map_smul]
    refine congrArg (fun t => extSign g g' • t) ?_
    have h := augmentedPush_augGen ψ hψ (ContinuousMap.id (X × X')) n (extG μ hμ g g')
      (extOr μ hμ g.i g'.i (x ⊗ₜ x'))
    rw [ContinuousMap.coe_id] at h
    refine h.trans ?_
    have horr : (pushOr ψ hψ (μ.toFun (g.i, g'.i))).comp (extOr μ hμ g.i g'.i) =
        extOr (ψ.comp μ) (valid_comp hψ hμ) g.i g'.i := by
      have e := orLift_transport_trans (extEquiv μ hμ g.i g'.i)
        (cellEquiv ψ hψ (μ.toFun (g.i, g'.i)))
        (prod_emb_injective (obj_emb_injective Y g.i) (obj_emb_injective Y' g'.i))
        (obj_emb_injective Z _) (obj_emb_injective Z₂ _)
      exact ((congrArg (fun f => f.comp (prodOr _ _)) e).trans (LinearMap.comp_assoc _ _ _)).symm
    exact congrArg (augGen n (extG (ψ.comp μ) (valid_comp hψ hμ) g g'))
      (LinearMap.congr_fun horr (x ⊗ₜ x'))
  exact LinearMap.congr_fun₂ key c c'

variable {J J' X₁ X₁' : Type} {W : MFSet J} {W' : MFSet J'} [TopologicalSpace X₁]
  [TopologicalSpace X₁']

/-- **Naturality in the two factors**, for MF-morphisms and maps of spaces. -/
theorem extCross_augmentedPush (α : W.toFaceIndex.Hom Y.toFaceIndex) (hα : α.Valid)
    (β : W'.toFaceIndex.Hom Y'.toFaceIndex) (hβ : β.Valid) (τ : C(X₁, X)) (τ' : C(X₁', X'))
    (p q n : ℕ) (c : augmentedChain W A X₁ p) (c' : augmentedChain W' B X₁' q) :
    extCross μ hμ p q n (augmentedPush W Y A X₁ X α τ p c)
        (augmentedPush W' Y' B X₁' X' β τ' q c') =
      augmentedPush Z Z (A ⊕ₗ B) (X₁ × X₁') (X × X') (FaceIndex.Hom.id Z.toFaceIndex)
        (τ.prodMap τ') n
        (extCross (μ.comp (prodHom α β)) (valid_comp hμ (valid_prodHom α β hα hβ)) p q n c c') := by
  have key : ((extCross μ hμ p q n (A := A) (B := B) (X := X) (X' := X')).comp
        (augmentedPush W Y A X₁ X α τ p)).compl₂ (augmentedPush W' Y' B X₁' X' β τ' q) =
      (extCross (μ.comp (prodHom α β)) (valid_comp hμ (valid_prodHom α β hα hβ)) p q n).compr₂
        (augmentedPush Z Z (A ⊕ₗ B) (X₁ × X₁') (X × X') (FaceIndex.Hom.id Z.toFaceIndex)
          (τ.prodMap τ') n) := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    rw [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.compr₂_apply,
      augmentedPush_augGen α hα, augmentedPush_augGen β hβ,
      extCross_augGen μ hμ _ _ _ (pushG α hα τ g) (by rw [degree_pushG]; exact hg) _
        (pushG β hβ τ' g') (by rw [degree_pushG]; exact hg'),
      extCross_augGen _ _ _ _ _ g hg x g' hg' x', extGen_apply, extGen_apply, map_smul,
      augmentedPush_augGen (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z), pushOr_id]
    have hsign : extSign (pushG α hα τ g) (pushG β hβ τ' g') = extSign g g' := by
      show (-1 : ℤ) ^ (g.k.sum (fun _ n => n) *
          (Y'.toFaceIndex.obj (β.toFun g'.i)).topDim) =
        (-1) ^ (g.k.sum (fun _ n => n) * (W'.toFaceIndex.obj g'.i).topDim)
      rw [topDim_toFun β hβ]
    rw [hsign]
    refine congrArg (fun t => extSign g g' • t) ?_
    have horr : (extOr μ hμ (α.toFun g.i) (β.toFun g'.i)).comp
          (TensorProduct.map (pushOr α hα g.i) (pushOr β hβ g'.i)) =
        extOr (μ.comp (prodHom α β)) (valid_comp hμ (valid_prodHom α β hα hβ)) g.i g'.i := by
      have hW : Function.Injective
          ((W.toFaceIndex.obj g.i).prod (W'.toFaceIndex.obj g'.i)).emb :=
        prod_emb_injective (obj_emb_injective W g.i) (obj_emb_injective W' g'.i)
      have hY : Function.Injective
          ((Y.toFaceIndex.obj (α.toFun g.i)).prod (Y'.toFaceIndex.obj (β.toFun g'.i))).emb :=
        prod_emb_injective (obj_emb_injective Y _) (obj_emb_injective Y' _)
      have e1 := prodOr_transport (cellEquiv α hα g.i) (cellEquiv β hβ g'.i)
        (obj_emb_injective W g.i) (obj_emb_injective W' g'.i) (obj_emb_injective Y _)
        (obj_emb_injective Y' _)
      have e2 := orLift_transport_trans
        (prodEquiv (cellEquiv α hα g.i) (cellEquiv β hβ g'.i))
        (extEquiv μ hμ (α.toFun g.i) (β.toFun g'.i)) hW hY (obj_emb_injective Z _)
      refine (LinearMap.comp_assoc _ _ _).trans ?_
      refine (congrArg (fun f => LinearMap.comp (orLift (transport
        (extEquiv μ hμ (α.toFun g.i) (β.toFun g'.i)) hY (obj_emb_injective Z _))
        (transport_neg _ _ _)) f) e1.symm).trans ?_
      refine (LinearMap.comp_assoc _ _ _).symm.trans ?_
      exact (congrArg (fun f => f.comp (prodOr _ _)) e2).symm
    exact congrArg (augGen n (extG μ hμ (pushG α hα τ g) (pushG β hβ τ' g')))
      (LinearMap.congr_fun horr (x ⊗ₜ x'))
  exact LinearMap.congr_fun₂ key c c'

end Natural

end ImplicitAtlas.Full.EQ.MFChainOps

end

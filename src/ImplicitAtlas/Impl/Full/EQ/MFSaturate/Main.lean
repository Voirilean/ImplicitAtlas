import ImplicitAtlas.Impl.Full.EQ.MFSaturate.Good

/-!
# Every MF-set embeds in a saturated MF-set (Pardon §8.7, after Def. 8.7.6)

The saturation is the union of all rounds.  A filling of a PL manifold with cells by members of
the union uses finitely many faces, hence lives in a finite round; after replacing the manifold
by an isomorphic `Shape`, the next round contains it.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSat

variable {I : Type}

/-! ### The saturated MF-set and the embedding -/

/-- The saturation of an MF-set. -/
def satMF (Y : MFSet I) : MFSet (omega Y).Idx where
  toFaceIndex := (omega Y).toFaceIndex
  valid := ⟨fun j => good_omega.cells j.1 j.2, fun j s => good_omega.ident j.1 j.2 s⟩
  strict := good_omega.strict

/-- The inclusion of the original MF-set. -/
def satHom (Y : MFSet I) : Y.toFaceIndex.Hom (satMF Y).toFaceIndex where
  toFun i := ⟨.inl i, ⟨0, ()⟩⟩
  cellMap _ := Equiv.refl _
  stratMap _ := OrderIso.refl _

theorem satHom_valid (Y : MFSet I) : (satHom Y).Valid := by
  refine ⟨fun i => ⟨?_, ?_, fun _ => rfl, fun _ => rfl⟩,
    fun i s => ⟨rfl, fun _ => rfl, fun _ => rfl⟩⟩
  · exact isPLMap_emb (Y.valid.1 i)
  · exact isPLMap_emb (Y.valid.1 i)

theorem satHom_injective (Y : MFSet I) : Function.Injective (satHom Y).toFun :=
  fun _ _ h => Sum.inl.inj (congrArg Sigma.fst h)

/-! ### Fillings live in a finite round -/

variable {Y : MFSet I}

/-- A filling by members of round `N`, as a filling by members of the union. -/
def push (N : ℕ) {M : PLCellsData} (G : BoundaryFilling (level Y N).toFaceIndex M) :
    BoundaryFilling (omega Y).toFaceIndex M where
  idx s h := ⟨(G.idx s h).1, toNew N _ (G.idx s h).2⟩
  incl s h := G.incl s h
  parentFace s h := G.parentFace s h

theorem toNew_idx_injective (N : ℕ) : Function.Injective
    (fun j : (level Y N).Idx => (⟨j.1, toNew N j.1 j.2⟩ : (omega Y).Idx)) := by
  rintro ⟨k, w⟩ ⟨k', w'⟩ h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  exact congrArg _ (toNew_injective N k (eq_of_heq h2))

theorem exists_filling_level {M : PLCellsData} [Finite M.S]
    (F : BoundaryFilling (omega Y).toFaceIndex M) :
    ∃ N, ∃ G : BoundaryFilling (level Y N).toFaceIndex M, F = push N G := by
  classical
  obtain ⟨idx, incl, pf⟩ := F
  have := Fintype.ofFinite M.S
  obtain ⟨N, hN⟩ : ∃ N, ∀ a (h : M.dim a < M.topDim), (idx a h).2.1 ≤ N := by
    refine ⟨Finset.univ.sup fun a : M.S =>
      if h : M.dim a < M.topDim then (idx a h).2.1 else 0, fun a h => ?_⟩
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ a))
    simp only [dif_pos h, le_refl]
  have hj : ∀ a (h : M.dim a < M.topDim), ∃ j : (level Y N).Idx,
      (⟨j.1, toNew N j.1 j.2⟩ : (omega Y).Idx) = idx a h := by
    intro a h
    obtain ⟨w, hw⟩ := exists_lift (hN a h) (idx a h).1 (idx a h).2.2
    exact ⟨⟨(idx a h).1, w⟩, by rw [hw]; rfl⟩
  choose j hj using hj
  have e : idx = fun a h => (⟨(j a h).1, toNew N _ (j a h).2⟩ : (omega Y).Idx) := by
    funext a h
    exact (hj a h).symm
  subst e
  exact ⟨N, ⟨j, incl, pf⟩, rfl⟩

theorem push_strict {N : ℕ} {M : PLCellsData} (G : BoundaryFilling (level Y N).toFaceIndex M)
    (hG : (push N G).Strict) : G.Strict := by
  intro s h t
  obtain ⟨h', e, hi, hp⟩ := hG s h t
  refine ⟨h', ?_⟩
  have H : ∀ d : Datum Y (omega Y).Mem (G.idx s h).1,
      d = ((level Y N).face (G.idx s h) t).map (toNew N) →
      ∀ e : (⟨(G.idx (G.parentFace s h t) h').1,
          toNew N _ (G.idx (G.parentFace s h t) h').2⟩ : (omega Y).Idx) = ⟨d.key, d.mem⟩,
      (∀ x, G.incl (G.parentFace s h t) h' x = G.incl s h (d.incl
        (cast (congrArg (fun j : (omega Y).Idx => (keyObj Y j.1).space) e) x))) →
      (∀ u, G.parentFace (G.parentFace s h t) h' u = G.parentFace s h (d.parent
        (cast (congrArg (fun j : (omega Y).Idx => (keyObj Y j.1).S) e) u))) →
      ∃ e₀ : G.idx (G.parentFace s h t) h' = (level Y N).toFaceIndex.child (G.idx s h) t,
        (∀ x, G.incl (G.parentFace s h t) h' x =
          G.incl s h ((level Y N).toFaceIndex.incl (G.idx s h) t
            (cast (congrArg (level Y N).toFaceIndex.cell e₀) x))) ∧
        ∀ u, G.parentFace (G.parentFace s h t) h' u =
          G.parentFace s h ((level Y N).toFaceIndex.parentFace (G.idx s h) t
            (cast (congrArg (level Y N).toFaceIndex.face e₀) u)) := by
    rintro d rfl e hi hp
    exact ⟨toNew_idx_injective N e, hi, hp⟩
  exact H _ (isEmb_toNew N _ _ t) e hi hp

/-! ### Replacing a manifold with cells by a shape -/

/-- The shape of a manifold with cells, with strata numbered by `ε`. -/
def reShape (M : PLCellsData) (hinj : Function.Injective M.emb) {n : ℕ} (ε : M.S ≃ Fin n) :
    Shape where
  amb := M.amb
  pts := range M.emb
  card := n
  order := PartialOrder.lift ε.symm ε.symm.injective
  strat p := ε (M.strat ((Equiv.ofInjective M.emb hinj).symm p))
  dim a := M.dim (ε.symm a)
  top := ε M.top

section reShape

variable (M : PLCellsData) (hinj : Function.Injective M.emb) {n : ℕ} (ε : M.S ≃ Fin n)

/-- The points of the shape. -/
def reShapePoint : M.space ≃ (reShape M hinj ε).cell.space := Equiv.ofInjective M.emb hinj

/-- The strata of the shape. -/
def reShapeStrat : M.S ≃o (reShape M hinj ε).cell.S :=
  { ε with
    map_rel_iff' := fun {a b} => by
      show ε.symm (ε a) ≤ ε.symm (ε b) ↔ a ≤ b
      rw [ε.symm_apply_apply, ε.symm_apply_apply] }

theorem reShape_topDim : (reShape M hinj ε).cell.topDim = M.topDim :=
  congrArg M.dim (ε.symm_apply_apply _)

theorem reShape_emb_symm (p : (reShape M hinj ε).cell.space) :
    M.emb ((reShapePoint M hinj ε).symm p) = (reShape M hinj ε).cell.emb p :=
  Equiv.apply_ofInjective_symm hinj p

theorem reShape_strat_le (p : (reShape M hinj ε).cell.space) (a : Fin n) :
    (reShape M hinj ε).cell.strat p ≤ (show (reShape M hinj ε).cell.S from a) ↔
      M.strat ((reShapePoint M hinj ε).symm p) ≤ ε.symm a := by
  show ε.symm (ε (M.strat ((reShapePoint M hinj ε).symm p))) ≤ ε.symm a ↔ _
  rw [ε.symm_apply_apply]

theorem reShape_image_closedFace (a : Fin n) :
    (reShape M hinj ε).cell.emb '' (reShape M hinj ε).cell.closedFace a =
      M.emb '' M.closedFace (ε.symm a) := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (reShape_strat_le M hinj ε p a).1 hp, reShape_emb_symm M hinj ε p⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨reShapePoint M hinj ε x, (reShape_strat_le M hinj ε _ a).2 ?_, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hx

theorem reShape_isPLCells (hM : M.IsPLCells) : (reShape M hinj ε).cell.IsPLCells := by
  refine ⟨Subtype.val_injective, inferInstanceAs (Finite (Fin n)), ?_, ?_, ?_⟩
  · intro a
    have hc : Continuous (reShapePoint M hinj ε).symm := by
      refine continuous_induced_rng.2 ?_
      have : M.emb ∘ (reShapePoint M hinj ε).symm = (reShape M hinj ε).cell.emb :=
        funext (reShape_emb_symm M hinj ε)
      rw [this]
      exact continuous_induced_dom
    have : {p | a ≤ (reShape M hinj ε).cell.strat p} =
        (reShapePoint M hinj ε).symm ⁻¹' {x | (reShapeStrat M hinj ε).symm a ≤ M.strat x} := by
      ext p
      show ε.symm a ≤ ε.symm (ε (M.strat ((reShapePoint M hinj ε).symm p))) ↔
        ε.symm a ≤ M.strat ((reShapePoint M hinj ε).symm p)
      rw [ε.symm_apply_apply]
    rw [this]
    exact (hM.2.2.1 _).preimage hc
  · intro a
    show ε.symm a ≤ ε.symm (ε M.top)
    rw [ε.symm_apply_apply]
    exact hM.2.2.2.1 _
  · intro a
    obtain ⟨h1, h2, h3, h4⟩ := hM.2.2.2.2 (ε.symm a)
    rw [reShape_image_closedFace M hinj ε a]
    refine ⟨h1, h2, h3, fun p => ?_⟩
    obtain ⟨x, rfl⟩ := (reShapePoint M hinj ε).surjective p
    have hs : (reShape M hinj ε).cell.strat (reShapePoint M hinj ε x) = ε (M.strat x) :=
      congrArg (fun y => ε (M.strat y)) ((reShapePoint M hinj ε).symm_apply_apply x)
    have hm : reShapePoint M hinj ε x ∈ (reShape M hinj ε).cell.closedFace a ↔
        x ∈ M.closedFace (ε.symm a) := by
      refine (reShape_strat_le M hinj ε _ a).trans ?_
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hs, hm]
    exact (h4 x).trans (Equiv.apply_eq_iff_eq_symm_apply ε).symm

theorem reShape_identification {M' : PLCellsData} (a : Fin n) {incl : M'.space → M.space}
    {σ : M'.S → M.S} (h : IsFaceIdentification M M' (ε.symm a) incl σ) :
    IsFaceIdentification (reShape M hinj ε).cell M' a
      (fun x => reShapePoint M hinj ε (incl x)) (fun t => reShapeStrat M hinj ε (σ t)) := by
  obtain ⟨hii, hrange, ⟨e, he⟩, hstrat, hdim, hpl, g, hg, hgpl⟩ := h
  have hmem : ∀ q : M.S, q ≤ ε.symm a →
      reShapeStrat M hinj ε q ≤ (show (reShape M hinj ε).cell.S from a) := by
    intro q hq
    show ε.symm (ε q) ≤ ε.symm a
    rwa [ε.symm_apply_apply]
  refine ⟨(reShapePoint M hinj ε).injective.comp hii, ?_,
    ⟨{ toFun := fun t => ⟨reShapeStrat M hinj ε (e t).1, hmem _ (e t).2⟩
       invFun := fun y => e.symm ⟨ε.symm y.1, y.2⟩
       left_inv := ?_
       right_inv := ?_
       map_rel_iff' := ?_ }, ?_⟩, ?_, ?_, hpl,
    fun y => g ((reShapePoint M hinj ε).symm y), ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine (reShape_strat_le M hinj ε _ a).2 ?_
      rw [Equiv.symm_apply_apply]
      exact hrange.subset (mem_range_self x)
    · intro hp
      obtain ⟨x, hx⟩ := hrange.superset ((reShape_strat_le M hinj ε p a).1 hp)
      exact ⟨x, by simp only [hx, Equiv.apply_symm_apply]⟩
  · intro t
    have : (⟨ε.symm (reShapeStrat M hinj ε (e t).1), hmem _ (e t).2⟩ : Iic (ε.symm a)) = e t :=
      Subtype.ext (ε.symm_apply_apply _)
    exact (congrArg e.symm this).trans (e.symm_apply_apply t)
  · intro y
    refine Subtype.ext ?_
    show ε (e (e.symm ⟨ε.symm y.1, y.2⟩)).1 = y.1
    rw [e.apply_symm_apply]
    exact ε.apply_symm_apply _
  · intro t t'
    show ε.symm (ε (e t).1) ≤ ε.symm (ε (e t').1) ↔ t ≤ t'
    rw [ε.symm_apply_apply, ε.symm_apply_apply]
    exact e.le_iff_le
  · intro t
    exact congrArg ε (he t)
  · intro x
    show ε (M.strat ((reShapePoint M hinj ε).symm (reShapePoint M hinj ε (incl x)))) =
      ε (σ (M'.strat x))
    rw [Equiv.symm_apply_apply, hstrat]
  · intro t
    show M.dim (ε.symm (ε (σ t))) = M'.dim t
    rw [ε.symm_apply_apply]
    exact hdim t
  · intro x
    show g ((reShapePoint M hinj ε).symm (reShapePoint M hinj ε (incl x))) = x
    rw [Equiv.symm_apply_apply]
    exact hg x
  · let φ : (reShape M hinj ε).cell.closedFace a → M.closedFace (ε.symm a) := fun y =>
      ⟨(reShapePoint M hinj ε).symm y.1, (reShape_strat_le M hinj ε y.1 a).1 y.2⟩
    have : (fun y : (reShape M hinj ε).cell.closedFace a => (reShape M hinj ε).cell.emb y.1) =
        fun y => M.emb (φ y).1 :=
      funext fun y => (reShape_emb_symm M hinj ε y.1).symm
    rw [this]
    exact isPLMap_comp_right hgpl φ

end reShape

/-! ### Saturation -/

theorem satMF_saturated (Y : MFSet I) : (satMF Y).toFaceIndex.IsSaturated := by
  intro M F hM hFv hFs
  have : Finite M.S := hM.2.1
  obtain ⟨N, G, rfl⟩ := exists_filling_level (Y := Y) F
  have hGv : G.Valid := hFv
  have hGs : G.Strict := push_strict G hFs
  let ε := Finite.equivFin M.S
  have htop := reShape_topDim M hM.1 ε
  have ht : ∀ a : Fin (Nat.card M.S),
      (reShape M hM.1 ε).cell.dim a < (reShape M hM.1 ε).cell.topDim →
      M.dim (ε.symm a) < M.topDim := fun a ha => htop ▸ ha
  let H : BoundaryFilling (level Y N).toFaceIndex (reShape M hM.1 ε).cell :=
    { idx := fun a ha => G.idx (ε.symm a) (ht a ha)
      incl := fun a ha x => reShapePoint M hM.1 ε (G.incl (ε.symm a) (ht a ha) x)
      parentFace := fun a ha u => reShapeStrat M hM.1 ε (G.parentFace (ε.symm a) (ht a ha) u) }
  have hHv : H.Valid := fun a ha =>
    reShape_identification M hM.1 ε a (hGv (ε.symm a) (ht a ha))
  have hHs : H.Strict := by
    intro a ha t
    obtain ⟨h'', e, hi, hp⟩ := hGs (ε.symm a) (ht a ha) t
    have key : ∀ (q : M.S) (hq : M.dim q < M.topDim),
        q = G.parentFace (ε.symm a) (ht a ha) t →
        ∃ e' : G.idx q hq = (level Y N).toFaceIndex.child (G.idx (ε.symm a) (ht a ha)) t,
          (∀ x, G.incl q hq x = G.incl (ε.symm a) (ht a ha)
            ((level Y N).toFaceIndex.incl _ t
              (cast (congrArg (level Y N).toFaceIndex.cell e') x))) ∧
          ∀ u, G.parentFace q hq u = G.parentFace (ε.symm a) (ht a ha)
            ((level Y N).toFaceIndex.parentFace _ t
              (cast (congrArg (level Y N).toFaceIndex.face e') u)) := by
      intro q hq h
      subst h
      exact ⟨e, hi, hp⟩
    have h1 : (reShape M hM.1 ε).cell.dim (ε (G.parentFace (ε.symm a) (ht a ha) t)) <
        (reShape M hM.1 ε).cell.topDim := by
      rw [htop]
      show M.dim (ε.symm (ε _)) < M.topDim
      rw [ε.symm_apply_apply]
      exact h''
    obtain ⟨e', hi', hp'⟩ := key _ (ht _ h1) (ε.symm_apply_apply _)
    exact ⟨h1, e', fun x => congrArg (reShapePoint M hM.1 ε) (hi' x),
      fun u => congrArg (reShapeStrat M hM.1 ε) (hp' u)⟩
  let c : Code (level Y N) (.inr (reShape M hM.1 ε)) :=
    ⟨H, reShape_isPLCells M hM.1 ε hM, hHv, hHs⟩
  let i : (omega Y).Idx := ⟨.inr (reShape M hM.1 ε), ⟨N + 1, c⟩⟩
  refine ⟨i, (reShapePoint M hM.1 ε).symm, (reShapeStrat M hM.1 ε).symm, ?_, fun s h => ?_⟩
  · refine ⟨?_, isPLMap_emb hM, fun p => ?_, fun _ => rfl⟩
    · have : (fun p => M.emb ((reShapePoint M hM.1 ε).symm p)) =
          (reShape M hM.1 ε).cell.emb := funext (reShape_emb_symm M hM.1 ε)
      show IsPLMap (reShape M hM.1 ε).cell.emb
        (fun p => M.emb ((reShapePoint M hM.1 ε).symm p))
      rw [this]
      exact MFWellPosed.Product.PL.isPLMap_val (isCompactPolyhedron_carrier hM)
    · exact (ε.symm_apply_apply _).symm
  · have hf : ∀ a (ha : (reShape M hM.1 ε).cell.dim a < (reShape M hM.1 ε).cell.topDim),
        (omega Y).face i a =
          ⟨(H.idx a ha).1, toNew N _ (H.idx a ha).2, H.incl a ha, H.parentFace a ha⟩ := by
      intro a ha
      show ((level Y N).next.face ⟨.inr (reShape M hM.1 ε), Sum.inr c⟩ a).map (toNew (N + 1)) = _
      rw [next_face_new c a ha]
      rfl
    have ha : (reShape M hM.1 ε).cell.dim (ε s) < (reShape M hM.1 ε).cell.topDim := by
      rw [htop]
      show M.dim (ε.symm (ε s)) < M.topDim
      rw [ε.symm_apply_apply]
      exact h
    have key : ∀ (q : M.S) (hq : M.dim q < M.topDim), q = s →
        (⟨(G.idx q hq).1, toNew N _ (G.idx q hq).2,
          fun x => reShapePoint M hM.1 ε (G.incl q hq x),
          fun u => reShapeStrat M hM.1 ε (G.parentFace q hq u)⟩ :
          Datum Y (omega Y).Mem (.inr (reShape M hM.1 ε))) =
        ⟨(G.idx s h).1, toNew N _ (G.idx s h).2,
          fun x => reShapePoint M hM.1 ε (G.incl s h x),
          fun u => reShapeStrat M hM.1 ε (G.parentFace s h u)⟩ := by
      intro q hq e
      subst e
      rfl
    have hface := (hf (ε s) ha).trans (key _ (ht _ ha) (ε.symm_apply_apply s))
    have H2 : ∀ d : Datum Y (omega Y).Mem (.inr (reShape M hM.1 ε)),
        d = ⟨(G.idx s h).1, toNew N _ (G.idx s h).2,
          fun x => reShapePoint M hM.1 ε (G.incl s h x),
          fun u => reShapeStrat M hM.1 ε (G.parentFace s h u)⟩ →
        ∃ hc : (⟨d.key, d.mem⟩ : (omega Y).Idx) = (push N G).idx s h,
          (∀ x, (reShapePoint M hM.1 ε).symm (d.incl
            (cast (congrArg (omega Y).toFaceIndex.cell hc.symm) x)) = G.incl s h x) ∧
          ∀ t, (reShapeStrat M hM.1 ε).symm (d.parent
            (cast (congrArg (omega Y).toFaceIndex.face hc.symm) t)) = G.parentFace s h t := by
      rintro d rfl
      exact ⟨rfl, fun x => (reShapePoint M hM.1 ε).symm_apply_apply _,
        fun t => (reShapeStrat M hM.1 ε).symm_apply_apply _⟩
    exact H2 _ hface

/-- Every MF-set embeds in a saturated MF-set. -/
theorem saturatedExtension : ImplicitAtlas.Full.EQ.SaturatedExtension := fun Y =>
  ⟨(omega Y).Idx, satMF Y, satHom Y, satHom_valid Y, satHom_injective Y, satMF_saturated Y⟩

end ImplicitAtlas.Full.EQ.MFSat

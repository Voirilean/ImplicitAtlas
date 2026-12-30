import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ProductFace
import ImplicitAtlas.Impl.Full.EQ.MFProductOrient.Proof

/-!
# Extending a morphism of MF-sets into a saturated MF-set

Let `u : U → V` be a morphism of MF-sets which is injective on indices and `f : U → Y` a morphism
into a saturated MF-set.  Then there is a morphism `ψ : V → Y` with `ψ ∘ u = f` (strictly).
This is the extension property behind Pardon, arXiv:1309.2370v6, Definition 8.7.6 and the
cylinder argument of Lemma 8.7.7.

The morphism is built by strong recursion on the dimension of the members of `V`.  On the image
of `u` it is forced: it is `f ∘ u⁻¹`.  Outside the image, the values already chosen on the proper
faces form a strictly transitive filling of the boundary by members of `Y`, and saturation
provides the member of `Y`.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSatExtendHom

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFProductOrient (dim_le_and_eq)

variable {K J I : Type} {U : MFSet K} (V : MFSet J) (Y : MFSet I)

/-- The data of a morphism on the member of index `j`. -/
structure Lvl (j : J) where
  idx : I
  cm : V.toFaceIndex.cell j ≃ Y.toFaceIndex.cell idx
  sm : V.toFaceIndex.face j ≃o Y.toFaceIndex.face idx

/-- Compatibility with the face identification of one stratum `s` of `V_j`. -/
def Compat {j : J} (d : Lvl V Y j) (s : V.toFaceIndex.face j)
    (dc : Lvl V Y (V.toFaceIndex.child j s)) : Prop :=
  ∃ e : Y.toFaceIndex.child d.idx (d.sm s) = dc.idx,
    (∀ x, d.cm (V.toFaceIndex.incl j s x) =
      Y.toFaceIndex.incl d.idx (d.sm s)
        (cast (congrArg Y.toFaceIndex.cell e.symm) (dc.cm x))) ∧
    (∀ t, d.sm (V.toFaceIndex.parentFace j s t) =
      Y.toFaceIndex.parentFace d.idx (d.sm s)
        (cast (congrArg Y.toFaceIndex.face e.symm) (dc.sm t)))

variable (u : U.toFaceIndex.Hom V.toFaceIndex) (f : U.toFaceIndex.Hom Y.toFaceIndex)

/-- The data forced on the image of `u`. -/
def fromU (k : K) : Lvl V Y (u.toFun k) :=
  ⟨f.toFun k, (u.cellMap k).symm.trans (f.cellMap k), (u.stratMap k).symm.trans (f.stratMap k)⟩

/-- Validity of the data on `V_j` relative to the data of the lower-dimensional members. -/
structure IsGood (j : J)
    (low : (k : J) → (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim → Lvl V Y k)
    (d : Lvl V Y j) : Prop where
  iso : IsCellsIso (V.toFaceIndex.obj j) (Y.toFaceIndex.obj d.idx) d.cm d.sm
  face : ∀ (s : V.toFaceIndex.face j)
    (h : (V.toFaceIndex.obj (V.toFaceIndex.child j s)).topDim < (V.toFaceIndex.obj j).topDim),
    Compat V Y d s (low _ h)
  base : ∀ k, u.toFun k = j → HEq d (fromU V Y u f k)

/-- On a maximal stratum compatibility is automatic, by strictness on both sides. -/
theorem compat_top {N : ℕ}
    (low : (k : J) → (V.toFaceIndex.obj k).topDim < N → Lvl V Y k)
    (k : J) (hk : (V.toFaceIndex.obj k).topDim < N) (w : V.toFaceIndex.face k) (hw : IsMax w)
    (hc : (V.toFaceIndex.obj (V.toFaceIndex.child k w)).topDim < N) :
    Compat V Y (low k hk) w (low _ hc) := by
  obtain ⟨h, hx, ht⟩ := V.strict.1 k w hw
  have key : ∀ (c : J) (hc : (V.toFaceIndex.obj c).topDim < N)
      (inc : V.toFaceIndex.cell c → V.toFaceIndex.cell k)
      (par : V.toFaceIndex.face c → V.toFaceIndex.face k) (h : c = k),
      (∀ x, inc x = cast (congrArg V.toFaceIndex.cell h) x) →
      (∀ t, par t = cast (congrArg V.toFaceIndex.face h) t) →
      ∃ e : Y.toFaceIndex.child (low k hk).idx ((low k hk).sm w) = (low c hc).idx,
        (∀ x, (low k hk).cm (inc x) =
          Y.toFaceIndex.incl (low k hk).idx ((low k hk).sm w)
            (cast (congrArg Y.toFaceIndex.cell e.symm) ((low c hc).cm x))) ∧
        (∀ t, (low k hk).sm (par t) =
          Y.toFaceIndex.parentFace (low k hk).idx ((low k hk).sm w)
            (cast (congrArg Y.toFaceIndex.face e.symm) ((low c hc).sm t))) := by
    intro c hc inc par hck hx ht
    have hsm : IsMax ((low k hk).sm w) := by
      intro b hb
      obtain ⟨a, rfl⟩ := (low k hk).sm.surjective b
      exact (low k hk).sm.monotone (hw ((low k hk).sm.le_iff_le.1 hb))
    obtain ⟨h', hx', ht'⟩ := Y.strict.1 _ _ hsm
    subst hck
    refine ⟨h', fun x => ?_, fun t => ?_⟩
    · rw [hx', cast_cast, cast_eq, hx x, cast_eq]
    · rw [ht', cast_cast, cast_eq, ht t, cast_eq]
  exact key _ hc (V.toFaceIndex.incl k w) (V.toFaceIndex.parentFace k w) h hx ht

/-- Below level `N` every stratum is compatible. -/
theorem compat_any {N : ℕ}
    (low : (k : J) → (V.toFaceIndex.obj k).topDim < N → Lvl V Y k)
    (hlow : ∀ k (hk : (V.toFaceIndex.obj k).topDim < N),
      IsGood V Y u f k (fun c hc => low c (hc.trans hk)) (low k hk))
    (k : J) (hk : (V.toFaceIndex.obj k).topDim < N) (w : V.toFaceIndex.face k)
    (hc : (V.toFaceIndex.obj (V.toFaceIndex.child k w)).topDim < N) :
    Compat V Y (low k hk) w (low _ hc) := by
  have h1 := topDim_child V k w
  have h2 := dim_le_and_eq (V.valid.1 k) w
  rcases lt_or_eq_of_le h2.1 with h | h
  · exact (hlow k hk).face w (by rw [h1]; exact h)
  · have htop : ∀ t, t ≤ (V.toFaceIndex.obj k).top := (V.valid.1 k).2.2.2.1
    refine compat_top V Y low k hk w ?_ hc
    intro t _
    rw [h2.2 h]
    exact htop t

/-- On the image of `u` the forced data is compatible with the forced data on the faces. -/
theorem compat_image (hu : u.Valid) (hf : f.Valid) (k : K)
    (s : V.toFaceIndex.face (u.toFun k))
    (dc : Lvl V Y (V.toFaceIndex.child (u.toFun k) s))
    (hdc : ∀ k', u.toFun k' = V.toFaceIndex.child (u.toFun k) s → HEq dc (fromU V Y u f k')) :
    Compat V Y (fromU V Y u f k) s dc := by
  obtain ⟨s', rfl⟩ := (u.stratMap k).surjective s
  obtain ⟨h1, hx1, ht1⟩ := hu.2 k s'
  obtain ⟨h2, hx2, ht2⟩ := hf.2 k s'
  have H : ∀ (σ : Y.toFaceIndex.face (f.toFun k)), σ = f.stratMap k s' →
      ∃ e : Y.toFaceIndex.child (f.toFun k) σ = f.toFun (U.toFaceIndex.child k s'),
        (∀ y, f.cellMap k (U.toFaceIndex.incl k s' y) =
          Y.toFaceIndex.incl (f.toFun k) σ
            (cast (congrArg Y.toFaceIndex.cell e.symm)
              (f.cellMap (U.toFaceIndex.child k s') y))) ∧
        ∀ t, f.stratMap k (U.toFaceIndex.parentFace k s' t) =
          Y.toFaceIndex.parentFace (f.toFun k) σ
            (cast (congrArg Y.toFaceIndex.face e.symm)
              (f.stratMap (U.toFaceIndex.child k s') t)) := by
    rintro σ rfl
    exact ⟨h2, hx2, ht2⟩
  have key : ∀ (c : J) (hc : c = u.toFun (U.toFaceIndex.child k s'))
      (inc : V.toFaceIndex.cell c → V.toFaceIndex.cell (u.toFun k))
      (par : V.toFaceIndex.face c → V.toFaceIndex.face (u.toFun k)) (d : Lvl V Y c),
      HEq d (fromU V Y u f (U.toFaceIndex.child k s')) →
      (∀ y, u.cellMap k (U.toFaceIndex.incl k s' y) =
        inc (cast (congrArg V.toFaceIndex.cell hc.symm)
          (u.cellMap (U.toFaceIndex.child k s') y))) →
      (∀ t, u.stratMap k (U.toFaceIndex.parentFace k s' t) =
        par (cast (congrArg V.toFaceIndex.face hc.symm)
          (u.stratMap (U.toFaceIndex.child k s') t))) →
      ∃ e : Y.toFaceIndex.child (fromU V Y u f k).idx
          ((fromU V Y u f k).sm (u.stratMap k s')) = d.idx,
        (∀ x, (fromU V Y u f k).cm (inc x) =
          Y.toFaceIndex.incl (fromU V Y u f k).idx ((fromU V Y u f k).sm (u.stratMap k s'))
            (cast (congrArg Y.toFaceIndex.cell e.symm) (d.cm x))) ∧
        (∀ t, (fromU V Y u f k).sm (par t) =
          Y.toFaceIndex.parentFace (fromU V Y u f k).idx
            ((fromU V Y u f k).sm (u.stratMap k s'))
            (cast (congrArg Y.toFaceIndex.face e.symm) (d.sm t))) := by
    intro c hc inc par d hd hx hp
    subst hc
    obtain rfl := eq_of_heq hd
    obtain ⟨e, hpts, hstr⟩ := H ((fromU V Y u f k).sm (u.stratMap k s')) (by
      change f.stratMap k ((u.stratMap k).symm (u.stratMap k s')) = _
      rw [OrderIso.symm_apply_apply])
    refine ⟨e, fun x => ?_, fun t => ?_⟩
    · obtain ⟨y, rfl⟩ := (u.cellMap (U.toFaceIndex.child k s')).surjective x
      have h3 : u.cellMap k (U.toFaceIndex.incl k s' y) =
          inc (u.cellMap (U.toFaceIndex.child k s') y) := hx y
      have h4 : (fromU V Y u f (U.toFaceIndex.child k s')).cm
          (u.cellMap (U.toFaceIndex.child k s') y) =
          f.cellMap (U.toFaceIndex.child k s') y := by
        change f.cellMap _ ((u.cellMap _).symm (u.cellMap _ y)) = _
        rw [Equiv.symm_apply_apply]
      have h5 : (fromU V Y u f k).cm (inc (u.cellMap (U.toFaceIndex.child k s') y)) =
          f.cellMap k (U.toFaceIndex.incl k s' y) := by
        change f.cellMap k ((u.cellMap k).symm (inc (u.cellMap _ y))) = _
        rw [← h3, Equiv.symm_apply_apply]
      rw [h4, h5]
      exact hpts y
    · obtain ⟨v, rfl⟩ := (u.stratMap (U.toFaceIndex.child k s')).surjective t
      have h3 : u.stratMap k (U.toFaceIndex.parentFace k s' v) =
          par (u.stratMap (U.toFaceIndex.child k s') v) := hp v
      have h4 : (fromU V Y u f (U.toFaceIndex.child k s')).sm
          (u.stratMap (U.toFaceIndex.child k s') v) =
          f.stratMap (U.toFaceIndex.child k s') v := by
        change f.stratMap _ ((u.stratMap _).symm (u.stratMap _ v)) = _
        rw [OrderIso.symm_apply_apply]
      have h5 : (fromU V Y u f k).sm (par (u.stratMap (U.toFaceIndex.child k s') v)) =
          f.stratMap k (U.toFaceIndex.parentFace k s' v) := by
        change f.stratMap k ((u.stratMap k).symm (par (u.stratMap _ v))) = _
        rw [← h3, OrderIso.symm_apply_apply]
      rw [h4, h5]
      exact hstr v
  exact key _ h1 (V.toFaceIndex.incl _ _) (V.toFaceIndex.parentFace _ _) dc (hdc _ h1.symm)
    hx1 ht1

/-- The data forced on the image of `u` is an isomorphism of stratified PL spaces. -/
theorem fromU_iso (hu : u.Valid) (hf : f.Valid) (k : K) :
    IsCellsIso (V.toFaceIndex.obj (u.toFun k)) (Y.toFaceIndex.obj (fromU V Y u f k).idx)
      (fromU V Y u f k).cm (fromU V Y u f k).sm := by
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu.1 k
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hf.1 k
  refine ⟨?_, ?_, fun x => ?_, fun s => ?_⟩
  · exact IsPLMap.comp (h := (u.cellMap k).symm)
      (g := fun z => (Y.toFaceIndex.obj (f.toFun k)).emb (f.cellMap k z)) hu2 hf1
  · exact IsPLMap.comp (h := (f.cellMap k).symm)
      (g := fun z => (V.toFaceIndex.obj (u.toFun k)).emb (u.cellMap k z)) hf2 hu1
  · have h1 := hu3 ((u.cellMap k).symm x)
    rw [Equiv.apply_symm_apply] at h1
    change (Y.toFaceIndex.obj (f.toFun k)).strat (f.cellMap k ((u.cellMap k).symm x)) =
      f.stratMap k ((u.stratMap k).symm ((V.toFaceIndex.obj (u.toFun k)).strat x))
    rw [hf3, h1, OrderIso.symm_apply_apply]
  · have h1 := hu4 ((u.stratMap k).symm s)
    rw [OrderIso.apply_symm_apply] at h1
    change (Y.toFaceIndex.obj (f.toFun k)).dim (f.stratMap k ((u.stratMap k).symm s)) =
      (V.toFaceIndex.obj (u.toFun k)).dim s
    rw [hf4, h1]

theorem idx_congr {N : ℕ} (low : (k : J) → (V.toFaceIndex.obj k).topDim < N → Lvl V Y k)
    {a b : J} (hab : a = b) (ha : (V.toFaceIndex.obj a).topDim < N)
    (hb : (V.toFaceIndex.obj b).topDim < N) : (low a ha).idx = (low b hb).idx := by
  subst hab
  rfl

theorem cm_symm_heq {N : ℕ} (low : (k : J) → (V.toFaceIndex.obj k).topDim < N → Lvl V Y k)
    {a b : J} (hab : a = b) (ha : (V.toFaceIndex.obj a).topDim < N)
    (hb : (V.toFaceIndex.obj b).topDim < N) {x : Y.toFaceIndex.cell (low a ha).idx}
    {x' : Y.toFaceIndex.cell (low b hb).idx} (hx : HEq x x') :
    HEq ((low a ha).cm.symm x) ((low b hb).cm.symm x') := by
  subst hab
  cases hx
  rfl

theorem sm_symm_heq {N : ℕ} (low : (k : J) → (V.toFaceIndex.obj k).topDim < N → Lvl V Y k)
    {a b : J} (hab : a = b) (ha : (V.toFaceIndex.obj a).topDim < N)
    (hb : (V.toFaceIndex.obj b).topDim < N) {x : Y.toFaceIndex.face (low a ha).idx}
    {x' : Y.toFaceIndex.face (low b hb).idx} (hx : HEq x x') :
    HEq ((low a ha).sm.symm x) ((low b hb).sm.symm x') := by
  subst hab
  cases hx
  rfl

/-- The recursion step: `f ∘ u⁻¹` on the image of `u`, saturation elsewhere. -/
theorem step (hY : Y.toFaceIndex.IsSaturated) (hu : u.Valid) (hinj : Function.Injective u.toFun)
    (hf : f.Valid) (j : J)
    (low : (k : J) → (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim → Lvl V Y k)
    (hlow : ∀ k (hk : (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim),
      IsGood V Y u f k (fun c hc => low c (hc.trans hk)) (low k hk)) :
    ∃ d : Lvl V Y j, IsGood V Y u f j low d := by
  by_cases himg : ∃ k, u.toFun k = j
  · obtain ⟨k, rfl⟩ := himg
    refine ⟨fromU V Y u f k, fromU_iso V Y u f hu hf k, fun s h => ?_, fun k' hk' => ?_⟩
    · exact compat_image V Y u f hu hf k s (low _ h) (fun k' hk' => (hlow _ h).base k' hk')
    · obtain rfl := hinj hk'
      exact HEq.rfl
  have hlt : ∀ s : V.toFaceIndex.face j,
      (V.toFaceIndex.obj j).dim s < (V.toFaceIndex.obj j).topDim →
        (V.toFaceIndex.obj (V.toFaceIndex.child j s)).topDim <
          (V.toFaceIndex.obj j).topDim := by
    intro s h
    rw [topDim_child V j s]
    exact h
  let F : BoundaryFilling Y.toFaceIndex (V.toFaceIndex.obj j) :=
    { idx := fun s h => (low _ (hlt s h)).idx
      incl := fun s h x => V.toFaceIndex.incl j s ((low _ (hlt s h)).cm.symm x)
      parentFace := fun s h t => V.toFaceIndex.parentFace j s ((low _ (hlt s h)).sm.symm t) }
  have hFv : F.Valid := by
    intro s h
    have hc := hlt s h
    have hiso := (hlow _ hc).iso
    obtain ⟨hij, hran, ⟨e₀, he₀⟩, hstrat, hdimf, hpl, g₀, hg₀, hpl₀⟩ := V.valid.2 j s
    change IsFaceIdentification (V.toFaceIndex.obj j)
      (Y.toFaceIndex.obj (low _ hc).idx) s
      (fun x => V.toFaceIndex.incl j s ((low _ hc).cm.symm x))
      (fun t => V.toFaceIndex.parentFace j s ((low _ hc).sm.symm t))
    generalize low (V.toFaceIndex.child j s) hc = dc at hiso ⊢
    refine ⟨hij.comp dc.cm.symm.injective, ?_, ⟨dc.sm.symm.trans e₀, fun t => he₀ _⟩,
      fun x => ?_, fun t => ?_, ?_, fun y => dc.cm (g₀ y), fun x => ?_, ?_⟩
    · rw [← hran]
      exact dc.cm.symm.surjective.range_comp _
    · have h1 := hiso.2.2.1 (dc.cm.symm x)
      rw [Equiv.apply_symm_apply] at h1
      simp only [hstrat, h1, OrderIso.symm_apply_apply]
    · have h1 := hiso.2.2.2 (dc.sm.symm t)
      rw [OrderIso.apply_symm_apply] at h1
      rw [hdimf, h1]
    · exact IsPLMap.comp (h := dc.cm.symm)
        (g := fun y => (V.toFaceIndex.obj j).emb (V.toFaceIndex.incl j s y)) hiso.2.1 hpl
    · change dc.cm (g₀ (V.toFaceIndex.incl j s (dc.cm.symm x))) = x
      rw [hg₀, Equiv.apply_symm_apply]
    · exact IsPLMap.comp
        (h := fun y : (V.toFaceIndex.obj j).closedFace s => g₀ y.1)
        (g := fun z => (Y.toFaceIndex.obj dc.idx).emb (dc.cm z)) hpl₀ hiso.1
  have hFs : F.Strict := by
    intro s h t
    have hc := hlt s h
    change Y.toFaceIndex.face (low _ hc).idx at t
    obtain ⟨w, rfl⟩ := (low _ hc).sm.surjective t
    have hcw : (V.toFaceIndex.obj (V.toFaceIndex.child (V.toFaceIndex.child j s) w)).topDim <
        (V.toFaceIndex.obj j).topDim := by
      rw [topDim_child V _ w]
      exact lt_of_le_of_lt (dim_le_and_eq (V.valid.1 _) w).1 hc
    have h2 := V.strict.2.1 j s w
    have hc' : (V.toFaceIndex.obj
        (V.toFaceIndex.child j (V.toFaceIndex.parentFace j s w))).topDim <
        (V.toFaceIndex.obj j).topDim := by
      rw [← h2]
      exact hcw
    have hP : F.parentFace s h ((low _ hc).sm w) = V.toFaceIndex.parentFace j s w := by
      change V.toFaceIndex.parentFace j s ((low _ hc).sm.symm ((low _ hc).sm w)) = _
      rw [OrderIso.symm_apply_apply]
    have H : ∀ p : (V.toFaceIndex.obj j).S, p = V.toFaceIndex.parentFace j s w →
        ∃ h' : (V.toFaceIndex.obj j).dim p < (V.toFaceIndex.obj j).topDim,
          ∃ e : F.idx p h' = Y.toFaceIndex.child (F.idx s h) ((low _ hc).sm w),
            (∀ x, F.incl p h' x = F.incl s h
              (Y.toFaceIndex.incl (F.idx s h) ((low _ hc).sm w)
                (cast (congrArg Y.toFaceIndex.cell e) x))) ∧
            ∀ v, F.parentFace p h' v = F.parentFace s h
              (Y.toFaceIndex.parentFace (F.idx s h) ((low _ hc).sm w)
                (cast (congrArg Y.toFaceIndex.face e) v)) := by
      rintro p rfl
      obtain ⟨ec, hpts, hstr⟩ := compat_any V Y u f low hlow _ hc w hcw
      have hidx : (low _ hc').idx = (low _ hcw).idx := idx_congr V Y low h2.symm hc' hcw
      refine ⟨by rw [← topDim_child V j]; exact hc', hidx.trans ec.symm,
        fun x => ?_, fun v => ?_⟩
      · change Y.toFaceIndex.cell (low _ hc').idx at x
        change V.toFaceIndex.incl j (V.toFaceIndex.parentFace j s w) ((low _ hc').cm.symm x) =
          V.toFaceIndex.incl j s ((low _ hc).cm.symm
            (Y.toFaceIndex.incl (low _ hc).idx ((low _ hc).sm w)
              (cast (congrArg Y.toFaceIndex.cell (hidx.trans ec.symm)) x)))
        have hx : HEq ((low _ hc').cm.symm x)
            ((low _ hcw).cm.symm (cast (congrArg Y.toFaceIndex.cell hidx) x)) :=
          cm_symm_heq V Y low h2.symm hc' hcw (cast_heq _ _).symm
        obtain ⟨y, hy⟩ : ∃ y, y = (low _ hcw).cm.symm
            (cast (congrArg Y.toFaceIndex.cell hidx) x) := ⟨_, rfl⟩
        have h1 : (low _ hc).cm.symm
            (Y.toFaceIndex.incl (low _ hc).idx ((low _ hc).sm w)
              (cast (congrArg Y.toFaceIndex.cell (hidx.trans ec.symm)) x)) =
            V.toFaceIndex.incl (V.toFaceIndex.child j s) w y := by
          rw [Equiv.symm_apply_eq, hpts y, hy, Equiv.apply_symm_apply, cast_cast]
        rw [h1, V.strict.2.2.1 j s w h2 y]
        rw [← hy] at hx
        exact congrArg _ (eq_of_heq (hx.trans (cast_heq _ _).symm))
      · change Y.toFaceIndex.face (low _ hc').idx at v
        change V.toFaceIndex.parentFace j (V.toFaceIndex.parentFace j s w)
            ((low _ hc').sm.symm v) =
          V.toFaceIndex.parentFace j s ((low _ hc).sm.symm
            (Y.toFaceIndex.parentFace (low _ hc).idx ((low _ hc).sm w)
              (cast (congrArg Y.toFaceIndex.face (hidx.trans ec.symm)) v)))
        have hv : HEq ((low _ hc').sm.symm v)
            ((low _ hcw).sm.symm (cast (congrArg Y.toFaceIndex.face hidx) v)) :=
          sm_symm_heq V Y low h2.symm hc' hcw (cast_heq _ _).symm
        obtain ⟨z, hz⟩ : ∃ z, z = (low _ hcw).sm.symm
            (cast (congrArg Y.toFaceIndex.face hidx) v) := ⟨_, rfl⟩
        have h1 : (low _ hc).sm.symm
            (Y.toFaceIndex.parentFace (low _ hc).idx ((low _ hc).sm w)
              (cast (congrArg Y.toFaceIndex.face (hidx.trans ec.symm)) v)) =
            V.toFaceIndex.parentFace (V.toFaceIndex.child j s) w z := by
          rw [OrderIso.symm_apply_eq, hstr z, hz, OrderIso.apply_symm_apply, cast_cast]
        rw [h1, V.strict.2.2.2 j s w h2 z]
        rw [← hz] at hv
        exact congrArg _ (eq_of_heq (hv.trans (cast_heq _ _).symm))
    exact H _ hP
  obtain ⟨i, e, σ, hiso, hface⟩ := hY (V.toFaceIndex.obj j) F (V.valid.1 j) hFv hFs
  refine ⟨⟨i, e.symm, σ.symm⟩, ⟨⟨hiso.2.1, hiso.1, fun x => ?_, fun s => ?_⟩, fun s hs => ?_,
    fun k hk => absurd ⟨k, hk⟩ himg⟩⟩
  · have h1 := hiso.2.2.1 (e.symm x)
    rw [Equiv.apply_symm_apply] at h1
    change (Y.toFaceIndex.obj i).strat (e.symm x) = σ.symm ((V.toFaceIndex.obj j).strat x)
    rw [h1, OrderIso.symm_apply_apply]
  · have h1 := hiso.2.2.2 (σ.symm s)
    rw [OrderIso.apply_symm_apply] at h1
    exact h1.symm
  · have h : (V.toFaceIndex.obj j).dim s < (V.toFaceIndex.obj j).topDim := by
      rw [← topDim_child V j s]
      exact hs
    obtain ⟨hc, hx, ht⟩ := hface s h
    refine ⟨hc, fun x => ?_, fun t => ?_⟩
    · change e.symm (V.toFaceIndex.incl j s x) =
        Y.toFaceIndex.incl i (σ.symm s)
          (cast (congrArg Y.toFaceIndex.cell hc.symm) ((low _ hs).cm x))
      rw [Equiv.symm_apply_eq, hx]
      change V.toFaceIndex.incl j s x =
        V.toFaceIndex.incl j s ((low _ hs).cm.symm ((low _ hs).cm x))
      rw [Equiv.symm_apply_apply]
    · change σ.symm (V.toFaceIndex.parentFace j s t) =
        Y.toFaceIndex.parentFace i (σ.symm s)
          (cast (congrArg Y.toFaceIndex.face hc.symm) ((low _ hs).sm t))
      rw [OrderIso.symm_apply_eq, ht]
      change V.toFaceIndex.parentFace j s t =
        V.toFaceIndex.parentFace j s ((low _ hs).sm.symm ((low _ hs).sm t))
      rw [OrderIso.symm_apply_apply]

open Classical in
/-- The data chosen dimension by dimension (`none` only if the recursion were to get stuck). -/
def seq (j : J) : Option (Lvl V Y j) :=
  if h : ∃ d : Lvl V Y j,
      ∃ low : (k : J) → (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim → Lvl V Y k,
      (∀ k (_ : (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim),
        seq k = some (low k ‹_›)) ∧ IsGood V Y u f j low d
  then some h.choose
  else none
termination_by (V.toFaceIndex.obj j).topDim

theorem seq_spec (hY : Y.toFaceIndex.IsSaturated) (hu : u.Valid)
    (hinj : Function.Injective u.toFun) (hf : f.Valid) (n : ℕ) :
    ∀ j : J, (V.toFaceIndex.obj j).topDim = n →
      ∃ d, seq V Y u f j = some d ∧
        ∀ low : (k : J) → (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim → Lvl V Y k,
          (∀ k hk, seq V Y u f k = some (low k hk)) → IsGood V Y u f j low d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    have ih' : ∀ k, (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim →
        ∃ d, seq V Y u f k = some d ∧
          ∀ low : (c : J) → (V.toFaceIndex.obj c).topDim < (V.toFaceIndex.obj k).topDim →
              Lvl V Y c,
            (∀ c hc, seq V Y u f c = some (low c hc)) → IsGood V Y u f k low d :=
      fun k hk => ih _ (hj ▸ hk) k rfl
    choose low hlow hgood using ih'
    have hg : ∀ k (hk : (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim),
        IsGood V Y u f k (fun c hc => low c (hc.trans hk)) (low k hk) :=
      fun k hk => hgood k hk _ (fun c hc => hlow c (hc.trans hk))
    obtain ⟨d, hd⟩ := step V Y u f hY hu hinj hf j low hg
    have hex : ∃ d : Lvl V Y j,
        ∃ low : (k : J) → (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim →
          Lvl V Y k,
        (∀ k (hk : (V.toFaceIndex.obj k).topDim < (V.toFaceIndex.obj j).topDim),
          seq V Y u f k = some (low k hk)) ∧ IsGood V Y u f j low d :=
      ⟨d, low, hlow, hd⟩
    refine ⟨hex.choose, ?_, fun low' hlow' => ?_⟩
    · rw [seq]
      exact dif_pos hex
    · obtain ⟨low'', h1, h2⟩ := hex.choose_spec
      have heq : low'' = low' := by
        funext k hk
        exact Option.some.inj ((h1 k hk).symm.trans (hlow' k hk))
      exact heq ▸ h2

/-- Two morphisms agree if they agree member by member. -/
theorem hom_ext {A B : Type} {X : FaceIndex A} {X' : FaceIndex B} (φ φ' : X.Hom X')
    (h : ∀ i, (⟨φ.toFun i, φ.cellMap i, φ.stratMap i⟩ :
        Σ b : B, (X.cell i ≃ X'.cell b) × (X.face i ≃o X'.face b)) =
      ⟨φ'.toFun i, φ'.cellMap i, φ'.stratMap i⟩) : φ = φ' := by
  obtain ⟨t, c, s⟩ := φ
  obtain ⟨t', c', s'⟩ := φ'
  have ht : t = t' := funext fun i => congrArg Sigma.fst (h i)
  subst ht
  have hcs : ∀ i, (c i, s i) = (c' i, s' i) := fun i => by
    have hi := h i
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hi
    exact hi
  have hc : c = c' := funext fun i => congrArg Prod.fst (hcs i)
  have hs : s = s' := funext fun i => congrArg Prod.snd (hcs i)
  subst hc
  subst hs
  rfl

/-- A morphism into a saturated MF-set extends strictly along a morphism which is injective on
indices. -/
theorem proved :
    ∀ {K J I : Type} (U : MFSet K) (V : MFSet J) (Y : MFSet I),
      Y.toFaceIndex.IsSaturated →
      ∀ (u : U.toFaceIndex.Hom V.toFaceIndex)
        (f : U.toFaceIndex.Hom Y.toFaceIndex),
        u.Valid → Function.Injective u.toFun → f.Valid →
        ∃ ψ : V.toFaceIndex.Hom Y.toFaceIndex,
          ψ.Valid ∧ FaceIndex.Hom.comp ψ u = f := by
  intro K J I U V Y hY u f hu hinj hf
  choose g hg hgood using fun j => seq_spec V Y u f hY hu hinj hf _ j rfl
  have hG : ∀ j, IsGood V Y u f j (fun k _ => g k) (g j) :=
    fun j => hgood j _ (fun k _ => hg k)
  refine ⟨{ toFun := fun j => (g j).idx, cellMap := fun j => (g j).cm,
            stratMap := fun j => (g j).sm }, ⟨fun j => (hG j).iso, fun j s => ?_⟩, ?_⟩
  · have hchild : (V.toFaceIndex.obj (V.toFaceIndex.child j s)).topDim <
        (V.toFaceIndex.obj j).topDim + 1 := by
      rw [topDim_child V j s]
      exact Nat.lt_succ_of_le (dim_le_and_eq (V.valid.1 j) s).1
    exact compat_any V Y u f (N := (V.toFaceIndex.obj j).topDim + 1) (fun k _ => g k)
      (fun k _ => hG k) j (Nat.lt_succ_self _) s hchild
  · refine hom_ext _ _ fun k => ?_
    have hgu : g (u.toFun k) = fromU V Y u f k := eq_of_heq ((hG (u.toFun k)).base k rfl)
    change (⟨(g (u.toFun k)).idx, (u.cellMap k).trans (g (u.toFun k)).cm,
        (u.stratMap k).trans (g (u.toFun k)).sm⟩ :
        Σ b : I, (U.toFaceIndex.cell k ≃ Y.toFaceIndex.cell b) ×
          (U.toFaceIndex.face k ≃o Y.toFaceIndex.face b)) =
      ⟨f.toFun k, f.cellMap k, f.stratMap k⟩
    rw [hgu]
    have h1 : (u.cellMap k).trans (fromU V Y u f k).cm = f.cellMap k := by
      refine Equiv.ext fun x => ?_
      change f.cellMap k ((u.cellMap k).symm (u.cellMap k x)) = f.cellMap k x
      rw [Equiv.symm_apply_apply]
    have h2 : (u.stratMap k).trans (fromU V Y u f k).sm = f.stratMap k := by
      refine RelIso.ext fun x => ?_
      change f.stratMap k ((u.stratMap k).symm (u.stratMap k x)) = f.stratMap k x
      rw [OrderIso.symm_apply_apply]
    rw [h1, h2]
    rfl

end ImplicitAtlas.Full.EQ.MFSatExtendHom

end

import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL

/-!
# A saturated MF-set receives the MF-set of standard simplices

Pardon, arXiv:1309.2370v6, Lemma 8.7.7, first assertion: if `Δ` is a model of the MF-set of
standard simplices and `Y` is saturated, then there is a valid morphism `Δ → Y`.  As a
consequence a `SimplexFrame` can be transported from any MF-set to any saturated one.

The morphism is built by strong recursion on the dimension `n`: the images of the proper faces
of `Δ_n` give a strictly transitive filling of the boundary of `Δ_n` by members of `Y`, and
saturation provides the member of `Y` receiving `Δ_n`.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFFrame

open ImplicitAtlas.Full.EQ.MFChainOps

section Simplex

variable (Δ : MFSet ℕ)

/-- In a simplex model the dimension of a face is the index of the face. -/
theorem dim_eq_child (hΔ : IsSimplexModel Δ.toFaceIndex) (n : ℕ) (s : Δ.toFaceIndex.face n) :
    (Δ.toFaceIndex.obj n).dim s = Δ.toFaceIndex.child n s := by
  obtain ⟨φ, e, hiso, hface⟩ := hΔ
  obtain ⟨ψ, himg, -, -⟩ := hface n s
  have hd := (hiso n).2.2.2 s
  have hc : (e n s).1.card = Δ.toFaceIndex.child n s + 1 := by
    rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  change (e n s).1.card - 1 = (Δ.toFaceIndex.obj n).dim s at hd
  omega

/-- The `n`-th member of a simplex model has dimension `n`. -/
theorem topDim_eq (hΔ : IsSimplexModel Δ.toFaceIndex) (n : ℕ) :
    (Δ.toFaceIndex.obj n).topDim = n := by
  obtain ⟨φ, e, hiso, -⟩ := hΔ
  have htop : ∀ s, s ≤ (Δ.toFaceIndex.obj n).top := (Δ.valid.1 n).2.2.2.1
  have h1 := (e n).monotone
    (htop ((e n).symm ⟨Finset.univ, Finset.univ_nonempty⟩))
  rw [OrderIso.apply_symm_apply] at h1
  have h1' : (Finset.univ : Finset (Fin (n + 1))) ⊆ (e n (Δ.toFaceIndex.obj n).top).1 := h1
  have h2 : (e n (Δ.toFaceIndex.obj n).top).1 = Finset.univ :=
    Finset.eq_univ_of_forall (fun x => h1' (Finset.mem_univ x))
  have hd := (hiso n).2.2.2 (Δ.toFaceIndex.obj n).top
  change (e n (Δ.toFaceIndex.obj n).top).1.card - 1 = (Δ.toFaceIndex.obj n).topDim at hd
  rw [h2, Finset.card_univ, Fintype.card_fin] at hd
  omega

theorem child_le (hΔ : IsSimplexModel Δ.toFaceIndex) (n : ℕ) (s : Δ.toFaceIndex.face n) :
    Δ.toFaceIndex.child n s ≤ n := by
  obtain ⟨φ, e, -, hface⟩ := hΔ
  obtain ⟨ψ, -, -, -⟩ := hface n s
  have h := Fintype.card_le_of_embedding ψ.toEmbedding
  simpa using h

/-- Only the maximal stratum of `Δ_n` is indexed by `n`. -/
theorem isMax_of_child_eq (hΔ : IsSimplexModel Δ.toFaceIndex) (n : ℕ)
    (s : Δ.toFaceIndex.face n) (h : Δ.toFaceIndex.child n s = n) : IsMax s := by
  have htop : ∀ s, s ≤ (Δ.toFaceIndex.obj n).top := (Δ.valid.1 n).2.2.2.1
  have hs : s = (Δ.toFaceIndex.obj n).top := by
    obtain ⟨φ, e, -, hface⟩ := hΔ
    obtain ⟨ψ, himg, -, -⟩ := hface n s
    have hc : (e n s).1.card = Δ.toFaceIndex.child n s + 1 := by
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hu : (e n s).1 = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hc, h, Fintype.card_fin])
    apply (e n).injective
    refine le_antisymm ((e n).monotone (htop s)) ?_
    change (e n (Δ.toFaceIndex.obj n).top).1 ⊆ (e n s).1
    rw [hu]
    exact Finset.subset_univ _
  intro t _
  rw [hs]
  exact htop t

end Simplex

section Recursion

variable (Δ : MFSet ℕ) {I : Type} (Y : MFSet I)

/-- The data of the morphism on the `n`-th member. -/
structure Lvl (n : ℕ) where
  idx : I
  cm : Δ.toFaceIndex.cell n ≃ Y.toFaceIndex.cell idx
  sm : Δ.toFaceIndex.face n ≃o Y.toFaceIndex.face idx

/-- Compatibility with the face identification of one stratum `s` of `Δ_n`. -/
def Compat {n : ℕ} (d : Lvl Δ Y n) (s : Δ.toFaceIndex.face n)
    (dc : Lvl Δ Y (Δ.toFaceIndex.child n s)) : Prop :=
  ∃ e : Y.toFaceIndex.child d.idx (d.sm s) = dc.idx,
    (∀ x, d.cm (Δ.toFaceIndex.incl n s x) =
      Y.toFaceIndex.incl d.idx (d.sm s)
        (cast (congrArg Y.toFaceIndex.cell e.symm) (dc.cm x))) ∧
    (∀ t, d.sm (Δ.toFaceIndex.parentFace n s t) =
      Y.toFaceIndex.parentFace d.idx (d.sm s)
        (cast (congrArg Y.toFaceIndex.face e.symm) (dc.sm t)))

/-- Validity of the level `n` data relative to the data of the lower levels. -/
structure IsGood (n : ℕ) (low : (m : ℕ) → m < n → Lvl Δ Y m) (d : Lvl Δ Y n) : Prop where
  iso : IsCellsIso (Δ.toFaceIndex.obj n) (Y.toFaceIndex.obj d.idx) d.cm d.sm
  face : ∀ (s : Δ.toFaceIndex.face n) (h : Δ.toFaceIndex.child n s < n),
    Compat Δ Y d s (low _ h)

/-- On the maximal stratum compatibility is automatic, by strictness on both sides. -/
theorem compat_top {n : ℕ} (g : (k : ℕ) → k ≤ n → Lvl Δ Y k) (s : Δ.toFaceIndex.face n)
    (hs : IsMax s) (hle : Δ.toFaceIndex.child n s ≤ n) :
    Compat Δ Y (g n le_rfl) s (g _ hle) := by
  obtain ⟨h, hx, ht⟩ := Δ.strict.1 n s hs
  have key : ∀ (c : ℕ) (hc : c ≤ n) (inc : Δ.toFaceIndex.cell c → Δ.toFaceIndex.cell n)
      (par : Δ.toFaceIndex.face c → Δ.toFaceIndex.face n) (h : c = n),
      (∀ x, inc x = cast (congrArg Δ.toFaceIndex.cell h) x) →
      (∀ t, par t = cast (congrArg Δ.toFaceIndex.face h) t) →
      ∃ e : Y.toFaceIndex.child (g n le_rfl).idx ((g n le_rfl).sm s) = (g c hc).idx,
        (∀ x, (g n le_rfl).cm (inc x) =
          Y.toFaceIndex.incl (g n le_rfl).idx ((g n le_rfl).sm s)
            (cast (congrArg Y.toFaceIndex.cell e.symm) ((g c hc).cm x))) ∧
        (∀ t, (g n le_rfl).sm (par t) =
          Y.toFaceIndex.parentFace (g n le_rfl).idx ((g n le_rfl).sm s)
            (cast (congrArg Y.toFaceIndex.face e.symm) ((g c hc).sm t))) := by
    intro c hc inc par hcn hx ht
    have hsm : IsMax ((g n le_rfl).sm s) := by
      intro b hb
      obtain ⟨a, rfl⟩ := (g n le_rfl).sm.surjective b
      exact (g n le_rfl).sm.monotone (hs ((g n le_rfl).sm.le_iff_le.1 hb))
    obtain ⟨h', hx', ht'⟩ := Y.strict.1 _ _ hsm
    subst hcn
    refine ⟨h', fun x => ?_, fun t => ?_⟩
    · rw [hx', cast_cast, cast_eq, hx x, cast_eq]
    · rw [ht', cast_cast, cast_eq, ht t, cast_eq]
  exact key _ hle (Δ.toFaceIndex.incl n s) (Δ.toFaceIndex.parentFace n s) h hx ht

/-- Below level `n` every stratum is compatible. -/
theorem compat_low (hΔ : IsSimplexModel Δ.toFaceIndex) {n : ℕ}
    (low : (m : ℕ) → m < n → Lvl Δ Y m)
    (hlow : ∀ m (hm : m < n), IsGood Δ Y m (fun k hk => low k (hk.trans hm)) (low m hm))
    (m : ℕ) (hm : m < n) (u : Δ.toFaceIndex.face m) (hc : Δ.toFaceIndex.child m u < n) :
    Compat Δ Y (low m hm) u (low _ hc) := by
  rcases lt_or_eq_of_le (child_le Δ hΔ m u) with h | h
  · exact (hlow m hm).face u h
  · exact compat_top Δ Y (fun k hk => low k (lt_of_le_of_lt hk hm)) u
      (isMax_of_child_eq Δ hΔ m u h) h.le

theorem idx_congr {n : ℕ} (low : (m : ℕ) → m < n → Lvl Δ Y m) {a b : ℕ} (hab : a = b)
    (ha : a < n) (hb : b < n) : (low a ha).idx = (low b hb).idx := by
  subst hab
  rfl

theorem cm_symm_heq {n : ℕ} (low : (m : ℕ) → m < n → Lvl Δ Y m) {a b : ℕ} (hab : a = b)
    (ha : a < n) (hb : b < n) {x : Y.toFaceIndex.cell (low a ha).idx}
    {x' : Y.toFaceIndex.cell (low b hb).idx} (hx : HEq x x') :
    HEq ((low a ha).cm.symm x) ((low b hb).cm.symm x') := by
  subst hab
  cases hx
  rfl

theorem sm_symm_heq {n : ℕ} (low : (m : ℕ) → m < n → Lvl Δ Y m) {a b : ℕ} (hab : a = b)
    (ha : a < n) (hb : b < n) {x : Y.toFaceIndex.face (low a ha).idx}
    {x' : Y.toFaceIndex.face (low b hb).idx} (hx : HEq x x') :
    HEq ((low a ha).sm.symm x) ((low b hb).sm.symm x') := by
  subst hab
  cases hx
  rfl

/-- The recursion step: fill the boundary of `Δ_n` and use saturation. -/
theorem step (hΔ : IsSimplexModel Δ.toFaceIndex) (hY : Y.toFaceIndex.IsSaturated) (n : ℕ)
    (low : (m : ℕ) → m < n → Lvl Δ Y m)
    (hlow : ∀ m (hm : m < n), IsGood Δ Y m (fun k hk => low k (hk.trans hm)) (low m hm)) :
    ∃ d : Lvl Δ Y n, IsGood Δ Y n low d := by
  have hdim := dim_eq_child Δ hΔ n
  have htd := topDim_eq Δ hΔ n
  have hlt : ∀ s : Δ.toFaceIndex.face n,
      (Δ.toFaceIndex.obj n).dim s < (Δ.toFaceIndex.obj n).topDim →
        Δ.toFaceIndex.child n s < n := by
    intro s h
    rwa [hdim s, htd] at h
  let F : BoundaryFilling Y.toFaceIndex (Δ.toFaceIndex.obj n) :=
    { idx := fun s h => (low _ (hlt s h)).idx
      incl := fun s h x => Δ.toFaceIndex.incl n s ((low _ (hlt s h)).cm.symm x)
      parentFace := fun s h t => Δ.toFaceIndex.parentFace n s ((low _ (hlt s h)).sm.symm t) }
  have hFv : F.Valid := by
    intro s h
    have hc := hlt s h
    have hiso := (hlow _ hc).iso
    obtain ⟨hinj, hran, ⟨e₀, he₀⟩, hstrat, hdimf, hpl, g₀, hg₀, hpl₀⟩ := Δ.valid.2 n s
    change IsFaceIdentification (Δ.toFaceIndex.obj n)
      (Y.toFaceIndex.obj (low _ hc).idx) s
      (fun x => Δ.toFaceIndex.incl n s ((low _ hc).cm.symm x))
      (fun t => Δ.toFaceIndex.parentFace n s ((low _ hc).sm.symm t))
    generalize low (Δ.toFaceIndex.child n s) hc = dc at hiso ⊢
    refine ⟨hinj.comp dc.cm.symm.injective, ?_, ⟨dc.sm.symm.trans e₀, fun t => he₀ _⟩, fun x => ?_, fun t => ?_, ?_,
      fun y => dc.cm (g₀ y), fun x => ?_, ?_⟩
    · rw [← hran]
      exact dc.cm.symm.surjective.range_comp _
    · have h1 := hiso.2.2.1 (dc.cm.symm x)
      rw [Equiv.apply_symm_apply] at h1
      simp only [hstrat, h1, OrderIso.symm_apply_apply]
    · have h1 := hiso.2.2.2 (dc.sm.symm t)
      rw [OrderIso.apply_symm_apply] at h1
      rw [hdimf, h1]
    · exact IsPLMap.comp (h := dc.cm.symm)
        (g := fun y => (Δ.toFaceIndex.obj n).emb (Δ.toFaceIndex.incl n s y)) hiso.2.1 hpl
    · change dc.cm (g₀ (Δ.toFaceIndex.incl n s (dc.cm.symm x))) = x
      rw [hg₀, Equiv.apply_symm_apply]
    · exact IsPLMap.comp
        (h := fun y : (Δ.toFaceIndex.obj n).closedFace s => g₀ y.1)
        (g := fun z => (Y.toFaceIndex.obj dc.idx).emb (dc.cm z)) hpl₀ hiso.1
  have hFs : F.Strict := by
    intro s h t
    have hc := hlt s h
    change Y.toFaceIndex.face (low _ hc).idx at t
    obtain ⟨u, rfl⟩ := (low _ hc).sm.surjective t
    have hcu : Δ.toFaceIndex.child (Δ.toFaceIndex.child n s) u < n :=
      lt_of_le_of_lt (child_le Δ hΔ _ u) hc
    have h2 := Δ.strict.2.1 n s u
    have hc' : Δ.toFaceIndex.child n (Δ.toFaceIndex.parentFace n s u) < n := h2 ▸ hcu
    have hP : F.parentFace s h ((low _ hc).sm u) = Δ.toFaceIndex.parentFace n s u := by
      change Δ.toFaceIndex.parentFace n s ((low _ hc).sm.symm ((low _ hc).sm u)) = _
      rw [OrderIso.symm_apply_apply]
    have H : ∀ p : (Δ.toFaceIndex.obj n).S, p = Δ.toFaceIndex.parentFace n s u →
        ∃ h' : (Δ.toFaceIndex.obj n).dim p < (Δ.toFaceIndex.obj n).topDim,
          ∃ e : F.idx p h' = Y.toFaceIndex.child (F.idx s h) ((low _ hc).sm u),
            (∀ x, F.incl p h' x = F.incl s h
              (Y.toFaceIndex.incl (F.idx s h) ((low _ hc).sm u)
                (cast (congrArg Y.toFaceIndex.cell e) x))) ∧
            ∀ v, F.parentFace p h' v = F.parentFace s h
              (Y.toFaceIndex.parentFace (F.idx s h) ((low _ hc).sm u)
                (cast (congrArg Y.toFaceIndex.face e) v)) := by
      rintro p rfl
      obtain ⟨ec, hpts, hstr⟩ := compat_low Δ Y hΔ low hlow _ hc u hcu
      have hidx : (low _ hc').idx = (low _ hcu).idx := idx_congr Δ Y low h2.symm hc' hcu
      refine ⟨by rw [hdim, htd]; exact hc', hidx.trans ec.symm, fun x => ?_, fun v => ?_⟩
      · change Y.toFaceIndex.cell (low _ hc').idx at x
        change Δ.toFaceIndex.incl n (Δ.toFaceIndex.parentFace n s u) ((low _ hc').cm.symm x) =
          Δ.toFaceIndex.incl n s ((low _ hc).cm.symm
            (Y.toFaceIndex.incl (low _ hc).idx ((low _ hc).sm u)
              (cast (congrArg Y.toFaceIndex.cell (hidx.trans ec.symm)) x)))
        have hx : HEq ((low _ hc').cm.symm x)
            ((low _ hcu).cm.symm (cast (congrArg Y.toFaceIndex.cell hidx) x)) :=
          cm_symm_heq Δ Y low h2.symm hc' hcu (cast_heq _ _).symm
        obtain ⟨y, hy⟩ : ∃ y, y = (low _ hcu).cm.symm
            (cast (congrArg Y.toFaceIndex.cell hidx) x) := ⟨_, rfl⟩
        have h1 : (low _ hc).cm.symm
            (Y.toFaceIndex.incl (low _ hc).idx ((low _ hc).sm u)
              (cast (congrArg Y.toFaceIndex.cell (hidx.trans ec.symm)) x)) =
            Δ.toFaceIndex.incl (Δ.toFaceIndex.child n s) u y := by
          rw [Equiv.symm_apply_eq, hpts y, hy, Equiv.apply_symm_apply, cast_cast]
        rw [h1, Δ.strict.2.2.1 n s u h2 y]
        rw [← hy] at hx
        exact congrArg _ (eq_of_heq (hx.trans (cast_heq _ _).symm))
      · change Y.toFaceIndex.face (low _ hc').idx at v
        change Δ.toFaceIndex.parentFace n (Δ.toFaceIndex.parentFace n s u)
            ((low _ hc').sm.symm v) =
          Δ.toFaceIndex.parentFace n s ((low _ hc).sm.symm
            (Y.toFaceIndex.parentFace (low _ hc).idx ((low _ hc).sm u)
              (cast (congrArg Y.toFaceIndex.face (hidx.trans ec.symm)) v)))
        have hv : HEq ((low _ hc').sm.symm v)
            ((low _ hcu).sm.symm (cast (congrArg Y.toFaceIndex.face hidx) v)) :=
          sm_symm_heq Δ Y low h2.symm hc' hcu (cast_heq _ _).symm
        obtain ⟨w, hw⟩ : ∃ w, w = (low _ hcu).sm.symm
            (cast (congrArg Y.toFaceIndex.face hidx) v) := ⟨_, rfl⟩
        have h1 : (low _ hc).sm.symm
            (Y.toFaceIndex.parentFace (low _ hc).idx ((low _ hc).sm u)
              (cast (congrArg Y.toFaceIndex.face (hidx.trans ec.symm)) v)) =
            Δ.toFaceIndex.parentFace (Δ.toFaceIndex.child n s) u w := by
          rw [OrderIso.symm_apply_eq, hstr w, hw, OrderIso.apply_symm_apply, cast_cast]
        rw [h1, Δ.strict.2.2.2 n s u h2 w]
        rw [← hw] at hv
        exact congrArg _ (eq_of_heq (hv.trans (cast_heq _ _).symm))
    exact H _ hP
  obtain ⟨i, e, σ, hiso, hface⟩ := hY (Δ.toFaceIndex.obj n) F (Δ.valid.1 n) hFv hFs
  refine ⟨⟨i, e.symm, σ.symm⟩, ⟨⟨hiso.2.1, hiso.1, fun x => ?_, fun s => ?_⟩, fun s hs => ?_⟩⟩
  · have h1 := hiso.2.2.1 (e.symm x)
    rw [Equiv.apply_symm_apply] at h1
    change (Y.toFaceIndex.obj i).strat (e.symm x) = σ.symm ((Δ.toFaceIndex.obj n).strat x)
    rw [h1, OrderIso.symm_apply_apply]
  · have h1 := hiso.2.2.2 (σ.symm s)
    rw [OrderIso.apply_symm_apply] at h1
    exact h1.symm
  · have h : (Δ.toFaceIndex.obj n).dim s < (Δ.toFaceIndex.obj n).topDim := by
      rw [hdim, htd]
      exact hs
    obtain ⟨hc, hx, ht⟩ := hface s h
    refine ⟨hc, fun x => ?_, fun t => ?_⟩
    · change e.symm (Δ.toFaceIndex.incl n s x) =
        Y.toFaceIndex.incl i (σ.symm s)
          (cast (congrArg Y.toFaceIndex.cell hc.symm) ((low _ hs).cm x))
      rw [Equiv.symm_apply_eq, hx]
      change Δ.toFaceIndex.incl n s x =
        Δ.toFaceIndex.incl n s ((low _ hs).cm.symm ((low _ hs).cm x))
      rw [Equiv.symm_apply_apply]
    · change σ.symm (Δ.toFaceIndex.parentFace n s t) =
        Y.toFaceIndex.parentFace i (σ.symm s)
          (cast (congrArg Y.toFaceIndex.face hc.symm) ((low _ hs).sm t))
      rw [OrderIso.symm_apply_eq, ht]
      change Δ.toFaceIndex.parentFace n s t =
        Δ.toFaceIndex.parentFace n s ((low _ hs).sm.symm ((low _ hs).sm t))
      rw [OrderIso.symm_apply_apply]

open Classical in
/-- The data chosen level by level (`none` only if the recursion were to get stuck). -/
def seq (n : ℕ) : Option (Lvl Δ Y n) :=
  if h : ∃ d : Lvl Δ Y n, ∃ low : (m : ℕ) → m < n → Lvl Δ Y m,
      (∀ m (_ : m < n), seq m = some (low m ‹_›)) ∧ IsGood Δ Y n low d
  then some h.choose
  else none
termination_by n

theorem seq_spec (hΔ : IsSimplexModel Δ.toFaceIndex) (hY : Y.toFaceIndex.IsSaturated) (n : ℕ) :
    ∃ d, seq Δ Y n = some d ∧ ∀ low : (m : ℕ) → m < n → Lvl Δ Y m,
      (∀ m (hm : m < n), seq Δ Y m = some (low m hm)) → IsGood Δ Y n low d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose low hlow hgood using ih
    have hg : ∀ m (hm : m < n), IsGood Δ Y m (fun k hk => low k (hk.trans hm)) (low m hm) :=
      fun m hm => hgood m hm _ (fun k hk => hlow k (hk.trans hm))
    obtain ⟨d, hd⟩ := step Δ Y hΔ hY n low hg
    have hex : ∃ d : Lvl Δ Y n, ∃ low : (m : ℕ) → m < n → Lvl Δ Y m,
        (∀ m (hm : m < n), seq Δ Y m = some (low m hm)) ∧ IsGood Δ Y n low d :=
      ⟨d, low, hlow, hd⟩
    refine ⟨hex.choose, ?_, fun low' hlow' => ?_⟩
    · rw [seq]
      exact dif_pos hex
    · obtain ⟨low'', h1, h2⟩ := hex.choose_spec
      have heq : low'' = low' := by
        funext m hm
        exact Option.some.inj ((h1 m hm).symm.trans (hlow' m hm))
      exact heq ▸ h2

end Recursion

/-- **Pardon Lemma 8.7.7**, first assertion: a saturated MF-set receives every simplex model. -/
theorem exists_hom (Δ : MFSet ℕ) (hΔ : IsSimplexModel Δ.toFaceIndex) {I : Type} (Y : MFSet I)
    (hY : Y.toFaceIndex.IsSaturated) :
    ∃ φ : Δ.toFaceIndex.Hom Y.toFaceIndex, φ.Valid := by
  choose g hg hgood using seq_spec Δ Y hΔ hY
  have hG : ∀ n, IsGood Δ Y n (fun m _ => g m) (g n) :=
    fun n => hgood n _ (fun m _ => hg m)
  refine ⟨{ toFun := fun n => (g n).idx, cellMap := fun n => (g n).cm,
            stratMap := fun n => (g n).sm }, fun n => (hG n).iso, fun n s => ?_⟩
  exact compat_low Δ Y hΔ (n := n + 1) (fun m _ => g m) (fun m _ => hG m) n
    (Nat.lt_succ_self n) s (Nat.lt_succ_of_le (child_le Δ hΔ n s))

/-- A simplex frame can be moved to any saturated MF-set. -/
theorem nonempty_frame {I₀ I : Type} {Y₀ : MFSet I₀} (F : SimplexFrame Y₀) (Y : MFSet I)
    (hY : Y.toFaceIndex.IsSaturated) : Nonempty (SimplexFrame Y) := by
  obtain ⟨φ, hφ⟩ := exists_hom F.model F.isSimplexModel Y hY
  exact ⟨⟨F.model, F.points, F.strata, F.cellsIso, F.face_eq, φ, hφ, F.orient,
    F.orient_point, F.orient_face⟩⟩

end ImplicitAtlas.Full.EQ.MFFrame

end

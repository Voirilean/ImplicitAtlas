import ImplicitAtlas.Impl.Full.EQ.MFPLTriRel.Unique
import ImplicitAtlas.Impl.Full.EQ.MFPLTriCore.Main
import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.Main

/-!
Relative ordered PL triangulation (Pardon, Lemma 8.7.7).

The core triangulation of `M` relative to the given boundary triangulation is extended by one
exterior collar: the bottom carries the core cells, the top carries the given cells with their own
parametrisations, and the prism over each given simplex is coned from interior points.  The result
is transported back along the collar equivalence.
-/

open Set
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFPLCollar

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFPLTriRel

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {M : PLCellsData} {U₀ : Set (Par M.space)} {B : Set M.space} {T : Set (Par M.space)}

/-- A cell of one of the two ends of the collar, at height `s`. -/
def capCell (M : PLCellsData) (s : ℝ) (σ : Par M.space) : Par (Euc (M.amb + 1)) :=
  ⟨σ.1, fun v => ins s (M.emb (σ.2 v))⟩

/-- The cells of the collared triangulation. -/
def Good (M : PLCellsData) (U₀ T : Set (Par M.space)) (c : Par (Euc (M.amb + 1))) : Prop :=
  (∃ σ ∈ U₀, c = capCell M 0 σ) ∨ (∃ q ∈ T, c = capCell M 1 q) ∨
  ∃ q ∈ T, ∃ n : ℕ, ∃ V : Fin (n + 1) → Euc (q.1 + 2),
    ∃ κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1))),
      Adm M U₀ q V κ ∧ κ (Fin.last n) ≠ none ∧ c = ⟨n, cm M q V⟩

/-- The exterior collar of `M`. -/
def Wset (M : PLCellsData) (B : Set M.space) : Set (Euc (M.amb + 1)) :=
  (ins 0 '' M.carrier) ∪ {v | ∃ x ∈ M.emb '' B, ∃ t ∈ Set.Icc (0 : ℝ) 1, v = ins t x}

lemma mem_Wset_zero (x : M.space) : ins 0 (M.emb x) ∈ Wset M B :=
  Or.inl ⟨M.emb x, mem_range_self x, rfl⟩

lemma mem_Wset_side {x : M.space} (hx : x ∈ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ins t (M.emb x) ∈ Wset M B :=
  Or.inr ⟨M.emb x, mem_image_of_mem _ hx, t, ht, rfl⟩

lemma good_range (hS : Setup M B U₀ T) {c : Par (Euc (M.amb + 1))} (hc : Good M U₀ T c) :
    range c.2 ⊆ Wset M B := by
  rcases hc with ⟨σ, hσ, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, n, V, κ, h, _, rfl⟩ <;> rintro _ ⟨v, rfl⟩
  · exact mem_Wset_zero _
  · exact mem_Wset_side (hS.subT q hq (mem_range_self v)) (right_mem_Icc.mpr zero_le_one)
  · exact mem_Wset_side (x := q.2 (clamp q.1 (Fin.tail (mix V v.val))))
      (hS.subT q hq (mem_range_self _)) (mix_mem h v).2

lemma good_nice (hS : Setup M B U₀ T) {c : Par (Euc (M.amb + 1))} (hc : Good M U₀ T c) :
    Function.Injective c.2 ∧ IsPLMap (Subtype.val : Δ c.1 → Euc (c.1 + 1)) c.2 ∧
      ∃ G : Euc (M.amb + 1) → Δ c.1, (∀ v, G (c.2 v) = v) ∧
        IsPLMap (Subtype.val : range c.2 → Euc (M.amb + 1)) (fun w => (G w.val).val) := by
  have cap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ : Par M.space, Nice M σ →
      Function.Injective (capCell M s σ).2 ∧
      IsPLMap (Subtype.val : Δ σ.1 → Euc (σ.1 + 1)) (capCell M s σ).2 ∧
      ∃ G : Euc (M.amb + 1) → Δ σ.1, (∀ v, G ((capCell M s σ).2 v) = v) ∧
        IsPLMap (Subtype.val : range (capCell M s σ).2 → Euc (M.amb + 1))
          (fun w => (G w.val).val) := by
    intro s hs σ hσ
    exact cell_pl M hS.emb hσ
      (consAff (AffineMap.const ℝ (Euc (σ.1 + 1)) s) (AffineMap.id ℝ (Euc (σ.1 + 1))))
      (tailAff (σ.1 + 1)) (fun v => tail_ins s v.val) (fun v => ins_mem_prism v.property hs)
      (capCell M s σ).2 (fun v => (φ_ins M σ s v).symm)
  rcases hc with ⟨σ, hσ, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, n, V, κ, h, _, rfl⟩
  · exact cap 0 (left_mem_Icc.mpr zero_le_one) σ (hS.niceU σ hσ)
  · exact cap 1 (right_mem_Icc.mpr zero_le_one) q (hS.niceT q hq)
  · obtain ⟨R, hR⟩ := adm_retract hS hq h
    exact cell_pl M hS.emb (hS.niceT q hq) (mix V).toAffineMap R hR (fun v => mix_mem h v)
      (cm M q V) (fun _ => rfl)

lemma good_face (hS : Setup M B U₀ T) {c : Par (Euc (M.amb + 1))} (hc : Good M U₀ T c)
    (s : (simplexCells c.1).S) :
    Good M U₀ T ⟨simplexFaceIndex.child c.1 s, c.2 ∘ simplexFaceIndex.incl c.1 s⟩ := by
  rcases hc with ⟨σ, hσ, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, n, V, κ, h, _, rfl⟩
  · exact Or.inl ⟨_, hS.closedU σ hσ s, rfl⟩
  · exact Or.inr (Or.inl ⟨_, hS.closedT q hq s, rfl⟩)
  · have hf : cm M q V ∘ simplexFaceIndex.incl n s = cm M q (V ∘ simplexFaceEmb n s) := by
      funext v
      show φ M q (mix V (simplexFaceIndex.incl n s v).val) =
        φ M q (mix (V ∘ simplexFaceEmb n s) v.val)
      rw [incl_eq_pushS]
      exact congrArg (φ M q) (mix_push V _ _)
    have hA := adm_comp h _ (simplexFaceEmb n s).strictMono
    show Good M U₀ T ⟨s.1.card - 1, cm M q V ∘ simplexFaceIndex.incl n s⟩
    rw [hf]
    by_cases hk : (κ ∘ simplexFaceEmb n s) (Fin.last (s.1.card - 1)) = none
    · rcases base_cell hS hq hA (all_none hA hk) with ⟨τ, hτ, hc1, _⟩ | ⟨τ, hτ, hc1, _⟩
      · refine Or.inl ⟨_, hτ, ?_⟩
        rw [funext hc1]; rfl
      · refine Or.inr (Or.inl ⟨_, hτ, ?_⟩)
        rw [funext hc1]; rfl
    · exact Or.inr (Or.inr ⟨q, hq, _, _, _, hA, hk, rfl⟩)

lemma good_exists (hS : Setup M B U₀ T) {w : Euc (M.amb + 1)} (hw : w ∈ Wset M B) :
    ∃ c, Good M U₀ T c ∧ ∃ v : Δ c.1, (∀ j, 0 < v.val j) ∧ c.2 v = w := by
  have bot : ∀ x : M.space, ∃ c, Good M U₀ T c ∧
      ∃ v : Δ c.1, (∀ j, 0 < v.val j) ∧ c.2 v = ins 0 (M.emb x) := by
    intro x
    obtain ⟨σ, ⟨hσ, v, hv, hx⟩, _⟩ := hS.uniqU x
    refine ⟨capCell M 0 σ, Or.inl ⟨σ, hσ, rfl⟩, v, hv, ?_⟩
    show ins 0 (M.emb (σ.2 v)) = ins 0 (M.emb x)
    rw [hx]
  rcases hw with ⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, t, ht, rfl⟩
  · exact bot x
  · rcases ht.1.eq_or_lt with h0 | h0
    · subst h0; exact bot x
    obtain ⟨q, ⟨hq, lam, hlam, hql⟩, _⟩ := hS.uniqT x hx
    rcases ht.2.eq_or_lt with h1 | h1
    · refine ⟨capCell M 1 q, Or.inr (Or.inl ⟨q, hq, rfl⟩), lam, hlam, ?_⟩
      show ins 1 (M.emb (q.2 lam)) = ins t (M.emb x)
      rw [hql, h1]
    · obtain ⟨n, V, κ, h, hk, v, hv, hm⟩ := cone_exists hS q.1 q.2 hq lam hlam t h0 h1
      refine ⟨⟨n, cm M q V⟩, Or.inr (Or.inr ⟨q, hq, n, V, κ, h, hk, rfl⟩), v, hv, ?_⟩
      show φ M q (mix V v.val) = ins t (M.emb x)
      rw [hm, φ_ins, hql]

lemma good_unique (hS : Setup M B U₀ T) {c c' : Par (Euc (M.amb + 1))} (hc : Good M U₀ T c)
    (hc' : Good M U₀ T c') (v : Δ c.1) (v' : Δ c'.1) (hv : ∀ j, 0 < v.val j)
    (hv' : ∀ j, 0 < v'.val j) (heq : c.2 v = c'.2 v') : c = c' := by
  have cone : ∀ (q : Par M.space) (n : ℕ) (V : Fin (n + 1) → Euc (q.1 + 2)) (u : Δ n),
      cm M q V u = ins (mix V u.val 0) (M.emb (q.2 (clamp q.1 (Fin.tail (mix V u.val))))) :=
    fun _ _ _ _ => rfl
  rcases hc with ⟨σ, hσ, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, n, V, κ, h, hk, rfl⟩ <;>
    rcases hc' with ⟨σ', hσ', rfl⟩ | ⟨q', hq', rfl⟩ | ⟨q', hq', n', V', κ', h', hk', rfl⟩
  · change ins 0 (M.emb (σ.2 v)) = ins 0 (M.emb (σ'.2 v')) at heq
    have hx := hS.emb (ins_injective heq).2
    obtain ⟨p, _, hu⟩ := hS.uniqU (σ.2 v)
    exact congrArg (capCell M 0)
      ((hu σ ⟨hσ, v, hv, rfl⟩).trans (hu σ' ⟨hσ', v', hv', hx.symm⟩).symm)
  · change ins 0 (M.emb (σ.2 v)) = ins 1 (M.emb (q'.2 v')) at heq
    exact absurd (ins_injective heq).1 zero_ne_one
  · change ins 0 (M.emb (σ.2 v)) = cm M q' V' v' at heq
    rw [cone] at heq
    have h1 := (cone_time h' hk' v' hv').1
    rw [← (ins_injective heq).1] at h1
    exact absurd h1 (lt_irrefl _)
  · change ins 1 (M.emb (q.2 v)) = ins 0 (M.emb (σ'.2 v')) at heq
    exact absurd (ins_injective heq).1 one_ne_zero
  · change ins 1 (M.emb (q.2 v)) = ins 1 (M.emb (q'.2 v')) at heq
    have hx := hS.emb (ins_injective heq).2
    obtain ⟨p, _, hu⟩ := hS.uniqT (q.2 v) (hS.subT q hq (mem_range_self v))
    exact congrArg (capCell M 1)
      ((hu q ⟨hq, v, hv, rfl⟩).trans (hu q' ⟨hq', v', hv', hx.symm⟩).symm)
  · change ins 1 (M.emb (q.2 v)) = cm M q' V' v' at heq
    rw [cone] at heq
    have h1 := (cone_time h' hk' v' hv').2
    rw [← (ins_injective heq).1] at h1
    exact absurd h1 (lt_irrefl _)
  · change cm M q V v = ins 0 (M.emb (σ'.2 v')) at heq
    rw [cone] at heq
    have h1 := (cone_time h hk v hv).1
    rw [(ins_injective heq).1] at h1
    exact absurd h1 (lt_irrefl _)
  · change cm M q V v = ins 1 (M.emb (q'.2 v')) at heq
    rw [cone] at heq
    have h1 := (cone_time h hk v hv).2
    rw [(ins_injective heq).1] at h1
    exact absurd h1 (lt_irrefl _)
  · exact cone_unique hS n q q' hq hq' V κ h hk n' V' κ' h' hk' v v' hv hv' heq

/-! ### Finiteness -/

/-- The possible vertices of the cells in the prism over `q`. -/
def Pts (U₀ : Set (Par M.space)) (q : Par M.space) : Set (Euc (q.1 + 2)) :=
  range (fun S : Finset (Fin (q.1 + 1)) => cpt S) ∪
  (⋃ σ ∈ U₀, ⋃ a : Fin (σ.1 + 1),
    (fun w : Δ q.1 => (ins 0 w.val : Euc (q.1 + 2))) '' {w | q.2 w = σ.2 (vtxS a)}) ∪
  range (fun a : Fin (q.1 + 1) => (ins 1 (vtx a) : Euc (q.1 + 2)))

lemma cone_finite (hS : Setup M B U₀ T) {q : Par M.space} (hq : q ∈ T) :
    {c : Par (Euc (M.amb + 1)) | ∃ n : ℕ, ∃ V : Fin (n + 1) → Euc (q.1 + 2),
      ∃ κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1))),
        Adm M U₀ q V κ ∧ c = ⟨n, cm M q V⟩}.Finite := by
  have hP : (Pts U₀ q).Finite := by
    refine ((finite_range _).union (hS.finU.biUnion fun σ _ => finite_iUnion fun a => ?_)).union
      (finite_range _)
    refine Set.Finite.image _ (Set.Subsingleton.finite fun x hx y hy => ?_)
    exact (hS.niceT q hq).inj (Eq.trans hx (Eq.symm hy))
  obtain ⟨N, hN⟩ : ∃ N, N = hP.toFinset.card := ⟨_, rfl⟩
  haveI : Finite (Pts U₀ q) := hP.to_subtype
  refine Set.Finite.subset (Set.finite_iUnion (fun n : Fin N =>
    Set.finite_range (fun V : Fin (n.val + 1) → Pts U₀ q =>
      (⟨n.val, cm M q (fun i => (V i).val)⟩ : Par (Euc (M.amb + 1)))))) ?_
  rintro c ⟨n, V, κ, h, rfl⟩
  have hmem : ∀ i, V i ∈ Pts U₀ q := by
    intro i
    cases hk : κ i with
    | some S =>
      rw [(h.cone i S hk).2]
      exact Or.inl (Or.inl ⟨S, rfl⟩)
    | none =>
      rcases h.base with ⟨σ, hσ, L, g, _, hV, hL⟩ | ⟨g, _, hV⟩
      · obtain ⟨w, hw, ew⟩ := hL (vtxS (g i)) (fun a ha => ⟨i, hk, by
          by_contra hne
          apply ha
          show vtx (g i) a = 0
          simp [vtx, Pi.single_apply, Ne.symm hne]⟩)
        refine Or.inl (Or.inr ?_)
        rw [hV i hk]
        refine mem_iUnion₂.mpr ⟨σ, hσ, mem_iUnion.mpr ⟨g i, w, hw, ?_⟩⟩
        show (ins 0 w.val : Euc (q.1 + 2)) = ins 0 (L (vtx (g i)))
        rw [ew]
        rfl
      · exact Or.inr ⟨g i, (hV i hk).symm⟩
  have hn : n < N := by
    have hinj := adm_injective hS hq h
    have h1 : (Finset.univ.image V).card ≤ hP.toFinset.card := Finset.card_le_card (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hP.mem_toFinset.mpr (hmem i))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
    omega
  exact mem_iUnion.mpr ⟨⟨n, hn⟩, fun i => ⟨V i, hmem i⟩, rfl⟩

lemma good_finite (hS : Setup M B U₀ T) : {c | Good M U₀ T c}.Finite := by
  have h1 : (capCell M 0 '' U₀).Finite := hS.finU.image _
  have h2 : (capCell M 1 '' T).Finite := hS.finT.image _
  have h3 : (⋃ q ∈ T, {c : Par (Euc (M.amb + 1)) | ∃ n : ℕ, ∃ V : Fin (n + 1) → Euc (q.1 + 2),
      ∃ κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1))),
        Adm M U₀ q V κ ∧ c = ⟨n, cm M q V⟩}).Finite :=
    hS.finT.biUnion fun q hq => cone_finite hS hq
  refine ((h1.union h2).union h3).subset ?_
  rintro c (⟨σ, hσ, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, n, V, κ, h, _, rfl⟩)
  · exact Or.inl (Or.inl (mem_image_of_mem _ hσ))
  · exact Or.inl (Or.inr (mem_image_of_mem _ hq))
  · exact Or.inr (mem_iUnion₂.mpr ⟨q, hq, n, V, κ, h, rfl⟩)

/-! ### Transport back to `M` -/

lemma par_comp_injective {X Y : Type} {g : X → Y} (hg : Function.Injective g) :
    Function.Injective (fun p : Par X => (⟨p.1, g ∘ p.2⟩ : Par Y)) := by
  rintro ⟨n, f⟩ ⟨m, f'⟩ h
  have h1 : n = m := congrArg Sigma.fst h
  subst h1
  have h2 : g ∘ f = g ∘ f' := sigma_mk_injective h
  have h3 : f = f' := funext fun v => hg (congrFun h2 v)
  rw [h3]

lemma isPLMap_reindex {X Y : Type} {a b : ℕ} {e : X → Euc a} {f : X → Euc b} (j : Y → X)
    (h : IsPLMap e f) : IsPLMap (e ∘ j) (f ∘ j) := by
  obtain ⟨T, hcov, hT⟩ := h
  refine ⟨T, (range_comp_subset_range j e).trans hcov, fun σ hσ => ?_⟩
  obtain ⟨L, hL⟩ := hT σ hσ
  exact ⟨L, fun y hy => hL (j y) hy⟩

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
  ∀ (M : PLCellsData), M.IsPLCells →
    let B : Set M.space := {x | M.strat x ≠ M.top}
    ∀ T, Tri M B T → ∃ U, Tri M Set.univ U ∧ T ⊆ U ∧
      ∀ p ∈ U, (∃ v : (simplexCells p.1).space, (∀ j, 0 < v.val j) ∧ p.2 v ∈ B) → p ∈ T := by
  intro Tri M hM B T hT
  obtain ⟨U₀, ⟨hfin0, htri0, huniq0⟩, _, hrel⟩ := MFPLTriCore.proved M hM T hT
  obtain ⟨hfinT, htriT, huniqT⟩ := hT
  have hS : Setup M B U₀ T :=
    { emb := hM.1
      finU := hfin0
      finT := hfinT
      niceU := fun p hp => ⟨(htri0 p hp).1, (htri0 p hp).2.2.1, (htri0 p hp).2.2.2.1⟩
      niceT := fun p hp => ⟨(htriT p hp).1, (htriT p hp).2.2.1, (htriT p hp).2.2.2.1⟩
      closedU := fun p hp s => (htri0 p hp).2.2.2.2 s
      closedT := fun p hp s => (htriT p hp).2.2.2.2 s
      subT := fun p hp => (htriT p hp).2.1
      uniqU := fun x => huniq0 x (mem_univ x)
      uniqT := huniqT
      rel := hrel }
  obtain ⟨e, he⟩ : ∃ e : PLEquiv (Subtype.val : Wset M B → Euc (M.amb + 1))
      (Subtype.val : M.carrier → Euc M.amb),
      ∀ (v : Wset M B) (x : Euc M.amb), x ∈ M.emb '' B → v.val = ins 1 x →
        (e.toEquiv v).val = x :=
    MFPLCollar.proved M hM
  have hcar : ∀ x : M.space, M.emb x ∈ M.carrier := fun x => mem_range_self x
  obtain ⟨F, hF⟩ : ∃ F : M.space → Euc (M.amb + 1),
      ∀ x, F x = (e.toEquiv.symm ⟨M.emb x, hcar x⟩).val := ⟨_, fun _ => rfl⟩
  have hFW : ∀ x, F x ∈ Wset M B := fun x => by rw [hF]; exact (e.toEquiv.symm _).property
  have hFinj : Function.Injective F := by
    intro x y hxy
    rw [hF, hF] at hxy
    have h1 := e.toEquiv.symm.injective (Subtype.ext hxy)
    exact hM.1 (congrArg Subtype.val h1)
  have hemb : ∀ x, (e.toEquiv ⟨F x, hFW x⟩).val = M.emb x := by
    intro x
    have h1 : (⟨F x, hFW x⟩ : Wset M B) = e.toEquiv.symm ⟨M.emb x, hcar x⟩ := Subtype.ext (hF x)
    rw [h1, e.toEquiv.apply_symm_apply]
  have hsurj : ∀ w ∈ Wset M B, ∃ x, F x = w := by
    intro w hw
    obtain ⟨x, hx⟩ := (e.toEquiv ⟨w, hw⟩).property
    refine ⟨x, ?_⟩
    have h1 : (⟨M.emb x, hcar x⟩ : M.carrier) = e.toEquiv ⟨w, hw⟩ := Subtype.ext hx
    rw [hF, h1, e.toEquiv.symm_apply_apply]
  have hbdry : ∀ x ∈ B, F x = ins 1 (M.emb x) := by
    intro x hx
    have hw : ins 1 (M.emb x) ∈ Wset M B := mem_Wset_side hx (right_mem_Icc.mpr zero_le_one)
    have h1 := he ⟨_, hw⟩ (M.emb x) (mem_image_of_mem _ hx) rfl
    have h2 : (⟨M.emb x, hcar x⟩ : M.carrier) = e.toEquiv ⟨_, hw⟩ := Subtype.ext h1.symm
    rw [hF, h2, e.toEquiv.symm_apply_apply]
  have hlift : ∀ c : Par (Euc (M.amb + 1)), range c.2 ⊆ Wset M B →
      ∃ p : Par M.space, (⟨p.1, F ∘ p.2⟩ : Par (Euc (M.amb + 1))) = c := by
    rintro ⟨n, f⟩ hf
    have h1 : ∀ v, ∃ x, F x = f v := fun v => hsurj _ (hf (mem_range_self v))
    choose g hg using h1
    refine ⟨⟨n, g⟩, ?_⟩
    have h2 : F ∘ g = f := funext hg
    show (⟨n, F ∘ g⟩ : Par (Euc (M.amb + 1))) = ⟨n, f⟩
    rw [h2]
  have htopF : ∀ q ∈ T, (⟨q.1, F ∘ q.2⟩ : Par (Euc (M.amb + 1))) = capCell M 1 q := by
    intro q hq
    have h1 : F ∘ q.2 = fun v => ins 1 (M.emb (q.2 v)) :=
      funext fun v => hbdry _ (hS.subT q hq (mem_range_self v))
    rw [h1]
    rfl
  obtain ⟨U, hU⟩ : ∃ U : Set (Par M.space),
      ∀ p, p ∈ U ↔ Good M U₀ T ⟨p.1, F ∘ p.2⟩ :=
    ⟨{p | Good M U₀ T ⟨p.1, F ∘ p.2⟩}, fun _ => Iff.rfl⟩
  have hUfin : U.Finite := by
    have h1 : U = (fun p : Par M.space => (⟨p.1, F ∘ p.2⟩ : Par (Euc (M.amb + 1)))) ⁻¹'
        {c | Good M U₀ T c} := Set.ext fun p => hU p
    rw [h1]
    exact Set.Finite.preimage (par_comp_injective hFinj).injOn (good_finite hS)
  refine ⟨U, ⟨hUfin, fun p hp => ?_, fun x _ => ?_⟩, ?_, ?_⟩
  · have hg := (hU p).mp hp
    obtain ⟨hinj, hpl, G, hG, hGpl⟩ := good_nice hS hg
    refine ⟨Function.Injective.of_comp hinj, subset_univ _, ?_, ⟨fun x => G (F x), fun v => hG v, ?_⟩,
      fun s => (hU _).mpr (good_face hS hg s)⟩
    · have h2 := MFChainOps.IsPLMap.comp (e := (Subtype.val : Δ p.1 → Euc (p.1 + 1)))
        (h := fun v => (⟨F (p.2 v), hFW _⟩ : Wset M B))
        (e' := (Subtype.val : Wset M B → Euc (M.amb + 1)))
        (g := fun w => (e.toEquiv w).val) hpl e.pl
      have h3 : (fun v => M.emb (p.2 v)) = fun v => (e.toEquiv ⟨F (p.2 v), hFW _⟩).val :=
        funext fun v => (hemb (p.2 v)).symm
      rw [h3]
      exact h2
    · have h1 := isPLMap_reindex
        (fun x : range p.2 => (⟨M.emb x.val, hcar _⟩ : M.carrier)) e.pl_symm
      have h2 : IsPLMap (fun x : range p.2 => M.emb x.val) (fun x => F x.val) := by
        have h3 : (fun x : range p.2 => F x.val) =
            fun x => (e.toEquiv.symm ⟨M.emb x.val, hcar _⟩).val := funext fun x => hF _
        rw [h3]
        exact h1
      have hmem : ∀ x : range p.2, F x.val ∈ range (F ∘ p.2) := by
        rintro ⟨_, v, rfl⟩
        exact ⟨v, rfl⟩
      exact MFChainOps.IsPLMap.comp (e := fun x : range p.2 => M.emb x.val)
        (h := fun x => (⟨F x.val, hmem x⟩ : range (F ∘ p.2)))
        (e' := (Subtype.val : range (F ∘ p.2) → Euc (M.amb + 1)))
        (g := fun w => (G w.val).val) h2 hGpl
  · obtain ⟨c, hc, v, hv, hcv⟩ := good_exists hS (hFW x)
    obtain ⟨p, hp⟩ := hlift c (good_range hS hc)
    subst hp
    refine ⟨p, ⟨(hU p).mpr hc, v, hv, hFinj hcv⟩, fun p' hp' => ?_⟩
    obtain ⟨hp', v', hv', hx'⟩ := hp'
    apply par_comp_injective hFinj
    refine good_unique hS ((hU p').mp hp') hc v' v hv' hv ?_
    show F (p'.2 v') = F (p.2 v)
    rw [hx', hFinj hcv]
  · intro q hq
    refine (hU q).mpr ?_
    rw [htopF q hq]
    exact Or.inr (Or.inl ⟨q, hq, rfl⟩)
  · rintro p hp ⟨v, hv, hB⟩
    obtain ⟨q, ⟨hq, w, hw, hqw⟩, _⟩ := hS.uniqT (p.2 v) hB
    have htop : Good M U₀ T (capCell M 1 q) := Or.inr (Or.inl ⟨q, hq, rfl⟩)
    have heq : (⟨p.1, F ∘ p.2⟩ : Par (Euc (M.amb + 1))) = capCell M 1 q :=
      good_unique hS ((hU p).mp hp) htop v w hv hw (by
        show F (p.2 v) = ins 1 (M.emb (q.2 w))
        rw [hqw]
        exact hbdry _ hB)
    have h1 : p = q := by
      apply par_comp_injective hFinj
      exact heq.trans (htopF q hq).symm
    rw [h1]
    exact hq

end ImplicitAtlas.Full.EQ.MFPLTriRel

end

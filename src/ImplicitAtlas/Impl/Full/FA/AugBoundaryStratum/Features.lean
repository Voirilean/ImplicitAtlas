import ImplicitAtlas.Specs.Full.FA.FModuleStrata
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Combinatorics
import ImplicitAtlas.Impl.Full.FA.ProductStepFactors
import ImplicitAtlas.Impl.Full.FA.FaceStepFactors

/-!
# The strata of a flow triple as sets of features

A decomposition is determined by its features: the omitted vertices and the interior
breakpoints.  The order is reverse inclusion of feature sets, every set of features of a
stratum is realised by a coarser stratum, and the codimension is the number of features.
-/

noncomputable section

open CategoryTheory
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.CofibrantExists

universe v u

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

/-- A feature of a decomposition: an omitted vertex or an interior breakpoint. -/
abbrev Feature (t : FlowTriple P) : Type _ := Fin (t.n + 1) ⊕ (Fin (t.n + 1) × P.total)

/-- The two breakpoints common to all decompositions. -/
def ends (t : FlowTriple P) : Finset (Fin (t.n + 1) × P.total) :=
  {(0, ⟨Z.vertex t.σ, t.p⟩), (Fin.last t.n, ⟨Z.lastVertex t.σ, t.q⟩)}

def chainSet (u : FlowFactors t) : Finset (Fin (t.n + 1)) := Finset.univ.image u.j

def bpSet (u : FlowFactors t) : Finset (Fin (t.n + 1) × P.total) := Finset.univ.image (bp u)

/-- The omitted vertices and the interior breakpoints of `u`. -/
def feats (u : FlowFactors t) : Finset (Feature t) :=
  (chainSet u)ᶜ.image Sum.inl ∪ (bpSet u \ ends t).image Sum.inr

theorem inl_mem_feats (u : FlowFactors t) (v : Fin (t.n + 1)) :
    Sum.inl v ∈ feats u ↔ v ∉ chainSet u := by
  simp [feats]

theorem inr_mem_feats (u : FlowFactors t) (x : Fin (t.n + 1) × P.total) :
    Sum.inr x ∈ feats u ↔ x ∈ bpSet u ∧ x ∉ ends t := by
  simp [feats]

theorem ends_subset (u : FlowFactors t) : ends t ⊆ bpSet u := by
  intro x hx
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, bp_zero u⟩
  · exact Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, bp_last u⟩

theorem card_ends (u : FlowFactors t) : (ends t).card = 2 := by
  have hm := u.m_pos
  have h : bp u 0 ≠ bp u (Fin.last u.m) := fun e => by
    have := congrArg Fin.val (bp_inj u e)
    simp at this
    omega
  rw [bp_zero, bp_last] at h
  exact Finset.card_pair h

theorem card_chainSet (u : FlowFactors t) : (chainSet u).card = u.ell + 1 := by
  rw [chainSet, Finset.card_image_of_injective _ u.j_mono.injective, Finset.card_univ,
    Fintype.card_fin]

theorem card_bpSet (u : FlowFactors t) : (bpSet u).card = u.m + 1 := by
  rw [bpSet, Finset.card_image_of_injective _ (fun _ _ h => bp_inj u h), Finset.card_univ,
    Fintype.card_fin]

theorem card_feats (u : FlowFactors t) : (feats u).card = u.codim := by
  have h1 : Disjoint ((chainSet u)ᶜ.image (Sum.inl : _ → Feature t))
      ((bpSet u \ ends t).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨_, _, h⟩ := Finset.mem_image.1 hy
    exact Sum.inr_ne_inl h
  rw [feats, Finset.card_union_of_disjoint h1,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_compl,
    Finset.card_sdiff (ends_subset u), card_chainSet, card_bpSet, card_ends u,
    Fintype.card_fin]
  have hm := u.m_pos
  have hl := u.ell_le
  simp only [FlowFactors.codim]
  omega

theorem le_iff_feats (u u' : FlowFactors t) : u ≤ u' ↔ feats u' ⊆ feats u := by
  constructor
  · intro h
    obtain ⟨d⟩ := (le_def u u').mp h
    intro x hx
    rcases x with v | x
    · rw [inl_mem_feats] at hx ⊢
      intro hv
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      exact hx (Finset.mem_image.2 ⟨d.ιj k, Finset.mem_univ _, d.j_comp k⟩)
    · rw [inr_mem_feats] at hx ⊢
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx.1
      exact ⟨Finset.mem_image.2 ⟨d.ιa i, Finset.mem_univ _, bp_coarsen d i⟩, hx.2⟩
  · intro h
    refine le_of_sets (fun k => ?_) (fun i => ?_)
    · have : u.j k ∈ chainSet u' := by
        by_contra hn
        have := h ((inl_mem_feats u' _).2 hn)
        rw [inl_mem_feats] at this
        exact this (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
      obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 this
      exact ⟨k', hk'⟩
    · have : bp u' i ∈ bpSet u := by
        by_cases he : bp u' i ∈ ends t
        · exact ends_subset u he
        · have h2 := h ((inr_mem_feats u' _).2
            ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, he⟩)
          exact ((inr_mem_feats u _).1 h2).1
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
      exact ⟨j, hj⟩

theorem feats_injective : Function.Injective (feats (t := t)) := fun u u' h =>
  le_antisymm ((le_iff_feats u u').2 h.ge) ((le_iff_feats u' u).2 h.le)

/-! ## Realisation of a set of features -/

section Coarsen

variable (u : FlowFactors t) (V : Finset (Fin (t.n + 1))) (hV : chainSet u ⊆ V)
  (I : Finset (Fin (u.m + 1))) (h0 : (0 : Fin (u.m + 1)) ∈ I) (hl : Fin.last u.m ∈ I)

include hV in
theorem j_mem (k : Fin (u.ell + 1)) : u.j k ∈ V :=
  hV (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)

include hV in
theorem card_V : V.card = V.card - 1 + 1 := by
  have : 0 < V.card := Finset.card_pos.2 ⟨_, j_mem u V hV 0⟩
  omega

include h0 hl in
theorem card_I : I.card = I.card - 1 + 1 := by
  have : 0 < I.card := Finset.card_pos.2 ⟨_, h0⟩
  omega

include h0 hl in
theorem card_I_pos : 0 < I.card - 1 := by
  have hm := u.m_pos
  have : 1 < I.card := Finset.one_lt_card.2 ⟨0, h0, Fin.last u.m, hl, fun e => by
    have := congrArg Fin.val e
    simp at this
    omega⟩
  omega

/-- The kept vertices. -/
def jNew : Fin (V.card - 1 + 1) ↪o Fin (t.n + 1) := V.orderEmbOfFin (card_V u V hV)

/-- The kept breakpoints. -/
def iNew : Fin (I.card - 1 + 1) ↪o Fin (u.m + 1) := I.orderEmbOfFin (card_I u I h0 hl)

/-- The chain position of a kept breakpoint. -/
def aNew (k : Fin (I.card - 1 + 1)) : Fin (V.card - 1 + 1) :=
  (V.orderIsoOfFin (card_V u V hV)).symm ⟨u.j (u.a (iNew u I h0 hl k)), j_mem u V hV _⟩

theorem jNew_aNew (k : Fin (I.card - 1 + 1)) :
    jNew u V hV (aNew u V hV I h0 hl k) = u.j (u.a (iNew u I h0 hl k)) := by
  have := (V.orderIsoOfFin (card_V u V hV)).apply_symm_apply
    ⟨u.j (u.a (iNew u I h0 hl k)), j_mem u V hV _⟩
  exact congrArg Subtype.val this

theorem iNew_zero : iNew u I h0 hl 0 = 0 := by
  apply le_antisymm ?_ (Fin.zero_le _)
  have : (0 : Fin (u.m + 1)) ∈ Set.range (iNew u I h0 hl) := by
    rw [iNew, Finset.range_orderEmbOfFin]
    exact h0
  obtain ⟨k, hk⟩ := this
  calc iNew u I h0 hl 0 ≤ iNew u I h0 hl k := (iNew u I h0 hl).monotone (Fin.zero_le _)
    _ = 0 := hk

theorem iNew_last : iNew u I h0 hl (Fin.last _) = Fin.last u.m := by
  apply le_antisymm (Fin.le_last _)
  have : Fin.last u.m ∈ Set.range (iNew u I h0 hl) := by
    rw [iNew, Finset.range_orderEmbOfFin]
    exact hl
  obtain ⟨k, hk⟩ := this
  calc Fin.last u.m = iNew u I h0 hl k := hk.symm
    _ ≤ _ := (iNew u I h0 hl).monotone (Fin.le_last _)

theorem vertexAt_new (k : Fin (I.card - 1 + 1)) :
    Z.vertexAt t.σ (u.j (u.a (iNew u I h0 hl k))) =
      Z.vertexAt t.σ (jNew u V hV (aNew u V hV I h0 hl k)) := by
  rw [jNew_aNew]

def labelNew (k : Fin (I.card - 1 + 1)) :
    P.gen (Z.vertexAt t.σ (jNew u V hV (aNew u V hV I h0 hl k))) :=
  cast (congrArg P.gen (vertexAt_new u V hV I h0 hl k)) (u.label (iNew u I h0 hl k))

theorem total_labelNew (k : Fin (I.card - 1 + 1)) :
    (⟨_, labelNew u V hV I h0 hl k⟩ : P.total) = ⟨_, u.label (iNew u I h0 hl k)⟩ :=
  total_cast (vertexAt_new u V hV I h0 hl k) _

/-- The coarsening of `u` with chain `V` and breakpoints indexed by `I`. -/
def coarsen : FlowFactors t where
  m := I.card - 1
  ell := V.card - 1
  j := jNew u V hV
  j_mono := (jNew u V hV).strictMono
  j_first := by
    apply le_antisymm ?_ (Fin.zero_le _)
    have : (0 : Fin (t.n + 1)) ∈ Set.range (jNew u V hV) := by
      rw [jNew, Finset.range_orderEmbOfFin]
      exact u.j_first ▸ j_mem u V hV 0
    obtain ⟨k, hk⟩ := this
    calc jNew u V hV 0 ≤ jNew u V hV k := (jNew u V hV).monotone (Fin.zero_le _)
      _ = 0 := hk
  j_last := by
    apply le_antisymm (Fin.le_last _)
    have : Fin.last t.n ∈ Set.range (jNew u V hV) := by
      rw [jNew, Finset.range_orderEmbOfFin]
      exact u.j_last ▸ j_mem u V hV (Fin.last _)
    obtain ⟨k, hk⟩ := this
    calc Fin.last t.n = jNew u V hV k := hk.symm
      _ ≤ _ := (jNew u V hV).monotone (Fin.le_last _)
  a := aNew u V hV I h0 hl
  a_mono := by
    intro x y hxy
    apply (jNew u V hV).le_iff_le.1
    rw [jNew_aNew, jNew_aNew]
    exact u.j_mono.monotone (u.a_mono ((iNew u I h0 hl).monotone hxy))
  a_first := by
    apply (jNew u V hV).injective
    rw [jNew_aNew, iNew_zero, u.a_first, u.j_first]
    symm
    apply le_antisymm ?_ (Fin.zero_le _)
    have : (0 : Fin (t.n + 1)) ∈ Set.range (jNew u V hV) := by
      rw [jNew, Finset.range_orderEmbOfFin]
      exact u.j_first ▸ j_mem u V hV 0
    obtain ⟨k, hk⟩ := this
    calc jNew u V hV 0 ≤ jNew u V hV k := (jNew u V hV).monotone (Fin.zero_le _)
      _ = 0 := hk
  a_last := by
    apply (jNew u V hV).injective
    rw [jNew_aNew, iNew_last, u.a_last, u.j_last]
    symm
    apply le_antisymm (Fin.le_last _)
    have : Fin.last t.n ∈ Set.range (jNew u V hV) := by
      rw [jNew, Finset.range_orderEmbOfFin]
      exact u.j_last ▸ j_mem u V hV (Fin.last _)
    obtain ⟨k, hk⟩ := this
    calc Fin.last t.n = jNew u V hV k := hk.symm
      _ ≤ _ := (jNew u V hV).monotone (Fin.le_last _)
  label := labelNew u V hV I h0 hl
  label_first := by
    rw [total_labelNew, iNew_zero]
    exact u.label_first
  label_last := by
    rw [total_labelNew, iNew_last]
    exact u.label_last
  admissible := by
    intro i
    have hlt : iNew u I h0 hl i.castSucc < iNew u I h0 hl i.succ :=
      (iNew u I h0 hl).strictMono i.castSucc_lt_succ
    rcases lt_or_eq_of_le (u.a_mono hlt.le) with h | h
    · left
      apply (jNew u V hV).lt_iff_lt.1
      rw [jNew_aNew, jNew_aNew]
      exact u.j_mono h
    · right
      have e1 := total_labelNew u V hV I h0 hl i.castSucc
      have e2 := total_labelNew u V hV I h0 hl i.succ
      have h1 := congrArg (fun z : P.total => P.action z.1 z.2) e1
      have h2 := congrArg (fun z : P.total => P.action z.1 z.2) e2
      dsimp only at h1 h2
      rw [h1, h2]
      exact lact_lt u hlt h

theorem bp_coarsen' (k : Fin (I.card - 1 + 1)) :
    bp (coarsen u V hV I h0 hl) k = bp u (iNew u I h0 hl k) :=
  Prod.ext (jNew_aNew u V hV I h0 hl k) (total_labelNew u V hV I h0 hl k)

theorem chainSet_coarsen : chainSet (coarsen u V hV I h0 hl) = V := by
  ext v
  rw [chainSet, Finset.mem_image]
  change (∃ k, k ∈ Finset.univ ∧ jNew u V hV k = v) ↔ v ∈ V
  simp only [Finset.mem_univ, true_and]
  exact Set.ext_iff.1 (Finset.range_orderEmbOfFin V (card_V u V hV)) v

theorem bpSet_coarsen : bpSet (coarsen u V hV I h0 hl) = I.image (bp u) := by
  ext x
  rw [bpSet, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨_, Finset.orderEmbOfFin_mem I (card_I u I h0 hl) k, (bp_coarsen' u V hV I h0 hl k).symm⟩
  · rintro ⟨i, hi, rfl⟩
    have : i ∈ Set.range (iNew u I h0 hl) := by
      rw [iNew, Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨k, rfl⟩ := this
    exact ⟨k, Finset.mem_univ _, bp_coarsen' u V hV I h0 hl k⟩

end Coarsen

/-- Every set of features of `u` is the set of features of a coarsening of `u`. -/
theorem exists_feats (u : FlowFactors t) (F : Finset (Feature t)) (hF : F ⊆ feats u) :
    ∃ u' : FlowFactors t, feats u' = F := by
  set V : Finset (Fin (t.n + 1)) := Finset.univ.filter (fun v => Sum.inl v ∉ F) with hVdef
  set I : Finset (Fin (u.m + 1)) :=
    Finset.univ.filter (fun i => i = 0 ∨ i = Fin.last u.m ∨ Sum.inr (bp u i) ∈ F) with hIdef
  have hV : chainSet u ⊆ V := by
    intro v hv
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
    exact (inl_mem_feats u v).1 (hF h) hv
  have h0 : (0 : Fin (u.m + 1)) ∈ I := by simp [hIdef]
  have hl : Fin.last u.m ∈ I := by simp [hIdef]
  refine ⟨coarsen u V hV I h0 hl, ?_⟩
  ext x
  rcases x with v | x
  · rw [inl_mem_feats, chainSet_coarsen]
    simp [hVdef]
  · rw [inr_mem_feats, bpSet_coarsen]
    constructor
    · rintro ⟨hx, he⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rcases (Finset.mem_filter.1 hi).2 with rfl | rfl | h
      · exact absurd (by rw [bp_zero]; simp [ends]) he
      · exact absurd (by rw [bp_last]; simp [ends]) he
      · exact h
    · intro hx
      have h := (inr_mem_feats u x).1 (hF hx)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h.1
      exact ⟨Finset.mem_image.2 ⟨i, Finset.mem_filter.2
        ⟨Finset.mem_univ _, Or.inr (Or.inr hx)⟩, rfl⟩, h.2⟩

/-! ## Strata -/

section Strata

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

/-- Supports are preserved by coarsening. -/
theorem supp_factor_of_le {u u' : FlowFactors t} (h : u ≤ u')
    (hu : ∀ i, W.Supp (u.factor i)) : ∀ i, W.Supp (u'.factor i) := by
  rw [FlowFactors.le_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ hc ih =>
    obtain ⟨c, hcl⟩ := hc
    intro i
    rcases hcl with hpr | hfa
    · rcases c.prod_factor hpr i with ⟨j, e⟩ | ⟨j, l, _, ⟨d⟩⟩
      · rw [e]; exact ih j
      · exact FModule.Supp.of_prodDatum W d (ih j) (ih l)
    · obtain ⟨j, _, e | hd⟩ := c.face_factor hfa i
      · rw [e]; exact ih j
      · obtain ⟨d⟩ := hd
        exact FModule.Supp.of_faceDatum W d (ih j)

theorem strata_le_iff (a b : W.Strata t) : a ≤ b ↔ feats b.1 ⊆ feats a.1 :=
  le_iff_feats a.1 b.1

theorem strata_card_feats (a : W.Strata t) : (feats a.1).card = a.codim := card_feats a.1

theorem strata_feats_injective : Function.Injective (fun a : W.Strata t => feats a.1) :=
  fun _ _ h => Subtype.ext (feats_injective h)

/-- Every subset of the features of a stratum is realised by a larger stratum. -/
theorem strata_exists_feats (a : W.Strata t) (F : Finset (Feature t)) (hF : F ⊆ feats a.1) :
    ∃ b : W.Strata t, a ≤ b ∧ feats b.1 = F := by
  obtain ⟨u', hu'⟩ := exists_feats a.1 F hF
  have hle : a.1 ≤ u' := (le_iff_feats _ _).2 (hu' ▸ hF)
  exact ⟨⟨u', supp_factor_of_le W hle a.2⟩, hle, hu'⟩

end Strata

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end

import ImplicitAtlas.Specs.Full.FA.AugCornerTransport

/-!
# The reference of a product atlas into a product-compatible atlas
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

section Congr

variable {μ : Type} [DecidableEq μ] {lab : GA.Labels.{0, 0} μ} (C : GA.Charts.{0, 0, 0} lab)

def chartCast {K K' : Finset μ} (e : K = K') : C.space K ≃ₜ C.space K' := by
  subst e
  exact Homeomorph.refl _

theorem chartCast_heq {K K' : Finset μ} (e : K = K') (y : C.space K) :
    HEq (chartCast C e y) y := by
  subst e
  exact HEq.rfl

theorem coord_congr {K K' : Finset μ} (e : K = K') {m m' : μ} (hm : m = m') (h : m ∈ K)
    (h' : m' ∈ K') {y : C.space K} {y' : C.space K'} (hy : HEq y y') :
    HEq (C.coord K ⟨m, h⟩ y) (C.coord K' ⟨m', h'⟩ y') := by
  subst e hm
  rw [eq_of_heq hy]

theorem reg_congr {K K' : Finset μ} (e : K = K') {y : C.space K} {y' : C.space K'}
    (hy : HEq y y') : y ∈ C.reg K ↔ y' ∈ C.reg K' := by
  subst e
  rw [eq_of_heq hy]

theorem bd_congr {K K' : Finset μ} (e : K = K') {y : C.space K} {y' : C.space K'}
    (hy : HEq y y') : y ∈ C.bd K ↔ y' ∈ C.bd K' := by
  subst e
  rw [eq_of_heq hy]

theorem footRel_congr (T : GA.Footprints C) {K K' L L' : Finset μ} (eK : K = K') (eL : L = L')
    {y : C.space L} {y' : C.space L'} {x : C.space K} {x' : C.space K'} (hy : HEq y y')
    (hx : HEq x x') : GA.Foot T K L y x ↔ GA.Foot T K' L' y' x' := by
  subst eK eL
  rw [eq_of_heq hy, eq_of_heq hx]

theorem act_congr {K K' : Finset μ} (e : K = K') (g : GA.Gamma lab K) (g' : GA.Gamma lab K')
    (hg : ∀ m (h : m ∈ K) (h' : m ∈ K'), g ⟨m, h⟩ = g' ⟨m, h'⟩) {y : C.space K}
    {y' : C.space K'} (hy : HEq y y') : HEq (C.act K g y) (C.act K' g' y') := by
  subst e
  have : g = g' := funext fun m => hg m.1 m.2 m.2
  rw [this, eq_of_heq hy]

theorem gamma_heq_index {K : Finset μ} (g : GA.Gamma lab K) {m m' : μ} (e : m = m')
    (h : m ∈ K) (h' : m' ∈ K) : HEq (g ⟨m, h⟩) (g ⟨m', h'⟩) := by
  subst e
  exact HEq.rfl

theorem mem_foot_iff (T : GA.Footprints C) {I J : Finset μ} (h : I ⊆ J) (x : C.space I) :
    x ∈ C.foot I J ↔ ∃ y, GA.Foot T I J y x := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := T.surj I J h ⟨x, hx⟩
    exact ⟨z.val, h, z.property, by rw [Subtype.coe_eta, hz]⟩
  · rintro ⟨y, h', z, rfl⟩
    exact (T.psi I J h' ⟨y, z⟩).property

end Congr

section Index

variable {ι κ ι' κ' μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι']
  [DecidableEq κ'] [DecidableEq μ]

theorem productIndex_to (K : Finset (ι ⊕ κ)) : productIndex K.toLeft K.toRight = K := by
  ext s
  rcases s with a | b <;> simp [productIndex]

theorem toLeft_productIndex' (I : Finset ι) (J : Finset κ) : (productIndex I J).toLeft = I := by
  ext a
  simp [productIndex]

theorem toRight_productIndex' (I : Finset ι) (J : Finset κ) : (productIndex I J).toRight = J := by
  ext a
  simp [productIndex]

theorem inl_mem_productIndex_iff (I : Finset ι) (J : Finset κ) (a : ι) :
    Sum.inl a ∈ productIndex I J ↔ a ∈ I := by
  simp [productIndex]

theorem inr_mem_productIndex_iff (I : Finset ι) (J : Finset κ) (b : κ) :
    Sum.inr b ∈ productIndex I J ↔ b ∈ J := by
  simp [productIndex]

variable (f : ι → ι') (gm : κ → κ') (q : ι' ⊕ κ' → μ) (F : ι ⊕ κ → μ)
  (hF : ∀ a, F a = q (Sum.map f gm a))

include hF in
theorem image_disjSum (I : Finset ι) (J : Finset κ) :
    ((I.image f).disjSum (J.image gm)).image q = (productIndex I J).image F := by
  ext m
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases s with a | b
    · rw [Finset.inl_mem_disjSum] at hs
      obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Sum.inl a0, (inl_mem_productIndex_iff I J a0).2 ha0, hF _⟩
    · rw [Finset.inr_mem_disjSum] at hs
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Sum.inr b0, (inr_mem_productIndex_iff I J b0).2 hb0, hF _⟩
  · rintro ⟨a, ha, rfl⟩
    rcases a with a | b
    · exact ⟨Sum.inl (f a), Finset.inl_mem_disjSum.2
        (Finset.mem_image_of_mem f ((inl_mem_productIndex_iff I J a).1 ha)), (hF (Sum.inl a)).symm⟩
    · exact ⟨Sum.inr (gm b), Finset.inr_mem_disjSum.2
        (Finset.mem_image_of_mem gm ((inr_mem_productIndex_iff I J b).1 ha)), (hF (Sum.inr b)).symm⟩

include hF in
theorem image_parts (K : Finset (ι ⊕ κ)) :
    ((K.toLeft.image f).disjSum (K.toRight.image gm)).image q = K.image F := by
  rw [image_disjSum f gm q F hF, productIndex_to]

end Index

section Abs

variable {X Y X' Y' Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
  [TopologicalSpace Y'] [CompactSpace Y'] [T2Space Y']
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι κ ι' κ' μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ] {d e d' e' n : ℤ}
  {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e} {P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)}
  {pA : GA.Atlas X' ι' d'} {pB : GA.Atlas Y' κ' e'} {pT : GA.Atlas Z μ n}
  {f : ι → ι'} {gm : κ → κ'} {q : ι' ⊕ κ' → μ} {F : ι ⊕ κ → μ}
  (hF : ∀ a, F a = q (Sum.map f gm a))
  (c : ∀ I J, P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
  (hA : ∀ I, A.charts.space I ≃ₜ pA.charts.space (I.image f))
  (hB : ∀ J, B.charts.space J ≃ₜ pB.charts.space (J.image gm))
  (hT : ∀ I J, pA.charts.space I × pB.charts.space J ≃ₜ pT.charts.space ((I.disjSum J).image q))

/-- The chart maps of the reference of the product atlas. -/
def prodRef (K : Finset (ι ⊕ κ)) : P.charts.space K ≃ₜ pT.charts.space (K.image F) :=
  (chartCast P.charts (productIndex_to K).symm).trans
    ((c K.toLeft K.toRight).trans (((hA _).prodCongr (hB _)).trans
      ((hT _ _).trans (chartCast pT.charts (image_parts f gm q F hF K)))))

theorem hT_congr {I I' : Finset ι'} {J J' : Finset κ'} (eI : I = I') (eJ : J = J')
    {y : pA.charts.space I} {y' : pA.charts.space I'} {z : pB.charts.space J}
    {z' : pB.charts.space J'} (hy : HEq y y') (hz : HEq z z') :
    HEq (hT I J (y, z)) (hT I' J' (y', z')) := by
  subst eI eJ
  rw [eq_of_heq hy, eq_of_heq hz]

theorem prodRef_heq (I : Finset ι) (J : Finset κ) (K : Finset (ι ⊕ κ))
    (hK : K = productIndex I J) (z : P.charts.space K)
    (z' : P.charts.space (productIndex I J)) (hz : HEq z' z) :
    HEq (prodRef hF c hA hB hT K z)
      (hT (I.image f) (J.image gm) (hA I (c I J z').1, hB J (c I J z').2)) := by
  subst hK
  obtain rfl : z' = z := eq_of_heq hz
  have key : ∀ (I1 : Finset ι) (J1 : Finset κ) (_ : I1 = I) (_ : J1 = J)
      (w : P.charts.space (productIndex I1 J1)), HEq w z' →
      HEq (hT (I1.image f) (J1.image gm) (hA I1 (c I1 J1 w).1, hB J1 (c I1 J1 w).2))
        (hT (I.image f) (J.image gm) (hA I (c I J z').1, hB J (c I J z').2)) := by
    intro I1 J1 h1 h2 w hw
    subst h1 h2
    rw [eq_of_heq hw]
  refine (chartCast_heq pT.charts _ _).trans ?_
  exact key _ _ (toLeft_productIndex' I J) (toRight_productIndex' I J) _
    (chartCast_heq P.charts _ _)

variable {iA : X → X'} {iB : Y → Y'} {r : X' × Y' → Z → Prop}
  (hP : IsProductCharts A B P c)
  (RA : IsRestriction A.toPre pA.toPre f (fun x z => z = iA x) hA)
  (RB : IsRestriction B.toPre pB.toPre gm (fun x z => z = iB x) hB)
  (RT : IsRestrictionOfProd pA.toPre pB.toPre pT.toPre q r hT)

include hP RA RB RT in
theorem prodRef_graph (K K' : Finset (ι ⊕ κ)) (w : P.charts.space K') (y : P.charts.space K) :
    GA.Foot P.transitions K K' w y ↔
      GA.Foot pT.transitions (K.image F) (K'.image F)
        (prodRef hF c hA hB hT K' w) (prodRef hF c hA hB hT K y) := by
  obtain ⟨I, J, rfl⟩ : ∃ I J, K = productIndex I J :=
    ⟨K.toLeft, K.toRight, (productIndex_to K).symm⟩
  obtain ⟨I', J', rfl⟩ : ∃ I J, K' = productIndex I J :=
    ⟨K'.toLeft, K'.toRight, (productIndex_to K').symm⟩
  obtain ⟨_, _, _, _, _, _, _, afoot, _, _, _⟩ := RA
  obtain ⟨_, _, _, _, _, _, _, bfoot, _, _, _⟩ := RB
  obtain ⟨_, _, _, _, _, _, _, _, _, tfoot, _, _, _⟩ := RT
  refine (hP.foot I J I' J' w y).trans ?_
  refine (and_congr (afoot I I' (c I' J' w).1 (c I J y).1)
    (bfoot J J' (c I' J' w).2 (c I J y).2)).trans ?_
  refine (tfoot (I.image f) (I'.image f) (J.image gm) (J'.image gm)
    (hA I' (c I' J' w).1, hB J' (c I' J' w).2) (hA I (c I J y).1, hB J (c I J y).2)).trans ?_
  exact footRel_congr pT.charts pT.transitions (image_disjSum f gm q F hF I J)
    (image_disjSum f gm q F hF I' J')
    (prodRef_heq hF c hA hB hT I' J' _ rfl w w HEq.rfl).symm
    (prodRef_heq hF c hA hB hT I J _ rfl y y HEq.rfl).symm

variable (k : X × Y → Z) (hk : ∀ x, r (iA x.1, iB x.2) (k x)) (hksurj : Function.Surjective k)

include hP RA RB RT hk hksurj in
theorem prodRef_isRestriction :
    IsRestriction P.toPre pT.toPre F (fun x z => z = k x) (prodRef hF c hA hB hT) := by
  have graph := prodRef_graph hF c hA hB hT hP RA RB RT
  obtain ⟨a1, a2, aact, acoord, _, areg, abd, _, _, _, abase⟩ := RA
  obtain ⟨b1, b2, bact, bcoord, _, breg, bbd, _, _, _, bbase⟩ := RB
  obtain ⟨t1, t2l, t2r, tact, tcl, tcr, _, treg, tbd, _, _, _, tbase⟩ := RT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rw [hF, hF] at h
    have h' := t1 h
    rcases x with x | x <;> rcases y with y | y <;> simp only [Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h'
    · exact congrArg Sum.inl (a1 h')
    · exact congrArg Sum.inr (b1 h')
  · intro a
    rw [hF]
    rcases a with a | b
    · show labelAt pT.lab (q (Sum.inl (f a))) = labelAt P.lab (Sum.inl a)
      rw [t2l, a2, hP.lab]
      rfl
    · show labelAt pT.lab (q (Sum.inr (gm b))) = labelAt P.lab (Sum.inr b)
      rw [t2r, b2, hP.lab]
      rfl
  · intro K g g' hg y
    obtain ⟨I, J, rfl⟩ : ∃ I J, K = productIndex I J :=
      ⟨K.toLeft, K.toRight, (productIndex_to K).symm⟩
    have hM := image_disjSum f gm q F hF I J
    let g'' : GA.Gamma pT.lab (((I.image f).disjSum (J.image gm)).image q) :=
      fun m => g' ⟨m.1, hM ▸ m.2⟩
    have memL : ∀ a ∈ I.image f, q (Sum.inl a) ∈ ((I.image f).disjSum (J.image gm)).image q :=
      fun a ha => Finset.mem_image_of_mem q (Finset.inl_mem_disjSum.2 ha)
    have memR : ∀ b ∈ J.image gm, q (Sum.inr b) ∈ ((I.image f).disjSum (J.image gm)).image q :=
      fun b hb => Finset.mem_image_of_mem q (Finset.inr_mem_disjSum.2 hb)
    let gA' : GA.Gamma pA.lab (I.image f) := fun a =>
      cast (congrArg IndexLabel.Γ (t2l a.1)) (g'' ⟨q (Sum.inl a.1), memL a.1 a.2⟩)
    let gB' : GA.Gamma pB.lab (J.image gm) := fun b =>
      cast (congrArg IndexLabel.Γ (t2r b.1)) (g'' ⟨q (Sum.inr b.1), memR b.1 b.2⟩)
    let gA : GA.Gamma A.lab I := fun a =>
      cast (congrArg IndexLabel.Γ (a2 a.1)) (gA' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩)
    let gB : GA.Gamma B.lab J := fun b =>
      cast (congrArg IndexLabel.Γ (b2 b.1)) (gB' ⟨gm b.1, Finset.mem_image_of_mem gm b.2⟩)
    have hgA' : ∀ a : ↥(I.image f),
        HEq (g'' ⟨q (Sum.inl a.1), memL a.1 a.2⟩) (gA' a) := fun a => (cast_heq _ _).symm
    have hgB' : ∀ b : ↥(J.image gm),
        HEq (g'' ⟨q (Sum.inr b.1), memR b.1 b.2⟩) (gB' b) := fun b => (cast_heq _ _).symm
    have hgA : ∀ a : ↥I, HEq (gA' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (gA a) :=
      fun a => (cast_heq _ _).symm
    have hgB : ∀ b : ↥J, HEq (gB' ⟨gm b.1, Finset.mem_image_of_mem gm b.2⟩) (gB b) :=
      fun b => (cast_heq _ _).symm
    have hgl : ∀ (a : ι) (ha : a ∈ I) (ha' : Sum.inl a ∈ productIndex I J),
        HEq (g ⟨Sum.inl a, ha'⟩) (gA ⟨a, ha⟩) := by
      intro a ha ha'
      refine (hg ⟨Sum.inl a, ha'⟩).symm.trans ?_
      refine (gamma_heq_index g' (hF (Sum.inl a)) _
        (hM ▸ memL (f a) (Finset.mem_image_of_mem f ha))).trans ?_
      exact (hgA' ⟨f a, Finset.mem_image_of_mem f ha⟩).trans (hgA ⟨a, ha⟩)
    have hgr : ∀ (b : κ) (hb : b ∈ J) (hb' : Sum.inr b ∈ productIndex I J),
        HEq (g ⟨Sum.inr b, hb'⟩) (gB ⟨b, hb⟩) := by
      intro b hb hb'
      refine (hg ⟨Sum.inr b, hb'⟩).symm.trans ?_
      refine (gamma_heq_index g' (hF (Sum.inr b)) _
        (hM ▸ memR (gm b) (Finset.mem_image_of_mem gm hb))).trans ?_
      exact (hgB' ⟨gm b, Finset.mem_image_of_mem gm hb⟩).trans (hgB ⟨b, hb⟩)
    have h1 := hP.act I J g gA gB hgl hgr y
    have h2 := aact I gA gA' hgA (c I J y).1
    have h3 := bact J gB gB' hgB (c I J y).2
    have h4 := tact (I.image f) (J.image gm) gA' gB' g'' hgA' hgB'
      (hA I (c I J y).1) (hB J (c I J y).2)
    apply eq_of_heq
    refine (prodRef_heq hF c hA hB hT I J _ rfl _ _ HEq.rfl).trans ?_
    have h5 : (hA I (c I J (P.charts.act (productIndex I J) g y)).1,
        hB J (c I J (P.charts.act (productIndex I J) g y)).2) =
        (pA.charts.act (I.image f) gA' (hA I (c I J y).1),
          pB.charts.act (J.image gm) gB' (hB J (c I J y).2)) := by
      rw [h1]
      exact Prod.ext h2 h3
    refine (heq_of_eq ((congrArg (hT (I.image f) (J.image gm)) h5).trans h4)).trans ?_
    exact act_congr pT.charts hM g'' g' (fun _ _ _ => rfl)
      (prodRef_heq hF c hA hB hT I J _ rfl y y HEq.rfl).symm
  · intro K a y
    obtain ⟨I, J, rfl⟩ : ∃ I J, K = productIndex I J :=
      ⟨K.toLeft, K.toRight, (productIndex_to K).symm⟩
    obtain ⟨s, hs⟩ := a
    have hM := image_disjSum f gm q F hF I J
    have hy := (prodRef_heq hF c hA hB hT I J _ rfl y y HEq.rfl)
    rcases s with a | b
    · have ha : a ∈ I := (inl_mem_productIndex_iff I J a).1 hs
      refine (coord_congr pT.charts hM.symm (hF (Sum.inl a)) _
        (Finset.mem_image_of_mem q (Finset.inl_mem_disjSum.2 (Finset.mem_image_of_mem f ha)))
        hy).trans ?_
      refine (tcl (I.image f) (J.image gm) ⟨f a, Finset.mem_image_of_mem f ha⟩
        (hA I (c I J y).1, hB J (c I J y).2)).trans ?_
      exact (acoord I ⟨a, ha⟩ (c I J y).1).trans (hP.coord_left I J y a ha hs).symm
    · have hb : b ∈ J := (inr_mem_productIndex_iff I J b).1 hs
      refine (coord_congr pT.charts hM.symm (hF (Sum.inr b)) _
        (Finset.mem_image_of_mem q (Finset.inr_mem_disjSum.2 (Finset.mem_image_of_mem gm hb)))
        hy).trans ?_
      refine (tcr (I.image f) (J.image gm) ⟨gm b, Finset.mem_image_of_mem gm hb⟩
        (hA I (c I J y).1, hB J (c I J y).2)).trans ?_
      exact (bcoord J ⟨b, hb⟩ (c I J y).2).trans (hP.coord_right I J y b hb hs).symm
  · intro K K' hKK' y
    refine (mem_foot_iff P.charts P.transitions hKK' y).trans
      (Iff.trans ?_ (mem_foot_iff pT.charts pT.transitions
        (Finset.image_subset_image hKK') _).symm)
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨prodRef hF c hA hB hT K' w, (graph K K' w y).1 hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨(prodRef hF c hA hB hT K').symm w, (graph K K' _ y).2 ?_⟩
      rw [Homeomorph.apply_symm_apply]
      exact hw
  · intro K y
    obtain ⟨I, J, rfl⟩ : ∃ I J, K = productIndex I J :=
      ⟨K.toLeft, K.toRight, (productIndex_to K).symm⟩
    refine (hP.reg I J y).trans ?_
    refine (and_congr (areg I (c I J y).1) (breg J (c I J y).2)).trans ?_
    refine (treg (I.image f) (J.image gm) (hA I (c I J y).1, hB J (c I J y).2)).trans ?_
    exact reg_congr pT.charts (image_disjSum f gm q F hF I J)
      (prodRef_heq hF c hA hB hT I J _ rfl y y HEq.rfl).symm
  · intro K y
    obtain ⟨I, J, rfl⟩ : ∃ I J, K = productIndex I J :=
      ⟨K.toLeft, K.toRight, (productIndex_to K).symm⟩
    refine (hP.bd I J y).trans ?_
    refine (or_congr (abd I (c I J y).1) (bbd J (c I J y).2)).trans ?_
    refine (tbd (I.image f) (J.image gm) (hA I (c I J y).1, hB J (c I J y).2)).trans ?_
    exact bd_congr pT.charts (image_disjSum f gm q F hF I J)
      (prodRef_heq hF c hA hB hT I J _ rfl y y HEq.rfl).symm
  · intro K K' y x
    exact graph K K' y x
  · intro x
    exact ⟨k x, rfl⟩
  · intro z
    obtain ⟨x, hx⟩ := hksurj z
    exact ⟨x, hx.symm⟩
  · rintro x z rfl
    have h1 := prodRef_heq hF c hA hB hT ∅ ∅ ∅ (productIndex_empty (ι := ι) (κ := κ)).symm
      (P.base x)
      (cast (congrArg P.charts.space (productIndex_empty (ι := ι) (κ := κ)).symm) (P.base x))
      (cast_heq _ _)
    rw [hP.base x] at h1
    refine h1.trans ?_
    refine (hT_congr hT (Finset.image_empty f) (Finset.image_empty gm)
      (abase x.1 _ rfl) (bbase x.2 _ rfl)).trans ?_
    exact tbase (iA x.1, iB x.2) (k x) (hk x)

include hP RA RB RT hk hksurj in
theorem prodRef_isReference :
    IsReference P pT F
      (fun K => ⟨prodRef hF c hA hB hT K, (prodRef hF c hA hB hT K).continuous⟩) k :=
  ⟨prodRef hF c hA hB hT, fun _ _ => rfl,
    prodRef_isRestriction hF c hA hB hT hP RA RB RT k hk hksurj⟩

end Abs

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

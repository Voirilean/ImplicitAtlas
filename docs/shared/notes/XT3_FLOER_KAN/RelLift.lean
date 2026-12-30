import ImplicitAtlas.Impl.Full.FA.SystemLift.Main

/-!
# Relative chain-system lifting (Pardon, Lemma 7.4.8 / Prop. 7.5.5(v))

Extends a prescribed `H`-invariant lifted chain system `F₀` given on a downward-closed,
`H`-invariant set of flow triples `S` (such as proper faces `t.n < n` of `Δⁿ`) to a full
`H`-invariant `ChainSystemData Q FreeResolution.cochainDegree` lifting `c : ChainSystemData W`
along a termwise surjective quasi-isomorphism `π : Q ⟶ W`.
-/

noncomputable section

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionKan

open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA SystemLift Resolution
open scoped Classical

section RelFam

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  (ρ : GeneratorAction Z P H) {R : Type} [CommRing R]
  {Q W : FModule (SuperComplex R) P}
  (actQ : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t))
  (π : FModule.Hom Q W)
  (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
  (S : FlowTriple P → Prop)
  (F₀ : ∀ t : FlowTriple P, (Q.obj t).X (deg t))

/-- The relative chain family: equals `F₀` on `S`, and otherwise lifts on orbit representatives
by well-founded induction on `muQ ρ Q` and transports along `H`. -/
def relFam : ∀ t : FlowTriple P, (Q.obj t).X (deg t) :=
  WellFounded.fix (InvImage.wf (muQ ρ Q) Nat.lt_wfRel.wf) fun t IH =>
    if S t then F₀ t
    else
      (gel_spec ρ t) ▸ gpush ρ actQ (gel ρ t) (orep ρ t)
        (liftSol π c (orep ρ t) (bdry Q (fun s =>
          if h : muQ ρ Q s < muQ ρ Q (orep ρ t) then
            IH s (lt_of_lt_of_eq h (muQ_orep ρ t)) else 0) (orep ρ t)))

/-- The chain chosen at an orbit representative `r` outside `S`. -/
def relFamY (r : FlowTriple P) : (Q.obj r).X (deg r) :=
  liftSol π c r (bdry Q (fun s =>
    if muQ ρ Q s < muQ ρ Q r then relFam ρ actQ π c S F₀ s else 0) r)

theorem relFam_of_mem (t : FlowTriple P) (ht : S t) :
    relFam ρ actQ π c S F₀ t = F₀ t := by
  rw [relFam, WellFounded.fix_eq, if_pos ht]

theorem relFam_of_not_mem (t : FlowTriple P) (ht : ¬ S t) :
    relFam ρ actQ π c S F₀ t =
      (gel_spec ρ t) ▸ gpush ρ actQ (gel ρ t) (orep ρ t) (relFamY ρ actQ π c S F₀ (orep ρ t)) := by
  rw [relFam, WellFounded.fix_eq, if_neg ht]
  rfl

theorem relFamY_heq {r r' : FlowTriple P} (h : r = r') :
    HEq (relFamY ρ actQ π c S F₀ r) (relFamY ρ actQ π c S F₀ r') := by
  subst h
  rfl

theorem relFam_equiv
    (hmul : ∀ g h t, HEq (actQ (g * h) t) (actQ h t ≫ actQ g (ρ.triple h t)))
    (hS_act : ∀ g t, S (ρ.triple g t) ↔ S t)
    (hF₀_inv : ∀ g t, S t →
      HEq (((actQ g t).f (deg t)).hom (F₀ t)) (F₀ (ρ.triple g t)))
    (h : H) (t : FlowTriple P) :
    relFam ρ actQ π c S F₀ (ρ.triple h t) = gpush ρ actQ h t (relFam ρ actQ π c S F₀ t) := by
  by_cases ht : S t
  · have hht : S (ρ.triple h t) := (hS_act h t).mpr ht
    rw [relFam_of_mem ρ actQ π c S F₀ _ hht, relFam_of_mem ρ actQ π c S F₀ _ ht]
    apply eq_of_heq
    exact (hF₀_inv h t ht).symm.trans (by rw [gpush_apply]; exact (cst_heq _ _).symm)
  · have hht : ¬ S (ρ.triple h t) := fun hc => ht ((hS_act h t).mp hc)
    apply eq_of_heq
    rw [relFam_of_not_mem ρ actQ π c S F₀ _ hht, relFam_of_not_mem ρ actQ π c S F₀ _ ht]
    refine (transport_heq _ _).trans ?_
    have e1 := gpush_congr ρ actQ (gel_triple ρ h t) (orep_triple ρ h t)
      (relFamY_heq ρ actQ π c S F₀ (orep_triple ρ h t))
    refine e1.trans ((gpush_mul ρ actQ hmul _ _ _ _).trans ?_)
    exact gpush_congr ρ actQ rfl (gel_spec ρ t) (transport_heq _ _).symm

theorem relFam_orep
    (hone : ∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t)))
    (r : FlowTriple P) (hr : orep ρ r = r) (hnot : ¬ S r) :
    relFam ρ actQ π c S F₀ r = relFamY ρ actQ π c S F₀ r := by
  apply eq_of_heq
  rw [relFam_of_not_mem ρ actQ π c S F₀ r hnot]
  refine (transport_heq _ _).trans ?_
  have hg : gel ρ r = 1 := by
    have e := gel_spec ρ r
    rw [hr] at e
    exact triple_free ρ e
  refine (gpush_congr ρ actQ hg hr (relFamY_heq ρ actQ π c S F₀ hr)).trans ?_
  exact gpush_one ρ actQ hone _ _

end RelFam

theorem bdry_push_neg
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    (ρ : GeneratorAction Z P H) {R : Type} [CommRing R]
    {Q : FModule (SuperComplex R) P}
    (actQ : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t))
    (hfin : ∀ t, Finite (FModule.Strata Q t))
    (hprod : ∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
      Q.toFModuleData.prodMap d ≫ actQ g T =
        (actQ g U ⊗ actQ g V) ≫ Q.toFModuleData.prodMap d')
    (hface : ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
      Q.toFModuleData.faceMap d ≫ actQ g T = actQ g U ≫ Q.toFModuleData.faceMap d')
    (F : ∀ s : FlowTriple P, (Q.obj s).X (deg s))
    (hF : ∀ g s, F (ρ.triple g s) = gpush ρ actQ g s (F s))
    (g : H) (hg : Odd (ρ.gr g)) (t : FlowTriple P) :
    bdry Q F (ρ.triple g t) = -(gpush1 ρ actQ g t (bdry Q F t)) := by
  have he : ∀ k, eps (ρ.triple g t) k = -(eps t k) := by
    intro k
    unfold eps
    rw [pT_triple, grd_gmap, flowSign_eq, flowSign_eq,
      show (k : ℤ) + (ρ.gr g + grd (pT t)) = ρ.gr g + ((k : ℤ) + grd (pT t)) by ring,
      Int.negOnePow_add, Int.negOnePow_odd _ hg]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
  have hs : ∀ k, (∑ᶠ x : P.total, pTerm Q F (ρ.triple g t) k x) =
      gpush1 ρ actQ g t (∑ᶠ x : P.total, pTerm Q F t k x) := by
    intro k
    let E : P.total ≃ P.total :=
      { toFun := gmap ρ g
        invFun := gmap ρ g⁻¹
        left_inv := fun x => by rw [← gmap_mul, inv_mul_cancel, gmap_one]
        right_inv := fun x => by rw [← gmap_mul, mul_inv_cancel, gmap_one] }
    have h1 : (∑ᶠ x : P.total, pTerm Q F (ρ.triple g t) k (gmap ρ g x)) =
        ∑ᶠ x : P.total, pTerm Q F (ρ.triple g t) k x :=
      finsum_comp_equiv E (f := fun x => pTerm Q F (ρ.triple g t) k x)
    rw [← h1]
    simp only [pTerm_push ρ actQ hprod F hF]
    exact ((gpush1 ρ actQ g t).toAddMonoidHom.map_finsum (pTerm_support Q F hfin t k)).symm
  unfold bdry
  rw [map_sub, map_sum, map_sum]
  have h1 : (∑ k ∈ Finset.range ((ρ.triple g t).n + 1),
        eps (ρ.triple g t) k • ∑ᶠ x, pTerm Q F (ρ.triple g t) k x) =
      -(∑ k ∈ Finset.range (t.n + 1),
        gpush1 ρ actQ g t (eps t k • ∑ᶠ x, pTerm Q F t k x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, he, hs, neg_zsmul]
  have h2 : (∑ j ∈ Finset.range ((ρ.triple g t).n + 1),
        eps (ρ.triple g t) j • fTerm Q F (ρ.triple g t) j) =
      -(∑ j ∈ Finset.range (t.n + 1),
        gpush1 ρ actQ g t (eps t j • fTerm Q F t j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, he, fTerm_push ρ actQ hface F hF, neg_zsmul]
  rw [h1, h2]
  abel

theorem neg_eq_self_of_two_eq_zero {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    {M : Type*} [AddCommGroup M] [Module R M] (x : M) : -x = x := by
  have h1 : (-1 : R) = 1 := by
    have := sub_eq_zero.mpr h2
    calc (-1 : R) = 2 - 1 - 2 := by ring
      _ = 0 - 1 - 0 := by rw [h2]
      _ = 1 - 2 := by ring
      _ = 1 := by rw [h2, sub_zero]
  calc -x = (-1 : R) • x := (neg_one_smul R x).symm
    _ = (1 : R) • x := by rw [h1]
    _ = x := one_smul R x

theorem bdry_push_general
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    (ρ : GeneratorAction Z P H) {R : Type} [CommRing R]
    {Q : FModule (SuperComplex R) P}
    (actQ : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t))
    (hfin : ∀ t, Finite (FModule.Strata Q t))
    (hprod : ∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
      Q.toFModuleData.prodMap d ≫ actQ g T =
        (actQ g U ⊗ actQ g V) ≫ Q.toFModuleData.prodMap d')
    (hface : ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
      Q.toFModuleData.faceMap d ≫ actQ g T = actQ g U ≫ Q.toFModuleData.faceMap d')
    (F : ∀ s : FlowTriple P, (Q.obj s).X (deg s))
    (hF : ∀ g s, F (ρ.triple g s) = gpush ρ actQ g s (F s))
    (g : H) (t : FlowTriple P)
    (h : Even (ρ.gr g) ∨ (2 : R) = 0 ∨ bdry Q F t = 0) :
    bdry Q F (ρ.triple g t) = gpush1 ρ actQ g t (bdry Q F t) := by
  rcases h with he | h2 | hb
  · exact bdry_push ρ actQ hfin hprod hface F hF g he t
  · rcases Int.even_or_odd (ρ.gr g) with he | ho
    · exact bdry_push ρ actQ hfin hprod hface F hF g he t
    · rw [bdry_push_neg ρ actQ hfin hprod hface F hF g ho t]
      exact neg_eq_self_of_two_eq_zero h2 _
  · rcases Int.even_or_odd (ρ.gr g) with he | ho
    · exact bdry_push ρ actQ hfin hprod hface F hF g he t
    · rw [bdry_push_neg ρ actQ hfin hprod hface F hF g ho t, hb, map_zero, neg_zero]

/-- Relative version of `SystemLift.exists_lift`: extends a given `H`-invariant chain system `F₀`
on a downward-closed, `H`-invariant subset `S` of triples to a full `H`-invariant
`ChainSystemData Q` lifting `c`. Works when `∀ g, Even (ρ.gr g)`, or `(2 : R) = 0`, or
all product/face boundary terms vanish (and `F₀` vanishes whenever `c` does on `S`). -/
theorem exists_lift_rel :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (ρ : GeneratorAction Z P H) {R : Type} [CommRing R] (Q W : FModule (SuperComplex R) P)
      (π : FModule.Hom Q W),
      (∀ t i, Function.Surjective (lmap ((π.app t).f i))) →
      (∀ t i, IsIso ((Hf R i).map (π.app t))) →
      (∀ t, Finite (FModule.Strata Q t)) →
      ∀ (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
        (actQ : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t))
        (actW : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t)),
        (∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t))) →
        (∀ g h t, HEq (actQ (g * h) t) (actQ h t ≫ actQ g (ρ.triple h t))) →
        (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
          (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
          Q.toFModuleData.faceMap d ≫ actQ g T = actQ g U ≫ Q.toFModuleData.faceMap d') →
        (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
          (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
          d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
          Q.toFModuleData.prodMap d ≫ actQ g T =
            (actQ g U ⊗ actQ g V) ≫ Q.toFModuleData.prodMap d') →
        (∀ g t, π.app t ≫ actW g t = actQ g t ≫ π.app (ρ.triple g t)) →
        (∀ g t, HEq (((actW g t).f (FreeResolution.cochainDegree t)).hom (c.chain t))
          (c.chain (ρ.triple g t))) →
        ∀ (S : FlowTriple P → Prop)
          (hS_act : ∀ g t, S (ρ.triple g t) ↔ S t)
          (hS_prod : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
          (hS_face : ∀ T X, FaceDatum T X → S T → S X)
          (F₀ : ∀ t, (Q.obj t).X (FreeResolution.cochainDegree t))
          (hF₀_π : ∀ t, S t → ((π.app t).f (FreeResolution.cochainDegree t)).hom (F₀ t) = c.chain t)
          (hF₀_d : ∀ t, S t → dd1 (Q.obj t) (FreeResolution.cochainDegree t) (F₀ t) = bdry Q F₀ t)
          (hF₀_inv : ∀ g t, S t →
            HEq (((actQ g t).f (FreeResolution.cochainDegree t)).hom (F₀ t)) (F₀ (ρ.triple g t)))
          (hpar : (∀ g : H, Even (ρ.gr g)) ∨ (2 : R) = 0 ∨
            ((∀ T U V, ProdDatum T U V → c.chain U = 0 ∨ c.chain V = 0) ∧
              (∀ T X, FaceDatum T X → c.chain X = 0) ∧
              (∀ t, S t → c.chain t = 0 → F₀ t = 0))),
        ∃ c' : Resolution.ChainSystemData Q FreeResolution.cochainDegree,
          (∀ t, S t → c'.chain t = F₀ t) ∧
          (∀ t, ((π.app t).f (FreeResolution.cochainDegree t)).hom (c'.chain t) = c.chain t) ∧
          (∀ g t, HEq (((actQ g t).f (FreeResolution.cochainDegree t)).hom (c'.chain t))
            (c'.chain (ρ.triple g t))) := by
  intro Z P H _ ρ R _ Q W π hsurj hqi hfin c actQ actW hone hmul hface hprod hπ hcW
    S hS_act hS_prod hS_face F₀ hF₀_π hF₀_d hF₀_inv hpar
  set F := relFam ρ actQ π c S F₀ with hFdef
  have hF : ∀ g s, F (ρ.triple g s) = gpush ρ actQ g s (F s) :=
    fun g s => relFam_equiv ρ actQ π c S F₀ hmul hS_act hF₀_inv g s
  have hF_zero : (∀ T U V, ProdDatum T U V → c.chain U = 0 ∨ c.chain V = 0) →
      (∀ T X, FaceDatum T X → c.chain X = 0) →
      (∀ t, S t → c.chain t = 0 → F₀ t = 0) →
      ∀ t, c.chain t = 0 → F t = 0 := by
    intro hcp hcf hF₀z t
    refine (InvImage.wf (muQ ρ Q) Nat.lt_wfRel.wf).induction
      (C := fun t => c.chain t = 0 → F t = 0) t fun t IH hct => ?_
    change ∀ s, muQ ρ Q s < muQ ρ Q t → c.chain s = 0 → F s = 0 at IH
    by_cases htS : S t
    · rw [hFdef, relFam_of_mem ρ actQ π c S F₀ t htS]
      exact hF₀z t htS hct
    · obtain ⟨r, hr, g, hg⟩ : ∃ r, orep ρ r = r ∧ ∃ g : H, ρ.triple g r = t :=
        ⟨orep ρ t, orep_orep ρ t, gel ρ t, gel_spec ρ t⟩
      subst hg
      have hrnot : ¬ S r := fun hrS => htS ((hS_act g r).mpr hrS)
      have hcr : c.chain r = 0 := by
        have h1 := hcW g⁻¹ (ρ.triple g r)
        have h2 : ρ.triple g⁻¹ (ρ.triple g r) = r := by
          rw [← ρ.triple_mul, inv_mul_cancel, ρ.triple_one]
        rw [hct, map_zero] at h1
        have key : ∀ (u : FlowTriple P) (hu : u = r) (d : ℤ) (hd : d = deg r),
            HEq (0 : (W.obj u).X d) (c.chain u) → c.chain r = 0 := by
          intro u hu d hd hh; subst hu hd; exact (eq_of_heq hh).symm
        exact key _ h2 _ (deg_triple ρ g r) h1
      have hb0 : bdry Q (fun s => if muQ ρ Q s < muQ ρ Q r then F s else 0) r = 0 := by
        unfold bdry
        have hp0 : ∀ k x, pTerm Q (fun s => if muQ ρ Q s < muQ ρ Q r then F s else 0) r k x = 0 := by
          intro k x
          by_cases hv : Valid r k x
          · by_cases hl : Q.Supp (lft r k x)
            · by_cases hr' : Q.Supp (rgt r k x)
              · have hm := muQ_prod ρ actQ hmul hfin hone hv hl hr'
                rw [pTerm, dif_pos hv]
                rcases hcp r _ _ (prodData hv) with hU | hV
                · have : F (lft r k x) = 0 := IH _ (by rw [muQ_triple]; exact hm.1) hU
                  rw [if_pos hm.1, this, map_zero, LinearMap.zero_apply]
                · have : F (rgt r k x) = 0 := IH _ (by rw [muQ_triple]; exact hm.2) hV
                  rw [if_pos hm.2, this, map_zero]
              · rw [pTerm, dif_pos hv]
                have : (if muQ ρ Q (rgt r k x) < muQ ρ Q r then F (rgt r k x) else 0) = 0 := by
                  split_ifs
                  · exact eq_zero_of_not_supp Q hr' _
                  · rfl
                rw [this, map_zero]
            · rw [pTerm, dif_pos hv]
              have : (if muQ ρ Q (lft r k x) < muQ ρ Q r then F (lft r k x) else 0) = 0 := by
                split_ifs
                · exact eq_zero_of_not_supp Q hl _
                · rfl
              rw [this, map_zero, LinearMap.zero_apply]
          · rw [pTerm, dif_neg hv]
        have hf0 : ∀ j, fTerm Q (fun s => if muQ ρ Q s < muQ ρ Q r then F s else 0) r j = 0 := by
          intro j
          by_cases hj : 0 < j ∧ j < r.n
          · by_cases hs : Q.Supp (omt r j)
            · have hm := muQ_face ρ actQ hmul hfin hone hj hs
              have : F (omt r j) = 0 := IH _ (by rw [muQ_triple]; exact hm) (hcf r _ (faceData hj))
              rw [fTerm, dif_pos hj, if_pos hm, this, map_zero, map_zero]
            · rw [fTerm, dif_pos hj]
              have : (if muQ ρ Q (omt r j) < muQ ρ Q r then F (omt r j) else 0) = 0 := by
                split_ifs
                · exact eq_zero_of_not_supp Q hs _
                · rfl
              rw [this, map_zero, map_zero]
          · rw [fTerm, dif_neg hj]
        simp only [hp0, finsum_zero, smul_zero, Finset.sum_const_zero, hf0, sub_self]
      have hFr : F r = 0 := by
        rw [hFdef, relFam_orep ρ actQ π c S F₀ hone r hr hrnot]
        exact liftSol_zero π c r _ hcr hb0
      rw [hF g r, hFr, map_zero]
  have pi_push : ∀ (g : H) (s : FlowTriple P) (v : (Q.obj s).X (deg s)),
      ((π.app s).f (deg s)).hom v = c.chain s →
      ((π.app (ρ.triple g s)).f (deg (ρ.triple g s))).hom (gpush ρ actQ g s v) =
        c.chain (ρ.triple g s) := by
    intro g s v hv
    apply eq_of_heq
    refine HEq.trans ?_ (hcW g s)
    rw [gpush_apply, hom_cst]
    refine (cst_heq _ _).trans (heq_of_eq ?_)
    have e := congrArg (fun φ => (φ.f (deg s)).hom v) (hπ g s)
    change ((actW g s).f (deg s)).hom (((π.app s).f (deg s)).hom v) =
      ((π.app (ρ.triple g s)).f (deg s)).hom (((actQ g s).f (deg s)).hom v) at e
    rw [← e, hv]
  have c_zero : ∀ s, ¬ Q.Supp s → c.chain s = 0 := by
    intro s hs
    obtain ⟨u, hu⟩ := hsurj s (deg s) (c.chain s)
    have h0 : u = 0 := eq_zero_of_not_supp Q hs u
    rw [← hu, h0, map_zero]
  set Good : FlowTriple P → Prop := fun t =>
    ((π.app t).f (deg t)).hom (F t) = c.chain t ∧
      dd1 (Q.obj t) (deg t) (F t) = bdry Q F t with hGood
  have main : ∀ t, Good t := by
    intro t
    refine (InvImage.wf (muQ ρ Q) Nat.lt_wfRel.wf).induction (C := Good) t fun t IH => ?_
    change ∀ s, muQ ρ Q s < muQ ρ Q t → Good s at IH
    by_cases htS : S t
    · have hFt : F t = F₀ t := relFam_of_mem ρ actQ π c S F₀ t htS
      refine ⟨by rw [hFt]; exact hF₀_π t htS, ?_⟩
      rw [hFt, hF₀_d t htS]
      refine bdry_congr Q F₀ F t Q.Supp
        (fun s hs => ⟨eq_zero_of_not_supp Q hs _, eq_zero_of_not_supp Q hs _⟩)
        (fun k x hv _ _ => ?_) (fun j hj _ => ?_)
      · have hlr := hS_prod t _ _ (prodData hv) htS
        exact ⟨(relFam_of_mem ρ actQ π c S F₀ _ hlr.1).symm,
          (relFam_of_mem ρ actQ π c S F₀ _ hlr.2).symm⟩
      · have hfa := hS_face t _ (faceData hj) htS
        exact (relFam_of_mem ρ actQ π c S F₀ _ hfa).symm
    · obtain ⟨r, hr, g, hg⟩ : ∃ r, orep ρ r = r ∧ ∃ g : H, ρ.triple g r = t :=
        ⟨orep ρ t, orep_orep ρ t, gel ρ t, gel_spec ρ t⟩
      subst hg
      have hrnot : ¬ S r := fun hrS => htS ((hS_act g r).mpr hrS)
      have IHr : ∀ s, muQ ρ Q s < muQ ρ Q r → Good s := fun s hs =>
        IH s (by rw [muQ_triple]; exact hs)
      have Pr : Good r := by
        have htr : bdry Q (fun s => if muQ ρ Q s < muQ ρ Q r then F s else 0) r = bdry Q F r := by
          refine bdry_congr Q _ _ r Q.Supp
            (fun s hs => ⟨eq_zero_of_not_supp Q hs _, eq_zero_of_not_supp Q hs _⟩)
            (fun k x hv hl hr' => ?_) (fun j hj hs => ?_)
          · have hm := muQ_prod ρ actQ hmul hfin hone hv hl hr'
            exact ⟨if_pos hm.1, if_pos hm.2⟩
          · exact if_pos (muQ_face ρ actQ hmul hfin hone hj hs)
        have hFr : F r = liftSol π c r (bdry Q F r) := by
          rw [← htr]
          exact relFam_orep ρ actQ π c S F₀ hone r hr hrnot
        have hb : dd1 (Q.obj r) (deg r + 1) (bdry Q F r) = 0 := by
          refine d_bdry Q F hfin r (fun k x hv hl hr' => ?_) (fun j hj hs => ?_)
          · have hm := muQ_prod ρ actQ hmul hfin hone hv hl hr'
            exact ⟨(IHr _ hm.1).2, (IHr _ hm.2).2⟩
          · exact (IHr _ (muQ_face ρ actQ hmul hfin hone hj hs)).2
        have hπb : ((π.app r).f (deg r + 1)).hom (bdry Q F r) =
            dd1 (W.obj r) (deg r) (c.chain r) := by
          have h1 := app1_bdry π hfin F r
          change ((π.app r).f (deg r + 1)).hom (bdry Q F r) = _ at h1
          rw [h1, bdry_of_chain W c r]
          refine bdry_congr W _ _ r Q.Supp (fun s hs => ⟨?_, c_zero s hs⟩)
            (fun k x hv hl hr' => ?_) (fun j hj hs => ?_)
          · rw [eq_zero_of_not_supp Q hs (F s), map_zero]
          · have hm := muQ_prod ρ actQ hmul hfin hone hv hl hr'
            exact ⟨(IHr _ hm.1).1, (IHr _ hm.2).1⟩
          · exact (IHr _ (muQ_face ρ actQ hmul hfin hone hj hs)).1
        have hex := lift_step (π.app r) (hqi r) (hsurj r) (deg r) (c.chain r) (bdry Q F r) hb hπb
        have hsp := liftSol_spec π c r (bdry Q F r) hex
        rw [← hFr] at hsp
        exact hsp
      refine ⟨?_, ?_⟩
      · rw [hF g r]
        exact pi_push g r _ Pr.1
      · rw [hF g r, dd1_gpush, Pr.2]
        refine (bdry_push_general ρ actQ hfin hprod hface F hF g r ?_).symm
        rcases hpar with heven | h2 | ⟨hcp, hcf, hF₀z⟩
        · exact Or.inl (heven g)
        · exact Or.inr (Or.inl h2)
        · right; right
          unfold bdry
          have hp0 : ∀ k x, pTerm Q F r k x = 0 := by
            intro k x
            by_cases hv : Valid r k x
            · rw [pTerm, dif_pos hv]
              rcases hcp r _ _ (prodData hv) with hU | hV
              · rw [hF_zero hcp hcf hF₀z _ hU, map_zero, LinearMap.zero_apply]
              · rw [hF_zero hcp hcf hF₀z _ hV, map_zero]
            · rw [pTerm, dif_neg hv]
          have hf0 : ∀ j, fTerm Q F r j = 0 := by
            intro j
            by_cases hj : 0 < j ∧ j < r.n
            · rw [fTerm, dif_pos hj, hF_zero hcp hcf hF₀z _ (hcf r _ (faceData hj)),
                map_zero, map_zero]
            · rw [fTerm, dif_neg hj]
          simp only [hp0, finsum_zero, smul_zero, Finset.sum_const_zero, hf0, sub_self]
  have hfinsupp : ∀ (t : FlowTriple P) (k : ℕ),
      (Function.support fun m : MiddleIndexR t k => pTerm Q F t k ⟨_, m.2⟩).Finite := by
    intro t k
    have hinj : Function.Injective (fun m : MiddleIndexR t k => (⟨_, m.2⟩ : P.total)) := by
      rintro ⟨h, q⟩ ⟨h', q'⟩ e
      have := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      subst this
      rfl
    exact ((Br_finite Q hfin t).preimage hinj.injOn).subset fun m hm => pTerm_ne_mem_Br Q F hm
  let prods : ∀ (t : FlowTriple P) (k : ℕ), MiddleIndexR t k →₀ (Q.obj t).X (deg t + 1) :=
    fun t k => Finsupp.ofSupportFinite _ (hfinsupp t k)
  refine ⟨{ chain := F
            products := prods
            products_mem := fun t k m hm => ?_
            faces := fun t j => fTerm Q F t j
            faces_mem := fun t j h => dif_neg h
            boundary := fun t => ?_
            products_eq := fun hd t k q hl hr => ?_
            faces_eq := fun hd t k h0 hn => ?_ },
    fun t ht => relFam_of_mem ρ actQ π c S F₀ t ht,
    fun t => (main t).1, fun g t => ?_⟩
  · have hne : pTerm Q F t k ⟨_, m.2⟩ ≠ 0 := Finsupp.mem_support_iff.1 hm
    have hv := (pTerm_ne Q F hne).1
    exact ⟨hv.left, hv.right⟩
  · refine (main t).2.trans (sys_eq_bdry Q F t (prods t) _ (fun k _ m => ?_)
      (fun j _ => rfl)).symm
    rfl
  · have e' := pTerm_datum Q F (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t _ _)
      (hd.prod t k q hl hr)
    refine Eq.trans ?_ (e'.trans ?_)
    · rfl
    · rw [P2_apply]
      simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
  · have e' := fTerm_datum Q F (⟨k, h0, hn, rfl⟩ : FaceDatum t _) (hd.face t k h0 hn)
    refine e'.trans ?_
    simp only [F1, FModuleData.faceMap, eqToHom_refl, Category.id_comp]
    rfl
  · change HEq (((actQ g t).f (deg t)).hom (F t)) (F (ρ.triple g t))
    rw [hF g t, gpush_apply]
    exact (cst_heq _ _).symm

end ImplicitAtlas.Full.FA.ResolutionKan
end

import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Main
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Transport
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Components
import ImplicitAtlas.Specs.Full.FA.PosetOfStrata

/-!
Pardon §7.1, (7.1.6): maps of F-modules which relabel the generators, and their compatibility
with the tensor words, the elementary operations, the block maps and the composites.
Morphisms of F-modules and the action of the group of Definition 7.2.1 (vi)-(viii) are both
instances.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists.Solve

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FModule ImplicitAtlas.Full.FA.FlowFactors

universe v u

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-! ## Relabellings of the generators -/

/-- A relabelling of the generators which shifts the action by a constant. -/
structure Reindex (P : Generators.{0, 0} Z) where
  lab : ∀ z : Z.cell 0, P.gen z → P.gen z
  shift : ℝ
  action_lab : ∀ (z : Z.cell 0) (p : P.gen z), P.action z (lab z p) = shift + P.action z p

namespace Reindex

variable (τ : Reindex P)

/-- The identity relabelling. -/
def idR (P : Generators.{0, 0} Z) : Reindex P :=
  ⟨fun _ p => p, 0, fun _ _ => (zero_add _).symm⟩

/-- First `τ₁`, then `τ₂`. -/
def comp (τ₁ τ₂ : Reindex P) : Reindex P :=
  ⟨fun z p => τ₂.lab z (τ₁.lab z p), τ₂.shift + τ₁.shift, fun z p => by
    rw [τ₂.action_lab, τ₁.action_lab, add_assoc]⟩

theorem ext' {τ₁ τ₂ : Reindex P} (h : τ₁.lab = τ₂.lab) (hs : τ₁.shift = τ₂.shift) : τ₁ = τ₂ := by
  cases τ₁
  cases τ₂
  dsimp only at h hs
  subst h hs
  rfl

theorem lab_total {a b : P.total} (h : a = b) :
    (⟨a.1, τ.lab a.1 a.2⟩ : P.total) = ⟨b.1, τ.lab b.1 b.2⟩ := by
  subst h
  rfl

/-- The relabelled triple. -/
def tri (t : FlowTriple P) : FlowTriple P :=
  ⟨t.n, t.σ, τ.lab _ t.p, τ.lab _ t.q, by
    rcases t.allowed with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [τ.action_lab, τ.action_lab]
      linarith⟩

/-- The relabelled choice (7.1.3)-(7.1.5). -/
def fac {t : FlowTriple P} (u : FlowFactors t) : FlowFactors (τ.tri t) where
  m := u.m
  ell := u.ell
  j := u.j
  j_mono := u.j_mono
  j_first := u.j_first
  j_last := u.j_last
  a := u.a
  a_mono := u.a_mono
  a_first := u.a_first
  a_last := u.a_last
  label i := τ.lab _ (u.label i)
  label_first := τ.lab_total u.label_first
  label_last := τ.lab_total u.label_last
  admissible i := by
    rcases u.admissible i with h | h
    · exact Or.inl h
    · exact Or.inr ((τ.action_lab _ _).trans_lt
        ((add_lt_add_left h τ.shift).trans_eq (τ.action_lab _ _).symm))

/-- The relabelled coarsening. -/
def coar {t : FlowTriple P} {a b : FlowFactors t} (c : Coarsens a b) :
    Coarsens (τ.fac a) (τ.fac b) :=
  ⟨c.ιa, c.ιa_mono, c.ιa_first, c.ιa_last, c.ιj, c.ιj_mono, c.j_comp, c.a_comp,
    fun k => τ.lab_total (c.label_comp k)⟩

theorem factor_fac {t : FlowTriple P} (u : FlowFactors t) (i : Fin u.m) :
    (τ.fac u).factor i = τ.tri (u.factor i) := by
  apply FlowTriple.ext_total
  · rfl
  · exact (FlowFactors.factor_p_total (τ.fac u) i).trans
      (τ.lab_total (FlowFactors.factor_p_total u i)).symm
  · exact (FlowFactors.factor_q_total (τ.fac u) i).trans
      (τ.lab_total (FlowFactors.factor_q_total u i)).symm

theorem fac_top (t : FlowTriple P) : τ.fac (FlowFactors.top t) = FlowFactors.top (τ.tri t) := by
  apply ResolutionPullback.Diagram.SameData.eq
  refine ⟨rfl, rfl, fun i i' h => ?_, fun i i' h => ?_, fun i i' h => ?_⟩
  · obtain rfl : i = i' := Fin.ext h
    rfl
  · obtain rfl : i = i' := Fin.ext h
    rfl
  · obtain rfl : i = i' := Fin.ext h
    change Fin (1 + 1) at i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl

theorem tri_omit (T : FlowTriple P) (k : Fin (T.n + 1)) (h0 : 0 < k.val) (hn : k.val < T.n) :
    (τ.tri T).omit k h0 hn = τ.tri (T.omit k h0 hn) := by
  apply FlowTriple.ext_total
  · rfl
  · exact ((τ.tri T).omit_p_total k h0 hn).trans (τ.lab_total (T.omit_p_total k h0 hn)).symm
  · exact ((τ.tri T).omit_q_total k h0 hn).trans (τ.lab_total (T.omit_q_total k h0 hn)).symm

theorem left_cond (T : FlowTriple P) (k : Fin (T.n + 1)) (q : P.gen (Z.vertexAt T.σ k))
    (hl : 0 < k.val ∨ P.action _ T.p < P.action _ q) :
    0 < k.val ∨ P.action _ (τ.tri T).p < P.action _ (τ.lab _ q) := by
  rcases hl with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    show P.action _ (τ.lab _ T.p) < _
    rw [τ.action_lab, τ.action_lab]
    linarith

theorem right_cond (T : FlowTriple P) (k : Fin (T.n + 1)) (q : P.gen (Z.vertexAt T.σ k))
    (hr : k.val < T.n ∨ P.action _ q < P.action _ T.q) :
    k.val < T.n ∨ P.action _ (τ.lab _ q) < P.action _ (τ.tri T).q := by
  rcases hr with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    show _ < P.action _ (τ.lab _ T.q)
    rw [τ.action_lab, τ.action_lab]
    linarith

theorem tri_left (T : FlowTriple P) (k : Fin (T.n + 1)) (q : P.gen (Z.vertexAt T.σ k))
    (hl : 0 < k.val ∨ P.action _ T.p < P.action _ q) :
    (τ.tri T).left k (τ.lab _ q) (τ.left_cond T k q hl) = τ.tri (T.left k q hl) := by
  apply FlowTriple.ext_total
  · rfl
  · exact ((τ.tri T).left_p_total k _ _).trans (τ.lab_total (T.left_p_total k q hl)).symm
  · exact ((τ.tri T).left_q_total k _ _).trans (τ.lab_total (T.left_q_total k q hl)).symm

theorem tri_right (T : FlowTriple P) (k : Fin (T.n + 1)) (q : P.gen (Z.vertexAt T.σ k))
    (hr : k.val < T.n ∨ P.action _ q < P.action _ T.q) :
    (τ.tri T).right k (τ.lab _ q) (τ.right_cond T k q hr) = τ.tri (T.right k q hr) := by
  apply FlowTriple.ext_total
  · rfl
  · exact ((τ.tri T).right_p_total k _ _).trans (τ.lab_total (T.right_p_total k q hr)).symm
  · exact ((τ.tri T).right_q_total k _ _).trans (τ.lab_total (T.right_q_total k q hr)).symm

/-- The relabelled product decomposition. -/
def prodDatum {T A B : FlowTriple P} (d : ProdDatum T A B) :
    ProdDatum (τ.tri T) (τ.tri A) (τ.tri B) where
  k := d.k
  q := τ.lab _ d.q
  hl := τ.left_cond T d.k d.q d.hl
  hr := τ.right_cond T d.k d.q d.hr
  left_eq := (τ.tri_left T d.k d.q d.hl).trans (congrArg τ.tri d.left_eq)
  right_eq := (τ.tri_right T d.k d.q d.hr).trans (congrArg τ.tri d.right_eq)

/-- The relabelled face decomposition. -/
def faceDatum {T X : FlowTriple P} (d : FaceDatum T X) : FaceDatum (τ.tri T) (τ.tri X) :=
  ⟨d.k, d.h0, d.hn, (τ.tri_omit T d.k d.h0 d.hn).trans (congrArg τ.tri d.omit_eq)⟩

end Reindex

/-! ## Maps of F-modules over a relabelling -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A family `A(t) → B(τ t)` commuting with the product and face maps. -/
structure TMor (τ : Reindex P) (A B : FModule C P) where
  app : ∀ t : FlowTriple P, A.obj t ⟶ B.obj (τ.tri t)
  prod : ∀ {T X Y : FlowTriple P} (d : ProdDatum T X Y),
    A.toFModuleData.prodMap d ≫ app T =
      (app X ⊗ app Y) ≫ B.toFModuleData.prodMap (τ.prodDatum d)
  face : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
    A.toFModuleData.faceMap d ≫ app T = app X ≫ B.toFModuleData.faceMap (τ.faceDatum d)

variable {τ : Reindex P} {A B : FModule C P}

theorem app_eqToHom (φ : TMor τ A B) {X Y : FlowTriple P} (h : X = Y) :
    eqToHom (congrArg A.obj h) ≫ φ.app Y =
      φ.app X ≫ eqToHom (congrArg (fun s => B.obj (τ.tri s)) h) := by
  subst h
  simp

theorem app_transport (φ : TMor τ A B) {X Y : FlowTriple P} (h : X = Y) {M : C}
    (e₁ : B.obj (τ.tri X) = M) (e₂ : B.obj (τ.tri Y) = M) :
    φ.app X ≫ eqToHom e₁ = eqToHom (congrArg A.obj h) ≫ φ.app Y ≫ eqToHom e₂ := by
  subst h
  simp

/-- The map of tensor words. -/
def word (φ : TMor τ A B) {t : FlowTriple P} (a : FlowFactors t) :
    A.tensorFactors a ⟶ B.tensorFactors (τ.fac a) :=
  tensorFamMap a.m (X := fun i => A.obj (a.factor i))
    (Y := fun i => B.obj ((τ.fac a).factor i))
    (fun i => φ.app (a.factor i) ≫ eqToHom (congrArg B.obj (τ.factor_fac a i).symm))

private def fdCongr {T X T' X' : FlowTriple P} (d : FaceDatum T X) (h₁ : T = T') (h₂ : X = X') :
    FaceDatum T' X' := by
  subst h₁ h₂
  exact d

private theorem fdCongr_k {T X T' X' : FlowTriple P} (d : FaceDatum T X) (h₁ : T = T')
    (h₂ : X = X') : (fdCongr d h₁ h₂).k.val = d.k.val := by
  subst h₁ h₂
  rfl

private def pdCongr {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B) (h₁ : T = T')
    (h₂ : A = A') (h₃ : B = B') : ProdDatum T' A' B' := by
  subst h₁ h₂ h₃
  exact d

private theorem pdCongr_k {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B) (h₁ : T = T')
    (h₂ : A = A') (h₃ : B = B') : (pdCongr d h₁ h₂ h₃).k.val = d.k.val := by
  subst h₁ h₂ h₃
  rfl

private theorem pdCongr_q {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B) (h₁ : T = T')
    (h₂ : A = A') (h₃ : B = B') :
    (⟨_, (pdCongr d h₁ h₂ h₃).q⟩ : P.total) = ⟨_, d.q⟩ := by
  subst h₁ h₂ h₃
  rfl

theorem word_face (φ : TMor τ A B) {t : FlowTriple P} {a b : FlowFactors t} (e : Coarsens a b)
    (hf : e.IsFace) (he : e.IsProd ∨ e.IsFace) :
    word φ a ≫ B.elemStep (τ.coar e) he = A.elemStep e he ≫ word φ b := by
  let p := e.facePosition hf
  let p' : (τ.coar e).FacePosition hf :=
    { gap := p.gap
      slot := p.slot
      pos := p.pos
      bound := p.bound
      skip := p.skip
      lo := p.lo
      hi := p.hi
      other := fun j hj => (τ.factor_fac b j).trans
        ((congrArg τ.tri (p.other j hj)).trans (τ.factor_fac a _).symm)
      datum := fdCongr (τ.faceDatum p.datum) (τ.factor_fac b _).symm (τ.factor_fac a _).symm
      index := (fdCongr_k _ _ _).trans p.index }
  rw [B.elemStep_face (c := τ.coar e) he p', A.elemStep_face he p]
  unfold FModule.faceStep
  let f : ∀ i : Fin a.m, A.obj (a.factor i) ⟶ B.obj ((τ.fac a).factor i) := fun i =>
    φ.app (a.factor i) ≫ eqToHom (congrArg B.obj (τ.factor_fac a i).symm)
  have n1 := ProdFaceDiamond.tensorFam_cast_natural (C := C) hf.1
    (X := fun i => A.obj (a.factor i)) (Y := fun i => B.obj ((τ.fac a).factor i)) f
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) n1).trans ?_)
  rw [Category.assoc, Category.assoc]
  refine congrArg (fun z => _ ≫ z) ?_
  refine (ImplicitAtlas.Full.FA.tensorFamMap_comp _ _ _).trans
    (Eq.trans ?_ (ImplicitAtlas.Full.FA.tensorFamMap_comp _ _ _).symm)
  refine congrArg (tensorFamMap b.m) (funext fun i => ?_)
  show f (i.cast hf.1) ≫ B.faceComponent p' i =
    A.faceComponent p i ≫ φ.app (b.factor i) ≫
      eqToHom (congrArg B.obj (τ.factor_fac b i).symm)
  by_cases hi : i = p.slot
  · subst hi
    have hB := ProdFaceDiamond.faceComp_slot B p'
    change B.faceComponent p' p.slot = _ at hB
    rw [hB, ProdFaceDiamond.faceComp_slot A p]
    have key := ProdFaceDiamond.faceMap_transport B (τ.faceDatum p.datum) p'.datum
      (τ.factor_fac b _).symm (τ.factor_fac a _).symm (fdCongr_k _ _ _).symm
    show (φ.app _ ≫ eqToHom _) ≫ B.toFModuleData.faceMap p'.datum = _
    rw [Category.assoc, ← key, ← Category.assoc, ← φ.face p.datum, Category.assoc]
  · rw [ProdFaceDiamond.faceComp_off A p hi]
    have hB := ProdFaceDiamond.faceComp_off B p' (i := i) hi
    rw [hB]
    show (φ.app _ ≫ eqToHom _) ≫ eqToHom _ = _
    rw [Category.assoc, eqToHom_trans]
    exact app_transport φ (p.other i hi).symm _ _

theorem tail_transport (φ : TMor τ A B) {X Y : FlowTriple P} (h : X = Y) {N M : C}
    (e₀ : N = A.obj X) (e₀' : N = A.obj Y) (e₁ : B.obj (τ.tri X) = M)
    (e₂ : B.obj (τ.tri Y) = M) :
    eqToHom e₀ ≫ φ.app X ≫ eqToHom e₁ = eqToHom e₀' ≫ φ.app Y ≫ eqToHom e₂ := by
  subst h
  rfl

theorem word_prod (φ : TMor τ A B) {t : FlowTriple P} {a b : FlowFactors t} (e : Coarsens a b)
    (hp : e.IsProd) (he : e.IsProd ∨ e.IsFace) :
    word φ a ≫ B.elemStep (τ.coar e) he = A.elemStep e he ≫ word φ b := by
  let p := e.productPosition hp
  let p' : (τ.coar e).ProductPosition hp :=
    { slot := p.slot
      skip := p.skip
      before := fun i hi => (τ.factor_fac b i).trans
        ((congrArg τ.tri (p.before i hi)).trans (τ.factor_fac a _).symm)
      after := fun i hi => (τ.factor_fac b i).trans
        ((congrArg τ.tri (p.after i hi)).trans (τ.factor_fac a _).symm)
      datum := pdCongr (τ.prodDatum p.datum) (τ.factor_fac b _).symm (τ.factor_fac a _).symm
        (τ.factor_fac a _).symm
      cut := (pdCongr_k _ _ _ _).trans p.cut
      middle := (pdCongr_q _ _ _ _).trans (τ.lab_total p.middle) }
  rw [B.elemStep_prod (c := τ.coar e) he p', A.elemStep_prod he p]
  unfold FModule.productStep
  let f : ∀ i : Fin a.m, A.obj (a.factor i) ⟶ B.obj ((τ.fac a).factor i) := fun i =>
    φ.app (a.factor i) ≫ eqToHom (congrArg B.obj (τ.factor_fac a i).symm)
  let f' : ∀ j : Fin (b.m + 1), A.obj (a.factor (j.cast hp.1)) ⟶
      B.obj ((τ.fac a).factor (j.cast hp.1)) := fun j => f (j.cast hp.1)
  let g : ∀ i : Fin b.m, A.obj (b.factor i) ⟶ B.obj ((τ.fac b).factor i) := fun i =>
    φ.app (b.factor i) ≫ eqToHom (congrArg B.obj (τ.factor_fac b i).symm)
  have n1 := ProdFaceDiamond.tensorFam_cast_natural (C := C) hp.1
    (X := fun i => A.obj (a.factor i)) (Y := fun i => B.obj ((τ.fac a).factor i)) f
  have n2 := ProdFaceDiamond.tensorPair_natural (C := C) b.m
    (X := fun j => A.obj (a.factor (j.cast hp.1)))
    (Y := fun j => B.obj ((τ.fac a).factor (j.cast hp.1))) f' p.slot
  have n3 : ∀ i : Fin b.m,
      ProdFaceDiamond.pairMap f' p.slot i ≫ B.productComponent p' i =
        A.productComponent p i ≫ g i := by
    intro i
    rcases lt_trichotomy i p.slot with h | h | h
    · rw [ProdFaceDiamond.pairMap_lt f' h, ProdFaceDiamond.prodComp_lt A p h]
      have hB := ProdFaceDiamond.prodComp_lt B p' (i := i) h
      rw [hB]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      show eqToHom _ ≫ (φ.app (a.factor (i.castSucc.cast hp.1)) ≫ eqToHom _) ≫ eqToHom _ =
        eqToHom _ ≫ φ.app (b.factor i) ≫ eqToHom _
      rw [Category.assoc, eqToHom_trans]
      exact tail_transport φ (p.before i h).symm _ _ _ _
    · subst h
      have hB := ProdFaceDiamond.prodComp_slot B p'
      change B.productComponent p' p.slot = _ at hB
      rw [ProdFaceDiamond.pairMap_eq f', hB, ProdFaceDiamond.prodComp_slot A p]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      refine congrArg (fun z => eqToHom _ ≫ z) ?_
      have key := ProdFaceDiamond.prodMap_transport B (τ.prodDatum p.datum) p'.datum
        (τ.factor_fac b _).symm (τ.factor_fac a _).symm (τ.factor_fac a _).symm
        (pdCongr_k _ _ _ _).symm (pdCongr_q _ _ _ _).symm
      show MonoidalCategory.tensorHom
            (φ.app (a.factor (p.slot.castSucc.cast hp.1)) ≫ eqToHom _)
            (φ.app (a.factor (p.slot.succ.cast hp.1)) ≫ eqToHom _) ≫
          B.toFModuleData.prodMap p'.datum =
        A.toFModuleData.prodMap p.datum ≫ φ.app (b.factor p.slot) ≫ eqToHom _
      rw [tensor_comp, Category.assoc, ← key, ← Category.assoc, ← Category.assoc,
        ← φ.prod p.datum]
    · rw [ProdFaceDiamond.pairMap_gt f' h, ProdFaceDiamond.prodComp_gt A p h]
      have hB := ProdFaceDiamond.prodComp_gt B p' (i := i) h
      rw [hB]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      show eqToHom _ ≫ (φ.app (a.factor (i.succ.cast hp.1)) ≫ eqToHom _) ≫ eqToHom _ =
        eqToHom _ ≫ φ.app (b.factor i) ≫ eqToHom _
      rw [Category.assoc, eqToHom_trans]
      exact tail_transport φ (p.after i h).symm _ _ _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) n1).trans ?_)
  rw [Category.assoc, Category.assoc, Category.assoc]
  refine congrArg (fun z => _ ≫ z) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) n2).trans ?_)
  rw [Category.assoc]
  refine congrArg (fun z => _ ≫ z) ?_
  refine (ImplicitAtlas.Full.FA.tensorFamMap_comp _ _ _).trans
    (Eq.trans ?_ (ImplicitAtlas.Full.FA.tensorFamMap_comp _ _ _).symm)
  exact congrArg (tensorFamMap b.m) (funext n3)

theorem word_step (φ : TMor τ A B) {t : FlowTriple P} {a b : FlowFactors t} (e : Coarsens a b)
    (he : e.IsProd ∨ e.IsFace) :
    word φ a ≫ B.elemStep (τ.coar e) he = A.elemStep e he ≫ word φ b := by
  rcases id he with h | h
  · exact word_prod φ e h he
  · exact word_face φ e h he

theorem word_block (φ : TMor τ A B) {t : FlowTriple P} {a b : FlowFactors t}
    (c : Coarsens a b) :
    word φ a ≫ B.blockArrow (τ.coar c) = A.blockArrow c ≫ word φ b := by
  suffices ∀ n : ℕ, ∀ {a b : FlowFactors t} (c : Coarsens a b), a.codim ≤ n →
      word φ a ≫ B.blockArrow (τ.coar c) = A.blockArrow c ≫ word φ b from
    this a.codim c le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hn
    by_cases h : a = b
    · subst h
      rw [c.witness_unique (Coarsens.refl a),
        (τ.coar (Coarsens.refl a)).witness_unique (Coarsens.refl (τ.fac a)),
        A.blockArrow_id, B.blockArrow_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    obtain ⟨w, ⟨e⟩, ⟨f⟩, he⟩ := exists_single_step c h
    have hstep : e.IsProd ∨ e.IsFace := he
    have hw : w.codim < n := Nat.lt_of_succ_le ((e.codim_elementary hstep).le.trans hn)
    have h1 : A.blockArrow c = A.elemStep e hstep ≫ A.blockArrow f := by
      rw [c.witness_unique (e.trans f), A.step_blockArrow e hstep f]
    have h2 : B.blockArrow (τ.coar c) =
        B.elemStep (τ.coar e) hstep ≫ B.blockArrow (τ.coar f) := by
      refine Eq.trans ?_ (B.step_blockArrow (τ.coar e) hstep (τ.coar f)).symm
      exact congrArg B.blockArrow (Coarsens.witness_unique _ _)
    rw [h1, h2, ← Category.assoc, word_step φ e hstep, Category.assoc,
      ih _ hw f le_rfl, Category.assoc]

theorem compose_congr (B : FModule C P) {t : FlowTriple P} {u v : FlowFactors t} (h : u = v) :
    B.compose u = eqToHom (congrArg B.tensorFactors h) ≫ B.compose v := by
  subst h
  simp

theorem eqToHom_unit_tensor {M N : C} (e : M = N) (h : 𝟙_ C ⊗ M = 𝟙_ C ⊗ N) :
    eqToHom h = 𝟙 (𝟙_ C) ⊗ eqToHom e := by
  subst e
  simp

theorem word_top (φ : TMor τ A B) (t : FlowTriple P) :
    word φ (FlowFactors.top t) ≫ B.compose (τ.fac (FlowFactors.top t)) =
      A.compose (FlowFactors.top t) ≫ φ.app t := by
  have h := τ.fac_top t
  rw [compose_congr B h, A.compose_top t, B.compose_top (τ.tri t)]
  have e : B.obj ((τ.fac (FlowFactors.top t)).factor (Fin.last 0)) =
      B.obj ((FlowFactors.top (τ.tri t)).factor (Fin.last 0)) := by
    rw [τ.factor_fac, FlowFactors.top_factor, FlowFactors.top_factor]
  have h' : (eqToHom (congrArg B.tensorFactors h) :
      𝟙_ C ⊗ B.obj ((τ.fac (FlowFactors.top t)).factor (Fin.last 0)) ⟶
        𝟙_ C ⊗ B.obj ((FlowFactors.top (τ.tri t)).factor (Fin.last 0))) =
      𝟙 (𝟙_ C) ⊗ eqToHom e := eqToHom_unit_tensor e _
  have hw : word φ (FlowFactors.top t) =
      (𝟙 (𝟙_ C) ⊗ (φ.app ((FlowFactors.top t).factor (Fin.last 0)) ≫
        eqToHom (congrArg B.obj (τ.factor_fac (FlowFactors.top t) (Fin.last 0)).symm))) := rfl
  rw [hw]
  refine (congrArg (fun z => (𝟙 (𝟙_ C) ⊗ (φ.app ((FlowFactors.top t).factor (Fin.last 0)) ≫
      eqToHom (congrArg B.obj (τ.factor_fac (FlowFactors.top t) (Fin.last 0)).symm))) ≫
      z ≫ (λ_ (B.obj ((FlowFactors.top (τ.tri t)).factor (Fin.last 0)))).hom ≫
      eqToHom (congrArg B.obj (FlowFactors.top_factor (τ.tri t) (Fin.last 0)))) h').trans ?_
  rw [← Category.assoc, ← tensor_comp, Category.id_comp, Category.assoc, eqToHom_trans,
    id_tensorHom, leftUnitor_naturality_assoc, Category.assoc, eqToHom_trans]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (fun z => _ ≫ z) ?_
  exact app_transport φ (FlowFactors.top_factor t (Fin.last 0)) _ rfl |>.trans
    (by rw [eqToHom_refl, Category.comp_id])

theorem word_compose (φ : TMor τ A B) {t : FlowTriple P} (a : FlowFactors t) :
    word φ a ≫ B.compose (τ.fac a) = A.compose a ≫ φ.app t := by
  obtain ⟨c⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top a)
  rw [← (B.blockArrow_laws (τ.coar c)).1, ← (A.blockArrow_laws c).1, ← Category.assoc,
    word_block φ c, Category.assoc, Category.assoc]
  exact congrArg (fun z => _ ≫ z) (word_top φ t)

end ImplicitAtlas.Full.FA.CofibrantExists.Solve
end

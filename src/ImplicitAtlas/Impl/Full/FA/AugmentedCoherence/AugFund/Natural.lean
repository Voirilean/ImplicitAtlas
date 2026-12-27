import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Stratum
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Face.Regroup.Main

/-! Componentwise maps which commute with the product and face maps commute with all
composites.  The induction goes through the codimension one decompositions. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors ImplicitAtlas.Full.FA.TensorBlocks
open ImplicitAtlas.Full.FA.CofibrantExists.Solve

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem tensorFamMap_heq {n m : ℕ} (h : n = m) {X Y : Fin n → C} {X' Y' : Fin m → C}
    (f : ∀ i, X i ⟶ Y i) (f' : ∀ i, X' i ⟶ Y' i)
    (hx : ∀ i, X i = X' (i.cast h)) (hy : ∀ i, Y i = Y' (i.cast h))
    (hf : ∀ i, HEq (f i) (f' (i.cast h))) :
    HEq (tensorFamMap n f) (tensorFamMap m f') := by
  subst h
  obtain rfl : X = X' := funext hx
  obtain rfl : Y = Y' := funext hy
  obtain rfl : f = f' := funext fun i => eq_of_heq (hf i)
  rfl

theorem conj_of_heq {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'} (h : HEq f g) (hA : A = A')
    (hB : B = B') : f ≫ eqToHom hB = eqToHom hA ≫ g := by
  subst hA hB
  simp [eq_of_heq h]

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {A B : FModule C P} (f : ∀ v, A.obj v ⟶ B.obj v)
variable {t : FlowTriple P}

def wordMap (a : FlowFactors t) : A.tensorFactors a ⟶ B.tensorFactors a :=
  tensorFamMap a.m (X := fun i => A.obj (a.factor i)) (Y := fun i => B.obj (a.factor i))
    (fun i => f (a.factor i))

def entryMap (a : FlowFactors t) (n : ℕ) : A.blockEntry a n ⟶ B.blockEntry a n :=
  if h : n < a.m then
    eqToHom (A.blockEntry_at a ⟨n, h⟩) ≫ f (a.factor ⟨n, h⟩) ≫
      eqToHom (B.blockEntry_at a ⟨n, h⟩).symm
  else eqToHom (by unfold FModule.blockEntry; rw [dif_neg h, dif_neg h])

theorem entryMap_at (a : FlowFactors t) (i : Fin a.m) :
    entryMap f a i.val = eqToHom (A.blockEntry_at a i) ≫ f (a.factor i) ≫
      eqToHom (B.blockEntry_at a i).symm := by
  unfold entryMap
  rw [dif_pos i.isLt]

theorem entryMap_heq (a : FlowFactors t) (i : Fin a.m) :
    HEq (entryMap f a i.val) (f (a.factor i)) := by
  rw [entryMap_at]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

theorem wordMap_prefix (a : FlowFactors t) :
    wordMap f a ≫ eqToHom (B.prefix_end a).symm =
      eqToHom (A.prefix_end a).symm ≫ prefixMap (entryMap f a) a.m := by
  refine conj_of_heq ?_ (A.prefix_end a).symm (B.prefix_end a).symm
  unfold wordMap prefixMap
  exact tensorFamMap_heq rfl _ _ (fun i => (A.blockEntry_at a i).symm)
    (fun i => (B.blockEntry_at a i).symm) (fun i => (entryMap_heq f a i).symm)

theorem wordMap_regroup {a b : FlowFactors t} (c : Coarsens a b) :
    wordMap f a ≫ (B.regroup c).hom =
      (A.regroup c).hom ≫ prefixMap (partsMap (entryMap f a) c.cut) b.m := by
  have eA := congrArg (wordPrefix (A.blockEntry a)) c.cut_end.symm
  have eB := congrArg (wordPrefix (B.blockEntry a)) c.cut_end.symm
  have hA : (A.regroup c).hom = eqToHom (A.prefix_end a).symm ≫ eqToHom eA ≫
      (TensorBlocks.group (A.blockEntry a) c.cut c.cut_zero c.cut_succ_le b.m).hom := by
    unfold FModule.regroup
    rw [Iso.trans_hom, eqToIso.hom, ← Category.assoc, eqToHom_trans]
  have hB : (B.regroup c).hom = eqToHom (B.prefix_end a).symm ≫ eqToHom eB ≫
      (TensorBlocks.group (B.blockEntry a) c.cut c.cut_zero c.cut_succ_le b.m).hom := by
    unfold FModule.regroup
    rw [Iso.trans_hom, eqToIso.hom, ← Category.assoc, eqToHom_trans]
  rw [hA, hB, ← Category.assoc, wordMap_prefix, Category.assoc, Category.assoc, Category.assoc]
  congr 1
  rw [← Category.assoc, prefixMap_cast (entryMap f a) c.cut_end.symm, Category.assoc,
    group_natural]

theorem partsMap_block {a b : FlowFactors t} (c : Coarsens a b) (i : Fin b.m) (w : c.Block i) :
    partsMap (entryMap f a) c.cut i.val ≫ eqToHom (B.block_tensor c i w) =
      eqToHom (A.block_tensor c i w) ≫ wordMap f w.word := by
  refine conj_of_heq ?_ (A.block_tensor c i w) (B.block_tensor c i w)
  unfold partsMap intervalMap prefixMap wordMap
  have e : ∀ k : Fin (c.width i), w.word.factor (k.cast w.size.symm) =
      a.factor (c.sourceIndex i k) := fun k => w.factors (k.cast w.size.symm)
  refine tensorFamMap_heq w.size.symm _ _
    (fun k => (A.blockEntry_at a (c.sourceIndex i k)).trans (congrArg A.obj (e k).symm))
    (fun k => (B.blockEntry_at a (c.sourceIndex i k)).trans (congrArg B.obj (e k).symm))
    (fun k => ?_)
  show HEq (entryMap f a (c.sourceIndex i k).val) (f (w.word.factor (k.cast w.size.symm)))
  rw [e k]
  exact entryMap_heq f a (c.sourceIndex i k)

theorem blockArrow_wordMap {a b : FlowFactors t} (c : Coarsens a b)
    (hb : ∀ i, A.compose (c.intervalBlock i).word ≫ f (b.factor i) =
      wordMap f (c.intervalBlock i).word ≫ B.compose (c.intervalBlock i).word) :
    A.blockArrow c ≫ wordMap f b = wordMap f a ≫ B.blockArrow c := by
  have hA : A.blockArrow c = (A.regroup c).hom ≫
      tensorFamMap b.m (X := fun i => parts (A.blockEntry a) c.cut i.val)
        (Y := fun i => A.obj (b.factor i))
        (fun i => eqToHom (A.block_tensor c i (c.intervalBlock i)) ≫
          A.compose (c.intervalBlock i).word) := rfl
  have hB : B.blockArrow c = (B.regroup c).hom ≫
      tensorFamMap b.m (X := fun i => parts (B.blockEntry a) c.cut i.val)
        (Y := fun i => B.obj (b.factor i))
        (fun i => eqToHom (B.block_tensor c i (c.intervalBlock i)) ≫
          B.compose (c.intervalBlock i).word) := rfl
  rw [hA, hB, Category.assoc, ← Category.assoc (wordMap f a), wordMap_regroup, Category.assoc]
  congr 1
  refine (tensorFamMap_comp _ _ _).trans (Eq.trans ?_ (tensorFamMap_comp b.m
    (X := fun i => parts (A.blockEntry a) c.cut i.val)
    (fun i => partsMap (entryMap f a) c.cut i.val)
    (fun i => eqToHom (B.block_tensor c i (c.intervalBlock i)) ≫
      B.compose (c.intervalBlock i).word)).symm)
  refine congrArg (tensorFamMap b.m) (funext fun i => ?_)
  rw [Category.assoc, hb i, ← Category.assoc (partsMap (entryMap f a) c.cut i.val),
    partsMap_block, Category.assoc]

theorem kap1_wordMap (u : FlowFactors t) (h : u.m = 1) {T : FlowTriple P}
    (hT : u.factor ⟨0, by omega⟩ = T) :
    wordMap f u ≫ (kap1 B u h hT).hom = (kap1 A u h hT).hom ≫ f T := by
  subst hT
  refine word1_square u.m h _ (f _) (eqToIso rfl) (eqToIso rfl) ?_
  simp

theorem kap2_wordMap (u : FlowFactors t) (h : u.m = 2) {L M : FlowTriple P}
    (hL : u.factor ⟨0, by omega⟩ = L) (hM : u.factor ⟨1, by omega⟩ = M) :
    wordMap f u ≫ (kap2 B u h hL hM).hom = (kap2 A u h hL hM).hom ≫ (f L ⊗ f M) := by
  subst hL hM
  refine word2_square u.m h _ (f _) (f _) (eqToIso rfl) (eqToIso rfl)
    (eqToIso rfl) (eqToIso rfl) ?_ ?_
  · simp
  · simp

/-- Compatibility with the composite of one decomposition. -/
def CompAt (w : FlowFactors t) : Prop := A.compose w ≫ f t = wordMap f w ≫ B.compose w

/-- Compatibility with the product and face maps into one triple. -/
def ElemAt (t : FlowTriple P) : Prop :=
  (∀ (X Y : FlowTriple P) (d : ProdDatum t X Y),
    A.toFModuleData.prodMap d ≫ f t = (f X ⊗ f Y) ≫ B.toFModuleData.prodMap d) ∧
  (∀ (X : FlowTriple P) (e : FaceDatum t X),
    A.toFModuleData.faceMap e ≫ f t = f X ≫ B.toFModuleData.faceMap e)

theorem compAt_top (t : FlowTriple P) : CompAt f (FlowFactors.top t) := by
  have hA := CofibrantExists.Solve.compose_top_kap A t
  have hB := CofibrantExists.Solve.compose_top_kap B t
  unfold CompAt
  rw [hA, hB]
  exact (kap1_wordMap f (FlowFactors.top t) rfl (FlowFactors.top_factor t _)).symm

theorem compAt_of_le {w c : FlowFactors t} (γ : Coarsens w c)
    (hb : ∀ i, CompAt f (γ.intervalBlock i).word) (hc : CompAt f c) : CompAt f w := by
  unfold CompAt at hc ⊢
  rw [← (A.blockArrow_laws γ).1, Category.assoc, hc, ← Category.assoc,
    blockArrow_wordMap f γ hb, Category.assoc, (B.blockArrow_laws γ).1]

theorem compAt_Pc {X Y : FlowTriple P} (d : ProdDatum t X Y)
    (h : A.toFModuleData.prodMap d ≫ f t = (f X ⊗ f Y) ≫ B.toFModuleData.prodMap d) :
    CompAt f (LiftData.Pc d) := by
  unfold CompAt
  rw [compose_Pc A d, compose_Pc B d, Category.assoc, h, ← Category.assoc, ← Category.assoc,
    kap2_wordMap]

theorem prod_of_compAt {X Y : FlowTriple P} (d : ProdDatum t X Y)
    (h : CompAt f (LiftData.Pc d)) :
    A.toFModuleData.prodMap d ≫ f t = (f X ⊗ f Y) ≫ B.toFModuleData.prodMap d := by
  unfold CompAt at h
  rw [compose_Pc A d, compose_Pc B d, Category.assoc, ← Category.assoc (wordMap f _),
    kap2_wordMap f (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d),
    Category.assoc] at h
  exact (cancel_epi _).1 h

theorem compAt_Fc {X : FlowTriple P} (e : FaceDatum t X)
    (h : A.toFModuleData.faceMap e ≫ f t = f X ≫ B.toFModuleData.faceMap e) :
    CompAt f (LiftData.Fc e) := by
  unfold CompAt
  rw [compose_Fc A e, compose_Fc B e, Category.assoc, h, ← Category.assoc, ← Category.assoc,
    kap1_wordMap]

theorem face_of_compAt {X : FlowTriple P} (e : FaceDatum t X)
    (h : CompAt f (LiftData.Fc e)) :
    A.toFModuleData.faceMap e ≫ f t = f X ≫ B.toFModuleData.faceMap e := by
  unfold CompAt at h
  rw [compose_Fc A e, compose_Fc B e, Category.assoc, ← Category.assoc (wordMap f _),
    kap1_wordMap f (LiftData.Fc e) (LiftData.Fm e) (LiftData.Ff e), Category.assoc] at h
  exact (cancel_epi _).1 h

end General

/-! ### The induction -/

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]

theorem isZero_tensorFam : ∀ (n : ℕ) (X : Fin n → SuperComplex R) (i : Fin n),
    IsZero (X i) → IsZero (tensorFam n X)
  | 0, _, i, _ => i.elim0
  | n + 1, X, i, h => by
    show IsZero (tensorFam n (fun j => X j.castSucc) ⊗ X (Fin.last n))
    induction i using Fin.lastCases with
    | last => exact SuperComplex.isZero_tensor_right R _ h
    | cast j => exact SuperComplex.isZero_tensor_left R (isZero_tensorFam n _ j h) _

theorem isZero_tensorFactors (A : FModule (SuperComplex R) P) {t : FlowTriple P}
    (w : FlowFactors t) (i : Fin w.m) (h : ¬A.Supp (w.factor i)) : IsZero (A.tensorFactors w) :=
  isZero_tensorFam _ _ i (CofibrantExists.isZero_of_not_supp A _ h)

theorem compAt_all {A B : FModule (SuperComplex R) P} (f : ∀ v, A.obj v ⟶ B.obj v)
    (μ : FlowTriple P → ℕ)
    (hμp : ∀ {T X Y : FlowTriple P} (_ : ProdDatum T X Y), A.Supp X → A.Supp Y →
      μ X < μ T ∧ μ Y < μ T)
    (hμf : ∀ {T X : FlowTriple P} (_ : FaceDatum T X), A.Supp X → μ X < μ T)
    (N : ℕ) (h : ∀ t, μ t < N → ElemAt f t) :
    ∀ t, μ t < N → ∀ w : FlowFactors t, CompAt f w := by
  suffices ∀ n t, μ t = n → n < N → ∀ w : FlowFactors t, CompAt f w from
    fun t ht w => this _ t rfl ht w
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn w
    by_cases hw : ∀ i, A.Supp (w.factor i)
    swap
    · push_neg at hw
      obtain ⟨i, hi⟩ := hw
      exact (isZero_tensorFactors A w i hi).eq_of_src _ _
    by_cases htop : w = FlowFactors.top t
    · subst htop
      exact compAt_top f t
    have htN : μ t < N := ht ▸ hn
    rcases exists_codim_one w htop with ⟨X, Y, d, hd⟩ | ⟨X, e, hd⟩
    · obtain ⟨γ⟩ := (FlowFactors.le_def _ _).mp hd
      have hfac : ∀ i, A.Supp ((LiftData.Pc d).factor i) := fun i =>
        FModule.Supp.of_factors A _ (γ.intervalBlock i).word rfl (fun k => by
          rw [(γ.intervalBlock i).factors k]; exact hw _)
      have hX : A.Supp X := LiftData.Pf0 d ▸ hfac _
      have hY : A.Supp Y := LiftData.Pf1 d ▸ hfac _
      have hlt : ∀ i, μ ((LiftData.Pc d).factor i) < n := by
        intro i
        have hm := LiftData.Pm d
        have hi := i.isLt
        rcases Nat.eq_zero_or_pos i.val with h0 | h0
        · have e0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [e0, LiftData.Pf0 d, ← ht]
          exact (hμp d hX hY).1
        · have e1 : i = ⟨1, by omega⟩ := Fin.ext (by show i.val = 1; omega)
          rw [e1, LiftData.Pf1 d, ← ht]
          exact (hμp d hX hY).2
      exact compAt_of_le f γ
        (fun i => ih _ (hlt i) _ rfl (lt_trans (hlt i) hn) _)
        (compAt_Pc f d ((h t htN).1 X Y d))
    · obtain ⟨γ⟩ := (FlowFactors.le_def _ _).mp hd
      have hfac : ∀ i, A.Supp ((LiftData.Fc e).factor i) := fun i =>
        FModule.Supp.of_factors A _ (γ.intervalBlock i).word rfl (fun k => by
          rw [(γ.intervalBlock i).factors k]; exact hw _)
      have hX : A.Supp X := LiftData.Ff e ▸ hfac _
      have hlt : ∀ i, μ ((LiftData.Fc e).factor i) < n := by
        intro i
        have hm := LiftData.Fm e
        have hi := i.isLt
        have e0 : i = ⟨0, by omega⟩ := Fin.ext (by show i.val = 0; omega)
        rw [e0, LiftData.Ff e, ← ht]
        exact hμf e hX
      exact compAt_of_le f γ
        (fun i => ih _ (hlt i) _ rfl (lt_trans (hlt i) hn) _)
        (compAt_Fc f e ((h t htN).2 X e))

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund
end

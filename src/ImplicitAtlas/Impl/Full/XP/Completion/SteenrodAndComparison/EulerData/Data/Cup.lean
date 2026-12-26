import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.OpenBasics.Proof

/-!
# Representatives and cup products in relative Čech cohomology

Every class of `RelCechH` is represented on one pair cover, pair covers have common
refinements, and the Alexander–Whitney product of alternating cocycles, computed on increasing
tuples and extended alternately, is an alternating cocycle.
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.XP.CechOpenBasics
open scoped DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

set_option maxHeartbeats 1000000

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-! ## Representatives -/

section Rep
variable {F : HA.OpenModule R X} {A : Opens X} {p : ℕ}

theorem relClass_pull {V W : PairCover X A} (m : PairCoverMap (ContinuousMap.id X) V W)
    (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p) :
    relClass F A p W (m.pull (idCoeff F) p c) (m.pull_cocycles (idCoeff F) p c hc) =
      relClass F A p V c hc := by
  refine (Submodule.Quotient.eq _).mpr ?_
  show relIn F A p W (m.pull (idCoeff F) p c) - relIn F A p V c ∈ relB F A p
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨V, W, m, c, hc, rfl⟩)

/-- Some pair cover of `(X, A)`. -/
def basePair (A : Opens X) : PairCover X A :=
  PairCover.adjoin ⟨Unit, fun _ => ⊤, fun _ => ⟨(), trivial⟩⟩ A Set.univ
    (fun _ _ => ⟨(), trivial, trivial⟩)

/-- The common refinement of two pair covers of the same pair. -/
def interPair (V W : PairCover X A) : PairCover X A where
  cover := ⟨V.cover.ι × W.cover.ι, fun a => V.cover.set a.1 ⊓ W.cover.set a.2, fun x => by
    obtain ⟨a, ha⟩ := V.cover.covers x
    obtain ⟨b, hb⟩ := W.cover.covers x
    exact ⟨(a, b), ha, hb⟩⟩
  sub := {a | a.1 ∈ V.sub ∧ a.2 ∈ W.sub}
  sub_le a ha := inf_le_left.trans (V.sub_le a.1 ha.1)
  sub_covers x hx := by
    obtain ⟨a, ha, hxa⟩ := V.sub_covers x hx
    obtain ⟨b, hb, hxb⟩ := W.sub_covers x hx
    exact ⟨(a, b), ⟨ha, hb⟩, hxa, hxb⟩

def interFst (V W : PairCover X A) :
    PairCoverMap (ContinuousMap.id X) V (interPair V W) where
  toFun := Prod.fst
  le _ _ hx := hx.1
  maps_sub _ hb := hb.1

def interSnd (V W : PairCover X A) :
    PairCoverMap (ContinuousMap.id X) W (interPair V W) where
  toFun := Prod.snd
  le _ _ hx := hx.2
  maps_sub _ hb := hb.2

theorem exists_relClass (x : RelCechH F A p) :
    ∃ (V : PairCover X A) (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p),
      x = relClass F A p V c hc := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine Submodule.iSup_induction' (p := fun V : PairCover X A =>
      Submodule.map (relIn F A p V) (relCocycles F V p))
    (C := fun z hz => ∃ (V : PairCover X A) (c : HA.CechCochains F V.cover p)
      (hc : c ∈ relCocycles F V p), (Submodule.Quotient.mk ⟨z, hz⟩ : RelCechH F A p) =
        relClass F A p V c hc) ?_ ?_ ?_ hz
  · rintro V z ⟨c, hc, rfl⟩
    exact ⟨V, c, hc, rfl⟩
  · refine ⟨basePair A, 0, zero_mem _, ?_⟩
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact (map_zero (relIn F A p (basePair A))).symm
  · rintro x y hx hy ⟨V, c, hc, e⟩ ⟨W, d, hd, e'⟩
    have hc' := (interFst V W).pull_cocycles (idCoeff F) p c hc
    have hd' := (interSnd V W).pull_cocycles (idCoeff F) p d hd
    refine ⟨interPair V W, _, add_mem hc' hd', ?_⟩
    have h1 : (Submodule.Quotient.mk ⟨x + y, add_mem hx hy⟩ : RelCechH F A p) =
        Submodule.Quotient.mk ⟨x, hx⟩ + Submodule.Quotient.mk ⟨y, hy⟩ := rfl
    rw [h1, e, e', ← relClass_pull (interFst V W) c hc, ← relClass_pull (interSnd V W) d hd]
    unfold relClass
    rw [← Submodule.Quotient.mk_add]
    refine congrArg _ (Subtype.ext ?_)
    exact (map_add (relIn F A p (interPair V W)) _ _).symm

/-- The common refinement of a cover and a pair cover; the subfamily comes from the pair. -/
def prodPair (P : HA.OpenCechCover X) (V : PairCover X A) : PairCover X A where
  cover := ⟨P.ι × V.cover.ι, fun a => P.set a.1 ⊓ V.cover.set a.2, fun x => by
    obtain ⟨a, ha⟩ := P.covers x
    obtain ⟨b, hb⟩ := V.cover.covers x
    exact ⟨(a, b), ha, hb⟩⟩
  sub := {a | a.2 ∈ V.sub}
  sub_le a ha := inf_le_right.trans (V.sub_le a.2 ha)
  sub_covers x hx := by
    obtain ⟨b, hb, hxb⟩ := V.sub_covers x hx
    obtain ⟨a, ha⟩ := P.covers x
    exact ⟨(a, b), hb, ha, hxb⟩

def prodPairSnd (P : HA.OpenCechCover X) (V : PairCover X A) :
    PairCoverMap (ContinuousMap.id X) V (prodPair P V) where
  toFun := Prod.snd
  le _ _ hx := hx.2
  maps_sub _ hb := hb

def prodPairFst {B : Opens X} (Q : PairCover X B) (V : PairCover X A) :
    PairCoverMap (ContinuousMap.id X) Q (PairCover.forget (prodPair Q.cover V)) where
  toFun := Prod.fst
  le _ _ hx := hx.1
  maps_sub _ hb := hb.elim

end Rep

/-! ## The cup product of cochains -/

theorem sort_comp_perm {n : ℕ} {α : Type} [LinearOrder α] {t : Fin n → α}
    (ht : Function.Injective t) (τ : Equiv.Perm (Fin n)) :
    τ * Tuple.sort (t ∘ τ) = Tuple.sort t := by
  refine Tuple.eq_sort_iff.mpr ⟨?_, fun i j hij h => ?_⟩
  · exact Tuple.monotone_sort (t ∘ τ)
  · exact absurd ((τ * Tuple.sort (t ∘ τ)).injective (ht h)) hij.ne

section Cup
variable {F G H : HA.OpenModule R X}
  (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
  (V : HA.OpenCechCover X) {p q m : ℕ} (hm : p + q = m)
  (a : HA.CechCochains F V p) (b : HA.CechCochains G V q)

def cupRaw : HA.CechCochains H V m := fun t =>
  pair (HA.cechPatch V t) (pull F V a t (frontFace hm)) (pull G V b t (backFace hm))

variable [LinearOrder V.ι]

def cupAlt : HA.CechCochains H V m := fun t =>
  if Function.Injective t then
    ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) •
      pull H V (cupRaw pair V hm a b) t (Tuple.sort t)
  else 0

theorem cupAlt_apply (t : Fin (m+1) → V.ι) : cupAlt pair V hm a b t =
    if Function.Injective t then
      ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) •
        pull H V (cupRaw pair V hm a b) t (Tuple.sort t)
    else 0 := rfl

theorem pull_id_self {k : ℕ} (c : HA.CechCochains H V k) (t : Fin (k+1) → V.ι) :
    pull H V c t id = c t :=
  ConcreteCategory.congr_hom (H.res_id _) (c t)

theorem cupAlt_mem : cupAlt pair V hm a b ∈ HA.cechAlt H V m := by
  refine ⟨fun t ht => if_neg ht, fun τ t => ?_⟩
  change pull H V (cupAlt pair V hm a b) t τ =
    ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • cupAlt pair V hm a b t
  by_cases ht : Function.Injective t
  · have htτ : Function.Injective (t ∘ τ) := ht.comp τ.injective
    have e := sort_comp_perm ht τ
    have h1 : pull H V (cupAlt pair V hm a b) t τ =
        ((Equiv.Perm.sign (Tuple.sort (t ∘ τ)) : ℤˣ) : ℤ) •
          pull H V (cupRaw pair V hm a b) t (Tuple.sort t) := by
      have h0 : cupAlt pair V hm a b (t ∘ τ) =
          ((Equiv.Perm.sign (Tuple.sort (t ∘ τ)) : ℤˣ) : ℤ) •
            pull H V (cupRaw pair V hm a b) (t ∘ τ) (Tuple.sort (t ∘ τ)) :=
        if_pos htτ
      unfold pull
      rw [h0, map_zsmul]
      congr 1
      have h2 : (H.res _ _ (HA.cechPatch_le_comp V t τ)).hom
          (pull H V (cupRaw pair V hm a b) (t ∘ τ) (Tuple.sort (t ∘ τ))) =
          pull H V (cupRaw pair V hm a b) t (τ ∘ Tuple.sort (t ∘ τ)) :=
        H.res_res_apply _ _ _
      refine h2.trans (pull_congr H V _ t ?_)
      exact congrArg (fun σ : Equiv.Perm (Fin (m+1)) => t ∘ σ) e
    have hs : Equiv.Perm.sign (Tuple.sort (t ∘ τ)) =
        Equiv.Perm.sign τ * Equiv.Perm.sign (Tuple.sort t) := by
      rw [← e, Equiv.Perm.sign_mul, ← mul_assoc, Int.units_mul_self, one_mul]
    rw [h1, cupAlt_apply, if_pos ht, hs, Units.val_mul, mul_smul]
  · have htτ : ¬ Function.Injective (t ∘ τ) := fun h => ht (by
      intro i j hij
      have : τ.symm i = τ.symm j := h (by simpa using hij)
      exact τ.symm.injective this)
    have h0 : cupAlt pair V hm a b (t ∘ τ) = 0 := if_neg htτ
    unfold pull
    rw [h0, map_zero, cupAlt_apply, if_neg ht, smul_zero]

theorem cupAlt_strictMono (t : Fin (m+1) → V.ι) (ht : StrictMono t) :
    cupAlt pair V hm a b t = cupRaw pair V hm a b t := by
  have hs : Tuple.sort t = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr ht.monotone
  rw [cupAlt_apply, if_pos ht.injective, hs, Equiv.Perm.sign_refl, Units.val_one, one_smul]
  exact pull_id_self V _ t

theorem cupAlt_vanishing (S : Set V.ι) (hb : b ∈ relVanishing G V S q) :
    cupAlt pair V hm a b ∈ relVanishing H V S m := by
  intro t ht
  rw [cupAlt_apply]
  split_ifs with hi
  · have h0 : cupRaw pair V hm a b (t ∘ Tuple.sort t) = 0 := by
      have : b ((t ∘ Tuple.sort t) ∘ backFace hm) = 0 := hb _ (fun _ => ht _)
      unfold cupRaw pull
      rw [this, map_zero, map_zero]
    unfold pull
    rw [h0, map_zero, smul_zero]
  · rfl

variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
  (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
include hpair

theorem cupD_strictMono (ha : HA.cechD F V p a = 0) (hb : HA.cechD G V q b = 0)
    (t : Fin (m+2) → V.ι) (ht : StrictMono t) :
    HA.cechD H V m (cupAlt pair V hm a b) t = 0 := by
  rw [cechD_apply]
  have hface : ∀ i : Fin (m+2), pull H V (cupAlt pair V hm a b) t i.succAbove =
      pair (HA.cechPatch V t) (pull F V a t (i.succAbove ∘ frontFace hm))
        (pull G V b t (i.succAbove ∘ backFace hm)) := by
    intro i
    have hi : StrictMono (t ∘ i.succAbove) := ht.comp (Fin.strictMono_succAbove i)
    have h0 := cupAlt_strictMono pair V hm a b _ hi
    unfold pull
    rw [h0]
    unfold cupRaw pull
    rw [hpair]
    refine congrArg₂ (fun x y => pair (HA.cechPatch V t) x y) ?_ ?_
    · exact F.res_res_apply _ _ _
    · exact G.res_res_apply _ _ _
  simp only [hface]
  subst hm
  have hn : (p+1) + (q+1) = p+q+2 := by omega
  let F' : Fin (p+2) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B'' : Fin (q+2) → Fin (p+q+2) := fun k => ⟨p + k.val, by omega⟩
  let F0 : Fin (p+1) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B' : Fin (q+1) → Fin (p+q+2) := fun k => ⟨p + 1 + k.val, by omega⟩
  have da : ∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) • pull F V a t (F' ∘ k.succAbove) = 0 := by
    rw [← res_cechD, ha]
    exact map_zero _
  have db : ∑ k : Fin (q+2), ((-1 : ℤ) ^ (k : ℕ)) • pull G V b t (B'' ∘ k.succAbove) = 0 := by
    rw [← res_cechD, hb]
    exact map_zero _
  have hlast : F' ∘ (Fin.last (p+1)).succAbove = F0 := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove_last, F', F0, Fin.coe_castSucc]
  have hzero : B'' ∘ (0 : Fin (q+2)).succAbove = B' := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.zero_succAbove, B'', B', Fin.val_succ]
    omega
  have da' : ∑ i : Fin (p+1), ((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove) =
      -(((-1 : ℤ) ^ (p+1)) • pull F V a t F0) := by
    have h := da
    rw [Fin.sum_univ_castSucc, hlast] at h
    simp only [Fin.coe_castSucc, Fin.val_last] at h
    exact eq_neg_of_add_eq_zero_left h
  have db' : ∑ j : Fin (q+1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
      pull G V b t (B'' ∘ j.succ.succAbove) = -(pull G V b t B') := by
    have h := db
    rw [Fin.sum_univ_succ, hzero] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [← Fin.sum_congr' _ hn, Fin.sum_univ_add]
  have s1 : ∀ i : Fin (p+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace rfl)) =
      (pair (HA.cechPatch V t)).flip (pull G V b t B')
        (((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove)) := by
    intro i
    have hv : ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ) = i.val := rfl
    have e1 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F' ∘ i.castSucc.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F', hv, Fin.coe_castSucc]
    have e2 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B' := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B', hv]
      have := i.isLt
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, LinearMap.flip_apply]
  have s2 : ∀ j : Fin (q+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace rfl)) =
      ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0)
        (((-1 : ℤ) ^ ((j : ℕ) + 1)) • pull G V b t (B'' ∘ j.succ.succAbove)) := by
    intro j
    have hv : ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ) = p + 1 + j.val := rfl
    have e1 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F0 := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F0, hv]
      have := k.isLt
      split_ifs <;> omega
    have e2 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B'' ∘ j.succ.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B'', hv, Fin.val_succ]
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, smul_smul, ← pow_add]
    congr 2
    omega
  rw [Finset.sum_congr rfl (fun i _ => s1 i), Finset.sum_congr rfl (fun j _ => s2 j),
    ← map_sum, da', ← Finset.smul_sum, ← map_sum, db']
  simp only [map_neg, map_zsmul, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    pow_succ, mul_neg_one, neg_smul, neg_neg, smul_neg]
  exact add_neg_cancel _

theorem cupAlt_cocycle (ha : HA.cechD F V p a = 0) (hb : HA.cechD G V q b = 0) :
    HA.cechD H V m (cupAlt pair V hm a b) = 0 := by
  have halt := cechD_alt H V (cupAlt_mem pair V hm a b)
  funext t
  by_cases ht : Function.Injective t
  · have hs : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
    have h0 := cupD_strictMono pair V hm a b hpair ha hb _ hs
    have h1 := halt.2 (Tuple.sort t) t
    rw [h0, map_zero] at h1
    have h2 := congrArg (fun y => ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) • y) h1
    simp only [smul_zero, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul] at h2
    exact h2.symm
  · exact halt.1 t ht

theorem exists_isCupProduct {A : Opens X} (α : RelCechH F ⊥ p) (β : RelCechH G A q) :
    ∃ c : RelCechH H A m, IsCupProduct pair hm α β c := by
  obtain ⟨V₁, a₁, ha₁, rfl⟩ := exists_relClass α
  obtain ⟨V₂, b₁, hb₁, rfl⟩ := exists_relClass β
  let W := prodPair V₁.cover V₂
  let m₁ : PairCoverMap (ContinuousMap.id X) V₁ (PairCover.forget W) := prodPairFst V₁ V₂
  let m₂ : PairCoverMap (ContinuousMap.id X) V₂ W := prodPairSnd V₁.cover V₂
  letI : LinearOrder W.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  have ha := m₁.pull_cocycles (idCoeff F) p a₁ ha₁
  have hb := m₂.pull_cocycles (idCoeff G) q b₁ hb₁
  have hc : cupAlt pair W.cover hm (m₁.pull (idCoeff F) p a₁) (m₂.pull (idCoeff G) q b₁) ∈
      relCocycles H W m :=
    ⟨⟨cupAlt_mem pair W.cover hm _ _, cupAlt_cocycle pair W.cover hm _ _ hpair ha.1.2 hb.1.2⟩,
      cupAlt_vanishing pair W.cover hm _ _ W.sub hb.2⟩
  refine ⟨relClass H A m W _ hc, W, inferInstance, _, ha, _, hb, _, hc,
    (relClass_pull m₁ a₁ ha₁).symm, (relClass_pull m₂ b₁ hb₁).symm, rfl, fun t ht => ?_⟩
  exact cupAlt_strictMono pair W.cover hm _ _ t ht

end Cup

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

end

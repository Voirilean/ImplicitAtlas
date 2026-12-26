import ImplicitAtlas.Specs.Full.EL.CylindricalRealization

/-!
# Banach realizations of seminormed spaces of representatives

A linear space of representatives `carrier ⊆ T` with a seminorm which is sequentially complete is
realized by the separation quotient of the carrier.  A map of representatives which is linear up to
elements of norm zero and bounded descends to a bounded linear map of the realizations.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

open ImplicitAtlas.Full.EL Filter
open scoped Topology

/-- A sequentially complete seminormed linear space of representatives inside `T`. -/
structure SemiData (T : Type) [AddCommGroup T] [Module ℝ T] where
  carrier : Set T
  nrm : T → ℝ
  zero_mem : (0 : T) ∈ carrier
  add_mem : ∀ s t, s ∈ carrier → t ∈ carrier → s + t ∈ carrier
  smul_mem : ∀ (c : ℝ) t, t ∈ carrier → c • t ∈ carrier
  nrm_zero : nrm 0 = 0
  nrm_add : ∀ s t, s ∈ carrier → t ∈ carrier → nrm (s + t) ≤ nrm s + nrm t
  nrm_smul : ∀ (c : ℝ) t, t ∈ carrier → nrm (c • t) = |c| * nrm t
  complete : ∀ u : ℕ → T, (∀ n, u n ∈ carrier) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → nrm (u m - u n) < ε) →
    ∃ s ∈ carrier, Tendsto (fun n => nrm (u n - s)) atTop (𝓝 0)

namespace SemiData

variable {T : Type} [AddCommGroup T] [Module ℝ T] (P : SemiData T)

/-- The carrier as a submodule. -/
def sub : Submodule ℝ T where
  carrier := P.carrier
  add_mem' := fun ha hb => P.add_mem _ _ ha hb
  zero_mem' := P.zero_mem
  smul_mem' := fun c _ h => P.smul_mem c _ h

/-- The carrier, to be equipped with the topology of the seminorm only. -/
def Rep : Type := P.sub

instance : AddCommGroup P.Rep := inferInstanceAs (AddCommGroup P.sub)

instance : Module ℝ P.Rep := inferInstanceAs (Module ℝ P.sub)

/-- The representative of an element of the carrier. -/
def val (x : P.Rep) : T := Subtype.val (show P.sub from x)

/-- An element of the carrier as an element of `Rep`. -/
def toRep (t : T) (h : t ∈ P.carrier) : P.Rep := show P.sub from ⟨t, h⟩

theorem val_mem (x : P.Rep) : P.val x ∈ P.carrier := (show P.sub from x).2

def seminorm : AddGroupSeminorm P.Rep where
  toFun x := P.nrm (P.val x)
  map_zero' := P.nrm_zero
  add_le' x y := P.nrm_add _ _ (P.val_mem x) (P.val_mem y)
  neg' x := by
    have h := P.nrm_smul (-1) _ (P.val_mem x)
    rw [neg_one_smul, abs_neg, abs_one, one_mul] at h
    exact h

instance : SeminormedAddCommGroup P.Rep := P.seminorm.toSeminormedAddCommGroup

instance : NormedSpace ℝ P.Rep where
  norm_smul_le c x := by
    refine le_of_eq ?_
    rw [Real.norm_eq_abs]
    exact P.nrm_smul c _ (P.val_mem x)

instance : CompleteSpace P.Rep := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨s, hs, hlim⟩ := P.complete (fun n => P.val (u n)) (fun n => P.val_mem _) (by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m n hm hn => by
      rw [show P.nrm (P.val (u m) - P.val (u n)) = dist (u m) (u n) from (dist_eq_norm (u m) (u n)).symm]
      exact hN m hm n hn⟩)
  exact ⟨P.toRep s hs, tendsto_iff_norm_sub_tendsto_zero.2 hlim⟩

/-- The Banach realization. -/
abbrev Space : Type := SeparationQuotient P.Rep

instance : CompleteSpace P.Space := SeparationQuotient.completeSpace_iff.2 inferInstance

/-- `x` is the class of `t`. -/
def rel (x : P.Space) (t : T) : Prop :=
  ∃ h : t ∈ P.carrier, SeparationQuotient.mk (P.toRep t h) = x

theorem isRealization : IsClassRealization P.Space P.rel P.carrier P.nrm where
  exists_rep x := by
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk x
    exact ⟨P.val y, P.val_mem y, rfl⟩
  rep_mem x t h := h.1
  norm_rep x t h := by
    obtain ⟨ht, rfl⟩ := h
    rw [SeparationQuotient.norm_mk]
    rfl
  rel_add x y s t hs ht := by
    obtain ⟨hs, rfl⟩ := hs
    obtain ⟨ht, rfl⟩ := ht
    exact ⟨P.add_mem s t hs ht, SeparationQuotient.mk_add (P.toRep s hs) (P.toRep t ht)⟩
  rel_smul c x t ht := by
    obtain ⟨ht, rfl⟩ := ht
    exact ⟨P.smul_mem c t ht, SeparationQuotient.mk_smul c (P.toRep t ht)⟩
  surj t ht := ⟨_, ht, rfl⟩
  unique x y t hx hy := by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    rfl

theorem mk_eq_mk_iff (x y : P.Rep) :
    SeparationQuotient.mk x = SeparationQuotient.mk y ↔ P.nrm (P.val x - P.val y) = 0 := by
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
  rfl

end SemiData

/-- A map of representatives which is linear up to norm zero and bounded descends to the
realizations, and realizes itself up to norm zero. -/
theorem exists_op {S T : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]
    (P : SemiData S) (Q : SemiData T) (img : S → T)
    (img_mem : ∀ s ∈ P.carrier, img s ∈ Q.carrier)
    (img_add : ∀ s t, s ∈ P.carrier → t ∈ P.carrier → Q.nrm (img (s + t) - (img s + img t)) = 0)
    (img_smul : ∀ (c : ℝ) s, s ∈ P.carrier → Q.nrm (img (c • s) - c • img s) = 0)
    (C : ℝ) (bound : ∀ s ∈ P.carrier, Q.nrm (img s) ≤ C * P.nrm s) :
    ∃ op : P.Space →L[ℝ] Q.Space, ∀ x s η, P.rel x s → Q.rel (op x) η →
      s ∈ P.carrier ∧ η ∈ Q.carrier ∧ Q.nrm (η - img s) = 0 := by
  let F : P.Rep → Q.Space := fun x =>
    SeparationQuotient.mk (Q.toRep (img (P.val x)) (img_mem _ (P.val_mem x)))
  have Fadd : ∀ x y : P.Rep, F (x + y) = F x + F y := fun x y => by
    refine ((Q.mk_eq_mk_iff _ _).2 ?_).trans (SeparationQuotient.mk_add _ _)
    exact img_add _ _ (P.val_mem x) (P.val_mem y)
  have Fsmul : ∀ (c : ℝ) (x : P.Rep), F (c • x) = c • F x := fun c x => by
    refine ((Q.mk_eq_mk_iff _ _).2 ?_).trans (SeparationQuotient.mk_smul _ _)
    exact img_smul c _ (P.val_mem x)
  let L : P.Rep →ₗ[ℝ] Q.Space :=
    { toFun := F
      map_add' := Fadd
      map_smul' := Fsmul }
  have Lbound : ∀ x, ‖L x‖ ≤ C * ‖x‖ := fun x => by
    change ‖F x‖ ≤ C * ‖x‖
    rw [SeparationQuotient.norm_mk]
    exact bound _ (P.val_mem x)
  have Lnull : ∀ x y : P.Rep, SeparationQuotient.mk x = SeparationQuotient.mk y → L x = L y := by
    intro x y h
    have h0 : ‖x - y‖ = 0 := by
      rw [← dist_eq_norm, ← Metric.inseparable_iff]
      exact SeparationQuotient.mk_eq_mk.1 h
    have h1 := Lbound (x - y)
    rw [h0, mul_zero, map_sub, norm_le_zero_iff, sub_eq_zero] at h1
    exact h1
  let σ : P.Space → P.Rep := Function.surjInv SeparationQuotient.surjective_mk
  have hσ : ∀ z, SeparationQuotient.mk (σ z) = z :=
    Function.surjInv_eq SeparationQuotient.surjective_mk
  let M : P.Space →ₗ[ℝ] Q.Space :=
    { toFun := fun z => L (σ z)
      map_add' := fun z w => by
        rw [← map_add]
        refine Lnull _ _ ?_
        rw [hσ, SeparationQuotient.mk_add, hσ, hσ]
      map_smul' := fun c z => by
        rw [RingHom.id_apply, ← map_smul]
        refine Lnull _ _ ?_
        rw [hσ, SeparationQuotient.mk_smul, hσ] }
  refine ⟨M.mkContinuous C fun z => ?_, fun x s η hx hη => ?_⟩
  · refine (Lbound (σ z)).trans_eq ?_
    rw [← SeparationQuotient.norm_mk, hσ]
  · obtain ⟨hs, rfl⟩ := hx
    obtain ⟨hη, he⟩ := hη
    have e : L (σ (SeparationQuotient.mk (P.toRep s hs))) = L (P.toRep s hs) :=
      Lnull _ _ (hσ _)
    refine ⟨hs, hη, ?_⟩
    have he' : SeparationQuotient.mk (Q.toRep η hη) =
        SeparationQuotient.mk (Q.toRep (img s) (img_mem s hs)) := he.trans e
    exact (Q.mk_eq_mk_iff _ _).1 he'

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
end

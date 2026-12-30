import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsFace
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Obs

noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000

variable {T T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
  (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)
  (s : D.X.Strata A₁) (t : D.X.Strata B) (u : D.X.Strata C)

theorem slotA (x : CornerSlot A₁) : (x.ofLeft d₁).ofLeft d₂ = x.ofLeft d₄ := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofLeft_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofLeft_m] at this
      omega
    have hk' : l.val < (x.ofLeft d₁).pos.m + 1 := by
      have := l.isLt
      simp only [ofLeft_m] at this ⊢
      exact this
    rw [ofLeft_emb d₄ x k ⟨_, hk⟩ rfl, ofLeft_emb d₂ (x.ofLeft d₁) l ⟨_, hk'⟩ rfl,
      ofLeft_emb d₁ x ⟨_, hk'⟩ ⟨_, hk⟩ hkl.symm]
  · simp only [ofLeft_p]
  · simp only [ofLeft_q]

theorem slotB (x : CornerSlot B) : (x.ofRight d₁).ofLeft d₂ = (x.ofLeft d₃).ofRight d₄ := by
  have k14 : d₁.k.val = d₄.k.val :=
    (prodDatum_left_n d₁).symm.trans (prodDatum_left_n d₄)
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofLeft_m, ofRight_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofLeft_m, ofRight_m] at this
      omega
    have hk' : k.val < (x.ofLeft d₃).pos.m + 1 := by simpa only [ofLeft_m] using hk
    have hl' : l.val < (x.ofRight d₁).pos.m + 1 := by
      have := l.isLt
      simp only [ofLeft_m, ofRight_m] at this ⊢
      exact this
    rw [ofRight_emb d₄ (x.ofLeft d₃) k ⟨_, hk'⟩ rfl, ofLeft_emb d₃ x ⟨_, hk'⟩ ⟨_, hk⟩ rfl,
      ofLeft_emb d₂ (x.ofRight d₁) l ⟨_, hl'⟩ rfl,
      ofRight_emb d₁ x ⟨_, hl'⟩ ⟨_, hk⟩ hkl.symm, k14]
  · simp only [ofLeft_p, ofRight_p]
  · simp only [ofLeft_q, ofRight_q]

include d₁ in
theorem slotC (x : CornerSlot C) : x.ofRight d₂ = (x.ofRight d₃).ofRight d₄ := by
  have k14 : d₁.k.val = d₄.k.val :=
    (prodDatum_left_n d₁).symm.trans (prodDatum_left_n d₄)
  have k2 : d₂.k.val = d₄.k.val + d₃.k.val := by
    have h1 : B.n = T₁.n - d₁.k.val := prodDatum_right_n d₁
    have h2 : B.n = d₃.k.val := prodDatum_left_n d₃
    have h3 : T₁.n = d₂.k.val := prodDatum_left_n d₂
    have h4 := d₁.k.isLt
    omega
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofRight_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofRight_m] at this
      omega
    have hk' : k.val < (x.ofRight d₃).pos.m + 1 := by simpa only [ofRight_m] using hk
    rw [ofRight_emb d₄ (x.ofRight d₃) k ⟨_, hk'⟩ rfl, ofRight_emb d₃ x ⟨_, hk'⟩ ⟨_, hk⟩ rfl,
      ofRight_emb d₂ x l ⟨_, hk⟩ hkl.symm, k2]
    omega
  · simp only [ofRight_p]
  · simp only [ofRight_q]



omit [∀ t, Finite (A.index t)] in
theorem idxA (x : cornerIndex D A.index A₁ s) :
    HEq (prodIdx A.index d₂ (prodStratum D.X d₁ s t) u (Sum.inl (prodIdx A.index d₁ s t (Sum.inl x))))
      (prodIdx A.index d₄ s (prodStratum D.X d₃ t u) (Sum.inl x)) := by
  refine cornerIndex_heq (A := A) (prodStratum_assoc D.X d₁ d₂ d₃ d₄ s t u)
    (slotA d₁ d₂ d₄ x.1.1) ?_
  simp only [prodIdx, Sum.elim_inl, Sum.elim_inr]
  exact ((cast_heq _ _).trans (cast_heq _ _)).trans (cast_heq _ _).symm

omit [∀ t, Finite (A.index t)] in
theorem idxB (x : cornerIndex D A.index B t) :
    HEq (prodIdx A.index d₂ (prodStratum D.X d₁ s t) u (Sum.inl (prodIdx A.index d₁ s t (Sum.inr x))))
      (prodIdx A.index d₄ s (prodStratum D.X d₃ t u) (Sum.inr (prodIdx A.index d₃ t u (Sum.inl x)))) := by
  refine cornerIndex_heq (A := A) (prodStratum_assoc D.X d₁ d₂ d₃ d₄ s t u)
    (slotB d₁ d₂ d₃ d₄ x.1.1) ?_
  simp only [prodIdx, Sum.elim_inl, Sum.elim_inr]
  exact ((cast_heq _ _).trans (cast_heq _ _)).trans ((cast_heq _ _).trans (cast_heq _ _)).symm

omit [∀ t, Finite (A.index t)] in
theorem idxC (x : cornerIndex D A.index C u) :
    HEq (prodIdx A.index d₂ (prodStratum D.X d₁ s t) u (Sum.inr x))
      (prodIdx A.index d₄ s (prodStratum D.X d₃ t u) (Sum.inr (prodIdx A.index d₃ t u (Sum.inr x)))) := by
  refine cornerIndex_heq (A := A) (prodStratum_assoc D.X d₁ d₂ d₃ d₄ s t u)
    (slotC d₁ d₂ d₃ d₄ x.1.1) ?_
  simp only [prodIdx, Sum.elim_inl, Sum.elim_inr]
  exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end

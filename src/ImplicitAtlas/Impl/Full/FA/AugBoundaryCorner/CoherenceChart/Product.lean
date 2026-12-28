import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.Germ
import ImplicitAtlas.Specs.Full.FA.AugCornerChart
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Restrict

/-!
The product atlas: coordinate identifications of obstruction spaces, the homeomorphism of the
regular loci, and the normal local models of the product atlas obtained from a normal model of
one factor (Pardon, arXiv:1309.2370v6, Definitions 6.3.1 and 7.2.4).  Also the normal cycle.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

/-! ## Reindexing obstruction spaces -/

theorem exists_labelEquiv {κ κ' : Type} (L : GA.Labels.{0, 0} κ) (L' : GA.Labels.{0, 0} κ')
    (a : κ) (b : κ') (h : FA.labelAt L' b = FA.labelAt L a) :
    ∃ (g : L.Γ a ≃* L'.Γ b) (v : L.E a ≃L[ℝ] L'.E b),
      (∀ c, HEq (g c) c) ∧ (∀ w, HEq (v w) w) ∧ ∀ c w, L'.ρ b (g c) (v w) = v (L.ρ a c w) :=
  ImplicitAtlas.Full.FA.AugmentedFlow.indexLabel_iso h.symm

/-- Reindexing of an obstruction space along an injective relabelling. -/
theorem exists_reindex {κ κ' : Type} [DecidableEq κ'] (L : GA.Labels.{0, 0} κ)
    (L' : GA.Labels.{0, 0} κ') (g : κ → κ') (hg : Function.Injective g) (S : Finset κ)
    (T : Finset κ') (hT : T = S.image g) (hl : ∀ a ∈ S, FA.labelAt L' (g a) = FA.labelAt L a) :
    ∃ Ψ : GA.E L S ≃ₜ GA.E L' T, (∀ (x : GA.E L S) (a : ↥S) (hm : g a.1 ∈ T),
      HEq (Ψ x ⟨g a.1, hm⟩) (x a)) ∧ Ψ 0 = 0 := by
  subst hT
  obtain ⟨e, he⟩ : ∃ e : ↥S ≃ ↥(S.image g), ∀ a, (e a).1 = g a.1 := by
    refine ⟨Equiv.ofBijective (fun a : ↥S => (⟨g a.1, Finset.mem_image_of_mem g a.2⟩ :
      ↥(S.image g))) ⟨fun a b h => Subtype.ext (hg (congrArg Subtype.val h)), ?_⟩, fun _ => rfl⟩
    rintro ⟨k, hk⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨⟨a, ha⟩, rfl⟩
  have hc : ∀ a : ↥S, ∃ c : L.E a.1 ≃L[ℝ] L'.E (e a).1, ∀ x, HEq (c x) x := by
    intro a
    obtain ⟨-, v, -, hv, -⟩ := exists_labelEquiv L L' a.1 (e a).1 (by rw [he]; exact hl a.1 a.2)
    exact ⟨v, hv⟩
  choose c hc using hc
  refine ⟨(Homeomorph.piCongrRight fun a => (c a).toHomeomorph).trans
    (Homeomorph.piCongrLeft (Y := fun k : ↥(S.image g) => L'.E k.1) e), fun x a hm => ?_, ?_⟩
  swap
  · funext k
    obtain ⟨a, rfl⟩ := e.surjective k
    have h1 : (Homeomorph.piCongrLeft (Y := fun k : ↥(S.image g) => L'.E k.1) e)
        (fun a => c a ((0 : GA.E L S) a)) (e a) = c a ((0 : GA.E L S) a) :=
      Equiv.piCongrLeft_apply_apply (fun k : ↥(S.image g) => L'.E k.1) e
        (fun a => c a ((0 : GA.E L S) a)) a
    exact h1.trans (map_zero (c a))
  have hk : (⟨g a.1, hm⟩ : ↥(S.image g)) = e a := Subtype.ext (he a).symm
  rw [hk]
  have h1 : (Homeomorph.piCongrLeft (Y := fun k : ↥(S.image g) => L'.E k.1) e)
      (fun a => c a (x a)) (e a) = c a (x a) :=
    Equiv.piCongrLeft_apply_apply (fun k : ↥(S.image g) => L'.E k.1) e (fun a => c a (x a)) a
  exact (heq_of_eq h1).trans (hc a (x a))

/-! ## The product atlas -/

section Ctx

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}

variable (A₁ A₂ A₃) in
/-- The data of an identification of the product of `A₁` and `A₂` with a subatlas of `A₃`. -/
structure ProdCtx where
  f : ι₁ ⊕ ι₂ → ι₃
  h : ∀ (I : Finset ι₁) (J : Finset ι₂),
    A₁.charts.space I × A₂.charts.space J ≃ₜ A₃.charts.space ((I.disjSum J).image f)
  r : X₁ × X₂ → X₃ → Prop
  restr : FA.IsRestrictionOfProd A₁.toPre A₂.toPre A₃.toPre f r h
  dim : d₃ = d₁ + d₂

variable (P : ProdCtx A₁ A₂ A₃)

/-- The index set of the product chart. -/
abbrev ProdCtx.K (I : Finset ι₁) (J : Finset ι₂) : Finset ι₃ := (I.disjSum J).image P.f

theorem ProdCtx.finj : Function.Injective P.f := P.restr.1

theorem ProdCtx.lab1 (a : ι₁) : FA.labelAt A₃.lab (P.f (.inl a)) = FA.labelAt A₁.lab a :=
  P.restr.2.1 a

theorem ProdCtx.lab2 (b : ι₂) : FA.labelAt A₃.lab (P.f (.inr b)) = FA.labelAt A₂.lab b :=
  P.restr.2.2.1 b

theorem ProdCtx.act_eq (I : Finset ι₁) (J : Finset ι₂) (g₁ : GA.Gamma A₁.lab I)
    (g₂ : GA.Gamma A₂.lab J) (g' : GA.Gamma A₃.lab (P.K I J))
    (h₁ : ∀ a : ↥I, HEq (g' ⟨P.f (Sum.inl a.1),
      Finset.mem_image_of_mem P.f (Finset.inl_mem_disjSum.mpr a.2)⟩) (g₁ a))
    (h₂ : ∀ b : ↥J, HEq (g' ⟨P.f (Sum.inr b.1),
      Finset.mem_image_of_mem P.f (Finset.inr_mem_disjSum.mpr b.2)⟩) (g₂ b))
    (y₁ : A₁.charts.space I) (y₂ : A₂.charts.space J) :
    P.h I J (A₁.charts.act I g₁ y₁, A₂.charts.act J g₂ y₂) =
      A₃.charts.act (P.K I J) g' (P.h I J (y₁, y₂)) :=
  P.restr.2.2.2.1 I J g₁ g₂ g' h₁ h₂ y₁ y₂

theorem ProdCtx.coord1 (I : Finset ι₁) (J : Finset ι₂) (a : ↥I)
    (y : A₁.charts.space I × A₂.charts.space J)
    (hm : P.f (Sum.inl a.1) ∈ P.K I J) :
    HEq (A₃.charts.coord (P.K I J) ⟨P.f (Sum.inl a.1), hm⟩ (P.h I J y))
      (A₁.charts.coord I a y.1) :=
  P.restr.2.2.2.2.1 I J a y

theorem ProdCtx.coord2 (I : Finset ι₁) (J : Finset ι₂) (b : ↥J)
    (y : A₁.charts.space I × A₂.charts.space J)
    (hm : P.f (Sum.inr b.1) ∈ P.K I J) :
    HEq (A₃.charts.coord (P.K I J) ⟨P.f (Sum.inr b.1), hm⟩ (P.h I J y))
      (A₂.charts.coord J b y.2) :=
  P.restr.2.2.2.2.2.1 I J b y

theorem ProdCtx.reg_iff (I : Finset ι₁) (J : Finset ι₂)
    (y : A₁.charts.space I × A₂.charts.space J) :
    (y.1 ∈ A₁.charts.reg I ∧ y.2 ∈ A₂.charts.reg J) ↔ P.h I J y ∈ A₃.charts.reg (P.K I J) :=
  P.restr.2.2.2.2.2.2.2.1 I J y

theorem ProdCtx.bd_iff (I : Finset ι₁) (J : Finset ι₂)
    (y : A₁.charts.space I × A₂.charts.space J) :
    (y.1 ∈ A₁.charts.bd I ∨ y.2 ∈ A₂.charts.bd J) ↔ P.h I J y ∈ A₃.charts.bd (P.K I J) :=
  P.restr.2.2.2.2.2.2.2.2.1 I J y

theorem ProdCtx.foot_iff (I I' : Finset ι₁) (J J' : Finset ι₂)
    (y : A₁.charts.space I' × A₂.charts.space J') (x : A₁.charts.space I × A₂.charts.space J) :
    (GA.Foot A₁.transitions I I' y.1 x.1 ∧ GA.Foot A₂.transitions J J' y.2 x.2) ↔
      GA.Foot A₃.transitions (P.K I J) (P.K I' J') (P.h I' J' y) (P.h I J x) :=
  P.restr.2.2.2.2.2.2.2.2.2.1 I I' J J' y x

theorem ProdCtx.K_mono {I I' : Finset ι₁} {J J' : Finset ι₂} (hI : I ⊆ I') (hJ : J ⊆ J') :
    P.K I J ⊆ P.K I' J' :=
  Finset.image_subset_image (Finset.disjSum_mono hI hJ)

theorem ProdCtx.mem_inl {I : Finset ι₁} {J : Finset ι₂} {a : ι₁} (ha : a ∈ I) :
    P.f (.inl a) ∈ P.K I J :=
  Finset.mem_image_of_mem P.f (Finset.inl_mem_disjSum.mpr ha)

theorem ProdCtx.mem_inr {I : Finset ι₁} {J : Finset ι₂} {b : ι₂} (hb : b ∈ J) :
    P.f (.inr b) ∈ P.K I J :=
  Finset.mem_image_of_mem P.f (Finset.inr_mem_disjSum.mpr hb)

theorem ProdCtx.mem_K {I : Finset ι₁} {J : Finset ι₂} {k : ι₃} (hk : k ∈ P.K I J) :
    (∃ a ∈ I, P.f (.inl a) = k) ∨ (∃ b ∈ J, P.f (.inr b) = k) := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
  cases s with
  | inl a => exact Or.inl ⟨a, Finset.inl_mem_disjSum.mp hs, rfl⟩
  | inr b => exact Or.inr ⟨b, Finset.inr_mem_disjSum.mp hs, rfl⟩

theorem ProdCtx.mem_inl_iff {I : Finset ι₁} {J : Finset ι₂} {a : ι₁} :
    P.f (.inl a) ∈ P.K I J ↔ a ∈ I := by
  refine ⟨fun h => ?_, P.mem_inl⟩
  rcases P.mem_K h with ⟨a', ha', e⟩ | ⟨b, _, e⟩
  · obtain rfl : a' = a := Sum.inl_injective (P.finj e)
    exact ha'
  · exact absurd (P.finj e) (by simp)

theorem ProdCtx.mem_inr_iff {I : Finset ι₁} {J : Finset ι₂} {b : ι₂} :
    P.f (.inr b) ∈ P.K I J ↔ b ∈ J := by
  refine ⟨fun h => ?_, P.mem_inr⟩
  rcases P.mem_K h with ⟨a, _, e⟩ | ⟨b', hb', e⟩
  · exact absurd (P.finj e) (by simp)
  · obtain rfl : b' = b := Sum.inr_injective (P.finj e)
    exact hb'

/-- Coordinatewise identification of `E_I × E_J` with `E_K`. -/
theorem ProdCtx.exists_obs (I : Finset ι₁) (J : Finset ι₂) :
    ∃ φ : (GA.E A₁.lab I × GA.E A₂.lab J) ≃ₜ GA.E A₃.lab (P.K I J), φ 0 = 0 ∧
      (∀ p (a : ↥I) (hm : P.f (.inl a.1) ∈ P.K I J), HEq (φ p ⟨P.f (.inl a.1), hm⟩) (p.1 a)) ∧
      (∀ p (b : ↥J) (hm : P.f (.inr b.1) ∈ P.K I J), HEq (φ p ⟨P.f (.inr b.1), hm⟩) (p.2 b)) := by
  classical
  obtain ⟨Kl, hKl⟩ : ∃ Kl : Finset ι₃, Kl = I.image (fun a => P.f (.inl a)) := ⟨_, rfl⟩
  have hsub : Kl ⊆ P.K I J := by
    intro k hk
    rw [hKl] at hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact P.mem_inl ha
  have hKr : P.K I J \ Kl = J.image (fun b => P.f (.inr b)) := by
    ext k
    rw [Finset.mem_sdiff, hKl]
    constructor
    · rintro ⟨hk, hn⟩
      rcases P.mem_K hk with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
      · exact absurd (Finset.mem_image.mpr ⟨a, ha, e⟩) hn
      · exact Finset.mem_image.mpr ⟨b, hb, e⟩
    · intro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      refine ⟨P.mem_inr hb, fun h' => ?_⟩
      obtain ⟨a, _, e⟩ := Finset.mem_image.mp h'
      exact absurd (P.finj e) (by simp)
  obtain ⟨Ψl, hl, hl0⟩ := exists_reindex A₁.lab A₃.lab (fun a => P.f (.inl a))
    (P.finj.comp Sum.inl_injective) I Kl hKl (fun a _ => P.lab1 a)
  obtain ⟨Ψr, hr, hr0⟩ := exists_reindex A₂.lab A₃.lab (fun b => P.f (.inr b))
    (P.finj.comp Sum.inr_injective) J (P.K I J \ Kl) hKr (fun b _ => P.lab2 b)
  refine ⟨(Ψl.prodCongr Ψr).trans (GA.NormalProduct.coordinates A₃.lab hsub).symm,
    ?_, fun p a hm => ?_, fun p b hm => ?_⟩
  · have e0 : (Ψl.prodCongr Ψr) 0 = 0 := Prod.ext hl0 hr0
    change (GA.NormalProduct.coordinates A₃.lab hsub).symm ((Ψl.prodCongr Ψr) 0) = 0
    rw [e0]
    funext k
    change dite _ _ _ = _
    split <;> rfl
  · have hk : P.f (.inl a.1) ∈ Kl := by
      rw [hKl]
      exact Finset.mem_image_of_mem _ a.2
    have e : ((Ψl.prodCongr Ψr).trans (GA.NormalProduct.coordinates A₃.lab hsub).symm) p
        ⟨P.f (.inl a.1), hm⟩ = Ψl p.1 ⟨P.f (.inl a.1), hk⟩ := dif_pos hk
    rw [e]
    exact hl p.1 a hk
  · have hk : P.f (.inr b.1) ∉ Kl := by
      rw [hKl, Finset.mem_image]
      rintro ⟨a, _, e⟩
      exact absurd (P.finj e) (by simp)
    have hk' : P.f (.inr b.1) ∈ P.K I J \ Kl := Finset.mem_sdiff.mpr ⟨hm, hk⟩
    have e : ((Ψl.prodCongr Ψr).trans (GA.NormalProduct.coordinates A₃.lab hsub).symm) p
        ⟨P.f (.inr b.1), hm⟩ = Ψr p.2 ⟨P.f (.inr b.1), hk'⟩ := dif_neg hk
    rw [e]
    exact hr p.2 b hk'

/-- Identification of the added obstruction coordinates, left factor. -/
theorem ProdCtx.exists_compl_left (I I' : Finset ι₁) (J : Finset ι₂) :
    ∃ ψ : GA.E A₁.lab (I' \ I) ≃ₜ GA.E A₃.lab (P.K I' J \ P.K I J),
      (∀ t (a : ↥(I' \ I)) (hm : P.f (.inl a.1) ∈ P.K I' J \ P.K I J),
        HEq (ψ t ⟨P.f (.inl a.1), hm⟩) (t a)) ∧ ψ 0 = 0 := by
  refine exists_reindex A₁.lab A₃.lab (fun a => P.f (.inl a))
    (P.finj.comp Sum.inl_injective) (I' \ I) _ ?_ (fun a _ => P.lab1 a)
  ext k
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hk, hn⟩
    rcases P.mem_K hk with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Finset.mem_image_of_mem (fun a => P.f (.inl a))
        (Finset.mem_sdiff.mpr ⟨ha, fun h => hn (P.mem_inl h)⟩)
    · exact absurd (P.mem_inr hb) hn
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_sdiff] at ha
    exact ⟨P.mem_inl ha.1, fun h => ha.2 (P.mem_inl_iff.mp h)⟩

/-- Identification of the added obstruction coordinates, right factor. -/
theorem ProdCtx.exists_compl_right (I : Finset ι₁) (J J' : Finset ι₂) :
    ∃ ψ : GA.E A₂.lab (J' \ J) ≃ₜ GA.E A₃.lab (P.K I J' \ P.K I J),
      (∀ t (b : ↥(J' \ J)) (hm : P.f (.inr b.1) ∈ P.K I J' \ P.K I J),
        HEq (ψ t ⟨P.f (.inr b.1), hm⟩) (t b)) ∧ ψ 0 = 0 := by
  refine exists_reindex A₂.lab A₃.lab (fun b => P.f (.inr b))
    (P.finj.comp Sum.inr_injective) (J' \ J) _ ?_ (fun b _ => P.lab2 b)
  ext k
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hk, hn⟩
    rcases P.mem_K hk with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact absurd (P.mem_inl ha) hn
    · exact Finset.mem_image_of_mem (fun b => P.f (.inr b))
        (Finset.mem_sdiff.mpr ⟨hb, fun h => hn (P.mem_inr h)⟩)
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_sdiff] at hb
    exact ⟨P.mem_inr hb.1, fun h => hb.2 (P.mem_inr_iff.mp h)⟩

/-- The regular loci of the product chart. -/
def ProdCtx.reg (I : Finset ι₁) (J : Finset ι₂) :
    A₁.Regular I × A₂.Regular J ≃ₜ A₃.Regular (P.K I J) where
  toFun p := ⟨P.h I J (p.1.1, p.2.1), (P.reg_iff I J _).mp ⟨p.1.2, p.2.2⟩⟩
  invFun z :=
    have hz := (P.reg_iff I J ((P.h I J).symm z.1)).mpr (by
      rw [(P.h I J).apply_symm_apply]
      exact z.2)
    (⟨((P.h I J).symm z.1).1, hz.1⟩, ⟨((P.h I J).symm z.1).2, hz.2⟩)
  left_inv p := by
    have e : (P.h I J).symm (P.h I J (p.1.1, p.2.1)) = (p.1.1, p.2.1) :=
      (P.h I J).symm_apply_apply _
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  right_inv z := Subtype.ext ((P.h I J).apply_symm_apply z.1)
  continuous_toFun := Continuous.subtype_mk ((P.h I J).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prod_mk
      (continuous_subtype_val.comp continuous_snd))) _
  continuous_invFun := by
    have c : Continuous fun z : A₃.Regular (P.K I J) => (P.h I J).symm z.1 :=
      (P.h I J).symm.continuous.comp continuous_subtype_val
    exact (Continuous.subtype_mk (continuous_fst.comp c) _).prod_mk
      (Continuous.subtype_mk (continuous_snd.comp c) _)

theorem ProdCtx.reg_val (I : Finset ι₁) (J : Finset ι₂) (p : A₁.Regular I × A₂.Regular J) :
    (P.reg I J p).val = P.h I J (p.1.val, p.2.val) := rfl

theorem ProdCtx.reg_bd (I : Finset ι₁) (J : Finset ι₂) (p : A₁.Regular I × A₂.Regular J) :
    (P.reg I J p).val ∈ A₃.charts.bd (P.K I J) ↔
      p.1.val ∈ A₁.charts.bd I ∨ p.2.val ∈ A₂.charts.bd J :=
  (P.bd_iff I J (p.1.val, p.2.val)).symm

/-- The dimension of the product chart. -/
theorem ProdCtx.regDim_eq (I : Finset ι₁) (J : Finset ι₂) (y : A₁.Regular I)
    (y' : A₂.Regular J) :
    GA.regDim A₃ (P.K I J) = GA.regDim A₁ I + GA.regDim A₂ J := by
  have h1 := (A₁.regular_dimension I y.val y.property).1
  have h2 := (A₂.regular_dimension J y'.val y'.property).1
  have e : GA.dimE A₃.lab (P.K I J) = GA.dimE A₁.lab I + GA.dimE A₂.lab J := by
    obtain ⟨φ, -, -, -⟩ := P.exists_obs I J
    have hdim : ∀ (a : ι₃) (b : ι₁), FA.labelAt A₃.lab a = FA.labelAt A₁.lab b →
        A₃.lab.dim a = A₁.lab.dim b := by
      intro a b h
      obtain ⟨-, c, -⟩ := exists_labelEquiv A₁.lab A₃.lab b a h
      exact (LinearEquiv.finrank_eq c.toLinearEquiv).symm
    have hdim2 : ∀ (a : ι₃) (b : ι₂), FA.labelAt A₃.lab a = FA.labelAt A₂.lab b →
        A₃.lab.dim a = A₂.lab.dim b := by
      intro a b h
      obtain ⟨-, c, -⟩ := exists_labelEquiv A₂.lab A₃.lab b a h
      exact (LinearEquiv.finrank_eq c.toLinearEquiv).symm
    unfold GA.dimE
    rw [Finset.sum_image (fun x _ y _ h => P.finj h), Finset.sum_disj_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => hdim _ _ (P.lab1 a))
      (Finset.sum_congr rfl fun b _ => hdim2 _ _ (P.lab2 b))
  unfold GA.regDim
  have := P.dim
  omega

/-! ## Normal models of the product atlas -/

/-- Exchange of the last two factors. -/
def swapLast (U V W : Type) [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W] :
    (U × V) × W ≃ₜ (U × W) × V where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact ((continuous_fst.comp continuous_fst).prod_mk continuous_snd).prod_mk
      (continuous_snd.comp continuous_fst)
  continuous_invFun := by
    exact ((continuous_fst.comp continuous_fst).prod_mk continuous_snd).prod_mk
      (continuous_snd.comp continuous_fst)

/-- The normal model of the product chart obtained from a normal model of the left factor. -/
theorem ProdCtx.exists_model_left {I I' : Finset ι₁} {J : Finset ι₂} (hI : I ⊆ I')
    (y : A₁.Regular I) (z : A₁.Regular I') (y' : A₂.Regular J)
    (pf : GA.Foot A₁.transitions I I' z.val y.val) (c : GA.NormalModel A₁ I I' y z)
    (ψ : GA.E A₁.lab (I' \ I) ≃ₜ GA.E A₃.lab (P.K I' J \ P.K I J))
    (hψ : ∀ t (a : ↥(I' \ I)) (hm : P.f (.inl a.1) ∈ P.K I' J \ P.K I J),
      HEq (ψ t ⟨P.f (.inl a.1), hm⟩) (t a)) (hψ0 : ψ 0 = 0) :
    GA.Foot A₃.transitions (P.K I J) (P.K I' J) (P.reg I' J (z, y')).val
        (P.reg I J (y, y')).val ∧
      ∃ c₃ : GA.NormalModel A₃ (P.K I J) (P.K I' J) (P.reg I J (y, y')) (P.reg I' J (z, y')),
        (∀ w : A₁.Regular I' × A₂.Regular J,
          P.reg I' J w ∈ c₃.chart.source ↔ w.1 ∈ c.chart.source) ∧
        ∀ w : A₁.Regular I' × A₂.Regular J,
          c₃.chart (P.reg I' J w) =
            (P.reg I J ((c.chart w.1).1, w.2), ψ (c.chart w.1).2) := by
  have pJ : GA.Foot A₂.transitions J J y'.val y'.val := (A₂.compatible.1 J y'.val y'.val).2 rfl
  have hfoot : GA.Foot A₃.transitions (P.K I J) (P.K I' J) (P.reg I' J (z, y')).val
      (P.reg I J (y, y')).val :=
    (P.foot_iff I I' J J (z.val, y'.val) (y.val, y'.val)).mp ⟨pf, pJ⟩
  refine ⟨hfoot, ?_⟩
  have hK : P.K I J ⊆ P.K I' J := P.K_mono hI (Finset.Subset.refl J)
  have hproj := (A₃.lifts (P.K I J) (P.K I' J) hK _ _ hfoot (P.reg I J (y, y')).property).2.1
  obtain ⟨M, hM⟩ : ∃ M : (A₁.Regular I × GA.E A₁.lab (I' \ I)) × A₂.Regular J ≃ₜ
      A₃.Regular (P.K I J) × GA.E A₃.lab (P.K I' J \ P.K I J),
      ∀ x, M x = (P.reg I J (x.1.1, x.2), ψ x.1.2) :=
    ⟨(swapLast _ _ _).trans ((P.reg I J).prodCongr ψ), fun _ => rfl⟩
  obtain ⟨e, hes, het⟩ : ∃ e : PartialHomeomorph (A₃.Regular (P.K I' J))
      (A₃.Regular (P.K I J) × GA.E A₃.lab (P.K I' J \ P.K I J)),
      (∀ w : A₁.Regular I' × A₂.Regular J, P.reg I' J w ∈ e.source ↔ w.1 ∈ c.chart.source) ∧
      (∀ w : A₁.Regular I' × A₂.Regular J,
        e (P.reg I' J w) = M (c.chart w.1, w.2)) := by
    refine ⟨(P.reg I' J).symm.toPartialHomeomorph.trans
      ((c.chart.prod (PartialHomeomorph.refl (A₂.Regular J))).trans M.toPartialHomeomorph),
      fun w => ?_, fun w => ?_⟩
    · have h1 : (P.reg I' J).symm (P.reg I' J w) = w := (P.reg I' J).symm_apply_apply w
      simp only [PartialHomeomorph.trans_source, Homeomorph.toPartialHomeomorph_source,
        Homeomorph.toPartialHomeomorph_apply, PartialHomeomorph.prod_source,
        PartialHomeomorph.refl_source, Set.univ_inter, Set.preimage_univ, Set.inter_univ,
        Set.mem_preimage, h1, Set.mem_prod, Set.mem_univ, and_true]
    · have h1 : (P.reg I' J).symm (P.reg I' J w) = w := (P.reg I' J).symm_apply_apply w
      change M ((c.chart.prod (PartialHomeomorph.refl (A₂.Regular J)))
        ((P.reg I' J).symm (P.reg I' J w))) = _
      rw [h1]
      rfl
  have hchart : ∀ w : A₁.Regular I' × A₂.Regular J,
      e (P.reg I' J w) = (P.reg I J ((c.chart w.1).1, w.2), ψ (c.chart w.1).2) := by
    intro w
    rw [het, hM]
  have hsurj : ∀ w : A₃.Regular (P.K I' J), ∃ p, P.reg I' J p = w := fun w =>
    ⟨(P.reg I' J).symm w, (P.reg I' J).apply_symm_apply w⟩
  have hadded : ∀ w : A₁.Regular I' × A₂.Regular J,
      ψ (GA.added A₁.charts I I' w.1.val) =
        GA.added A₃.charts (P.K I J) (P.K I' J) (P.reg I' J w).val := by
    intro w
    funext ⟨k, hk⟩
    have hk' := Finset.mem_sdiff.mp hk
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ I' \ I, P.f (.inl a) = k := by
      rcases P.mem_K hk'.1 with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact ⟨a, Finset.mem_sdiff.mpr ⟨ha, fun h => hk'.2 (P.mem_inl h)⟩, rfl⟩
      · exact absurd (P.mem_inr hb) hk'.2
    apply eq_of_heq
    refine (hψ _ ⟨a, ha⟩ hk).trans ?_
    exact (P.coord1 I' J ⟨a, (Finset.mem_sdiff.mp ha).1⟩ (w.1.val, w.2.val) hk'.1).symm
  have hatS : P.reg I' J (z, y') ∈ e.source := (hes (z, y')).mpr c.atSource
  have hatP : e (P.reg I' J (z, y')) = (P.reg I J (y, y'), 0) := by
    rw [hchart]
    change (P.reg I J ((c.chart z).1, y'), ψ (c.chart z).2) = _
    rw [c.atPoint]
    change (P.reg I J (y, y'), ψ 0) = _
    rw [hψ0]
  refine ⟨⟨hproj, e, hatS, hatP, ?_, ?_, ?_⟩, hes, hchart⟩
  · intro w hw
    obtain ⟨p, rfl⟩ := hsurj w
    have hp : p.1 ∈ c.chart.source := (hes p).mp hw
    rw [hchart]
    change ψ (c.chart p.1).2 = _
    rw [c.normal p.1 hp]
    exact hadded p
  · intro w hw hz
    obtain ⟨p, rfl⟩ := hsurj w
    have hp : p.1 ∈ c.chart.source := (hes p).mp hw
    have hz0 : GA.added A₃.charts (P.K I J) (P.K I' J) (P.reg I' J p).val = 0 := by
      funext ⟨k, hk⟩
      exact hz ⟨k, (Finset.mem_sdiff.mp hk).1⟩ (Finset.mem_sdiff.mp hk).2
    have h1 : GA.added A₁.charts I I' p.1.val = 0 := by
      apply ψ.injective
      rw [hadded, hz0, hψ0]
    have hz1 : p.1.val ∈ GA.extraZero A₁.charts I I' := by
      intro a ha
      exact congrFun h1 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
    have hf1 := c.slice p.1 hp hz1
    have pJ2 : GA.Foot A₂.transitions J J p.2.val p.2.val :=
      (A₂.compatible.1 J p.2.val p.2.val).2 rfl
    rw [hchart]
    exact (P.foot_iff I I' J J (p.1.val, p.2.val) ((c.chart p.1).1.val, p.2.val)).mp ⟨hf1, pJ2⟩
  · intro w hw
    obtain ⟨p, rfl⟩ := hsurj w
    have hp : p.1 ∈ c.chart.source := (hes p).mp hw
    rw [hchart]
    change _ ↔ (P.reg I J ((c.chart p.1).1, p.2)).val ∈ _
    rw [P.reg_bd, P.reg_bd, c.boundary p.1 hp]

/-- The normal model of the product chart obtained from a normal model of the right factor. -/
theorem ProdCtx.exists_model_right {I : Finset ι₁} {J J' : Finset ι₂} (hJ : J ⊆ J')
    (y : A₁.Regular I) (y' : A₂.Regular J) (z' : A₂.Regular J')
    (pf : GA.Foot A₂.transitions J J' z'.val y'.val) (c : GA.NormalModel A₂ J J' y' z')
    (ψ : GA.E A₂.lab (J' \ J) ≃ₜ GA.E A₃.lab (P.K I J' \ P.K I J))
    (hψ : ∀ t (b : ↥(J' \ J)) (hm : P.f (.inr b.1) ∈ P.K I J' \ P.K I J),
      HEq (ψ t ⟨P.f (.inr b.1), hm⟩) (t b)) (hψ0 : ψ 0 = 0) :
    GA.Foot A₃.transitions (P.K I J) (P.K I J') (P.reg I J' (y, z')).val
        (P.reg I J (y, y')).val ∧
      ∃ c₃ : GA.NormalModel A₃ (P.K I J) (P.K I J') (P.reg I J (y, y')) (P.reg I J' (y, z')),
        (∀ w : A₁.Regular I × A₂.Regular J',
          P.reg I J' w ∈ c₃.chart.source ↔ w.2 ∈ c.chart.source) ∧
        ∀ w : A₁.Regular I × A₂.Regular J',
          c₃.chart (P.reg I J' w) =
            (P.reg I J (w.1, (c.chart w.2).1), ψ (c.chart w.2).2) := by
  have pI : GA.Foot A₁.transitions I I y.val y.val := (A₁.compatible.1 I y.val y.val).2 rfl
  have hfoot : GA.Foot A₃.transitions (P.K I J) (P.K I J') (P.reg I J' (y, z')).val
      (P.reg I J (y, y')).val :=
    (P.foot_iff I I J J' (y.val, z'.val) (y.val, y'.val)).mp ⟨pI, pf⟩
  refine ⟨hfoot, ?_⟩
  have hK : P.K I J ⊆ P.K I J' := P.K_mono (Finset.Subset.refl I) hJ
  have hproj := (A₃.lifts (P.K I J) (P.K I J') hK _ _ hfoot (P.reg I J (y, y')).property).2.1
  obtain ⟨M, hM⟩ : ∃ M : A₁.Regular I × (A₂.Regular J × GA.E A₂.lab (J' \ J)) ≃ₜ
      A₃.Regular (P.K I J) × GA.E A₃.lab (P.K I J' \ P.K I J),
      ∀ x, M x = (P.reg I J (x.1, x.2.1), ψ x.2.2) :=
    ⟨(Homeomorph.prodAssoc _ _ _).symm.trans ((P.reg I J).prodCongr ψ), fun _ => rfl⟩
  obtain ⟨e, hes, het⟩ : ∃ e : PartialHomeomorph (A₃.Regular (P.K I J'))
      (A₃.Regular (P.K I J) × GA.E A₃.lab (P.K I J' \ P.K I J)),
      (∀ w : A₁.Regular I × A₂.Regular J', P.reg I J' w ∈ e.source ↔ w.2 ∈ c.chart.source) ∧
      (∀ w : A₁.Regular I × A₂.Regular J',
        e (P.reg I J' w) = M (w.1, c.chart w.2)) := by
    refine ⟨(P.reg I J').symm.toPartialHomeomorph.trans
      (((PartialHomeomorph.refl (A₁.Regular I)).prod c.chart).trans M.toPartialHomeomorph),
      fun w => ?_, fun w => ?_⟩
    · have h1 : (P.reg I J').symm (P.reg I J' w) = w := (P.reg I J').symm_apply_apply w
      simp only [PartialHomeomorph.trans_source, Homeomorph.toPartialHomeomorph_source,
        Homeomorph.toPartialHomeomorph_apply, PartialHomeomorph.prod_source,
        PartialHomeomorph.refl_source, Set.univ_inter, Set.preimage_univ, Set.inter_univ,
        Set.mem_preimage, h1, Set.mem_prod, Set.mem_univ, true_and]
    · have h1 : (P.reg I J').symm (P.reg I J' w) = w := (P.reg I J').symm_apply_apply w
      change M (((PartialHomeomorph.refl (A₁.Regular I)).prod c.chart)
        ((P.reg I J').symm (P.reg I J' w))) = _
      rw [h1]
      rfl
  have hchart : ∀ w : A₁.Regular I × A₂.Regular J',
      e (P.reg I J' w) = (P.reg I J (w.1, (c.chart w.2).1), ψ (c.chart w.2).2) := by
    intro w
    rw [het, hM]
  have hsurj : ∀ w : A₃.Regular (P.K I J'), ∃ p, P.reg I J' p = w := fun w =>
    ⟨(P.reg I J').symm w, (P.reg I J').apply_symm_apply w⟩
  have hadded : ∀ w : A₁.Regular I × A₂.Regular J',
      ψ (GA.added A₂.charts J J' w.2.val) =
        GA.added A₃.charts (P.K I J) (P.K I J') (P.reg I J' w).val := by
    intro w
    funext ⟨k, hk⟩
    have hk' := Finset.mem_sdiff.mp hk
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ J' \ J, P.f (.inr b) = k := by
      rcases P.mem_K hk'.1 with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact absurd (P.mem_inl ha) hk'.2
      · exact ⟨b, Finset.mem_sdiff.mpr ⟨hb, fun h => hk'.2 (P.mem_inr h)⟩, rfl⟩
    apply eq_of_heq
    refine (hψ _ ⟨b, hb⟩ hk).trans ?_
    exact (P.coord2 I J' ⟨b, (Finset.mem_sdiff.mp hb).1⟩ (w.1.val, w.2.val) hk'.1).symm
  have hatS : P.reg I J' (y, z') ∈ e.source := (hes (y, z')).mpr c.atSource
  have hatP : e (P.reg I J' (y, z')) = (P.reg I J (y, y'), 0) := by
    rw [hchart]
    change (P.reg I J (y, (c.chart z').1), ψ (c.chart z').2) = _
    rw [c.atPoint]
    change (P.reg I J (y, y'), ψ 0) = _
    rw [hψ0]
  refine ⟨⟨hproj, e, hatS, hatP, ?_, ?_, ?_⟩, hes, hchart⟩
  · intro w hw
    obtain ⟨p, rfl⟩ := hsurj w
    have hp : p.2 ∈ c.chart.source := (hes p).mp hw
    rw [hchart]
    change ψ (c.chart p.2).2 = _
    rw [c.normal p.2 hp]
    exact hadded p
  · intro w hw hz
    obtain ⟨p, rfl⟩ := hsurj w
    have hp : p.2 ∈ c.chart.source := (hes p).mp hw
    have hz0 : GA.added A₃.charts (P.K I J) (P.K I J') (P.reg I J' p).val = 0 := by
      funext ⟨k, hk⟩
      exact hz ⟨k, (Finset.mem_sdiff.mp hk).1⟩ (Finset.mem_sdiff.mp hk).2
    have h1 : GA.added A₂.charts J J' p.2.val = 0 := by
      apply ψ.injective
      rw [hadded, hz0, hψ0]
    have hz1 : p.2.val ∈ GA.extraZero A₂.charts J J' := by
      intro b hb
      exact congrFun h1 ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩
    have hf1 := c.slice p.2 hp hz1
    have pI2 : GA.Foot A₁.transitions I I p.1.val p.1.val :=
      (A₁.compatible.1 I p.1.val p.1.val).2 rfl
    rw [hchart]
    exact (P.foot_iff I I J J' (p.1.val, p.2.val) (p.1.val, (c.chart p.2).1.val)).mp ⟨pI2, hf1⟩
  · intro w hw
    obtain ⟨p, rfl⟩ := hsurj w
    have hp : p.2 ∈ c.chart.source := (hes p).mp hw
    rw [hchart]
    change _ ↔ (P.reg I J (p.1, (c.chart p.2).1)).val ∈ _
    rw [P.reg_bd, P.reg_bd, c.boundary p.2 hp]

end Ctx

/-! ## The normal cycle -/

/-- A generating normal cycle supported in a small compact neighbourhood of `0`. -/
theorem exists_normal_cycle (R : Type) [CommRing R] {κ : Type} [DecidableEq κ]
    (L : GA.Labels.{0, 0} κ) (S : Finset κ)
    (V : Set (GA.E L S)) (hV : IsOpen V) (h0V : (0 : GA.E L S) ∈ V) :
    ∃ D : Set (GA.E L S), IsCompact D ∧ (0 : GA.E L S) ∈ interior D ∧ D ⊆ V ∧
      ∃ e : HA.singularChain R (GA.E L S) (GA.dimE L S),
        RelC R Dᶜ (GA.dimE L S) e ∧
        RelC R ({0}ᶜ : Set (GA.E L S)) (GA.dimE L S) e ∧
        Function.Bijective (fun r : R => r • cl R ({0}ᶜ : Set (GA.E L S)) (GA.dimE L S) e) := by
  classical
  have hm : Module.finrank ℝ (GA.E L S) = GA.dimE L S := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort S (fun a => L.dim a)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 h0V
  obtain ⟨pb, hpb, hpc⟩ := exists_basis_around hm (0 : GA.E L S) ε hε
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 < k ∧ k = (2 * ((GA.dimE L S + 1 : ℕ) : ℝ))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set (GA.E L S), D = {x | ∀ i, k ≤ pb.coord i x} := ⟨_, rfl⟩
  have hD_hull : D ⊆ convexHull ℝ (Set.range pb) := by
    rw [pb.convexHull_eq_nonneg_coord, hD]
    intro x hx i
    exact le_trans hk0.le (hx i)
  have hDclosed : IsClosed D := by
    rw [hD, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (coord_cont pb i)
  have hDc : IsCompact D :=
    IsCompact.of_isClosed_subset (Set.finite_range pb).isCompact_convexHull hDclosed hD_hull
  have hDV : D ⊆ V :=
    hD_hull.trans ((convexHull_min (by rintro _ ⟨i, rfl⟩; exact hpb i) (convex_ball 0 ε)).trans hεV)
  have hklt : k < ((GA.dimE L S + 1 : ℕ) : ℝ)⁻¹ := by
    have hpos : (0:ℝ) < ((GA.dimE L S + 1 : ℕ) : ℝ) := by positivity
    rw [hk, ← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt hpos (by linarith)
  have h0D : (0 : GA.E L S) ∈ interior D := by
    refine interior_maximal (t := {x | ∀ i, k < pb.coord i x}) ?_ ?_ ?_
    · rw [hD]
      exact fun x hx i => (hx i).le
    · rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (coord_cont pb i)
    · intro i
      rw [hpc i]
      exact hklt
  have hsum : ∑ _i : Fin (GA.dimE L S + 1), k ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk, mul_inv,
      ← mul_assoc, mul_comm (((GA.dimE L S + 1 : ℕ) : ℝ)), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), mul_one]
    norm_num
  obtain ⟨e, he⟩ : ∃ e : HA.singularChain R (GA.E L S) (GA.dimE L S),
      e = single R (affE pb) 1 := ⟨_, rfl⟩
  have heD : RelC R Dᶜ (GA.dimE L S) e := by
    rw [he]
    exact (simplex_gen pb R (fun _ => k) (fun _ => hk0) hsum Dᶜ (by rw [hD])).1
  have hgen : RelC R ({0}ᶜ : Set (GA.E L S)) (GA.dimE L S) e ∧
      Function.Bijective (fun r : R => r • cl R ({0}ᶜ : Set (GA.E L S)) (GA.dimE L S) e) := by
    rw [he]
    exact simplex_gen_point pb R (0 : GA.E L S) (fun i => by rw [hpc i]; positivity)
  exact ⟨D, hDc, h0D, hDV, e, heD, hgen.1, hgen.2⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

end

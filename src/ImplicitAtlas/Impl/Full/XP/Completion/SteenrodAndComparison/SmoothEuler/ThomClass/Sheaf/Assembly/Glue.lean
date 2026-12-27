import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly.Restrict
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly.Godement

/-! Pardon §5.3: gluing of relative classes over an arbitrary open cover, in the lowest degree
which is possibly nonzero.  Induction on the degree by the germ-family embedding. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Set
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open TopologicalSpace (MetrizableSpace)

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]

local instance opensMetr [MetrizableSpace Z] (W : Opens Z) : MetrizableSpace ↥W :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace

/-! ### Separation and gluing of sections vanishing on `A` -/

section Sections

variable {H : HA.OpenModule R Z} (hH : HA.OpenSheafCondition H) (A : Opens Z)
include hH

theorem gam_sep (W : Opens Z) {κ : Type} (U : κ → Opens Z) (hle : ∀ a, U a ≤ W)
    (hcov : W ≤ ⨆ a, U a) (s t : Gam H A W) (h : ∀ a, gres H A (hle a) s = gres H A (hle a) t) :
    s = t :=
  Subtype.ext (sheaf_sep hH W U hle hcov _ _ fun a => congrArg Subtype.val (h a))

theorem gam_glue (W : Opens Z) {κ : Type} (U : κ → Opens Z) (hle : ∀ a, U a ≤ W)
    (hcov : W ≤ ⨆ a, U a) (s : ∀ a, Gam H A (U a))
    (h : ∀ a b, gres H A (inf_le_left : U a ⊓ U b ≤ U a) (s a) =
      gres H A (inf_le_right : U a ⊓ U b ≤ U b) (s b)) :
    ∃ g : Gam H A W, ∀ a, gres H A (hle a) g = s a := by
  obtain ⟨g, hg⟩ := sheaf_glue hH W U hle hcov (fun a => (s a).1)
    (fun a b => congrArg Subtype.val (h a b))
  have hmem : g ∈ Gam H A W := by
    change (H.res W (W ⊓ A) inf_le_left).hom g = 0
    refine sheaf_sep hH (W ⊓ A) (fun a => U a ⊓ A) (fun a => inf_le_inf_right A (hle a))
      (fun z hz => ?_) _ _ fun a => ?_
    · obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hcov hz.1)
      exact Opens.mem_iSup.2 ⟨a, ha, hz.2⟩
    · rw [map_zero, H.res_res_apply]
      have h0 : (H.res (U a) (U a ⊓ A) inf_le_left).hom (s a).1 = 0 := (s a).2
      rw [← hg a, H.res_res_apply] at h0
      exact h0
  exact ⟨⟨g, hmem⟩, fun a => Subtype.ext (hg a)⟩

theorem gam_glue2 (W₁ W₂ : Opens Z) (s₁ : Gam H A W₁) (s₂ : Gam H A W₂)
    (h : gres H A (inf_le_left : W₁ ⊓ W₂ ≤ W₁) s₁ =
      gres H A (inf_le_right : W₁ ⊓ W₂ ≤ W₂) s₂) :
    ∃ g : Gam H A (W₁ ⊔ W₂), gres H A le_sup_left g = s₁ ∧ gres H A le_sup_right g = s₂ := by
  obtain ⟨g₀, hg⟩ := sheaf_glue hH (W₁ ⊔ W₂) (fun b : Bool => cond b W₁ W₂)
    (fun b => by cases b; exacts [le_sup_right, le_sup_left])
    (sup_le (le_iSup (fun b : Bool => cond b W₁ W₂) true)
      (le_iSup (fun b : Bool => cond b W₁ W₂) false))
    (fun b => match b with | true => s₁.1 | false => s₂.1)
    (fun a b => by
      have key : (H.res W₁ (W₁ ⊓ W₂) inf_le_left).hom s₁.1 =
          (H.res W₂ (W₁ ⊓ W₂) inf_le_right).hom s₂.1 := congrArg Subtype.val h
      cases a <;> cases b
      · rfl
      · have l : W₂ ⊓ W₁ ≤ W₁ ⊓ W₂ := le_of_eq (inf_comm _ _)
        have e := congrArg (H.res (W₁ ⊓ W₂) (W₂ ⊓ W₁) l).hom key
        rw [H.res_res_apply, H.res_res_apply] at e
        exact e.symm
      · exact key
      · rfl)
  have h₁ : (H.res (W₁ ⊔ W₂) W₁ le_sup_left).hom g₀ = s₁.1 := hg true
  have h₂ : (H.res (W₁ ⊔ W₂) W₂ le_sup_right).hom g₀ = s₂.1 := hg false
  have hmem : g₀ ∈ Gam H A (W₁ ⊔ W₂) := by
    change (H.res (W₁ ⊔ W₂) ((W₁ ⊔ W₂) ⊓ A) inf_le_left).hom g₀ = 0
    refine sheaf_sep hH ((W₁ ⊔ W₂) ⊓ A) (fun b : Bool => (cond b W₁ W₂) ⊓ A)
      (fun b => inf_le_inf_right A (by cases b; exacts [le_sup_right, le_sup_left]))
      (fun z hz => ?_) _ _ fun b => ?_
    · rcases hz.1 with h1 | h2
      · exact Opens.mem_iSup.2 ⟨true, h1, hz.2⟩
      · exact Opens.mem_iSup.2 ⟨false, h2, hz.2⟩
    · rw [map_zero, H.res_res_apply]
      cases b
      · have h0 : (H.res W₂ (W₂ ⊓ A) inf_le_left).hom s₂.1 = 0 := s₂.2
        rw [← h₂, H.res_res_apply] at h0
        exact h0
      · have h0 : (H.res W₁ (W₁ ⊓ A) inf_le_left).hom s₁.1 = 0 := s₁.2
        rw [← h₁, H.res_res_apply] at h0
        exact h0
  exact ⟨⟨g₀, hmem⟩, Subtype.ext h₁, Subtype.ext h₂⟩

theorem gam_sep2 (W₁ W₂ : Opens Z) (s t : Gam H A (W₁ ⊔ W₂))
    (h₁ : gres H A le_sup_left s = gres H A le_sup_left t)
    (h₂ : gres H A le_sup_right s = gres H A le_sup_right t) : s = t := by
  refine gam_sep hH A (W₁ ⊔ W₂) (fun b : Bool => cond b W₁ W₂)
    (fun b => by cases b; exacts [le_sup_right, le_sup_left])
    (sup_le (le_iSup (fun b : Bool => cond b W₁ W₂) true)
      (le_iSup (fun b : Bool => cond b W₁ W₂) false)) s t fun b => ?_
  cases b
  exacts [h₂, h₁]

/-- Zorn's lemma for sections of a sheaf vanishing on `A`. -/
theorem extend_to (Ω : Opens Z) (P : ∀ W : Opens Z, Gam H A W → Prop)
    (lim : ∀ (κ : Type) (W : κ → Opens Z) (g : Gam H A (⨆ a, W a)),
      (∀ a, P (W a) (gres H A (le_iSup W a) g)) → P (⨆ a, W a) g)
    (step : ∀ (W : Opens Z) (g : Gam H A W), W ≤ Ω → P W g → ∀ z ∈ Ω, z ∉ W →
      ∃ (W' : Opens Z) (g' : Gam H A W') (h : W ≤ W'), W' ≤ Ω ∧ z ∈ W' ∧ P W' g' ∧
        gres H A h g' = g) :
    ∃ g : Gam H A Ω, P Ω g := by
  let α := { a : Σ W : Opens Z, Gam H A W // a.1 ≤ Ω ∧ P a.1 a.2 }
  letI : Preorder α :=
    { le := fun a b => ∃ h : a.1.1 ≤ b.1.1, gres H A h b.1.2 = a.1.2
      le_refl := fun a => ⟨le_rfl, Subtype.ext (H.res_self_apply _ _)⟩
      le_trans := fun a b c ⟨h, e⟩ ⟨h', e'⟩ =>
        ⟨h.trans h', by rw [← e, ← e']; exact (gres_gres H A h h' _).symm⟩ }
  obtain ⟨m, hm⟩ : ∃ m : α, IsMax m := by
    refine zorn_le fun c hc => ?_
    have compat : ∀ a b : c,
        gres H A (inf_le_left : a.1.1.1 ⊓ b.1.1.1 ≤ a.1.1.1) a.1.1.2 =
          gres H A (inf_le_right : a.1.1.1 ⊓ b.1.1.1 ≤ b.1.1.1) b.1.1.2 := by
      intro a b
      rcases hc.total a.2 b.2 with ⟨h, e⟩ | ⟨h, e⟩
      · rw [← e]
        exact gres_gres H A _ _ _
      · rw [← e]
        exact (gres_gres H A _ _ _).symm
    obtain ⟨g, hg⟩ := gam_glue hH A (⨆ a : c, a.1.1.1) (fun a : c => a.1.1.1)
      (fun a => le_iSup (fun a : c => a.1.1.1) a) le_rfl (fun a => a.1.1.2) compat
    have hP : P (⨆ a : c, a.1.1.1) g := by
      refine lim c (fun a => a.1.1.1) g fun a => ?_
      rw [hg a]
      exact a.1.2.2
    refine ⟨⟨⟨_, g⟩, iSup_le fun a => a.1.2.1, hP⟩, fun a ha => ?_⟩
    exact ⟨le_iSup (fun a : c => a.1.1.1) ⟨a, ha⟩, hg ⟨a, ha⟩⟩
  have e : m.1.1 = Ω := by
    refine le_antisymm m.2.1 fun z hz => ?_
    by_contra hzm
    obtain ⟨W', g', h, hW', hzW, hP, hres⟩ := step m.1.1 m.1.2 m.2.1 m.2.2 z hz hzm
    obtain ⟨h', -⟩ := hm (b := ⟨⟨W', g'⟩, hW', hP⟩) ⟨h, hres⟩
    exact hzm (h' hzW)
  obtain ⟨⟨W, g⟩, hle, hP⟩ := m
  change W = Ω at e
  subst e
  exact ⟨g, hP⟩

end Sections

/-! ### Sections of the quotient lifting to the germ families -/

/-- Sections of `Q` vanishing on `A` which lift to sections of `G` vanishing on `A`. -/
def Ig (S : Ses R Z) (A W : Opens Z) : Submodule R (Gam S.Q A W) :=
  LinearMap.range (gmap S.π A W)

theorem Ig_gres (S : Ses R Z) (A : Opens Z) {W W' : Opens Z} (h : W' ≤ W) {q : Gam S.Q A W}
    (hq : q ∈ Ig S A W) : gres S.Q A h q ∈ Ig S A W' := by
  obtain ⟨τ, rfl⟩ := hq
  exact ⟨gres S.G A h τ, gmap_gres S.π A h τ⟩

section Cover

variable (S : Ses R Z) (A : Opens Z) {κ : Type} (U : κ → Opens Z)
  (flq : ∀ (W W' : Opens Z) (i : κ) (h : W' ≤ W), W ≤ U i → Function.Surjective (gres S.F A h))
include flq

theorem Ig_local (Ω : Opens Z) (q : Gam S.Q A Ω)
    (hloc : ∀ z ∈ Ω, ∃ (V : Opens Z) (h : V ≤ Ω) (i : κ), z ∈ V ∧ V ≤ U i ∧
      gres S.Q A h q ∈ Ig S A V) : q ∈ Ig S A Ω := by
  have shG : HA.OpenSheafCondition S.G := S.disc.isSheaf
  obtain ⟨g, hg⟩ := extend_to shG A Ω
    (fun W g => ∀ h : W ≤ Ω, gmap S.π A W g = gres S.Q A h q)
    (by
      intro ι W g hP h
      refine gam_sep S.shQ A _ W (fun a => le_iSup W a) le_rfl _ _ fun a => ?_
      rw [← gmap_gres, gres_gres]
      exact hP a ((le_iSup W a).trans h))
    (by
      intro W g hW hP z hz hzW
      obtain ⟨V, hVΩ, i, hzV, hVi, τ, hτ⟩ := hloc z hz
      set d := gres S.G A (inf_le_left : W ⊓ V ≤ W) g -
        gres S.G A (inf_le_right : W ⊓ V ≤ V) τ with hd
      have hπd : (S.π.app (op (W ⊓ V))).hom d.1 = 0 := by
        have e : gmap S.π A (W ⊓ V) d = 0 := by
          rw [hd, map_sub, gmap_gres, gmap_gres, hP hW, hτ, gres_gres, gres_gres, sub_self]
        exact congrArg Subtype.val e
      obtain ⟨f, hf⟩ := S.exact' _ _ hπd
      have hf0 : f ∈ Gam S.F A (W ⊓ V) := by
        change (S.F.res (W ⊓ V) ((W ⊓ V) ⊓ A) inf_le_left).hom f = 0
        apply S.inj
        rw [map_zero, app_res S.i, hf]
        exact d.2
      obtain ⟨f', hf'⟩ := flq V (W ⊓ V) i inf_le_right hVi ⟨f, hf0⟩
      set τ' := τ + gmap S.i A V f' with hτ'
      have agree : gres S.G A (inf_le_left : W ⊓ V ≤ W) g =
          gres S.G A (inf_le_right : W ⊓ V ≤ V) τ' := by
        have e : gres S.G A (inf_le_right : W ⊓ V ≤ V) (gmap S.i A V f') = d := by
          rw [← gmap_gres, hf']
          exact Subtype.ext hf
        rw [hτ', map_add, e, hd]
        abel
      obtain ⟨g', h₁, h₂⟩ := gam_glue2 shG A W V g τ' agree
      have hπi : gmap S.π A V (gmap S.i A V f') = 0 := Subtype.ext (S.comp _ _)
      have hπτ' : gmap S.π A V τ' = gres S.Q A hVΩ q := by
        rw [hτ', map_add, hπi, add_zero, hτ]
      refine ⟨W ⊔ V, g', le_sup_left, sup_le hW hVΩ, Or.inr hzV, fun h => ?_, h₁⟩
      refine gam_sep2 S.shQ A W V _ _ ?_ ?_
      · rw [← gmap_gres, h₁, gres_gres]
        exact hP hW
      · rw [← gmap_gres, h₂, gres_gres]
        exact hπτ')
  refine ⟨g, (hg le_rfl).trans ?_⟩
  exact Subtype.ext (S.Q.res_self_apply _ _)

theorem exists_global (hcov : ∀ z, ∃ i, z ∈ U i) (q : ∀ i, Gam S.Q A (U i))
    (compat : ∀ i j, gres S.Q A (inf_le_left : U i ⊓ U j ≤ U i) (q i) -
      gres S.Q A (inf_le_right : U i ⊓ U j ≤ U j) (q j) ∈ Ig S A (U i ⊓ U j)) :
    ∃ Q : Gam S.Q A ⊤, ∀ i, gres S.Q A le_top Q - q i ∈ Ig S A (U i) := by
  obtain ⟨Q, hQ⟩ := extend_to S.shQ A ⊤
    (fun W Q => ∀ i, gres S.Q A (inf_le_left : W ⊓ U i ≤ W) Q -
      gres S.Q A (inf_le_right : W ⊓ U i ≤ U i) (q i) ∈ Ig S A (W ⊓ U i))
    (by
      intro ι W Q hP i
      refine Ig_local S A U flq _ _ fun z hz => ?_
      obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hz.1
      refine ⟨W a ⊓ U i, inf_le_inf_right _ (le_iSup W a), i, ⟨ha, hz.2⟩, inf_le_right, ?_⟩
      rw [map_sub, gres_gres, gres_gres]
      have := hP a i
      rwa [gres_gres] at this)
    (by
      intro W Q _ hP z _ hzW
      obtain ⟨i, hi⟩ := hcov z
      obtain ⟨τ, hτ⟩ := hP i
      obtain ⟨t, ht0, ht⟩ := S.disc.extend A (inf_le_right : W ⊓ U i ≤ U i) τ.1 τ.2
      set t' : Gam S.G A (U i) := ⟨t, ht0⟩ with ht'
      have htτ : gres S.G A (inf_le_right : W ⊓ U i ≤ U i) t' = τ := Subtype.ext ht
      set q' := q i + gmap S.π A (U i) t' with hq'
      have agree : gres S.Q A (inf_le_left : W ⊓ U i ≤ W) Q =
          gres S.Q A (inf_le_right : W ⊓ U i ≤ U i) q' := by
        rw [hq', map_add, ← gmap_gres, htτ, hτ]
        abel
      obtain ⟨Q', h₁, h₂⟩ := gam_glue2 S.shQ A W (U i) Q q' agree
      refine ⟨W ⊔ U i, Q', le_sup_left, le_top, Or.inr hi, fun j => ?_, h₁⟩
      refine Ig_local S A U flq _ _ fun y hy => ?_
      rcases hy.1 with hyW | hyU
      · refine ⟨W ⊓ U j, inf_le_inf_right _ le_sup_left, j, ⟨hyW, hy.2⟩, inf_le_right, ?_⟩
        have e : gres S.Q A (inf_le_left : W ⊓ U j ≤ W) Q =
            gres S.Q A (inf_le_left.trans le_sup_left : W ⊓ U j ≤ W ⊔ U i) Q' := by
          rw [← h₁, gres_gres]
        rw [map_sub, gres_gres, gres_gres, ← e]
        exact hP j
      · refine ⟨U i ⊓ U j, inf_le_inf_right _ le_sup_right, j, ⟨hyU, hy.2⟩, inf_le_right, ?_⟩
        have e : gres S.Q A (inf_le_left.trans le_sup_right : U i ⊓ U j ≤ W ⊔ U i) Q' =
            gres S.Q A (inf_le_left : U i ⊓ U j ≤ U i) q' := by
          rw [← h₂, gres_gres]
        have split : gres S.Q A (inf_le_left : U i ⊓ U j ≤ U i) q' -
            gres S.Q A (inf_le_right : U i ⊓ U j ≤ U j) (q j) =
            (gres S.Q A (inf_le_left : U i ⊓ U j ≤ U i) (q i) -
              gres S.Q A (inf_le_right : U i ⊓ U j ≤ U j) (q j)) +
              gmap S.π A (U i ⊓ U j) (gres S.G A inf_le_left t') := by
          rw [hq', map_add, ← gmap_gres]
          abel
        rw [map_sub, gres_gres, gres_gres, e, split]
        exact add_mem (compat i j) ⟨_, rfl⟩)
  refine ⟨Q, fun i => ?_⟩
  have h := Ig_gres S A (le_inf le_top le_rfl : U i ≤ ⊤ ⊓ U i) (hQ i)
  rw [map_sub, gres_gres, gres_gres] at h
  have e : gres S.Q A (le_rfl : U i ≤ U i) (q i) = q i := Subtype.ext (S.Q.res_self_apply _ _)
  rwa [← e]

end Cover

/-! ### The induction on the degree -/

def Glues (F : HA.OpenModule R Z) (A : Opens Z) (p : ℕ) {κ : Type} (U : κ → Opens Z) : Prop :=
  ∀ s : ∀ i, HW F A p (U i),
    (∀ i j, rr F A p (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      rr F A p (inf_le_right : U i ⊓ U j ≤ U j) (s j)) →
    ∃! t : RelCechH F A p, ∀ i, rg F A p (U i) t = s i

section Induction

variable {A : Opens Z} {κ : Type} {U : κ → Opens Z} (hcov : ∀ z, ∃ i, z ∈ U i)
include hcov

theorem glues_zero {F : HA.OpenModule R Z} (hF : HA.OpenSheafCondition F) : Glues F A 0 U := by
  have hcov' : (⊤ : Opens Z) ≤ ⨆ i, U i := fun z _ => Opens.mem_iSup.2 (hcov z)
  intro s hs
  choose σ hσ using fun i => gam_surj A (U i) hF (s i)
  have compat : ∀ i j, gres F A (inf_le_left : U i ⊓ U j ≤ U i) (σ i) =
      gres F A (inf_le_right : U i ⊓ U j ≤ U j) (σ j) := fun i j =>
    gam_inj A _ hF (by rw [← rr_gam, ← rr_gam, hσ, hσ]; exact hs i j)
  obtain ⟨g, hg⟩ := gam_glue hF A ⊤ U (fun _ => le_top) hcov' σ compat
  refine ⟨h0 g, fun i => ?_, fun t ht => ?_⟩
  · rw [rg_h0]
    exact (congrArg (gam F A (U i)) (hg i)).trans (hσ i)
  · obtain ⟨τ, rfl⟩ := h0_surj hF t
    refine congrArg h0 (gam_sep hF A ⊤ U (fun _ => le_top) hcov' τ g fun i => ?_)
    rw [hg i]
    apply gam_inj A (U i) hF
    rw [hσ, ← rg_h0]
    exact ht i

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem glues_one [MetrizableSpace Z] (S : Ses R Z)
    (flq : ∀ (W W' : Opens Z) (i : κ) (h : W' ≤ W), W ≤ U i → Function.Surjective (gres S.F A h)) :
    Glues S.F A (0 + 1) U := by
  intro s hs
  have hx : ∀ i, ∃ q : Gam S.Q A (U i),
      (S.res (U i)).Conn (preOpen (opensVal (U i)) A) 0 (gam S.Q A (U i) q) (s i) := by
    intro i
    obtain ⟨x, hx⟩ := (S.res (U i)).conn_surj (A := preOpen (opensVal (U i)) A) (q := 0) (s i)
    obtain ⟨q, rfl⟩ := gam_surj A (U i) S.shQ x
    exact ⟨q, hx⟩
  choose q hq using hx
  have compat : ∀ i j, gres S.Q A (inf_le_left : U i ⊓ U j ≤ U i) (q i) -
      gres S.Q A (inf_le_right : U i ⊓ U j ≤ U j) (q j) ∈ Ig S A (U i ⊓ U j) := by
    intro i j
    have h1 := conn_rr S (inf_le_left : U i ⊓ U j ≤ U i) (hq i)
    have h2 := conn_rr S (inf_le_right : U i ⊓ U j ≤ U j) (hq j)
    have e : rr S.F A (0 + 1) (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
        rr S.F A (0 + 1) (inf_le_right : U i ⊓ U j ≤ U j) (s j) := hs i j
    rw [e] at h1
    have h3 := (S.res _).conn_sub h1 h2
    rw [sub_self, rr_gam, rr_gam] at h3
    refine S.conn_gam_kernel A _ _ ?_
    rw [map_sub]
    exact h3
  obtain ⟨Q, hQ⟩ := exists_global S A U flq hcov q compat
  obtain ⟨t, ht⟩ := S.conn_total (A := A) (q := 0) (h0 Q)
  have hrg : ∀ i, rg S.F A (0 + 1) (U i) t = s i := by
    intro i
    have h1 := conn_rg S (U i) ht
    rw [rg_h0] at h1
    have h2 := (S.res _).conn_sub h1 (hq i)
    obtain ⟨τ, hτ⟩ := hQ i
    have h4 : (S.res (U i)).Conn (preOpen (opensVal (U i)) A) 0
        (gam S.Q A (U i) (gmap S.π A (U i) τ)) (rg S.F A (0 + 1) (U i) t - s i) := by
      rw [hτ, map_sub]
      exact h2
    exact sub_eq_zero.1 ((S.res (U i)).conn_unique h4 (S.conn_gam_image A (U i) τ))
  refine ⟨t, hrg, fun t' ht' => ?_⟩
  have hz : ∀ i, rg S.F A (0 + 1) (U i) (t' - t) = 0 := by
    intro i
    have e : rg S.F A (0 + 1) (U i) t' = s i := ht' i
    rw [map_sub, e, hrg i, sub_self]
  obtain ⟨x, hx⟩ := S.conn_surj (A := A) (q := 0) (t' - t)
  obtain ⟨Q', rfl⟩ := h0_surj S.shQ x
  have hI : ∀ i, gres S.Q A le_top Q' ∈ Ig S A (U i) := by
    intro i
    have h1 := conn_rg S (U i) hx
    rw [rg_h0, hz i] at h1
    exact S.conn_gam_kernel A _ _ h1
  have hQ' : Q' ∈ Ig S A ⊤ := Ig_local S A U flq ⊤ Q' fun z _ => by
    obtain ⟨i, hi⟩ := hcov z
    exact ⟨U i, le_top, i, hi, le_rfl, hI i⟩
  obtain ⟨τ, hτ⟩ := hQ'
  have h2 := S.conn_image (A := A) τ
  have e : (⟨(S.π.app (op ⊤)).hom τ.1, Ses.map_Gam S.π τ.2⟩ : Gam S.Q A ⊤) = Q' := hτ
  rw [e] at h2
  exact sub_eq_zero.1 (S.conn_unique hx h2)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem glues_step [MetrizableSpace Z] (k : ℕ) (S : Ses R Z)
    (van : ∀ (W : Opens Z) (i : κ), W ≤ U i → ∀ q, 0 < q → q < k + 1 + 1 →
      Subsingleton (HW S.F A q W))
    (ih : ∀ F' : HA.OpenModule R Z, HA.OpenSheafCondition F' →
      (∀ (W : Opens Z) (i : κ), W ≤ U i → ∀ q, 0 < q → q < k + 1 → Subsingleton (HW F' A q W)) →
      (∀ (W W' : Opens Z) (i : κ) (h : W' ≤ W), W ≤ U i → Function.Surjective (gres F' A h)) →
      Glues F' A (k + 1) U) :
    Glues S.F A (k + 1 + 1) U := by
  have vanQ : ∀ (W : Opens Z) (i : κ), W ≤ U i → ∀ q, 0 < q → q < k + 1 →
      Subsingleton (HW S.Q A q W) := by
    intro W i hW q hq0 hq
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := (S.res W).conn_total (A := preOpen (opensVal W) A) (q := m + 1) x
    have := van W i hW (m + 1 + 1) (by omega) (by omega)
    have e : y = 0 := Subsingleton.elim (α := HW S.F A (m + 1 + 1) W) _ _
    rw [e] at hy
    exact (S.res W).conn_inj hy
  have flqQ : ∀ (W W' : Opens Z) (i : κ) (h : W' ≤ W), W ≤ U i →
      Function.Surjective (gres S.Q A h) := by
    intro W W' i h hW q
    obtain ⟨y, hy⟩ := (S.res W').conn_total (A := preOpen (opensVal W') A) (q := 0)
      (gam S.Q A W' q)
    have := van W' i (h.trans hW) 1 (by omega) (by omega)
    have e : y = 0 := Subsingleton.elim (α := HW S.F A 1 W') _ _
    rw [e] at hy
    obtain ⟨τ, hτ⟩ := S.conn_gam_kernel A W' q hy
    obtain ⟨t, ht0, ht⟩ := S.disc.extend A h τ.1 τ.2
    refine ⟨gmap S.π A W ⟨t, ht0⟩, ?_⟩
    rw [← gmap_gres, ← hτ]
    exact congrArg _ (Subtype.ext ht)
  have G := ih S.Q S.shQ vanQ flqQ
  intro s hs
  have hx : ∀ i, ∃ x : HW S.Q A (k + 1) (U i),
      (S.res (U i)).Conn (preOpen (opensVal (U i)) A) (k + 1) x (s i) := fun i =>
    (S.res (U i)).conn_surj (A := preOpen (opensVal (U i)) A) (q := k + 1) (s i)
  choose x hx using hx
  have compat : ∀ i j, rr S.Q A (k + 1) (inf_le_left : U i ⊓ U j ≤ U i) (x i) =
      rr S.Q A (k + 1) (inf_le_right : U i ⊓ U j ≤ U j) (x j) := by
    intro i j
    have h1 := conn_rr S (inf_le_left : U i ⊓ U j ≤ U i) (hx i)
    have h2 := conn_rr S (inf_le_right : U i ⊓ U j ≤ U j) (hx j)
    have e : rr S.F A (k + 1 + 1) (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
        rr S.F A (k + 1 + 1) (inf_le_right : U i ⊓ U j ≤ U j) (s j) := hs i j
    rw [e] at h1
    have h3 := (S.res _).conn_sub h1 h2
    rw [sub_self] at h3
    exact sub_eq_zero.1 ((S.res _).conn_inj h3)
  obtain ⟨y, hy, -⟩ := G x compat
  obtain ⟨t, ht⟩ := S.conn_total (A := A) (q := k + 1) y
  have hrg : ∀ i, rg S.F A (k + 1 + 1) (U i) t = s i := by
    intro i
    have h1 := conn_rg S (U i) ht
    rw [hy i] at h1
    exact (S.res (U i)).conn_unique h1 (hx i)
  refine ⟨t, hrg, fun t' ht' => ?_⟩
  obtain ⟨z, hz⟩ := S.conn_surj (A := A) (q := k + 1) (t' - t)
  have hz0 : ∀ i, rg S.Q A (k + 1) (U i) z = 0 := by
    intro i
    have h1 := conn_rg S (U i) hz
    have e : rg S.F A (k + 1 + 1) (U i) (t' - t) = 0 := by
      have e' : rg S.F A (k + 1 + 1) (U i) t' = s i := ht' i
      rw [map_sub, e', hrg i, sub_self]
    rw [e] at h1
    exact (S.res (U i)).conn_inj h1
  have z0 : z = 0 := by
    obtain ⟨w, -, hu⟩ := G (fun _ => 0) (fun _ _ => by rw [map_zero, map_zero])
    exact (hu z hz0).trans (hu 0 (fun i => map_zero _)).symm
  rw [z0] at hz
  exact sub_eq_zero.1 (S.conn_zero_left hz)

/-- Gluing in degree `p`, from vanishing in positive degrees below `p` and, when `p > 0`,
flabbiness of the sections vanishing on `A` inside the members of the cover. -/
theorem glues [MetrizableSpace Z] : ∀ (p : ℕ) (F : HA.OpenModule R Z),
    HA.OpenSheafCondition F →
    (∀ (W : Opens Z) (i : κ), W ≤ U i → ∀ q, 0 < q → q < p → Subsingleton (HW F A q W)) →
    (0 < p → ∀ (W W' : Opens Z) (i : κ) (h : W' ≤ W), W ≤ U i →
      Function.Surjective (gres F A h)) →
    Glues F A p U := by
  intro p
  induction p with
  | zero => intro F hF _ _; exact glues_zero hcov hF
  | succ p ih =>
    intro F hF van flq
    cases p with
    | zero => exact glues_one hcov (godement F hF) (flq Nat.one_pos)
    | succ k =>
      exact glues_step hcov k (godement F hF) van fun F' hF' van' flq' =>
        ih F' hF' van' fun _ => flq'

end Induction

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

end

import Mathlib
import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Homotopy.Basic

/-!
# §5.3 Thom class: the relative groups below the rank vanish locally

`Ȟ^q(X × ℝ^n, X × (ℝ^n ∖ 0); g^* o) = 0` for `q < n` is proved by induction on `n`, using one
triple, one excision and one homotopy retraction.  The statements about triples and excision are
obtained by dimension shifting along the Godement sequence.  The statement over an arbitrary open
set of the total space follows from the sheaf property of the lowest relative group.
-/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Set Bundle
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly
open TopologicalSpace (MetrizableSpace)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-! ## Dimension shifting -/

section Abstract

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]

theorem van_mono (F : HA.OpenModule R Z) {V U W : Opens Z} (h : V ≤ U) {s : F.obj W}
    (hs : s ∈ Gam F U W) : s ∈ Gam F V W := by
  change (F.res W (W ⊓ V) inf_le_left).hom s = 0
  have h0 := congrArg (F.res (W ⊓ U) (W ⊓ V) (inf_le_inf_left W h)).hom
    (show (F.res W (W ⊓ U) inf_le_left).hom s = 0 from hs)
  rw [map_zero, F.res_res_apply] at h0
  exact h0

theorem sep2 {F : HA.OpenModule R Z} (hF : HA.OpenSheafCondition F) {T U₁ U₂ : Opens Z}
    (h1 : U₁ ≤ T) (h2 : U₂ ≤ T) (hc : ∀ z ∈ T, z ∈ U₁ ∨ z ∈ U₂) (s t : F.obj T)
    (e1 : (F.res T U₁ h1).hom s = (F.res T U₁ h1).hom t)
    (e2 : (F.res T U₂ h2).hom s = (F.res T U₂ h2).hom t) : s = t := by
  refine sheaf_sep hF T (fun b : Bool => cond b U₁ U₂) (fun b => by cases b <;> assumption)
    (fun z hz => ?_) s t (fun b => ?_)
  · rcases hc z hz with h | h
    · exact Opens.mem_iSup.2 ⟨true, h⟩
    · exact Opens.mem_iSup.2 ⟨false, h⟩
  · cases b
    · exact e2
    · exact e1

/-- Relative cohomology of a space relative to itself vanishes. -/
theorem top_zero [MetrizableSpace Z] {A : Opens Z} (hA : ∀ z, z ∈ A) (p : ℕ) :
    ∀ F : HA.OpenModule R Z, HA.OpenSheafCondition F → ∀ x : RelCechH F A p, x = 0 := by
  induction p with
  | zero =>
    intro F hF x
    obtain ⟨σ, rfl⟩ := h0_surj hF x
    have hσ : σ = 0 := by
      refine Subtype.ext ?_
      have hle : (⊤ : Opens Z) ≤ ⊤ ⊓ A := fun z _ => ⟨trivial, hA z⟩
      have h0 := congrArg (F.res (⊤ ⊓ A) ⊤ hle).hom
        (show (F.res ⊤ (⊤ ⊓ A) inf_le_left).hom σ.1 = 0 from σ.2)
      rw [map_zero, F.res_res_apply] at h0
      exact (F.res_self_apply _ _).symm.trans h0
    rw [hσ, map_zero]
  | succ p ih =>
    intro F hF x
    obtain ⟨y, hy⟩ := (godement F hF).conn_surj x
    rw [ih _ (godement F hF).shQ y] at hy
    exact (godement F hF).conn_zero_left hy

/-- Excision: a relative class of `(Z, V)` vanishing on `(W, W ∩ V)` vanishes if `V ∪ W = Z`. -/
theorem excision [MetrizableSpace Z] (V W : Opens Z) (hcov : ∀ z, z ∈ V ∨ z ∈ W) (p : ℕ) :
    ∀ F : HA.OpenModule R Z, HA.OpenSheafCondition F → ∀ x : RelCechH F V p,
      rg F V p W x = 0 → x = 0 := by
  haveI : MetrizableSpace ↥W := Topology.IsEmbedding.subtypeVal.metrizableSpace
  induction p with
  | zero =>
    intro F hF x hx
    obtain ⟨σ, rfl⟩ := h0_surj hF x
    rw [rg_h0] at hx
    have h1 : gres F V le_top σ = 0 := gam_inj V W hF (hx.trans (map_zero _).symm)
    have hσ : σ = 0 := by
      refine Subtype.ext (sep2 hF (U₁ := W) (U₂ := ⊤ ⊓ V) le_top inf_le_left ?_ σ.1 0 ?_ ?_)
      · intro z _
        rcases hcov z with h | h
        exacts [Or.inr ⟨trivial, h⟩, Or.inl h]
      · rw [map_zero]
        exact congrArg Subtype.val h1
      · rw [map_zero]
        exact σ.2
    rw [hσ, map_zero]
  | succ p ih =>
    intro F hF x hx
    obtain ⟨y, hy⟩ := (godement F hF).conn_surj x
    have hr := conn_rg (godement F hF) W hy
    rw [show rg (godement F hF).F V (p + 1) W x = 0 from hx] at hr
    cases p with
    | zero =>
      obtain ⟨σ, rfl⟩ := h0_surj (godement F hF).shQ y
      rw [rg_h0] at hr
      obtain ⟨τ, hτ⟩ := (godement F hF).conn_gam_kernel V W
        (gres (godement F hF).Q V le_top σ) hr
      obtain ⟨t, ht1, ht2⟩ := (godement F hF).disc.extend V (W := ⊤) le_top τ.1 τ.2
      have hπ : ((godement F hF).π.app (op ⊤)).hom t = σ.1 := by
        refine sep2 (godement F hF).shQ (U₁ := W) (U₂ := ⊤ ⊓ V) le_top inf_le_left ?_ _ _ ?_ ?_
        · intro z _
          rcases hcov z with h | h
          exacts [Or.inr ⟨trivial, h⟩, Or.inl h]
        · refine (app_res (godement F hF).π _ _).symm.trans ?_
          rw [ht2]
          exact congrArg Subtype.val hτ
        · refine (app_res (godement F hF).π _ _).symm.trans ?_
          rw [ht1, map_zero]
          exact σ.2.symm
      have e : σ = ⟨((godement F hF).π.app (op ⊤)).hom t,
          Ses.map_Gam (godement F hF).π ht1⟩ := Subtype.ext hπ.symm
      rw [e] at hy
      exact (godement F hF).conn_unique hy ((godement F hF).conn_image ⟨t, ht1⟩)
    | succ k =>
      have hy0 : rg (godement F hF).Q V (k + 1) W y = 0 :=
        ((godement F hF).res W).conn_inj hr
      rw [ih _ (godement F hF).shQ y hy0] at hy
      exact (godement F hF).conn_zero_left hy

/-- The map `Ȟ^p(Z, U) → Ȟ^p(Z, V)` for `V ≤ U`. -/
def fg (F : HA.OpenModule R Z) {V U : Opens Z} (h : V ≤ U) (p : ℕ) :
    RelCechH F U p →ₗ[R] RelCechH F V p :=
  relPull (ContinuousMap.id Z) (A := V) (A' := U) (fun _ hx => h hx) (idCoeff F) p

theorem conn_fg (S : Ses R Z) {V U : Opens Z} (h : V ≤ U) {q : ℕ} {x : RelCechH S.Q U q}
    {y : RelCechH S.F U (q + 1)} (hc : S.Conn U q x y) :
    S.Conn V q (fg S.Q h q x) (fg S.F h (q + 1) y) :=
  conn_pull S S (ContinuousMap.id Z) (A' := V) (fun _ hx => h hx) (idCoeff S.F) (idCoeff S.G)
    (idCoeff S.Q) (fun _ _ => rfl) (fun _ _ => rfl) hc

theorem fg_h0 (F : HA.OpenModule R Z) {V U : Opens Z} (h : V ≤ U) (σ : Gam F U ⊤) :
    fg F h 0 (h0 σ) = h0 ⟨σ.1, van_mono F h σ.2⟩ :=
  relPull_h0 (ContinuousMap.id Z) (A' := V) (fun _ hx => h hx) (idCoeff F) σ
    ⟨σ.1, van_mono F h σ.2⟩ rfl

theorem triple_zero (F : HA.OpenModule R Z) (hF : HA.OpenSheafCondition F) {V U : Opens Z}
    (h : V ≤ U) (x : RelCechH F U 0) (hx : fg F h 0 x = 0) : x = 0 := by
  obtain ⟨σ, rfl⟩ := h0_surj hF x
  rw [fg_h0] at hx
  have h1 := h0_inj hF (hx.trans (map_zero _).symm)
  have hσ : σ = 0 := Subtype.ext (congrArg Subtype.val h1 : _)
  rw [hσ, map_zero]

theorem triple_one [MetrizableSpace Z] (F : HA.OpenModule R Z) (hF : HA.OpenSheafCondition F)
    {V U : Opens Z} (h : V ≤ U)
    (hext : ∀ φ : Gam F V U, ∃ ρ : Gam F V ⊤, gres F V le_top ρ = φ)
    (x : RelCechH F U 1) (hx : fg F h 1 x = 0) : x = 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = godement F hF := ⟨_, rfl⟩
  have hSF : S.F = F := by rw [hS]; rfl
  subst hSF
  obtain ⟨y, hy⟩ := S.conn_surj x
  obtain ⟨σ, rfl⟩ := h0_surj S.shQ y
  have hp := conn_fg S h hy
  rw [hx, fg_h0] at hp
  obtain ⟨τ, hτ⟩ := S.conn_kernel hp
  have hσ : σ.1 = (S.π.app (op ⊤)).hom τ.1 := congrArg Subtype.val (h0_inj S.shQ hτ)
  have hπU : (S.π.app (op U)).hom ((S.G.res ⊤ U le_top).hom τ.1) = 0 := by
    rw [app_res, ← hσ]
    have h0 := congrArg (S.Q.res (⊤ ⊓ U) U (le_inf le_top le_rfl)).hom
      (show (S.Q.res ⊤ (⊤ ⊓ U) inf_le_left).hom σ.1 = 0 from σ.2)
    rw [map_zero, S.Q.res_res_apply] at h0
    exact h0
  obtain ⟨φ, hφ⟩ := S.exact' U _ hπU
  have hφV : φ ∈ Gam S.F V U := by
    change (S.F.res U (U ⊓ V) inf_le_left).hom φ = 0
    refine S.inj (U ⊓ V) ?_
    rw [map_zero, app_res, hφ, S.G.res_res_apply]
    have h0 := congrArg (S.G.res (⊤ ⊓ V) (U ⊓ V) (inf_le_inf_right V le_top)).hom
      (show (S.G.res ⊤ (⊤ ⊓ V) inf_le_left).hom τ.1 = 0 from τ.2)
    rw [map_zero, S.G.res_res_apply] at h0
    exact h0
  obtain ⟨ρ, hρ⟩ := hext ⟨φ, hφV⟩
  have hρ' : (S.F.res ⊤ U le_top).hom ρ.1 = φ := congrArg Subtype.val hρ
  obtain ⟨w, hw⟩ : ∃ w : S.G.obj ⊤, w = (S.i.app (op ⊤)).hom ρ.1 := ⟨_, rfl⟩
  have hwU : (S.G.res ⊤ U le_top).hom w = (S.G.res ⊤ U le_top).hom τ.1 := by
    rw [hw]
    refine (app_res S.i _ _).symm.trans ?_
    rw [hρ']
    exact hφ
  have hwπ : (S.π.app (op ⊤)).hom w = 0 := by
    rw [hw]
    exact S.comp _ _
  have ht : τ.1 - w ∈ Gam S.G U ⊤ := by
    change (S.G.res ⊤ (⊤ ⊓ U) inf_le_left).hom (τ.1 - w) = 0
    have e : (S.G.res ⊤ U le_top).hom (τ.1 - w) = 0 := by
      rw [map_sub, hwU, sub_self]
    have h0 := congrArg (S.G.res U (⊤ ⊓ U) inf_le_right).hom e
    rw [map_zero, S.G.res_res_apply] at h0
    exact h0
  have hπ : (S.π.app (op ⊤)).hom (τ.1 - w) = σ.1 := by
    rw [map_sub, hwπ, sub_zero, hσ]
  have e : σ = ⟨(S.π.app (op ⊤)).hom (τ.1 - w), Ses.map_Gam S.π ht⟩ := Subtype.ext hπ.symm
  rw [e] at hy
  exact S.conn_unique hy (S.conn_image ⟨_, ht⟩)

/-- The triple `V ≤ U ≤ Z`: if `Ȟ^{p+1}(U, V) = 0` then `Ȟ^{p+2}(Z, U) → Ȟ^{p+2}(Z, V)` is
injective. -/
theorem triple [MetrizableSpace Z] {V U : Opens Z} (h : V ≤ U) (p : ℕ) :
    ∀ F : HA.OpenModule R Z, HA.OpenSheafCondition F → (∀ w : HW F V (p + 1) U, w = 0) →
      ∀ x : RelCechH F U (p + 2), fg F h (p + 2) x = 0 → x = 0 := by
  haveI : MetrizableSpace ↥U := Topology.IsEmbedding.subtypeVal.metrizableSpace
  induction p with
  | zero =>
    intro F hF hw x hx
    obtain ⟨y, hy⟩ := (godement F hF).conn_surj x
    have hp := conn_fg (godement F hF) h hy
    rw [show fg (godement F hF).F h (0 + 2) x = 0 from hx] at hp
    have hy0 : fg (godement F hF).Q h 1 y = 0 := (godement F hF).conn_inj hp
    have hext : ∀ φ : Gam (godement F hF).Q V U,
        ∃ ρ : Gam (godement F hF).Q V ⊤, gres (godement F hF).Q V le_top ρ = φ := by
      intro φ
      obtain ⟨z, hz⟩ := ((godement F hF).res U).conn_total (gam (godement F hF).Q V U φ)
      rw [show z = 0 from hw z] at hz
      obtain ⟨τ, hτ⟩ := (godement F hF).conn_gam_kernel V U φ hz
      obtain ⟨t, ht1, ht2⟩ := (godement F hF).disc.extend V (W := ⊤) le_top τ.1 τ.2
      refine ⟨⟨((godement F hF).π.app (op ⊤)).hom t, Ses.map_Gam (godement F hF).π ht1⟩,
        Subtype.ext ?_⟩
      change ((godement F hF).Q.res ⊤ U le_top).hom (((godement F hF).π.app (op ⊤)).hom t) = φ.1
      rw [← app_res, ht2]
      exact congrArg Subtype.val hτ
    have := triple_one (godement F hF).Q (godement F hF).shQ h hext y hy0
    rw [this] at hy
    exact (godement F hF).conn_zero_left hy
  | succ k ih =>
    intro F hF hw x hx
    obtain ⟨y, hy⟩ := (godement F hF).conn_surj x
    have hp := conn_fg (godement F hF) h hy
    rw [show fg (godement F hF).F h (k + 1 + 2) x = 0 from hx] at hp
    have hy0 : fg (godement F hF).Q h (k + 2) y = 0 := (godement F hF).conn_inj hp
    have hQ : ∀ w : HW (godement F hF).Q V (k + 1) U, w = 0 := by
      intro w
      obtain ⟨z, hz⟩ := ((godement F hF).res U).conn_total w
      rw [show z = 0 from hw z] at hz
      exact ((godement F hF).res U).conn_inj hz
    rw [ih _ (godement F hF).shQ hQ y hy0] at hy
    exact (godement F hF).conn_zero_left hy

end Abstract

/-! ## Pullbacks of orientation coefficients -/

section Oriented

variable (R : Type) [CommRing R] (r : ℕ)
variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
variable {X Z W : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace W]

/-- Pullback of a relative class along a map of pairs over `B`. -/
def opull (f : C(Z, X)) {g : C(X, B)} {g' : C(Z, B)} (hg : g.comp f = g') {A : Opens Z}
    {A' : Opens X} (hf : ∀ x ∈ A, f x ∈ A') (p : ℕ) :
    RelCechH (orientationAlong R r (E := E) g) A' p →ₗ[R]
      RelCechH (orientationAlong R r (E := E) g') A p :=
  relPull f hf (by subst hg; exact orientationPull R r g f) p

theorem opull_opull (f : C(Z, X)) (f' : C(W, Z)) {g : C(X, B)} {g' : C(Z, B)} {g'' : C(W, B)}
    (hg : g.comp f = g') (hg' : g'.comp f' = g'') {A : Opens X} {A' : Opens Z} {A'' : Opens W}
    (hf : ∀ x ∈ A', f x ∈ A) (hf' : ∀ x ∈ A'', f' x ∈ A') (p : ℕ)
    (x : RelCechH (orientationAlong R r (E := E) g) A p) :
    opull R r f' hg' hf' p (opull R r f hg hf p x) =
      opull R r (f.comp f') (g := g) (g' := g'')
        (show g.comp (f.comp f') = g'' by rw [← hg', ← hg]; rfl)
        (A := A'') (A' := A) (fun y hy => hf _ (hf' y hy)) p x := by
  subst hg
  subst hg'
  exact Euler.relPull_relPull f hf (orientationPull R r g f) f' hf'
    (orientationPull R r (g.comp f) f') (fun y hy => hf _ (hf' y hy)) _
    (fun O s => by exact Subtype.ext rfl) x

theorem opull_id {g : C(X, B)} (k : C(X, X)) (hk : ∀ x, k x = x) (hg : g.comp k = g)
    {A : Opens X} (hf : ∀ x ∈ A, k x ∈ A) (p : ℕ)
    (x : RelCechH (orientationAlong R r (E := E) g) A p) : opull R r k hg hf p x = x := by
  have e : k = ContinuousMap.id X := ContinuousMap.ext hk
  subst e
  exact relPull_id_eq hf _ (by rfl) p x

theorem opull_congr {f f' : C(Z, X)} (e : f = f') {g : C(X, B)} {g' : C(Z, B)}
    (hg : g.comp f = g') (hg2 : g.comp f' = g') {A : Opens Z} {A' : Opens X}
    (hf : ∀ x ∈ A, f x ∈ A') (hf2 : ∀ x ∈ A, f' x ∈ A') (p : ℕ)
    (x : RelCechH (orientationAlong R r (E := E) g) A' p) :
    opull R r f hg hf p x = opull R r f' hg2 hf2 p x := by
  subst e
  rfl

/-- Vanishing descends along a retraction of pairs. -/
theorem opull_vanish (h : C(Z, X)) (k : C(X, Z)) (hkz : ∀ x, h (k x) = x) {g : C(X, B)}
    {g' : C(Z, B)} (hg : g.comp h = g') {A : Opens X} {A' : Opens Z}
    (hh : ∀ z ∈ A', h z ∈ A) (hk : ∀ x ∈ A, k x ∈ A') (p : ℕ)
    (H : ∀ y : RelCechH (orientationAlong R r (E := E) g') A' p, y = 0)
    (x : RelCechH (orientationAlong R r (E := E) g) A p) : x = 0 := by
  have hg2 : g'.comp k = g := by
    rw [← hg]
    exact ContinuousMap.ext fun x => congrArg g (hkz x)
  have e := opull_opull R r h k hg hg2 hh hk p x
  rw [H (opull R r h hg hh p x), map_zero] at e
  exact (e.trans (opull_id R r (h.comp k) hkz _ _ p x)).symm

/-- Restriction to an open set containing the slice at time `1` is injective. -/
theorem homotopy_inj {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y] (g0 : C(Y, B))
    (V0 : Opens Y) (p : ℕ) (W : Opens (Y × ℝ)) (hW : ∀ y : Y, (y, (1 : ℝ)) ∈ W)
    (x : RelCechH (orientationAlong R r (E := E)
      (g0.comp (⟨Prod.fst, continuous_fst⟩ : C(Y × ℝ, Y))))
      (preOpen (⟨Prod.fst, continuous_fst⟩ : C(Y × ℝ, Y)) V0) p)
    (hx : orientedRestrict R r (E := E) (g0.comp (⟨Prod.fst, continuous_fst⟩ : C(Y × ℝ, Y)))
      (preOpen (⟨Prod.fst, continuous_fst⟩ : C(Y × ℝ, Y)) V0) p W x = 0) : x = 0 := by
  obtain ⟨pr, hpr⟩ : ∃ pr : C(Y × ℝ, Y), pr = ⟨Prod.fst, continuous_fst⟩ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : C(Y × ℝ, B), g = g0.comp pr := ⟨_, rfl⟩
  have key1 : ∀ (V : Opens (Y × ℝ)), V = preOpen pr V0 →
      ∀ x : RelCechH (orientationAlong R r (E := E) g) V p,
        orientedRestrict R r (E := E) g V p W x = 0 → x = 0 := by
    intro V hV x hx
    have memV : ∀ z : Y × ℝ, z ∈ V ↔ z.1 ∈ V0 := fun z => by rw [hV, hpr]; rfl
    obtain ⟨c, hc⟩ : ∃ c : C(Y × ℝ, ↥W), c =
        ⟨fun y => ⟨(y.1, 1), hW y.1⟩,
          (continuous_fst.prod_mk continuous_const).subtype_mk _⟩ := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : C(Y × ℝ, Y × ℝ), j = (opensVal W).comp c := ⟨_, rfl⟩
    have jv : ∀ y, j y = (y.1, 1) := fun y => by rw [hj, hc]; rfl
    have hcV : ∀ y ∈ V, c y ∈ preOpen (opensVal W) V := by
      intro y hy
      change (c y).1 ∈ V
      rw [hc]
      exact (memV _).2 (show y.1 ∈ V0 from (memV y).1 hy)
    have hjV : ∀ y ∈ V, j y ∈ V := fun y hy => by
      rw [memV, jv]
      exact (memV y).1 hy
    have hgj : g.comp j = g := by
      refine ContinuousMap.ext fun y => ?_
      rw [ContinuousMap.comp_apply, jv, hg, hpr]
      rfl
    have hgc : (g.comp (opensVal W)).comp c = g := by
      rw [ContinuousMap.comp_assoc, ← hj, hgj]
    have h1 : opull R r j hgj hjV p x = 0 := by
      have e := opull_opull R r (opensVal W) c (g := g) rfl hgc (A := V)
        (A' := preOpen (opensVal W) V) (A'' := V) (fun _ h => h) hcV p x
      have e0 : opull R r (opensVal W) (g := g) rfl (A := preOpen (opensVal W) V) (A' := V)
          (fun _ h => h) p x = 0 := hx
      rw [e0, map_zero] at e
      exact (opull_congr R r hj _ _ _ _ p x).trans e.symm
    -- the homotopy from the identity to `j`
    obtain ⟨H, hH⟩ : ∃ H : C((Y × ℝ) × ℝ, Y × ℝ), H =
        ⟨fun z => (z.1.1, (1 - z.2) * z.1.2 + z.2), by fun_prop⟩ := ⟨_, rfl⟩
    have Hv : ∀ z, H z = (z.1.1, (1 - z.2) * z.1.2 + z.2) := fun z => by rw [hH]; rfl
    obtain ⟨q1, hq1⟩ : ∃ q1 : C((Y × ℝ) × ℝ, Y × ℝ), q1 = ⟨Prod.fst, continuous_fst⟩ :=
      ⟨_, rfl⟩
    have hHV : ∀ z ∈ preOpen q1 V, H z ∈ V := by
      intro z hz
      have hz' : z.1 ∈ V := by rw [hq1] at hz; exact hz
      rw [memV, Hv]
      exact (memV z.1).1 hz'
    have hgH : g.comp H = g.comp q1 := by
      refine ContinuousMap.ext fun z => ?_
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, Hv, hq1, hg, hpr]
      rfl
    have τ := opull R r H hgH hHV p x
    subst hq1
    have hA : ∀ y ∈ V, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (y, t) ∈ preOpen (⟨Prod.fst, continuous_fst⟩ : C((Y × ℝ) × ℝ, Y × ℝ)) V :=
      fun y hy _ _ => hy
    have htpy := Homotopy.proved R B r E (Y × ℝ) g V
      (preOpen (⟨Prod.fst, continuous_fst⟩ : C((Y × ℝ) × ℝ, Y × ℝ)) V) hA p
      (opull R r H hgH hHV p x)
    obtain ⟨i0, hi0⟩ : ∃ i : C(Y × ℝ, (Y × ℝ) × ℝ), i =
        ⟨fun y => (y, (0 : ℝ)), continuous_id.prod_mk continuous_const⟩ := ⟨_, rfl⟩
    obtain ⟨i1, hi1⟩ : ∃ i : C(Y × ℝ, (Y × ℝ) × ℝ), i =
        ⟨fun y => (y, (1 : ℝ)), continuous_id.prod_mk continuous_const⟩ := ⟨_, rfl⟩
    have h0A : ∀ y ∈ V, i0 y ∈ preOpen (⟨Prod.fst, continuous_fst⟩ :
        C((Y × ℝ) × ℝ, Y × ℝ)) V := fun y hy => by rw [hi0]; exact hy
    have h1A : ∀ y ∈ V, i1 y ∈ preOpen (⟨Prod.fst, continuous_fst⟩ :
        C((Y × ℝ) × ℝ, Y × ℝ)) V := fun y hy => by rw [hi1]; exact hy
    have hg0 : (g.comp (⟨Prod.fst, continuous_fst⟩ : C((Y × ℝ) × ℝ, Y × ℝ))).comp i0 = g := by
      rw [hi0]; rfl
    have hg1 : (g.comp (⟨Prod.fst, continuous_fst⟩ : C((Y × ℝ) × ℝ, Y × ℝ))).comp i1 = g := by
      rw [hi1]; rfl
    have key : opull R r i0 hg0 h0A p (opull R r H hgH hHV p x) =
        opull R r i1 hg1 h1A p (opull R r H hgH hHV p x) := by
      subst hi0
      subst hi1
      exact htpy
    rw [opull_opull, opull_opull] at key
    have e0 : ∀ y, H.comp i0 y = y := fun y => by
      rw [ContinuousMap.comp_apply, Hv, hi0]
      simp
    have e1 : H.comp i1 = j := by
      refine ContinuousMap.ext fun y => ?_
      rw [ContinuousMap.comp_apply, Hv, hi1, jv]
      simp
    rw [opull_id R r (H.comp i0) e0] at key
    rw [key]
    exact (opull_congr R r e1 _ hgj _ hjV p x).trans h1
  subst hg
  subst hpr
  exact key1 _ rfl x hx

/-! ## The model `X × (ℝ^n ∖ 0)` -/

/-- `X × (ℝ^n ∖ 0)`. -/
def punct (X : Type) [TopologicalSpace X] (n : ℕ) : Opens (X × (Fin n → ℝ)) :=
  ⟨{z | z.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩

/-- The first projection. -/
abbrev pr1 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y, X) :=
  ⟨Prod.fst, continuous_fst⟩

theorem model (n : ℕ) : ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] (g : C(X, B))
    (q : ℕ), q < n → ∀ x : RelCechH (orientationAlong R r (E := E)
      (g.comp (pr1 X (Fin n → ℝ)))) (punct X n) q, x = 0 := by
  induction n with
  | zero => intro X _ _ g q hq; omega
  | succ n ih =>
    intro X _ _ g q hq x
    let Y0 := X × (Fin n → ℝ)
    let g0 : C(Y0, B) := g.comp (pr1 X (Fin n → ℝ))
    let gY : C(Y0 × ℝ, B) := g0.comp (pr1 Y0 ℝ)
    let V : Opens (Y0 × ℝ) := preOpen (pr1 Y0 ℝ) (punct X n)
    let U : Opens (Y0 × ℝ) := ⟨{y | y.1.2 ≠ 0 ∨ y.2 ≠ 0},
      (isOpen_compl_singleton.preimage (continuous_snd.comp continuous_fst)).union
        (isOpen_compl_singleton.preimage continuous_snd)⟩
    have hVU : V ≤ U := fun y hy => Or.inl hy
    haveI : MetrizableSpace ↥U := Topology.IsEmbedding.subtypeVal.metrizableSpace
    -- vanishing on `(U, V)` by excision and induction
    have hUV : ∀ p < n, ∀ w : HW (orientationAlong R r (E := E) gY) V p U, w = 0 := by
      intro p hp w
      have hw' : toOriented R r gY V p U w = 0 := by
        let gU : C(↥U, B) := gY.comp (opensVal U)
        let A : Opens ↥U := preOpen (opensVal U) V
        let T : Opens ↥U := preOpen (opensVal U)
          ⟨{y | y.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩
        refine excision A T (fun z => z.2) p (orientationAlong R r (E := E) gU)
          (orientationAlong_isSheaf R r gU) _ ?_
        have hv : toOriented R r gU A p T (rg (orientationAlong R r (E := E) gU) A p T
            (toOriented R r gY V p U w)) = 0 := by
          let X' := X × {t : ℝ // t ≠ 0}
          let g' : C(X', B) := g.comp (pr1 X {t : ℝ // t ≠ 0})
          let h : C(X' × (Fin n → ℝ), ↥T) :=
            ⟨fun z => ⟨⟨((z.1.1, z.2), z.1.2.1), Or.inr z.1.2.2⟩, z.1.2.2⟩,
              (((((continuous_fst.comp continuous_fst).prod_mk continuous_snd).prod_mk
                (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).subtype_mk
                _).subtype_mk _)⟩
          have hc : Continuous fun z : ↥T => (z.1.1 : Y0 × ℝ) :=
            continuous_subtype_val.comp continuous_subtype_val
          let k : C(↥T, X' × (Fin n → ℝ)) :=
            ⟨fun z => ((z.1.1.1.1, ⟨z.1.1.2, z.2⟩), z.1.1.1.2),
              (((continuous_fst.comp (continuous_fst.comp hc)).prod_mk
                ((continuous_snd.comp hc).subtype_mk _)).prod_mk
                (continuous_snd.comp (continuous_fst.comp hc)))⟩
          refine opull_vanish R r h k (fun z => rfl)
            (g' := g'.comp (pr1 X' (Fin n → ℝ))) (ContinuousMap.ext fun _ => rfl)
            (A' := punct X' n) (fun z hz => hz) (fun z hz => hz) p
            (ih X' g' p hp) _
        have := congrArg (fromOriented R r gU A p T) hv
        rwa [from_to, map_zero] at this
      have := congrArg (fromOriented R r gY V p U) hw'
      rwa [from_to, map_zero] at this
    have hz : ∀ z : RelCechH (orientationAlong R r (E := E) gY) U q, z = 0 := by
      intro z
      have hsh := orientationAlong_isSheaf R r (E := E) gY
      have hfg : fg (orientationAlong R r (E := E) gY) hVU q z = 0 := by
        let Wp : Opens (Y0 × ℝ) := ⟨{y | 0 < y.2}, isOpen_Ioi.preimage continuous_snd⟩
        haveI : MetrizableSpace ↥Wp := Topology.IsEmbedding.subtypeVal.metrizableSpace
        refine homotopy_inj R r g0 (punct X n) q Wp (fun y => show (0 : ℝ) < 1 from one_pos) _ ?_
        have hWU : ∀ w : ↥Wp, w.1 ∈ U := fun w => Or.inr (ne_of_gt w.2)
        have hid : gY.comp (ContinuousMap.id (Y0 × ℝ)) = gY := ContinuousMap.ext fun _ => rfl
        have efg : fg (orientationAlong R r (E := E) gY) hVU q z =
            opull R r (ContinuousMap.id (Y0 × ℝ)) hid (fun _ hx => hVU hx) q z := rfl
        have zU : opull R r (opensVal Wp) (g := gY) rfl (A := preOpen (opensVal Wp) U) (A' := U)
            (fun _ h => h) q z = 0 :=
          top_zero (A := preOpen (opensVal Wp) U) hWU q _
            (orientationAlong_isSheaf R r _) _
        have e1 := opull_opull R r (ContinuousMap.id (Y0 × ℝ)) (opensVal Wp) (g := gY) hid rfl
          (A := U) (A' := V) (A'' := preOpen (opensVal Wp) V) (fun _ hx => hVU hx)
          (fun _ h => h) q z
        have e2 := opull_opull R r (opensVal Wp) (ContinuousMap.id ↥Wp) (g := gY)
          (g'' := gY.comp (opensVal Wp)) rfl (ContinuousMap.ext fun _ => rfl)
          (A := U) (A' := preOpen (opensVal Wp) U) (A'' := preOpen (opensVal Wp) V)
          (fun _ h => h) (fun _ hx => hVU hx) q z
        rw [zU, map_zero] at e2
        change opull R r (opensVal Wp) (g := gY) rfl (A := preOpen (opensVal Wp) V) (A' := V)
          (fun _ h => h) q (fg (orientationAlong R r (E := E) gY) hVU q z) = 0
        rw [efg]
        exact e1.trans e2.symm
      have hq3 : q = 0 ∨ q = 1 ∨ ∃ k, q = k + 2 := by
        rcases q with _ | _ | k
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨k, rfl⟩)]
      rcases hq3 with h0 | h1 | ⟨k, h2⟩
      · subst h0
        exact triple_zero _ hsh hVU z hfg
      · subst h1
        refine triple_one _ hsh hVU (fun φ => ⟨0, ?_⟩) z hfg
        have hφ : gam (orientationAlong R r (E := E) gY) V U φ = 0 := hUV 0 (by omega) _
        have : φ = 0 := gam_inj V U hsh (hφ.trans (map_zero _).symm)
        rw [this, map_zero]
      · subst h2
        exact triple hVU k _ hsh (hUV (k + 1) (by omega)) z hfg
    -- transport to `X × ℝ^{n+1}`
    let h : C(Y0 × ℝ, X × (Fin (n + 1) → ℝ)) :=
      ⟨fun y => (y.1.1, (Fin.snoc y.1.2 y.2 : Fin (n + 1) → ℝ)), by
        refine (continuous_fst.comp continuous_fst).prod_mk (continuous_pi fun i => ?_)
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]
          exact continuous_snd
        · simp only [Fin.snoc_castSucc]
          exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)⟩
    let k : C(X × (Fin (n + 1) → ℝ), Y0 × ℝ) :=
      ⟨fun v => ((v.1, Fin.init v.2), v.2 (Fin.last n)),
        (continuous_fst.prod_mk (continuous_pi fun i =>
          (continuous_apply i.castSucc).comp continuous_snd)).prod_mk
          ((continuous_apply (Fin.last n)).comp continuous_snd)⟩
    refine opull_vanish R r h k (fun v => ?_) (g' := gY) (ContinuousMap.ext fun _ => rfl)
      (A' := U) (fun y hy => ?_) (fun v hv => ?_) q hz x
    · exact Prod.ext rfl (Fin.snoc_init_self v.2)
    · intro h0
      replace h0 : (Fin.snoc y.1.2 y.2 : Fin (n + 1) → ℝ) = 0 := h0
      rcases hy with hy | hy
      · apply hy
        have := congrArg (Fin.init (α := fun _ => ℝ)) h0
        rw [Fin.init_snoc] at this
        exact this
      · apply hy
        have := congrFun h0 (Fin.last n)
        rwa [Fin.snoc_last] at this
    · change Fin.init v.2 ≠ 0 ∨ v.2 (Fin.last n) ≠ 0
      by_contra hcon
      push_neg at hcon
      refine hv (funext fun i => ?_)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact hcon.2
      · exact congrFun hcon.1 i

/-! ## Open sets of `X × ℝ^n` -/

theorem open_vanish (n : ℕ) (X : Type) [TopologicalSpace X] [MetrizableSpace X] (g : C(X, B))
    (q : ℕ) (hq : q < n) :
    ∀ (T : Type) [TopologicalSpace T] [MetrizableSpace T] (j : C(T, X × (Fin n → ℝ)))
      (_ : Topology.IsOpenEmbedding j) (A : Opens T) (_ : ∀ t, t ∈ A ↔ (j t).2 ≠ 0)
      (g' : C(T, B)) (_ : (g.comp (pr1 X (Fin n → ℝ))).comp j = g')
      (x : RelCechH (orientationAlong R r (E := E) g') A q), x = 0 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro T _ _ j hj A hA g' hg' x
    have low : ∀ (W : Opens T), ∀ q' < q, ∀ y : OrientedH R r (E := E) g' A q' W, y = 0 := by
      intro W q' hq' y
      haveI : MetrizableSpace ↥W := Topology.IsEmbedding.subtypeVal.metrizableSpace
      exact ih q' hq' (by omega) ↥W (j.comp (opensVal W))
        (hj.comp W.2.isOpenEmbedding_subtypeVal) (preOpen (opensVal W) A) (fun t => hA t.1)
        (g'.comp (opensVal W)) (by rw [← hg']; rfl) y
    have cover : ∀ t : T, ∃ N : Opens T, t ∈ N ∧
        orientedRestrict R r (E := E) g' A q N x = 0 := by
      intro t
      by_cases ht : (j t).2 = 0
      swap
      · refine ⟨A, (hA t).2 ht, ?_⟩
        haveI : MetrizableSpace ↥A := Topology.IsEmbedding.subtypeVal.metrizableSpace
        exact top_zero (A := preOpen (opensVal A) A) (fun w => w.2) q _
          (orientationAlong_isSheaf R r _) _
      have hmem : ((j t).1, (0 : Fin n → ℝ)) ∈ Set.range j := ⟨t, Prod.ext rfl ht⟩
      obtain ⟨u, v, hu, hv, hau, h0v, hsub⟩ :=
        isOpen_prod_iff.1 hj.isOpen_range (j t).1 0 hmem
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 h0v
      let N : Opens T := ⟨j ⁻¹' (u ×ˢ Metric.ball 0 ε),
        (hu.prod Metric.isOpen_ball).preimage j.continuous⟩
      have htN : t ∈ N := by
        refine ⟨hau, ?_⟩
        rw [ht]
        exact Metric.mem_ball_self hε
      refine ⟨N, htN, ?_⟩
      haveI : MetrizableSpace ↥N := Topology.IsEmbedding.subtypeVal.metrizableSpace
      haveI : MetrizableSpace ↥u := Topology.IsEmbedding.subtypeVal.metrizableSpace
      let b := PartialHomeomorph.univBall (0 : Fin n → ℝ) ε
      have bsrc : ∀ w, w ∈ b.source := fun w => by
        rw [PartialHomeomorph.univBall_source]; trivial
      have btgt : b.target = Metric.ball 0 ε := PartialHomeomorph.univBall_target _ hε
      have bmem : ∀ w, b w ∈ Metric.ball (0 : Fin n → ℝ) ε := fun w =>
        btgt ▸ b.map_source (bsrc w)
      have b0 : b 0 = 0 := PartialHomeomorph.univBall_apply_zero _ _
      have bsb : ∀ w ∈ Metric.ball (0 : Fin n → ℝ) ε, b (b.symm w) = w := fun w hw =>
        b.right_inv (btgt ▸ hw)
      have bc : Continuous b := PartialHomeomorph.continuous_univBall _ _
      let e := Homeomorph.ofIsEmbedding j hj.isEmbedding
      have ej : ∀ y : Set.range j, j (e.symm y) = y.1 := fun y =>
        congrArg Subtype.val (e.apply_symm_apply y)
      have hin : ∀ z : ↥u × (Fin n → ℝ), (z.1.1, b z.2) ∈ Set.range j := fun z =>
        hsub ⟨z.1.2, hball (bmem _)⟩
      have jh : ∀ z : ↥u × (Fin n → ℝ), j (e.symm ⟨_, hin z⟩) = (z.1.1, b z.2) := fun z =>
        ej ⟨_, hin z⟩
      have hm : ∀ z, e.symm ⟨_, hin z⟩ ∈ N := fun z => by
        change j (e.symm ⟨_, hin z⟩) ∈ u ×ˢ Metric.ball 0 ε
        rw [jh]
        exact ⟨z.1.2, bmem _⟩
      have hc0 : Continuous fun z : ↥u × (Fin n → ℝ) => e.symm ⟨_, hin z⟩ :=
        e.symm.continuous.comp (((continuous_subtype_val.comp continuous_fst).prod_mk
          (bc.comp continuous_snd)).subtype_mk hin)
      let h : C(↥u × (Fin n → ℝ), ↥N) := ⟨fun z => ⟨_, hm z⟩, hc0.subtype_mk hm⟩
      have hjc : Continuous fun z : ↥N => j z.1 := j.continuous.comp continuous_subtype_val
      let k : C(↥N, ↥u × (Fin n → ℝ)) :=
        ⟨fun z => (⟨(j z.1).1, z.2.1⟩, b.symm (j z.1).2),
          ((continuous_fst.comp hjc).subtype_mk (fun z => z.2.1)).prod_mk
            (b.continuousOn_symm.comp_continuous (continuous_snd.comp hjc)
              (fun z => btgt ▸ z.2.2))⟩
      have hk : ∀ z : ↥N, h (k z) = z := by
        intro z
        refine Subtype.ext (hj.injective ?_)
        change j (e.symm ⟨_, hin (k z)⟩) = j z.1
        rw [jh]
        exact Prod.ext rfl (bsb _ z.2.2)
      refine opull_vanish R r h k hk (g := g'.comp (opensVal N))
        (g' := (g.comp (opensVal ⟨u, hu⟩)).comp (pr1 ↥u (Fin n → ℝ))) ?_ (A' := punct ↥u n)
        (fun z hz => ?_) (fun z hz => ?_) q
        (model R r n ↥u (g.comp (opensVal ⟨u, hu⟩)) q hq) _
      · refine ContinuousMap.ext fun z => ?_
        change g' (e.symm ⟨_, hin z⟩) = g z.1.1
        rw [← hg']
        change g (j (e.symm ⟨_, hin z⟩)).1 = g z.1.1
        rw [jh]
      · change e.symm ⟨_, hin z⟩ ∈ A
        rw [hA, jh]
        intro h0
        refine hz ?_
        have := congrArg b.symm (h0.trans b0.symm)
        rwa [b.left_inv (bsrc _), b.left_inv (bsrc _)] at this
      · have hz' : (j z.1).2 ≠ 0 := (hA z.1).1 hz
        intro h0
        refine hz' ?_
        have := bsb _ z.2.2
        rw [show b.symm (j z.1).2 = 0 from h0, b0] at this
        exact this.symm
    choose N hN hx using cover
    obtain ⟨t0, -, huniq⟩ := ThomClass.Sheaf.proved R B r E T g' A q T N (fun t => ⟨t, hN t⟩)
      (fun W _ _ q' hq' => ⟨fun a c => (low W q' hq' a).trans (low W q' hq' c).symm⟩)
      (fun _ => 0) (fun _ _ => by simp only [map_zero])
    exact (huniq x hx).trans (huniq 0 (fun _ => map_zero _)).symm

end Oriented

/-! ## The card statement -/

theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [MetrizableSpace B]
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (_hU : (U : Set B) ⊆ e.baseSet),
    ∀ (W : Opens (TotalSpace (VFC.Rn r) E)), W ≤ bundleOpen r (E := E) U → ∀ q < r,
      Subsingleton (OrientedH R r (E := E) (bundleProj r) (zeroComplement r) q W) := by
  intro R _ B _ r E _ _ _ _ _ _ _ e _ U hU W hW q hq
  suffices H : ∀ x : OrientedH R r (E := E) (bundleProj r) (zeroComplement r) q W, x = 0 from
    ⟨fun a b => (H a).trans (H b).symm⟩
  intro x
  haveI : MetrizableSpace ↥U := Topology.IsEmbedding.subtypeVal.metrizableSpace
  let g : C(↥U, B) := opensVal U
  let c : VFC.Rn r ≃L[ℝ] (Fin r → ℝ) := EuclideanSpace.equiv (Fin r) ℝ
  let m : C(↥U × (Fin r → ℝ), TotalSpace (VFC.Rn r) E) :=
    (trivialChart r e U hU).comp
      ⟨fun z => (z.1, c.symm z.2), continuous_fst.prod_mk (c.symm.continuous.comp continuous_snd)⟩
  let W' : Opens (↥U × (Fin r → ℝ)) := preOpen m W
  have hb : ∀ w : ↥W, w.1.proj ∈ e.baseSet := fun w => hU (hW w.2)
  have back : ∀ w : ↥W, m (⟨w.1.proj, hW w.2⟩, c (e w.1).2) = w.1 := by
    intro w
    change (⟨w.1.proj, e.symm w.1.proj (c.symm (c (e w.1).2))⟩ :
      TotalSpace (VFC.Rn r) E) = w.1
    rw [c.symm_apply_apply]
    exact congrArg (TotalSpace.mk w.1.proj) (e.symm_apply_apply_mk (hb w) w.1.2)
  let h : C(↥W', ↥W) := ⟨fun z => ⟨m z.1, z.2⟩,
    (m.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hec : Continuous fun w : ↥W => (e w.1).2 :=
    continuous_snd.comp (e.continuousOn.comp_continuous continuous_subtype_val
      fun w => e.mem_source.2 (hb w))
  have kmem : ∀ w : ↥W, ((⟨w.1.proj, hW w.2⟩ : ↥U), c (e w.1).2) ∈ W' := fun w => by
    change m _ ∈ W
    rw [back]
    exact w.2
  have kc : Continuous fun w : ↥W => ((⟨w.1.proj, hW w.2⟩ : ↥U), c (e w.1).2) :=
    (((bundleProj r (E := E)).continuous.comp continuous_subtype_val).subtype_mk
      (fun w => hW w.2)).prod_mk (c.continuous.comp hec)
  let k : C(↥W, ↥W') := ⟨fun w => ⟨(⟨w.1.proj, hW w.2⟩, c (e w.1).2), kmem w⟩,
    kc.subtype_mk kmem⟩
  have hkz : ∀ w : ↥W, h (k w) = w := fun w => Subtype.ext (back w)
  haveI : MetrizableSpace ↥W' := Topology.IsEmbedding.subtypeVal.metrizableSpace
  refine opull_vanish R r h k hkz (g := (bundleProj r (E := E)).comp (opensVal W))
    (g' := (g.comp (pr1 ↥U (Fin r → ℝ))).comp (opensVal W'))
    (ContinuousMap.ext fun _ => rfl) (A' := preOpen (opensVal W') (punct ↥U r))
    (fun z hz => ?_) (fun w hw => ?_) q
    (open_vanish R r r ↥U g q hq ↥W' (opensVal W') W'.2.isOpenEmbedding_subtypeVal
      (preOpen (opensVal W') (punct ↥U r)) (fun _ => Iff.rfl) _ rfl) x
  · change m z.1 ∈ zeroComplement r (E := E)
    refine trivialChart_maps r e U hU (z.1.1, c.symm z.1.2) ?_
    change c.symm z.1.2 ≠ 0
    exact fun h0 => hz (c.symm.map_eq_zero_iff.1 h0)
  · change c (e w.1).2 ≠ 0
    intro h0
    have h1 : (e w.1).2 = 0 := c.map_eq_zero_iff.1 h0
    exact hw ((e.continuousLinearEquivAt ℝ w.1.proj (hb w)).map_eq_zero_iff.1 h1)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish

end

import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Refine.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.OpenBasics.Proof

/-! Pardon §5.3, sheaf property of the lowest relative group: cochain-level tools.  Separation and
gluing over an arbitrary open set, componentwise maps of cochains, alternating lifts, and the
vanishing of relative Čech cohomology of a presheaf of arbitrary pointwise families. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Set
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]

/-! ### Separation and gluing -/

theorem sheaf_sep {F : HA.OpenModule R Z} (hF : HA.OpenSheafCondition F) (W : Opens Z)
    {κ : Type} (U : κ → Opens Z) (hle : ∀ a, U a ≤ W) (hcov : W ≤ ⨆ a, U a) (s t : F.obj W)
    (h : ∀ a, (F.res W (U a) (hle a)).hom s = (F.res W (U a) (hle a)).hom t) : s = t := by
  have hW : (⨆ a, U a) ≤ W := iSup_le hle
  obtain ⟨g, -, huniq⟩ := hF κ U (fun a => (F.res W (U a) (hle a)).hom s) (fun a b =>
    (F.res_res_apply (hle a) inf_le_left s).trans (F.res_res_apply (hle b) inf_le_right s).symm)
  have h1 : (F.res W (⨆ a, U a) hW).hom s = g :=
    huniq _ fun a => F.res_res_apply hW (le_iSup U a) s
  have h2 : (F.res W (⨆ a, U a) hW).hom t = g :=
    huniq _ fun a => (F.res_res_apply hW (le_iSup U a) t).trans (h a).symm
  have back : ∀ x : F.obj W,
      (F.res (⨆ a, U a) W hcov).hom ((F.res W (⨆ a, U a) hW).hom x) = x := fun x =>
    (F.res_res_apply hW hcov x).trans (F.res_self_apply _ x)
  rw [← back s, ← back t, h1, h2]

theorem sheaf_glue {F : HA.OpenModule R Z} (hF : HA.OpenSheafCondition F) (W : Opens Z)
    {κ : Type} (U : κ → Opens Z) (hle : ∀ a, U a ≤ W) (hcov : W ≤ ⨆ a, U a)
    (s : ∀ a, F.obj (U a))
    (h : ∀ a b, (F.res (U a) (U a ⊓ U b) inf_le_left).hom (s a) =
      (F.res (U b) (U a ⊓ U b) inf_le_right).hom (s b)) :
    ∃ g : F.obj W, ∀ a, (F.res W (U a) (hle a)).hom g = s a := by
  obtain ⟨g, hg, -⟩ := hF κ U s h
  exact ⟨(F.res (⨆ a, U a) W hcov).hom g, fun a =>
    (F.res_res_apply hcov (hle a) g).trans (hg a)⟩

/-! ### Componentwise maps of cochains -/

section Maps

variable {F G : HA.OpenModule R Z}

theorem app_res (i : F.Hom G) {U V : Opens Z} (h : V ≤ U) (x : F.obj U) :
    (i.app (op V)).hom ((F.res U V h).hom x) = (G.res U V h).hom ((i.app (op U)).hom x) :=
  HA.ModuleDiagram.hom_res_apply i h x

def cmap (i : F.Hom G) (V : HA.OpenCechCover Z) (p : ℕ) :
    HA.CechCochains F V p →ₗ[R] HA.CechCochains G V p where
  toFun c t := (i.app (op (HA.cechPatch V t))).hom (c t)
  map_add' c c' := funext fun t => map_add (i.app (op (HA.cechPatch V t))).hom (c t) (c' t)
  map_smul' r c := funext fun t => map_smul (i.app (op (HA.cechPatch V t))).hom r (c t)

theorem cmap_d (i : F.Hom G) (V : HA.OpenCechCover Z) (p : ℕ) (c : HA.CechCochains F V p) :
    HA.cechD G V p (cmap i V p c) = cmap i V (p + 1) (HA.cechD F V p c) := by
  funext t
  change ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (G.res _ _ (HA.cechPatch_le_comp V t k.succAbove)).hom
        ((i.app (op (HA.cechPatch V (t ∘ k.succAbove)))).hom (c (t ∘ k.succAbove))) =
    (i.app (op (HA.cechPatch V t))).hom (∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.res _ _ (HA.cechPatch_le_comp V t k.succAbove)).hom (c (t ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  exact congrArg _ (app_res i _ _).symm

theorem cmap_alt (i : F.Hom G) (V : HA.OpenCechCover Z) (p : ℕ) {c : HA.CechCochains F V p}
    (hc : c ∈ HA.cechAlt F V p) : cmap i V p c ∈ HA.cechAlt G V p := by
  refine ⟨fun t ht => ?_, fun σ t => ?_⟩
  · change (i.app _).hom (c t) = 0
    rw [hc.1 t ht, map_zero]
  · change (G.res _ _ _).hom ((i.app _).hom (c (t ∘ σ))) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (i.app _).hom (c t)
    exact (app_res i _ _).symm.trans ((congrArg _ (hc.2 σ t)).trans (map_zsmul _ _ _))

theorem cmap_van (i : F.Hom G) (V : HA.OpenCechCover Z) (S : Set V.ι) (p : ℕ)
    {c : HA.CechCochains F V p} (hc : c ∈ relVanishing F V S p) :
    cmap i V p c ∈ relVanishing G V S p := fun t ht => by
  change (i.app _).hom (c t) = 0
  rw [hc t ht, map_zero]

theorem cmap_inj (i : F.Hom G) (hi : ∀ U : Opens Z, Function.Injective (i.app (op U)).hom)
    (V : HA.OpenCechCover Z) (p : ℕ) : Function.Injective (cmap i V p) := fun a b h =>
  funext fun t => hi _ (congrFun h t)

end Maps

/-! ### Refinements over the identity -/

section Refine

variable {F G : HA.OpenModule R Z} {A : Opens Z} {V W : PairCover Z A} {p : ℕ}

theorem pull_apply (m : PairCoverMap (ContinuousMap.id Z) V W) (c : HA.CechCochains F V.cover p)
    (t : Fin (p + 1) → W.cover.ι) :
    m.pull (idCoeff F) p c t = (F.res (HA.cechPatch V.cover (m.toFun ∘ t))
      (HA.cechPatch W.cover t) (fun _ hx i => m.le _ (hx i))).hom (c (m.toFun ∘ t)) := rfl

theorem cmap_pull (i : F.Hom G) (m : PairCoverMap (ContinuousMap.id Z) V W)
    (c : HA.CechCochains F V.cover p) :
    m.pull (idCoeff G) p (cmap i V.cover p c) = cmap i W.cover p (m.pull (idCoeff F) p c) := by
  funext t
  exact (app_res i _ _).symm

theorem pull_d (m : PairCoverMap (ContinuousMap.id Z) V W) (c : HA.CechCochains F V.cover p) :
    HA.cechD F W.cover p (m.pull (idCoeff F) p c) =
      m.pull (idCoeff F) (p + 1) (HA.cechD F V.cover p c) :=
  pairPull_d _ _ _ _ _ _ p c

theorem pull_alt (m : PairCoverMap (ContinuousMap.id Z) V W) {c : HA.CechCochains F V.cover p}
    (hc : c ∈ HA.cechAlt F V.cover p) : m.pull (idCoeff F) p c ∈ HA.cechAlt F W.cover p :=
  pairPull_alt _ _ _ _ _ _ p c hc

/-! ### Linearity of classes -/

theorem relClass_add (c c' : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p)
    (hc' : c' ∈ relCocycles F V p) :
    relClass F A p V (c + c') (add_mem hc hc') = relClass F A p V c hc + relClass F A p V c' hc' :=
  congrArg Submodule.Quotient.mk (Subtype.ext (map_add (relIn F A p V) c c'))

theorem relClass_smul (r : R) (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p) :
    relClass F A p V (r • c) (Submodule.smul_mem _ r hc) = r • relClass F A p V c hc :=
  congrArg Submodule.Quotient.mk (Subtype.ext (map_smul (relIn F A p V) r c))

theorem relClass_congr {c c' : HA.CechCochains F V.cover p} (h : c = c')
    (hc : c ∈ relCocycles F V p) (hc' : c' ∈ relCocycles F V p) :
    relClass F A p V c hc = relClass F A p V c' hc' := by
  subst h
  rfl

theorem relClass_zero_of_cobound {c : HA.CechCochains F V.cover p} (hc : c ∈ relCocycles F V p)
    (h : c ∈ relCoboundaries F V p) : relClass F A p V c hc = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  change relIn F A p V c ∈ relB F A p
  exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem V ⟨c, h, rfl⟩)

theorem relClass_pull (m : PairCoverMap (ContinuousMap.id Z) V W)
    (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p) :
    relClass F A p W (m.pull (idCoeff F) p c) (m.pull_cocycles (idCoeff F) p c hc) =
      relClass F A p V c hc :=
  Euler.relClass_pull_id V W m c hc

end Refine

/-! ### Alternating lifts -/

theorem alt_lift {G Q : HA.OpenModule R Z} (π : G.Hom Q) {A : Opens Z} (V : PairCover Z A) (p : ℕ)
    (c : HA.CechCochains Q V.cover p) (hc : c ∈ HA.cechAlt Q V.cover p)
    (hv : c ∈ relVanishing Q V.cover V.sub p)
    (hr : ∀ t, ∃ g, (π.app (op (HA.cechPatch V.cover t))).hom g = c t) :
    ∃ b : HA.CechCochains G V.cover p, b ∈ HA.cechAlt G V.cover p ∧
      b ∈ relVanishing G V.cover V.sub p ∧ cmap π V.cover p b = c := by
  letI : LinearOrder V.cover.ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨β, hβ0, hβ⟩ : ∃ β : ∀ s : Fin (p + 1) → V.cover.ι, G.obj (HA.cechPatch V.cover s),
      (∀ s, c s = 0 → β s = 0) ∧ ∀ s, (π.app (op (HA.cechPatch V.cover s))).hom (β s) = c s := by
    refine ⟨fun s => if c s = 0 then 0 else (hr s).choose, fun s h => if_pos h, fun s => ?_⟩
    dsimp only
    split_ifs with h
    · rw [map_zero, h]
    · exact (hr s).choose_spec
  have tr : ∀ (s s' t : Fin (p + 1) → V.cover.ι) (_ : s = s')
      (h : HA.cechPatch V.cover t ≤ HA.cechPatch V.cover s)
      (h' : HA.cechPatch V.cover t ≤ HA.cechPatch V.cover s'),
      (G.res _ _ h).hom (β s) = (G.res _ _ h').hom (β s') := by
    intro s s' t e h h'
    subst e
    rfl
  obtain ⟨b, hbpos, hbneg⟩ : ∃ b : HA.CechCochains G V.cover p,
      (∀ t, Function.Injective t → b t = ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) •
        (G.res (HA.cechPatch V.cover (t ∘ Tuple.sort t)) (HA.cechPatch V.cover t)
          (HA.cechPatch_le_comp V.cover t _)).hom (β (t ∘ Tuple.sort t))) ∧
      ∀ t, ¬ Function.Injective t → b t = 0 :=
    ⟨fun t => if Function.Injective t then ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) •
        (G.res (HA.cechPatch V.cover (t ∘ Tuple.sort t)) (HA.cechPatch V.cover t)
          (HA.cechPatch_le_comp V.cover t _)).hom (β (t ∘ Tuple.sort t)) else 0,
      fun t ht => if_pos ht, fun t ht => if_neg ht⟩
  refine ⟨b, ⟨hbneg, fun σ t => ?_⟩, fun t ht => ?_, funext fun t => ?_⟩
  · by_cases ht : Function.Injective t
    · have htσ : Function.Injective (t ∘ σ) := ht.comp σ.injective
      have h1 : (t ∘ σ) ∘ Tuple.sort (t ∘ σ) = t ∘ Tuple.sort t :=
        Tuple.unique_monotone (f := t) (σ := σ * Tuple.sort (t ∘ σ)) (τ := Tuple.sort t)
          (Tuple.monotone_sort (t ∘ σ)) (Tuple.monotone_sort t)
      have h2 : σ * Tuple.sort (t ∘ σ) = Tuple.sort t :=
        Equiv.ext fun k => ht (congrFun h1 k)
      have h3 : Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort t) =
          Equiv.Perm.sign (Tuple.sort (t ∘ σ)) := by
        rw [← h2, map_mul, ← mul_assoc, Int.units_mul_self, one_mul]
      rw [hbpos (t ∘ σ) htσ, hbpos t ht, map_zsmul, smul_smul, ← Units.val_mul, h3]
      refine congrArg _ ?_
      exact (G.res_res_apply _ _ _).trans (tr _ _ _ h1 _ _)
    · have htσ : ¬ Function.Injective (t ∘ σ) := fun h => ht (fun x y hxy => by
        have := @h (σ.symm x) (σ.symm y) (by simpa using hxy)
        simpa using congrArg σ this)
      rw [hbneg _ htσ, hbneg _ ht, map_zero, smul_zero]
  · by_cases hinj : Function.Injective t
    · rw [hbpos _ hinj, hβ0 (t ∘ Tuple.sort t) (hv (t ∘ Tuple.sort t) (fun i => ht _)), map_zero, smul_zero]
    · exact hbneg _ hinj
  · change (π.app (op (HA.cechPatch V.cover t))).hom (b t) = c t
    by_cases hinj : Function.Injective t
    · have halt : (Q.res (HA.cechPatch V.cover (t ∘ Tuple.sort t)) (HA.cechPatch V.cover t)
          (HA.cechPatch_le_comp V.cover t _)).hom (c (t ∘ Tuple.sort t)) =
          ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) • c t := hc.2 (Tuple.sort t) t
      rw [hbpos _ hinj, map_zsmul, app_res, hβ, halt, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul]
    · rw [hbneg _ hinj, map_zero, hc.1 _ hinj]

/-! ### Presheaves of arbitrary pointwise families -/

/-- `G(U)` is the module of all families `∏_{x ∈ U} M x`, with the evident restrictions. -/
structure Discrete (G : HA.OpenModule R Z) where
  M : Z → Type
  [acg : ∀ x, AddCommGroup (M x)]
  [mod : ∀ x, Module R (M x)]
  ev : ∀ U : Opens Z, G.obj U ≃ₗ[R] (∀ x : U, M x.1)
  ev_res : ∀ (U V : Opens Z) (h : V ≤ U) (s : G.obj U) (x : V),
    ev V ((G.res U V h).hom s) x = ev U s ⟨x.1, h x.2⟩

attribute [instance] Discrete.acg Discrete.mod

namespace Discrete

variable {G : HA.OpenModule R Z} (D : Discrete G)

include D in
theorem isSheaf : HA.OpenSheafCondition G := by
  intro κ U s hs
  have cover : ∀ x : (⨆ a, U a : Opens Z), ∃ a, x.1 ∈ U a := fun x => Opens.mem_iSup.mp x.2
  choose a ha using cover
  have compat : ∀ (i j : κ) (x : Z) (hi : x ∈ U i) (hj : x ∈ U j),
      D.ev _ (s i) ⟨x, hi⟩ = D.ev _ (s j) ⟨x, hj⟩ := by
    intro i j x hi hj
    have h := congrArg (fun y => D.ev (U i ⊓ U j) y ⟨x, ⟨hi, hj⟩⟩) (hs i j)
    exact (D.ev_res _ _ inf_le_left (s i) ⟨x, ⟨hi, hj⟩⟩).symm.trans
      (h.trans (D.ev_res _ _ inf_le_right (s j) ⟨x, ⟨hi, hj⟩⟩))
  obtain ⟨t, ht⟩ : ∃ t : G.obj (⨆ a, U a), ∀ x, D.ev _ t x = D.ev _ (s (a x)) ⟨x.1, ha x⟩ :=
    ⟨(D.ev _).symm (fun x => D.ev _ (s (a x)) ⟨x.1, ha x⟩), fun x => by
      rw [LinearEquiv.apply_symm_apply]⟩
  refine ⟨t, fun j => ?_, fun t' ht' => ?_⟩
  · apply (D.ev _).injective
    funext x
    change D.ev _ ((G.res _ _ (le_iSup U j)).hom t) x = D.ev _ (s j) x
    rw [D.ev_res, ht]
    exact compat _ _ _ _ _
  · apply (D.ev _).injective
    funext x
    rw [ht, ← ht' (a x)]
    exact (D.ev_res _ _ (le_iSup U (a x)) t' ⟨x.1, ha x⟩).symm

include D in
/-- Sections vanishing on `A` extend: extend by zero. -/
theorem extend (A : Opens Z) {W W' : Opens Z} (h : W' ≤ W) (s : G.obj W')
    (hs : (G.res W' (W' ⊓ A) inf_le_left).hom s = 0) :
    ∃ t : G.obj W, (G.res W (W ⊓ A) inf_le_left).hom t = 0 ∧ (G.res W W' h).hom t = s := by
  obtain ⟨t, ht⟩ : ∃ t : G.obj W, ∀ x : W,
      D.ev _ t x = if hx : x.1 ∈ W' then D.ev _ s ⟨x.1, hx⟩ else 0 :=
    ⟨(D.ev _).symm (fun x => if hx : x.1 ∈ W' then D.ev _ s ⟨x.1, hx⟩ else 0), fun x => by
      rw [LinearEquiv.apply_symm_apply]⟩
  refine ⟨t, ?_, ?_⟩
  · apply (D.ev _).injective
    rw [map_zero]
    funext x
    rw [D.ev_res, ht]
    change _ = (0 : D.M x.1)
    split_ifs with hx
    · have h0 := congrArg (fun y => D.ev (W' ⊓ A) y ⟨x.1, ⟨hx, x.2.2⟩⟩) hs
      simp only [map_zero, Pi.zero_apply] at h0
      exact (D.ev_res _ _ inf_le_left s ⟨x.1, ⟨hx, x.2.2⟩⟩).symm.trans h0
    · rfl
  · apply (D.ev _).injective
    funext x
    rw [D.ev_res, ht, dif_pos x.2]

theorem ev_cechD (V : HA.OpenCechCover Z) (p : ℕ) (c : HA.CechCochains G V p)
    (t : Fin (p + 2) → V.ι) (x : HA.cechPatch V t) :
    D.ev _ (HA.cechD G V p c t) x = ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      D.ev _ (c (t ∘ i.succAbove)) ⟨x.1, HA.cechPatch_le_comp V t i.succAbove x.2⟩ := by
  change D.ev _ (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (G.res _ _ (HA.cechPatch_le_comp V t i.succAbove)).hom (c (t ∘ i.succAbove))) x = _
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Pi.smul_apply, D.ev_res]

include D in
/-- Every relative cocycle of positive degree is a relative coboundary on the same pair cover. -/
theorem cocycle_coboundary {A : Opens Z} (V : PairCover Z A) (n : ℕ)
    (z : HA.CechCochains G V.cover (n + 1)) (hz : z ∈ relCocycles G V (n + 1)) :
    z ∈ relCoboundaries G V (n + 1) := by
  obtain ⟨⟨halt, hd⟩, hvan⟩ := hz
  have hi : ∀ x : Z, ∃ i, x ∈ V.cover.set i ∧ (x ∈ A → i ∈ V.sub) := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨a, ha, hxa⟩ := V.sub_covers x hx
      exact ⟨a, hxa, fun _ => ha⟩
    · obtain ⟨a, ha⟩ := V.cover.covers x
      exact ⟨a, ha, fun h => absurd h hx⟩
  choose ix hix hsub using hi
  have hmem : ∀ (m : ℕ) (x : Z) (s : Fin m → V.cover.ι), x ∈ HA.cechPatch V.cover s →
      x ∈ HA.cechPatch V.cover (Fin.cons (ix x) s : Fin (m + 1) → V.cover.ι) := by
    intro m x s hs k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa using hix x
    · simpa using hs j
  obtain ⟨E, hEpos, hEneg⟩ : ∃ E : ∀ (x : Z), (Fin (n + 2) → V.cover.ι) → D.M x,
      (∀ x u (h : x ∈ HA.cechPatch V.cover u), E x u = D.ev _ (z u) ⟨x, h⟩) ∧
      ∀ x u, x ∉ HA.cechPatch V.cover u → E x u = 0 :=
    ⟨fun x u => if h : x ∈ HA.cechPatch V.cover u then D.ev _ (z u) ⟨x, h⟩ else 0,
      fun x u h => dif_pos h, fun x u h => dif_neg h⟩
  have E0 : ∀ x u, z u = 0 → E x u = 0 := by
    intro x u h
    by_cases hx : x ∈ HA.cechPatch V.cover u
    · rw [hEpos x u hx, h, map_zero]
      rfl
    · exact hEneg x u hx
  have Eperm : ∀ (x : Z) (u : Fin (n + 2) → V.cover.ι) (τ : Equiv.Perm (Fin (n + 2))),
      E x (u ∘ τ) = ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • E x u := by
    intro x u τ
    by_cases hx : x ∈ HA.cechPatch V.cover u
    · have hx' : x ∈ HA.cechPatch V.cover (u ∘ τ) := HA.cechPatch_le_comp V.cover u τ hx
      have h := congrArg (fun y => D.ev (HA.cechPatch V.cover u) y ⟨x, hx⟩) (halt.2 τ u)
      simp only [map_zsmul, Pi.smul_apply] at h
      rw [hEpos x u hx, hEpos x _ hx']
      exact (D.ev_res _ _ _ _ _).symm.trans h
    · have hx' : x ∉ HA.cechPatch V.cover (u ∘ τ) := fun h => hx fun i => by
        simpa using h (τ.symm i)
      rw [hEneg x u hx, hEneg x _ hx', smul_zero]
  obtain ⟨h, hev⟩ : ∃ h : HA.CechCochains G V.cover n, ∀ s (y : HA.cechPatch V.cover s),
      D.ev _ (h s) y = E y.1 (Fin.cons (ix y.1) s) :=
    ⟨fun s => (D.ev _).symm (fun y => E y.1 (Fin.cons (ix y.1) s)), fun s y => by
      rw [LinearEquiv.apply_symm_apply]⟩
  refine ⟨h, ⟨⟨fun s hs => ?_, fun σ s => ?_⟩, fun s hs => ?_⟩, funext fun t => ?_⟩
  · apply (D.ev _).injective
    rw [map_zero]
    funext y
    rw [hev]
    refine E0 _ _ (halt.1 _ fun hinj => hs fun a b hab => ?_)
    have := @hinj a.succ b.succ (by simpa using hab)
    exact Fin.succ_injective _ this
  · apply (D.ev _).injective
    funext y
    rw [D.ev_res, hev, map_zsmul, Pi.smul_apply, hev]
    have e : (Fin.cons (ix y.1) (s ∘ σ) : Fin (n + 2) → V.cover.ι) =
        (Fin.cons (ix y.1) s : Fin (n + 2) → V.cover.ι) ∘
          (Equiv.Perm.decomposeFin.symm (0, σ)) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp
      · simp [Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [e, Eperm, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
  · apply (D.ev _).injective
    rw [map_zero]
    funext y
    rw [hev]
    have hyA : y.1 ∈ A := V.sub_le (s 0) (hs 0) (y.2 0)
    refine E0 _ _ (hvan _ fun k => ?_)
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa using hsub y.1 hyA
    · simpa using hs j
  · apply (D.ev _).injective
    funext x
    rw [D.ev_cechD]
    have hxu : x.1 ∈ HA.cechPatch V.cover (Fin.cons (ix x.1) t : Fin (n + 3) → V.cover.ι) :=
      hmem _ x.1 t x.2
    have h0 := congrArg (fun c => D.ev _ (c (Fin.cons (ix x.1) t)) ⟨x.1, hxu⟩)
      (show HA.cechD G V.cover (n + 1) z = 0 from hd)
    simp only [Pi.zero_apply, map_zero] at h0
    rw [D.ev_cechD] at h0
    have h1 : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
        E x.1 ((Fin.cons (ix x.1) t : Fin (n + 3) → V.cover.ι) ∘ k.succAbove) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h0
      rw [hEpos]
    have f0 : (Fin.cons (ix x.1) t : Fin (n + 3) → V.cover.ι) ∘ (0 : Fin (n + 3)).succAbove = t := by
      funext l
      simp
    have fs : ∀ j : Fin (n + 2),
        (Fin.cons (ix x.1) t : Fin (n + 3) → V.cover.ι) ∘ j.succ.succAbove =
          (Fin.cons (ix x.1) (t ∘ j.succAbove) : Fin (n + 2) → V.cover.ι) := by
      intro j
      funext l
      refine Fin.cases ?_ (fun m => ?_) l
      · simp
      · simp [Fin.succ_succAbove_succ]
    rw [Fin.sum_univ_succ, f0] at h1
    simp only [fs, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_smul, Finset.sum_neg_distrib] at h1
    rw [add_neg_eq_zero] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h1.symm.trans (hEpos _ _ x.2))
    rw [hev]

end Discrete

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

end

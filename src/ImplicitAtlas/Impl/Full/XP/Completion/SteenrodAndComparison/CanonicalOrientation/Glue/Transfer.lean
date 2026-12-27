import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Basic
import ImplicitAtlas.Impl.Full.HA.PointCrossAssoc.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonModel

/-! Transfer of a framing class along a normal model: the homological step behind the
compatibility of the canonical comparison with `ψ_{IJ}`. -/

noncomputable section
open CategoryTheory TopologicalSpace
open scoped TensorProduct Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Full.GA.Impl.ComparisonModel (cm_pointTransport_incl)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply pointMap_homotopy pointMap_id pointMap_congr)

variable (R : Type) [CommRing R]

section Casts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem castH_castH (x : X) {a b c : ℕ} (h : a = b) (h' : b = c) (v : HA.pointH R x a) :
    castH R x h' (castH R x h v) = castH R x (h.trans h') v := by
  subst h h'
  rfl

theorem castH_self (x : X) {a : ℕ} (h : a = a) (v : HA.pointH R x a) : castH R x h v = v := rfl

theorem pointMap_castH (x : X) (y : Y) {a b : ℕ} (h : a = b) (f : C(X, Y))
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (v : HA.pointH R x a) :
    HA.pointMap R x y b f hf (castH R x h v) = castH R y h (HA.pointMap R x y a f hf v) := by
  subst h
  rfl

theorem cross_castH_left (l : HA.RelativeShuffleLeibniz R) (x : X) (y : Y) {p p' : ℕ} (h : p = p')
    (q : ℕ) (a : HA.pointH R x p) (b : HA.pointH R y q) :
    HA.pointCross R l x y p' q (castH R x h a ⊗ₜ[R] b) =
      castH R (x, y) (congrArg (· + q) h) (HA.pointCross R l x y p q (a ⊗ₜ[R] b)) := by
  subst h
  rfl

theorem cross_assoc (l : HA.RelativeShuffleLeibniz R) {Z : Type} [TopologicalSpace Z] (x : X)
    (y : Y) (z : Z) (p q r : ℕ) (a : HA.pointH R x p) (b : HA.pointH R y q) (c : HA.pointH R z r)
    (α : C((X × Y) × Z, X × (Y × Z))) (hαeq : ∀ w, α w = (w.1.1, (w.1.2, w.2)))
    (hα : Set.MapsTo α {((x, y), z)}ᶜ {(x, (y, z))}ᶜ) :
    HA.pointMap R ((x, y), z) (x, (y, z)) (p + q + r) α hα
        (HA.pointCross R l (x, y) z (p + q) r (HA.pointCross R l x y p q (a ⊗ₜ[R] b) ⊗ₜ[R] c)) =
      castH R (x, (y, z)) (Nat.add_assoc p q r).symm
        (HA.pointCross R l x (y, z) p (q + r) (a ⊗ₜ[R] HA.pointCross R l y z q r (b ⊗ₜ[R] c))) := by
  rw [castH_apply]
  exact ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.pointCross_assoc R l x y z p q r a b c α hαeq hα

/-- The inverse of the point product, read through the identity map along the equality of
base points. -/
theorem map_id_cross (l : HA.RelativeShuffleLeibniz R) (w : X × Y) (x : X) (y : Y)
    (hw : w = (x, y)) (g m n : ℕ) (hg : g = m + n)
    (hb : Function.Bijective (HA.pointCross R l x y m n))
    (hm : Set.MapsTo (ContinuousMap.id (X × Y)) {(x, y)}ᶜ {w}ᶜ) (a : HA.pointH R x m)
    (b : HA.pointH R y n) :
    HA.pointMap R (x, y) w g (ContinuousMap.id _) hm
        (castH R (x, y) hg.symm (HA.pointCross R l x y m n (a ⊗ₜ[R] b))) =
      (GA.NormalProduct.inverseCross R l w x y hw g m n hg hb).symm (a ⊗ₜ[R] b) := by
  subst hw hg
  exact pointMap_id R _ _ _ _

end Casts

section Transfer
variable (l : HA.RelativeShuffleLeibniz R) (exc : HA.PointExcision R)
  {P Q Y Z N EI EJ : Type} [TopologicalSpace P] [T2Space P]
  [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [ContinuousAdd Q] [ContinuousSMul ℝ Q]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
  [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [T2Space N]
  [AddCommGroup EI] [Module ℝ EI] [TopologicalSpace EI]
  [AddCommGroup EJ] [Module ℝ EJ] [TopologicalSpace EJ] [ContinuousAdd EJ] [ContinuousSMul ℝ EJ]

set_option maxHeartbeats 1600000 in
theorem transfer_class (p0 : P) (y0 : Y) (z0 : Z)
    (c : PartialHomeomorph Z (Y × N)) (hz0 : z0 ∈ c.source) (hc : c z0 = (y0, 0))
    (coords : EJ ≃ₜ EI × N) (hc0 : coords 0 = (0, 0))
    (hadd : ∀ u v, (coords (u + v)).2 = (coords u).2 + (coords v).2)
    (hsmul : ∀ (s : ℝ) u, (coords (s • u)).2 = s • (coords u).2)
    (MI : Opens (P × Y)) (MJ : Opens (P × Z)) (hyM : (p0, y0) ∈ MI) (hzM : (p0, z0) ∈ MJ)
    (χI : C(MI, Q × EI)) (χJ : C(MJ, Q × EJ)) (hχIinj : Function.Injective χI)
    (hχI0 : χI ⟨(p0, y0), hyM⟩ = (0, 0))
    (hnormal : ∀ (m : MJ) (w : Y) (b : N), (w, b) ∈ c.target → m.val.2 = c.symm (w, b) →
      (coords (χJ m).2).2 = b)
    (hslice : ∀ (mI : MI) (mJ : MJ), mJ.val.1 = mI.val.1 → (mI.val.2, (0 : N)) ∈ c.target →
      mJ.val.2 = c.symm (mI.val.2, 0) →
      χJ mJ = ((χI mI).1, coords.symm ((χI mI).2, 0)))
    (ιI : C(MI, P × Y)) (hιI : ∀ m, ιI m = m.val) (ιJ : C(MJ, P × Z)) (hιJ : ∀ m, ιJ m = m.val)
    (mιI : Set.MapsTo ιI {(⟨(p0, y0), hyM⟩ : MI)}ᶜ {(p0, y0)}ᶜ)
    (mχI : Set.MapsTo χI {(⟨(p0, y0), hyM⟩ : MI)}ᶜ {((0 : Q), (0 : EI))}ᶜ)
    (mιJ : Set.MapsTo ιJ {(⟨(p0, z0), hzM⟩ : MJ)}ᶜ {(p0, z0)}ᶜ)
    (mχJ : Set.MapsTo χJ {(⟨(p0, z0), hzM⟩ : MJ)}ᶜ {((0 : Q), (0 : EJ))}ᶜ)
    (r n d e f g g' : ℕ) (hg : g = d + f) (hg' : g' = e + f)
    (hb : Function.Bijective (HA.pointCross R l y0 (0 : N) d f))
    (hb' : Function.Bijective (HA.pointCross R l (0 : EI) (0 : N) e f))
    (h2 : n + e = r + d) (h1' : r + g = r + d + f) (h2' : n + g' = r + d + f)
    (a : HA.pointH R (⟨(p0, y0), hyM⟩ : MI) (r + d)) (ε : HA.pointH R p0 r)
    (φ : HA.pointH R y0 d) (η : HA.pointH R (0 : Q) n) (wI : HA.pointH R (0 : EI) e)
    (wN : HA.pointH R (0 : N) f)
    (hIι : HA.pointMap R _ (p0, y0) (r + d) ιI mιI a =
      HA.pointCross R l p0 y0 r d (ε ⊗ₜ[R] φ))
    (hIχ : HA.pointMap R _ ((0 : Q), (0 : EI)) (r + d) χI mχI a =
      castH R ((0 : Q), (0 : EI)) h2 (HA.pointCross R l (0 : Q) (0 : EI) n e (η ⊗ₜ[R] wI))) :
    ∃ aJ : HA.pointH R (⟨(p0, z0), hzM⟩ : MJ) (r + d + f),
      HA.pointMap R _ (p0, z0) (r + d + f) ιJ mιJ aJ =
        castH R (p0, z0) h1' (HA.pointCross R l p0 z0 r g (ε ⊗ₜ[R]
          (HA.pointTransport R exc c z0 hz0 g).symm
            ((GA.NormalProduct.inverseCross R l (c z0) y0 0 hc g d f hg hb).symm
              (φ ⊗ₜ[R] wN)))) ∧
      HA.pointMap R _ ((0 : Q), (0 : EJ)) (r + d + f) χJ mχJ aJ =
        castH R ((0 : Q), (0 : EJ)) h2' (HA.pointCross R l (0 : Q) (0 : EJ) n g' (η ⊗ₜ[R]
          (HA.pointHomeomorph R coords 0 g').symm
            ((GA.NormalProduct.inverseCross R l (coords 0) 0 0 hc0 g' e f hg' hb').symm
              (wI ⊗ₜ[R] wN)))) := by
  classical
  subst hg hg'
  have hyt : (y0, (0 : N)) ∈ c.target := hc ▸ c.map_source hz0
  have hsz : c.symm (y0, 0) = z0 := by rw [← hc, c.left_inv hz0]
  let m0 : MI := ⟨(p0, y0), hyM⟩
  let A : Set (MI × N) := {q | (q.1.val.2, q.2) ∈ c.target}
  have hpair : Continuous fun q : MI × N => (q.1.val.2, q.2) :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prod_mk continuous_snd
  have hA : IsOpen A := c.open_target.preimage hpair
  let gm : MI × N → P × Z := fun q => (q.1.val.1, c.symm (q.1.val.2, q.2))
  have hgm : ContinuousOn gm A :=
    ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).continuousOn.prod
      (c.continuousOn_symm.comp hpair.continuousOn fun _ h => h)
  let D : Opens (MI × N) := ⟨A ∩ gm ⁻¹' (MJ : Set (P × Z)), hgm.isOpen_inter_preimage hA MJ.2⟩
  have hd0 : (m0, (0 : N)) ∈ D := by
    refine ⟨hyt, ?_⟩
    show (p0, c.symm (y0, 0)) ∈ MJ
    rw [hsz]
    exact hzM
  let d0 : D := ⟨(m0, 0), hd0⟩
  let Θ : C(D, MJ) := ⟨fun q => ⟨gm q.val, q.2.2⟩,
    Continuous.subtype_mk (hgm.comp_continuous continuous_subtype_val fun q => q.2.1) _⟩
  have hΘinj : Function.Injective Θ := by
    intro q q' h
    have h1 : gm q.val = gm q'.val := congrArg Subtype.val h
    have h3 : (q.val.1.val.2, q.val.2) = (q'.val.1.val.2, q'.val.2) :=
      c.symm.injOn q.2.1 q'.2.1 (Prod.ext_iff.1 h1).2
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (Prod.ext (Prod.ext_iff.1 h1).1 (Prod.ext_iff.1 h3).1))
      (Prod.ext_iff.1 h3).2
  have hΘ0 : Θ d0 = ⟨(p0, z0), hzM⟩ := Subtype.ext (Prod.ext rfl hsz)
  have mΘ := mapsTo_punctured Θ hΘinj d0 _ hΘ0
  obtain ⟨ν, hν⟩ := (exc (MI × N) D D.2 (m0, 0) hd0 (r + d + f)).2
    (HA.pointCross R l m0 (0 : N) (r + d) f (a ⊗ₜ[R] wN))
  refine ⟨HA.pointMap R d0 _ (r + d + f) Θ mΘ ν, ?_, ?_⟩
  · -- the framing class over `J`
    let σ : C(c.target, Z) := ⟨fun t => c.symm t.val,
      c.continuousOn_symm.comp_continuous continuous_subtype_val fun t => t.2⟩
    let t0 : c.target := ⟨(y0, 0), hyt⟩
    have hσinj : Function.Injective σ := fun t t' h =>
      Subtype.ext (c.symm.injOn t.2 t'.2 h)
    have mσ := mapsTo_punctured σ hσinj t0 z0 hsz
    obtain ⟨γ, hγ⟩ := (exc (Y × N) c.target c.open_target (y0, 0) hyt (d + f)).2
      (HA.pointCross R l y0 (0 : N) d f (φ ⊗ₜ[R] wN))
    let Φ : C(D, P × c.target) := ⟨fun q => (q.val.1.val.1, ⟨(q.val.1.val.2, q.val.2), q.2.1⟩),
      (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).comp
        continuous_subtype_val).prod_mk
        (Continuous.subtype_mk (hpair.comp continuous_subtype_val) _)⟩
    have hΦinj : Function.Injective Φ := by
      intro q q' h
      have h1 := (Prod.ext_iff.1 h).1
      have h3 : (q.val.1.val.2, q.val.2) = (q'.val.1.val.2, q'.val.2) :=
        congrArg Subtype.val (Prod.ext_iff.1 h).2
      apply Subtype.ext
      exact Prod.ext (Subtype.ext (Prod.ext h1 (Prod.ext_iff.1 h3).1)) (Prod.ext_iff.1 h3).2
    have mΦ := mapsTo_punctured Φ hΦinj d0 (p0, t0) rfl
    let ρ : C(P × c.target, P × Z) := (ContinuousMap.id P).prodMap σ
    have hρinj : Function.Injective ρ := Function.injective_id.prodMap hσinj
    have mρ := mapsTo_punctured ρ hρinj (p0, t0) (p0, z0) (Prod.ext rfl hsz)
    let vt : C(c.target, Y × N) := ⟨Subtype.val, continuous_subtype_val⟩
    have mvt := mapsTo_punctured vt Subtype.val_injective t0 (y0, 0) rfl
    let κ : C(P × c.target, P × (Y × N)) := (ContinuousMap.id P).prodMap vt
    have hκ : Topology.IsOpenEmbedding κ :=
      (Homeomorph.refl P).isOpenEmbedding.prodMap c.open_target.isOpenEmbedding_subtypeVal
    have mκ := mapsTo_punctured κ hκ.injective (p0, t0) (p0, (y0, (0 : N))) rfl
    let vD : C(D, MI × N) := ⟨Subtype.val, continuous_subtype_val⟩
    have mvD := mapsTo_punctured vD Subtype.val_injective d0 (m0, 0) rfl
    let κI : C(MI × N, (P × Y) × N) := ιI.prodMap (ContinuousMap.id N)
    have hιIinj : Function.Injective ιI := fun m m' h => by
      rw [hιI, hιI] at h
      exact Subtype.ext h
    have mκI := mapsTo_punctured κI (hιIinj.prodMap Function.injective_id) (m0, (0 : N))
      ((p0, y0), 0) (Prod.ext (hιI m0) rfl)
    let α : C((P × Y) × N, P × (Y × N)) := ⟨fun w => (w.1.1, (w.1.2, w.2)),
      (continuous_fst.comp continuous_fst).prod_mk
        ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩
    have mα : Set.MapsTo α {((p0, y0), (0 : N))}ᶜ {(p0, (y0, (0 : N)))}ᶜ :=
      mapsTo_punctured α (Equiv.prodAssoc P Y N).injective _ _ rfl
    have midN : Set.MapsTo (ContinuousMap.id N) {(0 : N)}ᶜ {(0 : N)}ᶜ := fun _ h => h
    have midP : Set.MapsTo (ContinuousMap.id P) {p0}ᶜ {p0}ᶜ := fun _ h => h
    have hD : HA.pointMap R d0 (m0, (0 : N)) (r + d + f) vD mvD ν =
        HA.pointCross R l m0 (0 : N) (r + d) f (a ⊗ₜ[R] wN) := hν
    have hΦ : HA.pointMap R d0 (p0, t0) (r + d + f) Φ mΦ ν =
        castH R (p0, t0) (Nat.add_assoc r d f).symm
          (HA.pointCross R l p0 t0 r (d + f) (ε ⊗ₜ[R] γ)) := by
      apply (pointMap_bijective R κ hκ (p0, t0) (p0, (y0, (0 : N))) rfl _ mκ).1
      have hcomp : ∀ q, (κ.comp Φ) q = ((α.comp κI).comp vD) q := fun q => by
        show (q.val.1.val.1, (q.val.1.val.2, q.val.2)) =
          ((ιI q.val.1).1, ((ιI q.val.1).2, q.val.2))
        rw [hιI]
      rw [← pointMap_comp R d0 (p0, t0) (p0, (y0, (0 : N))) _ Φ κ mΦ mκ,
        pointMap_congr R _ _ _ _ _ hcomp _ (mα.comp (mκI.comp mvD)),
        pointMap_comp R d0 (m0, (0 : N)) (p0, (y0, (0 : N))) _ vD (α.comp κI) mvD (mα.comp mκI),
        hD,
        pointMap_comp R (m0, (0 : N)) ((p0, y0), 0) (p0, (y0, (0 : N))) _ κI α mκI mα,
        pointCross_natural R l m0 (0 : N) (p0, y0) (0 : N) ιI (ContinuousMap.id N) mιI midN mκI
          (r + d) f a wN, hIι, pointMap_id R (0 : N) f midN wN,
        cross_assoc R l p0 y0 (0 : N) r d f ε φ wN α (fun _ => rfl) mα, pointMap_castH]
      congr 1
      have h1 := pointCross_natural R l p0 t0 p0 (y0, (0 : N)) (ContinuousMap.id P) vt midP mvt
        mκ r (d + f) ε γ
      rw [pointMap_id R p0 r midP ε] at h1
      rw [show HA.pointMap R t0 (y0, (0 : N)) (d + f) vt mvt γ =
        HA.pointCross R l y0 (0 : N) d f (φ ⊗ₜ[R] wN) from hγ] at h1
      exact h1.symm
    have hcomp : ∀ q, (ιJ.comp Θ) q = (ρ.comp Φ) q := fun q => by
      show ιJ (Θ q) = gm q.val
      rw [hιJ]
      rfl
    have hσγ : HA.pointMap R t0 z0 (d + f) σ mσ γ =
        (HA.pointTransport R exc c z0 hz0 (d + f)).symm
          ((GA.NormalProduct.inverseCross R l (c z0) y0 0 hc (d + f) d f rfl hb).symm
            (φ ⊗ₜ[R] wN)) := by
      rw [LinearEquiv.eq_symm_apply]
      let τ : C(c.target, c.source) := ⟨fun t => ⟨c.symm t.val, c.map_target t.2⟩,
        Continuous.subtype_mk σ.continuous _⟩
      have hτinj : Function.Injective τ := fun t t' h => hσinj (congrArg Subtype.val h)
      let s0 : c.source := ⟨z0, hz0⟩
      have mτ := mapsTo_punctured τ hτinj t0 s0 (Subtype.ext hsz)
      let vs : C(c.source, Z) := ⟨Subtype.val, continuous_subtype_val⟩
      have mvs := mapsTo_punctured vs Subtype.val_injective s0 z0 rfl
      let fc : C(c.source, Y × N) := ⟨fun w => c w.val,
        c.continuousOn.comp_continuous continuous_subtype_val fun w => w.2⟩
      have hfcinj : Function.Injective fc := fun w w' h => Subtype.ext (c.injOn w.2 w'.2 h)
      have mfc := mapsTo_punctured fc hfcinj s0 (c z0) rfl
      have h1 : HA.pointMap R t0 z0 (d + f) σ mσ γ =
          HA.pointInclusion R c.source z0 hz0 (d + f) (HA.pointMap R t0 s0 (d + f) τ mτ γ) :=
        pointMap_comp R t0 s0 z0 (d + f) τ vs mτ mvs γ
      rw [h1, cm_pointTransport_incl R exc c z0 hz0 (d + f) c.source subset_rfl hz0 _ fc
        (fun _ => rfl) mfc, ← pointMap_comp R t0 s0 (c z0) (d + f) τ fc mτ mfc]
      have mid : Set.MapsTo (ContinuousMap.id (Y × N)) {(y0, (0 : N))}ᶜ {c z0}ᶜ :=
        mapsTo_punctured _ Function.injective_id _ _ hc.symm
      have h2 : ∀ t, (fc.comp τ) t = ((ContinuousMap.id (Y × N)).comp vt) t := fun t =>
        c.right_inv t.2
      rw [pointMap_congr R t0 (c z0) (d + f) _ _ h2 _ (mid.comp mvt),
        pointMap_comp R t0 (y0, (0 : N)) (c z0) (d + f) vt _ mvt mid,
        show HA.pointMap R t0 (y0, (0 : N)) (d + f) vt mvt γ =
          HA.pointCross R l y0 (0 : N) d f (φ ⊗ₜ[R] wN) from hγ]
      exact map_id_cross R l (c z0) y0 0 hc (d + f) d f rfl hb mid φ wN
    rw [← pointMap_comp R d0 (⟨(p0, z0), hzM⟩ : MJ) (p0, z0) _ Θ ιJ mΘ mιJ,
      pointMap_congr R _ _ _ _ _ hcomp _ (mρ.comp mΦ),
      pointMap_comp R d0 (p0, t0) (p0, z0) _ Φ ρ mΦ mρ, hΦ, pointMap_castH,
      pointCross_natural R l p0 t0 p0 z0 (ContinuousMap.id P) σ midP mσ mρ r (d + f) ε γ,
      pointMap_id R p0 r midP ε, hσγ]
  · -- the base frame over `J`
    let F0 : C(D, Q × EJ) := χJ.comp Θ
    let βm : C((Q × EI) × N, Q × EJ) := ⟨fun t => (t.1.1, coords.symm (t.1.2, t.2)),
      (continuous_fst.comp continuous_fst).prod_mk
        (coords.symm.continuous.comp
          ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))⟩
    let vD : C(D, MI × N) := ⟨Subtype.val, continuous_subtype_val⟩
    let κI : C(MI × N, (Q × EI) × N) := χI.prodMap (ContinuousMap.id N)
    let F1 : C(D, Q × EJ) := (βm.comp κI).comp vD
    have hcs : coords.symm (0, 0) = 0 := by rw [← hc0, coords.symm_apply_apply]
    have hβinj : Function.Injective βm := by
      intro t t' h
      have h1 := (Prod.ext_iff.1 h).1
      have h3 := coords.symm.injective (Prod.ext_iff.1 h).2
      exact Prod.ext (Prod.ext h1 (Prod.ext_iff.1 h3).1) (Prod.ext_iff.1 h3).2
    have hF1inj : Function.Injective F1 := fun q q' h =>
      Subtype.ext ((hχIinj.prodMap Function.injective_id) (hβinj h))
    have hF10 : F1 d0 = (0, 0) := by
      show ((χI m0).1, coords.symm ((χI m0).2, 0)) = (0, 0)
      rw [show χI m0 = (0, 0) from hχI0, hcs]
    have mF1 := mapsTo_punctured F1 hF1inj d0 _ hF10
    have mF0 : Set.MapsTo F0 {d0}ᶜ {((0 : Q), (0 : EJ))}ᶜ := mχJ.comp mΘ
    have hN0 : ∀ q : D, (coords (F0 q).2).2 = q.val.2 := fun q =>
      hnormal (Θ q) q.val.1.val.2 q.val.2 q.2.1 rfl
    have hN1 : ∀ q : D, (coords (F1 q).2).2 = q.val.2 := fun q => by
      show (coords (coords.symm ((χI q.val.1).2, q.val.2))).2 = q.val.2
      rw [coords.apply_symm_apply]
    have hzero : ∀ q : D, q.val.2 = 0 → F0 q = F1 q := by
      intro q hq
      have h1 := q.2.1
      change (q.val.1.val.2, q.val.2) ∈ c.target at h1
      rw [hq] at h1
      have h2 : (Θ q).val.2 = c.symm (q.val.1.val.2, 0) := by
        show c.symm (q.val.1.val.2, q.val.2) = _
        rw [hq]
      have h3 := hslice q.val.1 (Θ q) rfl h1 h2
      show χJ (Θ q) = ((χI q.val.1).1, coords.symm ((χI q.val.1).2, q.val.2))
      rw [h3, hq]
    have hcont : Continuous fun w : D × unitInterval =>
        (1 - (w.2 : ℝ)) • F0 w.1 + (w.2 : ℝ) • F1 w.1 := by
      have hs : Continuous fun w : D × unitInterval => (w.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub hs).smul (F0.continuous.comp continuous_fst)).add
        (hs.smul (F1.continuous.comp continuous_fst))
    have hpm : HA.pointMap R d0 ((0 : Q), (0 : EJ)) (r + d + f) F0 mF0 ν =
        HA.pointMap R d0 ((0 : Q), (0 : EJ)) (r + d + f) F1 mF1 ν := by
      refine pointMap_homotopy R d0 _ _ F0 F1 mF0 mF1 ⟨_, hcont⟩ (fun q => ?_) (fun q => ?_)
        (fun q hq s h => hq ?_) ν
      · show F0 q = (1 - ((0 : unitInterval) : ℝ)) • F0 q + ((0 : unitInterval) : ℝ) • F1 q
        simp
      · show F1 q = (1 - ((1 : unitInterval) : ℝ)) • F0 q + ((1 : unitInterval) : ℝ) • F1 q
        simp
      · have h0 : (1 - (s : ℝ)) • F0 q + (s : ℝ) • F1 q = (0, 0) := h
        have h1 : (coords ((1 - (s : ℝ)) • (F0 q).2 + (s : ℝ) • (F1 q).2)).2 = 0 := by
          have h2 : (1 - (s : ℝ)) • (F0 q).2 + (s : ℝ) • (F1 q).2 = 0 := (Prod.ext_iff.1 h0).2
          rw [h2, hc0]
        rw [hadd, hsmul, hsmul, hN0, hN1, ← add_smul, sub_add_cancel, one_smul] at h1
        rw [hzero q h1, ← add_smul, sub_add_cancel, one_smul] at h0
        exact hF1inj (h0.trans hF10.symm)
    have mvD := mapsTo_punctured vD Subtype.val_injective d0 (m0, 0) rfl
    have mκI := mapsTo_punctured κI (hχIinj.prodMap Function.injective_id) (m0, (0 : N))
      (((0 : Q), (0 : EI)), 0) (Prod.ext hχI0 rfl)
    have mβ := mapsTo_punctured βm hβinj (((0 : Q), (0 : EI)), (0 : N)) ((0 : Q), (0 : EJ))
      (Prod.ext rfl hcs)
    have midN : Set.MapsTo (ContinuousMap.id N) {(0 : N)}ᶜ {(0 : N)}ᶜ := fun _ h => h
    have hD : HA.pointMap R d0 (m0, (0 : N)) (r + d + f) vD mvD ν =
        HA.pointCross R l m0 (0 : N) (r + d) f (a ⊗ₜ[R] wN) := hν
    let α : C((Q × EI) × N, Q × (EI × N)) := ⟨fun w => (w.1.1, (w.1.2, w.2)),
      (continuous_fst.comp continuous_fst).prod_mk
        ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩
    have mα : Set.MapsTo α {(((0 : Q), (0 : EI)), (0 : N))}ᶜ {((0 : Q), ((0 : EI), (0 : N)))}ᶜ :=
      mapsTo_punctured α (Equiv.prodAssoc Q EI N).injective _ _ rfl
    let cs : C(EI × N, EJ) := ⟨coords.symm, coords.symm.continuous⟩
    have mcs := mapsTo_punctured cs coords.symm.injective ((0 : EI), (0 : N)) (0 : EJ) hcs
    let κc : C(Q × (EI × N), Q × EJ) := (ContinuousMap.id Q).prodMap cs
    have mκc := mapsTo_punctured κc (Function.injective_id.prodMap coords.symm.injective)
      ((0 : Q), ((0 : EI), (0 : N))) ((0 : Q), (0 : EJ)) (Prod.ext rfl hcs)
    have midQ : Set.MapsTo (ContinuousMap.id Q) {(0 : Q)}ᶜ {(0 : Q)}ᶜ := fun _ h => h
    have hβα : ∀ w, βm w = (κc.comp α) w := fun _ => rfl
    have hw : HA.pointMap R ((0 : EI), (0 : N)) (0 : EJ) (e + f) cs mcs
        (HA.pointCross R l (0 : EI) (0 : N) e f (wI ⊗ₜ[R] wN)) =
        (HA.pointHomeomorph R coords 0 (e + f)).symm
          ((GA.NormalProduct.inverseCross R l (coords 0) 0 0 hc0 (e + f) e f rfl hb').symm
            (wI ⊗ₜ[R] wN)) := by
      rw [LinearEquiv.eq_symm_apply]
      let cf : C(EJ, EI × N) := ⟨coords, coords.continuous⟩
      have mcf := mapsTo_punctured cf coords.injective (0 : EJ) (coords 0) rfl
      have mid : Set.MapsTo (ContinuousMap.id (EI × N)) {((0 : EI), (0 : N))}ᶜ {coords 0}ᶜ :=
        mapsTo_punctured _ Function.injective_id _ _ hc0.symm
      show HA.pointMap R (0 : EJ) (coords 0) (e + f) cf mcf _ = _
      have h2 : ∀ t, (cf.comp cs) t = ContinuousMap.id (EI × N) t := fun t =>
        coords.apply_symm_apply t
      rw [← pointMap_comp R ((0 : EI), (0 : N)) (0 : EJ) (coords 0) (e + f) cs cf mcs mcf,
        pointMap_congr R _ _ _ _ _ h2 _ mid]
      exact map_id_cross R l (coords 0) 0 0 hc0 (e + f) e f rfl hb' mid wI wN
    have h3 : ∀ q, F0 q = F0 q := fun _ => rfl
    rw [← pointMap_comp R d0 (⟨(p0, z0), hzM⟩ : MJ) ((0 : Q), (0 : EJ)) _ Θ χJ mΘ mχJ]
    refine hpm.trans ?_
    rw [pointMap_comp R d0 (m0, (0 : N)) ((0 : Q), (0 : EJ)) _ vD (βm.comp κI) mvD (mβ.comp mκI),
      hD,
      pointMap_comp R (m0, (0 : N)) (((0 : Q), (0 : EI)), 0) ((0 : Q), (0 : EJ)) _ κI βm mκI mβ,
      pointCross_natural R l m0 (0 : N) ((0 : Q), (0 : EI)) (0 : N) χI (ContinuousMap.id N) mχI
        midN mκI (r + d) f a wN, hIχ, pointMap_id R (0 : N) f midN wN, cross_castH_left,
      pointMap_castH, pointMap_congr R _ _ _ _ _ hβα _ (mκc.comp mα),
      pointMap_comp R (((0 : Q), (0 : EI)), (0 : N)) ((0 : Q), ((0 : EI), (0 : N)))
        ((0 : Q), (0 : EJ)) _ α κc mα mκc,
      cross_assoc R l (0 : Q) (0 : EI) (0 : N) n e f η wI wN α (fun _ => rfl) mα, pointMap_castH,
      pointCross_natural R l (0 : Q) ((0 : EI), (0 : N)) (0 : Q) (0 : EJ) (ContinuousMap.id Q) cs
        midQ mcs mκc n (e + f) η, pointMap_id R (0 : Q) n midQ η, hw, castH_castH]

end Transfer

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
end

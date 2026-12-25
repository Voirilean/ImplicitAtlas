import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic

/-!
# Local frames of `Hom(o_E, o_reg)` inside a chart (Pardon, Def. 4.1.3, A.6.2–A.6.7)

Near every point `y₀` of the regular locus of a chart, the orientation sheaf
`o_reg = j_* o_int` has a section whose germs generate all stalks freely
(`exists_generating_section`).  Composed with the stalk identification it gives a frame `τ` of
`Hom(o_E, o_reg)`: a regular section of which every other regular section is locally a constant
multiple (`exists_local_frame`).
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal

open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (I : Finset ι) (R : Type) [CommRing R]

/-- Being a free generator can be checked after a linear equivalence. -/
theorem bijective_smul_of_equiv {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (E : M ≃ₗ[R] N) (g : M) (h : Function.Bijective (fun r : R => r • E g)) :
    Function.Bijective (fun r : R => r • g) := by
  have e : (fun r : R => r • g) = E.symm ∘ (fun r : R => r • E g) := by
    funext r
    show r • g = E.symm (r • E g)
    rw [map_smul, E.symm_apply_apply]
  rw [e]
  exact E.symm.bijective.comp h

/-- A relief cycle represents at most one value at a point. -/
theorem represents_unique {K : KSet (A.Regular I)} {c : ReliefCycle A I R K} {z : A.Regular I}
    {hz : z ∈ K.1} {v v' : chartLine A I z R} (h : c.Represents z hz v)
    (h' : c.Represents z hz v') : v = v' := by
  unfold ReliefCycle.Represents at h h'
  split_ifs at h h' with hb
  · obtain ⟨_, e⟩ := h
    obtain ⟨_, e'⟩ := h'
    have k := congrArg (eqToHom (chartLine_of_bd A I z hb R).symm).hom (e.trans e'.symm)
    rwa [eqToHom_cancel, eqToHom_cancel] at k
  · obtain ⟨_, e⟩ := h
    obtain ⟨_, e'⟩ := h'
    have k := congrArg (eqToHom (chartLine_of_not_bd A I z hb R).symm).hom (e.trans e'.symm)
    rwa [eqToHom_cancel, eqToHom_cancel] at k

/-- Two sections with the same germ at a point agree on a neighbourhood of it. -/
theorem exists_res_eq_of_germ_eq {Y : Type} [TopologicalSpace Y] (F : HA.OpenModule R Y)
    (U V : Opens Y) (y : Y) (hU : y ∈ U) (hV : y ∈ V) (a : F.obj U) (b : F.obj V)
    (h : HA.openGerm F U y hU a = HA.openGerm F V y hV b) :
    ∃ (W : Opens Y) (_ : y ∈ W) (hWU : W ≤ U) (hWV : W ≤ V),
      F.res U W hWU a = F.res V W hWV b := by
  have hUV : y ∈ U ⊓ V := ⟨hU, hV⟩
  have h0 : HA.openGerm F (U ⊓ V) y hUV
      (F.res U (U ⊓ V) inf_le_left a - F.res V (U ⊓ V) inf_le_right b) = 0 := by
    rw [map_sub, HA.openGerm_res F inf_le_left y hUV a, HA.openGerm_res F inf_le_right y hUV b,
      h, sub_self]
  obtain ⟨W, hyW, hW, e⟩ := (HA.Impl.StalkKernel.openGerm_eq_zero_iff F (U ⊓ V) y hUV _).mp h0
  refine ⟨W, hyW, hW.trans inf_le_left, hW.trans inf_le_right, ?_⟩
  rw [map_sub, sub_eq_zero] at e
  exact (ConcreteCategory.congr_hom (F.res_comp U (U ⊓ V) W inf_le_left hW) a).symm.trans
    (e.trans (ConcreteCategory.congr_hom (F.res_comp V (U ⊓ V) W inf_le_right hW) b))

/-- **Local constancy of `o_reg`.** Near every point of the regular locus, interior or boundary,
there is a section of `o_reg` whose germ at every nearby point is a free generator of the stalk. -/
theorem exists_generating_section (y0 : A.Regular I)
    (h0 : Nonempty (R ≃ₗ[R] HA.openStalk (regularOrientation A I R) y0)) :
    ∃ (W : Opens (A.Regular I)) (σ : (regularOrientation A I R).obj W), y0 ∈ W ∧
      ∀ (y : A.Regular I) (hy : y ∈ W), Function.Bijective
        (fun r : R => r • HA.openGerm (regularOrientation A I R) W y hy σ) := by
  have hB : IsClosed (bdSet A I) := (A.charts.bd_closed I).preimage continuous_subtype_val
  have datum : ∀ (z : ↥(bdSet A I)) (N₀ : Opens (A.Regular I)), z.1 ∈ N₀ →
      Nonempty (Datum R (bdSet A I) (regDim A I) N₀ z) := by
    intro z N₀ hz
    obtain ⟨m, hm, χ, hzχ, hχ⟩ := half_chart A I z.1 z.2
    rw [hm]
    exact exists_datum R hB m χ hχ z hzχ N₀ hz
  have nbhd : ∀ x : A.Regular I, x.val ∉ A.charts.bd I →
      ∃ (W : Opens (A.Regular I)) (K : Set (A.Regular I)), x ∈ W ∧ (W : Set (A.Regular I)) ⊆ K ∧
        (∀ y ∈ K, y ∉ bdSet A I) ∧ Good (R := R) (B := bdSet A I) (regDim A I) W ∧
        ∀ N : Opens (A.Regular I), x ∈ N → ∃ W' : Opens (A.Regular I), W' ≤ N ∧ x ∈ W' ∧
          Good (R := R) (B := bdSet A I) (regDim A I) W' := by
    intro x hx
    obtain ⟨e, he⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.interior_chart A I x hx
    have small : ∀ N : Opens (A.Regular I), x ∈ N → ∃ W' : Opens (A.Regular I), W' ≤ N ∧
        x ∈ W' ∧ Good (R := R) (B := bdSet A I) (regDim A I) W' := by
      intro N hN
      obtain ⟨W, K, hxW, hWK, hKN, _, _, hW⟩ :=
        interior_nbhd R hB (regDim A I) e x he hx N hN
      exact ⟨W, fun w hw => hKN (hWK hw), hxW, hW⟩
    obtain ⟨W, K, hxW, hWK, _, _, hKB, hW⟩ :=
      interior_nbhd R hB (regDim A I) e x he hx ⊤ trivial
    exact ⟨W, K, hxW, hWK, hKB, hW, small⟩
  have stalkI : ∀ (x : A.Regular I) (hx : x.val ∉ A.charts.bd I),
      Function.Bijective (evStalk (R := R) (B := bdSet A I) (regDim A I) ⟨x, hx⟩) := by
    intro x hx
    obtain ⟨_, _, _, _, _, _, small⟩ := nbhd x hx
    exact evStalk_bij (R := R) (B := bdSet A I) (regDim A I) ⟨x, hx⟩ small
  change ∃ (W : Opens (A.Regular I)) (σ : (oSheaf R (bdSet A I) (regDim A I)).obj W), y0 ∈ W ∧
    ∀ (y : A.Regular I) (hy : y ∈ W), Function.Bijective
      (fun r : R => r • HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) W y hy σ)
  change Nonempty (R ≃ₗ[R] HA.openStalk (oSheaf R (bdSet A I) (regDim A I)) y0) at h0
  by_cases hb : y0.val ∈ A.charts.bd I
  · obtain ⟨D⟩ := datum ⟨y0, hb⟩ ⊤ trivial
    have hWNg : D.W ≤ D.Ng := fun x hx => D.hKNg (D.hWK hx)
    obtain ⟨sg, hsg⟩ := exists_data_sec hB D.Ng D.data
    let σ := (oSheaf R (bdSet A I) (regDim A I)).res D.Ng D.W hWNg sg
    have hσ : ∀ (y : {y : A.Regular I // y ∉ bdSet A I}) (hy : y.1 ∈ D.W),
        ev (regDim A I) D.W y hy σ = cl R ({y.1}ᶜ : Set (A.Regular I)) (regDim A I) D.b :=
      fun y hy => by
        rw [ev_res]
        exact hsg y (hWNg hy)
    refine ⟨D.W, σ, D.hzW, fun y hy => ?_⟩
    by_cases hyb : y.val ∈ A.charts.bd I
    · obtain ⟨Φ, hΦ⟩ := exists_bdStalk (R := R) (n := regDim A I) hB ⟨y, hyb⟩ (datum ⟨y, hyb⟩)
      have e := hΦ D.W hy D.a D.b (data_mono (fun x hx => hWNg hx) D.data) σ hσ
      refine bijective_smul_of_equiv R Φ _ ?_
      rw [e]
      exact D.genB ⟨y, hyb⟩ hy
    · have e : evStalk (regDim A I) ⟨y, hyb⟩
          (HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) D.W y hy σ) =
          cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) D.b :=
        (evStalk_germ (regDim A I) ⟨y, hyb⟩ D.W hy σ).trans (hσ ⟨y, hyb⟩ hy)
      refine bijective_smul_of_equiv R (LinearEquiv.ofBijective _ (stalkI y hyb)) _ ?_
      simp only [LinearEquiv.ofBijective_apply, e]
      exact D.genI y hy hyb
  · obtain ⟨W, K, hyW, hWK, hKB, hW, _⟩ := nbhd y0 hb
    obtain ⟨E0⟩ := h0
    let E1 := LinearEquiv.ofBijective _ (stalkI y0 hb)
    obtain ⟨σ, hσ⟩ := (hW ⟨y0, hb⟩ hyW).surjective (E1 (E0 1))
    have free : Function.Bijective (fun r : R => r • σ) := by
      refine bijective_smul_of_equiv R
        (LinearEquiv.ofBijective _ (hW ⟨y0, hb⟩ hyW)) σ ?_
      have e : (fun r : R => r • (LinearEquiv.ofBijective _ (hW ⟨y0, hb⟩ hyW)) σ) =
          E0.trans E1 := by
        funext r
        show r • (ev (regDim A I) W ⟨y0, hb⟩ hyW σ) = E1 (E0 r)
        rw [hσ, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
      rw [e]
      exact (E0.trans E1).bijective
    refine ⟨W, σ, hyW, fun y hy => ?_⟩
    have hyb : y ∉ bdSet A I := hKB y (hWK hy)
    refine bijective_smul_of_equiv R (LinearEquiv.ofBijective _ (stalkI y hyb)) _ ?_
    have e : (fun r : R => r • (LinearEquiv.ofBijective _ (stalkI y hyb))
          (HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) W y hy σ)) =
        (ev (regDim A I) W ⟨y, hyb⟩ hy) ∘ (fun r : R => r • σ) := by
      funext r
      show r • evStalk (regDim A I) ⟨y, hyb⟩
          (HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) W y hy σ) =
        ev (regDim A I) W ⟨y, hyb⟩ hy (r • σ)
      rw [evStalk_germ (regDim A I) ⟨y, hyb⟩ W hy σ, map_smul]
    rw [e]
    exact (hW ⟨y, hyb⟩ hy).comp free

/-- **Local frame of `Hom(o_E, o_reg)`.** Near every regular chart point there is a rank one
frame `τ` which is a regular section, and every regular section (over any subset of the regular
zero set) is near that point a constant multiple of `τ`. -/
theorem exists_local_frame (hlines : LocalOrientationLineFacts A R) (I : Finset ι)
    (y0 : A.Regular I) :
    ∃ W : Set (A.Regular I), IsOpen W ∧ y0 ∈ W ∧
      ∃ τ : ∀ y : A.Regular I, y ∈ W → (ObsLine A.lab I R →ₗ[R] chartLine A I y R),
        (∀ y (hy : y ∈ W), Function.Bijective (fun r : R => r • τ y hy)) ∧
        IsRegularSection A I R {z : RegularZero A I | z.chart ∈ W} (fun z => τ z.1.chart z.2) ∧
        ∀ (S : Set (RegularZero A I)) (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R),
          IsRegularSection A I R S t → ∀ z0 : S, z0.1.chart ∈ W →
            ∃ N : Set (A.Regular I), IsOpen N ∧ z0.1.chart ∈ N ∧
              ∃ r : R, ∀ z : S, z.1.chart ∈ N → ∀ hz : z.1.chart ∈ W,
                t z = r • τ z.1.chart hz := by
  obtain ⟨Φ, hsec, hcyc⟩ := hlines.2.2.2.2 I
  obtain ⟨ψ⟩ := hlines.1 I
  obtain ⟨e0⟩ := hlines.2.1 I y0
  obtain ⟨W, σ, hy0, hgen⟩ := exists_generating_section A I R y0
    ⟨e0.trans (Φ y0).symm.toLinearEquiv⟩
  let v : ∀ y : A.Regular I, y ∈ W → chartLine A I y R := fun y hy =>
    (Φ y).hom.hom (HA.openGerm (regularOrientation A I R) W y hy σ)
  let τ : ∀ y : A.Regular I, y ∈ W → (ObsLine A.lab I R →ₗ[R] chartLine A I y R) := fun y hy =>
    (LinearMap.toSpanSingleton R (chartLine A I y R) (v y hy)).comp ψ.symm.toLinearMap
  have τ_apply : ∀ y hy w, τ y hy w = ψ.symm w • v y hy := fun _ _ _ => rfl
  have τ_one : ∀ y hy, τ y hy (ψ 1) = v y hy := fun y hy => by
    rw [τ_apply, ψ.symm_apply_apply, one_smul]
  have det : ∀ (M : Type) [AddCommGroup M] [Module R M] (f g : ObsLine A.lab I R →ₗ[R] M),
      f (ψ 1) = g (ψ 1) → f = g := by
    intro M _ _ f g h
    refine LinearMap.ext fun w => ?_
    have hw : w = ψ.symm w • ψ 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, ψ.apply_symm_apply]
    rw [hw, map_smul, map_smul, h]
  have vfree : ∀ y hy, Function.Bijective (fun r : R => r • v y hy) := by
    intro y hy
    have e : (fun r : R => r • v y hy) = (Φ y).toLinearEquiv ∘
        (fun r : R => r • HA.openGerm (regularOrientation A I R) W y hy σ) := by
      funext r
      exact (map_smul (Φ y).toLinearEquiv r
        (HA.openGerm (regularOrientation A I R) W y hy σ)).symm
    rw [e]
    exact (Φ y).toLinearEquiv.bijective.comp (hgen y hy)
  refine ⟨(W : Set (A.Regular I)), W.2, hy0, τ, ?_, ?_, ?_⟩
  · intro y hy
    constructor
    · intro r r' h
      refine (vfree y hy).injective ?_
      have k := congrArg (fun f : ObsLine A.lab I R →ₗ[R] chartLine A I y R => f (ψ 1)) h
      simp only [LinearMap.smul_apply, τ_one] at k
      exact k
    · intro f
      obtain ⟨r, hr⟩ := (vfree y hy).surjective (f (ψ 1))
      refine ⟨r, det _ _ _ ?_⟩
      show r • τ y hy (ψ 1) = f (ψ 1)
      rw [τ_one]
      exact hr
  · intro z₀
    obtain ⟨K, hK, hKW, c, hc⟩ := hsec W σ z₀.1.chart z₀.2
    refine ⟨K, hK, fun w => ⟨reliefSmul (ψ.symm w) c, fun z hz => ?_⟩⟩
    show (reliefSmul (ψ.symm w) c).Represents z.1.chart hz (ψ.symm w • v z.1.chart z.2)
    exact represents_smul _ (hc z.1.chart hz)
  · intro S t ht z0 hz0
    obtain ⟨K, hK, hc⟩ := ht z0
    obtain ⟨c, hc⟩ := hc (ψ 1)
    obtain ⟨U, hKU, a, ha⟩ := hcyc K c
    have hyK : z0.1.chart ∈ K.1 := interior_subset hK
    obtain ⟨r, hr⟩ := (hgen z0.1.chart hz0).surjective
      (HA.openGerm (regularOrientation A I R) U z0.1.chart (hKU hyK) a)
    have hgerm : HA.openGerm (regularOrientation A I R) U z0.1.chart (hKU hyK) a =
        HA.openGerm (regularOrientation A I R) W z0.1.chart hz0 (r • σ) := by
      rw [map_smul]
      exact hr.symm
    obtain ⟨V, hyV, hVU, hVW, hres⟩ := exists_res_eq_of_germ_eq R (regularOrientation A I R)
      U W z0.1.chart (hKU hyK) hz0 a (r • σ) hgerm
    refine ⟨(V : Set (A.Regular I)) ∩ interior K.1, V.2.inter isOpen_interior, ⟨hyV, hK⟩, r,
      fun z hzN hz => ?_⟩
    have hzV : z.1.chart ∈ V := hzN.1
    have hzK : z.1.chart ∈ K.1 := interior_subset hzN.2
    have hg : HA.openGerm (regularOrientation A I R) U z.1.chart (hKU hzK) a =
        r • HA.openGerm (regularOrientation A I R) W z.1.chart hz σ := by
      rw [← HA.openGerm_res (regularOrientation A I R) hVU z.1.chart hzV a, hres,
        HA.openGerm_res (regularOrientation A I R) hVW z.1.chart hzV (r • σ), map_smul]
    have h2 : c.Represents z.1.chart hzK (r • v z.1.chart hz) := by
      have k := ha z.1.chart hzK
      rw [hg] at k
      have e : (Φ z.1.chart).hom.hom
          (r • HA.openGerm (regularOrientation A I R) W z.1.chart hz σ) = r • v z.1.chart hz :=
        map_smul _ _ _
      exact e ▸ k
    refine det _ _ _ ?_
    show t z (ψ 1) = r • τ z.1.chart hz (ψ 1)
    rw [τ_one]
    exact represents_unique A I R (hc z hzK) h2

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal

end

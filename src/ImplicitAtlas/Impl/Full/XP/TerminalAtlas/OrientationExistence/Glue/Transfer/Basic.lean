import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.Basic

/-!
# Ascent and descent of regular sections along `I ⊆ J` (Pardon, Def. 4.1.3, A.6)

Two families on the charts `I ⊆ J` over the same set `V ⊆ X` which correspond under the normal
comparisons are regular together: regularity passes up when `V` lies in the regular image of the
chart `I`, and down when every zero of the chart `I` over `V` lies in the regular image of `J`.

Ascent is the extension by the normal factor (`SheafCross.regular_normalExtension_at`).  For
descent, a local frame `τ` of the chart `I` is extended to the chart `J` and compared there with
a local frame of the chart `J`; this writes the lower family as a constant multiple of `τ`.
-/

open ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame

noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Transfer

/-- Families on the charts `I ⊆ J` over `V` which correspond under the normal comparisons. -/
def Comparable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (u : NormalComparisonLaws A R) (I J : Finset ι) (h : I ⊆ J) (V : Set X)
    (t : ∀ z : {z : RegularZero A I | z.base ∈ V},
      ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (s : ∀ w : {w : RegularZero A J | w.base ∈ V},
      ObsLine A.lab J R →ₗ[R] chartLine A J w.1.chart R) : Prop :=
  ∀ (z : {z : RegularZero A I | z.base ∈ V}) (w : {w : RegularZero A J | w.base ∈ V}),
    w.1.base = z.1.base →
    ∀ (p : ImplicitAtlas.Full.GA.Foot A.transitions I J w.1.chart.val z.1.chart.val)
      (c : NormalModel A I J z.1.chart w.1.chart),
      NormalComparison A R u I J h z.1.chart w.1.chart p c (s w) = t z

theorem ascent {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (I J : Finset ι) (h : I ⊆ J) (V : Set X)
    (t : ∀ z : {z : RegularZero A I | z.base ∈ V},
      ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (s : ∀ w : {w : RegularZero A J | w.base ∈ V},
      ObsLine A.lab J R →ₗ[R] chartLine A J w.1.chart R)
    (hc : Comparable A R u I J h V t s) (hV : V ⊆ A.regularImage I)
    (ht : IsRegularSection A I R {z : RegularZero A I | z.base ∈ V} t) :
    IsRegularSection A J R {w : RegularZero A J | w.base ∈ V} s := by
  intro w0
  have below : ∃ y : A.Regular I,
      ImplicitAtlas.Full.GA.Foot A.transitions I J w0.1.chart.val y.val ∧
      ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base w0.1.base) := by
    obtain ⟨y, hwy, hyx⟩ :=
      (A.compatible.2.1 ∅ I J (Finset.empty_subset I) h _ _).mp w0.1.foot
    obtain ⟨y', hy'r, hy'⟩ := hV w0.2
    obtain ⟨h1, hz1, hp1⟩ := id hyx
    obtain ⟨_, hz2, hp2⟩ := hy'
    have e : A.transitions.psi ∅ I h1 ⟨y', hz2⟩ = A.transitions.psi ∅ I h1 ⟨y, hz1⟩ :=
      Subtype.ext (hp2.trans hp1.symm)
    obtain ⟨g, _, hg⟩ := (A.transitions.orbit ∅ I h1 ⟨y', hz2⟩ ⟨y, hz1⟩).mp e
    have hyr : y ∈ A.charts.reg I := by
      have k := A.charts.reg_act I g y' hy'r
      rwa [hg] at k
    exact ⟨⟨y, hyr⟩, hwy, hyx⟩
  obtain ⟨y, hwy, hyx⟩ := below
  let z1 : {z : RegularZero A I | z.base ∈ V} := ⟨⟨w0.1.base, y, hyx⟩, w0.2⟩
  obtain ⟨c⟩ := hm I J h y w0.1.chart hwy
  refine SheafCross.regular_normalExtension_at A R u.toNormalProductLaws I J h _ t ht _ s w0 z1 c
    Set.univ isOpen_univ trivial ?_
  intro w _ hw
  obtain ⟨hf, hx, hc'⟩ := SheafCross.zero_of_chart A h c w.1.chart hw w.1.base w.1.foot
  let z : {z : RegularZero A I | z.base ∈ V} :=
    ⟨⟨w.1.base, (c.chart w.1.chart).1, hx⟩, w.2⟩
  obtain ⟨c', hcc⟩ := SheafCross.exists_model_at A h c _ w.1.chart hw hc' hf
  refine ⟨z, hf, c', hcc, ?_⟩
  exact (LinearEquiv.symm_apply_eq _).mp (hc z w rfl hf c')

theorem descent {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (I J : Finset ι) (h : I ⊆ J) (V : Set X)
    (t : ∀ z : {z : RegularZero A I | z.base ∈ V},
      ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (s : ∀ w : {w : RegularZero A J | w.base ∈ V},
      ObsLine A.lab J R →ₗ[R] chartLine A J w.1.chart R)
    (hc : Comparable A R u I J h V t s)
    (hlift : ∀ z : {z : RegularZero A I | z.base ∈ V}, z.1.base ∈ A.regularImage J)
    (hs : IsRegularSection A J R {w : RegularZero A J | w.base ∈ V} s) :
    IsRegularSection A I R {z : RegularZero A I | z.base ∈ V} t := by
  intro z0
  obtain ⟨w', _, hw'⟩ := hlift z0
  obtain ⟨w, hwz, hwx⟩ := SheafCross.exists_zero_above A I J h z0.1.chart z0.1.base z0.1.foot
    ⟨w', hw'⟩
  let w0 : {w : RegularZero A J | w.base ∈ V} := ⟨⟨z0.1.base, w, hwx⟩, z0.2⟩
  obtain ⟨c⟩ := hm I J h z0.1.chart w hwz
  obtain ⟨W, hW, hzW, τ, τgen, τreg, _⟩ :=
    SheafLocal.exists_local_frame A R hlines I z0.1.chart
  obtain ⟨W', hW', hwW', σ, σgen, _, σloc⟩ := SheafLocal.exists_local_frame A R hlines J w
  -- the extension of the frame `τ` to the chart `J`
  let T : Set (RegularZero A J) := {v | v.chart ∈ c.chart.source ∧ (c.chart v.chart).1 ∈ W}
  have hT : ∀ v : T,
      ∃ (_ : ImplicitAtlas.Full.GA.Foot A.transitions I J v.1.chart.val
          (c.chart v.1.chart).1.val)
        (c' : NormalModel A I J (c.chart v.1.chart).1 v.1.chart), c'.chart = c.chart := by
    intro v
    obtain ⟨hf, _, hc'⟩ := SheafCross.zero_of_chart A h c v.1.chart v.2.1 v.1.base v.1.foot
    obtain ⟨c', hcc⟩ := SheafCross.exists_model_at A h c _ v.1.chart v.2.1 hc' hf
    exact ⟨hf, c', hcc⟩
  choose p c' hcc using hT
  let e : ∀ v : T, ObsLine A.lab J R →ₗ[R] chartLine A J v.1.chart R := fun v =>
    normalExtension A R u.toNormalProductLaws I J h (c.chart v.1.chart).1 v.1.chart (p v) (c' v)
      (τ (c.chart v.1.chart).1 v.2.2)
  have indep : ∀ (v : T) (y : A.Regular I) (hy : y ∈ W), (c.chart v.1.chart).1 = y →
      ∀ (q : ImplicitAtlas.Full.GA.Foot A.transitions I J v.1.chart.val y.val)
        (c'' : NormalModel A I J y v.1.chart),
        e v = normalExtension A R u.toNormalProductLaws I J h y v.1.chart q c'' (τ y hy) := by
    intro v y hy hyv q c''
    subst hyv
    have hi := hF.1 u I J h (c.chart v.1.chart).1 v.1.chart q (c' v) c''
    exact DFunLike.congr_fun (congrArg LinearEquiv.symm hi) (τ _ hy)
  have hw0s : w ∈ c.chart.source := c.atSource
  have hw0W : (c.chart w).1 ∈ W := by
    rw [c.atPoint]
    exact hzW
  let w0T : T := ⟨w0.1, hw0s, hw0W⟩
  obtain ⟨K, hwK, hK⟩ := SheafCross.regular_normalExtension_at A R u.toNormalProductLaws I J h
    {z : RegularZero A I | z.chart ∈ W} (fun z => τ z.1.chart z.2) τreg T e w0T ⟨z0.1, hzW⟩ c
    Set.univ isOpen_univ trivial (by
      intro v _ hv
      obtain ⟨_, hx, _⟩ := SheafCross.zero_of_chart A h c v.1.chart hv v.1.base v.1.foot
      exact ⟨⟨⟨v.1.base, (c.chart v.1.chart).1, hx⟩, v.2.2⟩, p v, c' v, hcc v, rfl⟩)
  let T' : Set (RegularZero A J) := {v | v ∈ T ∧ v.chart ∈ interior K.1}
  have ereg : IsRegularSection A J R T' (fun v => e ⟨v.1, v.2.1⟩) := by
    intro v
    refine ⟨K, v.2.2, fun ω => ?_⟩
    obtain ⟨cyc, hcyc⟩ := hK ω
    exact ⟨cyc, fun v' hv' => hcyc ⟨v'.1, v'.2.1⟩ hv'⟩
  -- both families are constant multiples of the frame `σ` near `w`
  obtain ⟨N1, hN1, hwN1, r, hr⟩ := σloc _ s hs w0 hwW'
  have hw0T' : w0.1 ∈ T' := ⟨⟨hw0s, hw0W⟩, hwK⟩
  obtain ⟨N2, hN2, hwN2, r', hr'⟩ := σloc T' _ ereg ⟨w0.1, hw0T'⟩ hwW'
  have gen : Function.Bijective (fun a : R => a • e w0T) := by
    let E := LinearEquiv.ofBijective _ (u.extension_bijective I J h
      (c.chart w0T.1.chart).1 w0T.1.chart (p w0T) (c' w0T))
    refine SheafLocal.bijective_smul_of_equiv R E.symm (e w0T) ?_
    have k : E.symm (e w0T) = τ (c.chart w0T.1.chart).1 w0T.2.2 := E.symm_apply_apply _
    rw [k]
    exact τgen _ _
  obtain ⟨a, ha⟩ := gen.surjective (σ w hwW')
  have har : a * r' = 1 := by
    refine (σgen w hwW').injective ?_
    have k : e w0T = r' • σ w hwW' := hr' ⟨w0.1, hw0T'⟩ hwN2 hwW'
    have ha' : a • e w0T = σ w hwW' := ha
    rw [k, smul_smul] at ha'
    show (a * r') • σ w hwW' = (1 : R) • σ w hwW'
    rw [one_smul]
    exact ha'
  -- a compact neighbourhood below on which the comparison can be read off
  let O : Set (A.Regular J) := interior K.1 ∩ N1 ∩ N2 ∩ W'
  have hO : IsOpen O := ((isOpen_interior.inter hN1).inter hN2).inter hW'
  let U : Set (A.Regular I × E A.lab (J \ I)) := c.chart.target ∩ c.chart.symm ⁻¹' O
  have hU : IsOpen U := c.chart.isOpen_inter_preimage_symm hO
  let M : Set (A.Regular I) := W ∩ (fun y => (y, (0 : E A.lab (J \ I)))) ⁻¹' U
  have hM : IsOpen M := hW.inter (hU.preimage (continuous_id.prod_mk continuous_const))
  have hzM : z0.1.chart ∈ M := by
    have ht0 : (z0.1.chart, (0 : E A.lab (J \ I))) ∈ c.chart.target := by
      rw [← c.atPoint]
      exact c.chart.map_source c.atSource
    have hs0 : c.chart.symm (z0.1.chart, 0) = w := by
      rw [← c.atPoint]
      exact c.chart.left_inv c.atSource
    refine ⟨hzW, ht0, ?_⟩
    show c.chart.symm (z0.1.chart, 0) ∈ O
    rw [hs0]
    exact ⟨⟨⟨hwK, hwN1⟩, hwN2⟩, hwW'⟩
  obtain ⟨Kτ, hKτ, cycτ⟩ := τreg ⟨z0.1, hzW⟩
  obtain ⟨L, hLc, hLi, hL⟩ := SheafCross.exists_compact_nhd_in A I z0.1.chart
    (M ∩ interior Kτ.1) (hM.inter isOpen_interior) ⟨hzM, hKτ⟩
  refine ⟨⟨L, hLc⟩, hLi, fun ω => ?_⟩
  obtain ⟨cyc, hcyc⟩ := cycτ ω
  have hsub : L ⊆ Kτ.1 := fun y hy => interior_subset (hL hy).2
  refine ⟨reliefSmul (r * a) (reliefRestrict (K := Kτ) (K' := ⟨L, hLc⟩) hsub cyc),
    fun z hz => ?_⟩
  obtain ⟨hzW1, hyt, hyO⟩ := (hL hz).1
  have key : t z = (r * a) • τ z.1.chart hzW1 := by
    obtain ⟨v, hv, hcv, hve, hf, hvx⟩ :=
      SheafCross.zero_lift A h c z.1.chart hyt z.1.base z.1.foot
    have hvO : v ∈ O := by
      rw [hve]
      exact hyO
    let vS : {w : RegularZero A J | w.base ∈ V} := ⟨⟨z.1.base, v, hvx⟩, z.2⟩
    have hvW : (c.chart v).1 ∈ W := by
      rw [hcv]
      exact hzW1
    have hvT : vS.1 ∈ T := ⟨hv, hvW⟩
    have hvT' : vS.1 ∈ T' := ⟨hvT, hvO.1.1.1⟩
    obtain ⟨c'', _⟩ := SheafCross.exists_model_at A h c z.1.chart v hv hcv hf
    have hs1 : s vS = r • σ v hvO.2 := hr vS hvO.1.1.2 hvO.2
    have he1 : e ⟨vS.1, hvT⟩ = r' • σ v hvO.2 := hr' ⟨vS.1, hvT'⟩ hvO.1.2 hvO.2
    have heq : e ⟨vS.1, hvT⟩ = normalExtension A R u.toNormalProductLaws I J h z.1.chart v hf c''
        (τ z.1.chart hzW1) :=
      indep ⟨vS.1, hvT⟩ z.1.chart hzW1 (congrArg Prod.fst hcv) hf c''
    have hσv : σ v hvO.2 = a • e ⟨vS.1, hvT⟩ := by
      rw [he1, smul_smul, har, one_smul]
    have hsv : s vS = (r * a) • e ⟨vS.1, hvT⟩ := by
      rw [hs1, hσv, smul_smul]
    have hcomp : NormalComparison A R u I J h z.1.chart v hf c'' (s vS) = t z :=
      hc z vS rfl hf c''
    have hN : NormalComparison A R u I J h z.1.chart v hf c''
        (normalExtension A R u.toNormalProductLaws I J h z.1.chart v hf c'' (τ z.1.chart hzW1)) =
          τ z.1.chart hzW1 :=
      (LinearEquiv.ofBijective _ (u.extension_bijective I J h z.1.chart v hf c'')).symm_apply_apply _
    rw [hsv, map_smul, heq, hN] at hcomp
    exact hcomp.symm
  rw [key]
  exact represents_smul (r * a) (represents_restrict (K := Kτ) (K' := ⟨L, hLc⟩) hsub hz
    (hcyc ⟨z.1, hzW1⟩ (hsub hz)))

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Transfer

end

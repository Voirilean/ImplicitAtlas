import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open Set Topology Filter AN EL DM
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Basic
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable {I : Context} {g : G I} {S : FiberSpaces g} {p : g.D.P} {t : Picks S p} {R : ℝ}

private def shape (p : g.D.P) (f : g.Form p) (z : g.D.Riem p) : Prop :=
  let q := (g.D.norm p).ν z
  (∃ l : ℂ →ₗ[ℝ] I.V, f z = ⇑l) ∧
  (q.val ∉ g.D.reg → f z = 0) ∧
  ∀ v : ℂ, f z (Complex.I * v) = -I.J.ac.endo (g.u p q) (f z v)


private theorem shapeRaw (hg : g.Good) (hw : Window S p t R)
    {x : S.X p} (hx : ‖x‖ < R) (z : g.D.Riem p) : shape p (raw S p t x) z := by
  obtain ⟨hdom, ht, _⟩ := hw.1 x hx
  let q := (g.D.norm p).ν z
  by_cases hz : q.val ∈ g.D.reg
  · let m := moving S p t x
    let T := g.tube.pt (m.map q) (g.u p q)
    have he : raw S p t x z = fun v => T (m.residualSection g.D.S.input ht z v) := by
      funext v
      dsimp only [raw]
      split_ifs <;> rfl
    have htube := hg.2.2.2.1
    have htarget : (g.u p q, m.map q) ∈ g.tube.target := (htube.2.2.2.2.2.2.1 _ (hdom.2.2.1 q)).1
    have hsymm := (htube.2.2.2.2.2.2.2 _ _ htarget).1
    have hJ := (htube.2.2.2.2.2.2.2 _ _ hsymm).2.2.2
    let N := g.D.norm p
    let d := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n+g.D.S.stab.ℓ))
      (fun l => (N.ν l).val) z).toLinearMap
    let dν := d.codRestrict (g.D.S.P.F.vertical 𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ))
      𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) q.val) (N.vertical z)
    let e := g.D.S.lam.value m.param
      ⟨(fun i => (t x i).val, q.val), hz, fun i =>
        ⟨ht i, (t x i).property.trans (show g.D.S.P.F.proj q.val = m.base from q.property).symm⟩⟩
      (m.map q)
    let L : ℂ →ₗ[ℝ] I.V := e.comp dν
    let du : ℂ →ₗ[ℝ] I.V := (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (fun l => m.map (N.ν l)) z).toLinearMap
    let J : I.V →ₗ[ℝ] I.V := (I.J.ac.endo (m.map q)).toLinearMap
    let j : ℂ →ₗ[ℝ] ℂ := (Complex.I • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
    let H := (1 / 2 : ℝ) • (du + J.comp (du.comp j)) + L
    refine ⟨⟨T.toLinearMap.comp H, ?_⟩, fun hn => (hn hz).elim, ?_⟩
    · rw [he]
      funext v
      dsimp only [GWTuple.residualSection, gwResidual, NodalPerturbation.pullback]
      split
      · rfl
      · rename_i hn
        exact (hn hz).elim
    · intro v
      rw [he]
      have ha := GWTuple.isAntilinear_residualSection g.D.S.input m ht z v
      change m.residualSection g.D.S.input ht z (Complex.I * v) =
        -I.J.ac.endo (m.map q) (m.residualSection g.D.S.input ht z v) at ha
      change T (m.residualSection g.D.S.input ht z (Complex.I * v)) = _
      rw [ha, map_neg]
      exact congrArg Neg.neg (hJ _).2
  · have hzero : raw S p t x z = 0 := by
      funext v
      dsimp only [raw]
      split_ifs <;> first | rfl | contradiction
    refine ⟨⟨0, hzero⟩, fun _ => hzero, ?_⟩
    intro v
    simp only [hzero, Pi.zero_apply, map_zero, neg_zero]

private theorem shapeVariation (hg : g.Good) (hR : 0 < R) (hw : Window S p t R)
    {z : g.D.Riem p} (hd : ∀ v, DifferentiableAt ℝ (fun y => raw S p t y z v) 0)
    (x : S.X p) : shape p (variation S p t x) z := by
  let f := fun v (s : ℝ) => raw S p t (s • x) z v
  let D := variation S p t x z
  have hline : HasDerivAt (fun s : ℝ => s • x) x 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const x
  have hder (v : ℂ) : HasDerivAt (f v) (D v) 0 := by
    have h : HasFDerivAt (fun y => raw S p t y z v)
        (fderiv ℝ (fun y => raw S p t y z v) 0) ((0 : ℝ) • x) := by
      rw [zero_smul]
      exact (hd v).hasFDerivAt
    exact h.comp_hasDerivAt 0 hline
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, shape p (raw S p t (s • x)) z := by
    have hlim : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hline.continuousAt.tendsto
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ hR)] with s hs
    exact shapeRaw hg hw (by simpa only [Metric.mem_ball, dist_zero_right] using hs) z
  have ha (v w : ℂ) : D (v + w) = D v + D w := by
    apply (hder _).unique
    apply ((hder v).add (hder w)).congr_of_eventuallyEq
    filter_upwards [hsmall] with s hs
    obtain ⟨l, hl⟩ := hs.1
    dsimp only [f]
    rw [hl, map_add]
  have hm (c : ℝ) (v : ℂ) : D (c • v) = c • D v := by
    apply (hder _).unique
    apply ((hder v).const_smul c).congr_of_eventuallyEq
    filter_upwards [hsmall] with s hs
    obtain ⟨l, hl⟩ := hs.1
    dsimp only [f]
    rw [hl, map_smul]
  refine ⟨⟨{toFun := D, map_add' := ha, map_smul' := hm}, rfl⟩, ?_, ?_⟩
  · intro hn
    funext v
    apply (hder v).unique
    apply (hasDerivAt_const (0 : ℝ) (0 : I.V)).congr_of_eventuallyEq
    filter_upwards [hsmall] with s hs
    exact congrFun (hs.2.1 hn) v
  · intro v
    let J : I.V →L[ℝ] I.V := I.J.ac.endo (g.u p ((g.D.norm p).ν z))
    apply (hder _).unique
    apply ((J.hasFDerivAt.comp_hasDerivAt 0 (hder v)).neg).congr_of_eventuallyEq
    filter_upwards [hsmall] with s hs
    exact hs.2.2 v

private theorem uniqueSq {f : g.Form p} {r a b : ℝ} (hr : g.TargetSq p f r)
    (ha : diskSq p f a) (hb : endSq p f b) : r = a + b := by
  obtain ⟨_, u, v, hu, hv, rfl⟩ := hr
  obtain ⟨u', hu', rfl⟩ := ha
  obtain ⟨v', hv', rfl⟩ := hb
  have h₁ : u = u' := funext fun i => Insert.CompactSq.unique (hu i) (hu' i)
  have h₂ : v = v' := funext fun i => Insert.CylSq.unique (hv i) (hv' i)
  rw [h₁, h₂]

private theorem inRange (hs : S.SpacesAt p) {f : g.Form p} {a b : ℝ}
    (hf : ∀ z, shape p f z) (ha : diskSq p f a) (hb : endSq p f b) :
    f ∈ Set.range (S.form p) := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  exact (hs.2.1 f).mpr ⟨_, hf, u, v, hu, hv, rfl⟩

private def liftForm (S : FiberSpaces g) (p : g.D.P) : g.Form p → S.H p :=
  Function.invFun (S.form p)

private theorem readLift {f : g.Form p} (h : f ∈ Set.range (S.form p)) :
    S.form p (liftForm S p f) = f := Function.invFun_eq h

private def extendByZero (S : FiberSpaces g) (p : g.D.P) (t : Picks S p) (R : ℝ)
    (x : S.X p) : S.H p := by
  classical
  exact if x ∈ S.dom R p then liftForm S p (raw S p t x) else 0

private theorem atPoint
    (hd : Calculus S p t R (g.c.core p) (diskSq p))
    (hc : Calculus S p t R (g.c.core p)ᶜ (endSq p)) (z : g.D.Riem p) :
    ∀ v, DifferentiableAt ℝ (fun y => raw S p t y z v) 0 := by
  by_cases h : (g.D.norm p).ν z ∈ g.c.core p
  · exact hd.1 z h
  · exact hc.1 z h

private theorem realize (hg : g.Good) (hs : S.SpacesAt p) (hw : Window S p t R)
    (hd : Calculus S p t R (g.c.core p) (diskSq p))
    (hc : Calculus S p t R (g.c.core p)ᶜ (endSq p))
    {x : S.X p} (hx : ‖x‖ < R) :
    S.form p (extendByZero S p t R x) = raw S p t x := by
  rw [extendByZero, if_pos (hw.1 x hx).1]
  obtain ⟨a, ha⟩ := hd.2.1 x hx
  obtain ⟨b, hb⟩ := hc.2.1 x hx
  exact readLift (inRange hs (shapeRaw hg hw hx) ha hb)

private theorem differential (hg : g.Good) (hR : 0 < R) (hw : Window S p t R) (hs : S.SpacesAt p)
    (hd : Calculus S p t R (g.c.core p) (diskSq p))
    (hc : Calculus S p t R (g.c.core p)ᶜ (endSq p)) :
    ∃ L : S.X p →L[ℝ] S.H p, ∀ x, S.form p (L x) = variation S p t x := by
  obtain ⟨A, hA, ha⟩ := hd.2.2.1
  obtain ⟨B, hB, hb⟩ := hc.2.2.1
  let L := fun x => liftForm S p (variation S p t x)
  have hL (x : S.X p) : S.form p (L x) = variation S p t x := by
    obtain ⟨a, hx, _⟩ := ha x
    obtain ⟨b, hy, _⟩ := hb x
    exact readLift (inRange hs (fun z => shapeVariation hg hR hw (atPoint hd hc z) x) hx hy)
  have hinj : Function.Injective (S.form p) := hs.2.2.2.2.2
  let D : S.X p →ₗ[ℝ] S.H p := {
    toFun := L
    map_add' := by
      intro x y
      apply hinj
      rw [map_add, hL, hL, hL]
      funext z v
      exact map_add (fderiv ℝ (fun y => raw S p t y z v) 0) x y
    map_smul' := by
      intro c x
      apply hinj
      rw [map_smul, hL, hL]
      funext z v
      exact map_smul (fderiv ℝ (fun y => raw S p t y z v) 0) c x
  }
  have hbound (x : S.X p) : ‖D x‖ ≤ Real.sqrt (A + B) * ‖x‖ := by
    obtain ⟨a, hx, hax⟩ := ha x
    obtain ⟨b, hy, hby⟩ := hb x
    have hz : g.TargetSq p (variation S p t x) (‖D x‖ ^ 2) := by
      rw [← hL]
      exact hs.2.2.2.1 (D x)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [uniqueSq hz hx hy, mul_pow, Real.sq_sqrt (add_nonneg hA hB), add_mul]
    exact add_le_add hax hby
  exact ⟨D.mkContinuous _ hbound, hL⟩

private theorem equation (hg : g.Good) (pts : ∀ p, Picks S p) (hR : 0 < R) (hs : S.SpacesAt p)
    (hw : Window S p (pts p) R)
    (hd : Calculus S p (pts p) R (g.c.core p) (diskSq p))
    (hc : Calculus S p (pts p) R (g.c.core p)ᶜ (endSq p)) :
    S.EquationAt (fun q => extendByZero S q (pts q) R) pts R p := by
  let F := extendByZero S p (pts p) R
  have hzero : ‖(0 : S.X p)‖ < R := by simpa only [norm_zero]
  have hsmall : ∀ᶠ x : S.X p in 𝓝 0, ‖x‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      (show ∀ᶠ x : S.X p in 𝓝 0, x ∈ Metric.ball 0 R from Metric.ball_mem_nhds _ hR)
  obtain ⟨L, hL⟩ := differential hg hR hw hs hd hc
  have hder : HasFDerivAt F L 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have he : 0 < ε ^ 2 / 2 := by positivity
    filter_upwards [hsmall, hd.2.2.2 _ he, hc.2.2.2 _ he] with x hx h₁ h₂
    obtain ⟨a, ha, hax⟩ := h₁
    obtain ⟨b, hb, hbx⟩ := h₂
    have hnorm := hs.2.2.2.1 (F x - F 0 - L x)
    rw [map_sub, map_sub, hL, show S.form p (F x) = _ from realize hg hs hw hd hc hx,
      show S.form p (F 0) = _ from realize hg hs hw hd hc hzero] at hnorm
    rw [zero_add]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [uniqueSq hnorm ha hb, mul_pow]
    linarith only [hax, hbx]
  refine ⟨?_, ?_, hder.differentiableAt.hasFDerivAt, ?_⟩
  · intro x hx
    obtain ⟨_, ht, ht'⟩ := hw.1 x hx.2.1
    refine ⟨ht, ht', ?_⟩
    intro z q hz v
    rw [realize hg hs hw hd hc hx.2.1]
    dsimp only [raw]
    split
    · rfl
    · rename_i hn
      exact (hn ht).elim
  · intro x hx
    exact if_neg hx
  · intro x z _ v
    change HasDerivAt (fun s : ℝ => S.form p (F (s • x)) z v)
      (S.form p (fderiv ℝ F 0 x) z v) 0
    rw [hder.fderiv, hL]
    have hline : HasDerivAt (fun s : ℝ => s • x) x 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const x
    have hpoint := (atPoint hd hc z v).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => raw S p (pts p) y z v)
        (fderiv ℝ (fun y => raw S p (pts p) y z v) 0) ((0 : ℝ) • x) := by
      rw [zero_smul]
      exact hpoint
    apply (hcomp.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
    have hlim : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hline.continuousAt.tendsto
    filter_upwards [hlim.eventually hsmall] with s hs'
    change S.form p (extendByZero S p (pts p) R (s • x)) z v = _
    rw [realize hg hs hw hd hc hs']
    rfl

private theorem tupleExt (a b : GWTuple g.D.S.input) (h : a.base = b.base)
    (hm : ∀ x y, x.val = y.val → a.map x = b.map y)
    (ht : ∀ i, (a.pts i).val = (b.pts i).val) (he : a.param = b.param) : a = b := by
  cases a with
  | mk a m t e =>
    cases b with
    | mk b n u f =>
      change a = b at h
      subst b
      have em : m = n := funext fun x => hm x x rfl
      have et : t = u := funext fun i => Subtype.ext (ht i)
      change e = f at he
      rw [em, et, he]

private theorem centerTuple (hg : g.Good) {t : Picks S 0} (hR : 0 < R)
    (hw : Window S 0 t R) : moving S 0 t 0 = g.D.S.center := by
  have hbase : g.D.base 0 = g.D.S.s := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have horg : g.D.origin.val.val = g.D.S.center := hg.1.2.2.2.2.2.1
  have hpt : g.D.S.center.IsModuliPoint g.D.S.input := horg ▸ g.D.origin.val.property
  have hmap (x : g.D.C 0) (y : g.D.S.P.F.fibre g.D.S.s) (h : x.val = y.val) :
      (moving S 0 t 0).map x = g.D.S.center.map y := by
    dsimp only [moving]
    rw [map_zero, Pi.zero_apply, (hg.2.2.2.1.2.2.2.2.2.1 _).2.1]
    exact hg.2.2.2.2.1.1 y x h.symm
  refine tupleExt (g := g) _ _ hbase hmap ?_ ?_
  · intro i
    obtain ⟨hdom, _, hp⟩ := hw.1 0 (by simpa only [norm_zero])
    let y := g.D.S.center.pts i
    let x : g.D.C 0 := ⟨y.val, (show g.D.S.P.F.proj y.val = g.D.S.s from y.property).trans hbase.symm⟩
    have hx : (moving S 0 t 0).map x ∈ (g.D.S.input.Dpt i).interior := by
      rw [hmap x y rfl]
      exact hpt.choose_spec.2.2.2.1 i
    have he : t 0 i = x := (hdom.2.2.2 i).unique ⟨(hp i).1, (hp i).2.1⟩
      ⟨(hg.2.2.2.2.2.1 i).2.1, hx⟩
    exact congrArg Subtype.val he
  · dsimp only [moving]
    rw [map_zero, add_zero]

private theorem centerRaw (hg : g.Good) {t : Picks S 0} (hR : 0 < R)
    (hw : Window S 0 t R) : raw S 0 t 0 = 0 := by
  have horg : g.D.origin.val.val = g.D.S.center := hg.1.2.2.2.2.2.1
  have hpt : (moving S 0 t 0).IsModuliPoint g.D.S.input := by
    rw [centerTuple hg hR hw, ← horg]
    exact g.D.origin.val.property
  funext z v
  dsimp only [raw, Pi.zero_apply]
  split
  · rename_i hx
    split
    · rw [GWTuple.residualSection_eq_zero g.D.S.input hpt hx z v, map_zero]
    · rfl
  · rfl

/-- Use a disk index witnessed at the central incidence for arbitrary parameters.
When there are no labels, no nonempty fibre is needed. -/
private theorem globalPoints
    (h : ∀ᶠ p in 𝓝 (0 : g.D.P), ∃ t : Picks S p, Window S p t R) :
    ∃ pts : ∀ p, Picks S p, ∀ᶠ p in 𝓝 (0 : g.D.P), Window S p (pts p) R := by
  obtain ⟨t₀, ht₀⟩ := h.self_of_nhds
  let idx : Fin I.r → Fin g.c.m := fun i => (ht₀.2 i).choose
  let pts : ∀ p, Picks S p := fun p =>
    @dite _ (∃ t : Picks S p, Window S p t R) (Classical.propDecidable _)
      (fun hp => hp.choose)
      (fun _ => fun _ i => g.c.pos p (idx i) 0)
  refine ⟨pts, ?_⟩
  filter_upwards [h] with p hp
  dsimp only [pts]
  rw [dif_pos hp]
  exact hp.choose_spec

theorem assemble (branches : Branches) (disks : Disks) (cylinders : Cylinders) :
    ResidualExist := by
  intro I g S hg hs
  obtain ⟨R, hR, hw⟩ := branches I g S hg hs
  obtain ⟨pts, ht⟩ := globalPoints hw
  have hd := disks I g S hg hs
  have hc := cylinders I g S hg hs
  refine ⟨fun p => extendByZero S p (pts p) R, pts, R, hR, ?_, ?_, ?_⟩
  · have hs₀ := hs.2.self_of_nhds
    have hw₀ := ht.self_of_nhds
    apply hs₀.2.2.2.2.2
    rw [realize hg hs₀ hw₀ (hd.self_of_nhds _ _ hR hw₀) (hc.self_of_nhds _ _ hR hw₀)
      (by simpa only [norm_zero]), centerRaw hg hR hw₀, map_zero]
  · refine ⟨R/2, half_pos hR, ?_⟩
    filter_upwards [ht] with p hp
    exact fun x hx => (hp.1 x (hx.trans_lt (half_lt_self hR))).1
  · filter_upwards [hs.2, ht, hd, hc] with p hp hw' hd' hc'
    exact equation hg pts hR hp hw' (hd' _ _ hR hw') (hc' _ _ hR hw')

theorem proved : ResidualExist :=
  assemble
    (@ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.Basic.proved)
    (@ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Basic.proved)
    (@ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.Basic.proved)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Basic
end

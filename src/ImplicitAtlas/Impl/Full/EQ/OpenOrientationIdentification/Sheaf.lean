import ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification.Cycles
import ImplicitAtlas.Impl.Full.EQ.OpenOrientationGermTransfer.Cycles
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Sheaf
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Forward.Basic

/-!
Pardon, arXiv:1309.2370v6, Definition 4.1.3. The identification induced on an open restriction
of an atlas and its sheaf condition. The map of regular zero sets is an open embedding. A
regular section of the small atlas is pushed to the large one by pushing relative cycles
forward, and conversely pulled back by excision.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom)
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
  (lineCast lineCast_heq regularZero_ext fibCast fibCast_heq isPulledBackSection_congr)
open ImplicitAtlas.Full.EQ.OpenOrientation (ChartPair)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata
  (pbSystem pbFib pbSub pbOfSection pbFib_germ)

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096

/-! ### Pulled back sections of a pulled back system -/

section Pulled

variable {R : Type} [CommRing R] {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  (O : GA.OrientationSystem Y R) (f : Z → Y) (hf : Continuous f)

theorem isPulledBackSection_pb {T : Type} [TopologicalSpace T] (g : T → Z) (hg : Continuous g)
    (s : ∀ t, (pbSystem O f hf).fiber (g t)) :
    GA.IsPulledBackSection (pbSystem O f hf) g s ↔
      GA.IsPulledBackSection O (fun t => f (g t)) (fun t => pbFib O f hf (g t) (s t)) := by
  constructor
  · intro h t
    obtain ⟨W, ht, V, hV, a, ha⟩ := h t
    let a' : pbSub O f V := a
    obtain ⟨V', b, W', hz, e⟩ := a'.2 ⟨g t, hV ⟨t, ht⟩⟩
    let W'' : Opens T := W ⊓ Opens.comap ⟨g, hg⟩ W'
    have hb : ∀ u : W'', ∃ h : f (g u.val) ∈ V',
        pbFib O f hf (g u.val) (s u.val) =
          HA.openGerm O.openModule V' (f (g u.val)) h b := by
      intro u
      have hu : g u.val ∈ V := hV ⟨u.val, u.property.1⟩
      obtain ⟨h1, e1⟩ := e ⟨g u.val, hu⟩ u.property.2
      refine ⟨h1, ?_⟩
      have h2 : s u.val = HA.openGerm (pbSystem O f hf).openModule V (g u.val) hu a :=
        ha ⟨u.val, u.property.1⟩
      rw [h2]
      exact (pbFib_germ O f hf (g u.val) V hu a').trans e1
    exact ⟨W'', ⟨ht, hz⟩, V', fun u => (hb u).1, b, fun u => (hb u).2⟩
  · intro h t
    obtain ⟨W, ht, V, hV, a, ha⟩ := h t
    let U : Opens Z := Opens.comap ⟨f, hf⟩ V
    let W' : Opens T := W
    have hU : ∀ u : W', g u.val ∈ U := fun u => hV u
    refine ⟨W', ht, U, hU, pbOfSection O f hf V a U (fun _ hz => hz), fun u => ?_⟩
    apply (pbFib O f hf (g u.val)).injective
    exact (ha u).trans (pbFib_germ O f hf (g u.val) U (hU u)
      (pbOfSection O f hf V a U (fun _ hz => hz))).symm

end Pulled

/-! ### The regular zero sets -/

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X₀]
  [CompactSpace X₀] [T2Space X₀] {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
  {M : GA.Atlas X ι d} {N : GA.Atlas X₀ ι₀ d₀} {r : ι₀ ≃ ι} {j : X₀ → X}
  {V : ∀ I, Set (M.charts.space I)} (H : GA.OpenRestriction M r N.toPre j V)

theorem footPull (I : Finset ι₀) (x : X₀) (y : N.Regular I)
    (hf : GA.Foot M.transitions ∅ (I.image r) (chi H I y).val (M.base (j x))) :
    GA.Foot N.transitions ∅ I y.val (N.base x) := by
  have key : ∀ {J : Finset ι}, J = ∅ → ∀ (w : M.charts.space (I.image r))
      (u : M.charts.space J) (u' : M.charts.space ∅), HEq u u' →
      GA.Foot M.transitions ∅ (I.image r) w u' →
      GA.Foot M.transitions J (I.image r) w u := by
    intro J hJ w u u' hu hF
    subst hJ
    rw [eq_of_heq hu]
    exact hF
  exact (H.foot_iff ∅ I y.val (N.base x)).2
    (key (Finset.image_empty r) _ _ _ (H.base x) hf)

/-- The map of regular zero sets. -/
def zmap (I : Finset ι₀) (z : GA.RegularZero N I) : GA.RegularZero M (I.image r) :=
  ⟨j z.base, chi H I z.chart, footPush H I z.base z.chart z.foot⟩

theorem zmap_open (hj : IsOpenEmbedding j) (I : Finset ι₀) : IsOpenEmbedding (zmap H I) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · apply continuous_induced_rng.2
    exact (hj.continuous.prodMap (chi H I).continuous).comp
      (GA.RegularZero.continuous_toProd N I)
  · intro a b h
    exact regularZero_ext _ _ (hj.injective (congrArg GA.RegularZero.base h))
      ((chi_open H I).injective (congrArg GA.RegularZero.chart h))
  · intro S hS
    obtain ⟨W, hW, hWS⟩ := isOpen_induced_iff.1 hS
    refine isOpen_induced_iff.2 ⟨Prod.map j (chi H I) '' W,
      (hj.prodMap (chi_open H I)).isOpenMap _ hW, ?_⟩
    ext w
    constructor
    · rintro ⟨⟨x, y⟩, hxy, h⟩
      have h1 : j x = w.base := congrArg Prod.fst h
      have h2 : chi H I y = w.chart := congrArg Prod.snd h
      have hft : GA.Foot M.transitions ∅ (I.image r) (chi H I y).val (M.base (j x)) := by
        rw [h1, h2]
        exact w.foot
      let z : GA.RegularZero N I := ⟨x, y, footPull H I x y hft⟩
      have hz : z ∈ S := by
        rw [← hWS]
        exact hxy
      exact ⟨z, hz, regularZero_ext _ _ h1 h2⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← hWS] at hz
      exact ⟨(z.base, z.chart), hz, rfl⟩

/-! ### The identification -/

variable (hd : d₀ = d) (hj : IsOpenEmbedding j)

section Ident

variable {R : Type} [CommRing R] (O : GA.OrientationSystem X R)
  (a : GA.OrientationIdentification M R O)

/-- The identification induced on the open restriction. -/
def ident : GA.OrientationIdentification N R (pbSystem O j hj.continuous) := fun I x y p =>
  (pbFib O j hj.continuous x).trans
    ((a (I.image r) (j x) (chi H I y) (footPush H I x y p)).trans
      (LinearEquiv.arrowCongr (obsEq H (memI I)).symm (chartEq H hd I y).symm))

theorem chartEq_ident (I : Finset ι₀) (x : X₀) (y : N.Regular I)
    (p : GA.Foot N.transitions ∅ I y.val (N.base x))
    (v : (pbSystem O j hj.continuous).fiber x) (w : GA.ObsLine N.lab I R) :
    chartEq H hd I y (ident H hd hj O a I x y p v w) =
      a (I.image r) (j x) (chi H I y) (footPush H I x y p)
        (pbFib O j hj.continuous x v) (obsEq H (memI I) w) := by
  change chartEq H hd I y ((chartEq H hd I y).symm
    (a (I.image r) (j x) (chi H I y) (footPush H I x y p)
      (pbFib O j hj.continuous x v) (obsEq H (memI I) w))) = _
  exact (chartEq H hd I y).apply_symm_apply _

end Ident

section HomPush

variable {R : Type} [CommRing R]

/-- Push a homomorphism from the obstruction line to the chart line to the large atlas. -/
def homPush (I : Finset ι₀) (y : N.Regular I) (y' : M.Regular (I.image r))
    (h : chi H I y = y')
    (φ : GA.ObsLine N.lab I R →ₗ[R] GA.chartLine N I y R) :
    GA.ObsLine M.lab (I.image r) R →ₗ[R] GA.chartLine M (I.image r) y' R :=
  (lineCast h).toLinearMap ∘ₗ (chartEq H hd I y).toLinearMap ∘ₗ φ ∘ₗ
    (obsEq H (memI I)).symm.toLinearMap

theorem homPush_apply (I : Finset ι₀) (y : N.Regular I) (y' : M.Regular (I.image r))
    (h : chi H I y = y') (φ : GA.ObsLine N.lab I R →ₗ[R] GA.chartLine N I y R)
    (w : GA.ObsLine M.lab (I.image r) R) :
    homPush H hd I y y' h φ w =
      lineCast h (chartEq H hd I y (φ ((obsEq H (memI I)).symm w))) := rfl

end HomPush

/-! ### The sheaf condition -/

theorem sheaf_ident (O : GA.OrientationSystem X ℤ) (a : GA.OrientationIdentification M ℤ O)
    (ha : GA.SheafIdentification M ℤ O a) :
    GA.SheafIdentification N ℤ (pbSystem O j hj.continuous) (ident H hd hj O a) := by
  intro I S hS
  have hz := zmap_open H hj I
  let S1 : Set (GA.RegularZero M (I.image r)) := zmap H I '' S
  have hS1 : IsOpen S1 := hz.isOpenMap _ hS
  let fwd : S → S1 := fun z => ⟨zmap H I z.1, ⟨z.1, z.2, rfl⟩⟩
  have hfwd : Continuous fwd := (hz.continuous.comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective fwd := by
    constructor
    · intro u v h
      exact Subtype.ext (hz.injective (congrArg Subtype.val h))
    · rintro ⟨w, z, hzS, rfl⟩
      exact ⟨⟨z, hzS⟩, rfl⟩
  have hopen : IsOpenMap fwd := by
    intro U hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_induced_iff.2 ⟨zmap H I '' (W ∩ S), hz.isOpenMap _ (hW.inter hS), ?_⟩
    ext w
    constructor
    · rintro ⟨u, hu, huw⟩
      exact ⟨⟨u, hu.2⟩, hu.1, Subtype.ext huw⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.1, ⟨hu, u.2⟩, rfl⟩
  let E : S ≃ₜ S1 := Homeomorph.homeomorphOfContinuousOpen (Equiv.ofBijective fwd hbij) hfwd hopen
  let ψ : C(S, S1) := ⟨E, E.continuous⟩
  let ψ' : C(S1, S) := ⟨E.symm, E.symm.continuous⟩
  have hψ : ∀ z : S, ψ' (ψ z) = z := fun z => E.symm_apply_apply z
  have hψ' : ∀ w : S1, ψ (ψ' w) = w := fun w => E.apply_symm_apply w
  have hbase : ∀ w : S1, j (ψ' w).1.base = w.1.base := fun w =>
    congrArg (fun u : S1 => u.1.base) (hψ' w)
  have hchart : ∀ w : S1, chi H I (ψ' w).1.chart = w.1.chart := fun w =>
    congrArg (fun u : S1 => u.1.chart) (hψ' w)
  obtain ⟨h1, h2⟩ := ha (I.image r) S1 hS1
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs1 := GA.IsPulledBackSection.comap (pbSystem O j hj.continuous) hs ψ' ψ'.continuous
    have hs2 := (isPulledBackSection_pb O j hj.continuous (fun w : S1 => (ψ' w).1.base)
      ((GA.RegularZero.pr₁ N I).continuous.comp
        (continuous_subtype_val.comp ψ'.continuous)) _).1 hs1
    have hf : (fun w : S1 => j (ψ' w).1.base) = (fun w : S1 => w.1.base) := funext hbase
    have hs3 := isPulledBackSection_congr O hf _
      (fun w => fibCast O (hbase w) (pbFib O j hj.continuous _ (s (ψ' w))))
      (fun w => (fibCast_heq O _ _).symm) hs2
    have hr1 := h1 _ hs3
    have hcong : ∀ z1 z2 : S, z1 = z2 →
        HEq (pbFib O j hj.continuous z1.1.base (s z1))
          (pbFib O j hj.continuous z2.1.base (s z2)) := by
      rintro z1 z2 rfl
      rfl
    intro z0
    obtain ⟨K', hK', Hc⟩ := hr1 (ψ z0)
    have hint : z0.1.chart ∈ (chi H I) ⁻¹' interior K'.1 := hK'
    obtain ⟨K, hK0i, hK0c⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Forward.exists_compact_nhd_subset
        N I (isOpen_interior.preimage (chi H I).continuous) hint
    have hKK : chi H I '' K.1 ⊆ K'.1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact interior_subset (hK0c hy)
    refine ⟨K, hK0i, fun w => ?_⟩
    obtain ⟨c', hc'⟩ := Hc (obsEq H (memI I) w)
    obtain ⟨c, hc⟩ := excise_cycle (A := N) (B := M) (I := I) (J := I.image r) (chi H I)
      (chi_open H I) (chi_bd H I) (beta H I) (beta_open H I) (fun _ => rfl) (regDim_img H hd I) K' K hKK c'
    refine ⟨c, fun z hzK => ?_⟩
    have hzK' : (ψ z).1.chart ∈ K'.1 := hKK ⟨z.1.chart, hzK, rfl⟩
    have hcz := hc' (ψ z) hzK'
    refine hc z.1.chart hzK (ident H hd hj O a I z.1.base z.1.chart z.1.foot (s z) w) _ ?_ hcz
    have hval : a (I.image r) (ψ z).1.base (ψ z).1.chart (ψ z).1.foot
          (fibCast O (hbase (ψ z)) (pbFib O j hj.continuous _ (s (ψ' (ψ z)))))
          (obsEq H (memI I) w) =
        chartEq H hd I z.1.chart
          (ident H hd hj O a I z.1.base z.1.chart z.1.foot (s z) w) := by
      rw [chartEq_ident]
      have hs4 : fibCast O (hbase (ψ z)) (pbFib O j hj.continuous _ (s (ψ' (ψ z)))) =
          pbFib O j hj.continuous z.1.base (s z) :=
        eq_of_heq ((fibCast_heq O _ _).trans (hcong _ _ (hψ z)))
      rw [hs4]
      rfl
    rw [hval]
    exact at_chartEq H hd I z.1.chart _
  · intro t ht
    let t' := fun w : S1 =>
      homPush H hd I (ψ' w).1.chart w.1.chart (hchart w) (t (ψ' w))
    have ht' : GA.IsRegularSection M (I.image r) ℤ S1 t' := by
      intro w0
      obtain ⟨K, hK, Hc⟩ := ht (ψ' w0)
      have hp : (pairOf H I).Open :=
        ⟨chi_open H I, beta_open H I, fun _ => rfl, chi_bd H I, regDim_img H hd I⟩
      refine ⟨OpenOrientationGermTransfer.imageK (pairOf H I) K,
        OpenOrientationGermTransfer.image_int (pairOf H I) hp K (hchart w0) hK, fun w => ?_⟩
      obtain ⟨c, hc⟩ := Hc ((obsEq H (memI I)).symm w)
      obtain ⟨c', hc'⟩ := OpenOrientationGermTransfer.push (pairOf H I) hp K c
      refine ⟨c', fun w1 hw1 => ?_⟩
      have hz1 : (ψ' w1).1.chart ∈ K.1 := by
        obtain ⟨y, hy, e⟩ := hw1
        have : y = (ψ' w1).1.chart :=
          (chi_open H I).injective (e.trans (hchart w1).symm)
        exact this ▸ hy
      have key : ∀ (y : M.Regular (I.image r)) (e : chi H I (ψ' w1).1.chart = y),
          (pairOf H I).At (ψ' w1).1.chart y (t (ψ' w1) ((obsEq H (memI I)).symm w))
            (lineCast e (chartEq H hd I (ψ' w1).1.chart
              (t (ψ' w1) ((obsEq H (memI I)).symm w)))) := by
        intro y e
        subst e
        exact at_chartEq H hd I (ψ' w1).1.chart _
      have hat : (pairOf H I).At (ψ' w1).1.chart w1.1.chart
          (t (ψ' w1) ((obsEq H (memI I)).symm w)) (t' w1 w) := key _ (hchart w1)
      exact hc' hat (hc (ψ' w1) hz1)
    have hpb := GA.IsPulledBackSection.comap O (h2 t' ht') ψ ψ.continuous
    have hcong : ∀ (b : GA.ObsLine N.lab I ℤ) (z1 z2 : S), z1 = z2 →
        HEq (chartEq H hd I z1.1.chart (t z1 b)) (chartEq H hd I z2.1.chart (t z2 b)) := by
      rintro b z1 z2 rfl
      rfl
    have hq : ∀ z : S,
        (a (I.image r) (ψ z).1.base (ψ z).1.chart (ψ z).1.foot).symm (t' (ψ z)) =
          pbFib O j hj.continuous z.1.base
            ((ident H hd hj O a I z.1.base z.1.chart z.1.foot).symm (t z)) := by
      intro z
      rw [LinearEquiv.symm_apply_eq]
      refine DFunLike.ext _ _ (fun w => ?_)
      have h3 := chartEq_ident H hd hj O a I z.1.base z.1.chart z.1.foot
        ((ident H hd hj O a I z.1.base z.1.chart z.1.foot).symm (t z))
        ((obsEq H (memI I)).symm w)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h3
      refine Eq.trans ?_ h3
      rw [homPush_apply]
      apply eq_of_heq
      exact (lineCast_heq _ _).trans (hcong _ _ _ (hψ z))
    refine (isPulledBackSection_pb O j hj.continuous (fun z : S => z.1.base)
      ((GA.RegularZero.pr₁ N I).continuous.comp continuous_subtype_val) _).2 ?_
    exact isPulledBackSection_congr O rfl _ _ (fun z => heq_of_eq (hq z)) hpb

end ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification
end

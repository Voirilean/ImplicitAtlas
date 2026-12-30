import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Levels
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Restriction

/-! Pull back the regular and closed-stratum orientation systems. For an
open restriction the lines themselves do not acquire a tensor twist. -/

noncomputable section
open Set Topology
namespace ImplicitAtlas.Full.VA.OpenRestrict

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

variable {X X₀ S S₀ : Type}
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
  [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
  {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
  {A : StratifiedAtlas X S ι d} {f : ι₀ ≃ ι}
  {lab₀ : GA.Labels.{0, 0} ι₀} {P : GA.PreAtlas X₀ lab₀}
  {j : X₀ → X} {V : ∀ I : Finset ι, Set (A.atlas.charts.space I)}
  (R : GA.OpenRestriction A.atlas f P j V) (φ : S₀ ↪o S)
  (hv : ∀ (I : Finset ι) (y : A.atlas.charts.space I), y ∈ V I →
      A.chartLevel I y ∈ Set.range φ)
  (hP : P.Valid d)

def orient : StratumOrientationData S₀ (base R φ hv).dim where
  line s := A.orientData.line (φ s)
  coboundary _ _ h hd := A.orientData.coboundary (φ.monotone h) hd
  coboundary_odd _ _ h hd := A.orientData.coboundary_odd (φ.monotone h) hd

def reg (I : Finset ι₀) (y : ↥(P.charts.reg I)) : A.atlas.Regular (I.image f) :=
  ⟨R.e I y.val, (R.reg I y.val).mp y.property⟩

theorem reg_cont (I : Finset ι₀) : Continuous (reg R I) :=
  ((R.openEmbedding I).continuous.comp continuous_subtype_val).subtype_mk _

abbrev locus (I : Finset ι₀) (s : S₀) :=
  ↥(regClosedStratum (GA.Atlas.ofPre P hP) (level R φ hv) I s)

def str (I : Finset ι₀) (s : S₀) (y : locus R φ hv hP I s) :
    ↥(regClosedStratum A.atlas A.chartLevel (I.image f) (φ s)) :=
  ⟨reg R I y.val, by
    change A.chartLevel (I.image f) (R.e I y.val.val) ≤ φ s
    rw [← level_eq R φ hv, φ.le_iff_le]
    exact y.property⟩

theorem str_cont (I : Finset ι₀) (s : S₀) : Continuous (str R φ hv hP I s) :=
  ((reg_cont R I).comp continuous_subtype_val).subtype_mk _

def ambient (I : Finset ι₀) : GA.OrientationSystem ↥(P.charts.reg I) ℤ :=
  pbSystem (A.normalCompat.regOrient (I.image f)) (reg R I) (reg_cont R I)

def closed (I : Finset ι₀) (s : S₀) : GA.OrientationSystem (locus R φ hv hP I s) ℤ :=
  pbSystem (A.normalCompat.stratumOrient (I.image f) (φ s)) (str R φ hv hP I s)
    (str_cont R φ hv hP I s)

def alpha (I : Finset ι₀) (y : ↥(P.charts.reg I)) :
    (ambient R I).fiber y ≃ₗ[ℤ] (A.normalCompat.regOrient (I.image f)).fiber (reg R I y) :=
  intFib (A.normalCompat.regOrient (I.image f)) (reg R I) (reg_cont R I) y

def gamma (I : Finset ι₀) (s : S₀) (y : locus R φ hv hP I s) :
    (closed R φ hv hP I s).fiber y ≃ₗ[ℤ]
      (A.normalCompat.stratumOrient (I.image f) (φ s)).fiber (str R φ hv hP I s y) :=
  intFib (A.normalCompat.stratumOrient (I.image f) (φ s)) (str R φ hv hP I s)
    (str_cont R φ hv hP I s) y

def normal (I : Finset ι₀) (s : S₀) (y : locus R φ hv hP I s) :
    TensorProduct ℤ ((closed R φ hv hP I s).fiber y) (A.orientData.line (φ s)).carrier ≃ₗ[ℤ]
      (ambient R I).fiber y.val :=
  conjEquiv (TensorProduct.congr (gamma R φ hv hP I s y) (LinearEquiv.refl ℤ _))
    (A.normalCompat.normalIso (I.image f) (φ s) (str R φ hv hP I s y)) (alpha R I y.val)

theorem normal_apply (I : Finset ι₀) (s : S₀) (y : locus R φ hv hP I s)
    (ω : (closed R φ hv hP I s).fiber y) (v : (A.orientData.line (φ s)).carrier) :
    alpha R I y.val (normal R φ hv hP I s y (TensorProduct.tmul ℤ ω v)) =
      A.normalCompat.normalIso (I.image f) (φ s) (str R φ hv hP I s y)
        (TensorProduct.tmul ℤ (gamma R φ hv hP I s y ω) v) := by
  unfold normal
  rw [conjEquiv_mid, TensorProduct.congr_tmul]
  rfl

theorem sections (I : Finset ι₀) (s : S₀) (K : Set (locus R φ hv hP I s))
    (sec : ∀ y : ↥K, (closed R φ hv hP I s).fiber y.val)
    (v : (A.orientData.line (φ s)).carrier) (hs : GA.IsSection (closed R φ hv hP I s) K sec) :
    SecAlong (ambient R I) (Subtype.val : locus R φ hv hP I s → ↥(P.charts.reg I)) K
      (fun z => normal R φ hv hP I s z.val (TensorProduct.tmul ℤ (sec z) v)) := by
  have old : SecAlong (A.normalCompat.stratumOrient (I.image f) (φ s))
      (str R φ hv hP I s) K (fun z => gamma R φ hv hP I s z.val (sec z)) :=
    (secAlong_pb (j := id) (str R φ hv hP I s) (str_cont R φ hv hP I s)
      (A.normalCompat.stratumOrient (I.image f) (φ s)) continuous_id sec).mp
      (secAlong_of_isSection _ K sec hs)
  refine (secAlong_pb (reg R I) (reg_cont R I) (A.normalCompat.regOrient (I.image f))
    continuous_subtype_val _).mpr ?_
  exact secAlong_congr (normal_secAlong A.normalCompat (I.image f) (φ s)
    (str R φ hv hP I s) K (str_cont R φ hv hP I s) _ v old)
    (fun z => normal_apply R φ hv hP I s z.val (sec z) v)

def compat : NormalOrientationCompatibility (base R φ hv) (GA.Atlas.ofPre P hP)
    (level R φ hv) (orient R φ hv) where
  regOrient := ambient R
  stratumOrient := closed R φ hv hP
  boundaryIso I s t h hd y :=
    conjEquiv (gamma R φ hv hP I t ⟨y.val, le_trans y.property h⟩)
      (A.normalCompat.boundaryIso (I.image f) (φ.monotone h) hd (str R φ hv hP I s y))
      (gamma R φ hv hP I s y)
  footRegIso I J y x hf :=
    conjEquiv (alpha R I x)
      (A.normalCompat.footRegIso (I.image f) (J.image f) (reg R J y) (reg R I x)
        ((R.foot_iff I J y.val x.val).mp hf))
      (alpha R J y)
  footStratumIso I J s y x hf :=
    conjEquiv (gamma R φ hv hP I s x)
      (A.normalCompat.footStratumIso (I.image f) (J.image f) (φ s)
        (str R φ hv hP J s y) (str R φ hv hP I s x) ((R.foot_iff I J y.val.val x.val.val).mp hf))
      (gamma R φ hv hP J s y)
  normalIso := normal R φ hv hP
  normalIso_sections I s K sec v h := by
    refine isSection_image IsInducing.subtypeVal (sections R φ hv hP I s K sec v h) _ fun z => ?_
    have key : ∀ (y : ↥K) (hy : y.val.val = z.val.val),
        (hy ▸ normal R φ hv hP I s y.val (TensorProduct.tmul ℤ (sec y) v) :
          (ambient R I).fiber z.val.val) =
        normal R φ hv hP I s z.val (TensorProduct.tmul ℤ (sec z) v) := by
      intro y hy
      have : y = z := Subtype.ext (Subtype.ext hy)
      subst y
      rfl
    exact key _ _
  foot_compat I J s y x hf ω v := by
    apply (alpha R J y.val).injective
    refine (normal_apply R φ hv hP J s y _ v).trans ?_
    rw [conjEquiv_mid, conjEquiv_mid]
    refine Eq.trans ?_ (congrArg
      (A.normalCompat.footRegIso (I.image f) (J.image f) (reg R J y.val) (reg R I x.val)
        ((R.foot_iff I J y.val.val x.val.val).mp hf))
      (normal_apply R φ hv hP I s x ω v)).symm
    exact A.normalCompat.foot_compat (I.image f) (J.image f) (φ s)
      (str R φ hv hP J s y) (str R φ hv hP I s x) ((R.foot_iff _ _ _ _).mp hf)
      (gamma R φ hv hP I s x ω) v
  diagram_611 I s t h hd y ω v := by
    apply (alpha R I y.val).injective
    refine (normal_apply R φ hv hP I t ⟨y.val, le_trans y.property h⟩ _
      (A.orientData.coboundary (φ.monotone h) hd v)).trans ?_
    refine Eq.trans ?_ (normal_apply R φ hv hP I s y ω v).symm
    rw [conjEquiv_symm_mid]
    exact A.normalCompat.diagram_611 (I.image f) (φ.monotone h) hd (str R φ hv hP I s y)
      (gamma R φ hv hP I s y ω) v
  boundaryIso_anticomm I s t₁ t₂ w h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' hne y θ := by
    apply (gamma R φ hv hP I s y).injective
    rw [map_neg, conjEquiv_mid, conjEquiv_mid, conjEquiv_mid, conjEquiv_mid]
    exact A.normalCompat.boundaryIso_anticomm (I.image f)
      (φ.monotone h₁) (φ.monotone h₁') (φ.monotone h₂) (φ.monotone h₂') d₁ d₁' d₂ d₂'
      (φ.injective.ne hne) (str R φ hv hP I s y)
      (gamma R φ hv hP I w ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩ θ)

end ImplicitAtlas.Full.VA.OpenRestrict
end

import ImplicitAtlas.Specs.Full.GW.EquivariantLocalStageSplit
import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalBanachStages

/-!
# Three-Subcard Flat Split Contracts for `XT3_GW_ELS_BANACH_TRIV` (`PinnedBanachStage`)

Splits `PinnedBanachStage` into three independent flat subcards:
1. `SmoothFibreDataStage` (`XT3_GW_ELS_BT_FIBRE`): `C^∞` Ehresmann local fibre trivialization of
   `tf.Q.F.proj` near `tf.a_Q (e x)` and the induced continuous local section `sec z c₀`.
2. `PointModelFamilyStage` (`XT3_GW_ELS_BT_POINTS`): open neighborhood `U ⊆ tf.U` carrying a
   branch-compatible family `pm : ∀ z ∈ U, PointModel tf z` of fixed-order regular vertical models.
3. `PinnedBanachCoreStage` (`XT3_GW_ELS_BT_OP`): given `(tf, fd, pmf, N₀, b₀, b₀_reg, pkg)`,
   constructs `PinnedBanachCore` (`D_vert`, `contD_vert`, `hD_vert`, `onto_vert`, `compact`,
   `P_U`, `R`, `hD_at`, `hJ_at`, `hK_at`, `eval_cont`, `T_map`, `T_cont`, `P_U_eval`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.EquivariantLocalStageSplit
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.EquivariantLocalStageBanachSplit

section SubcardStructures

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]

/-- Projection `(u, v, ev, t) ↦ (v, ev)` from `Base g n × N₀.U × N₀.E × N₀.E` to `N₀.U × N₀.E`. -/
def projVertBase {r₀ : StableThickened J β α} (N₀ : Vertical.Model r₀.val fixedOrder 2) :
    (Base g n × N₀.U × N₀.E × N₀.E) →L[ℝ] (N₀.U × N₀.E) :=
  ((ContinuousLinearMap.fst ℝ N₀.U (N₀.E × N₀.E)).prod
    ((ContinuousLinearMap.fst ℝ N₀.E N₀.E).comp
      (ContinuousLinearMap.snd ℝ N₀.U (N₀.E × N₀.E)))).comp
    (ContinuousLinearMap.snd ℝ (Base g n) (N₀.U × N₀.E × N₀.E))

/-- Subcard 1 data: `C^∞` Ehresmann local fibre trivialization of `tf.Q.F.proj` near `tf.a_Q (e x)`
and the induced continuous local section `sec z c₀`. -/
structure SmoothFibreData {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x) where
  U : Set ↥(locus J β α)
  isOpen_U : IsOpen U
  mem_U : x ∈ U
  U_sub : U ⊆ tf.U
  V_B : Set tf.Q.B
  isOpen_V_B : IsOpen V_B
  img_sub_V_B : ∀ z ∈ U, tf.a_Q (e z) ∈ V_B
  triv : tf.Q.B × tf.r₀.val.domain.curve.N → tf.Q.T
  contMDiffOn_triv :
    ContMDiffOn (𝓘(ℝ, BaseModel g (n + 3)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g (n + 3)) ∞
      triv (V_B ×ˢ Set.univ)
  triv_proj : ∀ b ∈ V_B, ∀ p : tf.r₀.val.domain.curve.N, tf.Q.F.proj (triv (b, p)) = b
  triv_central : ∀ c : tf.r₀.val.domain.curve.C, ∃ p : tf.r₀.val.domain.curve.N,
    tf.r₀.val.domain.curve.ν p = c ∧
    triv (tf.a_Q (e x), p) = (tf.Q.realise (tf.a_Q (e x)) (tf.iso₀.hom c)).val
  triv_bij : ∀ b (hb : b ∈ V_B),
    Function.Bijective (fun p : tf.r₀.val.domain.curve.N =>
      (⟨triv (b, p), triv_proj b hb p⟩ : tf.Q.F.fibre b))
  sec : ↥(locus J β α) → tf.r₀.val.domain.curve.C → tf.Q.T
  sec_cont : ∀ c₀, ContinuousOn (fun z => sec z c₀) U
  sec_proj : ∀ z ∈ U, ∀ c₀, tf.Q.F.proj (sec z c₀) = tf.a_Q (e z)
  sec_central : ∀ c₀, sec x c₀ = (tf.Q.realise (tf.a_Q (e x)) (tf.iso₀.hom c₀)).val
  sec_mem_chart : ∀ c₀, ∀ᶠ z in 𝓝 x,
    tf.U_Q (e z, sec z c₀) ∈ (chartAt V (tf.r₀.val.u c₀)).source
  sec_from_triv : ∀ c₀, ∃ p₀ : tf.r₀.val.domain.curve.N,
    tf.r₀.val.domain.curve.ν p₀ = c₀ ∧ ∀ z ∈ U, sec z c₀ = triv (tf.a_Q (e z), p₀)

/-- Subcard 2 data: open neighborhood `U ⊆ tf.U` carrying a branch-compatible family of
fixed-order regular vertical models `PointModel tf z`. -/
structure PointModelFamily {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x) where
  U : Set ↥(locus J β α)
  isOpen_U : IsOpen U
  mem_U : x ∈ U
  U_sub : U ⊆ tf.U
  pm : ∀ z ∈ U, PointModel tf z

/-- Subcard 3 data: core Banach Fredholm family and pointwise parallel-transport evaluation over
`(tf, fd, pmf, N₀, b₀)`. The complex-linear part `C` and its continuity / Fredholm property are
derived algebraically in the parent reduction. -/
structure PinnedBanachCore {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x)
    (fd : SmoothFibreData tf)
    (pmf : PointModelFamily tf)
    (N₀ : Vertical.Model tf.r₀.val fixedOrder 2)
    (b₀ : Vertical.Chart N₀) where
  U : Set ↥(locus J β α)
  isOpen_U : IsOpen U
  mem_U : x ∈ U
  U_sub_fd : U ⊆ fd.U
  U_sub_pmf : U ⊆ pmf.U
  I : ContinuousComplexStruct (Base g n × N₀.U × N₀.E × N₀.E)
  K : ContinuousComplexStruct N₀.Y
  D_vert : ↥(locus J β α) → ((N₀.U × N₀.E) →L[ℝ] N₀.Y)
  contD_vert : ContinuousOn D_vert U
  hD_vert : ∀ z ∈ U, fredholmCondition (D_vert z)
  onto_vert : ∀ z ∈ U, Function.Surjective (D_vert z)
  compact : ∀ z ∈ U, IsCompactOperator
    (complexLinearPart I K ((D_vert z).comp (projVertBase (g := g) (n := n) N₀)) -
      (D_vert z).comp (projVertBase (g := g) (n := n) N₀))
  P_U : ∀ z (hz : z ∈ U), (pmf.pm z (U_sub_pmf hz)).N.U ≃L[ℝ] N₀.U
  R : ∀ z (hz : z ∈ U), (pmf.pm z (U_sub_pmf hz)).N.Y ≃L[ℝ] N₀.Y
  hD_at : ∀ z (hz : z ∈ U), ∀ v ev,
    D_vert z (P_U z hz v, ((pmf.pm z (U_sub_pmf hz)).N.coeff.trans N₀.coeff.symm) ev) =
      R z hz (fderiv ℝ (pmf.pm z (U_sub_pmf hz)).b.F (pmf.pm z (U_sub_pmf hz)).b.center (v, ev))
  hJ_at : ∀ z (hz : z ∈ U), ∀ u v ev t, ∃ v' : (pmf.pm z (U_sub_pmf hz)).N.U,
    I.J (u, P_U z hz v, ((pmf.pm z (U_sub_pmf hz)).N.coeff.trans N₀.coeff.symm) ev,
          ((pmf.pm z (U_sub_pmf hz)).N.coeff.trans N₀.coeff.symm) t) =
      (Complex.I • u, P_U z hz v',
        ((pmf.pm z (U_sub_pmf hz)).N.coeff.trans N₀.coeff.symm) (-t),
        ((pmf.pm z (U_sub_pmf hz)).N.coeff.trans N₀.coeff.symm) ev) ∧
    ∀ c, (pmf.pm z (U_sub_pmf hz)).N.ξ v' c =
      J.ac.endo ((pmf.pm z (U_sub_pmf hz)).r.val.u c) ((pmf.pm z (U_sub_pmf hz)).N.ξ v c)
  hK_at : ∀ z (hz : z ∈ U), ∀ y p w,
    (pmf.pm z (U_sub_pmf hz)).N.η ((R z hz).symm (K.J (R z hz y))) p w =
      J.ac.endo ((pmf.pm z (U_sub_pmf hz)).r.val.u
        ((pmf.pm z (U_sub_pmf hz)).r.val.domain.curve.ν p))
        ((pmf.pm z (U_sub_pmf hz)).N.η y p w)
  eval_cont : ∀ c₀ : tf.r₀.val.domain.curve.C, Continuous (fun v : N₀.U => (N₀.ξ v c₀ : V))
  T_map : ↥(locus J β α) → tf.r₀.val.domain.curve.C → (V →L[ℝ] V)
  T_cont : ∀ c₀, ContinuousOn (fun z => T_map z c₀)
    (U ∩ {z | tf.U_Q (e z, fd.sec z c₀) ∈ (chartAt V (tf.r₀.val.u c₀)).source})
  P_U_eval : ∀ z (hz : z ∈ U), ∀ (v : (pmf.pm z (U_sub_pmf hz)).N.U)
      (c₀ : tf.r₀.val.domain.curve.C) (c : (pmf.pm z (U_sub_pmf hz)).r.val.domain.curve.C),
    (tf.Q.realise (tf.a_Q (e z)) ((pmf.pm z (U_sub_pmf hz)).h_iso.hom c)).val = fd.sec z c₀ →
    tf.U_Q (e z, fd.sec z c₀) ∈ (chartAt V (tf.r₀.val.u c₀)).source →
    (N₀.ξ (P_U z hz v) c₀ : V) =
      T_map z c₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (tf.r₀.val.u c₀))
        ((pmf.pm z (U_sub_pmf hz)).r.val.u c) ((pmf.pm z (U_sub_pmf hz)).N.ξ v c))

end SubcardStructures

/-- Subcard 1 stage (`XT3_GW_ELS_BT_FIBRE`). -/
def SmoothFibreDataStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
        SmoothAt e x → ∀ tf : ThreeMarkChartFamily e x, Nonempty (SmoothFibreData tf)))

/-- Subcard 2 stage (`XT3_GW_ELS_BT_POINTS`). -/
def PointModelFamilyStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
        SmoothAt e x → ∀ tf : ThreeMarkChartFamily e x, Nonempty (PointModelFamily tf)))

/-- Subcard 3 stage (`XT3_GW_ELS_BT_OP`). -/
def PinnedBanachCoreStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
        SmoothAt e x →
        ∀ (tf : ThreeMarkChartFamily e x) (fd : SmoothFibreData tf) (pmf : PointModelFamily tf)
          (N₀ : Vertical.Model tf.r₀.val fixedOrder 2) (b₀ : Vertical.Chart N₀),
          b₀.regular → VerticalFredholmPackage tf.r₀ N₀ b₀ →
          Nonempty (PinnedBanachCore tf fd pmf N₀ b₀)))

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.EquivariantLocalStageBanachSplit
end

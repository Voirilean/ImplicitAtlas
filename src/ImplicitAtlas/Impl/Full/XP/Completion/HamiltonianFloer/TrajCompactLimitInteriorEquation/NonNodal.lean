import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.PatchConv
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic

/-!
# Local Holomorphy and Energy Convergence Away from Nodes

For a fixed piece `i`, branch `c`, and height `s₀`, extracts a convergent parameter subsequence
`θSeq → θ₀` in `GT.T_param`, wraps `GT.holomorphic_and_energy` on `DiscChart` balls, and proves
that the lifted limit map `LS.lift` satisfies `CRAt GT.J_big` with local energy convergence at
every non-nodal point of `W`.
-/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit

section LiftSliceDef

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
  {C0 : FloerInteriorC0Limit S Dom ML}

/-- A subsequence of `LP` equipped with convergent graph-target parameters `θSeq → θ₀`
matching the shifted Morse lines at `(i, s₀)`. -/
structure LiftSlice (LP : LimPatch S Dom ML C0) (GT : FloerGraphTarget σ)
    (i : Fin Dom.k) (c : Dom.tree.Branch) (s₀ : ℝ) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  θSeq : ℕ → GT.T_param
  θ₀ : GT.T_param
  param_eq : ∀ k, GT.paramMap (θSeq k) =
    (LP.rep (φ k)).line.line (Dom.pieceIdx (LP.ρ (φ k)) i) (s₀ + Dom.sShift (LP.ρ (φ k)) i)
  θ_tendsto : Tendsto θSeq atTop (𝓝 θ₀)
  param₀ : GT.paramMap θ₀ = ML.line.line i s₀

theorem exists_liftSlice (LP : LimPatch S Dom ML C0) (GT : FloerGraphTarget σ)
    (i : Fin Dom.k) (c : Dom.tree.Branch) (s₀ : ℝ) :
    Nonempty (LiftSlice LP GT i c s₀) := by
  have hsurj : ∀ m, ∃ θ : GT.T_param,
      GT.paramMap θ = (LP.rep m).line.line (Dom.pieceIdx (LP.ρ m) i) (s₀ + Dom.sShift (LP.ρ m) i) :=
    fun m => GT.paramMap_surj _
  choose θ_raw hθ_raw using hsurj
  obtain ⟨θ₀, φ, hφ, hθ_lim⟩ := seqCompact_T_param GT (C0.map i c default) θ_raw
  have hparam_lim : Tendsto (fun k => GT.paramMap (θ_raw (φ k))) atTop (𝓝 (ML.line.line i s₀)) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hML := ML.line_tendsto_of_subseq (C0.ψ₃_mono.comp (LP.idx_mono.comp hφ)).tendsto_atTop
      i {s₀} isCompact_singleton ε hε
    filter_upwards [hML] with k hk
    rw [hθ_raw (φ k), Real.dist_eq]
    exact hk s₀ rfl j
  have hparam_lim' : Tendsto (fun k => GT.paramMap (θ_raw (φ k))) atTop (𝓝 (GT.paramMap θ₀)) :=
    (GT.paramMap_cont.continuousAt.tendsto).comp hθ_lim
  exact ⟨{
    φ := φ
    φ_mono := hφ
    θSeq := fun k => θ_raw (φ k)
    θ₀ := θ₀
    param_eq := fun k => hθ_raw (φ k)
    θ_tendsto := hθ_lim
    param₀ := by
      apply Subtype.ext
      funext j
      have h1 : Tendsto (fun k => (GT.paramMap (θ_raw (φ k))).val j) atTop
          (𝓝 ((GT.paramMap θ₀).val j)) :=
        ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp hparam_lim'
      have h2 : Tendsto (fun k => (GT.paramMap (θ_raw (φ k))).val j) atTop
          (𝓝 ((ML.line.line i s₀).val j)) :=
        ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp hparam_lim
      have hdiff : Tendsto (fun k => dist ((GT.paramMap (θ_raw (φ k))).val j)
          ((GT.paramMap (θ_raw (φ k))).val j)) atTop
          (𝓝 (dist ((GT.paramMap θ₀).val j) ((ML.line.line i s₀).val j))) :=
        h1.dist h2
      exact dist_le_zero.mp (le_of_tendsto hdiff (Eventually.of_forall fun _ => by rw [dist_self]))
  }⟩

namespace LiftSlice

variable {LP : LimPatch S Dom ML C0} {GT : FloerGraphTarget σ}
  {i : Fin Dom.k} {c : Dom.tree.Branch} {s₀ : ℝ}
  (LS : LiftSlice LP GT i c s₀)

def lift (y : AN.RiemannSphere) : GT.X_big :=
  GT.mkPoint (C0.map i c y) (Dom.tree.cylinder i c y).1 ((Dom.tree.cylinder i c y).2 - s₀) LS.θ₀

def discLim (Dc : DiscChart LP.P LP.b0) (z : ℂ) : GT.X_big :=
  LS.lift (LP.qLim Dc z).2

def discSeq (Dc : DiscChart LP.P LP.b0) (k : ℕ) (z : ℂ) : GT.X_big :=
  let m := LS.φ k
  let a := LP.rep m
  let q := LP.qSeq Dc m z
  let p := a.tree.pieceOf q.1
  GT.mkPoint (a.building.map p q.1 q.2) (a.tree.cylinder p q.1 q.2).1
    ((a.tree.cylinder p q.1 q.2).2 - (s₀ + Dom.sShift (LP.ρ m) i)) (LS.θSeq k)

theorem hol_and_energy_on_open (Dc : DiscChart LP.P LP.b0) {k : ℕ}
    (hbV : LP.b (LS.φ k) ∈ Dc.V) {U : Set ℂ} (hU : IsOpen U) (hUr : U ⊆ Metric.ball (0 : ℂ) Dc.r)
    (hdom : ∀ z ∈ U, (LP.qSeq Dc (LS.φ k) z).2 ∈
      AN.cylinderDomain (LP.rep (LS.φ k)).tree.main (LP.rep (LS.φ k)).tree.negEnd
        (LP.rep (LS.φ k)).tree.posEnd
        ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) z).1) (LP.qSeq Dc (LS.φ k) z).1)
    (hpiece : (LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) 0).1 = Dom.pieceIdx (LP.ρ (LS.φ k)) i)
    (hshift : ∀ z ∈ U, |((LP.rep (LS.φ k)).tree.cylinder
      ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) z).1)
      (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 -
      (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i)| < 1) :
    GW.HolomorphicOn GT.J_big (LS.discSeq Dc k) U ∧
    (∀ (t_star : AN.AngleCircle) (s_star ε : ℝ), 0 < ε → ε < 1 / 2 →
      ((LP.qSeq Dc (LS.φ k) 0).1 = (LP.rep (LS.φ k)).tree.main (Dom.pieceIdx (LP.ρ (LS.φ k)) i) →
        ∀ z ∈ U,
          dist ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).1 t_star < ε ∧
          |((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 - s_star| < ε) →
      GW.localEnergy GT.J_big (LS.discSeq Dc k) U ≤
        ENNReal.ofReal GT.C_upper *
          (floerEnergyOn σ (LP.rep (LS.φ k)).toData (LP.qSeq Dc (LS.φ k) '' U) +
            ENNReal.ofReal ((2 * ε) ^ 2))) := by
  set m := LS.φ k
  set a := LP.rep m
  set p := Dom.pieceIdx (LP.ρ m) i
  set ck := (LP.qSeq Dc m 0).1
  have hbr : ∀ z ∈ U, (LP.qSeq Dc m z).1 = ck := fun z hz => LP.qSeq_branch_const Dc hbV (hUr hz)
  have hdom' : ∀ z ∈ U, (LP.qSeq Dc m z).2 ∈
      AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd p ck := by
    intro z hz
    have h1 := hdom z hz
    rw [hbr z hz, hpiece] at h1
    exact h1
  have hshift' : ∀ z ∈ U, |(a.tree.cylinder p ck (LP.qSeq Dc m z).2).2 -
      (s₀ + Dom.sShift (LP.ρ m) i)| < 1 := by
    intro z hz
    have h1 := hshift z hz
    rw [hbr z hz, hpiece] at h1
    exact h1
  obtain ⟨hhol, -, hup⟩ := GT.holomorphic_and_energy a p (s₀ + Dom.sShift (LP.ρ m) i)
    (LS.θSeq k) (LS.param_eq k) ck hpiece U hU (fun z => (LP.qSeq Dc m z).2)
    ((LP.qSeq_hol Dc hbV).mono hUr) ((LP.qSeq_injOn Dc hbV).mono hUr) hdom' hshift'
  have heq : EqOn (LS.discSeq Dc k)
      (fun z => GT.mkPoint (a.building.map p ck (LP.qSeq Dc m z).2)
        (a.tree.cylinder p ck (LP.qSeq Dc m z).2).1
        ((a.tree.cylinder p ck (LP.qSeq Dc m z).2).2 - (s₀ + Dom.sShift (LP.ρ m) i)) (LS.θSeq k)) U := by
    intro z hz
    unfold discSeq
    dsimp only
    have h1 := hbr z hz
    change GT.mkPoint (a.building.map (a.tree.pieceOf (LP.qSeq Dc m z).1) (LP.qSeq Dc m z).1 (LP.qSeq Dc m z).2)
      (a.tree.cylinder (a.tree.pieceOf (LP.qSeq Dc m z).1) (LP.qSeq Dc m z).1 (LP.qSeq Dc m z).2).1
      ((a.tree.cylinder (a.tree.pieceOf (LP.qSeq Dc m z).1) (LP.qSeq Dc m z).1 (LP.qSeq Dc m z).2).2 -
        (s₀ + Dom.sShift (LP.ρ m) i)) (LS.θSeq k) = _
    rw [h1, hpiece]
  have himg : (fun x => (ck, x)) '' ((fun z => (LP.qSeq Dc m z).2) '' U) = LP.qSeq Dc m '' U := by
    ext q
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, Prod.ext (hbr z hz) rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(LP.qSeq Dc m z).2, ⟨z, hz, rfl⟩, Prod.ext (hbr z hz).symm rfl⟩
  refine ⟨holomorphicOn_congr GT.J_big hhol hU heq, ?_⟩
  intro t_star s_star ε hε0 hε1 hbox
  rw [localEnergy_congr GT.J_big hU heq hU.measurableSet Subset.rfl]
  rw [← himg]
  refine hup t_star s_star ε hε0 hε1 fun hcm z hz => ?_
  have h1 := hbox hcm z hz
  rwa [hbr z hz] at h1

theorem tendsto_discSeq (Dc : DiscChart LP.P LP.b0)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀))
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) Dc.r) (hbr0 : (LP.qLim Dc 0).1 = c)
    (hp0 : LP.qLim Dc z₀ ∈ Dom.tree.puncturedNorm i)
    {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    (hdom : ∀ k, (LP.qSeq Dc (LS.φ (τ k)) (z k)).2 ∈
      AN.cylinderDomain (LP.rep (LS.φ (τ k))).tree.main (LP.rep (LS.φ (τ k))).tree.negEnd
        (LP.rep (LS.φ (τ k))).tree.posEnd
        ((LP.rep (LS.φ (τ k))).tree.pieceOf (LP.qSeq Dc (LS.φ (τ k)) (z k)).1)
        (LP.qSeq Dc (LS.φ (τ k)) (z k)).1) :
    Tendsto (fun k => LS.discSeq Dc (τ k) (z k)) atTop (𝓝 (LS.discLim Dc z₀)) := by
  letI := D.curves.points 0 (2 + S.r)
  let ψk : ℕ → ℕ := fun k => LS.φ (τ k)
  have hψk : Tendsto ψk atTop atTop := LS.φ_mono.tendsto_atTop.comp hτ
  have hpt := LP.tendsto_point_qSeq Dc hψk hz hz₀
  have hval := C0.value_tendsto i (LP.qLim Dc z₀) hp0 (fun k => LP.idx (ψk k))
    (LP.idx_mono.tendsto_atTop.comp hψk) (fun k => LP.qSeq Dc (ψk k) (z k)) hdom hpt
  obtain ⟨-, ht, hs⟩ := Dom.punctured_tendsto_of_subseq LP.ρ_mono.tendsto_atTop hψk i
    (LP.qLim Dc z₀) hp0 (fun k => LP.qSeq Dc (ψk k) (z k)) hdom hpt
  have hbrz : (LP.qLim Dc z₀).1 = c := (LP.qLim_branch_const Dc hz₀).trans hbr0
  have hval' : Tendsto (fun k => (LP.rep (ψk k)).building.value (LP.qSeq Dc (ψk k) (z k)))
      atTop (𝓝 (C0.map i c (LP.qLim Dc z₀).2)) := by
    rwa [hbrz] at hval
  have ht' : Tendsto (fun k => ((LP.rep (ψk k)).tree.cylinder
      ((LP.rep (ψk k)).tree.pieceOf (LP.qSeq Dc (ψk k) (z k)).1)
      (LP.qSeq Dc (ψk k) (z k)).1 (LP.qSeq Dc (ψk k) (z k)).2).1)
      atTop (𝓝 (Dom.tree.cylinder i c (LP.qLim Dc z₀).2).1) := by
    rwa [hbrz] at ht
  have hs' : Tendsto (fun k => ((LP.rep (ψk k)).tree.cylinder
      ((LP.rep (ψk k)).tree.pieceOf (LP.qSeq Dc (ψk k) (z k)).1)
      (LP.qSeq Dc (ψk k) (z k)).1 (LP.qSeq Dc (ψk k) (z k)).2).2 -
      (s₀ + Dom.sShift (LP.ρ (ψk k)) i))
      atTop (𝓝 ((Dom.tree.cylinder i c (LP.qLim Dc z₀).2).2 - s₀)) := by
    have h1 := hs.sub_const s₀
    rw [hbrz] at h1
    exact h1.congr fun k => by dsimp only [LimPatch.rep, LimPatch.sub]; ring
  have hθ : Tendsto (fun k => LS.θSeq (τ k)) atTop (𝓝 LS.θ₀) := LS.θ_tendsto.comp hτ
  have hprod := hval'.prod_mk_nhds (ht'.prod_mk_nhds (hs'.prod_mk_nhds hθ))
  exact (GT.mkPoint_cont.continuousAt.tendsto).comp hprod

end LiftSlice

end LiftSliceDef

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end

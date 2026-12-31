import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

/-! XT3_GW_REG_SMOOTH_ORIENT 的子卡规范（Pardon arXiv:1309.2370v6 附录 B.13 的光滑部分指标定向）。

* `ChartExistence`：每个光滑定义域的正则点附近有一张图，图内各点都带见证 `SmoothAt`。
* `ChartTransition`：同一点处两张见证图的转移可微且导数可逆。
* `ChartSign`：见证图可以一致地赋号；上一条的结论作为它的前提。

`SmoothAt` 只描述“固定定义域规范的 `C¹` 解族且导数单射”，不含任何转移性质或定向。
`AtRegular` 原样携带 `SmoothOrientation` 对每个 `A` 提供的前提。 -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.AtlasRegularityStages

abbrev Par (m : ℕ) := EuclideanSpace ℝ (Fin m)

section Witness
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- `G` 在开集 `N` 上是 `C¹` 的，并在纤维族 `proj q = b v` 上与 `U` 一致。 -/
def Extends {m k : ℕ} (P : CurvePatch g k) (O : Set (Par m)) (b : Par m → P.B)
    (U G : Par m × P.T → X) (N : Set (Par m × P.T)) : Prop :=
  IsOpen N ∧
    ContMDiffOn (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g k)) 𝓘(ℝ, V) 1 G N ∧
    ∀ q ∈ N, q.1 ∈ O → P.F.proj q.2 = b q.1 → G q = U q

/-- 图 `e` 的逆在 `e z` 附近是一个固定了定义域规范的 `C¹` 解族，且在 `e z` 导数单射。
规范：`n + ℓ` 点曲线族 `P` 中后 `ℓ` 个标记点恰落在除子 `Div` 上（横截）。
`P` 必须是全纯族：否则纤维复结构可与全空间无关，曲线族参数不再是万有的。
这里不要求任何转移性质或定向。 -/
def SmoothAt [TopologicalSpace ↥(locus J β α)] {m : ℕ}
    (e : PartialHomeomorph ↥(locus J β α) (Par m)) (z : ↥(locus J β α)) : Prop :=
  z ∈ e.source ∧
  ∃ (ℓ : ℕ) (P : CurvePatch g (n+ℓ)) (Div : IncidenceDivisor V X)
    (O : Set (Par m)) (b : Par m → P.B) (κ : Par m → Coeff α) (U : Par m × P.T → X),
    CurvePatchHolomorphic P ∧ IsOpen O ∧ e z ∈ O ∧ O ⊆ e.target ∧
    ContMDiffOn 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+ℓ)) 1 b O ∧
    (∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffOn ℝ 1 (fun v => φ (κ v)) O) ∧
    (∀ v ∈ O, ∃ (r : StableThickened J β α)
        (h : MarkedCurve.Iso r.val.domain (dropAux (P.obj (b v)).val)),
      r.classOf = (e.symm v).val ∧ r.val.domain.curve.nodes = ∅ ∧
      TransverseToDivisor Div r.val.domain r.val.u ∧ r.val.param = κ v ∧
      ∀ c, r.val.u c = U (v, (P.realise (b v) (h.hom c)).val)) ∧
    (∀ v ∈ O, ∀ j : Fin ℓ, U (v, P.F.mark (Fin.natAdd n j) (b v)) ∈ Div.interior) ∧
    (∀ p : P.T, P.F.proj p = b (e z) → ∃ (N : Set (Par m × P.T)) (G : Par m × P.T → X),
      (e z, p) ∈ N ∧ Extends (V := V) P O b U G N) ∧
    (∀ δ : Par m,
      mfderiv 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+ℓ)) b (e z) δ = 0 →
      (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun v => φ (κ v)) (e z) δ = 0) →
      (∀ p : P.T, P.F.proj p = b (e z) →
        ∀ (N : Set (Par m × P.T)) (G : Par m × P.T → X), (e z, p) ∈ N → Extends (V := V) P O b U G N →
        mfderiv (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n+ℓ))) 𝓘(ℝ, V) G (e z, p)
          ((δ, 0) : Par m × TotalModel g (n+ℓ)) = 0) →
      δ = 0)

/-- 两张图的转移在 `e z` 可微且导数可逆。 -/
def TransitionPoint [TopologicalSpace ↥(locus J β α)] {m : ℕ}
    (e e' : PartialHomeomorph ↥(locus J β α) (Par m)) (z : ↥(locus J β α)) : Prop :=
  ∃ L : Par m →L[ℝ] Par m,
    HasFDerivAt (fun v => e' (e.symm v)) L (e z) ∧ LinearMap.det L.toLinearMap ≠ 0

end Witness

section Items
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
  {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
  (β : H₂ X) (D : GraphMetrics X)

/-- `SmoothOrientation` 对每个 `A` 提供的全部前提（原样照抄），结论为 `Q`。 -/
def AtRegular (Q : ∀ A : Finset Idx, ℕ →
    TopologicalSpace ↥(locus J β (FinFam data A)) → Prop) : Prop :=
  (∀ A, ChartObligations _ β (FinFam data A)) → Incidence data β D → Gluing data β D →
  ∀ (c : ℤ), FirstChernNumber J β c → ∀ τ : Spaces data β,
    (∀ A, TopologyFor D (τ A)) → (∀ A, @T2Space _ (τ A)) →
    ∀ A : Finset Idx,
      letI := τ A
      letI := paramTopology (FinFam data A)
      let d := Module.finrank ℝ (Coeff (FinFam data A))
      let m := virtualDimension g n (Module.finrank ℝ V) c + d
      let R := locus J β (FinFam data A)
      IsOpen R → (∀ x ∈ R, localModel (τ A) ⊤ x ∧ 0 ≤ m) →
      (∀ (Y : Type) [TopologicalSpace Y] (_ : ↥R ≃ₜ Y),
        AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m.toNat) →
      Q A m.toNat inferInstance

/-- (a) 每个光滑域点附近有一张处处带见证的图。 -/
def ChartExistsAt : Prop :=
  AtRegular data β D (fun A m τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∃ (e : PartialHomeomorph ↥(locus J β (FinFam data A)) (Par m))
        (N : Set ↥(locus J β (FinFam data A))),
        IsOpen N ∧ x ∈ N ∧ ∀ z ∈ N, z ∈ smoothPart J β (FinFam data A) ∧ SmoothAt e z)

/-- (b) 同一点上的两张见证图，转移在该点可微且可逆。 -/
def TransitionAt : Prop :=
  AtRegular data β D (fun A m τR => letI := τR
    ∀ (e e' : PartialHomeomorph ↥(locus J β (FinFam data A)) (Par m))
      (z : ↥(locus J β (FinFam data A))),
      SmoothAt e z → SmoothAt e' z → TransitionPoint e e' z)

/-- (c) 见证图可以一致地赋号。(b) 的结论作为前提给出。 -/
def SignAt : Prop :=
  AtRegular data β D (fun A m τR => letI := τR
    (∀ (e e' : PartialHomeomorph ↥(locus J β (FinFam data A)) (Par m))
      (z : ↥(locus J β (FinFam data A))),
      SmoothAt e z → SmoothAt e' z → TransitionPoint e e' z) →
    ∃ σ : PartialHomeomorph ↥(locus J β (FinFam data A)) (Par m) →
        ↥(locus J β (FinFam data A)) → ℤˣ,
      (∀ e e' z (L : Par m →L[ℝ] Par m), SmoothAt e z → SmoothAt e' z →
        HasFDerivAt (fun v => e' (e.symm v)) L (e z) →
        0 < ((σ e z : ℤ) : ℝ) * ((σ e' z : ℤ) : ℝ) * LinearMap.det L.toLinearMap) ∧
      (∀ e x, SmoothAt e x → ∀ᶠ z in 𝓝 x, SmoothAt e z → σ e z = σ e x))

end Items

def ChartExistence : Prop := Statement (fun data β D => ChartExistsAt data β D)
def ChartTransition : Prop := Statement (fun data β D => TransitionAt data β D)
def ChartSign : Prop := Statement (fun data β D => SignAt data β D)

end ImplicitAtlas.Full.GW.SmoothOrient

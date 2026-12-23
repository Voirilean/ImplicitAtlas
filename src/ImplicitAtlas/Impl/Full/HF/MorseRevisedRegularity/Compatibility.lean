import ImplicitAtlas.Specs.Full.HF.MorseRevisedRegularity
import ImplicitAtlas.Specs.Full.MC.MorseOrientationSign

/-! Compatibility contracts for the genuine geometric forgetful
maps, cap changes and the orientation comparison. These are the
remaining parts of Prop. 10.6.2, not analytic existence proofs. -/
noncomputable section
open scoped Manifold ContDiff Topology Classical TensorProduct
namespace ImplicitAtlas.Full.HF

section Revised
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)] [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {J J' J'' : Finset (FloerThickeningIndex U σ γm γp)}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {Z' : Type} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']

/-- Actual forgetting along a tower I⊆J⊆K obeys the footprint
composition, including membership of the intermediate zero fibre.
Each map is pinned to the B representative restriction. -/
def RevisedForgetTowerStatement (h : J ⊆ J') (h' : J' ⊆ J'') : Prop :=
  ∀ (f : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J)
    (g : ↥(revisedThickenedFootprint h') → RevisedThickenedModuli J')
    (u : ↥(revisedThickenedFootprint (h.trans h')) → RevisedThickenedModuli J),
    IsRevisedThickenedForgetMap h f → IsRevisedThickenedForgetMap h' g →
    IsRevisedThickenedForgetMap (h.trans h') u →
    ∀ x : ↥(revisedThickenedFootprint (h.trans h')),
      ∃ (y : ↥(revisedThickenedFootprint h')) (z : ↥(revisedThickenedFootprint h)),
        y.val = x.val ∧ z.val = g y ∧ f z = u x

/-- A chosen A inclusion is required to carry actual representatives to
the uncontracted B data. This is the same geometric condition as in HF06-B,
now applied to the exact map used in regularity/coverage comparison. -/
def IsRevisedOldEmbedding (P : RevisedRegularPackage J Z)
    (ι : ThickenedModuli J → RevisedThickenedModuli J) : Prop :=
  Function.Injective ι ∧
  @Continuous _ _ (thickenedModuliTopology P.md.old) (revisedThickenedModuliTopology P.md) ι ∧
  @IsOpenMap _ _ (thickenedModuliTopology P.md.old) (revisedThickenedModuliTopology P.md) ι ∧
  (∀ a : StableThickened J, ∃ b : StableRevisedThickened J,
    ι (Quot.mk _ a) = Quot.mk _ b ∧ ∃ hk : b.1.1 = a.1.1,
      (hk ▸ b.1.2).toRevisedThickenedData.ExtendsOld a.1.2.toThickenedData) ∧
  Set.range ι = {x | ∃ b : StableRevisedThickened J, Quot.mk _ b = x ∧
    ∀ α : J, b.1.2.unstable α = ∅}

/-- Regularity on A transports to B on the actual uncontracted
representative over each stratum. The A linearization is the HF05
scheme, not an independently specified set called regular. -/
def RevisedOldRegularityStatement (A : RegularPackage J Z)
    (P : RevisedRegularPackage J Z) (st : AN.FloerStratum n σ.Orbit)
    (ι : ThickenedModuli J → RevisedThickenedModuli J) : Prop :=
  A.md = P.md.old ∧ IsRevisedOldEmbedding P ι ∧
  ∀ (k : ℕ) (a : ThickenedTrajectory J k) (ha : a.IsStable)
    (hr : a.IsRegular (A.linearization ⟨k,a⟩))
    (_hs : Nonempty (AN.FloerStratumFit st a.traj.line a.traj.building.orbit)),
    ∃ (b : RevisedThickenedTrajectory J k) (hb : b.IsStable)
      (hr' : (P.lin st ⟨k,b⟩).IsRegular),
      ι (Quot.mk _ (⟨⟨k,a⟩,ha⟩ : StableThickened J)) = Quot.mk _ (⟨⟨k,b⟩,hb⟩ : StableRevisedThickened J) ∧
      b.toRevisedThickenedData.ExtendsOld a.toThickenedData ∧
      Nonempty (AN.FloerStratumFit st b.traj.line b.traj.building.orbit)

/-- A lift in the old footprint with a regular image upstairs transfers
through the true square. No geometric surjectivity is postulated here. -/
theorem revisedRegularCoverageTransfer
    (h : J ⊆ J')
    (ι : ThickenedModuli J → RevisedThickenedModuli J)
    (ι' : ThickenedModuli J' → RevisedThickenedModuli J')
    (ψ : ↥(thickenedFootprint h) → ThickenedModuli J)
    (ψ' : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J)
    (H : OldAtlasForgetCompatibility h ι ι' ψ ψ')
    (R : Set (ThickenedModuli J')) (R' : Set (RevisedThickenedModuli J'))
    (hr : ι' '' R ⊆ R') :
    ι '' (ψ '' {x : ↥(thickenedFootprint h) | x.val ∈ R}) ⊆
      ψ' '' {x : ↥(revisedThickenedFootprint h) | x.val ∈ R'} := by
  rintro z ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := H x
  exact ⟨y,hr ⟨x.val,hx,hy.symm⟩,he⟩

/-- Actual capped-trajectory matching across a cap change, keeping all
marked data, fibre coordinates and coefficients. The orbit matching
is the HF03 recapping relation on every intermediate capped orbit. -/
structure RevisedRecappingMatch {γm' : σ.Orbit 0} {γp' : σ.Orbit (Fin.last n)}
    {K : Finset (FloerThickeningIndex U σ γm' γp')}
    (π : capChangeGroup M) (index : J ≃ K) {k : ℕ}
    (a : RevisedThickenedTrajectory J k) (b : RevisedThickenedTrajectory K k) where
  curve : FloerTrajectoryData.Match (σ := σ) (σ' := σ) (· = ·) (· = ·)
    (fun x y => ∃ h : x.1 = y.1, Recapped π x.2 (h ▸ y.2)) a.traj b.traj
  datum : ∀ α : J, HEq α.1.datum (index α).1.datum
  block_iff : ∀ (α : J) (c : a.traj.tree.Branch), c ∈ a.branches α ↔ curve.branch c ∈ b.branches (index α)
  unstable_iff : ∀ (α : J) (c : a.traj.tree.Branch), c ∈ a.unstable α ↔ curve.branch c ∈ b.unstable (index α)
  marks : ∀ α : J, HEq (fun i => preimageMap curve.branch curve.mob (a.pts α i)) (b.pts (index α))
  coeff : ∀ α : J, HEq (a.coeff α) (b.coeff (index α))
  base : ∀ α : J, HEq (a.ident α).base (b.ident (index α)).base
  points : ∀ (α : J) (q : a.traj.tree.Preimage) (h : q.1 ∈ a.branches α),
    HEq ((a.ident α).point ⟨q,h⟩)
      ((b.ident (index α)).point ⟨preimageMap curve.branch curve.mob q,(block_iff α q.1).mp h⟩)

/-- π-invariance of the actual B virtual orientation, with the same
finite-dimensional coordinates of the relabelled obstruction space.
A recapping does not change the linearized equation; another
coordinate realization is compared by actual operator conjugation. -/
def RevisedRecappingOrientationStatement {γm' : σ.Orbit 0} {γp' : σ.Orbit (Fin.last n)}
    {K : Finset (FloerThickeningIndex U σ γm' γp')}
    (P : RevisedRegularPackage J Z) (P' : RevisedRegularPackage K Z)
    (st st' : AN.FloerStratum n σ.Orbit) (gp gq gp' gq' : ℤ)
    (O : RevisedOrientationTrivialization P st gp gq)
    (O' : RevisedOrientationTrivialization P' st' gp' gq')
    (π : capChangeGroup M) (index : J ≃ K) : Prop :=
  ∀ {k : ℕ} (a : RevisedThickenedTrajectory J k) (b : RevisedThickenedTrajectory K k),
    Nonempty (RevisedRecappingMatch π index a b) →
    ∀ (ha : (P.lin st ⟨k,a⟩).IsRegular),
      ∃ (hb : (P'.lin st' ⟨k,b⟩).IsRegular)
        (e : (P.lin st ⟨k,a⟩).carrier ≃L[ℝ] (P'.lin st' ⟨k,b⟩).carrier)
        (f : (P.lin st ⟨k,a⟩).target ≃L[ℝ] (P'.lin st' ⟨k,b⟩).target)
        (c : EL.Conjugation (P.lin st ⟨k,a⟩).data.linearized e f)
        (he : EL.conjugated (P.lin st ⟨k,a⟩).data.linearized e f = (P'.lin st' ⟨k,b⟩).data.linearized)
        (ρ : Z ≃ₗ[ℝ] Z)
        (hp : O.paramRank ⟨k,a⟩ = O'.paramRank ⟨k,b⟩)
        (τ : RevisedVirtualLine (P.lin st ⟨k,a⟩) (O.paramRank ⟨k,a⟩) ≃ₗ[ℤ]
          RevisedVirtualLine (P'.lin st' ⟨k,b⟩) (O'.paramRank ⟨k,b⟩)),
        (∀ z α, HEq (P.coeffEquiv z α) (P'.coeffEquiv (ρ z) (index α))) ∧
        (∀ v, (P'.lin st' ⟨k,b⟩).data.coeff (e v) = ρ ((P.lin st ⟨k,a⟩).data.coeff v)) ∧
        VirtualTransportMatches τ (by rw [hp])
          (revisedConjugationTransport _ _ e f c (O.fredholm _ ha) he)
          (EL.orientationTransport (revisedTopFormsCongr ρ)) ∧
        τ (O.generator _ ha 1) = O'.generator _ hb 1


attribute [local instance] RegularPackage.fredGroup

/-- Same actual A point and its B lift, with comparison of the
specified old orientation line and the actual B virtual line. The
comparison is the geometric restriction isomorphism supplied by the
orientation construction (not chosen after seeing the generators). -/
def RevisedOldOrientationAgreement (A : RegularPackage J Z)
    (P : RevisedRegularPackage J Z) (st : AN.FloerStratum n σ.Orbit)
    (gp gq : ℤ) (O : RevisedOrientationTrivialization P st gp gq)
    (L : Type) [AddCommGroup L] (ωA : L ≃ₗ[ℤ] ℤ)
    (tA : ∀ a : StableThickened J, a.1.2.IsRegular (A.linearization a.1) → L ≃ₗ[ℤ] A.fred a.1)
    (comparison : ∀ (k : ℕ) (a : ThickenedTrajectory J k) (ha : a.IsStable)
      (hr : a.IsRegular (A.linearization ⟨k,a⟩))
      (b : RevisedThickenedTrajectory J k) (hb : (P.lin st ⟨k,b⟩).IsRegular),
      b.toRevisedThickenedData.ExtendsOld a.toThickenedData →
      A.fred ⟨k,a⟩ ≃ₗ[ℤ] RevisedVirtualLine (P.lin st ⟨k,b⟩) (O.paramRank ⟨k,b⟩)) : Prop :=
  ∀ k a ha hr b hb h,
    comparison k a ha hr b hb h (tA ⟨⟨k,a⟩,ha⟩ hr (ωA.symm 1)) = O.generator ⟨k,b⟩ hb 1

/-- The signed boundary conditions of (7.2.4) and (7.2.5) for the
actual virtual lines. The readout of the actual gluing and face
orientation maps is required separately by Proposition C.13.2.
These lemmas make the sign condition on specified maps exact, rather
than choosing a boundary isomorphism to make it true. -/
def RevisedProductOrientationCondition {L₁ L₂ L : Type}
    [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup L]
    (k : ℕ) (gp : ℤ) (ω₁ : ℤ ≃ₗ[ℤ] L₁) (ω₂ : ℤ ≃ₗ[ℤ] L₂)
    (w : ℤ ≃ₗ[ℤ] L) (boundary : L ≃ₗ[ℤ] L₁ ⊗[ℤ] L₂) : Prop :=
  ω₁ 1 ⊗ₜ[ℤ] ω₂ 1 = FA.paritySign ((k : ℤ) + gp) • boundary (w 1)

def RevisedFaceOrientationCondition {L₁ L : Type}
    [AddCommGroup L₁] [AddCommGroup L]
    (k : ℕ) (gp : ℤ) (ω₁ : ℤ ≃ₗ[ℤ] L₁) (w : ℤ ≃ₗ[ℤ] L)
    (boundary : L ≃ₗ[ℤ] L₁) : Prop :=
  -ω₁ 1 = FA.paritySign ((k : ℤ) + gp) • boundary (w 1)

/-- Compatibility of regular loci under an actual revised face
matching of representatives, using the corresponding strata on
both sides. -/
def RevisedFaceRegularityStatement {m : ℕ} (e : AN.FloerSimplex.Face m n)
    {τ : AN.FloerHamiltonianSimplex symp m}
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {K : Finset (FloerThickeningIndex U τ γm' γp')}
    (index : K ≃ J) (P₀ : RevisedRegularPackage K Z) (P₁ : RevisedRegularPackage J Z')
    (st₀ : AN.FloerStratum m τ.Orbit) (st₁ : AN.FloerStratum n σ.Orbit) : Prop :=
  ∀ {k : ℕ} (a : RevisedThickenedTrajectory K k) (b : RevisedThickenedTrajectory J k),
    Nonempty (RevisedThickenedFaceMatch e index a b) →
    Nonempty (AN.FloerStratumFit st₀ a.traj.line a.traj.building.orbit) →
    Nonempty (AN.FloerStratumFit st₁ b.traj.line b.traj.building.orbit) →
    ((P₀.lin st₀ ⟨k,a⟩).IsRegular ↔ (P₁.lin st₁ ⟨k,b⟩).IsRegular)


/-- Representative condition for a chosen geometric face map; it fixes
the very same maps that will appear in the footprint square. -/
def RevisedFaceRealizes {m : ℕ} (e : AN.FloerSimplex.Face m n)
    {τ : AN.FloerHamiltonianSimplex symp m} {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {K : Finset (FloerThickeningIndex U τ γm' γp')}
    (index : K ≃ J) (face : RevisedThickenedModuli K → RevisedThickenedModuli J) : Prop :=
  ∀ a : StableRevisedThickened K,
    ∃ b : StableRevisedThickened J, face (Quot.mk _ a) = Quot.mk _ b ∧
      ∃ hk : b.1.1 = a.1.1, Nonempty (RevisedThickenedFaceMatch e index a.1.2 (hk ▸ b.1.2))

/-- The new coefficient projection and forgetting commute with a
genuine face morphism, via the correspondence of the very same
datum indices. In particular the image of the zero fibre is in the
zero fibre on the other side. -/
def RevisedFaceForgetSquare {m : ℕ} (e : AN.FloerSimplex.Face m n)
    {τ : AN.FloerHamiltonianSimplex symp m} {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {K K' : Finset (FloerThickeningIndex U τ γm' γp')}
    (h₀ : K ⊆ K') (h₁ : J ⊆ J') (index : K ≃ J) (index' : K' ≃ J')
    (face : RevisedThickenedModuli K → RevisedThickenedModuli J)
    (face' : RevisedThickenedModuli K' → RevisedThickenedModuli J')
    (ψ₀ : ↥(revisedThickenedFootprint h₀) → RevisedThickenedModuli K)
    (ψ₁ : ↥(revisedThickenedFootprint h₁) → RevisedThickenedModuli J) : Prop :=
  (∀ α : K, index' ⟨α.val,h₀ α.property⟩ = ⟨(index α).val,h₁ (index α).property⟩) →
  RevisedFaceRealizes e index face → RevisedFaceRealizes e index' face' →
  IsRevisedThickenedForgetMap h₀ ψ₀ → IsRevisedThickenedForgetMap h₁ ψ₁ →
  (∀ x : RevisedThickenedModuli K', ∀ α : K',
    HEq (RevisedThickenedModuli.coeffSection K' x α)
      (RevisedThickenedModuli.coeffSection J' (face' x) (index' α))) ∧
  ∀ x : ↥(revisedThickenedFootprint h₀),
    ∃ y : ↥(revisedThickenedFootprint h₁), y.val = face' x.val ∧ ψ₁ y = face (ψ₀ x)

end Revised

section MorseComparison
open MC.MorseOrientation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {Pgen : Type} {S : SimplexOrientationSystem} {F : FloerOrientationLines Pgen}
  {Jm : MC.CompatibleJ M} {f : X → ℝ}
  {obj : Pgen → X × capChangeGroup X}
  {BB : MorseBoundaryMaps Jm (morseDescentPotential f) obj}
  {τ : CoherentTrivialization F}

/-- The fixed branch comparison uses the actual MC coherent section,
the HF06-A projected graph and the empty-index B solved trajectory.
The determinant comparison is a specified geometric readout, not a
free sign chosen to satisfy the equality. -/
def RevisedMorseOrientationAgreement
    (P : RevisedRegularPackage (∅ : Finset (FloerThickeningIndex U σ γm γp)) Z)
    (st : AN.FloerStratum n σ.Orbit) (gp gq : ℤ)
    (O : RevisedOrientationTrivialization P st gp gq)
    (V : MorseVertexLabeling f σ)
    (p q : Pgen)
    (Mω : CoherentMorseOrientation S F Jm (morseDescentPotential f) obj BB τ)
    (readout : ∀ (b : StableRevisedThickened (∅ : Finset (FloerThickeningIndex U σ γm γp))),
      (P.lin st b.1).IsRegular →
      MC.MorseSpace Jm (morseDescentPotential f) n (capChangeGroup X) (obj p) (obj q) →
      RevisedVirtualLine (P.lin st b.1) (O.paramRank b.1) ≃ₗ[ℤ] totalLine S F n p q) : Prop :=
  IsAutonomousSimplex Jm f σ →
  obj p = ((V.label 0 γm).1.val,(V.label 0 γm).2) ∧
  obj q = ((V.label (Fin.last n) γp).1.val,(V.label (Fin.last n) γp).2) ∧
  ∀ (b : StableRevisedThickened (∅ : Finset (FloerThickeningIndex U σ γm γp))),
    (∀ c : b.1.2.traj.tree.Branch, b.1.2.traj.building.IsMorseMain c) →
    Nonempty (AN.FloerStratumFit st b.1.2.traj.line b.1.2.traj.building.orbit) →
    ∃ (hb : (P.lin st b.1).IsRegular)
      (u : MC.MorseSpace Jm (morseDescentPotential f) n (capChangeGroup X) (obj p) (obj q)),
      u.image = projectedFloerGraph b.1.2.emptyUnthickened ∧
      u.pieces = b.1.1 ∧
      readout b hb u (O.generator b.1 hb 1) = Mω.ω n p q u

end MorseComparison
end ImplicitAtlas.Full.HF
end

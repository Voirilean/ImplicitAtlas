import ImplicitAtlas.Specs.Full.GW.GromovWitten

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.AtlasRegularityStages
set_option maxHeartbeats 1200000

/-- A simultaneous normal-crossing chart for all nodes at the centre. -/
def NormalAt {Y : Type} [TopologicalSpace Y] (S : Set Y) (m : ℕ) (y : Y) : Prop :=
  ∃ a b : ℕ, 2*a+b = m ∧
    ∃ U : Set Y, IsOpen U ∧ ∃ hy : y ∈ U, ∃ e : ↥U ≃ₜ AN.GWChartParameters a b,
      e ⟨y,hy⟩ = 0 ∧
      (∀ t : ↥U, t.val ∈ S ↔ ∀ i, (e t).1 i ≠ 0) ∧
      ∀ i, AN.CodimensionTwo Set.univ {t : ↥U | (e t).1 i = 0} m

/-- B.13 extension for every given orientation, independently of existence. -/
def Across : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (m : ℕ) (S : Set Y)
    (L : Type) [AddCommGroup L],
    (∀ y : Y, NormalAt S m y) →
    ∀ f : ∀ x : ↥S, L ≃ₗ[ℤ] localLine m x.val, continuousOrientation m S f →
      ∃! F : ∀ y : Y, L ≃ₗ[ℤ] localLine m y,
        (∀ y : Y, ∀ v : L, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
          ∃ c : AN.SingHom.Chain m Y, c ∈ AN.SingHom.relCycles Uᶜ m ∧
            ∀ z ∈ U, ∃ h : c ∈ AN.SingHom.relCycles ({z}ᶜ) m, AN.SingHom.relClass c h = F z v) ∧
        ∀ x : ↥S, F x.val = f x

/-! B.3–B.12. All maps and charts below refer to one parameterized problem.
No regularity or solution property is imposed as a field. -/
namespace Neck
open AN

variable {B : Type 1} [TopologicalSpace B] {Z : Type} [AddCommGroup Z]
  [Module ℝ Z] [TopologicalSpace Z]

structure Family (B : Type 1) [TopologicalSpace B] (Z : Type) where
  U : Set B
  Y : Type
  [top : TopologicalSpace Y]
  e : ↥U ≃ₜ Y
  nodes : ℕ
  stratum : ℕ
  δ : ℝ
  f : GWChartParameters nodes stratum → GluingFiber
  dom : ∀ p, Set (f p).X
  pre : ∀ p, BasedDirections (f 0).F → (f p).X
  L : ∀ p, (f p).X →L[ℝ] ↥(BasedDirections (f 0).F)
  read : ∀ p, (f p).X → Y
  trace : Y → GWChartParameters nodes stratum × ↥(BasedDirections (f 0).F)
  proj : ↥(BasedDirections (f 0).F) → Z
  back : ∀ p, (f p).H →L[ℝ] (f 0).H
  forward : ∀ p, (f 0).X →L[ℝ] (f p).X

attribute [instance] Family.top
namespace Family
variable (s : Family B Z)
abbrev P := GWChartParameters s.nodes s.stratum
abbrev K := ↥(BasedDirections (s.f 0).F)
abbrev Q := s.P × s.K
abbrev Operators := ∀ p, (s.f p).H →L[ℝ] (s.f p).X
def rate (p : s.P) := gwErrorRate s.δ p.1 ‖p.2‖
def eval (p : s.P) (ξ : (s.f p).X) : s.K := s.L p ξ
def actual (y : s.Y) : B := (s.e.symm y).val
def select (T : s.Operators) (q : s.Q) :=
  correctedKernelVector s.f (s.f 0).F s.pre T q.1 q.2
def gluedMap (T : s.Operators) (q : s.Q) := s.read q.1 (s.select T q)
def normalized (p : s.P) (ξ : (s.f p).X) : Prop := ξ ∈ s.dom p ∧ (s.f p).F ξ = 0
def approx (A : (s.f 0).H →L[ℝ] (s.f 0).X) : s.Operators :=
  fun p => (s.forward p).comp (A.comp (s.back p))

/-- B.7.7 raw geometric estimates for the two transport paths. -/
def Transport : Prop :=
  ∃ C : ℝ, 0 < C ∧ (∀ᶠ p in 𝓝 (0 : s.P),
    ‖s.back p‖ ≤ C ∧ ‖s.forward p‖ ≤ C ∧ ∀ w, s.L p (s.forward p w) = s.L 0 w) ∧
  ∀ A : (s.f 0).H →L[ℝ] (s.f 0).X,
    normalizedInverse (s.f 0).D A (s.L 0) →
      Tendsto (fun p => ‖(s.f p).D.comp (s.approx A p) - 1‖) (𝓝 0) (𝓝 0)

/-- The derivative estimate (B.8.2), before integrating on a segment. -/
def Differential : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ p in 𝓝 (0 : s.P), ∀ ξ : (s.f p).X,
    ‖ξ‖ ≤ R → ξ ∈ s.dom p ∧ DifferentiableAt ℝ (s.f p).F ξ ∧
      ‖fderiv ℝ (s.f p).F ξ - (s.f p).D‖ ≤ C * ‖ξ‖

/-- Compactness of bounded true solutions, before uniqueness of the
Newton solution is used. Shrink simultaneously in both parameters. -/
def CompactSolutions : Prop :=
  let T (r : ℝ) := {t : s.Q × s.Y | ‖t.1.1‖ ≤ r ∧
      ∃ ξ : (s.f t.1.1).X, ‖ξ‖ ≤ r ∧ s.normalized t.1.1 ξ ∧
        s.L t.1.1 ξ = t.1.2 ∧ s.read t.1.1 ξ = t.2}
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∃ K, IsCompact K ∧ T ρ ⊆ K ∧ K ⊆ T r

/-- For a convergent sequence of graphs the correction has small
compact part at every fixed truncation, with a uniform vanishing tail.
The limsup form allows the threshold to depend on the truncation. -/
def CoreTail : Prop :=
  ∀ y : ℕ → s.Y, Tendsto y atTop (𝓝 (s.read 0 0)) →
    ∃ p : ℕ → s.P, ∃ ξ : ∀ i, (s.f (p i)).X,
      Tendsto p atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, s.normalized (p i) (ξ i) ∧ s.read (p i) (ξ i) = y i) ∧
      ∃ tail : ℕ → ℝ, Tendsto tail atTop (𝓝 0) ∧
        ∀ N, ∃ core : ℕ → ℝ, Tendsto core atTop (𝓝 0) ∧
          ∀ᶠ i in atTop, ‖ξ i‖ ≤ core i + tail N

/-- Matching a small true solution back to the incidence slice. -/
def Readout (S H : Set B) (π : B → Z) (x : B) : Prop :=
  IsOpen s.U ∧ s.actual (s.read 0 0) = x ∧ T2Space s.Y ∧ FirstCountableTopology s.Y ∧
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : s.P), ∀ ξ : (s.f p).X, ‖ξ‖ ≤ r →
    s.normalized p ξ →
    s.trace (s.read p ξ) = (p,s.L p ξ) ∧ π (s.actual (s.read p ξ)) = s.proj (s.L p ξ) ∧
    (s.actual (s.read p ξ) ∈ H ↔ ∀ i, p.1 i ≠ 0) ∧
    (Function.Surjective (fderiv ℝ (s.f p).F ξ) → s.actual (s.read p ξ) ∈ S)

/-- Index stability and the normalization of kernel evaluations. -/
def Index (d : ℕ) (m : ℤ) : Prop :=
  FiniteDimensional ℝ s.K ∧ Function.Surjective (s.f 0).D ∧
  (∀ κ : s.K, s.L 0 κ.val = κ) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : s.P), ‖s.L p‖ ≤ C ∧
    (∀ κ, s.L p (s.pre p κ) = κ) ∧
    (Function.Surjective (s.f p).D →
      FiniteDimensional ℝ (BasedDirections (s.f p).F) ∧
      Module.finrank ℝ (BasedDirections (s.f p).F) = Module.finrank ℝ s.K)) ∧
  (∃ l : s.K →ₗ[ℝ] Z, s.proj = l ∧ Function.Surjective l) ∧
  Module.finrank ℝ Z = d ∧
  (2*(s.nodes : ℤ) + s.stratum + Module.finrank ℝ s.K = (d : ℤ) + m)

/-- B.3–6 and the geometric inputs of B.7–11. -/
def Input (S H : Set B) (π : B → Z) (x : B) (d : ℕ) (m : ℤ) : Prop :=
  (∀ p, CompleteSpace (s.f p).X) ∧ 0 < s.δ ∧ s.δ < 1 ∧
  (s.f 0).F 0 = 0 ∧ (∀ p, s.pre p 0 = 0) ∧
  GWPregluingBounds (𝓝 0) s.f (s.f 0).F s.pre s.δ Prod.fst Prod.snd ∧
  Tendsto s.rate (𝓝 0) (𝓝 0) ∧ PregluedSmall (𝓝 0) s.f (s.f 0).F s.pre ∧
  s.Index d m ∧ s.Readout S H π x ∧ s.Transport ∧ s.Differential ∧
  s.CompactSolutions ∧ s.CoreTail

/-- B.7.7 and B.7.9, with the same two-path candidate and correction. -/
def Right (T : s.Operators) : Prop :=
  (∃ A, normalizedInverse (s.f 0).D A (s.L 0) ∧ T = s.approx A) ∧
  ApproximateEstimates (𝓝 0) s.f s.eval T ∧ CorrectedEstimates (𝓝 0) s.f s.eval T ∧
  ∀ᶠ p in 𝓝 (0 : s.P), Set.range (iterationInverse s.f T p) = {ξ | s.L p ξ = 0}

/-- B.8.1 and B.9.2. -/
def Iteration (T : s.Operators) : Prop :=
  UniformQuadraticEstimate (𝓝 0) s.f s.dom ∧
  UniformNewtonIteration (𝓝 0) s.f s.dom (s.f 0).F s.pre T ∧
  Tendsto (fun q : s.Q => ‖s.select T q‖) (𝓝 0) (𝓝 0)

/-- B.10.2–4 and the geometric meaning of vanishing gluing parameters. -/
def Image (T : s.Operators) (S H : Set B) (π : B → Z) (x : B) : Prop :=
  let G := s.gluedMap T
  s.actual (G 0) = x ∧
  (∃ O : Set s.Q, IsOpen O ∧ 0 ∈ O ∧ ContinuousOn G O) ∧
  InjectiveOnNeighborhood G 0 ∧ MapsNeighborhoodInto G 0 (s.actual ⁻¹' S) ∧
  CommutesWithProjectionOnNeighborhood G 0 (fun q => s.proj q.2) (π ∘ s.actual) ∧
  ∀ᶠ q in 𝓝 (0 : s.Q), s.actual (G q) ∈ H ↔ ∀ i, q.1.1 i ≠ 0

end Family
end Neck

section Local
variable {B : Type 1} [TopologicalSpace B] {Z : Type} [AddCommGroup Z]
  [Module ℝ Z] [TopologicalSpace Z] {m d : ℕ} {S : Set B} {x : B} {π : B → Z}

/-- A gluing chart on a small presentation of a neighbourhood. -/
def Glued (S : Set B) (π : B → Z) (x : B) (d m : ℕ) : Prop :=
  ∃ U : Set B, IsOpen U ∧ ∃ hx : x ∈ U,
    ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ e : ↥U ≃ₜ Y,
      ∃ Q : Type, ∃ _ : TopologicalSpace Q, ∃ G : Q → Y, ∃ q : Q, ∃ p : Q → Z,
        AN.ProductProjectedChart G q (e ⟨x,hx⟩) {y | (e.symm y).val ∈ S} p
          (fun y => π (e.symm y).val) d m

end Local

namespace Neck
open AN

abbrev Analytic (F : ∀ {B : Type 1} [TopologicalSpace B] {Z : Type} [AddCommGroup Z]
    [Module ℝ Z] [TopologicalSpace Z], Family B Z → Set B → Set B → (B → Z) → B → ℕ → ℤ → Prop) :=
  ∀ {B : Type 1} [TopologicalSpace B] {Z : Type} [AddCommGroup Z]
    [Module ℝ Z] [TopologicalSpace Z] (s : Family B Z) (S H : Set B) (π : B → Z)
    (x : B) (d : ℕ) (m : ℤ), s.Input S H π x d m → F s S H π x d m

def Inverse : Prop := Analytic (fun s _ _ _ _ _ _ => ∃ T, s.Right T)

def Newton : Prop := Analytic (fun s _ _ _ _ _ _ =>
  ∀ T, s.Right T → s.Iteration T)

def RegularImage : Prop := Analytic (fun s S H π x _ _ =>
  ∀ T, s.Right T → s.Iteration T → s.Image T S H π x)

def Covering : Prop := Analytic (fun s S H π x _ _ =>
  ∀ T, s.Right T → s.Iteration T → s.Image T S H π x → CoversNeighborhoods (s.gluedMap T) 0)

def Conclude : Prop := Analytic (fun s S H π x d m =>
  ∀ T, s.Right T → s.Iteration T → s.Image T S H π x → CoversNeighborhoods (s.gluedMap T) 0 →
    0 ≤ m ∧ Glued S π x d m.toNat ∧
      ∀ hx : x ∈ S, ∀ (Y : Type) [TopologicalSpace Y] (e : ↥S ≃ₜ Y),
        NormalAt (e '' {t : ↥S | t.val ∈ H}) (d + m.toNat) (e ⟨x,hx⟩))
end Neck


variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

def Prepared (a : ThickenedMap J β α) (k : ℕ) (p : ℝ) : Prop :=
  letI := J.ac.manifold
  ∃ M : Model a k p, ∃ c : Coordinates M,
    ∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
      (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O) ∧
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) O

variable {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)

section Obligations

variable (β : H₂ X) (D : GraphMetrics X)

/-- High-order charts (9.2.3). Germ uniqueness will follow from extensions. -/
def Construction : Prop :=
  ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A), ∀ p : ℝ, 1 < p →
    ∀ l : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, Prepared a.val k p →
      ∃ (M : Model a.val k p) (b : Chart M),
        ContDiffOn ℝ l b.F (b.radius ×ˢ Set.univ) ∧
        ∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U))
          𝓘(ℝ, DM.TotalModel g (n+(FinFam data A i).r)) l
          (fun q : a.val.domain.curve.N × M.U => b.φ q.2 i (a.val.domain.curve.ν q.1))
          (Set.univ ×ˢ b.radius)

/-- Change of representative and Sobolev completion (9.2.3). -/
def Invariance : Prop :=
  ∀ A : Finset Idx, ∀ a b : StableThickened J β (FinFam data A), a.classOf = b.classOf →
    ∀ k p k' p', ∀ (M : Model a.val k p) (N : Model b.val k' p') (f : Chart M) (h : Chart N),
      Function.Surjective (fderiv ℝ f.F f.center) ↔
        Function.Surjective (fderiv ℝ h.F h.center)

abbrev Spaces := ∀ A : Finset Idx, TopologicalSpace (ThickenedMapSpace J β (FinFam data A))

/-- Incidence comparison (B.1.9) only where Proposition 9.2.6 requires it. -/
def Incidence : Prop :=
  ∀ (c : ℤ), FirstChernNumber J β c → ∀ τ : Spaces data β,
    (∀ A, TopologyFor D (τ A)) → (∀ A, @T2Space _ (τ A)) →
    ∀ A B : Finset Idx, ∀ h : A ⊆ B, ∀ hs : ForgetStable (data := data) β A B h,
      ∀ x, ∀ hx : x ∈ zeroLocus data β A B, forget hs x hx ∈ locus J β (FinFam data A) →
        localModel (τ B) (supported data A B) x

def Pregluing : Prop :=
  ∀ (c : ℤ), FirstChernNumber J β c → ∀ τ : Spaces data β,
    (∀ A, TopologyFor D (τ A)) → (∀ A, @T2Space _ (τ A)) →
    ∀ A B : Finset Idx, ∀ h : A ⊆ B, ∀ hs : ForgetStable (data := data) β A B h,
      ∀ x, ∀ hx : x ∈ zeroLocus data β A B, forget hs x hx ∈ locus J β (FinFam data A) →
      localModel (τ B) (supported data A B) x →
        letI := τ B
        letI := paramTopology (FinFam data (B \ A))
        let m := virtualDimension g n (Module.finrank ℝ V) c + Module.finrank ℝ (Coeff (FinFam data A))
        let S := locus J β (FinFam data B)
        let H := {y : ThickenedMapSpace J β (FinFam data B) |
           ∃ a : StableThickened J β (FinFam data B), a.classOf = y ∧ a.val.domain.curve.nodes = ∅}
        ∃ s : Neck.Family (ThickenedMapSpace J β (FinFam data B)) (Coeff (FinFam data (B \ A))),
          s.Input S H (sectionDiff data A B) x
            (Module.finrank ℝ (Coeff (FinFam data (B \ A)))) m

/-- B.1.1(ii,iii) via the projected chart (B.10.3) and B.12.1. -/
def Gluing : Prop :=
  ∀ (c : ℤ), FirstChernNumber J β c → ∀ τ : Spaces data β,
    (∀ A, TopologyFor D (τ A)) → (∀ A, @T2Space _ (τ A)) →
    ∀ A B : Finset Idx, ∀ h : A ⊆ B, ∀ hs : ForgetStable (data := data) β A B h,
      ∀ x, ∀ hx : x ∈ zeroLocus data β A B, forget hs x hx ∈ locus J β (FinFam data A) →
      localModel (τ B) (supported data A B) x →
        letI := τ B
        letI := paramTopology (FinFam data (B \ A))
        let m := virtualDimension g n (Module.finrank ℝ V) c + Module.finrank ℝ (Coeff (FinFam data A))
        0 ≤ m ∧ Glued (locus J β (FinFam data B)) (sectionDiff data A B) x
          (Module.finrank ℝ (Coeff (FinFam data (B \ A)))) m.toNat ∧
          ∀ hxR : x ∈ locus J β (FinFam data B), ∀ (Y : Type) [TopologicalSpace Y]
            (e : ↥(locus J β (FinFam data B)) ≃ₜ Y),
            NormalAt (e '' smoothPart J β (FinFam data B))
              (Module.finrank ℝ (Coeff (FinFam data (B \ A))) + m.toNat) (e ⟨x,hxR⟩)

/-- B.13, conditional on the regular charts built in B.1–B.12. -/
def Orientation : Prop :=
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
      ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ e : ↥R ≃ₜ Y,
        ∃ f : ∀ x : ↥(e '' smoothPart J β (FinFam data A)),
          localLine (Y := Coeff (FinFam data A)) d (0 : Coeff (FinFam data A)) ≃ₗ[ℤ]
            localLine m.toNat x.val,
          continuousOrientation m.toNat (e '' smoothPart J β (FinFam data A)) f

end Obligations

abbrev Statement
    (F : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] {M : ClosedSymplectic E X} {atlas : ThickeningAtlas}
      {J : TameJ M} {g n : ℕ} {Idx : Type} [DecidableEq Idx],
      (Idx → ThickeningDatum g n atlas J) → H₂ X → GraphMetrics X → Prop) : Prop :=
  ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X)
    (D : GraphMetrics X) (g n : ℕ), D.DMCompatible → atlas.Holomorphic →
    ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J), F data β D

def HighOrder : Prop := Statement (fun data β _ => Construction data β)
def Change : Prop := Statement (fun data β _ => Construction data β → Invariance data β)
def SliceComparison : Prop := Statement (fun data β D =>
  (∀ A, ChartObligations _ β (FinFam data A)) → Incidence data β D)
def GeometricFamily : Prop := Statement (fun data β D =>
  (∀ A, ChartObligations _ β (FinFam data A)) → Incidence data β D →
    Pregluing data β D)
def SmoothOrientation : Prop := Statement (fun data β D =>
  (∀ A, ChartObligations _ β (FinFam data A)) → Incidence data β D →
    Gluing data β D → Orientation data β D)


end ImplicitAtlas.Full.GW.AtlasRegularityStages

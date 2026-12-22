import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM Filter Topology
set_option maxHeartbeats 1600000

variable {g n ℓ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

namespace Vertical

def stabilizes (a : ThickenedMap J β α) (D : IncidenceDivisor V X) (ℓ : ℕ)
    (y : Fin ℓ → a.domain.curve.C) : Prop :=
  (∀ j, a.u (y j) ∈ D.interior) ∧
  ∃ h, DM.IsStable (markedRelation g (n+ℓ)) (addMarks a.domain ℓ y h)

/-- ℓ counts only those intersections needed to make the curve stable.
No triviality of the automorphisms of the marked curve is required. -/
structure Stabilizer (a : ThickenedMap J β α) where
  D : IncidenceDivisor V X
  transverse : TransverseToDivisor D a.domain a.u
  ℓ : ℕ
  y : Fin ℓ → a.domain.curve.C
  legal : legalMarks a.domain.curve.ν (Sum.elim a.domain.mark y ∘ finSumFinEquiv.symm)
  hits : ∀ j, a.u (y j) ∈ D.interior
  stable : DM.IsStable (markedRelation g (n+ℓ)) (addMarks a.domain ℓ y legal)
  minimal : ∀ m z, stabilizes a D m z → ℓ ≤ m
  range_ok : stableRange g (n+ℓ)

def listPoints (P : CurvePatch g (n+ℓ)) {r : ℕ} (s : P.B)
    (y : Fin r → (P.obj s).val.curve.C) : Fin r → P.T :=
  fun j => (P.realise s (y j)).val

/-- The identification in (B.1.9) classifies the original n marks together
with the r moving labels, independently of their local ordering. -/
def Classifies (P : CurvePatch g (n+ℓ)) (d : ThickeningDatum g n atlas J)
    (s : P.B) (y : Fin d.r → (P.obj s).val.curve.C) (f : P.T → d.C) : Prop :=
  ∃ h m σ, ∃ e : MarkedCurve.Iso
    (remarkCurve (n := n) (ℓ := ℓ) (P.obj s).val y h)
    (reindex (n := n) (d.family.obj m).val σ),
    ∀ z, f (P.realise s z).val = (d.family.realise m (e.hom z)).val

structure Relabelling (P : CurvePatch g (n+ℓ)) (d : ThickeningDatum g n atlas J) where
  lift : (Fin d.r → P.T) → P.T → d.C
  domain : Set (P.B × (Fin d.r → P.T))
  isOpen : IsOpen domain
  classifies : ∀ s y, (s,listPoints P s y) ∈ domain → Classifies P d s y (lift (listPoints P s y))
  smooth : ContMDiffOn ((ModelWithCorners.pi (fun _ : Fin d.r => 𝓘(ℝ, TotalModel g (n+ℓ)))).prod
    𝓘(ℝ, TotalModel g (n+ℓ))) 𝓘(ℝ, TotalModel g (n+d.r)) ∞
    (fun q : (Fin d.r → P.T) × P.T => lift q.1 q.2)
    {q | (P.F.proj q.2,q.1) ∈ domain ∧ ∀ j, P.F.proj (q.1 j) = P.F.proj q.2}

abbrev Labels (α : ι → ThickeningDatum g n atlas J) := Σ i, Fin (α i).r

/-- A B.1 slice on an actual full-dimensional curve patch. -/
structure Slice (a : ThickenedMap J β α) where
  stab : Stabilizer a
  P : CurvePatch g (n+stab.ℓ)
  fromAtlas : ∃ x, P = atlas.charts g (n+stab.ℓ) stab.range_ok x
  s : P.B
  iso : MarkedCurve.Iso (addMarks a.domain stab.ℓ stab.y stab.legal) (P.obj s).val
  enumerate : ∀ i, ↥(a.u ⁻¹' (α i).D.carrier) ≃ Fin (α i).r
  index : Labels α ≃ Fin (∑ i, (α i).r)
  lift : ∀ i, Relabelling P (α i)
  central : ∀ i, let y := fun j => iso.hom ((enumerate i).symm j).val
                 (s, listPoints P s y) ∈ (lift i).domain ∧
                   ∀ c, (lift i).lift (listPoints P s y) (P.realise s (iso.hom c)).val = a.φ i c
  E : Type
  [en : NormedAddCommGroup E]
  [es : NormedSpace ℝ E]
  [ef : FiniteDimensional ℝ E]
  coeff : E ≃ₗ[ℝ] Coeff α
  lam : AN.NodalPerturbation P.geom J.ac (∑ i, (α i).r) E
  metric : AN.GraphMetric P.T X

attribute [instance] Slice.en Slice.es Slice.ef
variable {a : ThickenedMap J β α} (S : Slice a)

def Slice.input : AN.GWLocalInput 𝓘(ℝ,V) X 𝓘(ℝ,BaseModel g (n+S.stab.ℓ)) S.P.B
    𝓘(ℝ,TotalModel g (n+S.stab.ℓ)) S.P.T n S.stab.ℓ (∑ i, (α i).r) S.E where
  J := J.ac
  D := S.stab.D.toCodimTwoSubmanifold
  Dpt := fun j => (α (S.index.symm j).1).D.toCodimTwoSubmanifold
  family := S.P.F
  geometry := S.P.geom
  perturbation := S.lam
  beta := β
  graphMetric := S.metric

def Slice.center : AN.GWTuple S.input where
  base := S.s
  map z := a.u (S.iso.hom.symm ((S.P.realise S.s).symm z))
  pts j := let t := S.index.symm j
           S.P.realise S.s (S.iso.hom (((S.enumerate t.1).symm t.2).val))
  param := S.coeff.symm a.param

def Slice.lifting (t : Fin (∑ i, (α i).r) → S.P.T) (i : ι) : S.P.T → (α i).C :=
  (S.lift i).lift (fun j => t (S.index ⟨i,j⟩))

/- Pull back along the last variable of the relabelling, at a normalization
point of the incidence model. The final input is vertical along the fibre. -/
open Classical in
def Slice.term (t : Fin (∑ i, (α i).r) → S.P.T) (i : ι) (e : S.E)
    (b : S.P.B) (z : (S.P.geom.norm b).surface.carrier) (x : X)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) : TangentSpace 𝓘(ℝ, V) x :=
  let f := fun q => S.lifting t i ((S.P.geom.norm b).ν q).val
  let w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+(α i).r)) f z v
  if h : f z ∈ (α i).family.regular ∧ w ∈ (α i).family.vertical (f z) then
    (α i).lam (S.coeff e i) ((α i).family.atRegular (f z) h.1) x ⟨w,h.2⟩ else 0

def Slice.sum (t : Fin (∑ i, (α i).r) → S.P.T) (e : S.E)
    (b : S.P.B) (z : (S.P.geom.norm b).surface.carrier) (x : X)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) : TangentSpace 𝓘(ℝ, V) x :=
  ∑ i, S.term t i e b z x v

/-- Agreement only near the marked configuration. The smooth perturbation
is cut off away from a larger neighbourhood. -/
def Slice.Assembled : Prop :=
  ∃ χ : S.P.B × (Fin (∑ i, (α i).r) → S.P.T) → ℝ,
    (∀ᶠ q in 𝓝 (S.s,fun j => (S.center.pts j).val), χ q = 1) ∧
    (∀ b t, χ (b,t) ≠ 0 → ∀ i, (b, fun j => t (S.index ⟨i,j⟩)) ∈ (S.lift i).domain) ∧
    ∀ e b t ht z x v, S.lam.pullback e b t ht z x v =
      χ (b,t) • S.sum t e b z x v

end Vertical
end ImplicitAtlas.Full.GW
end

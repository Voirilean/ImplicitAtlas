import ImplicitAtlas.Specs.Full.FC.SphereCoefficients
import ImplicitAtlas.Specs.Full.HF.MFNovikovCalculation

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.FC
open FA
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

/-- The actual generator basis delta in the doubly finite carrier. -/
def singleSeries {T : Type} (gr : T → ℤ) (a : T → ℝ) (p : T) :
    novikovSubmodule ℚ gr a :=
  ⟨fun q => if q = p then 1 else 0, by
    refine ⟨(Set.finite_singleton (gr p)).subset ?_, fun M =>
      (Set.finite_singleton p).subset ?_⟩
    · rintro n ⟨q,hq,rfl⟩
      by_cases h : q = p
      · exact congrArg gr h
      · exact False.elim (hq (if_neg h))
    · rintro q ⟨hq,_⟩
      exact by_contra (fun h => hq (if_neg h))⟩

section Matrix
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z}
  {H : Type} [Group H] {D : EquivariantFlowCategoryDiagram Z P H}
  {A : EquivariantCornerAtlas D} {o : CornerAtlas.EquivariantCoherentOrientation D A}
  {Γ : GradedActionGroup H} {G : GradedRingStr (NovikovRing ℚ Γ)}
  (V : HF.HF08MFModel Γ G D A o) (ρ : (EQ.mfResolutionSemiBase V.F).cell 0)

abbrev mfBase := ρ.toSemiMap.app 0 (topStdSimplex 0)

def mfVertexFirst :
    ((EQ.mfResolutionSemiBase V.F).vertex ρ).toSemiMap.app 0 (topStdSimplex 0) = mfBase V ρ := by
  rw [(EQ.mfResolutionSemiBase V.F).vertex_zero ρ]

def mfVertexLast :
    ((EQ.mfResolutionSemiBase V.F).lastVertex ρ).toSemiMap.app 0 (topStdSimplex 0) = mfBase V ρ := by
  rw [(EQ.mfResolutionSemiBase V.F).lastVertex_zero_eq ρ]

def mfSource (p : P.gen (mfBase V ρ)) :
    (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex 0).vertex (topStdSimplex 0)) :=
  cast (congrArg P.gen (congrArg (fun τ => ρ.toSemiMap.app 0 τ)
    ((SemiBase.stdSimplex 0).vertex_zero (topStdSimplex 0)).symm)) p

def mfTarget (p : P.gen (mfBase V ρ)) :
    (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex 0).lastVertex (topStdSimplex 0)) :=
  cast (congrArg P.gen (congrArg (fun τ => ρ.toSemiMap.app 0 τ)
    ((SemiBase.stdSimplex 0).lastVertex_zero_eq (topStdSimplex 0)).symm)) p

def castSeries {v w : Z.cell 0} (h : v = w)
    (c : novikovSubmodule ℚ (P.grade v) (P.action v)) :
    novikovSubmodule ℚ (P.grade w) (P.action w) :=
  cast (congrArg (fun z => ↥(novikovSubmodule ℚ (P.grade z) (P.action z))) h) c

theorem castSeries_apply {v w : Z.cell 0} (h : v = w)
    (c : novikovSubmodule ℚ (P.grade v) (P.action v)) (q : P.gen w) :
    (castSeries h c).val q = c.val (cast (congrArg P.gen h.symm) q) := by
  subst w
  rfl

/-- The row is the actual MF nerve map at the specified zero cell,
applied to the genuine delta generator in its specified carrier.
Finiteness follows from the actual carrier; no finite coefficient
hypothesis or independent numeric row is supplied. -/
def mfVertexRow (p : P.gen (mfBase V ρ)) :
    novikovSubmodule ℚ (P.grade (mfBase V ρ)) (P.action (mfBase V ρ)) :=
  let v := (EQ.mfResolutionSemiBase V.F).vertex ρ
  let w := (EQ.mfResolutionSemiBase V.F).lastVertex ρ
  let p' := cast (congrArg P.gen (mfVertexFirst V ρ).symm) p
  let u := (V.carrier v).symm (singleSeries (P.grade _) (P.action _) p')
  castSeries (mfVertexLast V ρ) (V.carrier w ((V.Ht.map ρ).toLinearMap u))

/-- The actual row entry is exactly (7.7.3), i.e. evaluation of
the coherent lifted fundamental obstruction chain, including the
allowed-flow-triple action guard in EQ.mfCoefficientAt. -/
theorem mfVertexRow_apply (p q : P.gen (mfBase V ρ)) :
    (mfVertexRow V ρ p).val q = EQ.mfCoefficientAt ρ (topStdSimplex 0) (mfSource V ρ p) (mfTarget V ρ q) := by
  let v := (EQ.mfResolutionSemiBase V.F).vertex ρ
  let w := (EQ.mfResolutionSemiBase V.F).lastVertex ρ
  let p' := cast (congrArg P.gen (mfVertexFirst V ρ).symm) p
  let q' := cast (congrArg P.gen (mfVertexLast V ρ).symm) q
  let u := (V.carrier v).symm (singleSeries (P.grade _) (P.action _) p')
  change (castSeries (mfVertexLast V ρ) (V.carrier w ((V.Ht.map ρ).toLinearMap u))).val q = _
  rw [castSeries_apply]
  change (V.carrier w ((V.Ht.map ρ).toLinearMap u)).val q' = _
  rw [V.matrix ρ u q']
  have hu : V.carrier v u = singleSeries (P.grade _) (P.action _) p' := by
    exact (V.carrier v).apply_symm_apply _
  rw [hu]
  rw [finsum_eq_single _ p']
  · simp only [singleSeries,if_pos rfl,one_mul]
    simp only [if_true,one_mul]
    congr 1 <;> simp only [p',q',mfSource,mfTarget,cast_cast]
  · intro b hb
    simp [singleSeries,hb]

/-- The degree of the actual MF row follows from its actual
homogeneous degree-one nerve map and the graded carrier equivalences. -/
theorem mfVertexRow_degree (p q : P.gen (mfBase V ρ))
    (hq : P.grade (mfBase V ρ) q ≠ P.grade (mfBase V ρ) p + 1) :
    (mfVertexRow V ρ p).val q = 0 := by
  let v := (EQ.mfResolutionSemiBase V.F).vertex ρ
  let w := (EQ.mfResolutionSemiBase V.F).lastVertex ρ
  let p' := cast (congrArg P.gen (mfVertexFirst V ρ).symm) p
  let q' := cast (congrArg P.gen (mfVertexLast V ρ).symm) q
  let u := (V.carrier v).symm (singleSeries (P.grade _) (P.action _) p')
  have hu : u ∈ (V.Ht.obj v).piece (P.grade _ p') := by
    apply ((V.carrier_actual v).2.1 _ _).mpr
    rw [(V.carrier v).apply_symm_apply]
    refine ⟨(singleSeries (P.grade _) (P.action _) p').property,?_⟩
    intro b hb
    change (if b = p' then (1 : ℚ) else 0) = 0
    exact if_neg (fun h => hb (congrArg (P.grade _) h))
  have hy := (V.Ht.map ρ).homogeneous hu
  have hout := ((V.carrier_actual w).2.1 _ _).mp hy
  change (castSeries (mfVertexLast V ρ) (V.carrier w ((V.Ht.map ρ).toLinearMap u))).val q = 0
  rw [castSeries_apply]
  change (V.carrier w ((V.Ht.map ρ).toLinearMap u)).val q' = 0
  apply hout.2
  intro hq'
  have hgcast {a b : Z.cell 0} (h : a = b) (z : P.gen a) :
      P.grade b (cast (congrArg P.gen h) z) = P.grade a z := by
    subst b
    rfl
  have hp := hgcast (mfVertexFirst V ρ).symm p
  have hq'' := hgcast (mfVertexLast V ρ).symm q
  change P.grade _ p' = _ at hp
  change P.grade _ q' = _ at hq''
  rw [hp,hq''] at hq'
  exact hq (by simpa using hq')

end Matrix
end ImplicitAtlas.Full.FC
end

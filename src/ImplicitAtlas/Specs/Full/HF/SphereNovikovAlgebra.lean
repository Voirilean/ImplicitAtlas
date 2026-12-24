import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.HF.SphereNovikovAlgebra.Convolution

noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
open FA


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ)

def HF08SphereGrading : GradedActionGroup (Multiplicative (sphereGroup D x)) where
  gr g := 2 * c g.toAdd
  a g := a g.toAdd
  gr_mul g h := by simp [mul_add]
  a_mul g h := by simp

abbrev HF08Novikov := NovikovRing ℚ (HF08SphereGrading D x c a)

def hfSphereComm : CommRing (HF08Novikov D x c a) :=
  { (inferInstance : Ring (HF08Novikov D x c a)) with
    mul_comm := hfConvComm (HF08SphereGrading D x c a) }

theorem hfSphereNontrivial : Nontrivial (HF08Novikov D x c a) := by
  refine ⟨1, 0, fun h => ?_⟩
  have e := congrArg (fun u : HF08Novikov D x c a => u.val 1) h
  change (novikovOne (1 : Multiplicative (sphereGroup D x)) : ℚ) = 0 at e
  simp [novikovOne] at e

def hfSphereGraded : GradedRingStr (HF08Novikov D x c a) :=
  hfGrading (HF08SphereGrading D x c a)

variable (H : Hamiltonian M)

abbrev HF08GeneratorModule := Periodic H x →₀ HF08Novikov D x c a

def hfOrbitBasis : Basis (Periodic H x) (HF08Novikov D x c a)
    (HF08GeneratorModule D x c a H) := Finsupp.basisSingleOne

def hfOrbit (p : P_H D H x) : Periodic H x := ⟨p.val.base, p.property⟩

def hfLift (l : Periodic H x) : P_H D H x :=
  ⟨⟨l.val, capClass D (Classical.choice l.val.bounds)⟩, l.property⟩


theorem hfUniqueShift (p : P_H D H x) (hc : CoverStatement M) :
    ∃! b, Recaps D b (hfLift D x H (hfOrbit D x H p)).val p.val := by
  obtain ⟨T, ht, _, _, _, _, horb, _⟩ := (hc D x).2.2
  simp only [← ht]
  exact (horb _ _).mp rfl

def hfShift (hc : CoverStatement M) (p : P_H D H x) : sphereGroup D x :=
  (hfUniqueShift D x H p hc).exists.choose

theorem hfShift_recaps (hc : CoverStatement M) (p : P_H D H x) :
    Recaps D (hfShift D x H hc p) (hfLift D x H (hfOrbit D x H p)).val p.val :=
  (hfUniqueShift D x H p hc).exists.choose_spec

def hfGenerator (hc : CoverStatement M) (p : P_H D H x) : HF08GeneratorModule D x c a H :=
  hfDelta (HF08SphereGrading D x c a) (Multiplicative.ofAdd (hfShift D x H hc p)) •
    hfOrbitBasis D x c a H (hfOrbit D x H p)

theorem hfGenerator_recaps (hc : CoverStatement M) (b : sphereGroup D x)
    (p q : P_H D H x) (h : Recaps D b p.val q.val) :
    hfGenerator D x c a H hc q =
      hfDelta (HF08SphereGrading D x c a) (Multiplicative.ofAdd b) •
        hfGenerator D x c a H hc p := by
  have he : hfOrbit D x H p = hfOrbit D x H q := by
    apply Subtype.ext
    change p.val.base = q.val.base
    obtain ⟨l, u, v, hp, hq, _⟩ := h
    rw [hp, hq]
  have hs : hfShift D x H hc q = b + hfShift D x H hc p := by
    obtain ⟨T, ht, _, _, hadd, _⟩ := (hc D x).2.2
    apply (hfUniqueShift D x H q hc).unique (hfShift_recaps D x H hc q)
    rw [← ht, hadd, ← he, (ht _ _ _).mpr (hfShift_recaps D x H hc p)]
    exact (ht _ _ _).mpr h
  unfold hfGenerator
  rw [hs, he, smul_smul, hfDelta_mul]
  rfl

theorem hfGenerator_lift (hc : CoverStatement M) (l : Periodic H x) :
    hfGenerator D x c a H hc (hfLift D x H l) = hfOrbitBasis D x c a H l := by
  obtain ⟨T, ht, _, hz, _⟩ := (hc D x).2.2
  have hs : hfShift D x H hc (hfLift D x H l) = 0 :=
    (hfUniqueShift D x H _ hc).unique (hfShift_recaps D x H hc _) ((ht _ _ _).mp (hz _))
  unfold hfGenerator
  rw [hs]
  change (1 : HF08Novikov D x c a) • hfOrbitBasis D x c a H l = _
  exact one_smul _ _

theorem hfPeriodShift (recap : RecappingStatement M) (hc : ChernPeriod D M c)
    (ha : AreaPeriod D M a) (F : Flow H) (reg : Regular F)
    (b : sphereGroup D x) (p q : P_H D H x) (h : Recaps D b p.val q.val)
    (i j : ℤ) (s t : ℝ) (hi : conleyZehnder D F p i) (hj : conleyZehnder D F q j)
    (hs : actionValue D p s) (ht : actionValue D q t) :
    (j - i, t - s) = ((HF08SphereGrading D x c a).gr (Multiplicative.ofAdd b),
      (HF08SphereGrading D x c a).a (Multiplicative.ofAdd b)) :=
  recap D x c a hc ha H F reg b p q h i j s t hi hj hs ht

end ImplicitAtlas.Full.HF
end

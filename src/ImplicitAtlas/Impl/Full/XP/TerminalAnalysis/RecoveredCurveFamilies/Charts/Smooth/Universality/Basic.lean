import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Existence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniqueness.Basic

/-!
# Existence and germ uniqueness of local classifying maps at a smooth Kodaira–Spencer injective fibre

Meeting point of the card series `PR_ANALYSIS_DM2-CHARTS-SMOOTH-UNIV-EXIST` and
`PR_ANALYSIS_DM2-CHARTS-SMOOTH-UNIV-UNIQ`: the two finished statements are assembled into the single
existence-and-uniqueness statement required by the target `PR_ANALYSIS_DM2-CHARTS-SMOOTH-UNIV`.

Mathematical content.  Let `F` be a family of stable marked curves of type `(g, n)` whose fibre
over `b` is smooth (node-free) and whose Kodaira–Spencer map at `b` is injective.  Since the base
has dimension `3g - 3 + n`, the Kodaira–Spencer map is then an isomorphism, so `F` is a versal
(Kuranishi) family at `b`:
* existence (Kodaira–Spencer, *A theorem of completeness for complex analytic fibre spaces*,
  Acta Math. 100 (1958); see also Arbarello–Cornalba–Griffiths, *Geometry of Algebraic Curves* II,
  Ch. XI): every family `Q` whose fibre over `c` is isomorphic to the fibre of `F` over `b` is
  locally classified by `F`, i.e. `LocalClassification F Q b c e` is nonempty;
* germ uniqueness (Deligne–Mumford 1969, §1, Lem. (1.3), (1.4); ACG II, Ch. XI, universality of the
  Kuranishi family): any two local classifying maps `L₁`, `L₂` agree on a neighbourhood `V` of `c`
  on the base and on the total space over `V`.

This is the local input that Pardon's implicit atlas on the Gromov–Witten moduli space
(arXiv:1309.2370v6, §9.1–§9.2, Definition 9.2.1 (iv)) uses when it pulls back the universal family
over the Deligne–Mumford moduli space to a local chart and lifts the group action by the universal
property.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

/-- Existence and germ uniqueness of local classifying maps at a smooth Kodaira–Spencer injective
fibre: `F` is versal at `b`.  The first conjunct is `exists_classification`, the second is
`classification_germ_unique`. -/
theorem exists_unique_classification :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
      ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
        Nonempty (LocalClassification F Q b c e) ∧
        ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B,
          IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
          Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V) :=
  fun g n hg F b hnodes hks Q c e =>
    ⟨exists_classification g n hg F b hnodes hks Q c e,
      classification_germ_unique g n hg F b hnodes hks Q c e⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

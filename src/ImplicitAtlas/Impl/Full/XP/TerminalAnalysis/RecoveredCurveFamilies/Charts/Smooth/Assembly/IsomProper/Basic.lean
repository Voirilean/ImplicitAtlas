import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Properness.Basic

/-!
# The isomorphism functor of a smooth family of stable curves is proper (assembly)

This module is the assembly point of the card `PR_ANALYSIS_DM2-ASM-ISOMPROP`.  It exposes, under
the name required by the locked target `src/Targets/PR_ANALYSIS_DM2-ASM-ISOMPROP.lean`, the theorem
`Properness.isom_proper` proved in the sink subcard `TOP` of the dependency DAG.

## Mathematical statement (Deligne–Mumford 1969, §1, Theorem (1.11), properness part)

Let `F : CurveFamilyData g n` be a family in the stable range all of whose fibres are smooth, i.e.
`(F.obj x).val.curve.nodes = ∅` for every base point `x`.  Fix a base point `b` and, for each
automorphism `γ` of the fibre `F_b`, an open neighbourhood `W γ` of the graph of `γ` inside
`F.T × F.T`.  Then there is an open neighbourhood `V` of `b` such that for all `a, c ∈ V` the graph
of every isomorphism `e : F_a ≅ F_c` between the fibres over `a` and `c` is contained in `W γ` for
some automorphism `γ` of the central fibre `F_b`.

Equivalently, the groupoid of fibre isomorphisms is proper over `B × B` near `(b, b)`: a sequence of
isomorphisms between fibres over points tending to `b` has a subsequence converging to an
automorphism of `F_b`.

## Assembly

The statement below is *verbatim* the statement of `Properness.isom_proper` in the module
`ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Properness.Basic`,
so the proof term is that theorem itself.  The subcards it aggregates (all merged into the
mainline) are:

* `IsomProper.Atlas`          (`-ATLAS`)  : a uniform holomorphic disc atlas `uniform_disc_atlas`
                                             for the total space near a node-free fibre;
* `IsomProper.Equicontinuity` (`-EQUI`)   : uniform length–area equicontinuity of isomorphisms
                                             between two surfaces;
* `IsomProper.Separation`     (`-SEP`)    : uniform separation `uniform_mark_separation` of
                                             marked points;
* `IsomProper.MontelDisc`     (`-MONT`)   : a Montel-type compactness theorem `montel_ball` for
                                             balls of maps between hyperbolic surfaces;
* `IsomProper.Equidisc`       (`-EQUIF`)  : uniform equidisc estimates `uniform_equidisc`;
* `IsomProper.NormalLimit`    (`-NORMLIM`): realised isomorphisms form a normal family and a limit
                                             of isomorphisms is an isomorphism
                                             (`normal_family_limit`);
* `IsomProper.Gluing`         (`-GLUE`)   : the limit automorphism `isom_limit`, glued across the
                                             base;
* `IsomProper.Properness`     (`TOP`)     : the final compactness / contradiction argument yielding
                                             `Properness.isom_proper`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Basic

/-- **Deligne–Mumford 1969, Theorem (1.11), properness part.**  For a node-free family `F` of smooth
stable curves, isomorphisms between fibres over points near `b` are uniformly captured by
neighbourhoods of the graphs of automorphisms of the fibre over `b`: given open neighbourhoods `W γ`
of the graph of every automorphism `γ` of `F_b`, some neighbourhood `V` of `b` satisfies that the
graph of every isomorphism `e : F_a ≅ F_c` with `a, c ∈ V` lies inside `W γ` for some `γ`.

Assembled from the sink subcard `TOP`: the proof term is `Properness.isom_proper`. -/
theorem isom_proper :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) →
      ∀ W : MarkedCurve.Iso (F.obj b).val (F.obj b).val → Set (F.T × F.T),
        (∀ γ, IsOpen (W γ)) →
        (∀ γ x, ((F.realise b x).val, (F.realise b (γ.hom x)).val) ∈ W γ) →
        ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∀ a ∈ V, ∀ c ∈ V,
          ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
            ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val,
              ∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W γ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Properness.isom_proper

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Basic

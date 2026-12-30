import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFPairModel.Main

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_PAIR_MODEL_of {I A X : Type} [TopologicalSpace X] {Y : MFSet I}
    (h : AugmentedHorizontal Y A X) (T : Set X) (R : Type) [CommRing R] :
    ∃ M : MFPairModel Y A T R, M.horiz = h :=
  ImplicitAtlas.Full.EQ.MFPair.exists_model h T R

theorem verify_EQ_MF_PAIR_MODEL_map {I A X V : Type} [TopologicalSpace X] [TopologicalSpace V]
    {Y : MFSet I} {T : Set X} {U : Set V} {R : Type} [CommRing R]
    (M : MFPairModel Y A T R) (N : MFPairModel Y A U R)
    (hord : M.horiz.indexOrder = N.horiz.indexOrder) (f : C(X, V)) (hf : Set.MapsTo f T U) :
    ∃! g : M.C ⟶ N.C, M.Induced N f g :=
  ImplicitAtlas.Full.EQ.MFPair.existsUnique_induced M N hord f hf

theorem verify_EQ_MF_PAIR_MODEL_obstruction {I ι : Type} [DecidableEq ι] {Y : MFSet I}
    {Jdx R : Type} [CommRing R] {L : GA.Labels.{0, 0} ι} {U : Finset ι}
    (h : AugmentedHorizontal Y Jdx (GA.E L U)) :
    ∃ O : MFObstructionModel Y Jdx R L U, O.raw.horiz = h :=
  ImplicitAtlas.Full.EQ.MFPair.exists_obstructionModel h

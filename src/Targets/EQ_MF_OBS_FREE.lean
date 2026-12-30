import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFObsFree.Main

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_OBS_FREE {I ι : Type} [DecidableEq ι] {Y : MFSet I} {Jdx R : Type}
    [CommRing R] {L : GA.Labels.{0, 0} ι} {U : Finset ι}
    (O : MFObstructionModel Y Jdx R L U) (hL : GA.UnitsAt L R) (n : ℤ) :
    Module.Free R (O.cx.X n) :=
  ImplicitAtlas.Full.EQ.MFObsFree.obsModel_free O hL n

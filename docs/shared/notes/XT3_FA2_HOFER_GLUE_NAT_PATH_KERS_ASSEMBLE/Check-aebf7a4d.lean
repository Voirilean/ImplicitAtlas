import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformFamilySplit
import ImplicitAtlas.Specs.Full.EL.FloerPathKersProjectionBridge
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Assemble.Basic

open ImplicitAtlas.Full.EL

example (h : FloerPathKersProjectionBridge) : FloerPathDeformKersStep :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Assemble.proved h

#print axioms ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Assemble.proved

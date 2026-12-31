import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.Basic

theorem verify_XT3_HF_TRAJ_COMPACT_ENERGY_BOUND :
    ImplicitAtlas.Full.HF.TrajCompactEnergySplit.TrajCompactEnergyBoundStep :=
  ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.Basic.proved

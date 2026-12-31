import ImplicitAtlas.Specs.Full.HF.TrajCompactLocalSplit
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic

/-!
# Local `C⁰_loc` and energy compactness for rescaled Floer maps (`XT3_HF_TRAJ_COMPACT_LOCAL_COMPACT`)

Pardon, arXiv:1309.2370v6, Appendices B.9 and C.9; McDuff–Salamon (2nd ed.), Theorem 4.1.1 & §8.1.

Given a Gromov graph-trick closed symplectic target `G : RescaledGraphTarget σ` over `(M_big, J_big)`,
every rescaled Floer sequence `u_m` on an open set `U ⊆ ℂ` with uniformly bounded rescaled Floer
energy density `≤ B` lifts to a `J_big`-holomorphic sequence `U_m = G.lift (ℓ m) (t m) (r m) (u m)`
whose `J_big`-energy density is uniformly bounded on `U` by `G.C_upper * (B + 1)` (using `0 ≤ r m ≤ 1`
from `IsRescaledMorsePath`). Applying `GW.LocalFacts.compactness` on `(M_big, J_big)` yields a
subsequence `φ` and a `J_big`-holomorphic limit `V` on `U` with `C⁰_loc` convergence; projecting via
`G.projX` and invoking `G.limit_isRescaledFloer` produces the smooth rescaled Floer limit
`v = G.projX ∘ V` together with `C⁰_loc` convergence and local energy convergence on compact subsets
of `U`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalCompact.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLocalSplit

theorem proved : TrajCompactLocalCompactStep := by
  intro E _ _ _ X _ _ M n σ G
  letI := G.instNormedAddCommGroup
  letI := G.instNormedSpace
  letI := G.instFiniteDimensional
  letI := G.instTopologicalSpace
  letI := G.instChartedSpace
  intro U hU ℓ ℓ₀ t t₀ r r₀ u B hℓ hℓ₀ hr ht hℓ_unif hu hB
  let U_lift : ℕ → ℂ → G.X_big := fun m => G.lift (ℓ m) (t m) (r m) (u m)
  have hhol : ∀ m, GW.HolomorphicOn G.J_big (U_lift m) U :=
    fun m => G.lift_holomorphic (ℓ m) (t m) (r m) (u m) U hU (hℓ m) (hu m)
  have hB_big : ∀ m, ∀ z ∈ U, GW.energyDensity G.J_big (U_lift m) z ≤ G.C_upper * (B + 1) := by
    intro m z hz
    have hup := G.density_upper (ℓ m) (t m) (r m) (u m) U hU (hℓ m) (hu m) z hz
    have hr0 : 0 ≤ r m := (hℓ m).1
    have hr1 : r m ≤ 1 := (hℓ m).2.1
    have hr_sq : (r m) ^ 2 ≤ 1 := by nlinarith
    have hdens : rescaledFloerDensity σ (ℓ m) (t m) (r m) (u m) z ≤ B := hB m z hz
    have hC : 0 < G.C_upper := G.C_upper_pos
    nlinarith
  have hLoc : GW.LocalFacts G.J_big :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic.proved G.M_big G.J_big
  obtain ⟨φ, V, hφ, hV_hol, hV_unif, _hV_energy⟩ :=
    hLoc.compactness U hU U_lift (G.C_upper * (B + 1)) hhol hB_big
  have hlim := G.limit_isRescaledFloer U hU
    (fun m => ℓ (φ m)) ℓ₀
    (fun m => t (φ m)) t₀
    (fun m => r (φ m)) r₀
    (fun m => u (φ m)) V
    (fun m => hℓ (φ m)) hℓ₀
    (hr.comp hφ.tendsto_atTop)
    (ht.comp hφ.tendsto_atTop)
    (fun K hK ε hε => hφ.tendsto_atTop.eventually (hℓ_unif K hK ε hε))
    (fun m => hu (φ m))
    hV_hol hV_unif
  refine ⟨φ, fun z => G.projX (V z), hφ, hlim.1, ?_, hlim.2⟩
  intro K hK hKU N hN_open hN_diag
  let N_big : Set (G.X_big × G.X_big) := (Prod.map G.projX G.projX) ⁻¹' N
  have hN_big_open : IsOpen N_big :=
    hN_open.preimage (G.projX_continuous.prodMap G.projX_continuous)
  have hN_big_diag : Set.diagonal G.X_big ⊆ N_big := by
    rintro ⟨x, y⟩ hxy
    have hEq : x = y := hxy
    subst hEq
    exact hN_diag rfl
  filter_upwards [hV_unif K hK hKU N_big hN_big_open hN_big_diag] with m hm
  intro z hz
  have hmem : (G.projX (U_lift (φ m) z), G.projX (V z)) ∈ N := hm z hz
  simpa [U_lift, G.projX_lift] using hmem

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalCompact.Basic
end

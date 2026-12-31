import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic
import ImplicitAtlas.Impl.Full.HF.MorseStabPoint.Coordinates
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Uniqueness
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Bubble
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cylinder
import ImplicitAtlas.Specs.Full.HF.MorseEquivariantSubatlas
import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch

/-! Pardon, Lemma 10.6.4. Immersion points for an autonomous simplex.

The bubble case uses stability to rule out constant components. In the main
case the autonomous equation applies on the whole cylinder regardless of
the Morse path in the simplex. -/
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open scoped Classical Manifold Topology ContDiff
open Filter Set
namespace ImplicitAtlas.Full.HF.MorseStabPoint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
variable [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {M : GW.ClosedSymplectic E X} {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "Ix" => 𝓘(ℝ, E)

open ImplicitAtlas.Full.DM.Impl.StableComponents
local notation "Sph" => AN.RiemannSphere
local notation "AutS" => Sph ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Sph

/-- A sphere with at most two prescribed points has infinitely many automorphisms
fixing all of them. -/
theorem many_mobius (s : Finset Sph) (hs : s.card < 3) :
    ∃ f : ℕ → AutS, (∀ m x, x ∈ s → f m x = x) ∧
      Function.Injective (fun m => (f m).toEquiv) := by
  have hcard : (s : Set Sph).ncard ≤ 2 := by simpa using (show s.card ≤ 2 by omega)
  obtain ⟨U,hU,_,h⟩ := (Set.infinite_univ (α := Sph)).exists_superset_ncard_eq
    (Set.subset_univ _) s.finite_toSet hcard
  obtain ⟨p,q,hpq,rfl⟩ := Set.ncard_eq_two.mp h
  obtain ⟨ψ,hp,hq⟩ := exists_normalize p q hpq
  let a := fun m : ℕ => ((m + 1 : ℕ) : ℂ)
  have ha (m : ℕ) : a m ≠ 0 := by unfold a; exact_mod_cast Nat.succ_ne_zero m
  let f := fun m => ψ.trans ((scaleDiffeo (a m) (ha m)).trans ψ.symm)
  refine ⟨f, ?_, ?_⟩
  · intro m x hx
    have hfix : scaleDiffeo (a m) (ha m) (ψ x) = ψ x := by
      rcases hU hx with rfl|h
      · rw [hp]; rfl
      · rw [mem_singleton_iff.mp h, hq]
        change OnePoint.some (a m * 0) = OnePoint.some 0
        rw [mul_zero]
    change ψ.symm (scaleDiffeo (a m) (ha m) (ψ x)) = x
    rw [hfix, ψ.symm_apply_apply]
  · intro m l e
    have he := DFunLike.congr_fun e (ψ.symm (OnePoint.some 1))
    have h' : ψ.symm (scaleDiffeo (a m) (ha m) (ψ (ψ.symm (OnePoint.some 1)))) =
        ψ.symm (scaleDiffeo (a l) (ha l) (ψ (ψ.symm (OnePoint.some 1)))) := he
    rw [ψ.apply_symm_apply] at h'
    have ha' : OnePoint.some (a m * 1) = OnePoint.some (a l * 1) :=
      ψ.symm.toEquiv.injective h'
    have ha'' : a m = a l := by simpa using ha'
    unfold a at ha''
    exact Nat.succ.inj (by exact_mod_cast ha'' : m + 1 = l + 1)

/-- Actual node preimages on one component. -/
def sides (T : AN.FloerCylinderTree k) (c : T.Branch) : Finset Sph :=
  (Finset.univ.filter fun a : Fin T.nBubble × Fin 2 =>
    (T.bubbleNode a.1 a.2).1 = c).image (fun a => (T.bubbleNode a.1 a.2).2)

theorem mem_sides (T : AN.FloerCylinderTree k) (c : T.Branch)
    (j : Fin T.nBubble) (l : Fin 2) (h : (T.bubbleNode j l).1 = c) :
    (T.bubbleNode j l).2 ∈ sides T c :=
  Finset.mem_image.mpr ⟨(j,l), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩, rfl⟩

theorem sides_lt (T : AN.FloerCylinderTree k) (c : T.Branch)
    (h : markedSpecialCount T (fun i : Fin 0 => Fin.elim0 i) c < 3) :
    (sides T c).card < 3 := by
  have h' : (sides T c).card ≤ T.nodeSides c := Finset.card_image_le
  unfold markedSpecialCount at h
  omega

omit [FiniteDimensional ℝ E] in
/-- Extend a sphere automorphism on a constant bubble by the identity on
the other branches. All attaching points are fixed individually. -/
theorem extend_auto (a : FloerTrajectory σ γm γp k)
    (c : a.tree.Branch) (hc : a.tree.IsBubbleBranch c)
    (hcst : ∀ x y, a.building.map (a.tree.pieceOf c) c x =
      a.building.map (a.tree.pieceOf c) c y)
    (f : AutS) (hf : ∀ x ∈ sides a.tree c, f x = x) :
    ∃ G : a.Aut, G.mob c = f.toEquiv := by
  let m := fun d : a.tree.Branch => if d = c then f.toEquiv else Equiv.refl Sph
  have hm (i : Fin k) : m (a.tree.main i) = Equiv.refl Sph :=
    if_neg fun e => hc ⟨i,e⟩
  let P := preimageMap (T := a.tree) (T' := a.tree) (Equiv.refl _) m
  have hnode (j : Fin a.tree.nBubble) (l : Fin 2) :
      P (a.tree.bubbleNode j l) = a.tree.bubbleNode j l := by
    refine Prod.ext rfl ?_
    change m (a.tree.bubbleNode j l).1 (a.tree.bubbleNode j l).2 = _
    by_cases h : (a.tree.bubbleNode j l).1 = c
    · unfold m
      rw [if_pos h]
      exact hf _ (mem_sides a.tree c j l h)
    · unfold m
      rw [if_neg h]
      rfl
  have hp (i : Fin k) : P (a.tree.posPoint i) = a.tree.posPoint i := by
    change (a.tree.main i,m (a.tree.main i) (a.tree.posEnd i)) = _
    rw [hm]
    rfl
  have hn (i : Fin k) : P (a.tree.negPoint i) = a.tree.negPoint i := by
    change (a.tree.main i,m (a.tree.main i) (a.tree.negEnd i)) = _
    rw [hm]
    rfl
  have hinj : Function.Injective P := by
    rintro ⟨d,x⟩ ⟨e,y⟩ he
    have hde : d = e := congrArg Prod.fst he
    subst e
    exact Prod.ext rfl ((m d).injective (congrArg Prod.snd he))
  have hiff (x y : a.tree.Preimage) :
      a.tree.GlueRel (P x) (P y) ↔ a.tree.GlueRel x y := by
    unfold AN.FloerCylinderTree.GlueRel
    have ej (x : a.tree.Preimage) (j : Fin a.tree.nBubble) (l : Fin 2) :
        P x = a.tree.bubbleNode j l ↔ x = a.tree.bubbleNode j l := by
      exact (show P x = a.tree.bubbleNode j l ↔ P x = P (a.tree.bubbleNode j l) by
        rw [hnode]).trans hinj.eq_iff
    have ep (i : Fin k) : P x = a.tree.posPoint i ↔ x = a.tree.posPoint i := by
      exact (show P x = a.tree.posPoint i ↔ P x = P (a.tree.posPoint i) by rw [hp]).trans hinj.eq_iff
    have en (i : Fin k) : P y = a.tree.negPoint i ↔ y = a.tree.negPoint i := by
      exact (show P y = a.tree.negPoint i ↔ P y = P (a.tree.negPoint i) by rw [hn]).trans hinj.eq_iff
    simp only [ej,ep,en]
  refine ⟨{
    branch := Equiv.refl _
    mob := m
    shift := fun _ => 0
    piece_eq := fun _ => rfl
    main_eq := fun _ => rfl
    mob_holomorphic := ?_
    mob_symm_holomorphic := ?_
    negEnd_eq := fun i => congrArg Prod.snd (hn i)
    posEnd_eq := fun i => congrArg Prod.snd (hp i)
    glue := fun x y h => by
      first
        | exact (hiff x y).mpr h
        | exact Or.imp (hiff x y).mpr (hiff y x).mpr h
    glue_symm := fun x y h => by
      first
        | exact (hiff x y).mp h
        | exact Or.imp (hiff x y).mp (hiff y x).mp h
    cylinder_eq := ?_
    line_rel := fun i s => by simp
    vertex_rel := fun _ => rfl
    map_eq := ?_
    orbit_rel := fun _ => HEq.rfl }, if_pos rfl⟩
  · intro d
    unfold m
    split
    · exact f.contMDiff.mdifferentiable (by simp)
    · exact mdifferentiable_id
  · intro d
    unfold m
    split
    · exact f.symm.contMDiff.mdifferentiable (by simp)
    · exact mdifferentiable_id
  · intro i d hi x _
    subst i
    simp only [Equiv.refl_apply, add_zero, Prod.mk.eta]
    unfold m
    split
    · subst d
      exact bubble_coord _ _ _ rfl (fun e => hc ⟨_,e.symm⟩) _ _
    · rfl
  · intro i d hi x _
    subst i
    unfold m
    split
    · subst d; exact hcst _ _
    · rfl

omit [FiniteDimensional ℝ E] in
theorem bubble_nonconstant (a : FloerTrajectory σ γm γp k) (ha : a.IsStable)
    (c : a.tree.Branch) (hc : a.tree.IsBubbleBranch c)
    (hs : (sides a.tree c).card < 3) :
    ∃ x y, a.building.map (a.tree.pieceOf c) c x ≠ a.building.map (a.tree.pieceOf c) c y := by
  by_contra! he
  obtain ⟨f,hf,hi⟩ := many_mobius _ hs
  choose g hg using fun m => extend_auto a c hc he (f m) (hf m)
  have hinj : Function.Injective g := by
    intro i j e
    apply hi
    exact (hg i).symm.trans ((congrArg (fun G : a.Aut => G.mob c) e).trans (hg j))
  letI : Finite a.Aut := ha
  letI : Finite ℕ := Finite.of_injective g hinj
  exact Set.infinite_univ (α := ℕ) Set.finite_univ

/-! ### Regular points off the nodes -/
open ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic

omit [FiniteDimensional ℝ E] in
/-- Dropping the angle retains the whole target component. -/
theorem injective_projected_pair {f : Sph → X} {g : Sph → Fin n → ℝ} {z : Sph}
    (hf : MDifferentiableAt Ic Ix f z)
    (hg : MDifferentiableAt Ic 𝓘(ℝ, Fin n → ℝ) g z)
    (hi : Function.Injective (mfderiv Ic Ix f z)) :
    Function.Injective (mfderiv Ic (𝓘(ℝ, E).prod 𝓘(ℝ, Fin n → ℝ))
      (fun x => (f x,g x)) z) := by
  let u := fun x => (f x,g x)
  have hd : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, Fin n → ℝ)) Ix Prod.fst (u z) :=
    mdifferentiable_fst _
  have he := mfderiv_comp z hd (hf.prod_mk hg)
  intro a b hab
  apply hi
  change mfderiv Ic Ix (Prod.fst ∘ u) z a = mfderiv Ic Ix (Prod.fst ∘ u) z b
  rw [he]
  exact congrArg (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, Fin n → ℝ)) Ix Prod.fst (u z)) hab

omit [FiniteDimensional ℝ E] in
theorem regular_away [IsManifold Ix ∞ X] (f : Sph → X) (hf : ContMDiff Ic Ix ∞ f)
    (hne : ∃ x y, f x ≠ f y) (s : Finset Sph) :
    ∃ z ∉ s, mfderiv Ic Ix f z ≠ 0 := by
  obtain ⟨x,y,hxy⟩ := hne
  have hConn : IsConnected (Set.univ : Set Sph) := by
    have he : DenseRange (OnePoint.some : ℂ → Sph) := OnePoint.denseRange_coe
    rw [← he.closure_range]
    exact (isConnected_range OnePoint.continuous_coe).closure
  obtain ⟨z,_,hz⟩ := exists_mfderiv_ne AN.riemannSphereSurface f hf Set.univ
    isClopen_univ hConn ⟨x,mem_univ _,y,mem_univ _,hxy⟩
  let c := chartAt ℂ z
  have hcz : z ∈ c.source := mem_chart_source _ _
  have hct : c z ∈ c.target := c.map_source hcz
  let u := f ∘ c.symm
  have hs : ∀ᶠ w in 𝓝 (c z), ContMDiffAt Ic Ix ∞ u w := by
    filter_upwards [c.open_target.eventually_mem hct] with w hw
    exact (hf _).comp _ ((contMDiffOn_chart_symm (I := Ic) (n := ∞) (x := z)).contMDiffAt
      (c.open_target.mem_nhds hw))
  have hne' : mfderiv Ic Ix u (c z) ≠ 0 := by
    intro h
    have hfg : u ∘ c =ᶠ[𝓝 z] f := by
      filter_upwards [c.open_source.eventually_mem hcz] with w hw
      exact congrArg f (c.left_inv hw)
    apply hz
    have dc : MDifferentiableAt Ic Ic c z := mdifferentiableAt_atlas (chart_mem_atlas _ _) hcz
    rw [← hfg.mfderiv_eq, mfderiv_comp z (hs.self_of_nhds.mdifferentiableAt (by simp)) dc,
      h, ContinuousLinearMap.zero_comp]
  obtain ⟨a,ha⟩ : ∃ a, mfderiv Ic Ix u (c z) a ≠ 0 := by
    by_contra! ht
    exact hne' (ContinuousLinearMap.ext ht)
  have ho := direction_open hs.self_of_nhds (hs.mono fun _ h => h.mdifferentiableAt (by simp)) ha
  have hb : ∀ᶠ w in 𝓝[≠] (c z), w ∉ (s.image c : Set ℂ) := by
    have hfin := (s.image c).finite_toSet
    have hs' := (hfin.diff (t := {c z})).isClosed.isOpen_compl
    have hc' : c z ∈ (↑(s.image c) \ ({c z} : Set ℂ))ᶜ := by simp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hs'.mem_nhds hc'), self_mem_nhdsWithin]
      with w hw hw'
    exact fun he => hw ⟨he,hw'⟩
  obtain ⟨w,hw,hw',hw''⟩ := (hb.and ((ho.and
    (c.open_target.eventually_mem hct)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨c.symm w, fun hm => hw (Finset.mem_image.mpr ⟨_,hm,c.right_inv hw''⟩), ?_⟩
  intro h
  have dc : MDifferentiableAt Ic Ic c.symm w := mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hw''
  apply hw'
  unfold u
  rw [mfderiv_comp w ((hf _).mdifferentiableAt (by simp)) dc, h, ContinuousLinearMap.zero_comp]
  rfl

omit [FiniteDimensional ℝ E] in
theorem complex_inj (A : ℂ →L[ℝ] E) (hn : A ≠ 0)
    (h : ∀ v, A v = 0 → A (Complex.I * v) = 0) : Function.Injective A := by
  intro x y he
  by_contra hxy
  have hv : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have ha : A (x - y) = 0 := by rw [map_sub, he, sub_self]
  apply hn
  apply ContinuousLinearMap.ext
  intro w
  have eq : w = (w / (x-y)).re • (x-y) + (w / (x-y)).im • (Complex.I * (x-y)) := by
    calc
      w = (w / (x-y)) * (x-y) := (div_mul_cancel₀ _ hv).symm
      _ = _ := by
        conv => lhs; rw [cexpand (w / (x-y)), add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  conv => lhs; rw [eq, map_add, map_smul, map_smul, ha, h _ ha, smul_zero, smul_zero, zero_add]
  rfl

def projected (a : FloerTrajectory σ γm γp k) (c : a.tree.Branch) (x : Sph) :
    X × (Fin n → ℝ) :=
  let y := a.building.trajectoryMap (c,x)
  (y.1,y.2.2)

theorem bubble_point (a : FloerTrajectory σ γm γp k) (ha : a.IsStable)
    (c : a.tree.Branch) (hc : a.tree.IsBubbleBranch c)
    (hs : (sides a.tree c).card < 3) :
    ∃ z : Sph, a.tree.IsSmoothPoint (c,z) ∧
      Function.Injective (mfderiv Ic (𝓘(ℝ, E).prod 𝓘(ℝ, Fin n → ℝ)) (projected a c) z) := by
  letI := M.symp.manifold
  let i := a.tree.pieceOf c
  have hn : c ≠ a.tree.main i := fun e => hc ⟨_,e.symm⟩
  let f := a.building.map i c
  have hf : ContMDiff Ic Ix ∞ f := (bubble_hol a c hn).1
  obtain ⟨z,hz,hd⟩ := regular_away f hf (bubble_nonconstant a ha c hc hs) (sides a.tree c)
  refine ⟨z, ?_, ?_⟩
  · refine ⟨⟨rfl, ?_⟩, ?_⟩
    · rintro (h|h) <;> exact hn (congrArg Prod.fst h)
    · intro j l he
      have h := mem_sides a.tree c j l (congrArg Prod.fst he.symm)
      rw [← he] at h
      exact hz h
  · let p := a.line.line i (a.tree.cylinder i c default).2
    have he : projected a c = (fun x => (f x,p.val)) := by
      funext x
      change (f x, (a.line.line i (a.tree.cylinder i c x).2).val) = _
      rw [bubble_coord _ _ _ rfl hn x default]
    rw [he]
    apply injective_projected_pair ((hf z).mdifferentiableAt (by simp)) mdifferentiableAt_const
    let J : E →L[ℝ] E := (σ.almostComplex p).endo (f z)
    let A : ℂ →L[ℝ] E := mfderiv Ic Ix f z
    refine complex_inj A hd ?_
    intro v hv
    have eq : (1 / 2 : ℝ) • (A v + J (A (Complex.I * v))) = 0 :=
      (bubble_hol a c hn).2 z v
    rw [hv, zero_add] at eq
    have ej : J (A (Complex.I * v)) = 0 := by
      have e := congrArg (fun x : E => (2 : ℝ) • x) eq
      simpa only [smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul, smul_zero] using e
    have h2 : J (J (A (Complex.I * v))) = -(A (Complex.I * v)) :=
      (σ.almostComplex p).sq _ _
    rw [ej, map_zero, eq_comm, neg_eq_zero] at h2
    exact h2

/-! ### Main cylinders and the autonomous asymptotic orbit -/
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow

theorem orbit_constant {J : MC.CompatibleJ M} {f : X → ℝ} {H : Hamiltonian M} {F : Flow H}
    (h : AutonomousMorseInput f H F) (hσ : IsAutonomousSimplex J f σ)
    {j : Fin (n+1)} (γ : σ.Orbit j) (t : AN.AngleCircle) :
    γ.angleLoop t = γ.loop 0 := by
  have he : σ.hamiltonian (AN.FloerSimplex.vertex j) = H.value := by
    funext x τ; rw [hσ.1, h.2.1]
  have hγ (r : ℝ) : AN.IsFloerSolutionAt M.symp H.value
      (fun s : ℝ => γ.loop (s : AN.FloerTime)) r := by
    rw [← he]; exact γ.ode _
  have hu := floerSolution_eq_on_Icc M H zero_le_one (fun r _ => hγ r)
    (F.solves (γ.loop 0)) (by rw [F.initial]; rfl)
  have hfix : timeOne F (γ.loop 0) = γ.loop 0 := by
    have h₁ := hu 1 (right_mem_Icc.mpr zero_le_one)
    rw [AddCircle.coe_period] at h₁
    exact h₁.symm
  have hcrit := (h.2.2.2.1 _).mp hfix
  let T := AN.unitCircleToAngle.symm t
  let r := (AddCircle.equivIco (1 : ℝ) 0 T).val
  have hr : r ∈ Ico (0:ℝ) (0+1) := (AddCircle.equivIco (1 : ℝ) 0 T).property
  have hrc : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  have hrT : (r : AN.FloerTime) = T := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
  change γ.loop T = _
  rw [← hrT]
  exact (hu _ hrc).trans (h.2.2.2.2 _ hcrit _ hrc)

def plane (a : FloerTrajectory σ γm γp k) (i : Fin k) (w : ℂ) : X :=
  a.tree.mainCylinderMap a.building.map i ((w.im : AN.AngleCircle),w.re)

/-- Uniform convergence to a constant orbit works along any straight leaf
whose axial velocity is one. -/
theorem leaf_limit {J : MC.CompatibleJ M} {f : X → ℝ} {H : Hamiltonian M} {F : Flow H}
    (h : AutonomousMorseInput f H F) (hσ : IsAutonomousSimplex J f σ)
    (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (z v : ℂ) (hv : v.re = 1) :
    Tendsto (fun r : ℝ => plane a i (z + r • v)) atTop
      (𝓝 ((a.building.orbit i.succ).loop 0)) := by
  apply tendsto_nhds.mpr
  intro U ho hy
  have he := a.building.asymptotic_pos i (Prod.fst ⁻¹' U) (ho.preimage continuous_fst)
    (fun t => show (a.building.orbit i.succ).angleLoop t ∈ U from
      (orbit_constant h hσ _ t).symm ▸ hy)
  have hr : Tendsto (fun r : ℝ => (z + r • v).re) atTop atTop := by
    simp only [Complex.add_re, Complex.smul_re, hv, smul_eq_mul, mul_one]
    exact tendsto_atTop_add_const_left _ _ tendsto_id
  filter_upwards [hr.eventually he] with r h'
  exact h' _

theorem plane_immersion {J : MC.CompatibleJ M} {f : X → ℝ} {H : Hamiltonian M} {F : Flow H}
    (h : AutonomousMorseInput f H F) (hσ : IsAutonomousSimplex J f σ)
    (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (hn : ¬ a.building.IsMorseMain (a.tree.main i)) :
    ∃ z : ℂ, Function.Injective (mfderiv Ic Ix (plane a i) z) := by
  letI := M.symp.manifold
  letI := M.hausdorff
  have he := main_equation (σ := σ) a.tree a.line a.building.map a.building.map_smooth
    a.equation i Set.univ
  have hu : ContMDiff Ic Ix ∞ (plane a i) := contMDiffOn_univ.mp he.1
  let K : X → E →L[ℝ] E := fun x => J.val.ac.endo x
  let B : X → E := fun x => -((1 / (2 * Real.pi) : ℝ) • AN.hamiltonianField M.symp f x)
  have hK (x : X) (v : E) : K x (K x v) = -v := J.val.ac.sq _ _
  have eq (w : ℂ) : K (plane a i w) (du (plane a i) w 1) -
      du (plane a i) w Complex.I = B (plane a i w) := by
    have e := he.2 w (mem_univ _)
    simp only [hσ.1, hσ.2] at e
    have e' : K (plane a i w) (du (plane a i) w 1) + -B (plane a i w) =
        du (plane a i) w Complex.I := by
      unfold B
      rw [neg_neg]
      exact e
    rw [← e']
    abel
  by_contra! hr
  have hz := angular_zero hu hr K hK B eq _ (leaf_limit h hσ a i)
  apply hn
  refine ⟨i,rfl,?_⟩
  intro t t' s
  obtain ⟨r,rfl⟩ := (QuotientAddGroup.mk_surjective t)
  obtain ⟨r',rfl⟩ := (QuotientAddGroup.mk_surjective t')
  have e := const_angular hu hz s r r'
  simp only [plane, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, smul_eq_mul,
    zero_add, mul_zero, add_zero, mul_one] at e
  exact e

omit [FiniteDimensional ℝ E] in
theorem branch_immersion (a : FloerTrajectory σ γm γp k) (i : Fin k) (z : ℂ)
    (hi : Function.Injective (mfderiv Ic Ix (plane a i) z)) :
    Function.Injective (mfderiv Ic Ix (a.building.map i (a.tree.main i)) (liftC a.tree i z)) := by
  have hd := (a.building.map_smooth i _ (a.tree.main_piece i)).contMDiffAt
    ((isOpen_mainOpen a.tree i).mem_nhds (liftC_mem a.tree i z))
  let A : ℂ →L[ℝ] ℂ := mfderiv Ic Ic (liftC a.tree i) z
  let B : ℂ →L[ℝ] E := mfderiv Ic Ix (a.building.map i (a.tree.main i)) (liftC a.tree i z)
  have hall : Function.Injective (B.comp A) := by
    have eq := mfderiv_comp z (hd.mdifferentiableAt (by simp))
      ((liftC_smooth a.tree i z).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv Ic Ix (a.building.map i (a.tree.main i) ∘ liftC a.tree i) z)
      at hi
    rw [eq] at hi
    exact hi
  have hinj : Function.Injective A := fun _ _ e => hall (congrArg B e)
  have hs := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj
  change Function.Injective B
  intro x y
  obtain ⟨x,rfl⟩ := hs x
  obtain ⟨y,rfl⟩ := hs y
  exact fun e => congrArg A (hall e)

theorem axial_smooth (T : AN.FloerCylinderTree k) (i : Fin k) (z : ℂ) :
    MDifferentiableAt Ic 𝓘(ℝ, ℝ) (fun x => (T.cylinder i (T.main i) x).2)
      (liftC T i z) := by
  have hc : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mainZ T i) (liftC T i z) :=
    (T.cylinder_holomorphic i _ (T.main_piece i)).mdifferentiableAt
      ((isOpen_mainOpen T i).mem_nhds (liftC_mem T i z))
  have hr : MDifferentiableAt Ic Ic (mainZ T i) (liftC T i z) := by
    refine (mdifferentiableAt_iff _ _).mpr ⟨hc.continuousAt, ?_⟩
    have h := ((mdifferentiableAt_iff _ _).mp hc).2
    simp only [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at h ⊢
    exact h.restrictScalars ℝ
  have eq : (fun x => (T.cylinder i (T.main i) x).2) =
      (fun w : ℂ => Real.log ‖w‖) ∘ mainZ T i :=
    funext fun x => congrArg Prod.snd (AN.Cylinder.ofC_coord (T.cylinder i (T.main i) x)).symm
  have hn : mainZ T i (liftC T i z) ≠ 0 := (T.cylinder _ _ _).coord_ne_zero
  have hd : DifferentiableAt ℝ (fun w : ℂ => Real.log ‖w‖) (mainZ T i (liftC T i z)) :=
    (differentiableAt_id.norm ℝ hn).log (norm_ne_zero_iff.mpr hn)
  rw [eq]
  exact hd.mdifferentiableAt.comp _ hr

theorem main_point {J : MC.CompatibleJ M} {f : X → ℝ} {H : Hamiltonian M} {F : Flow H}
    (h : AutonomousMorseInput f H F) (hσ : IsAutonomousSimplex J f σ)
    (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (hs : markedSpecialCount a.tree (fun j : Fin 0 => Fin.elim0 j) (a.tree.main i) < 3)
    (hn : ¬ a.building.IsMorseMain (a.tree.main i)) :
    ∃ z : AN.RiemannSphere, a.tree.IsSmoothPoint (a.tree.main i,z) ∧
      Function.Injective (mfderiv Ic (𝓘(ℝ, E).prod 𝓘(ℝ, Fin n → ℝ))
        (projected a (a.tree.main i)) z) := by
  obtain ⟨z,hz⟩ := plane_immersion h hσ a i hn
  refine ⟨liftC a.tree i z, ?_, ?_⟩
  · have hmain : ¬ a.tree.IsBubbleBranch (a.tree.main i) := fun hb => hb ⟨i,rfl⟩
    unfold markedSpecialCount at hs
    rw [if_neg hmain] at hs
    have h0 : (sides a.tree (a.tree.main i)).card = 0 := by
      have hh : (sides a.tree (a.tree.main i)).card ≤ a.tree.nodeSides (a.tree.main i) :=
        Finset.card_image_le
      omega
    refine ⟨?_, ?_⟩
    · change _ ∈ a.tree.puncturedNorm (a.tree.pieceOf (a.tree.main i))
      rw [a.tree.main_piece]
      obtain ⟨hm,hp⟩ := (mem_mainOpen _ _ _).mp (liftC_mem a.tree i z)
      refine ⟨a.tree.main_piece i, ?_⟩
      rintro (e|e)
      · exact hm (congrArg Prod.snd e)
      · exact hp (congrArg Prod.snd e)
    · intro j l e
      have hm := mem_sides a.tree _ j l (congrArg Prod.fst e.symm)
      rw [Finset.card_eq_zero.mp h0] at hm
      simp at hm
  · have hd := (a.building.map_smooth i _ (a.tree.main_piece i)).contMDiffAt
      ((isOpen_mainOpen a.tree i).mem_nhds (liftC_mem a.tree i z))
    let p := fun s => (a.line.line i s).val
    have hp : Differentiable ℝ p := (a.line.smooth i).differentiable (by simp)
    have eq : projected a (a.tree.main i) = (fun x =>
        (a.building.map i (a.tree.main i) x, p (a.tree.cylinder i (a.tree.main i) x).2)) := by
      funext x
      simp only [projected, AN.FloerSmoothBuilding.trajectoryMap,
        AN.FloerSmoothBuilding.value, a.tree.main_piece, p]
    rw [eq]
    exact injective_projected_pair (hd.mdifferentiableAt (by simp))
      ((hp _).mdifferentiableAt.comp _ (axial_smooth a.tree i z)) (branch_immersion a i z hz)

/-! ### The projected trajectory -/

/-- Each non-Morse unstable branch has a smooth immersion point after dropping
the angular coordinate. -/
theorem invariantStabilizingPoint :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (J : MC.CompatibleJ M) (f : X → ℝ) (H : Hamiltonian M) (F : Flow H),
      AutonomousMorseInput f H F →
      ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n), IsAutonomousSimplex J f σ →
      ∀ (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
        InvariantStabilizingPointStatement (σ := σ) (γm := γm) (γp := γp) := by
  intro E _ _ _ X _ _ M J f H F h n σ hσ γm γp k a ha c hs hn
  by_cases hc : a.tree.IsMainBranch c
  · obtain ⟨i,rfl⟩ := hc
    exact main_point h hσ a i hs hn
  · exact bubble_point a ha c hc (sides_lt _ _ hs)

end ImplicitAtlas.Full.HF.MorseStabPoint
end

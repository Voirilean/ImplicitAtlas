import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Transverse

/-!
# The boundary of a descending cell counts the trajectories to the cells below
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  {F : GradientFlow J f}

local instance (priority := 100000) t2R : T2Space ℝ := OrderClosedTopology.to_t2Space

local instance (priority := 100000) t2Pi (n : ℕ) : T2Space (Fin n → ℝ) := Pi.t2Space

theorem bdry_compact {n m : ℕ} (b : AffineBasis (Fin (m+2)) ℝ (Fin n → ℝ))
    (h0 : ∀ i, 0 < b.coord i 0) : CompactSpace (Bdry b) := by
  refine isCompact_iff_compactSpace.mp ?_
  refine IsCompact.of_isClosed_subset (s := convexHull ℝ (range b))
    (finite_range b).isCompact_convexHull
    (isClosed_eq (gauge_cont b) continuous_const) fun x hx => ?_
  rw [b.convexHull_eq_nonneg_coord]
  exact (gauge_le_one_iff b h0).mp (le_of_eq hx)

theorem rel_preimage {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z))
    (hg : Function.Injective g) (A : Set Z) (n : ℕ) (c : singularChain ℤ Y n)
    (h : Rel ℤ A n (push ℤ n g c)) : Rel ℤ (g ⁻¹' A) n c := by
  cases n with
  | zero => exact rel_zero _ _
  | succ n =>
    have h1 := (rel_succ _ _ _).mp h
    rw [push_bd] at h1
    rw [rel_succ]
    exact supp_preimage g hg A n _ h1

namespace Frame

variable {k : ℕ} (Φ' : Frame F (k+1)) (r : CritIdx F (k+1)) (Φ : Frame F k)

theorem compress_set (hMS : IsMorseSmale F) {C : Set X} (hCc : IsCompact C)
    (hCA : C ⊆ level F (k+1)) : ∃ T0 : ℝ, ∀ T, T0 ≤ T → ∀ x ∈ C, dflow F T x ∈ Φ.Mset := by
  haveI := M.hausdorff
  set V : ℕ → Set X := fun m => dflow F m ⁻¹' Φ.Mset with hV
  have hstep : ∀ (s t : ℝ) (x : X), s ≤ t → dflow F s x ∈ Φ.Mset → dflow F t x ∈ Φ.Mset := by
    intro s t x h hx
    have e : dflow F t x = dflow F (t - s) (dflow F s x) := by
      rw [← dflow_add, sub_add_cancel]
    rw [e]
    exact Φ.M_flow hMS (sub_nonneg.mpr h) hx
  have hmono : Monotone V := fun m m' h x hx => hstep m m' x (Nat.cast_le.mpr h) hx
  have hcov : C ⊆ ⋃ m, V m := by
    intro x hx
    obtain ⟨p, hp, hlt, hu⟩ := hCA hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · refine mem_iUnion.mpr ⟨0, Or.inl ?_⟩
      exact level_flow ⟨p, hp, h, hu⟩ _
    · have h1 := (mem_unstable_iff F p x).mp hu
      have h2 : ∀ᶠ t in atTop, dflow F t x ∈ (Φ.std ⟨p, hp, h⟩).B :=
        h1 ((Φ.openB hMS _).mem_nhds (Φ.std ⟨p, hp, h⟩).mem_B)
      obtain ⟨m, hm⟩ := (tendsto_natCast_atTop_atTop.eventually h2).exists
      exact mem_iUnion.mpr ⟨m, Φ.B_sub_M _ hm⟩
  obtain ⟨m, hm⟩ := hCc.elim_directed_cover V
    (fun m => (Φ.openM hMS).preimage (dmapC F m).continuous) hcov hmono.directed_le
  exact ⟨m, fun T hT x hx => hstep m T x hT (hm hx)⟩

theorem d_cell (hMS : IsMorseSmale F) :
    bd ℤ k (Φ'.cellX hMS r) = push ℤ k (Φ'.sph r) (fund Φ'.q Φ'.hq) := by
  have e : Φ'.sph r = (incl Φ'.Mset).comp ((Φ'.thetaM hMS r).comp (bdryIncl Φ'.q)) :=
    ContinuousMap.ext fun _ => rfl
  unfold Frame.cellX Frame.cellM
  rw [push_bd, push_bd, ← push_fund Φ'.q Φ'.hq, e, push_comp, push_comp]

theorem boundary (hMS : IsMorseSmale F) [hcf : Fintype (CritIdx F k)] :
    ∃ σ : (p : CritIdx F k) → Φ'.Meet r p → ℤ, (∀ p x, σ p x = 1 ∨ σ p x = -1) ∧
      Bnd (level F (k+1)) (level F k) k (bd ℤ k (Φ'.cellX hMS r) -
        ∑ p, (∑ᶠ x : Φ'.Meet r p, σ p x) • Φ.cellX hMS p) := by
  classical
  haveI := M.hausdorff
  haveI := M.symp.finite
  have hB := basics F hMS
  have hmf : ∀ p : CritIdx F k, Finite (Φ'.Meet r p) := fun p => Φ'.meet_finite r p hMS
  haveI hmft : ∀ p : CritIdx F k, Fintype (Φ'.Meet r p) := fun p =>
    @Fintype.ofFinite _ (hmf p)
  haveI hsig : Fintype (Σ p : CritIdx F k, Φ'.Meet r p) := @Sigma.instFintype _ _ hmft hcf
  haveI : Finite (Σ p : CritIdx F k, Φ'.Meet r p) := @Finite.of_fintype _ hsig
  set b := Φ'.q with hb
  have hbq := Φ'.hq
  haveI := bdry_compact b hbq
  set z0 := fund b hbq with hz0
  have hz0r : ∀ A : Set (Bdry b), Rel ℤ A k z0 := fun A => fund_rel b hbq A
  set pts : (Σ p : CritIdx F k, Φ'.Meet r p) → Bdry b := fun i => i.2.1 with hpts
  have hptsinj : Function.Injective pts := by
    rintro ⟨p, x⟩ ⟨p', x'⟩ h
    have h' : x.1 = x'.1 := h
    have hp : p = p' := by
      refine Subtype.ext (unstable_unique hB x.2 ?_)
      rw [h']
      exact x'.2
    subst hp
    exact congrArg (Sigma.mk p) (Subtype.ext h')
  obtain ⟨T0, hT0⟩ := Φ.compress_set hMS (C := range (Φ'.sph r))
    (isCompact_range (Φ'.sph r).continuous)
    (by rintro _ ⟨x, rfl⟩; exact Φ'.sph_mem r hMS x)
  have hev : ∀ i : (Σ p : CritIdx F k, Φ'.Meet r p),
      ∀ᶠ t in atTop, dflow F t (Φ'.sph r (pts i)) ∈ (Φ.std i.1).B := by
    intro i
    exact (mem_unstable_iff F _ _).mp i.2.2 ((Φ.openB hMS _).mem_nhds (Φ.std i.1).mem_B)
  obtain ⟨T, hTT, hTB⟩ := ((eventually_ge_atTop (max T0 0)).and (eventually_all.mpr hev)).exists
  have hT : 0 ≤ T := le_trans (le_max_right _ _) hTT
  set Θ : C(Bdry b, Φ.Mset) := ⟨fun z => ⟨dflow F T (Φ'.sph r z),
    hT0 T (le_trans (le_max_left _ _) hTT) _ ⟨z, rfl⟩⟩,
    ((dmapC F T).continuous.comp (Φ'.sph r).continuous).subtype_mk _⟩ with hΘ
  set c := push ℤ k Θ z0 with hc
  have hcr : Rel ℤ Φ.lowA k c :=
    (pm_cl (R := ℤ) (A := (∅ : Set (Bdry b))) (B := Φ.lowA) Θ (mapsTo_empty _ _) (hz0r ∅)).1
  have hred : Bnd (level F (k+1)) (level F k) k
      (push ℤ k (Φ'.sph r) z0 - push ℤ k (incl Φ.Mset) c) := by
    have e : push ℤ k (incl Φ.Mset) c = push ℤ k (dmapC F T) (push ℤ k (Φ'.sph r) z0) := by
      rw [hc, ← push_comp, ← push_comp]
      rfl
    rw [e]
    refine flow_bnd (Z := level F (k+1)) (A := level F k) (fun t _ x hx => level_flow hx t)
      (fun t _ x hx => level_flow hx t) hT k _ ?_ ?_
    · refine push_supp (Φ'.sph r) (A := univ) (B := level F (k+1))
        (fun x _ => Φ'.sph_mem r hMS x) ?_
      exact (Finsupp.mem_supported ℤ _).mpr fun _ _ => subset_univ _
    · exact (pm_cl (R := ℤ) (A := (∅ : Set (Bdry b))) (B := level F k) (Φ'.sph r)
        (mapsTo_empty _ _) (hz0r ∅)).1
  have hfin : (range fun i : (Σ p : CritIdx F k, Φ'.Meet r p) => (pts i).1).Finite :=
    finite_range _
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  have hch : ∀ i : (Σ p : CritIdx F k, Φ'.Meet r p),
      ∃ W : Set (Fin k → ℝ), IsOpen W ∧ ∃ h0 : (0 : Fin k → ℝ) ∈ W, ∃ j : C(W, Bdry b),
        Topology.IsOpenEmbedding j ∧ j ⟨0, h0⟩ = pts i ∧
          ∀ w : W, (j w).1 ∈ U (pts i).1 ∧ dflow F T (Φ'.sph r (j w)) ∈ (Φ.std i.1).B ∧
            ((Φ.std i.1).C.e (dflow F T (Φ'.sph r (j w)))).1 = w.1 := fun i =>
    Φ'.chart_at r i.1 hMS Φ i.2 T (hTB i) (U (pts i).1) (hU _).2 (hU _).1
  choose W hWo h0W j hjo hj0 hjp using hch
  have hKN : ∀ i, ({pts i} : Set (Bdry b)) ⊆ range (j i) := fun i =>
    singleton_subset_iff.mpr ⟨_, hj0 i⟩
  have hd : ∀ i i', i ≠ i' → Disjoint (range (j i)) (range (j i')) := by
    intro i i' hne
    have h1 : (pts i).1 ≠ (pts i').1 := fun h => hne (hptsinj (Subtype.ext h))
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨w, rfl⟩ ⟨w', hw'⟩
    have h2 := (hjp i w).1
    have h3 := (hjp i' w').1
    rw [hw'] at h3
    exact Set.disjoint_left.mp (hUd ⟨i, rfl⟩ ⟨i', rfl⟩ h1) h2 h3
  obtain ⟨w, hw, hwr, htot, hloc⟩ := finite_closed (fun i => ({pts i} : Set (Bdry b)))
    (fun _ => isClosed_singleton) (fun i => range (j i)) (fun i => (hjo i).isOpen_range) hd hKN
    k z0 (hz0r _)
  have hmaps : ∀ p : CritIdx F k,
      MapsTo Θ (⋃ i, ({pts i} : Set (Bdry b)))ᶜ (Φ.closedK p)ᶜ := by
    intro p z hz hu
    apply hz
    have h1 : dflow F T (Φ'.sph r z) ∈ unstable F p.1 := hu
    have h2 : Φ'.sph r z ∈ unstable F p.1 := by
      have h3 := ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh.unstable_flow F h1 (-T)
      rwa [← dflow_add, neg_add_cancel, dflow_zero] at h3
    exact mem_iUnion.mpr ⟨⟨p, ⟨z, h2⟩⟩, rfl⟩
  have hsum : ∀ p : CritIdx F k, cl ℤ (Φ.closedK p)ᶜ k c =
      ∑ i, cl ℤ (Φ.closedK p)ᶜ k (push ℤ k Θ (w i)) := by
    intro p
    have h1 := (pm_cl (R := ℤ) Θ (hmaps p) (hz0r _)).2
    rw [htot, map_sum] at h1
    rw [hc, ← h1]
    exact Finset.sum_congr rfl fun i _ => (pm_cl (R := ℤ) Θ (hmaps p) (hwr i)).2
  have hother : ∀ (p : CritIdx F k) i, i.1 ≠ p →
      cl ℤ (Φ.closedK p)ᶜ k (push ℤ k Θ (w i)) = 0 := by
    intro p i hip
    have h1 : push ℤ k Θ (w i) ∈ supp ℤ (Φ.closedK p)ᶜ k := by
      refine push_supp Θ (A := range (j i)) (B := (Φ.closedK p)ᶜ) ?_ (hw i)
      rintro _ ⟨v, rfl⟩ hu
      have hv := (hjp i v).2.1
      have hW := (Φ.std i.1).B_sub hv
      exact Set.disjoint_left.mp (Φ.off i.1 p hip) hW hu
    rw [cl_eq_zero_iff (rel_of_supp h1)]
    exact ⟨0, by rw [map_zero, sub_zero]; exact h1⟩
  have hsign : ∀ i : (Σ p : CritIdx F k, Φ'.Meet r p), ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      Φ.E_ hMS i.1 k (cl ℤ (Φ.closedK i.1)ᶜ k (push ℤ k Θ (w i))) =
        s • Φ.E_ hMS i.1 k (cl ℤ (Φ.closedK i.1)ᶜ k (Φ.cellM hMS i.1)) := by
    intro i
    set p := i.1 with hp
    have hwi : w i ∈ supp ℤ (j i '' univ) k := by
      rw [image_univ]
      exact hw i
    obtain ⟨v, -, hv⟩ := lift_supp (R := ℤ) (j i) (hjo i).isEmbedding univ k _ hwi
    set Q : Set (W i) := Subtype.val ⁻¹' ({0}ᶜ : Set (Fin k → ℝ)) with hQ
    have hjQ : Q = j i ⁻¹' ({pts i}ᶜ : Set (Bdry b)) := by
      ext a
      have key : j i a = pts i ↔ (a.1 : Fin k → ℝ) = 0 := by
        rw [← hj0 i]
        exact ⟨fun h => congrArg Subtype.val ((hjo i).injective h),
          fun h => congrArg (j i) (Subtype.ext h)⟩
      exact not_congr key.symm
    have hjm : MapsTo (j i) Q ({pts i}ᶜ : Set (Bdry b)) := fun a ha => by
      rw [hjQ] at ha
      exact ha
    have hvr : Rel ℤ Q k v := by
      rw [hjQ]
      refine rel_preimage (j i) (hjo i).injective _ k v ?_
      rw [hv]
      exact (hloc i).1
    obtain ⟨-, hje⟩ := pm_cl (R := ℤ) (j i) hjm hvr
    rw [hv, (hloc i).2] at hje
    have hjb : Function.Bijective (pm (R := ℤ) Q ({pts i}ᶜ : Set (Bdry b)) (j i) hjm k) := by
      refine emb_bij (j i) (hjo i) {pts i} isClosed_singleton (hKN i) Q hjQ hjm k
    have hgv : IsGen (cl ℤ Q k v) := by
      refine IsGen.of_map (AddMonoidHom.mk'
        (fun x => pm (R := ℤ) Q ({pts i}ᶜ : Set (Bdry b)) (j i) hjm k x)
        (fun a a' => map_add _ a a')) hjb ?_
      show IsGen (pm (R := ℤ) Q ({pts i}ᶜ : Set (Bdry b)) (j i) hjm k (cl ℤ Q k v))
      rw [hje]
      exact sphere_gen b hbq (pts i)
    have hBmem : ∀ a : W i, (Θ (j i a)).1 ∈ (Φ.std p).B := fun a => (hjp i a).2.1
    let h : C(W i, (Φ.std p).B) := ⟨fun a => ⟨(Θ (j i a)).1, hBmem a⟩,
      (continuous_subtype_val.comp (Θ.continuous.comp (j i).continuous)).subtype_mk _⟩
    have hG : (Φ.Gmap p).comp h = ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (W i) :=
      ContinuousMap.ext fun a => (hjp i a).2.2
    have hhm : MapsTo h Q (Φ.offB p) := by
      intro a ha hu
      apply ha
      have h1 := ((Φ.std p).C.unst _ (hBmem a).1).mp hu
      have h2 : a.1 = 0 := ((hjp i a).2.2).symm.trans h1
      exact h2
    obtain ⟨hhr, hhe⟩ := pm_cl (R := ℤ) h hhm hvr
    obtain ⟨-, hie⟩ := pm_cl (R := ℤ) (Φ.inclB p) (Φ.inclB_maps p) hhr
    have hcomp : push ℤ k Θ (w i) = push ℤ k (Φ.inclB p) (push ℤ k h v) := by
      rw [← hv, ← push_comp, ← push_comp]
      rfl
    have hi0 : MapsTo (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (W i)) Q
        ({0}ᶜ : Set (Fin k → ℝ)) := fun _ h => h
    have hib : Function.Bijective (pm (R := ℤ) Q ({0}ᶜ : Set (Fin k → ℝ))
        (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (W i)) hi0 k) := by
      refine emb_bij _ (hWo i).isOpenEmbedding_subtypeVal {0} isClosed_singleton ?_ Q rfl hi0 k
      intro x hx
      rw [mem_singleton_iff] at hx
      exact ⟨⟨x, hx ▸ h0W i⟩, rfl⟩
    have hval : Φ.E_ hMS p k (cl ℤ (Φ.closedK p)ᶜ k (push ℤ k Θ (w i))) =
        pm (R := ℤ) Q ({0}ᶜ : Set (Fin k → ℝ))
          (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (W i)) hi0 k (cl ℤ Q k v) := by
      rw [hcomp, ← hie, E_incl, ← hhe, pm_comp]
      exact pm_congr _ _ _ _ hG _ _
    have hgen : IsGen (pm (R := ℤ) Q ({0}ᶜ : Set (Fin k → ℝ))
        (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (W i)) hi0 k (cl ℤ Q k v)) :=
      hgv.map (AddMonoidHom.mk'
        (fun x => pm (R := ℤ) Q ({0}ᶜ : Set (Fin k → ℝ))
          (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (W i)) hi0 k x)
        (fun a a' => map_add _ a a')) hib
    obtain ⟨s, hs, he⟩ := (Φ.cellM_gen hMS p).eq_or_neg hgen
    exact ⟨s, hs, hval.trans he⟩
  choose s hs hse using hsign
  refine ⟨fun p x => s ⟨p, x⟩, fun p x => hs ⟨p, x⟩, ?_⟩
  set a : CritIdx F k → ℤ := fun p => ∑ᶠ x : Φ'.Meet r p, s ⟨p, x⟩ with ha
  set m := ∑ p, a p • Φ.cellM hMS p with hm
  have hmr : Rel ℤ Φ.lowA k m := Φ.sum_rel hMS a
  have hdr : Rel ℤ Φ.lowA k (c - m) := by
    have := rel_add hcr (rel_smul (-1 : ℤ) hmr)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have hcomp : ∀ p : CritIdx F k, cl ℤ (Φ.closedK p)ᶜ k c = cl ℤ (Φ.closedK p)ᶜ k m := by
    intro p
    refine (Φ.E_ hMS p k).injective ?_
    have huniv : (Finset.univ : Finset (Σ p : CritIdx F k, Φ'.Meet r p)) =
        Finset.univ.sigma fun _ => Finset.univ := by
      ext
      simp
    rw [hm, Φ.sum_local hMS a p, map_zsmul, hsum p, map_sum, huniv, Finset.sum_sigma,
      Finset.sum_eq_single p]
    · have h1 : ∀ x : Φ'.Meet r p,
          Φ.E_ hMS p k (cl ℤ (Φ.closedK p)ᶜ k (push ℤ k Θ (w ⟨p, x⟩))) =
            s ⟨p, x⟩ • Φ.E_ hMS p k (cl ℤ (Φ.closedK p)ᶜ k (Φ.cellM hMS p)) := fun x =>
        hse ⟨p, x⟩
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_smul]
      rw [show a p = ∑ x : Φ'.Meet r p, s ⟨p, x⟩ from finsum_eq_sum_of_fintype _]
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hother p ⟨p', x⟩ hp', map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h0 : cl ℤ Φ.lowA k (c - m) = 0 := by
    refine Φ.local_inj hMS k (c - m) hdr fun p => ?_
    have h1 : Rel ℤ (Φ.closedK p)ᶜ k (c - m) := rel_mono (Φ.lowA_sub hMS p) hdr
    have h2 := cl_add h1 (rel_mono (Φ.lowA_sub hMS p) hmr)
    rw [sub_add_cancel, hcomp p] at h2
    exact self_eq_add_left.mp h2
  refine Φ.of_local hMS k hdr h0 ?_
  have hlin : ∑ p, a p • Φ.cellX hMS p = push ℤ k (incl Φ.Mset) m := by
    rw [hm, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_zsmul]
    rfl
  have e : bd ℤ k (Φ'.cellX hMS r) - ∑ p, a p • Φ.cellX hMS p - push ℤ k (incl Φ.Mset) (c - m) =
      push ℤ k (Φ'.sph r) z0 - push ℤ k (incl Φ.Mset) c := by
    rw [hlin, Φ'.d_cell r hMS, map_sub]
    abel
  show Bnd (level F (k+1)) (level F k) k
    (bd ℤ k (Φ'.cellX hMS r) - ∑ p, a p • Φ.cellX hMS p - push ℤ k (incl Φ.Mset) (c - m))
  rw [e]
  exact hred

end Frame

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end

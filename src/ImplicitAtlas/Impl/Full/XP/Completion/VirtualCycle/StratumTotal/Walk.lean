import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Step
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Slice
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Orientable
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.CellLike
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Obs

/-! Walking up the strata on the diagonal slice: a cycle family for the stratified complex which
generates the local homology of its lowest stratum at a point also generates the local homology
of a top stratum at nearby points (Pardon, Example 6.2.1 and Lemma 4.3.2). -/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA)
  (I : Finset ι) (R : Type) [CommRing R]

scoped instance slS_t2 (s : S) : T2Space (slS SA hv I s) := by
  have h1 : T2Space ((closedAtlas SA hv s).Regular I) :=
    inferInstanceAs (T2Space {p // p ∈ (closedAtlas SA hv s).charts.reg I})
  have h2 : T2Space (GA.E (closedAtlas SA hv s).lab (Finset.univ \ I)) := obs_t2 _ _
  exact @Prod.t2Space _ _ _ h1 _ h2

/-- The level of a point of a slice. -/
def slev (s : S) (p : slS SA hv I s) : S := SA.chartLevel I p.1.val.val

theorem slev_le (s : S) (p : slS SA hv I s) : slev SA hv I s p ≤ s := p.1.val.property

theorem isOpen_slev_ge (t s : S) : IsOpen {p : slS SA hv I s | t ≤ slev SA hv I s p} :=
  (SA.chart_lsc I t).preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))

theorem slev_dim_lt (s : S) (p : slS SA hv I s) {t u : S} (ht : slev SA hv I s p = t)
    (htu : t < u) : SA.baseStrata.dim t < SA.baseStrata.dim u :=
  chart_dim_lt SA I p.1.val.val p.1.property ht htu

/-- The half chart of a slice at a point of a lower stratum. -/
theorem slice_half_chart (s : S) (p : slS SA hv I s) (hp : slev SA hv I s p < s) :
    ∃ m : ℕ, GA.regDim (closedAtlas SA hv s) I + GA.dimE SA.atlas.lab (Finset.univ \ I) = m + 1 ∧
      ∃ χ : PartialHomeomorph (slS SA hv I s) (Half m), p ∈ χ.source ∧
        ∀ w ∈ χ.source, (slev SA hv I s w < s ↔ (χ w).1.1 = 0) := by
  obtain ⟨m, hm, χ, hx, hχ⟩ := half_chart (closedAtlas SA hv s) I p.1 hp
  obtain ⟨f⟩ := obs_homeo SA.atlas.lab (Finset.univ \ I)
  obtain ⟨g⟩ := half_prod m (GA.dimE SA.atlas.lab (Finset.univ \ I))
  refine ⟨m + GA.dimE SA.atlas.lab (Finset.univ \ I), by rw [hm]; omega,
    (χ.prod f.toPartialHomeomorph).trans g.1.toPartialHomeomorph,
    ⟨⟨hx, trivial⟩, trivial⟩, fun w hw => ?_⟩
  have e : (g.1 (χ w.1, f w.2)).1 = (χ w.1).1 := g.2 _
  change slev SA hv I s w < s ↔ (g.1 (χ w.1, f w.2)).1.1 = 0
  rw [e]
  exact hχ w.1 hw.1.1

/-- The relations of a cycle family of the stratified complex, read off near the point. -/
structure CycleData (R : Type) [CommRing R] (N : Set (SliceSpace SA.atlas I)) where
  chain : ∀ (s : S) (k : ℕ), singularChain R (slS SA hv I s) k
  coeff : S → S → R
  coeff_unit : ∀ t s, t ≤ s → SA.baseStrata.dim s = SA.baseStrata.dim t + 1 → IsUnit (coeff t s)
  rel : ∀ (s : S) (k : ℕ),
    (((singularFunctor R).obj (TopCat.of (slS SA hv I s))).d (k+1) k).hom (chain s (k+1)) +
      ∑ t : S, (if h : t ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim t + 1 then
        coeff t s • push R k (sliceIncl SA hv I h.1) (chain t k) else 0) ∈
      supp R (sliceInclTop SA hv I s ⁻¹' N)ᶜ k

variable {SA hv I R}

/-- The chain of the stratum `s` generates its local homology at `p`. -/
def GenAt {N : Set (SliceSpace SA.atlas I)} (c : CycleData SA hv I R N) (s : S) (k : ℕ)
    (p : slS SA hv I s) : Prop :=
  Rel R ({p}ᶜ : Set (slS SA hv I s)) k (c.chain s k) ∧
    Gen (R := R) (cl R ({p}ᶜ : Set (slS SA hv I s)) k (c.chain s k))

theorem mem_supp_univ {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (z : singularChain R Y k) :
    z ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R (Set.univ : Set Y) k := by
  unfold ImplicitAtlas.Full.HA.Impl.LocalExcision.supp
  exact (Finsupp.mem_supported R _).2 (fun σ _ => Set.subset_univ _)

theorem push_mem_supp_of {R : Type} [CommRing R] {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (k : ℕ) (z : singularChain R Y k) (A : Set Z)
    (hA : ∀ p, f p ∈ A) : push R k f z ∈ supp R A k :=
  push_supp f (A := Set.univ) (B := A) (fun p _ => hA p) (c := z) (mem_supp_univ z)

/-! ## One step of the walk -/

section Step
variable (SA hv I)

/-- The points of the slice of `u` lying on lower strata. -/
def slB (u : S) : Set (slS SA hv I u) := {p | slev SA hv I u p < u}

theorem isClosed_slB (u : S) : IsClosed (slB SA hv I u) := by
  have e : slB SA hv I u = (fun p : slS SA hv I u => p.1) ⁻¹' bdSet (closedAtlas SA hv u) I := rfl
  rw [e]
  exact (((closedAtlas SA hv u).charts.bd_closed I).preimage continuous_subtype_val).preimage
    continuous_fst

/-- The slice of a smaller stratum inside the lower strata of a larger one. -/
def slInB {t u : S} (htu : t < u) : C(slS SA hv I t, ↥(slB SA hv I u)) :=
  ⟨fun p => ⟨sliceIncl SA hv I htu.le p, lt_of_le_of_lt (slev_le SA hv I t p) htu⟩,
    (sliceIncl SA hv I htu.le).continuous.subtype_mk _⟩

theorem sliceInclTop_injective (t : S) : Function.Injective (sliceInclTop SA hv I t) := by
  intro a b hab
  have h1 := congrArg (fun z => z.1.val) hab
  have h2 := congrArg Prod.snd hab
  exact Prod.ext (Subtype.ext (Subtype.ext h1)) h2

theorem sliceInclTop_isEmbedding (t : S) :
    IsEmbedding (fun p : slS SA hv I t => sliceInclTop SA hv I t p) := by
  have e1 : IsEmbedding (fun y : (closedAtlas SA hv t).Regular I =>
      (⟨y.val.val, y.property⟩ : SA.atlas.Regular I)) := by
    refine IsEmbedding.codRestrict ?_ _ _
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact e1.prodMap IsEmbedding.id

theorem slInB_injective {t u : S} (htu : t < u) : Function.Injective (slInB SA hv I htu) := by
  intro p q h
  have h' := congrArg (fun z : ↥(slB SA hv I u) => sliceInclTop SA hv I u z.1) h
  exact sliceInclTop_injective SA hv I t h'

theorem slInB_isOpenEmbedding {t u : S} (htu : t < u)
    (hd : SA.baseStrata.dim u = SA.baseStrata.dim t + 1) (w : slS SA hv I t)
    (hw : slev SA hv I t w = t) :
    IsOpenEmbedding (fun p : {p : slS SA hv I t | t ≤ slev SA hv I t p} =>
      slInB SA hv I htu p.1) := by
  have htb : ∀ b : ↥(slB SA hv I u), t ≤ slev SA hv I u b.1 → slev SA hv I u b.1 = t := by
    intro b hb
    refine (eq_of_le_of_not_lt hb fun hlt' => ?_).symm
    have d1 := chart_dim_lt SA I w.1.val.val w.1.property hw hlt'
    have d2 := slev_dim_lt SA hv I u b.1 (t := slev SA hv I u b.1) (u := u) rfl b.2
    omega
  have hg1 : IsEmbedding (fun p : {p : slS SA hv I t | t ≤ slev SA hv I t p} =>
      slInB SA hv I htu p.1) := by
    refine IsEmbedding.of_comp (g := fun b : ↥(slB SA hv I u) => sliceInclTop SA hv I u b.1)
      ((slInB SA hv I htu).continuous.comp continuous_subtype_val)
      ((sliceInclTop SA hv I u).continuous.comp continuous_subtype_val) ?_
    exact (sliceInclTop_isEmbedding SA hv I t).comp IsEmbedding.subtypeVal
  refine ⟨hg1, ?_⟩
  have e : Set.range (fun p : {p : slS SA hv I t | t ≤ slev SA hv I t p} =>
      slInB SA hv I htu p.1) = {b : ↥(slB SA hv I u) | t ≤ slev SA hv I u b.1} := by
    ext b
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2
    · intro hb
      have hbt := htb b hb
      have hbt' : SA.chartLevel I b.1.1.val.val ≤ t := le_of_eq hbt
      let p : slS SA hv I t := (⟨⟨b.1.1.val.val, hbt'⟩, b.1.1.property⟩, b.1.2)
      refine ⟨⟨p, show t ≤ SA.chartLevel I b.1.1.val.val from hb⟩, ?_⟩
      apply Subtype.ext
      rfl
  rw [e]
  exact (isOpen_slev_ge SA hv I t u).preimage continuous_subtype_val

/-- The neighbourhood of the walk in the slice of `u`. -/
def slNbhd {N : Set (SliceSpace SA.atlas I)} (hN : IsOpen N) (t u : S) : Opens (slS SA hv I u) :=
  ⟨sliceInclTop SA hv I u ⁻¹' N ∩ {p | t ≤ slev SA hv I u p},
    (hN.preimage (sliceInclTop SA hv I u).continuous).inter (isOpen_slev_ge SA hv I t u)⟩

theorem walk_chart (t u : S) (htu : t < u) (hd : SA.baseStrata.dim u = SA.baseStrata.dim t + 1)
    (m : ℕ) (hm : (m : ℤ) = SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (w : slS SA hv I t) (hw : slev SA hv I t w = t) :
    ∃ χ : PartialHomeomorph (slS SA hv I u) (Half m), (slInB SA hv I htu w).1 ∈ χ.source ∧
      ∀ q ∈ χ.source, q ∈ slB SA hv I u ↔ (χ q).1.1 = 0 := by
  have hwu : slev SA hv I u (sliceIncl SA hv I htu.le w) < u := by
    show slev SA hv I t w < u
    rw [hw]
    exact htu
  obtain ⟨m', hm', χ, hwχ, hχ⟩ := slice_half_chart SA hv I u _ hwu
  have hmm : m' = m := by
    have h2 : (GA.regDim (closedAtlas SA hv u) I : ℤ) =
        SA.baseStrata.dim u + (GA.dimE SA.atlas.lab I : ℤ) := by
      have h3 : 0 ≤ SA.baseStrata.dim u + (GA.dimE SA.atlas.lab I : ℤ) := by
        exact ((closedAtlas SA hv u).regular_dimension I
          (sliceIncl SA hv I htu.le w).1.val (sliceIncl SA hv I htu.le w).1.property).1
      exact Int.toNat_of_nonneg h3
    have h4 : GA.dimE SA.atlas.lab Finset.univ =
        GA.dimE SA.atlas.lab I + GA.dimE SA.atlas.lab (Finset.univ \ I) := by
      unfold GA.dimE
      rw [add_comm]
      exact (Finset.sum_sdiff (Finset.subset_univ I)).symm
    omega
  subst hmm
  exact ⟨χ, hwχ, fun q hq => hχ q hq⟩

end Step

theorem supp_of_add {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y] {k : ℕ}
    {A B : Set Y} (hAB : B ⊆ A) {x s : singularChain R Y k}
    (h : x + s ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R B k)
    (hs : s ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R A k) :
    x ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R A k := by
  have := Submodule.sub_mem _ (supp_mono hAB k h) hs
  rwa [add_sub_cancel_right] at this

theorem walk_h1 {N : Set (SliceSpace SA.atlas I)} (hN : IsOpen N) (c : CycleData SA hv I R N)
    (t u : S) (htu : t < u) (m : ℕ) :
    (((singularFunctor R).obj (TopCat.of (slS SA hv I t))).d m (m-1)).hom (c.chain t m) ∈
      supp R {p : slS SA hv I t | (slInB SA hv I htu p).1 ∉ slNbhd SA hv I hN t u} (m-1) := by
  cases m with
  | zero =>
    have e : ((singularFunctor R).obj (TopCat.of (slS SA hv I t))).d 0 (0-1) = 0 :=
      HomologicalComplex.shape _ _ _ (by simp)
    rw [e]
    exact Submodule.zero_mem _
  | succ k =>
    refine supp_of_add (fun p (hp : p ∈ (sliceInclTop SA hv I t ⁻¹' N)ᶜ)
        (hq : (slInB SA hv I htu p).1 ∈ slNbhd SA hv I hN t u) =>
      hp (show sliceInclTop SA hv I u (slInB SA hv I htu p).1 ∈ N ∧
        t ≤ slev SA hv I u (slInB SA hv I htu p).1 from hq).1)
      (c.rel t k) (Submodule.sum_mem _ fun v _ => ?_)
    split_ifs with h
    · refine Submodule.smul_mem _ _ (push_mem_supp_of (sliceIncl SA hv I h.1) k
        (c.chain v k) _ fun p hp => ?_)
      have hpv : SA.chartLevel I p.1.val.val ≤ v := p.1.val.property
      have htv : t ≤ v := le_trans
        (show sliceInclTop SA hv I u (slInB SA hv I htu (sliceIncl SA hv I h.1 p)).1 ∈ N ∧
          t ≤ slev SA hv I u (slInB SA hv I htu (sliceIncl SA hv I h.1 p)).1 from hp).2 hpv
      have : v = t := le_antisymm h.1 htv
      subst this
      omega
    · exact Submodule.zero_mem _

theorem walk_h2 {N : Set (SliceSpace SA.atlas I)} (hN : IsOpen N) (c : CycleData SA hv I R N)
    (t u : S) (htu : t < u) (hd : SA.baseStrata.dim u = SA.baseStrata.dim t + 1) (m : ℕ)
    (w : slS SA hv I t) (hw : slev SA hv I t w = t) :
    (((singularFunctor R).obj (TopCat.of (slS SA hv I u))).d (m+1) m).hom (c.chain u (m+1)) +
      push R m ((jB (slB SA hv I u)).comp (slInB SA hv I htu)) (c.coeff t u • c.chain t m) ∈
      supp R ((slNbhd SA hv I hN t u : Set (slS SA hv I u)))ᶜ m := by
  have hr := c.rel u m
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), dif_pos ⟨htu.le, hd⟩] at hr
  have hs : ∑ v ∈ Finset.univ.erase t,
        (if h : v ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim v + 1 then
          c.coeff v u • push R m (sliceIncl SA hv I h.1) (c.chain v m) else 0) ∈
      supp R ((slNbhd SA hv I hN t u : Set (slS SA hv I u)))ᶜ m := by
    refine Submodule.sum_mem _ fun v hv' => ?_
    split_ifs with h
    · refine Submodule.smul_mem _ _ (push_mem_supp_of (sliceIncl SA hv I h.1) m
        (c.chain v m) _ fun p hp => ?_)
      have hpv : SA.chartLevel I p.1.val.val ≤ v := p.1.val.property
      have htv : t ≤ v := le_trans
        (show sliceInclTop SA hv I u (sliceIncl SA hv I h.1 p) ∈ N ∧
          t ≤ slev SA hv I u (sliceIncl SA hv I h.1 p) from hp).2 hpv
      have hne : t ≠ v := fun e => (Finset.mem_erase.mp hv').1 e.symm
      have := chart_dim_lt SA I w.1.val.val w.1.property hw (lt_of_le_of_ne htv hne)
      omega
    · exact Submodule.zero_mem _
  have hNN : (slNbhd SA hv I hN t u : Set (slS SA hv I u))ᶜ ⊇ (sliceInclTop SA hv I u ⁻¹' N)ᶜ :=
    Set.compl_subset_compl.mpr Set.inter_subset_left
  have := Submodule.sub_mem _ (supp_mono hNN m hr) hs
  have e : push R m ((jB (slB SA hv I u)).comp (slInB SA hv I htu)) (c.coeff t u • c.chain t m) =
      c.coeff t u • push R m (sliceIncl SA hv I htu.le) (c.chain t m) := by
    rw [map_smul]
    rfl
  rw [e]
  convert this using 1
  abel

theorem walk_step {N : Set (SliceSpace SA.atlas I)} (hN : IsOpen N) (c : CycleData SA hv I R N)
    (t u : S) (htu : t < u) (hd : SA.baseStrata.dim u = SA.baseStrata.dim t + 1)
    (m : ℕ) (hm : (m : ℤ) = SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (w : slS SA hv I t) (hw : slev SA hv I t w = t) (hwN : sliceInclTop SA hv I t w ∈ N)
    (hg : GenAt c t m w) :
    ∃ y : slS SA hv I u, slev SA hv I u y = u ∧ sliceInclTop SA hv I u y ∈ N ∧
      GenAt c u (m+1) y := by
  obtain ⟨χ, hwχ, hχ⟩ := walk_chart SA hv I t u htu hd m hm w hw
  have hwt : w ∈ {p : slS SA hv I t | t ≤ slev SA hv I t p} := le_of_eq hw.symm
  have hwN' : (slInB SA hv I htu w).1 ∈ slNbhd SA hv I hN t u := ⟨hwN, hwt⟩
  obtain ⟨y, hyN, hyB, hyrel, hygen⟩ := boundary_step (R := R) (slB SA hv I u)
    (isClosed_slB SA hv I u) m χ hχ (slInB SA hv I htu) (slInB_injective SA hv I htu)
    {p : slS SA hv I t | t ≤ slev SA hv I t p} (isOpen_slev_ge SA hv I t t)
    (slInB_isOpenEmbedding SA hv I htu hd w hw) w hwt hwχ (slNbhd SA hv I hN t u) hwN'
    (c.chain t m) (c.chain u (m+1)) (c.coeff t u) (c.coeff_unit t u htu.le hd)
    (walk_h1 hN c t u htu m) (walk_h2 hN c t u htu hd m w hw) hg.1 hg.2
  refine ⟨y, le_antisymm (slev_le SA hv I u y) ?_, hyN.1, hyrel, hygen⟩
  have hy' : ¬ slev SA hv I u y < u := hyB
  exact le_of_eq (eq_of_le_of_not_lt (slev_le SA hv I u y) hy').symm

/-- Walking up to a top stratum of an upward closable family `T` of strata of top dimension `D`. -/
theorem walk {N : Set (SliceSpace SA.atlas I)} (hN : IsOpen N) (c : CycleData SA hv I R N)
    (T : S → Prop) (D : ℤ)
    (habove : ∀ (s : S) (w : slS SA hv I s), slev SA hv I s w = s → T s →
      SA.baseStrata.dim s < D → ∃ t : S, T t ∧ s < t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1)
    (n : ℕ) : ∀ (t : S) (m : ℕ) (w : slS SA hv I t), slev SA hv I t w = t → T t →
    sliceInclTop SA hv I t w ∈ N →
    (m : ℤ) = SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) →
    D = SA.baseStrata.dim t + n → GenAt c t m w →
    ∃ (u : S) (y : slS SA hv I u), slev SA hv I u y = u ∧ T u ∧ sliceInclTop SA hv I u y ∈ N ∧
      SA.baseStrata.dim u = D ∧ GenAt c u (m+n) y := by
  induction n with
  | zero =>
    intro t m w hw hT hwN hm hd hg
    exact ⟨t, w, hw, hT, hwN, by simpa using hd.symm, by simpa using hg⟩
  | succ n ih =>
    intro t m w hw hT hwN hm hd hg
    have hlt : SA.baseStrata.dim t < D := by omega
    obtain ⟨u, hTu, htu, hdu⟩ := habove t w hw hT hlt
    obtain ⟨y, hy, hyN, hgy⟩ := walk_step hN c t u htu hdu m hm w hw hwN hg
    obtain ⟨u', y', hy', hTu', hyN', hdu', hgy'⟩ := ih u (m+1) y hy hTu hyN (by push_cast; omega)
      (by push_cast at hd ⊢; omega) hgy
    refine ⟨u', y', hy', hTu', hyN', hdu', ?_⟩
    rwa [show m + (n+1) = m + 1 + n by omega]

/-- Inside the boundary strata there is a stratum of one dimension more above every stratum which
is not of top boundary dimension. -/
theorem chart_above_bd (J : Finset ι) (p : SA.atlas.charts.space J)
    (hp : p ∈ SA.atlas.charts.reg J) {s : S} (hs : SA.chartLevel J p = s)
    (hsB : s ∈ SA.baseStrata.boundary) (hd' : SA.baseStrata.dim s < d - 1) :
    ∃ t : S, t ∈ SA.baseStrata.boundary ∧ s < t ∧
      SA.baseStrata.dim t = SA.baseStrata.dim s + 1 := by
  have key : ∀ (M : Type) [TopologicalSpace M] (τ : Stratification M S) (q : M) (n : ℤ),
      τ.boundary = SA.baseStrata.boundary →
      (∀ s, τ.dim s = SA.baseStrata.dim s + (GA.dimE SA.atlas.lab J : ℤ)) →
      n = d + (GA.dimE SA.atlas.lab J : ℤ) → IsCellLike τ n → τ.level q = s →
      ∃ t : S, t ∈ SA.baseStrata.boundary ∧ s < t ∧
        SA.baseStrata.dim t = SA.baseStrata.dim s + 1 := by
    intro M _ τ q n hb hd hn hτ hq
    have hsB' : s ∈ τ.boundary := by rw [hb]; exact hsB
    have hq1 : q ∈ boundarySet τ := show τ.level q ∈ τ.boundary by rw [hq]; exact hsB'
    let σ := τ.restrictBoundary
    have hσ : IsCellLike σ (n - 1) := cellLike_restrictBoundary τ n hτ
    let q2 : boundarySet τ := ⟨q, hq1⟩
    let s' : τ.boundary := ⟨s, hsB'⟩
    have hq2 : σ.level q2 = s' := Subtype.ext hq
    have hn2 : n - 1 = σ.dim s' + ((d - 1 - SA.baseStrata.dim s - 1).toNat : ℕ) + 1 := by
      show n - 1 = τ.dim s + _ + 1
      rw [hd, hn]
      omega
    obtain ⟨t', ht', hd2⟩ := exists_above _ _ _ σ (n - 1) hσ s' q2 hq2 hn2
    refine ⟨t'.val, hb ▸ t'.property, ht', ?_⟩
    have e : τ.dim t'.val = τ.dim s + 1 := hd2
    rw [hd, hd] at e
    omega
  have hf : GA.Foot SA.atlas.transitions J J p p := (SA.atlas.compatible.1 J p p).2 rfl
  rcases SA.stratified_lifts J J (Finset.Subset.refl J) p p hf hp with
    ⟨m, hm, e, hpe, -, τ, hτb, hτd, hτ, hu⟩ | ⟨m, hm, e, hpe, -, -, τ, hτb, hτd, hτ, hu⟩
  · exact key _ τ (e p).1 _ hτb hτd hm hτ ((hu p hpe).symm.trans hs)
  · exact key _ τ (e p).1 _ hτb hτd hm hτ ((hu p hpe).symm.trans hs)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end

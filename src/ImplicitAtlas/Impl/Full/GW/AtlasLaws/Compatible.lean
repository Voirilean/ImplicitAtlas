import ImplicitAtlas.Impl.Full.GW.AtlasLaws.Transport

/-!
# The compatibility axioms of the Gromov–Witten implicit atlas

Pardon, *Implicit atlases and virtual fundamental cycles* (arXiv:1309.2370v6), §2.1
Definition 2.1.2 and Theorem 9.2.10: the footprint maps `ψ_{IJ}` forget the thickenings in
`J ∖ I`, and they satisfy the compatibility conditions of an implicit atlas.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasLaws

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}
  {hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)}
  {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}
  {h : ChartLaws data β hs τ} {hst : ForgetStableStatement data β}
  {hb : ForgetBijection hst} {hf : FootLaws data β hs h hst hb}

omit [DecidableEq Idx] in
theorem foot_iff (I K : Finset Idx) (y : ChartSpace data β hs K) (x : ChartSpace data β hs I) :
    GA.Foot (gwFootprints data β hs h hst hb hf) I K y x ↔
      ∃ (hIK : I ⊆ K) (hz : chartPt data β hs K y ∈ zeroLocus data β I K),
        forget (hst I K hIK) (chartPt data β hs K y) hz = chartPt data β hs I x := by
  constructor
  · rintro ⟨hIK, z, he⟩
    have hz := (mem_extraZero_gw data β hs h I K y).1 z
    refine ⟨hIK, hz, ?_⟩
    rw [← he]
    exact ((chartPt data β hs I).apply_symm_apply _).symm
  · rintro ⟨hIK, hz, he⟩
    refine ⟨hIK, (mem_extraZero_gw data β hs h I K y).2 hz, ?_⟩
    apply (chartPt data β hs I).injective
    exact ((chartPt data β hs I).apply_symm_apply _).trans he

omit [DecidableEq Idx] in
/-- Forgetting nothing is the identity. -/
theorem forget_self (I : Finset Idx) (hI : I ⊆ I) (x : GWSpace data β I)
    (hx : x ∈ zeroLocus data β I I) : forget (hst I I hI) x hx = x := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  have hz : ∀ k : ↥I, k.1 ∉ I → a.1.param k = 0 := fun k hk => (hk k.2).elim
  refine (forget_mk (hst I I hI) a hz hx).trans ?_
  exact Quotient.sound (s := thickenedSetoid J β (FinFam data I)) ⟨{
    hom := MarkedCurve.Iso.refl _
    u_eq := fun _ => rfl
    φ_eq := fun _ _ => rfl
    param_eq := fun _ => rfl }⟩

omit [DecidableEq Idx] in
/-- Forgetting in two steps is forgetting at once. -/
theorem forget_forget (I K L : Finset Idx) (hIK : I ⊆ K) (hKL : K ⊆ L) (z : GWSpace data β L)
    (hz : z ∈ zeroLocus data β K L)
    (hy : forget (hst K L hKL) z hz ∈ zeroLocus data β I K)
    (hx : z ∈ zeroLocus data β I L) :
    forget (hst I K hIK) (forget (hst K L hKL) z hz) hy =
      forget (hst I L (hIK.trans hKL)) z hx := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z
  have hzK : ∀ k : ↥L, k.1 ∉ K → a.1.param k = 0 := fun k hk => hz k hk
  have hzI : ∀ k : ↥L, k.1 ∉ I → a.1.param k = 0 := fun k hk => hx k hk
  have e1 : forget (hst K L hKL) (Quotient.mk _ a) hz =
      StableThickened.classOf ⟨a.1.restrict hKL hzK, hst K L hKL a.1 hzK a.2⟩ :=
    forget_mk (hst K L hKL) a hzK hz
  have hyK : ∀ k : ↥K, k.1 ∉ I → (a.1.restrict hKL hzK).param k = 0 :=
    fun k hk => hzI ⟨k.1, hKL k.2⟩ hk
  have hy' := e1 ▸ hy
  refine (forget_congr data β (hst I K hIK) e1 hy hy').trans ?_
  refine (forget_mk (hst I K hIK) ⟨a.1.restrict hKL hzK, hst K L hKL a.1 hzK a.2⟩ hyK hy').trans ?_
  refine Eq.trans ?_ (forget_mk (hst I L (hIK.trans hKL)) a hzI hx).symm
  exact Quotient.sound (s := thickenedSetoid J β (FinFam data I)) ⟨{
    hom := MarkedCurve.Iso.refl _
    u_eq := fun _ => rfl
    φ_eq := fun _ _ => rfl
    param_eq := fun _ => rfl }⟩

theorem compatible : GA.Compatible (gwFootprints data β hs h hst hb hf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    rw [foot_iff]
    constructor
    · rintro ⟨hI, hz, he⟩
      rw [forget_self] at he
      exact (chartPt data β hs I).injective he.symm
    · rintro rfl
      exact ⟨Finset.Subset.refl I, fun k hk => (hk k.2).elim, forget_self _ _ _ _⟩
  · intro I K L hIK hKL z x
    simp only [foot_iff]
    constructor
    · rintro ⟨_, hz, he⟩
      have hzK : chartPt data β hs L z ∈ zeroLocus data β K L :=
        fun k hk => hz k (fun h' => hk (hIK h'))
      refine ⟨(chartPt data β hs K).symm (forget (hst K L hKL) (chartPt data β hs L z) hzK),
        ⟨hKL, hzK, ((chartPt data β hs K).apply_symm_apply _).symm⟩, hIK, ?_⟩
      have hy : forget (hst K L hKL) (chartPt data β hs L z) hzK ∈ zeroLocus data β I K := by
        intro k hk
        rw [sParam_forget]
        exact hz ⟨k.1, hKL k.2⟩ hk
      have e2 := (chartPt data β hs K).apply_symm_apply
        (forget (hst K L hKL) (chartPt data β hs L z) hzK)
      have hy' : chartPt data β hs K ((chartPt data β hs K).symm
          (forget (hst K L hKL) (chartPt data β hs L z) hzK)) ∈ zeroLocus data β I K := by
        rw [e2]
        exact hy
      refine ⟨hy', (forget_congr data β (hst I K hIK) e2 hy' hy).trans ?_⟩
      exact (forget_forget I K L hIK hKL _ hzK hy hz).trans he
    · rintro ⟨y, ⟨_, hz1, h1⟩, _, hz2, h2⟩
      have hz : chartPt data β hs L z ∈ zeroLocus data β I L := by
        intro k hk
        by_cases hkK : k.1 ∈ K
        · have := hz2 ⟨k.1, hkK⟩ hk
          rw [← h1, sParam_forget] at this
          exact this
        · exact hz1 k hkK
      refine ⟨hIK.trans hKL, hz, ?_⟩
      have hy := h1.symm ▸ hz2
      have h2' := (forget_congr data β (hst I K hIK) h1 hy hz2).trans h2
      exact (forget_forget I K L hIK hKL _ hz1 hy hz).symm.trans h2'
  · intro I K hIK y x hF a
    obtain ⟨_, hz, he⟩ := (foot_iff _ _ _ _).1 hF
    change (data a.val).obstruction.coords (sParam (α := FinFam data I) a (chartPt data β hs I x))
      = (data a.val).obstruction.coords
        (sParam (α := FinFam data K) ⟨a.val, hIK a.property⟩ (chartPt data β hs K y))
    rw [← he, sParam_forget]
    rfl
  · intro I
    refine Set.eq_univ_of_forall fun x => ?_
    change chartPt data β hs I x ∈ footprint data β I I
    obtain ⟨a, ha⟩ := Quotient.exists_rep (chartPt data β hs I x)
    exact ⟨a, ha, fun k hk hk' => (hk' hk).elim⟩
  · intro I K L _ _
    ext x
    change (chartPt data β hs I x ∈ footprint data β I K ∧
        chartPt data β hs I x ∈ footprint data β I L) ↔
      chartPt data β hs I x ∈ footprint data β I (K ∪ L)
    constructor
    · rintro ⟨⟨a1, h1, p1⟩, ⟨a2, h2, p2⟩⟩
      obtain ⟨iso⟩ : Nonempty (ThickenedMap.Iso a1.1 a2.1) := Quotient.exact (h1.trans h2.symm)
      refine ⟨a1, h1, fun k hk hkI => ?_⟩
      rcases Finset.mem_union.1 hk with hkK | hkL
      · exact p1 k hkK hkI
      · exact identification_of_iso (data k) iso.hom a1.1.u a2.1.u iso.u_eq (p2 k hkL hkI)
    · rintro ⟨a, ha, p⟩
      exact ⟨⟨a, ha, fun k hk => p k (Finset.mem_union_left _ hk)⟩,
        ⟨a, ha, fun k hk => p k (Finset.mem_union_right _ hk)⟩⟩
  · intro I K L hKL y x hF
    obtain ⟨hIK, hz, he⟩ := (foot_iff _ _ _ _).1 hF
    change chartPt data β hs I x ∈ footprint data β I L ↔
      chartPt data β hs K y ∈ footprint data β K L
    obtain ⟨b, hb'⟩ := Quotient.exists_rep (chartPt data β hs K y)
    have hbz : ∀ k : ↥K, k.1 ∉ I → b.1.param k = 0 := by
      intro k hk
      have := hz k hk
      rw [← hb'] at this
      exact this
    have hbmem := hb'.symm ▸ hz
    have hx : chartPt data β hs I x =
        StableThickened.classOf ⟨b.1.restrict hIK hbz, hst I K hIK b.1 hbz b.2⟩ := by
      rw [← he]
      exact (forget_congr data β (hst I K hIK) hb'.symm hz hbmem).trans
        (forget_mk (hst I K hIK) b hbz hbmem)
    constructor
    · rintro ⟨a, ha, p⟩
      obtain ⟨iso⟩ : Nonempty (ThickenedMap.Iso a.1 (b.1.restrict hIK hbz)) :=
        Quotient.exact (ha.trans hx)
      refine ⟨b, hb', fun k hk hkK => ?_⟩
      exact identification_of_iso (data k) iso.symm.hom b.1.u a.1.u iso.symm.u_eq
        (p k hk (fun h' => hkK (hIK h')))
    · rintro ⟨c, hc, p⟩
      obtain ⟨iso⟩ : Nonempty (ThickenedMap.Iso c.1 b.1) := Quotient.exact (hc.trans hb'.symm)
      refine ⟨⟨b.1.restrict hIK hbz, hst I K hIK b.1 hbz b.2⟩, hx.symm, fun k hk hkI => ?_⟩
      by_cases hkK : k ∈ K
      · exact ⟨b.1.incident ⟨k, hkK⟩, b.1.φ ⟨k, hkK⟩, b.1.identifies ⟨k, hkK⟩⟩
      · exact identification_of_iso (data k) iso.symm.hom b.1.u c.1.u iso.symm.u_eq
          (p k hk hkK)
  · intro I K y x _
    exact ⟨fun hh => (Set.not_mem_empty _ hh).elim, fun hh => (Set.not_mem_empty _ hh).elim⟩

end ImplicitAtlas.Impl.Full.GW.AtlasLaws

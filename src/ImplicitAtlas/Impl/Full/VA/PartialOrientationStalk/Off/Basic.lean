import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Glue

/-! Pardon, Lemma 4.3.1: the weighted transfer from `(I, J)` to `(I, I)` is an isomorphism on `H⁰`
at the points of `V_I ∩ V_J`, and `H⁰` of the partial complex vanishes elsewhere and on the
boundary. -/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.PureGluingProof ImplicitAtlas.Impl.Full.VA.PartialPurity
open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ## Homology classes of relative cycles -/

section Classes

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The class of a relative cycle. -/
def cls (A : Set Y) (n : ℕ) (z : singularChain R Y n) (hz : Cyc R A n z) :
    (singularPair R A).homology n :=
  (singularPair R A).homologyπ n (Classical.choose (exists_class R A n z hz))

theorem cls_eq (A : Set Y) (n : ℕ) (z : singularChain R Y n) (hz : Cyc R A n z)
    (c : (singularPair R A).cycles n)
    (hc : (singularPair R A).iCycles n c = (singularPairProj R A).f n z) :
    cls A n z hz = (singularPair R A).homologyπ n c := by
  unfold cls
  congr 1
  exact (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((singularPair R A).iCycles n))
    ((Classical.choose_spec (exists_class R A n z hz)).trans hc.symm)

theorem cls_surj (A : Set Y) (n : ℕ) (x : (singularPair R A).homology n) :
    ∃ z, ∃ hz : Cyc R A n z, cls A n z hz = x := by
  obtain ⟨z, c, hz, hc, rfl⟩ := exists_rep A n x
  exact ⟨z, hz, cls_eq A n z hz c hc⟩

theorem Hm_cls (A : Set Y) (B : Set Z) (f : C(Y, Z)) (hf : MapsTo f A B) (n : ℕ)
    (z : singularChain R Y n) (hz : Cyc R A n z) :
    Hm R A B f hf n (cls A n z hz) = cls B n (push R n f z) (cyc_push f hf hz) := by
  obtain ⟨c, hc⟩ := exists_class R A n z hz
  rw [cls_eq A n z hz c hc]
  have e1 : Hm R A B f hf n ((singularPair R A).homologyπ n c) =
      (singularPair R B).homologyπ n
        (HomologicalComplex.cyclesMap (pairMap R A B f hf) n c) :=
    congrArg (fun g : (singularPair R A).cycles n ⟶ (singularPair R B).homology n => g c)
      (HomologicalComplex.homologyπ_naturality (pairMap R A B f hf) n)
  rw [e1]
  refine (cls_eq B n _ _ _ ?_).symm
  have h := congrArg (fun g : (singularPair R A).cycles n ⟶ (singularPair R B).X n => g c)
    (HomologicalComplex.cyclesMap_i (pairMap R A B f hf) n)
  refine h.trans ?_
  change (pairMap R A B f hf).f n ((singularPair R A).iCycles n c) = _
  rw [hc, pairMap_proj_apply]

theorem cls_eq_iff (A : Set Y) (n : ℕ) (z z' : singularChain R Y n) (hz : Cyc R A n z)
    (hz' : Cyc R A n z') :
    cls A n z hz = cls A n z' hz' ↔
      ∃ w : singularChain R Y (n+1), z - z' - bd R n w ∈ supp R A n := by
  obtain ⟨c, hc⟩ := exists_class R A n z hz
  obtain ⟨c', hc'⟩ := exists_class R A n z' hz'
  have e : (singularPair R A).iCycles n (c - c') = (singularPairProj R A).f n (z - z') := by
    rw [map_sub, map_sub, hc, hc']
  rw [cls_eq A n z hz c hc, cls_eq A n z' hz' c' hc', ← sub_eq_zero, ← map_sub,
    homologyπ_eq_zero, e]
  constructor
  · exact fun h => bd_of_proj A n _ h
  · rintro ⟨w, hw⟩
    exact ⟨_, (proj_bd_eq A n (z - z') 0 w (by rwa [sub_zero])).trans
      (by rw [map_zero, sub_zero])⟩

theorem cls_zero_iff (A : Set Y) (n : ℕ) (z : singularChain R Y n) (hz : Cyc R A n z) :
    cls A n z hz = 0 ↔ ∃ w : singularChain R Y (n+1), z - bd R n w ∈ supp R A n := by
  obtain ⟨c, hc⟩ := exists_class R A n z hz
  rw [cls_eq A n z hz c hc, homologyπ_eq_zero, hc]
  constructor
  · exact fun h => bd_of_proj A n _ h
  · rintro ⟨w, hw⟩
    exact ⟨_, (proj_bd_eq A n z 0 w (by rwa [sub_zero])).trans (by rw [map_zero, sub_zero])⟩

/-- Exactness of the regraded complex gives bounding chains. -/
theorem chain_of_ex (A : Set Y) (m : ℤ)
    (h : ∀ q, Ex ((regradeFunctor R m).obj (singularPair R A)) q) (n : ℕ)
    (z : singularChain R Y n) (hz : Cyc R A n z) :
    ∃ w : singularChain R Y (n+1), z - bd R n w ∈ supp R A n := by
  obtain ⟨K, hK⟩ : ∃ K, K = singularPair R A := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ((regradeFunctor R m).obj (singularPair R A)).X (m - (n : ℤ)),
      (rIso m (singularPair R A) n (m - (n : ℤ)) rfl).hom c = (singularPairProj R A).f n z :=
    ⟨(rIso m (singularPair R A) n (m - (n : ℤ)) rfl).inv ((singularPairProj R A).f n z),
      iso_hom_inv _ _⟩
  have hdc : ((regradeFunctor R m).obj (singularPair R A)).d (m - (n : ℤ)) (m - (n : ℤ) + 1)
      c = 0 := by
    cases n with
    | zero =>
      have := regrade_subsingleton (R := R) m (singularPair R A) (m - ((0 : ℕ) : ℤ) + 1) (by
        rintro ⟨k, hk⟩
        push_cast at hk
        omega)
      exact Subsingleton.elim _ _
    | succ k =>
      have hj : m - (k : ℤ) = m - ((k + 1 : ℕ) : ℤ) + 1 := by
        push_cast
        ring
      refine rIso_hom_injective m k _ hj ?_
      rw [rIso_d m (singularPair R A) k (m - ((k + 1 : ℕ) : ℤ))
        (m - ((k + 1 : ℕ) : ℤ) + 1) rfl hj, map_zero, hc]
      have key : ∀ j, j = k →
          (singularPair R A).d (k+1) j ((singularPairProj R A).f (k+1) z) = 0 →
          (singularPair R A).d (k+1) k ((singularPairProj R A).f (k+1) z) = 0 := by
        rintro j rfl h
        exact h
      exact key _ (ChainComplex.next_nat_succ k) hz
  obtain ⟨y, hy⟩ := ex_get (h (m - (n : ℤ))) (m - (n : ℤ) - 1) (m - (n : ℤ) + 1) (by ring) rfl
    c hdc
  have e1 : m - ((n + 1 : ℕ) : ℤ) = m - (n : ℤ) - 1 := by
    push_cast
    ring
  refine bd_of_proj A n z ⟨(rIso m (singularPair R A) (n+1) (m - (n : ℤ) - 1) e1).hom y, ?_⟩
  rw [← rIso_d m (singularPair R A) n (m - (n : ℤ) - 1) (m - (n : ℤ)) e1 rfl, hy, hc]

end Classes

/-- A degreewise scalar multiple of a chain map acts by the same multiple on homology. -/
theorem homologyMap_of_smul {ι' : Type} {c : ComplexShape ι'}
    {K L : HomologicalComplex (ModuleCat.{0} R) c} (φ ψ : K ⟶ L) (r : R)
    (h : ∀ i (x : K.X i), ψ.f i x = r • φ.f i x) (i : ι') (v : K.homology i) :
    HomologicalComplex.homologyMap ψ i v = r • HomologicalComplex.homologyMap φ i v := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (K.homologyπ i)) v
  have nat (χ : K ⟶ L) : HomologicalComplex.homologyMap χ i (K.homologyπ i z) =
      L.homologyπ i (HomologicalComplex.cyclesMap χ i z) :=
    congrArg (fun g : K.cycles i ⟶ L.homology i => g z)
      (HomologicalComplex.homologyπ_naturality χ i)
  have iN (χ : K ⟶ L) : L.iCycles i (HomologicalComplex.cyclesMap χ i z) =
      χ.f i (K.iCycles i z) :=
    congrArg (fun g : K.cycles i ⟶ L.X i => g z) (HomologicalComplex.cyclesMap_i χ i)
  rw [nat, nat, ← map_smul]
  congr 1
  refine (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (L.iCycles i)) ?_
  rw [map_smul, iN, iN, h]

/-! ## The slice -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

theorem isClosed_zset (K : Finset ι) (x : X) : IsClosed (zset A I K x) :=
  (isClosed_supp_point A I K x).preimage continuous_subtype_val

theorem tau_eps (g h : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    tauS A I J g (epsS A I J J h w) = epsS A I J J h (tauS A I J g w) := rfl

/-- The local homology of the slice over a point of `V_I ∩ V_J`. -/
theorem slice_core (hU : GA.UnitsAt A.lab R) (hIJ : I ⊆ J) (x : X) (hxI : x ∈ A.regularImage I)
    (hxJ : x ∈ A.regularImage J) (hb : x ∉ A.boundary) (n : ℕ)
    (hn : (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ))
    (hpi : MapsTo (piS A I J hIJ) (zset A I J x)ᶜ (zset A I I x)ᶜ)
    (htau : ∀ g, MapsTo (tauS A I J g) (zset A I J x)ᶜ (zset A I J x)ᶜ)
    (heps : ∀ g, MapsTo (epsS A I J J g) (zset A I J x)ᶜ (zset A I J x)ᶜ) :
    Function.Surjective (Hm R (zset A I J x)ᶜ (zset A I I x)ᶜ (piS A I J hIJ) hpi n) ∧
    (∀ g, Acts R (zset A I J x)ᶜ (epsS A I J J g) (heps g) n (obsC R A.lab (J \ I) g)) ∧
    (∀ u : (singularPair R (zset A I J x)ᶜ).homology n,
      (∀ g, Hm R (zset A I J x)ᶜ (zset A I J x)ᶜ (tauS A I J g) (htau g) n u = u) →
      Hm R (zset A I J x)ᶜ (zset A I I x)ᶜ (piS A I J hIJ) hpi n u = 0 → u = 0) := by
  obtain ⟨W, hWo, lam, hzW, hpl, heq, hact⟩ := exists_sheet (R := R) A I J hIJ x hxI hxJ hb
  obtain ⟨O, hOdef⟩ : ∃ O : Set (Slice A I I), O = {w | slicePoint A I I w ∈ W} := ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hOdef]
    exact hWo.preimage (continuous_slicePoint A I I)
  have memO : ∀ w : Slice A I I, w ∈ O ↔ slicePoint A I I w ∈ W := fun w => by
    rw [hOdef]
    rfl
  have hZO : zset A I I x ⊆ O := fun w hw => (memO w).2 (hzW w hw)
  -- the sheet over `O`
  let inO : C(O, {w : Slice A I I | slicePoint A I I w ∈ W}) :=
    ⟨fun w => ⟨w.val, (memO _).1 w.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hO_eps : ∀ (g : GA.Gamma A.lab (J \ I)) (w : O), epsS A I J I g w.val ∈ O :=
    fun g w => (memO _).2 ((memO w.val).1 w.property)
  have htop : ∀ (g : GA.Gamma A.lab (J \ I)) (w : O),
      piS A I J hIJ (tauS A I J g (lam (inO w))) = w.val := fun g w => by
    rw [piS_tau, hpl]
    rfl
  obtain ⟨Y, hYdef⟩ : ∃ Y : Set (Slice A I J), Y = piS A I J hIJ ⁻¹' O := ⟨_, rfl⟩
  have hYo : IsOpen Y := by
    rw [hYdef]
    exact hOo.preimage (piS A I J hIJ).continuous
  have memY : ∀ v : Slice A I J, v ∈ Y ↔ piS A I J hIJ v ∈ O := fun v => by
    rw [hYdef]
    rfl
  have hZY : zset A I J x ⊆ Y := fun w hw =>
    (memY w).2 (hZO ((piS_mem_zset A I J hIJ x w).2 hw))
  have hY : ∀ v : Y, piS A I J hIJ v.val ∈ O := fun v => (memY _).1 v.property
  have hmkY : ∀ (g : GA.Gamma A.lab (J \ I)) (w : O), tauS A I J g (lam (inO w)) ∈ Y := by
    intro g w
    refine (memY _).2 ?_
    rw [htop]
    exact w.property
  let jm : GA.Gamma A.lab (J \ I) → C(O, Y) := fun g =>
    ⟨fun w => ⟨_, hmkY g w⟩,
      ((tauS A I J g).continuous.comp (lam.continuous.comp inO.continuous)).subtype_mk _⟩
  let piY : C(Y, O) := ⟨fun v => ⟨piS A I J hIJ v.val, hY v⟩,
    ((piS A I J hIJ).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hpj : ∀ g w, piY (jm g w) = w := fun g w => Subtype.ext (htop g w)
  have hrange : ∀ g (v : Y), v ∈ range (jm g) ↔ jm g (piY v) = v := by
    intro g v
    constructor
    · rintro ⟨w, rfl⟩
      rw [hpj]
    · exact fun h => ⟨_, h⟩
  have hcov : ∀ v : Y, ∃ g, v ∈ range (jm g) := by
    intro v
    have h1 : piS A I J hIJ (lam (inO (piY v))) = piS A I J hIJ v.val := by
      rw [hpl]
      rfl
    obtain ⟨g, hg⟩ := piS_fibre A I J hIJ _ _ h1
    exact ⟨g, piY v, Subtype.ext hg⟩
  have hdisj : ∀ (s t : GA.Gamma A.lab (J \ I)) (v : Y),
      v ∈ range (jm s) → v ∈ range (jm t) → s = t := by
    rintro s t v ⟨w, rfl⟩ ⟨w', h⟩
    have hw : w' = w := by
      have := congrArg piY h
      rwa [hpj, hpj] at this
    subst hw
    exact (tauS_free A I J hIJ s t _ (congrArg Subtype.val h).symm)
  have hT2 : T2Space Y := by
    haveI := A.charts.hausdorff J
    infer_instance
  let P : Pieces Y (GA.Gamma A.lab (J \ I)) (fun _ => O) :=
    { j := jm
      q := fun g => ⟨fun v => piY v.val, piY.continuous.comp continuous_subtype_val⟩
      jq := fun g v => (hrange g v.val).1 v.property
      qj := fun g w => hpj g w
      closed := fun g => by
        have e : range (jm g) = {v : Y | jm g (piY v) = v} := Set.ext fun v => hrange g v
        rw [e]
        exact isClosed_eq ((jm g).continuous.comp piY.continuous) continuous_id
      disj := hdisj
      cover := hcov }
  -- excisions
  have hincO : MapsTo (incl O) (Subtype.val ⁻¹' (zset A I I x)ᶜ : Set O) (zset A I I x)ᶜ :=
    fun _ h => h
  have hincY : MapsTo (incl Y) (Subtype.val ⁻¹' (zset A I J x)ᶜ : Set Y) (zset A I J x)ᶜ :=
    fun _ h => h
  have hbO : Function.Bijective (Hm R (Subtype.val ⁻¹' (zset A I I x)ᶜ : Set O)
      (zset A I I x)ᶜ (incl O) hincO n) :=
    closedExcision R O (zset A I I x) hOo (isClosed_zset A I I x) hZO n hincO
  have hbY : Function.Bijective (Hm R (Subtype.val ⁻¹' (zset A I J x)ᶜ : Set Y)
      (zset A I J x)ᶜ (incl Y) hincY n) :=
    closedExcision R Y (zset A I J x) hYo (isClosed_zset A I J x) hZY n hincY
  have hmemj : ∀ g (w : O), (jm g w).val ∈ zset A I J x ↔ w.val ∈ zset A I I x := by
    intro g w
    show tauS A I J g (lam (inO w)) ∈ zset A I J x ↔ _
    rw [tau_mem_zset, ← piS_mem_zset A I J hIJ, hpl]
    exact Iff.rfl
  have hjA : ∀ g, MapsTo (jm g) (Subtype.val ⁻¹' (zset A I I x)ᶜ)
      (Subtype.val ⁻¹' (zset A I J x)ᶜ) := fun g w hw h => hw ((hmemj g w).1 h)
  have hpiY : MapsTo piY (Subtype.val ⁻¹' (zset A I J x)ᶜ) (Subtype.val ⁻¹' (zset A I I x)ᶜ) :=
    fun v hv h => hv ((piS_mem_zset A I J hIJ x v.val).1 h)
  let lm : C(O, Y) := jm 1
  refine ⟨?_, ?_, ?_⟩
  · intro z
    obtain ⟨z0, rfl⟩ := hbO.2 z
    refine ⟨Hm R _ _ (incl Y) hincY n (Hm R _ _ lm (hjA 1) n z0), ?_⟩
    rw [Hm_comp, Hm_comp]
    exact Hm_congr _ _ _ _ _ _ (fun w => htop 1 w) n z0
  · intro g
    have htm : ∀ w : {w : Slice A I I | slicePoint A I I w ∈ W},
        w.val ∈ O := fun w => (memO _).2 w.property
    let eO : C(O, O) := ⟨fun w => ⟨epsS A I J I g w.val, hO_eps g w⟩,
      ((epsS A I J I g).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have heO : MapsTo eO (Subtype.val ⁻¹' (zset A I I x)ᶜ) (Subtype.val ⁻¹' (zset A I I x)ᶜ) :=
      fun w hw h => hw ((eps_mem_zset A I J I x g w.val).1 h)
    have hAO : Acts R (Subtype.val ⁻¹' (zset A I I x)ᶜ : Set O) eO heO n
        (obsC R A.lab (J \ I) g) := by
      let e : {w : Slice A I I | slicePoint A I I w ∈ W} ≃ₜ O :=
        { toFun := fun w => ⟨w.val, htm w⟩
          invFun := inO
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val.subtype_mk _
          continuous_invFun := inO.continuous }
      exact acts_homeo _ _ _ eO e (mapsTo_epsOn A I J I g W x) heO (fun _ => Iff.rfl)
        (fun _ => rfl) n _ (hact g n hn)
    have hvY : ∀ v : Y, epsS A I J J g v.val ∈ Y := by
      intro v
      refine (memY _).2 ?_
      rw [piS_eps]
      exact hO_eps g ⟨_, hY v⟩
    let eY : C(Y, Y) := ⟨fun v => ⟨_, hvY v⟩,
      ((epsS A I J J g).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have heY : MapsTo eY (Subtype.val ⁻¹' (zset A I J x)ᶜ) (Subtype.val ⁻¹' (zset A I J x)ᶜ) :=
      fun v hv h => hv ((eps_mem_zset A I J J x g v.val).1 h)
    have hAY : Acts R (Subtype.val ⁻¹' (zset A I J x)ᶜ : Set Y) eY heY n
        (obsC R A.lab (J \ I) g) := by
      refine P.acts _ eY heY (fun _ => eO) (fun h w hw c => hw ?_) (fun h w => ?_) n _
        (fun h => ?_)
      · exact (hmemj h w).2 ((eps_mem_zset A I J I x g w.val).1 ((hmemj h (eO w)).1 c))
      · refine Subtype.ext ?_
        show tauS A I J h (lam (inO (eO w))) = epsS A I J J g (tauS A I J h (lam (inO w)))
        rw [← tau_eps]
        congr 1
        exact heq g (inO w)
      · have hset : P.j h ⁻¹' (Subtype.val ⁻¹' (zset A I J x)ᶜ) =
            Subtype.val ⁻¹' (zset A I I x)ᶜ := by
          ext w
          exact not_congr (hmemj h w)
        refine acts_congr_set hset (hB := heO) hAO
    exact acts_push _ _ eY (epsS A I J J g) (incl Y) heY (heps g) hincY (fun _ => rfl) n _
      hbY.2 hAY
  · intro u hinv hz
    obtain ⟨y, rfl⟩ := hbY.2 u
    have htY : ∀ (g : GA.Gamma A.lab (J \ I)) (v : Y), tauS A I J g v.val ∈ Y := by
      intro g v
      refine (memY _).2 ?_
      rw [piS_tau]
      exact hY v
    let tY : GA.Gamma A.lab (J \ I) → C(Y, Y) := fun g => ⟨fun v => ⟨_, htY g v⟩,
      ((tauS A I J g).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have htYm : ∀ g, MapsTo (tY g) (Subtype.val ⁻¹' (zset A I J x)ᶜ)
        (Subtype.val ⁻¹' (zset A I J x)ᶜ) :=
      fun g v hv h => hv ((tau_mem_zset A I J x g v.val).1 h)
    have hy : ∀ g, Hm R _ _ (tY g) (htYm g) n y = y := by
      intro g
      apply hbY.1
      refine Eq.trans ?_ (hinv g)
      rw [Hm_comp, Hm_comp]
      exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n y
    have hpy : Hm R _ _ piY hpiY n y = 0 := by
      apply hbO.1
      rw [map_zero]
      refine Eq.trans ?_ hz
      rw [Hm_comp, Hm_comp]
      exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n y
    obtain ⟨z, hzc, rfl⟩ := cls_surj _ n y
    rw [Hm_cls, cls_zero_iff] at hpy
    obtain ⟨w0, hw0⟩ := hpy
    have hw : ∀ g, ∃ w : singularChain R Y (n+1), push R n (tY g) z - z - bd R n w ∈
        supp R (Subtype.val ⁻¹' (zset A I J x)ᶜ : Set Y) n := by
      intro g
      have h := hy g
      rw [Hm_cls, cls_eq_iff] at h
      exact h
    choose w hw using hw
    have htj : ∀ g k (c : singularChain R O n),
        push R n (tY g) (push R n (jm k) c) = push R n (jm (g * k)) c := by
      intro g k c
      rw [← push_comp]
      have e : (tY g).comp (jm k) = jm (g * k) :=
        ContinuousMap.ext fun v => Subtype.ext (tauS_mul A I J g k _)
      rw [e]
    have hjsame : ∀ k (c : singularChain R O n), P.chain k n (push R n (jm k) c) = c :=
      fun k c => P.chain_push_same k n c
    have hjdiff : ∀ {s t : GA.Gamma A.lab (J \ I)} (_ : s ≠ t) (c : singularChain R O n),
        P.chain (R := R) t n (push R n (jm s) c) = 0 :=
      fun hst c => P.chain_push_diff hst n c
    have hsum : ∑ k, push R n (jm k) (P.chain k n z) = z := P.sum_chain n z
    have hshift : ∀ g, P.chain 1 n (push R n (tY g) z) = P.chain g⁻¹ n z := by
      intro g
      conv_lhs => rw [← hsum]
      rw [map_sum, map_sum]
      rw [Finset.sum_eq_single g⁻¹]
      · rw [htj, mul_inv_cancel]
        exact hjsame 1 _
      · intro k _ hk
        rw [htj]
        refine hjdiff (fun e => hk ?_) _
        exact eq_inv_of_mul_eq_one_right e
      · exact fun h => absurd (Finset.mem_univ _) h
    have h1 : ∀ g, P.chain g⁻¹ n z - P.chain 1 n z - bd R n (P.chain 1 (n+1) (w g)) ∈
        supp R (Subtype.val ⁻¹' (zset A I I x)ᶜ : Set O) n := by
      intro g
      have h := P.chain_supp 1 n _ (hw g)
      rw [map_sub, map_sub, hshift, ← P.chain_bd] at h
      refine supp_mono' (fun v hv => ?_) n h
      exact fun c => hv ((hmemj 1 v).2 c)
    have hpz : push R n piY z = ∑ k, P.chain k n z := by
      conv_lhs => rw [← hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← push_comp]
      have e : piY.comp (jm k) = ContinuousMap.id O := ContinuousMap.ext fun v => hpj k v
      rw [e, push_id]
    have hcard : IsUnit (Fintype.card (GA.Gamma A.lab (J \ I)) : R) := by
      rw [Fintype.card_pi, Nat.cast_prod]
      exact IsUnit.prod_iff.2 (fun a _ => hU a.val)
    obtain ⟨W1, hW1⟩ : ∃ W1 : singularChain R O (n+1),
        W1 = ∑ k : GA.Gamma A.lab (J \ I), P.chain 1 (n+1) (w k⁻¹) := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : singularChain R O (n+1),
        V = (↑hcard.unit⁻¹ : R) • (w0 - W1) := ⟨_, rfl⟩
    have h2 : P.chain 1 n z - bd R n V ∈
        supp R (Subtype.val ⁻¹' (zset A I I x)ᶜ : Set O) n := by
      have hs : ∑ k : GA.Gamma A.lab (J \ I), (P.chain k n z - P.chain 1 n z -
          bd R n (P.chain 1 (n+1) (w k⁻¹))) ∈
          supp R (Subtype.val ⁻¹' (zset A I I x)ᶜ : Set O) n := by
        refine Submodule.sum_mem _ fun k _ => ?_
        have := h1 k⁻¹
        rwa [inv_inv] at this
      have hs' := sub_mem hw0 hs
      have e : push R n piY z - bd R n w0 - ∑ k : GA.Gamma A.lab (J \ I), (P.chain k n z -
          P.chain 1 n z - bd R n (P.chain 1 (n+1) (w k⁻¹))) =
          (Fintype.card (GA.Gamma A.lab (J \ I)) : R) • P.chain 1 n z - bd R n (w0 - W1) := by
        rw [hpz, hW1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, map_sub, map_sum,
          Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
        abel
      rw [e] at hs'
      have h3 := Submodule.smul_mem _ (↑hcard.unit⁻¹ : R) hs'
      rwa [smul_sub, smul_smul, IsUnit.val_inv_mul, one_smul, ← map_smul, ← hV] at h3
    rw [show cls (Subtype.val ⁻¹' (zset A I J x)ᶜ : Set Y) n z hzc = 0 from ?_, map_zero]
    rw [cls_zero_iff]
    refine ⟨∑ k, push R (n+1) (jm k) (V + P.chain 1 (n+1) (w k⁻¹)), ?_⟩
    have e : z - bd R n (∑ k, push R (n+1) (jm k) (V + P.chain 1 (n+1) (w k⁻¹))) =
        ∑ k, push R n (jm k) (P.chain k n z - bd R n (V + P.chain 1 (n+1) (w k⁻¹))) := by
      conv_lhs => arg 1; rw [← hsum]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sub, push_bd]
    rw [e]
    refine Submodule.sum_mem _ fun k _ => push_supp (jm k) (hjA k) ?_
    have h4 := h1 k⁻¹
    rw [inv_inv] at h4
    have h5 := add_mem h4 h2
    have e2 : P.chain k n z - bd R n (V + P.chain 1 (n+1) (w k⁻¹)) =
        P.chain k n z - P.chain 1 n z - bd R n (P.chain 1 (n+1) (w k⁻¹)) +
          (P.chain 1 n z - bd R n V) := by
      rw [map_add]
      abel
    rw [e2]
    exact h5

/-! ## The slice and the deformation space -/

/-- The inclusion of the slice. -/
def iotaS (K : Finset ι) : C(Slice A I K, ↥(VA.deform A I K)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A pair `(A', A' ∩ A)` computes `(X, A)` if `(X, A')` has no cycles. -/
theorem pair_bij {Y : Type} [TopologicalSpace Y] (B P : Set Y) (hBP : B ⊆ P)
    (h : ∀ m (z : singularChain R Y m), Cyc R P m z →
      ∃ w : singularChain R Y (m+1), z - bd R m w ∈ supp R P m)
    (n : ℕ) (hf : MapsTo (incl P) (Subtype.val ⁻¹' B : Set P) B) :
    Function.Bijective (Hm R (Subtype.val ⁻¹' B : Set P) B (incl P) hf n) := by
  refine homology_bijective _ n (fun y hy => ?_) (fun x hx hbd => ?_)
  · obtain ⟨z, rfl⟩ := proj_surjective R B n y
    have hz : Cyc R B n z := hy
    obtain ⟨w, hw⟩ := h n z (cyc_mono hBP hz)
    obtain ⟨t, ht⟩ := supp_le_range R P n hw
    have htc : Cyc R (Subtype.val ⁻¹' B : Set P) n t := by
      apply cyc_incl
      rw [ht]
      exact cyc_sub_bd B hz w
    refine ⟨(singularPairProj R _).f n t, htc, (singularPairProj R B).f (n+1) w, ?_⟩
    rw [pairMap_proj_apply]
    exact proj_bd_eq B n z (push R n (incl P) t) w (by
      rw [ht]
      rw [show z - (z - bd R n w) - bd R n w = 0 by abel]
      exact zero_mem _)
  · obtain ⟨t, rfl⟩ := proj_surjective R _ n x
    have htc : Cyc R (Subtype.val ⁻¹' B : Set P) n t := hx
    obtain ⟨u, hu⟩ := hbd
    obtain ⟨w, rfl⟩ := proj_surjective R B (n+1) u
    rw [proj_d, pairMap_proj_apply, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hu
    have hwc : Cyc R P (n+1) w := by
      rw [cyc_succ]
      have h1 := supp_mono' (R := R) hBP n hu
      have h2 := add_mem h1 (push_mem_supp R P n t)
      rwa [sub_add_cancel] at h2
    obtain ⟨v, hv⟩ := h (n+1) w hwc
    obtain ⟨s, hs⟩ := supp_le_range R P (n+1) hv
    refine ⟨(singularPairProj R _).f (n+1) s, ?_⟩
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero]
    refine supp_reflect R P B n _ ?_
    rw [map_sub, ← push_bd, hs, map_sub, bd_bd, sub_zero]
    exact hu

/-- Exactness for supports inside the faces and the boundary. -/
theorem faces_exact (hIJ : I ⊆ J) (x : X) (m : ℕ)
    (hm : (m : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ))
    (BZ : Set ↥(VA.deform A I J))
    (hBZ : BZ = VA.supp A I J ⟨{x}, isCompact_singleton⟩ ∩ faces A I J) (q : ℤ) :
    Ex ((regradeFunctor R (m : ℤ)).obj (singularPair R BZᶜ)) q := by
  have h := faces_ex (R := R) A I J hIJ x ∅ (Or.inr rfl) m hm q BZ hBZ
  refine ex_target_of_cone R _ (regrade_zero_of _ _ (fun n y => ?_)) q h
  exact pair_zero_of_univ _ (fun y => (y.property : False).elim) n y

/-- The support of a point outside `V_I ∩ V_J`, or on the boundary, is homologically trivial. -/
theorem supp_exact (hIJ : I ⊆ J) (x : X)
    (h : x ∉ A.regularImage I ∩ A.regularImage J ∨ x ∈ A.boundary) (q : ℤ) :
    Ex ((regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
      (singularPair R (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ)) q := by
  rcases lt_or_le (d + (GA.dimE A.lab Finset.univ : ℤ)) 0 with hm0 | hm0
  · have hW : IsEmpty ↥(VA.deform A I J) := ⟨fun p => by
      obtain ⟨y, hy, _⟩ := VA.deform_posFoot A I J p
      have h1 := (A.regular_dimension _ y hy).1
      have h2 : GA.dimE A.lab (VA.positiveIndex p.val.2.1) ≤ GA.dimE A.lab Finset.univ :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega⟩
    exact ex_of_zero _ (regrade_zero_of _ _ (fun n y =>
      pair_zero_of_univ _ (fun p => isEmptyElim p) n y)) q
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  rw [← hm]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = VA.supp A I J ⟨{x}, isCompact_singleton⟩ := ⟨_, rfl⟩
  rw [← hZ]
  by_cases hsub : Z ⊆ faces A I J
  · have := faces_exact (R := R) A I J hIJ x m hm Z (by
      rw [← hZ]
      exact (inter_eq_self_of_subset_left hsub).symm) q
    exact this
  obtain ⟨p, hpZ, hpf⟩ := not_subset.1 hsub
  have hZm : ∀ p : ↥(VA.deform A I J), p ∈ Z → ∃ x0, x0 = x ∧
      GA.Foot A.transitions ∅ J p.val.2.2 (A.base x0) := by
    intro p hp
    rw [hZ] at hp
    obtain ⟨_, x0, hx0, hf⟩ := hp
    exact ⟨x0, Set.mem_singleton_iff.1 hx0, hf⟩
  have hxb : x ∈ A.boundary := by
    rcases h with h | h
    · exfalso
      apply h
      obtain ⟨x0, rfl, hf⟩ := hZm p hpZ
      have hpos : VA.positiveIndex p.val.2.1 = I := by
        refine Finset.Subset.antisymm (VA.deform_positive_subset A I J p) (fun a ha => ?_)
        rw [VA.mem_positiveIndex]
        exact lt_of_le_of_ne (VA.deform_nonneg A I J p a)
          (fun e => hpf ((mem_faces A I J).2 ⟨a, ha, e.symm⟩))
      have hPF : ∀ K, VA.positiveIndex p.val.2.1 = K → ∃ y ∈ A.charts.reg K,
          GA.Foot A.transitions K J p.val.2.2 y := by
        rintro K rfl
        exact VA.deform_posFoot A I J p
      obtain ⟨y, hy, hf'⟩ := hPF I hpos
      obtain ⟨y', hf1, hf2⟩ :=
        (A.compatible.2.1 ∅ I J (Finset.empty_subset I) hIJ _ _).1 hf
      have e : y' = y := VA.foot_unique A hf1 hf'
      subst e
      exact ⟨⟨_, hy, hf2⟩, ⟨_, VA.deform_reg A I J p, hf⟩⟩
    · exact h
  have hbdJ : ∀ p ∈ Z, p.val.2.2 ∈ A.charts.bd J := by
    intro p hp
    obtain ⟨x0, rfl, hf⟩ := hZm p hp
    exact (A.compatible.2.2.2.2.2.2 ∅ J _ _ hf).2 hxb
  have hmpos : 1 ≤ m := by
    have h1 := (A.regular_dimension J _ (VA.deform_reg A I J p)).2 (hbdJ p hpZ)
    have h2 : GA.dimE A.lab J ≤ GA.dimE A.lab Finset.univ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hZc : IsClosed Z := hZ ▸ isClosed_supp_point A I J x
  have : NeZero (m + I.card) := ⟨by omega⟩
  obtain ⟨c, hbp, htame⟩ := ImplicitAtlas.Impl.Full.VA.DeformationCharts.proved X ι d A I J hIJ
    (m + I.card) (by push_cast; omega)
  letI := c
  have : LocallyCompactSpace (EuclideanHalfSpace (m + I.card)) := halfSpace_locallyCompact _
  have : LocallyCompactSpace ↥(VA.deform A I J) :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m + I.card)) _
  have hcone : Ex (HA.cone ((regradeFunctor R (m : ℤ)).map (pairArrow R ∅ Z))) q := by
    refine ex_cone_of_disjoint (m + I.card) Z ∅ hZc ?_ ?_ _ q
    · refine ⟨empty_subset _, isClosed_empty, fun y => ?_⟩
      obtain ⟨e, he, hy, V, hV, hyV, hVs, _⟩ := htame.2.2 y
      exact ⟨e, he, hy, V, hV, hyV, hVs, ∅, Or.inl rfl,
        fun z _ => ⟨fun h => h.elim, fun h => h.elim⟩⟩
    · intro y hy hu
      have hyb : y ∈ HA.boundaryPoints (m + I.card) ↥(VA.deform A I J) := by
        rw [hbp]
        exact Or.inl (hbdJ y hy)
      rcases hu with hu | ⟨hyN, _⟩
      · exact hyb hu
      · exact hyN
  refine ex_target_of_cone R _ (regrade_zero_of _ _ (fun n y => ?_)) q hcone
  exact pair_zero_of_univ _ (fun y => (y.property : False).elim) n y

/-- A slice which is a deformation retract of the complement of the faces computes the pair, if
the pair relative to the complement of `Z ∩ F` has no cycles. -/
theorem retract_bij {W S : Type} [TopologicalSpace W] [TopologicalSpace S] (i : C(S, W))
    (F Z : Set W) (hFc : IsClosed F) (hZc : IsClosed Z) (hiF : ∀ w, i w ∉ F)
    (r : C(↥Fᶜ, S)) (hri : ∀ w, r ⟨i w, hiF w⟩ = w) (H : C(↥Fᶜ × unitInterval, ↥Fᶜ))
    (H0 : ∀ p, H (p, 0) = p) (H1 : ∀ p, (H (p, 1)).val = i (r p))
    (HZ : ∀ p u, (H (p, u)).val ∈ Z ↔ p.val ∈ Z)
    (hex : ∀ k (z : singularChain R W k), Cyc R (Z ∩ F)ᶜ k z →
      ∃ w : singularChain R W (k+1), z - bd R k w ∈ supp R (Z ∩ F)ᶜ k)
    (n : ℕ) (hf : MapsTo i (i ⁻¹' Z)ᶜ Zᶜ) :
    Function.Bijective (Hm R (i ⁻¹' Z)ᶜ Zᶜ i hf n) := by
  obtain ⟨P, hP⟩ : ∃ P : Set W, P = (Z ∩ F)ᶜ := ⟨_, rfl⟩
  have hsliceP : ∀ w : S, i w ∈ P := fun w => by
    rw [hP]
    exact fun h => hiF w h.2
  have hfaceP : ∀ p : ↥Fᶜ, p.val ∈ P := fun p => by
    rw [hP]
    exact fun h => p.2 h.2
  let Zp : Set P := Subtype.val ⁻¹' Z
  let Up : Set P := Subtype.val ⁻¹' Fᶜ
  have hZpc : IsClosed Zp := hZc.preimage continuous_subtype_val
  have hUpo : IsOpen Up := hFc.isOpen_compl.preimage continuous_subtype_val
  have hZUp : Zp ⊆ Up := fun y hy hf => (Set.ext_iff.1 hP y.val).1 y.property ⟨hy, hf⟩
  let sU : C(S, Up) := ⟨fun w => ⟨⟨i w, hsliceP w⟩, hiF w⟩,
    (i.continuous.subtype_mk _).subtype_mk _⟩
  let rU : C(Up, S) := ⟨fun y => r ⟨y.val.val, y.property⟩,
    r.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hHU : Continuous fun z : Up × unitInterval => H (⟨z.1.val.val, z.1.property⟩, z.2) :=
    H.continuous.comp
      ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk
        (fun z => z.1.property)).prod_mk continuous_snd)
  let HU : C(Up × unitInterval, Up) := ⟨fun z =>
    ⟨⟨(H (⟨z.1.val.val, z.1.property⟩, z.2)).val, hfaceP _⟩,
      (H (⟨z.1.val.val, z.1.property⟩, z.2)).property⟩,
    ((continuous_subtype_val.comp hHU).subtype_mk _).subtype_mk _⟩
  have hs1 : MapsTo sU (i ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) := fun _ h => h
  have hbU : Function.Bijective (Hm R (i ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1 n) := by
    refine homotopy_bij (R := R) (Subtype.val ⁻¹' Zpᶜ : Set Up) (i ⁻¹' Z)ᶜ sU rU hs1 ?_ ?_ HU
      ?_ ?_ ?_ n
    · intro y hy h
      apply hy
      have h' : i (r ⟨y.val.val, y.property⟩) ∈ Z := h
      rw [← H1] at h'
      exact (HZ ⟨y.val.val, y.property⟩ 1).1 h'
    · exact hri
    · intro y
      refine Subtype.ext (Subtype.ext ?_)
      have e0 := congrArg Subtype.val (H0 ⟨y.val.val, y.property⟩)
      exact e0
    · intro y
      refine Subtype.ext (Subtype.ext ?_)
      exact H1 ⟨y.val.val, y.property⟩
    · intro y hy t h
      exact hy ((HZ ⟨y.val.val, y.property⟩ t).1 h)
  have hb : MapsTo (incl Up) (Subtype.val ⁻¹' Zpᶜ : Set Up) Zpᶜ := fun _ h => h
  have hbE : Function.Bijective (Hm R (Subtype.val ⁻¹' Zpᶜ : Set Up) Zpᶜ (incl Up) hb n) :=
    closedExcision R Up Zp hUpo hZpc hZUp n hb
  have hc : MapsTo (incl P) Zpᶜ Zᶜ := fun _ h => h
  have hZP : Zᶜ ⊆ P := hP ▸ compl_subset_compl.2 inter_subset_left
  have hbP : Function.Bijective (Hm R Zpᶜ Zᶜ (incl P) hc n) := by
    refine pair_bij Zᶜ P hZP (fun k z hz => ?_) n hc
    subst hP
    exact hex k z hz
  have hcomp : ∀ y, Hm R (i ⁻¹' Z)ᶜ Zᶜ i hf n y =
      Hm R Zpᶜ Zᶜ (incl P) hc n
        (Hm R (Subtype.val ⁻¹' Zpᶜ : Set Up) Zpᶜ (incl Up) hb n
          (Hm R (i ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1 n y)) := by
    intro y
    rw [Hm_comp, Hm_comp]
    exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n y
  rw [show (⇑(Hm R (i ⁻¹' Z)ᶜ Zᶜ i hf n)) = _ from funext hcomp]
  exact hbP.comp (hbE.comp hbU)

theorem iota_bij (hIJ : I ⊆ J) (x : X) (n : ℕ)
    (hn : (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ))
    (hf : MapsTo (iotaS A I J) (zset A I J x)ᶜ
      (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ) :
    Function.Bijective (Hm R (zset A I J x)ᶜ (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ
      (iotaS A I J) hf n) := by
  let r : C(↥(faces A I J)ᶜ, Slice A I J) := ⟨toSlice A I J, continuous_toSlice A I J⟩
  let H : C(↥(faces A I J)ᶜ × unitInterval, ↥(faces A I J)ᶜ) :=
    ⟨fun q => pushPoint A I J q.1 q.2, continuous_pushPoint A I J⟩
  refine retract_bij (iotaS A I J) (faces A I J) (VA.supp A I J ⟨{x}, isCompact_singleton⟩)
    (isClosed_faces A I J) (isClosed_supp_point A I J x) (slice_not_face A I J) r
    (toSlice_slice A I J) H (pushPoint_zero A I J) (fun _ => rfl)
    (fun p u => pushPoint_supp A I J _ p u) (fun k z hz => ?_) n hf
  have hex := fun q => faces_exact (R := R) A I J hIJ x n hn
    (VA.supp A I J ⟨{x}, isCompact_singleton⟩ ∩ faces A I J) rfl q
  exact chain_of_ex _ _ hex k z hz

/-! ## The weighted transfer -/

/-- The transfer of twisted chains from `(I, J)` to `(I, I)` over a point of `V_I ∩ V_J`. -/
theorem twisted_bij (hU : GA.UnitsAt A.lab R) (hIJ : I ⊆ J) (x : X) (hxI : x ∈ A.regularImage I)
    (hxJ : x ∈ A.regularImage J) (hb : x ∉ A.boundary) (n : ℕ)
    (hn : (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) :
    Function.Bijective (HomologicalComplex.homologyMap
      (VA.twistedTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
        ⟨{x}, isCompact_singleton⟩) n) := by
  obtain ⟨K, hK⟩ : ∃ K : KSet X, K = ⟨{x}, isCompact_singleton⟩ := ⟨_, rfl⟩
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A R hU
  have hmulJ : ∀ g h : GA.Gamma A.lab Finset.univ,
      VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ (g * h) =
        VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ h ≫
          VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ g :=
    fun g h => VA.deformChainAct_mul A R I J _ g h
  have hmulI : ∀ g h : GA.Gamma A.lab Finset.univ,
      VA.deformChainAct A R I I ⟨{x}, isCompact_singleton⟩ (g * h) =
        VA.deformChainAct A R I I ⟨{x}, isCompact_singleton⟩ h ≫
          VA.deformChainAct A R I I ⟨{x}, isCompact_singleton⟩ g :=
    fun g h => VA.deformChainAct_mul A R I I _ g h
  let raw := VA.rawTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
    ⟨{x}, isCompact_singleton⟩
  let tw := VA.twistedTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
    ⟨{x}, isCompact_singleton⟩
  let inJ := fixedIncl R A.lab Finset.univ _
    (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩) θ
  let inI := fixedIncl R A.lab Finset.univ _
    (VA.deformChainAct A R I I ⟨{x}, isCompact_singleton⟩) θ
  let avJ := fixedAvg R A.lab Finset.univ _
    (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩) θ hmulJ hu
  let avI := fixedAvg R A.lab Finset.univ _
    (VA.deformChainAct A R I I ⟨{x}, isCompact_singleton⟩) θ hmulI hu
  have hn1 : tw ≫ inI = inJ ≫ raw :=
    fixedIncl_naturality R A.lab Finset.univ _ _ _ _ raw θ
      (VA.deformChain_natural A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ _)
  have hn2 : avJ ≫ tw = raw ≫ avI :=
    fixedAvg_naturality R A.lab Finset.univ _ _ _ _ raw θ hmulJ hu
      (VA.deformChain_natural A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ _)
      hmulI
  have hiaJ : inJ ≫ avJ = 𝟙 _ := fixedIncl_avg R A.lab Finset.univ _ _ θ hmulJ hu
  have hiaI : inI ≫ avI = 𝟙 _ := fixedIncl_avg R A.lab Finset.univ _ _ θ hmulI hu
  have happ : ∀ {P Q S : ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) (g : Q ⟶ S)
      (v : P.homology n), HomologicalComplex.homologyMap g n
        (HomologicalComplex.homologyMap f n v) =
          HomologicalComplex.homologyMap (f ≫ g) n v := by
    intro P Q S f g v
    rw [HomologicalComplex.homologyMap_comp]
    rfl
  have hid : ∀ {P : ChainComplex (ModuleCat.{0} R) ℕ} (v : P.homology n),
      HomologicalComplex.homologyMap (𝟙 P) n v = v := by
    intro P v
    rw [HomologicalComplex.homologyMap_id]
    rfl
  -- the two comparisons with the slice
  have hmJ : MapsTo (iotaS A I J) (zset A I J x)ᶜ
      (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ := fun _ h => h
  have hmI : MapsTo (iotaS A I I) (zset A I I x)ᶜ
      (VA.supp A I I ⟨{x}, isCompact_singleton⟩)ᶜ := fun _ h => h
  have hbJ := iota_bij (R := R) A I J hIJ x n hn hmJ
  have hbI := iota_bij (R := R) A I I (Finset.Subset.refl I) x n hn hmI
  have hpi : MapsTo (piS A I J hIJ) (zset A I J x)ᶜ (zset A I I x)ᶜ :=
    fun w hw h => hw ((piS_mem_zset A I J hIJ x w).1 h)
  have htau : ∀ g, MapsTo (tauS A I J g) (zset A I J x)ᶜ (zset A I J x)ᶜ :=
    fun g w hw h => hw ((tau_mem_zset A I J x g w).1 h)
  have heps : ∀ g, MapsTo (epsS A I J J g) (zset A I J x)ᶜ (zset A I J x)ᶜ :=
    fun g w hw h => hw ((eps_mem_zset A I J J x g w).1 h)
  obtain ⟨hsurj, heact, hker⟩ := slice_core (R := R) A I J hU hIJ x hxI hxJ hb n hn hpi htau heps
  have hraw : ∀ y, HomologicalComplex.homologyMap raw n
      (Hm R (zset A I J x)ᶜ _ (iotaS A I J) hmJ n y) =
      Hm R (zset A I I x)ᶜ _ (iotaS A I I) hmI n (Hm R _ _ (piS A I J hIJ) hpi n y) := by
    intro y
    have hdm : MapsTo (VA.deformMap A I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ)
        (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ
        (VA.supp A I I ⟨{x}, isCompact_singleton⟩)ᶜ := fun p hp h =>
      hp ((VA.deformMap_mem_supp_iff A I J _ _ hIJ _ p).1 h)
    have e : HomologicalComplex.homologyMap raw n
        (Hm R (zset A I J x)ᶜ _ (iotaS A I J) hmJ n y) =
        Hm R _ _ (VA.deformMap A I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ) hdm n
          (Hm R (zset A I J x)ᶜ _ (iotaS A I J) hmJ n y) := rfl
    rw [e, Hm_comp, Hm_comp]
    exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n y
  have hrs : Function.Surjective (HomologicalComplex.homologyMap raw n) := by
    intro y
    obtain ⟨y0, hy0⟩ := hbI.2 y
    obtain ⟨y1, hy1⟩ := hsurj y0
    exact ⟨Hm R (zset A I J x)ᶜ _ (iotaS A I J) hmJ n y1, by rw [hraw, hy1, hy0]⟩
  refine ⟨?_, fun z => ?_⟩
  swap
  · obtain ⟨w, hw⟩ := hrs (HomologicalComplex.homologyMap inI n z)
    refine ⟨HomologicalComplex.homologyMap avJ n w, ?_⟩
    change HomologicalComplex.homologyMap tw n (HomologicalComplex.homologyMap avJ n w) = z
    refine (happ avJ tw w).trans ?_
    rw [hn2]
    refine (happ raw avI w).symm.trans ?_
    rw [hw]
    refine (happ inI avI z).trans ?_
    rw [hiaI]
    exact hid z
  refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap tw n).hom).2 fun v hv => ?_
  change HomologicalComplex.homologyMap tw n v = 0 at hv
  obtain ⟨u, hudef⟩ : ∃ u, u = HomologicalComplex.homologyMap inJ n v := ⟨_, rfl⟩
  have hru : HomologicalComplex.homologyMap raw n u = 0 := by
    rw [hudef]
    refine (happ inJ raw v).trans ?_
    rw [← hn1]
    refine (happ tw inI v).symm.trans ?_
    rw [hv, map_zero]
  obtain ⟨u', hu'⟩ := hbJ.2 u
  have hinv : ∀ g, Hm R (zset A I J x)ᶜ (zset A I J x)ᶜ (tauS A I J g) (htau g) n u' = u' := by
    intro g
    obtain ⟨gh, hgh⟩ : ∃ gh, gh = gext A.lab (J \ I) g := ⟨_, rfl⟩
    obtain ⟨χ, hχ⟩ : ∃ χ, χ = obsC R A.lab (J \ I) g⁻¹ := ⟨_, rfl⟩
    have hdual : ∀ l, VA.dualObs R A.lab Finset.univ gh l = χ • l := by
      intro l
      apply LinearMap.ext
      intro o
      have hinvg : gh⁻¹ = gext A.lab (J \ I) g⁻¹ := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [hgh, ← gext_mul, mul_inv_cancel, gext_one]
      have ho : (GA.obsLineAction (R := R) A.lab Finset.univ gh⁻¹).hom o = χ • o := by
        rw [hinvg, hχ]
        exact obs_univ (R := R) A.lab (J \ I) g⁻¹ o
      change l ((GA.obsLineAction (R := R) A.lab Finset.univ gh⁻¹).hom o) = χ • l o
      rw [ho, map_smul]
    have hchain : ∀ (k : ℕ) (y : (VA.fixedChains R A.lab Finset.univ
          (singularPair R (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ)
          (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩)).X k),
        inJ.f k y = χ • (inJ ≫ VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ gh).f k y := by
      intro k y
      let w := VA.fixedVal R A.lab Finset.univ
        (singularPair R (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ)
        (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩) k y
      have hfix := VA.fixedVal_invariant R A.lab Finset.univ
        (singularPair R (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ)
        (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩) k y gh
      have hmap : VA.diagonal R A.lab Finset.univ
          (singularPair R (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ)
          (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩) k gh =
          χ • TensorProduct.map
            ((VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ gh).f k).hom
            LinearMap.id := by
        rw [← TensorProduct.map_smul_right]
        unfold VA.diagonal
        congr 1
        exact LinearMap.ext hdual
      rw [hmap] at hfix
      have h2 := congrArg (untwist R θ
        ((singularPair R (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ).X k)) hfix
      rw [LinearMap.smul_apply, map_smul, untwist_map] at h2
      exact h2.symm
    have hHm : HomologicalComplex.homologyMap inJ n v =
        χ • HomologicalComplex.homologyMap
          (inJ ≫ VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ gh) n v :=
      homologyMap_of_smul _ inJ χ hchain n v
    have hdm : MapsTo (VA.deformAct A I J gh)
        (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ
        (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ := fun p hp h =>
      hp ((VA.deformAct_mem_supp_iff A I J gh _ p).1 h)
    let gD : C(↥(VA.deform A I J), ↥(VA.deform A I J)) :=
      ⟨VA.deformAct A I J gh, VA.continuous_deformAct A I J gh⟩
    have hAct : ∀ a, HomologicalComplex.homologyMap
        (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ gh) n a =
        Hm R _ _ gD hdm n a := fun _ => rfl
    have hsl : Hm R _ _ gD hdm n (Hm R (zset A I J x)ᶜ _ (iotaS A I J) hmJ n u') =
        Hm R (zset A I J x)ᶜ _ (iotaS A I J) hmJ n
          (Hm R _ _ (tauS A I J g) (htau g) n (Hm R _ _ (epsS A I J J g) (heps g) n u')) := by
      rw [Hm_comp, Hm_comp, Hm_comp]
      refine Hm_congr _ _ _ _ _ _ (fun w => ?_) n u'
      show VA.deformAct A I J gh w.val = (tauS A I J g (epsS A I J J g w)).val
      rw [hgh]
      exact deformAct_slice A I J g w
    have hc1 : χ * obsC R A.lab (J \ I) g = 1 := by
      have := obsC_inv (R := R) A.lab (J \ I) g⁻¹
      rwa [inv_inv, ← hχ] at this
    apply hbJ.1
    rw [hu']
    have h3 : u = χ • HomologicalComplex.homologyMap
        (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ gh) n u := by
      have h4 : HomologicalComplex.homologyMap
          (inJ ≫ VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ gh) n v =
          HomologicalComplex.homologyMap
            (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ gh) n u := by
        rw [hudef]
        exact (happ inJ _ v).symm
      exact hudef.trans (hHm.trans (congrArg (χ • ·) h4))
    rw [hAct, ← hu', hsl, heact g u', map_smul, map_smul, smul_smul, hc1, one_smul] at h3
    rw [hu'] at h3
    exact h3.symm.trans hu'.symm |>.trans hu'
  have hpu : Hm R (zset A I J x)ᶜ (zset A I I x)ᶜ (piS A I J hIJ) hpi n u' = 0 := by
    apply hbI.1
    rw [map_zero, ← hraw, hu', hru]
  have hu0 : u = 0 := by
    rw [← hu', hker u' hinv hpu, map_zero]
  have : HomologicalComplex.homologyMap avJ n u = v := by
    rw [hudef]
    refine (happ inJ avJ v).trans ?_
    rw [hiaJ]
    exact hid v
  rw [← this, hu0, map_zero]

theorem stalk_vanish (hU : GA.UnitsAt A.lab R) (hIJ : I ⊆ J) (x : X)
    (h : x ∉ A.regularImage I ∩ A.regularImage J ∨ x ∈ A.boundary) :
    Subsingleton (((VA.partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0) := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A R hU
  let m : ℤ := d + (GA.dimE A.lab Finset.univ : ℤ)
  have hmul : ∀ (K : KSet X) (g h : GA.Gamma A.lab Finset.univ),
      VA.deformChainAct A R I J K (g * h) =
        VA.deformChainAct A R I J K h ≫ VA.deformChainAct A R I J K g :=
    fun K g h => VA.deformChainAct_mul A R I J K g h
  let h2 : KRetract (VA.partialRel A R I J) (supportPairK R m (famM A I J)) :=
    { i :=
        { app := fun K => (regradeFunctor R m).map (fixedIncl R A.lab Finset.univ _
            (VA.deformChainAct A R I J K) θ)
          naturality := fun K L h => by
            show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
              (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (fixedIncl_naturality R A.lab Finset.univ _
              (VA.deformChainAct A R I J K) _ (VA.deformChainAct A R I J L)
              (VA.rawRestrict A R I J K L h) θ (VA.rawRestrict_equivariant A R I J K L h)) }
      r :=
        { app := fun K => (regradeFunctor R m).map (fixedAvg R A.lab Finset.univ _
            (VA.deformChainAct A R I J K) θ (hmul K) hu)
          naturality := fun K L h => by
            show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
              (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (fixedAvg_naturality R A.lab Finset.univ _
              (VA.deformChainAct A R I J K) _ (VA.deformChainAct A R I J L)
              (VA.rawRestrict A R I J K L h) θ (hmul K) hu
              (VA.rawRestrict_equivariant A R I J K L h) (hmul L)).symm }
      ri := fun K =>
        ((regradeFunctor R m).map_comp _ _).symm.trans ((congrArg (regradeFunctor R m).map
          (fixedIncl_avg R A.lab Finset.univ _ (VA.deformChainAct A R I J K) θ (hmul K) hu)).trans
            ((regradeFunctor R m).map_id _)) }
  refine h2.subsingleton _ 0 ?_
  exact subsingleton_of_ex 0 (supp_exact (R := R) A I J hIJ x h 0)

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R), GA.LocallyOrientable A →
      ∀ (I J : Finset ι) (hIJ : I ⊆ J) (x : X),
        (x ∈ A.regularImage I ∩ A.regularImage J →
          Function.Bijective (HomologicalComplex.homologyMap
            (VA.transitionWeight A.lab R h J I •
              (VA.relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
                ⟨{x}, isCompact_singleton⟩) 0).hom) ∧
        (x ∉ A.regularImage I ∩ A.regularImage J ∨ x ∈ A.boundary →
          Subsingleton (((VA.partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0)) := by
  intro X _ _ _ ι _ _ d A R _ hU _ I J hIJ x
  refine ⟨fun hx => ?_, fun hx => stalk_vanish A I J hU hIJ x hx⟩
  by_cases hb : x ∈ A.boundary
  · have h1 := stalk_vanish (R := R) A I J hU hIJ x (Or.inr hb)
    have h2 := stalk_vanish (R := R) A I I hU (Finset.Subset.refl I) x (Or.inr hb)
    exact ⟨fun a b _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  have hm0 : 0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) := by
    obtain ⟨y, hy, _⟩ := hx.1
    have h1 := (A.regular_dimension I y hy).1
    have h2 : GA.dimE A.lab I ≤ GA.dimE A.lab Finset.univ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  have htw := twisted_bij (R := R) A I J hU hIJ x hx.1 hx.2 hb n hn
  have hreg : Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
        ⟨{x}, isCompact_singleton⟩) 0) := by
    have hq : d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ) = 0 := by omega
    have h1 : QuasiIsoAt (VA.twistedTransfer A R I J (Finset.Subset.refl I)
        (Finset.Subset.refl I) hIJ ⟨{x}, isCompact_singleton⟩) n :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).2
        ((ConcreteCategory.isIso_iff_bijective _).2 htw)
    have h2 : QuasiIsoAt (HomologicalComplex.extendMap (VA.twistedTransfer A R I J
        (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ ⟨{x}, isCompact_singleton⟩)
        (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ)))) 0 :=
      (HomologicalComplex.quasiIsoAt_extendMap_iff _
        (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hq).2 h1
    rw [quasiIsoAt_iff_isIso_homologyMap] at h2
    exact (ConcreteCategory.isIso_iff_bijective _).1 h2
  have hsm : ∀ v, HomologicalComplex.homologyMap
      (VA.transitionWeight A.lab R hU J I •
        (VA.relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
          ⟨{x}, isCompact_singleton⟩) 0 v =
      VA.transitionWeight A.lab R hU J I • HomologicalComplex.homologyMap
        ((VA.relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
          ⟨{x}, isCompact_singleton⟩) 0 v :=
    fun v => homologyMap_of_smul _ _ _ (fun _ _ => rfl) 0 v
  have hw := VA.transitionWeight_unit A.lab R hU J I
  refine ⟨fun a b h => hreg.1 (hw.smul_left_cancel.1 ?_), fun b => ?_⟩
  · exact (hsm a).symm.trans (h.trans (hsm b))
  · obtain ⟨a, ha⟩ := hreg.2 ((↑hw.unit⁻¹ : R) • b)
    refine ⟨a, (hsm a).trans ?_⟩
    rw [ha, smul_smul, IsUnit.mul_val_inv, one_smul]

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off

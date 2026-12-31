import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresPieces

/-! Target assembly for Pardon B.4.3.  For each normalized point the subspace
of compatible readings is a finite-dimensional subspace of the product of
all samples at that point.  This product need not be normed. -/
noncomputable section
open Set Topology Filter
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble

structure Ban where
  X : Type
  [ngroup : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [complete : CompleteSpace X]

attribute [instance] Ban.ngroup Ban.space Ban.complete

variable {Z V W A : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def LocalModel (q : A → Z) (read : A → V →ₗ[ℝ] W)
    (R : (Z → V) → ℝ → Prop) : Prop :=
  ∃ B : Ban, ∃ e : A → B.X →L[ℝ] W,
    (∀ x y, (∀ a, e a x = e a y) → x = y) ∧
    (∀ w r, R w r → ∃ x, ∀ a, e a x = read a (w (q a))) ∧
    ∀ w x, (∀ a, e a x = read a (w (q a))) → R w (‖x‖ ^ 2)

variable {ι : Type} [Fintype ι] {S : ι → Type}

def sumEnergy (T : Z → Submodule ℝ V) (R : ι → (Z → V) → ℝ → Prop)
    (w : Z → V) (r : ℝ) : Prop :=
  (∀ z, w z ∈ T z) ∧ ∃ a : ι → ℝ, (∀ i, R i w (a i)) ∧ r = ∑ i, a i

def Realizes (R : (Z → V) → ℝ → Prop) (B : Ban)
    (f : B.X →ₗ[ℝ] (Z → V)) : Prop :=
  (∀ w, w ∈ Set.range f ↔ ∃ r, R w r) ∧
    (∀ x, R (f x) (‖x‖ ^ 2)) ∧ Function.Injective f

theorem glue [FiniteDimensional ℝ V]
    (q : ∀ i, S i → Z) (read : ∀ i, S i → V →ₗ[ℝ] W)
    (T : Z → Submodule ℝ V) (R : ι → (Z → V) → ℝ → Prop)
    (det : ∀ z (x y : T z), (∀ i a, q i a = z → read i a x.val = read i a y.val) → x = y)
    (localModels : ∀ i, LocalModel (q i) (read i) (R i)) :
    ∃ (B : Ban) (f : B.X →ₗ[ℝ] (Z → V)), Realizes (sumEnergy T R) B f := by
  classical
  unfold LocalModel at localModels
  choose D ev sep lift readback using localModels
  let F := fun i => (D i).X
  letI : ∀ i, CompleteSpace (F i) := fun i => (D i).complete
  let P := PiLp 2 F
  let L : ∀ i, S i → P →L[ℝ] W := fun i a => (ev i a).comp (PiLp.proj 2 F i)
  let A := fun z => {s : Σ i, S i // q s.1 s.2 = z}
  let sample : ∀ z, T z →ₗ[ℝ] (A z → W) := fun z =>
    LinearMap.pi fun a => (read a.val.1 a.val.2).comp (T z).subtype
  have inj (z : Z) : Function.Injective (sample z) := by
    intro x y h
    exact det z x y fun i a ha => congrFun h (⟨⟨i,a⟩,ha⟩ : A z)
  let view : ∀ z, P →L[ℝ] (A z → W) := fun z =>
    ContinuousLinearMap.pi fun a => L a.val.1 a.val.2
  let U : Submodule ℝ P := ⨅ z, (LinearMap.range (sample z)).comap (view z).toLinearMap
  have mem (x : P) : x ∈ U ↔ ∀ z, view z x ∈ LinearMap.range (sample z) := by
    simp only [U, Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
  letI : CompleteSpace P := by
    let e := PiLp.continuousLinearEquiv 2 ℝ F
    constructor
    intro u hu
    have hh : Cauchy (Filter.map e u) := hu.map e.toContinuousLinearMap.uniformContinuous
    obtain ⟨y, hy⟩ := CompleteSpace.complete hh
    have hlim : Tendsto e u (𝓝 y) := hy
    refine ⟨e.symm y, ?_⟩
    have hid : Tendsto id u (𝓝 (e.symm y)) := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, id_eq] using
        (e.symm.continuous.tendsto y).comp hlim
    simpa only [Tendsto, Filter.map_id] using hid
  have hU : IsClosed (U : Set P) := by
    rw [show (U : Set P) = ⋂ z, (view z) ⁻¹' (LinearMap.range (sample z) : Set (A z → W))
      by ext x; rw [mem_iInter]; exact mem x]
    exact isClosed_iInter fun z =>
      (LinearMap.range (sample z)).closed_of_finiteDimensional.preimage (view z).continuous
  letI : CompleteSpace U := hU.completeSpace_coe
  let d (z : Z) (x : U) : T z := ((mem x.val).mp x.property z).choose
  have hd (z : Z) (x : U) : sample z (d z x) = view z x.val :=
    ((mem x.val).mp x.property z).choose_spec
  let D' : ∀ z, U →ₗ[ℝ] (T z) := fun z =>
    { toFun := d z
      map_add' := by
        intro x y
        apply inj z
        rw [map_add, hd, hd, hd]
        exact map_add (view z) x.val y.val
      map_smul' := by
        intro c x
        apply inj z
        rw [map_smul, hd, hd]
        exact map_smul (view z) c x.val }
  let form : U →ₗ[ℝ] (Z → V) :=
    LinearMap.pi fun z => (T z).subtype.comp (D' z)
  have hread (x : U) (i : ι) (a : S i) :
      ev i a (x.val i) = read i a (form x (q i a)) :=
    (congrFun (hd (q i a) x) (⟨⟨i,a⟩,rfl⟩ : A (q i a))).symm
  have sq (x : U) : sumEnergy T R (form x) (‖x‖ ^ 2) :=
    ⟨fun z => (d z x).property, fun i => ‖x.val i‖ ^ 2,
      fun i => readback i _ _ (hread x i), PiLp.norm_sq_eq_of_L2 F x.val⟩
  refine ⟨{X := U},form,?_,sq,?_⟩
  · intro w
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,sq x⟩
    · rintro ⟨r,ht,a,hr,_⟩
      choose y hy using fun i => lift i w (a i) (hr i)
      let x : P := (PiLp.continuousLinearEquiv 2 ℝ F).symm y
      have hx (z : Z) : sample z ⟨w z,ht z⟩ = view z x := by
        funext t
        exact (congrArg (read t.val.1 t.val.2) (congrArg w t.property.symm)).trans
          (hy t.val.1 t.val.2).symm
      have hu : x ∈ U := (mem x).mpr fun z => ⟨_,hx z⟩
      refine ⟨⟨x,hu⟩,funext fun z => ?_⟩
      exact congrArg Subtype.val (inj z ((hd z ⟨x,hu⟩).trans (hx z).symm))
  · intro x y h
    apply Subtype.ext
    refine PiLp.ext (fun i => sep i _ _ ?_)
    intro a
    exact (hread x i a).trans ((congrArg (read i a) (congrFun h (q i a))).trans
      (hread y i a).symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open scoped ContDiff Manifold
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter AN EL DM MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {I : Context} (g : G I) (p : g.D.P)


abbrev Row (I : Context) := Fin 2 × Component I
abbrev Vec (I : Context) := Row I → ℝ
abbrev Val (I : Context) := ℂ →ₗ[ℝ] I.V
abbrev Sec := g.D.Riem p → Val I
abbrev Port (a : Patch g) := ↥(AtlasFamilyFibresPieces.inner g p a)

def asForm : Sec g p →ₗ[ℝ] g.Form p where
  toFun w z := ⇑(w z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem asForm_inj : Function.Injective (asForm g p) := by
  intro w w' e
  exact funext fun z => LinearMap.ext (fun v => congrFun (congrFun e z) v)

def admiss (z : g.D.Riem p) : Submodule ℝ (Val I) where
  carrier := {l |
    (((g.D.norm p).ν z).val ∉ g.D.reg → l = 0) ∧
    ∀ v : ℂ, l (Complex.I * v) = -I.J.ac.endo (g.u p ((g.D.norm p).ν z)) (l v)}
  zero_mem' := ⟨fun _ => rfl, fun _ => by simp⟩
  add_mem' := by
    intro l m hl hm
    refine ⟨fun h => by rw [hl.1 h,hm.1 h,add_zero],fun v => ?_⟩
    simp only [LinearMap.add_apply, hl.2 v, hm.2 v, map_add, neg_add]
  smul_mem' := by
    intro c l hl
    refine ⟨fun h => by rw [hl.1 h,smul_zero],fun v => ?_⟩
    simp only [LinearMap.smul_apply, hl.2 v, _root_.map_smul, smul_neg]

def pos (a : Patch g) (y : Port g p a) := lift g p a y.val
def sample (a : Patch g) (y : PlaneCoord) : Val I →ₗ[ℝ] Vec I where
  toFun l i := frame g p a y (l (g.deriv p (lift g p a) y (planeDir i.1))) i.2
  map_add' l m := by ext; simp [map_add]
  map_smul' c l := by ext; simp [_root_.map_smul]

def viewed (w : Sec g p) (a : Patch g) (y : PlaneCoord) : Vec I :=
  sample g p a y (w (lift g p a y))

theorem decomp (u : PlaneCoord) :
    ∑ i : Fin 2, u i • planeDir i = u := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two, planeDir, EuclideanSpace.single_apply]

def Dmap (a : Patch g) (y : PlaneCoord) : PlaneCoord →ₗ[ℝ] ℂ :=
  (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (lift g p a) y).toLinearMap

theorem sample_inj (hg : g.Good) (hp : p ∈ g.D.Ω)
    (a : Patch g) (y : Port g p a) : Function.Injective (sample g p a y.val) := by
  have hs : Function.Surjective (Dmap g p a y.val) := by
    cases a with
    | inl i =>
      have h : y.val ∈ disk 2 := Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) y.property
      exact (((hg.2.1.2 p hp).2.2.2.1 i).2 _ h).2.2
    | inr u =>
      rcases u with ⟨j,b⟩
      have h : y.val ∈ wide (p.1 j) :=
        ⟨by linarith [y.property.2.1], y.property.2.2.imp_right (fun h => by linarith)⟩
      exact ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 _ h).2.2.1.2
  intro l m he
  have eq (i : Fin 2) :
      l (Dmap g p a y.val (planeDir i)) = m (Dmap g p a y.val (planeDir i)) :=
    (frame g p a y.val).injective (funext fun j => congrFun he (i,j))
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := hs v
  rw [← decomp u]
  simp only [map_sum,_root_.map_smul,eq]

def RegularCover : Prop := ∀ z : g.D.Riem p, ((g.D.norm p).ν z).val ∈ g.D.reg →
    ∃ b, ∃ y ∈ AtlasFamilyFibresPieces.inner g p b, lift g p b y = z

theorem determination (hg : g.Good) (hp : p ∈ g.D.Ω) (hc : RegularCover g p)
    (z : g.D.Riem p) (l m : admiss g p z)
    (h : ∀ a, ∀ y : Port g p a, pos g p a y = z →
      sample g p a y.val l.val = sample g p a y.val m.val) : l = m := by
  apply Subtype.ext
  by_cases hz : ((g.D.norm p).ν z).val ∈ g.D.reg
  · obtain ⟨a,y,hy,e⟩ := hc z hz
    exact sample_inj g p hg hp a ⟨y,hy⟩ (h a ⟨y,hy⟩ e)
  · exact (l.property.1 hz).trans (m.property.1 hz).symm

theorem jacobian (w : Sec g p) (a b : Patch g) (y : PlaneCoord)
    (Φ : PlaneCoord → PlaneCoord) (M : PlaneCoord → Matrix (Component I) (Component I) ℝ)
    (hl : lift g p a y = lift g p b (Φ y))
    (hf : ∀ v, frame g p a y v = (M y).mulVec (frame g p b (Φ y) v))
    (hd : ∀ v, g.deriv p (lift g p a) y v =
      g.deriv p (lift g p b) (Φ y) (fderiv ℝ Φ y v)) :
    viewed g p w a y = (formMatrix (I := I) Φ M y).mulVec (viewed g p w b (Φ y)) := by
  funext i
  change frame g p a y (w (lift g p a y)
    (g.deriv p (lift g p a) y (planeDir i.1))) i.2 = _
  rw [hl, hf, hd]
  let v := fderiv ℝ Φ y (planeDir i.1)
  change (M y).mulVec (frame g p b (Φ y) (w (lift g p b (Φ y))
    (Dmap g p b (Φ y) v))) i.2 = _
  rw [← decomp v]
  simp only [map_sum,_root_.map_smul,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,Fintype.sum_prod_type,formMatrix,Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  change M y i.2 l * (v j * viewed g p w b (Φ y) (j,l)) =
    v j * M y i.2 l * viewed g p w b (Φ y) (j,l)
  ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {I : Context} (g : G I) (p : g.D.P)


def localSq : Patch g → (PlaneCoord → Vec I) → Vec I → ℝ → Prop
  | .inl _ => InnerSq (g.D.k - 1)
  | .inr (j,b) =>
    if p.1 j = 0 then OpenPiece false (g.D.k-1) g.D.δ .bubbleEnd
    else if b then OpenPiece false (g.D.k-1) g.D.δ (.bubbleNeck (length (p.1 j)))
    else fun _ c r => c = 0 ∧ r = 0

def energy (a : Patch g) (w : Sec g p) (r : ℝ) := localSq g p a (viewed g p w a) 0 r

def interior := sumEnergy (admiss g p) (energy g p)

theorem local_zero (a : Patch g) (u : PlaneCoord → Vec I) (c : Vec I) (r : ℝ)
    (h : localSq g p a u c r) : c = 0 := by
  cases a with
  | inl i => exact h.1
  | inr u =>
    rcases u with ⟨j,b⟩
    simp only [localSq] at h
    split at h
    · exact h.2.2.1
    · split at h
      · exact h.2.2.1
      · exact h.1

theorem local_exists (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces) (a : Patch g) :
    Realization (AtlasFamilyFibresPieces.inner g p a) (localSq g p a) := by
  have hd := hg.1.2.2.2.2.2.2.2.2
  have h := ha (Row I) (g.D.k-1) (by have := hd.1; omega)
  cases a with
  | inl i => exact h.1
  | inr u =>
    rcases u with ⟨j,b⟩
    have hn := h.2.1 false g.D.δ hd.2.1
    by_cases hx : p.1 j = 0
    · have he : AtlasFamilyFibresPieces.inner g p (.inr (j,b)) = PieceKind.bubbleEnd.region.strip := by
        ext y
        simp [AtlasFamilyFibresPieces.inner, hx, PieceKind.region, CylinderRegion.strip]
      rw [he, localSq, if_pos hx]
      exact hn.1
    · cases b with
      | true =>
        have he : AtlasFamilyFibresPieces.inner g p (.inr (j,true)) =
            (PieceKind.bubbleNeck (length (p.1 j))).region.strip := by
          ext y
          simp [AtlasFamilyFibresPieces.inner, hx, PieceKind.region, CylinderRegion.strip]
        rw [he, localSq, if_neg hx]
        exact hn.2 _ (lt_trans (by norm_num) (((hg.2.2.1.2 p hp).2.2 j).1 hx))
      | false =>
        have he : AtlasFamilyFibresPieces.inner g p (.inr (j,false)) = ∅ := by
          ext y
          simp [AtlasFamilyFibresPieces.inner, hx]
        rw [he, localSq, if_neg hx]
        refine ⟨Fin 0 → ℝ, inferInstance, inferInstance, inferInstance, fun _ => 0, 0, ?_, ?_⟩
        · intro f c r
          change (c = 0 ∧ r = 0) ↔ _
          constructor
          · rintro ⟨rfl,rfl⟩
            exact ⟨0, by simp, rfl, by rw [norm_zero]; norm_num⟩
          · rintro ⟨x,_,rfl,rfl⟩
            have h0 : x = 0 := Subsingleton.elim _ _
            simp [h0]
        · exact fun _ _ _ _ => Subsingleton.elim _ _

theorem slotModel (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces) (a : Patch g) :
    LocalModel (pos g p a) (fun y => sample g p a y.val) (energy g p a) := by
  obtain ⟨B,n,s,t,ev,m,law,sep⟩ := local_exists g p hg hp ha a
  have mode (x : B) : m x = 0 :=
    local_zero g p a _ _ _ ((law (fun z => ev z x) (m x) (‖x‖ ^ 2)).2
      ⟨x, fun _ _ => rfl, rfl, rfl⟩)
  refine ⟨{X := B},fun y => ev y.val,?_,?_,?_⟩
  · intro x y h
    exact sep x y (fun z hz => h ⟨z,hz⟩) ((mode x).trans (mode y).symm)
  · intro w r hw
    obtain ⟨x,hx,_,_⟩ := (law _ _ _).mp hw
    exact ⟨x, fun y => (hx y.property).symm⟩
  · intro w x hx
    exact (law _ _ _).mpr ⟨x,fun y hy => (hx ⟨y,hy⟩).symm,mode x,rfl⟩

theorem interiorExists (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces) (hc : RegularCover g p) :
    ∃ (B : Ban) (f : B.X →ₗ[ℝ] Sec g p), Realizes (interior g p) B f := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  exact glue (pos g p) (fun a y => sample g p a y.val) (admiss g p) (energy g p)
    (determination g p hg hp hc) (slotModel g p hg hp ha)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {I : Context} (g : G I) (p : g.D.P)

/- Restriction and replacement of the compact jet use the same local argument
as the SOURCE proof draft. -/
/-- Restrict a chart change over any open target neighbourhood in the old
coordinates. This keeps the new-chart domain open and the two maps inverse. -/
theorem Transition.restrictOpen {U W V : Set PlaneCoord} {Φ Ψ : PlaneCoord → PlaneCoord}
    (h : Transition W V Φ Ψ) (ho : IsOpen U) :
    Transition (W ∩ U) (V ∩ Ψ ⁻¹' U) Φ Ψ := by
  obtain ⟨hW, hV, hΦ, hΨ, hl, hr, dΦ, dΨ⟩ := h
  refine ⟨hW.inter ho, dΨ.continuousOn.isOpen_inter_preimage hV ho, ?_, ?_, ?_, ?_,
    dΦ.mono inter_subset_left, dΨ.mono inter_subset_left⟩
  · intro y hy
    exact ⟨hΦ hy.1, show Ψ (Φ y) ∈ U by rw [hl hy.1]; exact hy.2⟩
  · intro y hy
    exact ⟨hΨ hy.1, hy.2⟩
  · exact fun _ hx => hl hx.1
  · exact fun _ hx => hr hx.1
variable {ι : Type} [Fintype ι]

open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces

private theorem supportIntegral {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) {g : PlaneCoord → ℝ} (hg : ∀ x, x ∉ U → g x = 0) :
    (∫ x in V, g x) = ∫ x in U, g x := by
  rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem (h hx)]
  · rw [indicator_of_not_mem hx]
    by_cases hx' : x ∈ V
    · rw [indicator_of_mem hx', hg x hx]
    · rw [indicator_of_not_mem hx']

private theorem restrictWeak {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (hf : chartWeakDeriv V v f g) :
    chartWeakDeriv U v f g := by
  refine ⟨hf.1.mono_set h, hf.2.1.mono_set h, fun φ hφ => ?_⟩
  have hF := hf.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩
  have out : ∀ x, x ∉ U → x ∉ tsupport φ := fun x hx ht => hx (hφ.2.2 ht)
  have h1 : (∫ y in V, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v := by
    apply supportIntegral hU hV h
    intro y hy
    have hd : fderiv ℝ φ y = 0 := by
      by_contra hn
      exact out y hy (support_fderiv_subset ℝ hn)
    simp only [hd, ContinuousLinearMap.zero_apply, mul_zero]
  have h2 : (∫ y in V, g y * φ y) = ∫ y in U, g y * φ y := by
    apply supportIntegral hU hV h
    intro y hy
    rw [image_eq_zero_of_nmem_tsupport (out y hy), mul_zero]
  rwa [h1, h2] at hF

theorem restrictWord {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) {Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ}
    {w : List (Fin 2)} {f g : PlaneCoord → ι → ℝ} (hf : chartWeakCovWord V Γ w f g) :
    chartWeakCovWord U Γ w f g := by
  induction w generalizing g with
  | nil => exact Eventually.filter_mono (ae_mono (Measure.restrict_mono h le_rfl)) hf
  | cons d w ih =>
    rw [chartWeakCovWord] at hf ⊢
    obtain ⟨k, hk, l, hl, he⟩ := hf
    exact ⟨k, ih hk, l, fun i => restrictWeak hU hV h (hl i),
      Eventually.filter_mono (ae_mono (Measure.restrict_mono h le_rfl)) he⟩

theorem restrictDisk {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ} (hf : CompactSq k f r) :
    InnerSq k f 0 r := by
  have h : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  obtain ⟨hc, J, hJ, hN⟩ := hf
  exact ⟨rfl, hc.mono h, J, fun w hw => restrictWord Metric.isOpen_ball Metric.isOpen_ball h (hJ w hw), hN⟩

theorem keepDiskIntegral {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ}
    (hf : ContinuousOn f (disk 2))
    (h : InnerSq k f 0 r)
    (extend : ∀ J, HasCovJet (disk 1) 0 k f J →
      ∃ J', HasCovJet (disk 2) 0 k f J' ∧ ∀ w, w.length ≤ k → EqOn (J' w) (J w) (disk 1)) :
    CompactSq k f r := by
  classical
  obtain ⟨_, _, J, hJ, hN⟩ := h
  obtain ⟨K, hK, he⟩ := extend J hJ
  let H : List (Fin 2) → PlaneCoord → ι → ℝ := fun w => if w.length ≤ k then K w else J w
  have hH : HasCovJet (disk 2) 0 k f H := by
    intro w hw
    simpa only [H, if_pos hw] using hK w hw
  refine ⟨hf, H, hH, ?_⟩
  have eq : ∀ y ∈ disk 1, pieceJets 0 f H y = pieceJets 0 f J y := by
    intro y hy
    have ew (w : List (Fin 2)) : H w y = J w y := by
      by_cases h : w.length ≤ k
      · simpa only [H, if_pos h] using he w h hy
      · simp only [H, if_neg h]
    funext j
    cases j with
    | zero => rfl
    | succ j => simp only [pieceJets, covTensorNormSq, ew]
  have ae : pieceJets 0 f H =ᵐ[volume.restrict (disk 1)] pieceJets 0 f J :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (Eventually.of_forall eq)
  have ae' : weightedIntegrand k 0 (fun _ => 0) (pieceJets 0 f H)
      =ᵐ[volume.restrict (disk 1)] weightedIntegrand k 0 (fun _ => 0) (pieceJets 0 f J) := by
    filter_upwards [ae] with y hy
    unfold weightedIntegrand
    rw [hy]
  exact ⟨(integrable_congr ae').mpr hN.1, hN.2.trans (congrArg (0 + ·) (integral_congr_ae ae'.symm))⟩
theorem sobolev_restrict {ι : Type} {V W : Set PlaneCoord} {k : ℕ}
    {h : PlaneCoord → ι → ℝ} (hs : IsChartSobolevLocVec W k 2 h) (hV : V ⊆ W) :
    IsChartSobolevLocVec V k 2 h :=
  fun i U hU hr => hs i U hU ⟨hr.1, hr.2.trans hV⟩


theorem innerRegular (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : Sec g p) (a : Patch g → ℝ) (h : ∀ i, energy g p i w (a i))
    (b : Patch g) (z : PlaneCoord) (hz : z ∈ AtlasFamilyFibresPieces.inner g p b) :
    ContinuousOn (viewed g p w b) (AtlasFamilyFibresPieces.inner g p b) ∧
    IsChartSobolevLocVec (AtlasFamilyFibresPieces.inner g p b) (g.D.k-1) 2 (viewed g p w b) := by
  have hd := hg.1.2.2.2.2.2.2.2.2
  have hs := ha (Row I) (g.D.k-1) (by have := hd.1; omega)
  have hu := h b
  cases b with
  | inl i => exact ⟨hu.2.1, hs.2.2.1 _ _ _ hu⟩
  | inr t =>
    rcases t with ⟨j,b⟩
    have he := hs.2.2.2.1 false g.D.δ hd.2.1
    by_cases hx : p.1 j = 0
    · rw [energy,localSq,if_pos hx] at hu
      have hm : AtlasFamilyFibresPieces.inner g p (.inr (j,b)) ⊆ PieceKind.bubbleEnd.region.strip :=
        fun _ hy => hy.2.1
      exact ⟨hu.1.mono hm, sobolev_restrict (he _ (Or.inl rfl) _ _ _ hu) hm⟩
    · have hb : b = true := hz.1.resolve_left hx
      subst b
      rw [energy, localSq, if_neg hx, if_pos rfl] at hu
      have hm : AtlasFamilyFibresPieces.inner g p (.inr (j,true)) ⊆
          (PieceKind.bubbleNeck (length (p.1 j))).region.strip :=
        fun _ hy => ⟨hy.2.1, hy.2.2.resolve_left hx⟩
      have hL : 0 < length (p.1 j) :=
        lt_trans (by norm_num) (((hg.2.2.1.2 p hp).2.2 j).1 hx)
      exact ⟨hu.1.mono hm, sobolev_restrict (he _ (Or.inr ⟨_,hL,rfl⟩) _ _ _ hu) hm⟩

def LocalChanges : Prop :=
  ∀ a, ∀ z ∈ buffer g p a, ∃ b, Changes g p a b z

theorem readChange (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : Sec g p) (a : Patch g → ℝ) (h : ∀ i, energy g p i w (a i))
    (hc : LocalChanges g p)
    (b : Patch g) (z : PlaneCoord) (hz : z ∈ buffer g p b) :
    ∃ (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord)
      (M : PlaneCoord → Matrix (Row I) (Row I) ℝ) (u : PlaneCoord → Vec I),
      z ∈ W ∧ Transition W V Φ Ψ ∧
      ContDiffOn ℝ ∞ (fun y i j => M y i j) W ∧ ContinuousOn u V ∧
      IsChartSobolevLocVec V (g.D.k-1) 2 u ∧
      EqOn (viewed g p w b) (fun y => (M y).mulVec (u (Φ y))) W := by
  obtain ⟨c,W,V,Φ,Ψ,M,hz',hV,htr,_,hM,hG⟩ := hc b z hz
  obtain ⟨hcont,hs⟩ := innerRegular g p hg hp ha w a h c (Φ z) (hV (htr.2.2.1 hz'))
  refine ⟨W,V,Φ,Ψ,formMatrix (I := I) Φ M,viewed g p w c,hz',htr,hM,hcont.mono hV,
    sobolev_restrict hs hV,?_⟩
  intro y hy
  exact jacobian g p w b c y Φ M (hG y hy).1 (hG y hy).2.1 (hG y hy).2.2

theorem continuousBuffer (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : Sec g p) (a : Patch g → ℝ) (h : ∀ i, energy g p i w (a i))
    (hc : LocalChanges g p) (b : Patch g) :
    ContinuousOn (viewed g p w b) (buffer g p b) := by
  intro z hz
  obtain ⟨W,V,Φ,Ψ,M,u,hz',ht,hM,hu,_,he⟩ := readChange g p hg hp ha w a h hc b z hz
  have hf : ContinuousOn (fun y => (M y).mulVec (u (Φ y))) W := by
    have hm : ContinuousOn (fun y i j => M y i j) W := hM.continuousOn
    have hcomp : ContinuousOn (fun y => u (Φ y)) W := hu.comp ht.2.2.2.2.2.2.1.continuousOn ht.2.2.1
    apply continuousOn_pi.mpr
    intro i
    change ContinuousOn (fun y => ∑ j, M y i j * u (Φ y) j) W
    exact continuousOn_finset_sum _ fun j _ =>
      (continuousOn_pi.mp (continuousOn_pi.mp hm i) j).mul (continuousOn_pi.mp hcomp j)
  exact ((hf.congr he z hz').continuousAt (ht.1.mem_nhds hz')).continuousWithinAt

theorem restoreDisk (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : Sec g p) (a : Patch g → ℝ) (h : ∀ i, energy g p i w (a i))
    (hc : LocalChanges g p) (i : Fin g.c.m) :
    CompactSq (g.D.k-1) (g.coreForm p (asForm g p w) i) (a (.inl i)) := by
  have hd := hg.1.2.2.2.2.2.2.2.2
  have hs := ha (Row I) (g.D.k-1) (by have := hd.1; omega)
  refine keepDiskIntegral (continuousBuffer g p hg hp ha w a h hc (.inl i)) (h (.inl i)) ?_
  apply hs.2.2.2.2 (disk 2) _ Metric.isOpen_ball _ (disk 1) Metric.isOpen_ball
    (Metric.ball_subset_ball (by norm_num))
  intro z hz
  obtain ⟨W,V,Φ,Ψ,M,u,hz',ht,hM,_,hu,he⟩ := readChange g p hg hp ha w a h hc (.inl i) z hz
  exact ⟨W ∩ disk 2, V ∩ Ψ ⁻¹' disk 2, Φ, Ψ, M, u, ⟨hz',hz⟩, inter_subset_right,
    Transition.restrictOpen ht Metric.isOpen_ball, hM.mono inter_subset_left,
    sobolev_restrict hu inter_subset_left, he.mono inter_subset_left⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {I : Context} (g : G I) (p : g.D.P)


theorem restrictCyl (w : Sec g p) (j : Fin g.D.N) (r : ℝ)
    (hf : CylSq false (g.D.k-1) g.D.δ (p.1 j) (g.neckForm p (asForm g p w) j) 0 r) :
    ∃ x y, energy g p (.inr (j,true)) w x ∧ energy g p (.inr (j,false)) w y ∧ r = x + y := by
  by_cases hx : p.1 j = 0
  · simp only [CylSq, energy, localSq, OpenPiece, if_pos hx, ↓reduceIte] at hf ⊢
    obtain ⟨x,y,⟨hc,ht⟩,⟨hd,hu⟩,hr⟩ := hf
    have hs : PieceKind.bubbleEnd.region.strip ⊆ {y | valid (p.1 j) (y 1)} :=
      fun _ hy => ⟨le_of_lt hy, Or.inl hx⟩
    exact ⟨x,y,⟨hc.mono hs,ht⟩,⟨hd.mono hs,hu⟩,hr⟩
  · simp only [CylSq, energy, localSq, if_neg hx, ↓reduceIte] at hf ⊢
    obtain ⟨c,hc,ht,h0,hn⟩ := hf
    subst c
    have hs : (PieceKind.bubbleNeck (length (p.1 j))).region.strip ⊆ {y | valid (p.1 j) (y 1)} := by
      intro y hy
      change 0 < y 1 ∧ y 1 < 6 * length (p.1 j) at hy
      exact ⟨hy.1.le, Or.inr hy.2.le⟩
    exact ⟨r,0,⟨hc.mono hs,ht,rfl,hn⟩,⟨rfl,rfl⟩,(add_zero r).symm⟩

theorem toInterior (w : Sec g p) (r : ℝ) (h : g.TargetSq p (asForm g p w) r) :
    interior g p w r := by
  obtain ⟨ht,a,b,hc,hn,hr⟩ := h
  choose x y hx hy he using fun j => restrictCyl g p w j _ (hn j)
  let u : Patch g → ℝ := Sum.elim a (fun t => if t.2 then x t.1 else y t.1)
  refine ⟨fun z => ⟨fun hz => LinearMap.ext (fun v => congrFun ((ht z).2.1 hz) v), (ht z).2.2⟩,
    u, ?_, ?_⟩
  · rintro (i|⟨j,_|_⟩)
    · exact restrictDisk (hc i)
    · exact hy j
    · exact hx j
  · rw [hr, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, he, u, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]

theorem restoreCyl (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : Sec g p) (a : Patch g → ℝ) (h : ∀ i, energy g p i w (a i))
    (hc : LocalChanges g p) (j : Fin g.D.N) :
    CylSq false (g.D.k-1) g.D.δ (p.1 j) (g.neckForm p (asForm g p w) j) 0
      (a (.inr (j,true)) + a (.inr (j,false))) := by
  have t := h (.inr (j,true))
  have s := h (.inr (j,false))
  have c (b : Bool) := continuousBuffer g p hg hp ha w a h hc (.inr (j,b))
  by_cases hx : p.1 j = 0
  · simp only [energy,localSq,OpenPiece,if_pos hx,↓reduceIte] at t s
    simp only [CylSq, if_pos hx]
    exact ⟨_,_,⟨c true,t.2⟩,⟨c false,s.2⟩,rfl⟩
  · simp only [energy,localSq,if_neg hx,↓reduceIte] at t s
    simp only [CylSq, if_neg hx, s.2, add_zero]
    exact ⟨0,c true,t.2⟩

theorem fromInterior (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (hc : LocalChanges g p) (w : Sec g p) (r : ℝ) (h : interior g p w r) :
    g.TargetSq p (asForm g p w) r := by
  obtain ⟨ht,a,h,he⟩ := h
  refine ⟨fun z => ⟨⟨w z,rfl⟩, ?_, (ht z).2⟩, fun i => a (.inl i),
    fun j => a (.inr (j,true)) + a (.inr (j,false)),
    restoreDisk g p hg hp ha w a h hc, restoreCyl g p hg hp ha w a h hc, ?_⟩
  · intro hz
    change ⇑(w z) = (0 : ℂ → I.V)
    rw [(ht z).1 hz]
    rfl
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at he
    simpa only [Fintype.sum_bool] using he

theorem Basic.proved : Pieces → ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.Cover →
    TargetSpacesExist := by
  classical
  intro ha hc I g hg
  have h : ∀ p, ∃ (B : Ban) (f : B.X →ₗ[ℝ] Sec g p),
      (p ∈ g.D.Ω ∧ RegularCover g p) → Realizes (interior g p) B f := by
    intro p
    by_cases h : p ∈ g.D.Ω ∧ RegularCover g p
    · obtain ⟨B,f,hf⟩ := interiorExists g p hg h.1 ha h.2
      exact ⟨B,f,fun _ => hf⟩
    · exact ⟨{X := ℝ},0,fun h' => (h h').elim⟩
  choose B f hf using h
  let T : TargetFiberSpaces g :=
    { H := fun p => (B p).X
      form := fun p => (asForm g p).comp (f p) }
  refine ⟨T, ?_⟩
  filter_upwards [hc I g hg] with p hp
  obtain ⟨hr,hn,hi⟩ := hf p ⟨hp.1,hp.2.1⟩
  have sq := fun x => fromInterior g p hg hp.1 ha hp.2.2 (f p x) _ (hn x)
  refine ⟨?_,sq,(asForm_inj g p).comp hi⟩
  intro w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,sq x⟩
  · rintro ⟨r,hw⟩
    choose l hl using fun z => (hw.1 z).1
    have he : w = asForm g p l := funext hl
    rw [he] at hw ⊢
    obtain ⟨x,hx⟩ := (hr l).mpr ⟨r,toInterior g p l r hw⟩
    exact ⟨x,congrArg (asForm g p) hx⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble

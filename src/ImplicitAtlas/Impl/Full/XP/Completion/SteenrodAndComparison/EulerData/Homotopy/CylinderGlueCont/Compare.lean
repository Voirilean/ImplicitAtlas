import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Continuity

/-! Comparison of two chart relations along a family of product structures.  Everything here is
stated for an abstract obstruction space `W` and an abstract parameter space `D`; no atlas
appears. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle Metric
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointMap_comp pointMap_bijective mapsTo_punctured
  pointCrossLocalIso pointCross_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply orientPoint orientPoint_apply orientPoint_comp rankOne_model
    pointMap_homotopy pointMap_id pointMap_congr linear_punctured)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (relH translate_class pointMap_eq_derivative transition_deriv orientationMap_bijective
    cross_left_inj relCast_injective pointMap_castH)

theorem continuous_single0 : Continuous fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t := by
  refine (continuous_id.smul continuous_const :
    Continuous fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).congr fun t => ?_
  ext i
  rw [Subsingleton.elim i 0]
  simp [EuclideanSpace.single_apply]

theorem single0_sub (a b : ℝ) : EuclideanSpace.single (0 : Fin 1) a -
    EuclideanSpace.single (0 : Fin 1) b = EuclideanSpace.single (0 : Fin 1) (a - b) := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [EuclideanSpace.single_apply]

theorem single0_zero : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [EuclideanSpace.single_apply]

theorem single0_injective :
    Function.Injective fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t := by
  intro a b h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simpa [EuclideanSpace.single_apply] using h1

theorem relCast_self {R : Type} [CommRing R] {M : ModuleCat R} (h : M = M) (x : M) :
    HA.relCast R h x = x := rfl

/-- Rewrites the input of the frame relation from point classes to orientation lines. -/
theorem to_frame_input {R : Type} [CommRing R] (l : HA.RelativeShuffleLeibniz R) {Y U : Type}
    [TopologicalSpace Y] [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] (r q : ℕ) (y : Y)
    (L : U ≃L[ℝ] VFC.Rn r) (ε : vectorOrientation R r U) (x : HA.pointH R y q)
    (P : HA.pointH R ((0 : VFC.Rn r), y) (r + q))
    (h : P = HA.pointCross R l (0 : VFC.Rn r) y r q (orientPoint R r L ε ⊗ₜ[R] x)) :
    P = HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) (rfl : r + q = r + q))
      (HA.pointCross R l (0 : VFC.Rn r) y r q
        (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r)) (orientationMap R r L ε) ⊗ₜ[R] x)) := by
  rw [h, orientPoint_apply]
  rfl

variable (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
  {B : Type} [TopologicalSpace B] [T2Space B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {W : Type} [AddCommGroup W] [TopologicalSpace W] [TopologicalAddGroup W] [T2Space W]
  {D : Type} [TopologicalSpace D] [T2Space D]

/-- The class `b2` at `p00` is carried by the chart of the family `θ` centred at `z` to the
class `T`, after shrinking to a neighbourhood of `p00`. -/
def ChartRel (k : ℕ) (p00 : D) (b2 : HA.pointH R p00 k)
    (θ : D → (B × Set.Icc (0 : ℝ) 1) × W) (z : B × Set.Icc (0 : ℝ) 1)
    (T : HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k) : Prop :=
  ∃ (O : Opens D) (h0O : p00 ∈ O) (b' : HA.pointH R (⟨p00, h0O⟩ : O) k),
    (∀ hm, HA.pointMap R (⟨p00, h0O⟩ : O) p00 k ⟨Subtype.val, continuous_subtype_val⟩ hm b' =
      b2) ∧
    (∀ q : O, (θ q.val).1.1 ∈ (chartAt (VFC.Rn n) z.1).source) ∧
    ∀ (χz : C(O, (VFC.Rn n × VFC.Rn 1) × W)),
      (∀ q : O, χz q = ((chartAt (VFC.Rn n) z.1 (θ q.val).1.1 - chartAt (VFC.Rn n) z.1 z.1,
          EuclideanSpace.single (0 : Fin 1) (((θ q.val).1.2 : ℝ) - (z.2 : ℝ))), (θ q.val).2)) →
      ∀ hm : Set.MapsTo χz {(⟨p00, h0O⟩ : O)}ᶜ
          {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W))}ᶜ,
        HA.pointMap R (⟨p00, h0O⟩ : O) (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k χz hm b' = T

theorem ChartRel.intro {k : ℕ} {p00 : D} {b2 : HA.pointH R p00 k}
    {θ : D → (B × Set.Icc (0 : ℝ) 1) × W} {z : B × Set.Icc (0 : ℝ) 1}
    {T : HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k}
    (O : Opens D) (h0O : p00 ∈ O) (b' : HA.pointH R (⟨p00, h0O⟩ : O) k)
    (h1 : ∀ hm, HA.pointMap R (⟨p00, h0O⟩ : O) p00 k ⟨Subtype.val, continuous_subtype_val⟩ hm
      b' = b2)
    (h2 : ∀ q : O, (θ q.val).1.1 ∈ (chartAt (VFC.Rn n) z.1).source)
    (h3 : ∀ (χz : C(O, (VFC.Rn n × VFC.Rn 1) × W)),
      (∀ q : O, χz q = ((chartAt (VFC.Rn n) z.1 (θ q.val).1.1 - chartAt (VFC.Rn n) z.1 z.1,
          EuclideanSpace.single (0 : Fin 1) (((θ q.val).1.2 : ℝ) - (z.2 : ℝ))), (θ q.val).2)) →
      ∀ hm : Set.MapsTo χz {(⟨p00, h0O⟩ : O)}ᶜ
          {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W))}ᶜ,
        HA.pointMap R (⟨p00, h0O⟩ : O) (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k χz hm b' = T) :
    ChartRel R k p00 b2 θ z T :=
  ⟨O, h0O, b', h1, h2, h3⟩

/-- The chart relation of a product structure follows from a local frame relation: after
shrinking to the preimage of the chart domain, the chart map is injective and the class moves
along the inclusion.  Everything is abstract in the two factors `F`, `Y` of the product
structure. -/
theorem chartRel_of_local {F Y : Type} [TopologicalSpace F] [T2Space F] [TopologicalSpace Y]
    [T2Space Y] (k : ℕ) (p00 : D) (b2 : HA.pointH R p00 k) (z : B × Set.Icc (0 : ℝ) 1)
    (y : Y) (f0 : F) (M1 : Opens (F × Y)) (ψ : C(M1, (B × Set.Icc (0 : ℝ) 1) × W))
    (hψ : Function.Injective ψ)
    (h0ψ : ∀ m : M1, m.val = (f0, y) → ψ m = (z, 0))
    (Λ1 : C(D, M1)) (hΛinj : Function.Injective Λ1) (hΛ0 : (Λ1 p00).val = (f0, y))
    (c : HA.pointH R ((f0, y) : F × Y) k)
    (hb : ∀ m : Set.MapsTo (fun q => (Λ1 q).val) {p00}ᶜ {((f0, y) : F × Y)}ᶜ,
      HA.pointMap R p00 (f0, y) k
        ⟨fun q => (Λ1 q).val, continuous_subtype_val.comp Λ1.continuous⟩ m b2 = c)
    (T : HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k)
    (hframe : ∀ (M : Opens (F × Y)) (h0M : (f0, y) ∈ M) (j : C(M, M1))
      (_hj : ∀ m : M, (j m).val = m.val) (_hjo : Topology.IsOpenEmbedding j)
      (_hjsrc : ∀ m : M, (ψ (j m)).1.1 ∈ (chartAt (VFC.Rn n) z.1).source)
      (ιM : C(M, F × Y)) (_hιM : ∀ m : M, ιM m = m.val)
      (χ : C(M, (VFC.Rn n × VFC.Rn 1) × W))
      (_hχ : ∀ m : M, χ m =
        ((chartAt (VFC.Rn n) z.1 (ψ (j m)).1.1 - chartAt (VFC.Rn n) z.1 z.1,
          EuclideanSpace.single (0 : Fin 1) (((ψ (j m)).1.2 : ℝ) - (z.2 : ℝ))), (ψ (j m)).2))
      (mι : Set.MapsTo ιM {(⟨(f0, y), h0M⟩ : M)}ᶜ {((f0, y) : F × Y)}ᶜ)
      (mχ : Set.MapsTo χ {(⟨(f0, y), h0M⟩ : M)}ᶜ
        {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W))}ᶜ)
      (a : HA.pointH R (⟨(f0, y), h0M⟩ : M) k),
      HA.pointMap R (⟨(f0, y), h0M⟩ : M) (f0, y) k ιM mι a = c →
      HA.pointMap R (⟨(f0, y), h0M⟩ : M) (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k χ mχ a =
        T) :
    ChartRel R k p00 b2 (fun q => ψ (Λ1 q)) z T := by
  classical
  have hM0 : (f0, y) ∈ M1 := hΛ0 ▸ (Λ1 p00).2
  let cz := chartAt (VFC.Rn n) z.1
  let Mz : Opens (F × Y) :=
    ⟨Subtype.val '' (ψ ⁻¹' (Prod.fst ⁻¹' (Prod.fst ⁻¹' cz.source))),
      M1.2.isOpenMap_subtype_val _
        (cz.open_source.preimage (continuous_fst.comp (continuous_fst.comp ψ.continuous)))⟩
  have hle : (Mz : Set (F × Y)) ⊆ M1 := by
    rintro q ⟨m0, -, rfl⟩
    exact m0.2
  let j : C(Mz, M1) := ⟨Set.inclusion hle, continuous_inclusion hle⟩
  have hjo : Topology.IsOpenEmbedding j :=
    TopologicalSpace.Opens.isOpenEmbedding_of_le (U := Mz) (V := M1) hle
  have hjsrc : ∀ q : Mz, (ψ (j q)).1.1 ∈ cz.source := by
    intro q
    obtain ⟨m0, h1, h2⟩ := q.2
    have : j q = m0 := Subtype.ext h2.symm
    rw [this]
    exact h1
  have h0z : (f0, y) ∈ Mz := by
    refine ⟨⟨_, hM0⟩, ?_, rfl⟩
    show (ψ ⟨_, hM0⟩).1.1 ∈ cz.source
    rw [h0ψ ⟨_, hM0⟩ rfl]
    exact mem_chart_source _ z.1
  let O : Opens D := ⟨(fun q => (Λ1 q).val) ⁻¹' Mz,
    Mz.2.preimage (continuous_subtype_val.comp Λ1.continuous)⟩
  have h0O : p00 ∈ O := by
    show (Λ1 p00).val ∈ Mz
    rw [hΛ0]
    exact h0z
  obtain ⟨b', hb'⟩ := (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R D
    (O : Set D) O.2 p00 h0O k).2 b2
  have hsrc : ∀ q : O, (ψ (Λ1 q.val)).1.1 ∈ cz.source := by
    intro q
    obtain ⟨m0, h1, h2⟩ := (q.2 : (Λ1 q.val).val ∈ Mz)
    have : Λ1 q.val = m0 := Subtype.ext h2.symm
    rw [this]
    exact h1
  refine ChartRel.intro (R := R) O h0O b' (fun _ => hb') hsrc (fun χz hχz hm => ?_)
  have hc1' : Continuous fun q : Mz => cz (ψ (j q)).1.1 :=
    cz.continuousOn.comp_continuous (continuous_fst.comp (continuous_fst.comp
      (ψ.continuous.comp j.continuous))) fun q => hjsrc q
  have hc2' : Continuous fun q : Mz =>
      EuclideanSpace.single (0 : Fin 1) (((ψ (j q)).1.2 : ℝ) - (z.2 : ℝ)) :=
    continuous_single0.comp ((continuous_subtype_val.comp
      (continuous_snd.comp (continuous_fst.comp (ψ.continuous.comp j.continuous)))).sub
        continuous_const)
  let χ : C(Mz, (VFC.Rn n × VFC.Rn 1) × W) :=
    ⟨fun q => ((cz (ψ (j q)).1.1 - cz z.1,
        EuclideanSpace.single (0 : Fin 1) (((ψ (j q)).1.2 : ℝ) - (z.2 : ℝ))), (ψ (j q)).2),
      ((hc1'.sub continuous_const).prod_mk hc2').prod_mk
        (continuous_snd.comp (ψ.continuous.comp j.continuous))⟩
  let mz : Mz := ⟨_, h0z⟩
  have hχ0 : χ mz = (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) := by
    have h1 : ψ (j mz) = (z, 0) := h0ψ (j mz) rfl
    show ((cz (ψ (j mz)).1.1 - cz z.1, EuclideanSpace.single (0 : Fin 1)
      (((ψ (j mz)).1.2 : ℝ) - (z.2 : ℝ))), (ψ (j mz)).2) = _
    rw [h1]
    exact Prod.ext (Prod.ext (sub_self _)
      ((congrArg (EuclideanSpace.single (0 : Fin 1)) (sub_self _)).trans single0_zero)) rfl
  have hχinj : Function.Injective χ := by
    intro a b h
    have h1 := Prod.ext_iff.1 h
    have h2 := Prod.ext_iff.1 h1.1
    have h3 := sub_left_inj.1 h2.1
    have h4 := sub_left_inj.1 (single0_injective h2.2)
    exact hjo.injective (hψ (Prod.ext (Prod.ext (cz.injOn (hjsrc a) (hjsrc b) h3)
      (Subtype.ext h4)) h1.2))
  let Λz : C(O, Mz) := ⟨fun q => ⟨(Λ1 q.val).val, q.2⟩,
    (continuous_subtype_val.comp (Λ1.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hΛzinj : Function.Injective Λz := by
    intro q q' h
    have h1 := congrArg Subtype.val h
    exact Subtype.ext (hΛinj (Subtype.ext h1))
  have hΛz0 : Λz ⟨p00, h0O⟩ = mz := Subtype.ext hΛ0
  have mΛ := mapsTo_punctured Λz hΛzinj ⟨p00, h0O⟩ mz hΛz0
  let ιM : C(Mz, F × Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have mι := mapsTo_punctured ιM Subtype.val_injective mz ((f0, y) : F × Y) rfl
  have mχ := mapsTo_punctured χ hχinj mz _ hχ0
  let a := HA.pointMap R (⟨p00, h0O⟩ : O) mz k Λz mΛ b'
  let vO : C(O, D) := ⟨Subtype.val, continuous_subtype_val⟩
  have mvO : Set.MapsTo vO {(⟨p00, h0O⟩ : O)}ᶜ {p00}ᶜ :=
    mapsTo_punctured vO Subtype.val_injective _ _ rfl
  let g : C(D, F × Y) := ⟨fun q => (Λ1 q).val, continuous_subtype_val.comp Λ1.continuous⟩
  have mg : Set.MapsTo g {p00}ᶜ {((f0, y) : F × Y)}ᶜ :=
    mapsTo_punctured g (fun a b h => hΛinj (Subtype.ext h)) p00 _ hΛ0
  have hιa : HA.pointMap R mz ((f0, y) : F × Y) k ιM mι a = c := by
    have e1 := pointMap_comp R (⟨p00, h0O⟩ : O) mz ((f0, y) : F × Y) k Λz ιM mΛ mι b'
    have e2 : HA.pointMap R (⟨p00, h0O⟩ : O) ((f0, y) : F × Y) k (ιM.comp Λz) (mι.comp mΛ) b' =
        HA.pointMap R (⟨p00, h0O⟩ : O) ((f0, y) : F × Y) k (g.comp vO) (mg.comp mvO) b' :=
      pointMap_congr R _ _ _ _ _ (fun _ => rfl) _ _ _
    have e3 := pointMap_comp R (⟨p00, h0O⟩ : O) p00 ((f0, y) : F × Y) k vO g mvO mg b'
    refine e1.symm.trans (e2.trans (e3.trans ?_))
    rw [show HA.pointMap R (⟨p00, h0O⟩ : O) p00 k vO mvO b' = b2 from hb']
    exact hb mg
  have hF := hframe Mz h0z j (fun _ => rfl) hjo hjsrc ιM (fun _ => rfl) χ (fun _ => rfl) mι mχ a
    hιa
  have h3 : HA.pointMap R (⟨p00, h0O⟩ : O) (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k χz hm
        b' =
      HA.pointMap R mz (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k χ mχ a := by
    have e1 := pointMap_comp R (⟨p00, h0O⟩ : O) mz
      (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k Λz χ mΛ mχ b'
    refine Eq.trans ?_ e1
    exact pointMap_congr R _ _ _ _ _ (fun q => (hχz q).trans rfl) _ _ _
  exact h3.trans hF

/-- The product of an orientation of the tangent space, the time generator and the obstruction
generator. -/
def modelClass (e : ℕ) {k : ℕ} (h2 : n + 1 + e = k) (ψO : R ≃ₗ[R] HA.pointH R (0 : W) e)
    (eT : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1) (y : B)
    (ky : vectorOrientation R n (TangentFibre n B y)) :
    HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k :=
  castH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) h2
    (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : W) (n + 1) e
      (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
        (orientPoint R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) y).continuousLinearEquivAt ℝ y
            (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) y))
          ky ⊗ₜ[R] eT 1) ⊗ₜ[R]
        ψO 1))

/-- Rewrites the output of the frame relation as a model class. -/
theorem to_modelClass (e : ℕ) {k : ℕ} (h2 : n + 1 + e = k) (ψO : R ≃ₗ[R] HA.pointH R (0 : W) e)
    (eT : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1)
    (heT : eT 1 = HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1))
    (y : B) (ky : vectorOrientation R n (TangentFibre n B y))
    (P : HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k)
    (h : P = HA.relCast R
      (congrArg (HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W))) h2)
      (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : W) (n + 1) e
        (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
            (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
                (orientationMap R n
                  ((trivializationAt (VFC.Rn n) (TangentFibre n B) y).continuousLinearEquivAt ℝ y
                    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) y))
                  ky) ⊗ₜ[R]
              HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) ⊗ₜ[R]
          ψO 1))) :
    P = modelClass R l e h2 ψO eT y ky := by
  rw [h, ← heT, ← orientPoint_apply]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
theorem chartRel_compare (x1 z1 : B × Set.Icc (0 : ℝ) 1) (k e : ℕ) (h2 : n + 1 + e = k)
    (LE : W ≃ₜ VFC.Rn e) (ψO : R ≃ₗ[R] HA.pointH R (0 : W) e)
    (eT : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1)
    (p00 : D) (b2 : HA.pointH R p00 k)
    (H : C(D × unitInterval, (B × Set.Icc (0 : ℝ) 1) × W))
    (hbase : ∀ q, (H q).1.1 ∈ (chartAt (VFC.Rn n) x1.1).source)
    (hinj : ∀ t, Function.Injective fun q => H (q, t))
    (h00 : H (p00, 0) = (x1, 0)) (h01 : H (p00, 1) = (z1, 0))
    (hxe' : x1.1 ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x1.1).baseSet)
    (hze' : z1.1 ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x1.1).baseSet)
    (kx : vectorOrientation R n (TangentFibre n B x1.1))
    (kz : vectorOrientation R n (TangentFibre n B z1.1))
    (hx : ChartRel R k p00 b2 (fun q => H (q, 0)) x1 (modelClass R l e h2 ψO eT x1.1 kx))
    (hz : ChartRel R k p00 b2 (fun q => H (q, 1)) z1 (modelClass R l e h2 ψO eT z1.1 kz)) :
    (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x1.1) x1.1 hxe').hom kx =
      (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x1.1) z1.1 hze').hom
        kz := by
  classical
  let cx := chartAt (VFC.Rn n) x1.1
  have hG1 : Continuous fun q : D × unitInterval => cx (H q).1.1 :=
    cx.continuousOn.comp_continuous (continuous_fst.comp (continuous_fst.comp H.continuous))
      hbase
  have hG2 : Continuous fun q : D × unitInterval =>
      EuclideanSpace.single (0 : Fin 1) (((H q).1.2 : ℝ) - (x1.2 : ℝ)) :=
    continuous_single0.comp ((continuous_subtype_val.comp
      (continuous_snd.comp (continuous_fst.comp H.continuous))).sub continuous_const)
  let G : C(D × unitInterval, (VFC.Rn n × VFC.Rn 1) × W) :=
    ⟨fun q => ((cx (H q).1.1 - cx x1.1,
        EuclideanSpace.single (0 : Fin 1) (((H q).1.2 : ℝ) - (x1.2 : ℝ))), (H q).2),
      ((hG1.sub continuous_const).prod_mk hG2).prod_mk (continuous_snd.comp H.continuous)⟩
  let Φ : unitInterval → C(D, (VFC.Rn n × VFC.Rn 1) × W) := fun t =>
    G.comp ⟨fun q => (q, t), continuous_id.prod_mk continuous_const⟩
  have hΦinj : ∀ t, Function.Injective (Φ t) := by
    intro t a b h
    have h1 := Prod.ext_iff.1 h
    have h2' := Prod.ext_iff.1 h1.1
    have h3 := sub_left_inj.1 h2'.1
    have h4 := sub_left_inj.1 (single0_injective h2'.2)
    apply hinj t
    exact Prod.ext (Prod.ext (cx.injOn (hbase (a, t)) (hbase (b, t)) h3) (Subtype.ext h4)) h1.2
  have hΦ00 : Φ 0 p00 = (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) := by
    show ((cx (H (p00, 0)).1.1 - cx x1.1,
      EuclideanSpace.single (0 : Fin 1) (((H (p00, 0)).1.2 : ℝ) - (x1.2 : ℝ))),
      (H (p00, 0)).2) = _
    rw [h00]
    exact Prod.ext (Prod.ext (sub_self _)
      ((congrArg (EuclideanSpace.single (0 : Fin 1)) (sub_self _)).trans single0_zero)) rfl
  have mΦ0 := mapsTo_punctured (Φ 0) (hΦinj 0) p00 _ hΦ00
  obtain ⟨ηx, hηx⟩ : ∃ ηx : HA.pointH R (0 : VFC.Rn n) n,
      ηx = orientPoint R n
        ((trivializationAt (VFC.Rn n) (TangentFibre n B) x1.1).continuousLinearEquivAt ℝ x1.1
          (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x1.1))
        kx := ⟨_, rfl⟩
  obtain ⟨X0, hX0⟩ : ∃ X0 : HA.pointH R ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (n + 1),
      X0 = HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1 (ηx ⊗ₜ[R] eT 1) := ⟨_, rfl⟩
  have hA : HA.pointMap R p00 (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k (Φ 0) mΦ0 b2 =
      castH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) h2
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : W) (n + 1) e
          (X0 ⊗ₜ[R] ψO 1)) := by
    obtain ⟨O0, h00O, b0', hb0', -, hχ0⟩ := hx
    let vO : C(O0, D) := ⟨Subtype.val, continuous_subtype_val⟩
    have mvO : Set.MapsTo vO {(⟨p00, h00O⟩ : O0)}ᶜ {p00}ᶜ :=
      mapsTo_punctured vO Subtype.val_injective _ _ rfl
    have h := hχ0 ((Φ 0).comp vO) (fun _ => rfl) (mΦ0.comp mvO)
    rw [pointMap_comp R _ p00 _ _ vO (Φ 0) mvO mΦ0,
      show HA.pointMap R (⟨p00, h00O⟩ : O0) p00 k vO mvO b0' = b2 from hb0' mvO] at h
    rw [hX0, hηx]
    exact h
  have hx1s : x1.1 ∈ cx.source := mem_chart_source _ x1.1
  have hzc : z1.1 ∈ cx.source := by
    have h := hbase (p00, 1)
    rwa [h01] at h
  obtain ⟨d1, hd1⟩ : ∃ d1 : VFC.Rn n, d1 = cx z1.1 - cx x1.1 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2 : VFC.Rn 1,
      d2 = EuclideanSpace.single (0 : Fin 1) ((z1.2 : ℝ) - (x1.2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : VFC.Rn n × VFC.Rn 1, dd = (d1, d2) := ⟨_, rfl⟩
  have hdd1 : dd.1 = d1 := by rw [hdd]
  have hdd2 : dd.2 = d2 := by rw [hdd]
  have hΦ10 : Φ 1 p00 = (dd, 0) := by
    show ((cx (H (p00, 1)).1.1 - cx x1.1,
      EuclideanSpace.single (0 : Fin 1) (((H (p00, 1)).1.2 : ℝ) - (x1.2 : ℝ))),
      (H (p00, 1)).2) = _
    rw [h01, hdd, hd1, hd2]
  have mΦ1 := mapsTo_punctured (Φ 1) (hΦinj 1) p00 _ hΦ10
  let T1 : C(VFC.Rn n × VFC.Rn 1, VFC.Rn n × VFC.Rn 1) :=
    ⟨fun a => a + dd, continuous_id.add continuous_const⟩
  have hT10 : T1 ((0 : VFC.Rn n), (0 : VFC.Rn 1)) = dd := zero_add _
  have mT1 := mapsTo_punctured T1 (add_left_injective dd) ((0 : VFC.Rn n), (0 : VFC.Rn 1)) dd hT10
  let T : C((VFC.Rn n × VFC.Rn 1) × W, (VFC.Rn n × VFC.Rn 1) × W) :=
    T1.prodMap (ContinuousMap.id _)
  have mT : Set.MapsTo T {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W))}ᶜ {(dd, (0 : W))}ᶜ :=
    mapsTo_punctured T (Function.Injective.prodMap (add_left_injective dd) Function.injective_id)
      _ _ (Prod.ext hT10 rfl)
  have hhom : HA.pointMap R p00 (dd, (0 : W)) k (Φ 1) mΦ1 b2
      = HA.pointMap R p00 (dd, (0 : W)) k (T.comp (Φ 0)) (mT.comp mΦ0) b2 := by
    let H' : C(D × unitInterval, (VFC.Rn n × VFC.Rn 1) × W) :=
      ⟨fun q => G q - G (p00, q.2) + (dd, 0),
        (G.continuous.sub (G.continuous.comp
          (continuous_const.prod_mk continuous_snd))).add continuous_const⟩
    refine (pointMap_homotopy R p00 (dd, (0 : W)) k (T.comp (Φ 0)) (Φ 1) (mT.comp mΦ0) mΦ1 H'
      (fun q => ?_) (fun q => ?_) (fun q hq t h => ?_) b2).symm
    · show T (Φ 0 q) = G (q, 0) - G (p00, 0) + (dd, 0)
      rw [show G (q, 0) = Φ 0 q from rfl, show G (p00, 0) = Φ 0 p00 from rfl, hΦ00]
      refine Prod.ext ?_ ?_
      · show (Φ 0 q).1 + dd = (Φ 0 q).1 - 0 + dd
        rw [sub_zero]
      · show (Φ 0 q).2 = (Φ 0 q).2 - 0 + 0
        rw [sub_zero, add_zero]
    · show Φ 1 q = G (q, 1) - G (p00, 1) + (dd, 0)
      rw [show G (q, 1) = Φ 1 q from rfl, show G (p00, 1) = Φ 1 p00 from rfl, hΦ10,
        sub_add_cancel]
    · have h1 : G (q, t) - G (p00, t) + (dd, 0) = (dd, 0) := h
      have h3 := sub_eq_zero.1 (add_left_eq_self.1 h1)
      exact hq (hΦinj t h3)
  have hB : HA.pointMap R p00 (dd, (0 : W)) k (Φ 1) mΦ1 b2 =
      castH R (dd, (0 : W)) h2
        (HA.pointCross R l dd (0 : W) (n + 1) e
          (HA.pointMap R ((0 : VFC.Rn n), (0 : VFC.Rn 1)) dd (n + 1) T1 mT1 X0 ⊗ₜ[R] ψO 1)) := by
    have e5 := pointCross_natural R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : W) dd (0 : W) T1
      (ContinuousMap.id _) mT1 (fun _ h => h) mT (n + 1) e X0 (ψO 1)
    rw [pointMap_id] at e5
    rw [hhom, pointMap_comp R p00 _ _ _ (Φ 0) T mΦ0 mT, hA, pointMap_castH]
    exact congrArg (castH R _ h2) e5
  -- push forward through the transition map to the chart at `z1`
  let cz := chartAt (VFC.Rn n) z1.1
  let Ω1 : Opens (VFC.Rn n × VFC.Rn 1) :=
    ⟨(fun a => a.1 + cx x1.1) ⁻¹' (cx.target ∩ cx.symm ⁻¹' cz.source),
      (cx.continuousOn_symm.isOpen_inter_preimage cx.open_target cz.open_source).preimage
        (continuous_fst.add continuous_const)⟩
  have hfst : ∀ q : D × unitInterval, (G q).1.1 + cx x1.1 = cx (H q).1.1 := by
    intro q
    show cx (H q).1.1 - cx x1.1 + cx x1.1 = _
    rw [sub_add_cancel]
  have hd1x : d1 + cx x1.1 = cx z1.1 := by rw [hd1, sub_add_cancel]
  have hd1Ω : dd ∈ Ω1 := by
    show dd.1 + cx x1.1 ∈ cx.target ∩ cx.symm ⁻¹' cz.source
    rw [hdd1, hd1x]
    refine ⟨cx.map_source hzc, ?_⟩
    show cx.symm (cx z1.1) ∈ cz.source
    rw [cx.left_inv hzc]
    exact mem_chart_source _ z1.1
  obtain ⟨O, h0O, b', hb', hsrc, hχz⟩ := hz
  have hfmem : ∀ q : O, (Φ 1 q.val).1 ∈ Ω1 := by
    intro q
    show (G (q.val, 1)).1.1 + cx x1.1 ∈ cx.target ∩ cx.symm ⁻¹' cz.source
    rw [hfst]
    refine ⟨cx.map_source (hbase _), ?_⟩
    show cx.symm (cx (H (q.val, 1)).1.1) ∈ cz.source
    rw [cx.left_inv (hbase _)]
    exact hsrc q
  let fz : C(O, Ω1 × W) :=
    ⟨fun q => (⟨(Φ 1 q.val).1, hfmem q⟩, (Φ 1 q.val).2),
      ((continuous_fst.comp ((Φ 1).continuous.comp continuous_subtype_val)).subtype_mk _).prod_mk
        (continuous_snd.comp ((Φ 1).continuous.comp continuous_subtype_val))⟩
  let pΩ : Ω1 × W := (⟨dd, hd1Ω⟩, 0)
  have hfz0 : fz ⟨p00, h0O⟩ = pΩ :=
    Prod.ext (Subtype.ext (Prod.ext_iff.1 hΦ10).1) (Prod.ext_iff.1 hΦ10).2
  have hfzinj : Function.Injective fz := by
    intro a b h
    have h1 : Φ 1 a.val = Φ 1 b.val :=
      Prod.ext (congrArg (fun t => t.1.val) h) (congrArg (fun t => t.2) h)
    exact Subtype.ext (hΦinj 1 h1)
  have mfz := mapsTo_punctured fz hfzinj ⟨p00, h0O⟩ pΩ hfz0
  let vΩ : C(Ω1, VFC.Rn n × VFC.Rn 1) := ⟨Subtype.val, continuous_subtype_val⟩
  have mvΩ := mapsTo_punctured vΩ Subtype.val_injective (⟨dd, hd1Ω⟩ : Ω1) dd rfl
  let iΩ : C(Ω1 × W, (VFC.Rn n × VFC.Rn 1) × W) := vΩ.prodMap (ContinuousMap.id _)
  have hiΩ : Topology.IsOpenEmbedding iΩ :=
    Ω1.2.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
  have miΩ : Set.MapsTo iΩ {pΩ}ᶜ {(dd, (0 : W))}ᶜ :=
    mapsTo_punctured iΩ hiΩ.injective pΩ _ rfl
  let vO : C(O, D) := ⟨Subtype.val, continuous_subtype_val⟩
  have mvO : Set.MapsTo vO {(⟨p00, h0O⟩ : O)}ᶜ {p00}ᶜ :=
    mapsTo_punctured vO Subtype.val_injective _ _ rfl
  obtain ⟨γ, hγd⟩ : ∃ γ : HA.pointH R pΩ k,
      γ = HA.pointMap R (⟨p00, h0O⟩ : O) pΩ k fz mfz b' := ⟨_, rfl⟩
  have hiγ : HA.pointMap R pΩ (dd, (0 : W)) k iΩ miΩ γ =
      HA.pointMap R p00 (dd, (0 : W)) k (Φ 1) mΦ1 b2 := by
    rw [hγd, ← pointMap_comp R _ pΩ _ _ fz iΩ mfz miΩ]
    have e' : HA.pointMap R (⟨p00, h0O⟩ : O) (dd, (0 : W)) k (iΩ.comp fz) (miΩ.comp mfz) b' =
        HA.pointMap R (⟨p00, h0O⟩ : O) (dd, (0 : W)) k ((Φ 1).comp vO) (mΦ1.comp mvO) b' :=
      pointMap_congr R _ _ _ _ _ (fun _ => rfl) _ _ _
    rw [e', pointMap_comp R _ p00 _ _ vO (Φ 1) mvO mΦ1,
      show HA.pointMap R (⟨p00, h0O⟩ : O) p00 k vO mvO b' = b2 from hb' mvO]
  obtain ⟨η1, hη1⟩ := (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R
    (VFC.Rn n × VFC.Rn 1) (Ω1 : Set (VFC.Rn n × VFC.Rn 1)) Ω1.2 dd hd1Ω (n + 1)).2
    (HA.pointMap R ((0 : VFC.Rn n), (0 : VFC.Rn 1)) dd (n + 1) T1 mT1 X0)
  have hγ : γ = castH R pΩ h2
      (HA.pointCross R l (⟨dd, hd1Ω⟩ : Ω1) (0 : W) (n + 1) e (η1 ⊗ₜ[R] ψO 1)) := by
    apply (pointMap_bijective R iΩ hiΩ pΩ (dd, (0 : W)) rfl k miΩ).1
    have e5 := pointCross_natural R l (⟨dd, hd1Ω⟩ : Ω1) (0 : W) dd (0 : W) vΩ
      (ContinuousMap.id _) mvΩ (fun _ h => h) miΩ (n + 1) e η1 (ψO 1)
    rw [pointMap_id, show HA.pointMap R (⟨dd, hd1Ω⟩ : Ω1) dd (n + 1) vΩ mvΩ η1 =
      HA.pointMap R ((0 : VFC.Rn n), (0 : VFC.Rn 1)) dd (n + 1) T1 mT1 X0 from hη1] at e5
    rw [hiγ, hB, pointMap_castH]
    exact (congrArg (castH R _ h2) e5).symm
  have hg1c : Continuous fun a : Ω1 => cz (cx.symm (a.val.1 + cx x1.1)) :=
    cz.continuousOn.comp_continuous (cx.continuousOn_symm.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).add continuous_const) fun a => a.2.1)
      fun a => a.2.2
  let g1 : C(Ω1, VFC.Rn n × VFC.Rn 1) :=
    ⟨fun a => (cz (cx.symm (a.val.1 + cx x1.1)) - cz z1.1, a.val.2 - d2),
      (hg1c.sub continuous_const).prod_mk
        ((continuous_snd.comp continuous_subtype_val).sub continuous_const)⟩
  have hg1d : g1 ⟨dd, hd1Ω⟩ = ((0 : VFC.Rn n), (0 : VFC.Rn 1)) := by
    show (cz (cx.symm (dd.1 + cx x1.1)) - cz z1.1, dd.2 - d2) = _
    rw [hdd1, hdd2, hd1x, cx.left_inv hzc, sub_self, sub_self]
  have hg1inj : Function.Injective g1 := by
    intro a b h
    have h' := Prod.ext_iff.1 h
    have h1 := sub_left_inj.1 h'.1
    have h3 := cz.injOn a.2.2 b.2.2 h1
    have h4 := cx.symm.injOn a.2.1 b.2.1 h3
    exact Subtype.ext (Prod.ext (add_right_cancel h4) (sub_left_inj.1 h'.2))
  have mg1 := mapsTo_punctured g1 hg1inj (⟨dd, hd1Ω⟩ : Ω1)
    ((0 : VFC.Rn n), (0 : VFC.Rn 1)) hg1d
  let Gm : C(Ω1 × W, (VFC.Rn n × VFC.Rn 1) × W) := g1.prodMap (ContinuousMap.id _)
  have mGm : Set.MapsTo Gm {pΩ}ᶜ {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W))}ᶜ :=
    mapsTo_punctured Gm (Function.Injective.prodMap hg1inj Function.injective_id) pΩ _
      (Prod.ext hg1d rfl)
  have hχzq : ∀ q : O, (Gm.comp fz) q =
      ((cz (H (q.val, 1)).1.1 - cz z1.1,
        EuclideanSpace.single (0 : Fin 1) (((H (q.val, 1)).1.2 : ℝ) - (z1.2 : ℝ))),
        (H (q.val, 1)).2) := by
    intro q
    show ((cz (cx.symm ((G (q.val, 1)).1.1 + cx x1.1)) - cz z1.1,
      EuclideanSpace.single (0 : Fin 1) (((H (q.val, 1)).1.2 : ℝ) - (x1.2 : ℝ)) - d2),
      (H (q.val, 1)).2) = _
    rw [hfst, cx.left_inv (hbase _), hd2, single0_sub, sub_sub_sub_cancel_right]
  have hzr := hχz (Gm.comp fz) hχzq (mGm.comp mfz)
  unfold modelClass at hzr
  rw [pointMap_comp R _ pΩ _ _ fz Gm mfz mGm, ← hγd, hγ, pointMap_castH] at hzr
  have e6 := pointCross_natural R l (⟨dd, hd1Ω⟩ : Ω1) (0 : W)
    ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : W) g1 (ContinuousMap.id _) mg1
    (fun _ h => h) mGm (n + 1) e η1 (ψO 1)
  rw [pointMap_id] at e6
  have hzr' := (congrArg (castH R _ h2) e6).symm.trans hzr
  have L1 : (VFC.Rn n × VFC.Rn 1) ≃L[ℝ] VFC.Rn (n + 1) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin])
  have hηz := cross_left_inj l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : W) (n + 1) e
    L1.toHomeomorph.toPartialHomeomorph LE.toPartialHomeomorph trivial trivial ψO _ _
    ((castH R _ h2).injective hzr')
  -- the transition map acts through its derivative
  obtain ⟨L, hL1, hLd⟩ := transition_deriv x1.1 z1.1 hzc hze'
    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) z1.1)
  let LL : (VFC.Rn n × VFC.Rn 1) ≃L[ℝ] (VFC.Rn n × VFC.Rn 1) :=
    L.prod (ContinuousLinearEquiv.refl ℝ (VFC.Rn 1))
  let Ω2 : Opens (VFC.Rn n × VFC.Rn 1) := ⟨(fun a => a + dd) ⁻¹' Ω1,
    Ω1.2.preimage (continuous_id.add continuous_const)⟩
  have h02 : (0 : VFC.Rn n × VFC.Rn 1) ∈ Ω2 := by
    show 0 + dd ∈ Ω1
    rw [zero_add]
    exact hd1Ω
  let T2 : C(Ω2, Ω1) := ⟨fun a => ⟨a.val + dd, a.2⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩
  have hT2 : Topology.IsOpenEmbedding T2 :=
    (Ω1.2.isOpenEmbedding_subtypeVal.of_comp_iff T2).1
      ((Homeomorph.addRight dd).isOpenEmbedding.comp Ω2.2.isOpenEmbedding_subtypeVal)
  have hT20 : T2 ⟨0, h02⟩ = ⟨dd, hd1Ω⟩ := Subtype.ext (zero_add _)
  have mT2 := mapsTo_punctured T2 hT2.injective (⟨0, h02⟩ : Ω2) _ hT20
  obtain ⟨γ', hγ'⟩ := (pointMap_bijective R T2 hT2 ⟨0, h02⟩ ⟨dd, hd1Ω⟩ hT20 (n + 1) mT2).2 η1
  have hder := pointMap_eq_derivative R (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R)
    (Ω2 : Set (VFC.Rn n × VFC.Rn 1)) Ω2.2 h02 (g1.comp T2)
    (Prod.map (fun a => cz (cx.symm (a + cx z1.1)) - cz z1.1) id)
    (fun a => by
      show (cz (cx.symm ((a.val + dd).1 + cx x1.1)) - cz z1.1, (a.val + dd).2 - d2) =
        (cz (cx.symm (a.val.1 + cx z1.1)) - cz z1.1, a.val.2)
      rw [Prod.fst_add, Prod.snd_add, hdd1, hdd2, add_assoc, hd1x, add_sub_cancel_right])
    (by
      show (cz (cx.symm (0 + cx z1.1)) - cz z1.1, (0 : VFC.Rn 1)) = 0
      rw [zero_add, cx.left_inv hzc, sub_self]
      rfl)
    LL (HasFDerivAt.prodMap (0 : VFC.Rn n × VFC.Rn 1) hLd (hasFDerivAt_id _)) (n + 1)
    (mg1.comp mT2) γ'
  have hinc : HA.pointInclusion R (Ω2 : Set (VFC.Rn n × VFC.Rn 1)) 0 h02 (n + 1) γ' = X0 := by
    let Tn : C(VFC.Rn n × VFC.Rn 1, VFC.Rn n × VFC.Rn 1) :=
      ⟨fun a => a - dd, continuous_id.sub continuous_const⟩
    have hTn : Tn dd = 0 := sub_self _
    have mTn := mapsTo_punctured Tn
      (sub_left_injective : Function.Injective fun a : VFC.Rn n × VFC.Rn 1 => a - dd) dd 0 hTn
    let v2 : C(Ω2, VFC.Rn n × VFC.Rn 1) := ⟨Subtype.val, continuous_subtype_val⟩
    have mv2 := mapsTo_punctured v2 Subtype.val_injective (⟨0, h02⟩ : Ω2) 0 rfl
    show HA.pointMap R (⟨0, h02⟩ : Ω2) 0 (n + 1) v2 mv2 γ' = X0
    have e1 : HA.pointMap R (⟨0, h02⟩ : Ω2) 0 (n + 1) v2 mv2 γ' =
        HA.pointMap R (⟨0, h02⟩ : Ω2) 0 (n + 1) ((Tn.comp vΩ).comp T2)
          ((mTn.comp mvΩ).comp mT2) γ' :=
      pointMap_congr R _ _ _ _ _ (fun a => (add_sub_cancel_right a.val dd).symm) _ _ _
    rw [e1, pointMap_comp R _ (⟨dd, hd1Ω⟩ : Ω1) _ _ T2 (Tn.comp vΩ) mT2 (mTn.comp mvΩ), hγ',
      pointMap_comp R _ dd _ _ vΩ Tn mvΩ mTn,
      show HA.pointMap R (⟨dd, hd1Ω⟩ : Ω1) dd (n + 1) vΩ mvΩ η1 =
        HA.pointMap R ((0 : VFC.Rn n), (0 : VFC.Rn 1)) dd (n + 1) T1 mT1 X0 from hη1,
      ← pointMap_comp R _ dd _ _ T1 Tn mT1 mTn]
    have e' : HA.pointMap R ((0 : VFC.Rn n), (0 : VFC.Rn 1)) 0 (n + 1) (Tn.comp T1)
          (mTn.comp mT1) X0 =
        HA.pointMap R (0 : VFC.Rn n × VFC.Rn 1) 0 (n + 1) (ContinuousMap.id _) (fun _ h => h) X0 :=
      pointMap_congr R _ _ _ _ _ (fun a => add_sub_cancel_right a dd) _ _ _
    exact e'.trans (pointMap_id R _ _ _ _)
  have hg1η : HA.pointMap R (⟨dd, hd1Ω⟩ : Ω1) ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (n + 1) g1 mg1 η1 =
      HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
        (HA.pointMap R (0 : VFC.Rn n) (0 : VFC.Rn n) n ⟨L, L.continuous⟩ (linear_punctured L) ηx
          ⊗ₜ[R] eT 1) := by
    have h1 : HA.pointMap R (⟨dd, hd1Ω⟩ : Ω1) ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (n + 1) g1 mg1 η1 =
        HA.pointMap R ((0 : VFC.Rn n), (0 : VFC.Rn 1)) ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (n + 1)
          ⟨LL, LL.continuous⟩ (linear_punctured LL) X0 := by
      rw [← hγ', ← pointMap_comp R _ (⟨dd, hd1Ω⟩ : Ω1) _ _ T2 g1 mT2 mg1]
      exact hder.trans (congrArg _ hinc)
    have e7 := pointCross_natural R l (0 : VFC.Rn n) (0 : VFC.Rn 1) (0 : VFC.Rn n)
      (0 : VFC.Rn 1) ⟨L, L.continuous⟩ (ContinuousMap.id (VFC.Rn 1)) (linear_punctured L)
      (fun _ h => h) (linear_punctured LL) n 1 ηx (eT 1)
    rw [pointMap_id] at e7
    rw [h1, hX0]
    exact e7
  rw [hg1η] at hηz
  have hηt := cross_left_inj l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
    (PartialHomeomorph.refl (VFC.Rn n)) (PartialHomeomorph.refl (VFC.Rn 1)) trivial trivial eT _ _
    hηz
  have hcomp := orientPoint_comp R n
    ((trivializationAt (VFC.Rn n) (TangentFibre n B) x1.1).continuousLinearEquivAt ℝ z1.1 hze')
    ((trivializationAt (VFC.Rn n) (TangentFibre n B) z1.1).continuousLinearEquivAt ℝ z1.1
      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) z1.1))
    L hL1 (linear_punctured L) kz
  have hLinj := (pointMap_bijective R ⟨L, L.continuous⟩ L.toHomeomorph.isOpenEmbedding
    (0 : VFC.Rn n) 0 (map_zero L) n (linear_punctured L)).1
  have hconst := hLinj (hcomp.trans hηt.symm)
  rw [hηx, orientPoint_apply, orientPoint_apply] at hconst
  exact (relCast_injective R (vectorOrientation_eq R n (VFC.Rn n)) hconst).symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont
end

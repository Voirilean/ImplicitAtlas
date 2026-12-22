import ImplicitAtlas.Specs.Full.EL.FredholmLine

/-!
# Determinant coordinates for finite dimensional stabilizations
Pardon, Appendix C.13.2–3, in particular (C.13.21). We order the auxiliary
directions first. There is no choice of global frame over a family.
-/
noncomputable section
namespace ImplicitAtlas.Full.EL

namespace DetFrame
variable {A B C K F : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup K] [Module ℝ K] [AddCommGroup F] [Module ℝ F]

abbrev Frame (V : Type) [AddCommGroup V] [Module ℝ V] :=
  Basis (Fin (Module.finrank ℝ V)) ℝ V

/-- Top forms are measured by actual evaluation on an ordered frame. -/
def eval (a : Frame A) : topRealForms A ≃ₗ[ℝ] ℝ where
  toFun ω := ω a
  invFun t := t • a.det
  left_inv ω := (AlternatingMap.eq_smul_basis_det a ω).symm
  right_inv t := by simp [Basis.det_self]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coord (a : Frame A) (c : Frame C) :
    (topRealForms A →ₗ[ℝ] topRealForms C) ≃ₗ[ℝ] ℝ :=
  ((eval a).arrowCongr (eval c)).trans (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ)

theorem forms_rank (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Module.finrank ℝ (topRealForms V) = 1 := by
  rw [(eval (Module.finBasis ℝ V)).finrank_eq, Module.finrank_self]

theorem line_rank [FiniteDimensional ℝ A] [FiniteDimensional ℝ C] :
    Module.finrank ℝ (topRealForms A →ₗ[ℝ] topRealForms C) = 1 := by
  rw [(coord (Module.finBasis ℝ A) (Module.finBasis ℝ C)).finrank_eq, Module.finrank_self]

/-- Concatenation, in the indicated order, with no unspecified permutation. -/
def append [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (a : Frame A) (b : Frame B) (e : (A × B) ≃ₗ[ℝ] K) : Frame K :=
  ((a.prod b).map e).reindex (finSumFinEquiv.trans
    (finCongr (by rw [← Module.finrank_prod, e.finrank_eq])))

/-- Algebraic lifts of all quotient vectors. -/
abbrev Lift (q : K →ₗ[ℝ] B) := {s : B →ₗ[ℝ] K // q.comp s = LinearMap.id}

def liftOfSurj (q : K →ₗ[ℝ] B) (hq : Function.Surjective q) : Lift q :=
  ⟨_, Classical.choose_spec (LinearMap.exists_rightInverse_of_surjective q
    (LinearMap.range_eq_top.mpr hq))⟩

/-- Short exact sequence in quotient-first order. -/
def split (i : A →ₗ[ℝ] K) (q : K →ₗ[ℝ] B)
    (hi : Function.Injective i) (he : LinearMap.range i = LinearMap.ker q)
    (s : Lift q) : (B × A) ≃ₗ[ℝ] K := by
  have hq (b : B) : q (s.val b) = b := LinearMap.congr_fun s.property b
  have hz (a : A) : q (i a) = 0 := by
    rw [← LinearMap.mem_ker, ← he]
    exact ⟨a, rfl⟩
  refine LinearEquiv.ofBijective (s.val.coprod i) ⟨?_, ?_⟩
  · rintro ⟨b,a⟩ ⟨b',a'⟩ h
    change s.val b + i a = s.val b' + i a' at h
    have hb := congrArg q h
    simp only [map_add, hz, hq, add_zero] at hb
    subst b'
    exact Prod.ext rfl (hi (add_left_cancel h))
  · intro x
    have h : x - s.val (q x) ∈ LinearMap.range i := by
      rw [he, LinearMap.mem_ker, map_sub, hq, sub_self]
    obtain ⟨a, ha⟩ := h
    refine ⟨(q x, a), ?_⟩
    change s.val (q x) + i a = x
    rw [ha, add_comm, sub_add_cancel]

end DetFrame

open DetFrame
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : Type} [AddCommGroup F] [Module ℝ F]
    (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y)

abbrev stabilizationImage := ↥(LinearMap.range (stabilizationProjection D L))
abbrev projectImage := (stabilizationProjection D L).rangeRestrict

def kernelSplit (s : Lift (projectImage D L)) :
    (stabilizationImage D L × operatorKernel D) ≃ₗ[ℝ] stabilizedKernel D L :=
  DetFrame.split (stabilizationInclusion D L) (projectImage D L)
    (stabilizationInclusion_injective D L) (by
      rw [stabilization_exact_kernel]
      ext x
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩) s

def auxiliarySplit (t : Lift (stabilizationBoundary D L)) :
    (stabilizationImage D L × operatorCokernel D) ≃ₗ[ℝ] F :=
  (LinearEquiv.prodComm ℝ _ _).trans
    (DetFrame.split (LinearMap.range (stabilizationProjection D L)).subtype
      (stabilizationBoundary D L) (fun _ _ h => Subtype.ext h)
      (by rw [Submodule.range_subtype, stabilization_exact_aux]) t)

def projectionLift : Lift (projectImage D L) :=
  liftOfSurj _ (by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩)

def boundaryLift (hs : Function.Surjective (stabilizedValue D L)) :
    Lift (stabilizationBoundary D L) :=
  liftOfSurj _ ((stabilization_surjective_iff D L).mp hs)

variable [FiniteDimensional ℝ F]

theorem stabilized_finite (h : fredholmCondition D) :
    FiniteDimensional ℝ (stabilizedKernel D L) := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  exact Module.Finite.of_injective (kernelSplit D L (projectionLift D L)).symm.toLinearMap
    (kernelSplit D L (projectionLift D L)).symm.injective

theorem stabilized_dimension (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) :
    (Module.finrank ℝ (stabilizedKernel D L) : ℤ) =
      operatorIndex D + Module.finrank ℝ F := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  rw [← (kernelSplit D L (projectionLift D L)).finrank_eq, Module.finrank_prod,
      ← (auxiliarySplit D L (boundaryLift D L hs)).finrank_eq, Module.finrank_prod]
  unfold operatorIndex
  simp only [Nat.cast_add, operatorKernel, operatorCokernel]
  ring

/-- Evaluate the same determinant on the two adapted frames. The ordered
blocks are (lifts of B, ker D) and (B, lifts of coker D), respectively. -/
def adaptedChart (h : fredholmCondition D)
    (a : Frame (operatorKernel D)) (b : Frame (stabilizationImage D L))
    (c : Frame (operatorCokernel D))
    (s : Lift (projectImage D L)) (t : Lift (stabilizationBoundary D L)) :
    determinantModel D ≃ₗ[ℝ] stabilizedModel D L := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  exact (coord a c).trans (coord (append b a (kernelSplit D L s))
    (append b c (auxiliarySplit D L t))).symm

def stabilizationChart (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) :
    determinantModel D ≃ₗ[ℝ] stabilizedModel D L := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  exact adaptedChart D L h (Module.finBasis ℝ _) (Module.finBasis ℝ _)
    (Module.finBasis ℝ _) (projectionLift D L) (boundaryLift D L hs)



/-- The stabilization uses the quotient lifts first. On a specific pair of
adapted bases this *evaluates* the original map on the unstabilized frame. -/
theorem adaptedChart_coordinate (h : fredholmCondition D)
    (a : Frame (operatorKernel D)) (b : Frame (stabilizationImage D L))
    (c : Frame (operatorCokernel D))
    (s : Lift (projectImage D L)) (t : Lift (stabilizationBoundary D L))
    (x : determinantModel D) :
    letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
    letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
    coord (append b a (kernelSplit D L s)) (append b c (auxiliarySplit D L t))
      (adaptedChart D L h a b c s t x) = coord a c x := by
  simp only [adaptedChart, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

theorem image_dimension (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) :
    Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorCokernel D) =
      Module.finrank ℝ F := by
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  rw [← Module.finrank_prod]
  exact (auxiliarySplit D L (boundaryLift D L hs)).finrank_eq

omit [FiniteDimensional ℝ F] in
theorem stabilizationProjection_onto (hd : Function.Surjective D) :
    Function.Surjective (stabilizationProjection D L) := by
  intro f
  obtain ⟨x, hx⟩ := hd (-L f)
  refine ⟨⟨(f,x), ?_⟩, rfl⟩
  change L f + D x = 0
  rw [hx, add_neg_cancel]

section Transitions
variable {G H : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  (M : G →ₗ[ℝ] Y) (N : H →ₗ[ℝ] Y) (h : fredholmCondition D)
  (hs : Function.Surjective (stabilizedValue D L))
  (ht : Function.Surjective (stabilizedValue D M))
  (hu : Function.Surjective (stabilizedValue D N))

def stabilizationTransition (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L))
    (ht : Function.Surjective (stabilizedValue D M)) :
    stabilizedModel D L ≃ₗ[ℝ] stabilizedModel D M :=
  (stabilizationChart D L h hs).symm.trans (stabilizationChart D M h ht)

theorem stabilizationTransition_self :
    stabilizationTransition D L L h hs hs = LinearEquiv.refl ℝ _ := by
  apply LinearEquiv.ext
  intro x
  exact (stabilizationChart D L h hs).apply_symm_apply x

theorem stabilizationTransition_cocycle :
    (stabilizationTransition D L M h hs ht).trans (stabilizationTransition D M N h ht hu) =
      stabilizationTransition D L N h hs hu := by
  apply LinearEquiv.ext
  intro x
  simp only [stabilizationTransition, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem determinantModel_rank (h : fredholmCondition D) :
    Module.finrank ℝ (determinantModel D) = 1 := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  exact line_rank

theorem stabilizedModel_rank (h : fredholmCondition D) :
    Module.finrank ℝ (stabilizedModel D L) = 1 := by
  letI := stabilized_finite D L h
  exact line_rank

end Transitions

/-- Reordering the first adapted basis to (ker D, lifts of B) costs this sign.
Here dim B = dim F − dim coker D, so this is not a constant correction
on a family where the cokernel jumps. In the implemented B-first order
the correction is already absorbed by the permutation. -/
def kernelFirstSign : ℝ :=
  (-1 : ℝ) ^ (Module.finrank ℝ (operatorKernel D) * Module.finrank ℝ (stabilizationImage D L))

def chartChoices (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : Prop :=
  ∀ (a : Frame (operatorKernel D)) (b : Frame (stabilizationImage D L))
    (c : Frame (operatorCokernel D))
    (s : Lift (projectImage D L)) (t : Lift (stabilizationBoundary D L)),
    stabilizationChart D L h hs = adaptedChart D L h a b c s t

def chartPermutation (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : Prop :=
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  ∀ (a : Frame (operatorKernel D)) (b : Frame (stabilizationImage D L))
    (c : Frame (operatorCokernel D))
    (s : Lift (projectImage D L)) (t : Lift (stabilizationBoundary D L))
    (x : determinantModel D),
    coord (append a b ((LinearEquiv.prodComm ℝ _ _).trans (kernelSplit D L s)))
      (append b c (auxiliarySplit D L t)) (stabilizationChart D L h hs x) =
        kernelFirstSign D L * coord a c x

/-- When D is onto, the projection is onto F itself, and the auxiliary
basis is simply prepended. The unique empty frame is used on the cokernel. -/
def chartOnto (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : Prop :=
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  Function.Surjective D →
    Function.Surjective (stabilizationProjection D L) ∧
    Module.finrank ℝ (operatorCokernel D) = 0 ∧
    ∀ (a : Frame (operatorKernel D)) (f : Frame F)
      (c : Frame (operatorCokernel D)) (s : Lift (stabilizationProjection D L))
      (x : determinantModel D),
      coord (append f a (DetFrame.split _ _ (stabilizationInclusion_injective D L)
        (stabilization_exact_kernel D L) s)) f (stabilizationChart D L h hs x) =
        coord a c x

namespace DetFrame
variable {A A' A'' C C' C'' : Type}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
  [AddCommGroup A''] [Module ℝ A''] [AddCommGroup C] [Module ℝ C]
  [AddCommGroup C'] [Module ℝ C'] [AddCommGroup C''] [Module ℝ C'']

def push (a : Frame A) (u : A ≃ₗ[ℝ] A') : Frame A' :=
  (a.map u).reindex (finCongr u.finrank_eq)

/-- Transport by the actual images of a frame, reindexed by the order preserving
identification between finite ordinals of equal size. -/
def transport (a : Frame A) (c : Frame C) (u : A ≃ₗ[ℝ] A') (v : C ≃ₗ[ℝ] C') :
    (topRealForms A →ₗ[ℝ] topRealForms C) ≃ₗ[ℝ]
      (topRealForms A' →ₗ[ℝ] topRealForms C') :=
  (coord a c).trans (coord (push a u) (push c v)).symm

/-- The second negative block crosses the virtual degree of the first.
This is the convention for bringing F to the front in (C.13.21). -/
def pair [FiniteDimensional ℝ A] [FiniteDimensional ℝ A']
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ C']
    (a : Frame A) (c : Frame C) (a' : Frame A') (c' : Frame C')
    (u : (A × A') ≃ₗ[ℝ] A'') (v : (C × C') ≃ₗ[ℝ] C'')
    (x : topRealForms A →ₗ[ℝ] topRealForms C)
    (y : topRealForms A' →ₗ[ℝ] topRealForms C') :
    topRealForms A'' →ₗ[ℝ] topRealForms C'' :=
  (coord (append a a' u) (append c c' v)).symm
    ((-1 : ℝ) ^ ((Module.finrank ℝ A + Module.finrank ℝ C) * Module.finrank ℝ C')
      * coord a c x * coord a' c' y)
end DetFrame

section Functoriality
variable {W' Y' W'' Y'' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup W''] [NormedSpace ℝ W'']
    [NormedAddCommGroup Y''] [NormedSpace ℝ Y'']
    {G H : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (D' : W' →L[ℝ] Y') (M : G →ₗ[ℝ] Y')
    (D'' : W'' →L[ℝ] Y'') (N : H →ₗ[ℝ] Y'')

/-- Naturality with respect to isomorphisms of the entire four-term sequence. -/
def chartNaturality (h : fredholmCondition D) (h' : fredholmCondition D')
    (hs : Function.Surjective (stabilizedValue D L))
    (ht : Function.Surjective (stabilizedValue D' M)) : Prop :=
  ∀ (u : operatorKernel D ≃ₗ[ℝ] operatorKernel D')
    (v : stabilizedKernel D L ≃ₗ[ℝ] stabilizedKernel D' M)
    (w : F ≃ₗ[ℝ] G) (z : operatorCokernel D ≃ₗ[ℝ] operatorCokernel D'),
    (∀ a, v (stabilizationInclusion D L a) = stabilizationInclusion D' M (u a)) →
    (∀ k, w (stabilizationProjection D L k) = stabilizationProjection D' M (v k)) →
    (∀ f, z (stabilizationBoundary D L f) = stabilizationBoundary D' M (w f)) →
    ∀ (a : Frame (operatorKernel D)) (k : Frame (stabilizedKernel D L))
      (f : Frame F) (c : Frame (operatorCokernel D)) (x : determinantModel D),
      stabilizationChart D' M h' ht (transport a c u z x) =
        transport k f v w (stabilizationChart D L h hs x)

/-- Any presentation of the ordered direct sum of the two exact sequences.
No determinant isomorphism is supplied as data. -/
def chartSum (h : fredholmCondition D) (h' : fredholmCondition D')
    (h'' : fredholmCondition D'')
    (hs : Function.Surjective (stabilizedValue D L))
    (ht : Function.Surjective (stabilizedValue D' M))
    (hu : Function.Surjective (stabilizedValue D'' N)) : Prop :=
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorKernel D') := h'.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  letI : FiniteDimensional ℝ (operatorCokernel D') := h'.2.2
  letI := stabilized_finite D L h
  letI := stabilized_finite D' M h'
  ∀ (u : (operatorKernel D × operatorKernel D') ≃ₗ[ℝ] operatorKernel D'')
    (v : (stabilizedKernel D L × stabilizedKernel D' M) ≃ₗ[ℝ] stabilizedKernel D'' N)
    (w : (F × G) ≃ₗ[ℝ] H)
    (z : (operatorCokernel D × operatorCokernel D') ≃ₗ[ℝ] operatorCokernel D''),
    (∀ a b, v (stabilizationInclusion D L a, stabilizationInclusion D' M b) =
      stabilizationInclusion D'' N (u (a,b))) →
    (∀ k l, w (stabilizationProjection D L k, stabilizationProjection D' M l) =
      stabilizationProjection D'' N (v (k,l))) →
    (∀ f g, z (stabilizationBoundary D L f, stabilizationBoundary D' M g) =
      stabilizationBoundary D'' N (w (f,g))) →
    ∀ (a : Frame (operatorKernel D)) (k : Frame (stabilizedKernel D L))
      (f : Frame F) (c : Frame (operatorCokernel D))
      (a' : Frame (operatorKernel D')) (k' : Frame (stabilizedKernel D' M))
      (f' : Frame G) (c' : Frame (operatorCokernel D'))
      (x : determinantModel D) (y : determinantModel D'),
      stabilizationChart D'' N h'' hu (pair a c a' c' u z x y) =
        pair k f k' f' v w (stabilizationChart D L h hs x)
          (stabilizationChart D' M h' ht y)
end Functoriality


/-- Fibrewise determinant assertions. The family topology and continuity of
the transitions in local kernel coordinates belong to DeterminantFamilies. -/
def StabilizationAnalysis : Prop :=
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ (topRealForms V) = 1) ∧
  ∀ {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)),
    Module.finrank ℝ (determinantModel D) = 1 ∧
    Module.finrank ℝ (stabilizedModel D L) = 1 ∧
    (Module.finrank ℝ (stabilizedKernel D L) : ℤ) =
      operatorIndex D + Module.finrank ℝ F ∧
    chartChoices D L h hs ∧ chartPermutation D L h hs ∧ chartOnto D L h hs ∧
    ∀ {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
      (D' : V →L[ℝ] Z) (M : G →ₗ[ℝ] Z) (h' : fredholmCondition D')
      (ht : Function.Surjective (stabilizedValue D' M)),
      chartNaturality D L D' M h h' hs ht ∧
      ∀ {U T : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
        [NormedAddCommGroup T] [NormedSpace ℝ T]
        {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
        (D'' : U →L[ℝ] T) (N : H →ₗ[ℝ] T) (h'' : fredholmCondition D'')
        (hu : Function.Surjective (stabilizedValue D'' N)),
        chartSum D L D' M D'' N h h' h'' hs ht hu

end ImplicitAtlas.Full.EL
end

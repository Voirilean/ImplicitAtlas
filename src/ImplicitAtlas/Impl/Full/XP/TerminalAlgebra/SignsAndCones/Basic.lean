import ImplicitAtlas.Impl.Full.DR.DerivedHom.Classes

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 1000000
variable {R : Type} [CommRing R]

/-- A.0.3: the super-flip on a pure tensor is the defining Koszul sign. -/
theorem superFlip_proof (R : Type) [CommRing R] : SuperFlipPureTensor R := by
  intro A B ea eb a b
  simp [superFlip, LinearMap.flip_apply, TensorProduct.lift.tmul]

/-- The actual cone sequence is pointwise exact, hence exact in complexes. -/
theorem cone_exact_proof {A B : ComplexOf R} (u : A ⟶ B) : cone_exact u := by
  unfold cone_exact
  apply HomologicalComplex.exact_of_degreewise_exact
  intro i
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  rintro ⟨a,b⟩ h
  change a = 0 at h
  refine ⟨b, ?_⟩
  change ((0,b) : A.X (i+1) × B.X i) = (a,b)
  rw [h]

/-- The cochain convention is precisely the short complex at q. -/
theorem acyclicAt_iff_zero (C : ComplexOf R) (q : ℤ) :
    AcyclicAt C q ↔ IsZero (C.homology q) := by
  rw [← C.exactAt_iff_isZero_homology q,
    C.exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  rfl

theorem acyclic_zero_proof (C : ComplexOf R) : acyclic_iff_homology_isZero C := by
  exact ⟨fun h q => (acyclicAt_iff_zero C q).mp (h q),
    fun h q => (acyclicAt_iff_zero C q).mpr (h q)⟩

/-- The actual class map is surjective. -/
theorem class_surj_int (C : ComplexOf R) (q : ℤ) :
    Function.Surjective (C.homologyπ q) :=
  (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (C.homologyπ q))

theorem cycle_closed_int (C : ComplexOf R) (q : ℤ) (z : C.cycles q) :
    C.d q (q+1) (C.iCycles q z) = 0 :=
  congrArg (fun f : C.cycles q ⟶ C.X (q+1) => f z) (C.iCycles_d q (q+1))

theorem map_class_int {A B : ComplexOf R} (u : A ⟶ B) (q : ℤ) (z : A.cycles q) :
    homologyMap u q (A.homologyπ q z) = B.homologyπ q (cyclesMap u q z) :=
  congrArg (fun f : A.cycles q ⟶ B.homology q => f z) (homologyπ_naturality u q)

theorem map_cycle_int {A B : ComplexOf R} (u : A ⟶ B) (q : ℤ) (z : A.cycles q) :
    B.iCycles q (cyclesMap u q z) = u.f q (A.iCycles q z) :=
  congrArg (fun f : A.cycles q ⟶ B.X q => f z) (cyclesMap_i u q)

theorem differential_map_int {A B : ComplexOf R} (u : A ⟶ B) (i j : ℤ) (a : A.X i) :
    B.d i j (u.f i a) = u.f j (A.d i j a) :=
  congrArg (fun f : A.X i ⟶ B.X j => f a) (u.comm i j)

/-- The actual induced cohomology isomorphisms are characterized by
cycle-level injectivity and surjectivity, with boundaries in the
actual previous degree. There is no auxiliary quotient chosen. -/
theorem quasi_iff_cycle_criteria {A B : ComplexOf R} (u : A ⟶ B) :
    isQuasiIso u ↔
      (∀ (n : ℤ) (a : A.X n), A.d n (n+1) a = 0 →
        (∃ b : B.X (n-1), B.d (n-1) n b = u.f n a) →
        ∃ a' : A.X (n-1), A.d (n-1) n a' = a) ∧
      (∀ (n : ℤ) (b : B.X n), B.d n (n+1) b = 0 →
        ∃ a : A.X n, A.d n (n+1) a = 0 ∧
          ∃ b' : B.X (n-1), u.f n a + B.d (n-1) n b' = b) := by
  constructor
  · intro h
    constructor
    · intro n a ha hb
      obtain ⟨z,hz⟩ := DR.HomProduct.lift_exists A n a ha
      have hm : homologyMap u n (A.homologyπ n z) = 0 := by
        rw [map_class_int]
        apply (DR.HomProduct.kernel_iff B n _).mpr
        rw [map_cycle_int, hz]
        exact hb
      have hzero : A.homologyπ n z = 0 := (h n).1 (by simpa using hm)
      obtain ⟨a',ha'⟩ := (DR.HomProduct.kernel_iff A n z).mp hzero
      exact ⟨a',ha'.trans hz⟩
    · intro n b hb
      obtain ⟨z,hz⟩ := DR.HomProduct.lift_exists B n b hb
      obtain ⟨v,hv⟩ := (h n).2 (B.homologyπ n z)
      obtain ⟨w,hw⟩ := class_surj_int A n v
      have h0 : B.homologyπ n (z - cyclesMap u n w) = 0 := by
        rw [map_sub, ← map_class_int, hw, hv, sub_self]
      obtain ⟨b',hb'⟩ := (DR.HomProduct.kernel_iff B n _).mp h0
      refine ⟨A.iCycles n w, cycle_closed_int A n w, b', ?_⟩
      rw [hb',map_sub,map_cycle_int,hz]
      abel
  · rintro ⟨hinj,hsur⟩ n
    constructor
    · intro x y hxy
      obtain ⟨z,hz⟩ := class_surj_int A n (x-y)
      have h0 : B.homologyπ n (cyclesMap u n z) = 0 := by
        rw [← map_class_int,hz,map_sub,hxy,sub_self]
      obtain ⟨b,hb⟩ := (DR.HomProduct.kernel_iff B n _).mp h0
      rw [map_cycle_int] at hb
      obtain ⟨a,ha⟩ := hinj n (A.iCycles n z) (cycle_closed_int A n z) ⟨b,hb⟩
      have hz0 := (DR.HomProduct.kernel_iff A n z).mpr ⟨a,ha⟩
      exact sub_eq_zero.mp (hz.symm.trans hz0)
    · intro y
      obtain ⟨z,hz⟩ := class_surj_int B n y
      obtain ⟨a,ha,b,hb⟩ := hsur n (B.iCycles n z) (cycle_closed_int B n z)
      obtain ⟨w,hw⟩ := DR.HomProduct.lift_exists A n a ha
      refine ⟨A.homologyπ n w, ?_⟩
      rw [map_class_int, ← hz]
      have h0 : B.homologyπ n (z - cyclesMap u n w) = 0 := by
        apply (DR.HomProduct.kernel_iff B n _).mpr
        refine ⟨b, ?_⟩
        rw [map_sub,map_cycle_int,hw,← hb]
        abel
      rw [map_sub,sub_eq_zero] at h0
      exact h0.symm

end ImplicitAtlas.Full.HA
end

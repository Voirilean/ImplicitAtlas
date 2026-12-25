import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Model.Basic

open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Model
open ImplicitAtlas.Full.HA.PointHomology (InSet)

theorem verify_PRATLAS_ORI_CMP_ASSOC_MODEL_normedAddCommGroup (p q r : ℕ) :
    Nonempty (NormedAddCommGroup (ModelE p q r)) := ⟨modelE_normedAddCommGroup p q r⟩

theorem verify_PRATLAS_ORI_CMP_ASSOC_MODEL_normedSpace (p q r : ℕ) :
    Nonempty (NormedSpace ℝ (ModelE p q r)) := ⟨modelE_normedSpace p q r⟩

theorem verify_PRATLAS_ORI_CMP_ASSOC_MODEL_convex (p q r : ℕ) : Convex ℝ (ModelY p q r) :=
  modelY_convex p q r

theorem verify_PRATLAS_ORI_CMP_ASSOC_MODEL_incl_mem (p q r : ℕ) (w : (Pt p × Pt q) × Pt r) :
    modelIncl p q r w ∈ ModelY p q r :=
  modelIncl_mem p q r w

theorem verify_PRATLAS_ORI_CMP_ASSOC_MODEL_L_mem (R : Type) [CommRing R] (p q r : ℕ) :
    modelL R p q r ∈ InSet R (ModelY p q r) (p + q + r) :=
  modelL_mem R p q r

theorem verify_PRATLAS_ORI_CMP_ASSOC_MODEL_R_mem (R : Type) [CommRing R] (p q r : ℕ) :
    modelR R p q r ∈ InSet R (ModelY p q r) (p + q + r) :=
  modelR_mem R p q r

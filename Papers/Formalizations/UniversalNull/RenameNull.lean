import Formalizations.UniversalNull.RenameFamilies

/-! Transport of the Boolean-valued open cover test. A law on the
target may be pulled back before applying universal nullity at source. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

universe v
variable {B : Type u} {C : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (e : B ≃o C) {A : RealFamily B} {t : CutTable B} {w : B}

theorem OpenLevel.rename {j : ℕ} {R : Window → B} (h : OpenLevel A t.bounds w j R) :
    OpenLevel (A.rename e) (t.rename e).bounds (e w) j (e ∘ R) := by
  refine ⟨e.monotone h.empty,fun W V => ?_,fun W => ?_,fun x => ?_⟩
  · have a := e.monotone (h.join W V)
    rw [InfHomClass.map_inf,InfHomClass.map_inf] at a
    exact a
  · have a := e.monotone (h.small W)
    rw [InfHomClass.map_inf] at a
    exact a
  · have a := e.monotone (h.cover (e.symm ∘ x))
    rw [InfHomClass.map_inf,iso_hit,show e ∘ (e.symm ∘ x) = x from funext (fun i => e.apply_symm_apply (x i))] at a
    exact a

theorem RealFamily.rename_null (d : t.Valid ⊤) (h : A.NullAt t.bounds w) :
    (A.rename e).NullAt (t.rename e).bounds (e w) := by
  apply RealFamily.null_of_levels (CutTable.rename_valid e d).diffuse
  intro j
  obtain ⟨R,r⟩ := h.levels d.diffuse j
  exact ⟨_,r.rename e⟩

theorem RealFamily.rename_cut (h : A.CutNull w) : (A.rename e).CutNull (e w) := by
  intro r a
  have d := CutTable.rename_valid e.symm a
  have z := RealFamily.rename_null e d (h _ d)
  have eq : (r.rename e.symm).rename e = r := CutTable.rename_inv e.symm r
  rwa [eq] at z

theorem CutTable.rename_fixed (μ : Measure Bits) :
    (CutTable.fixed B μ).rename e = CutTable.fixed C μ := by
  classical
  unfold CutTable.fixed CutTable.rename
  congr 1
  funext W q
  by_cases h : lawCuts μ W q <;> simp [h]

theorem RealFamily.rename_haar (h : A.NullAt (WindowBound.constant B cantorHaar) w) :
    (A.rename e).NullAt (WindowBound.constant C cantorHaar) (e w) := by
  haveI : NoAtoms cantorHaar := CutLaw.diffuse fairLaw
  rw [← CutTable.fixed_bounds] at h
  have z := RealFamily.rename_null e (CutTable.fixed_valid B cantorHaar) h
  rwa [CutTable.rename_fixed,CutTable.fixed_bounds] at z

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

import Formalizations.UniversalNull.ChargeDisintegration
import Formalizations.UniversalNull.ChargeIntegral

/-! Product charges and their random restrictions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open MeasureTheory Set
open scoped ENNReal

variable {A B D : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra D]
    {q : A → ℝ≥0∞} {r : D → ℝ≥0∞}

theorem Charge.independent (hq : Charge q) (hr : Charge r)
    (f : BoundedLatticeHom A B) (k : BoundedLatticeHom D B)
    (sep : ∀ a d, f a ⊓ k d = ⊥ → a = ⊥ ∨ d = ⊥) :
    ∃ p : B → ℝ≥0∞, Charge p ∧ ∀ a d, p (f a ⊓ k d) = q a * r d := by
  classical
  choose v left right using fun (x : Point A) (y : Point D) =>
    two_columns f k x y (by
      intro a d h
      rcases sep a d h with h|h <;> simp [h])
  obtain ⟨σ,unit,hom,read⟩ := hq.integral
  obtain ⟨τ,one,_,test⟩ := hr.integral
  let I (b : B) (x : Point A) := (v x ⁻¹' traceSet b).indicator (fun _ => (1 : ℝ≥0∞))
  refine ⟨fun b => σ (fun x => τ (I b x)),⟨?_,?_,?_⟩,?_⟩
  · have e (x) : I ⊥ x = fun _ => 0 := by funext y; simp [I,traceSet]
    simp only [e,one,unit]
  · have e (x) : I ⊤ x = fun _ => 1 := by funext y; simp [I,traceSet]
    simp only [e,one,unit]
  · intro b c d
    have e (x) : I (b ⊔ c) x = I b x + I c x := by
      funext y
      have no : ¬(v x y b ∧ v x y c) := by
        have eq := congrArg (v x y) d
        simpa using eq
      by_cases a : v x y b
      · have h : ¬v x y c := fun h => no ⟨a,h⟩
        simp [I,traceSet,a,h]
      by_cases h : v x y c <;> simp [I,traceSet,a,h]
    simp only [e,map_add]
    exact map_add σ (fun x => τ (I b x)) (fun x => τ (I c x))
  intro a d
  have eq : (fun x => τ (I (f a ⊓ k d) x)) =
      fun x => r d * (traceSet a).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext x
    by_cases h : x a
    · have t : v x ⁻¹' traceSet (f a ⊓ k d) = traceSet d := by
        ext y
        simp [traceSet,left,right,h]
      simp only [I,t,test,indicator_of_mem (show x ∈ traceSet a from h),mul_one]
    have t : v x ⁻¹' traceSet (f a ⊓ k d) = ∅ := by
      ext y
      simp [traceSet,left,right,h]
    simp only [I,t,indicator_of_notMem (show x ∉ traceSet a from h)]
    simp [one]
  have fin : r d ≠ ∞ := ((hr.mono (le_top (a := d))).trans_lt
    (by rw [hr.2.1]; exact ENNReal.one_lt_top)).ne
  change σ (fun x => τ (I (f a ⊓ k d) x)) = _
  rw [eq,hom _ fin,read,mul_comm]

/-- An independent random column extends every old charge, with no
pointwise interpretation of names at nonprincipal ultrafilters. -/
theorem Marginal.independent_extension {Ω : Type*} [MeasurableSpace Ω]
    {γ : Measure Ω} [IsProbabilityMeasure γ] {e : Set Ω → D}
    (N : Marginal r e γ) (hq : Charge q)
    (f : BoundedLatticeHom A B) (k : BoundedLatticeHom D B)
    (sep : ∀ a d, f a ⊓ k d = ⊥ → a = ⊥ ∨ d = ⊥) :
    ∃ p : B → ℝ≥0∞, ∃ M : Marginal p (k ∘ e) γ,
      (∀ a d, p (f a ⊓ k d) = q a * r d) ∧
      ∀ a, M.read (f a) =ᵐ[γ] fun _ => q a := by
  obtain ⟨p,hp,h⟩ := hq.independent N.charge f k sep
  have M : Marginal p (k ∘ e) γ := by
    refine ⟨hp,by simp [N.empty],fun J K a b c => by
      change k (e J) ≤ k (e K)
      rw [← inf_eq_left,← map_inf,inf_eq_left.mpr (N.mono J K a b c)],?_,?_,?_⟩
    · intro J K a b c
      simp only [Function.comp_apply,N.union J K a b c,map_sup]
    · intro J K a b c
      rw [disjoint_iff,Function.comp_apply,Function.comp_apply,← map_inf,
        disjoint_iff.mp (N.disj J K a b c),map_bot]
    · intro J hj
      simpa [hq.2.1,N.law J hj] using h ⊤ (e J)
  exact ⟨p,M,h,M.read_old hq f (fun a J hj => by rw [Function.comp_apply,h,N.law J hj])⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState

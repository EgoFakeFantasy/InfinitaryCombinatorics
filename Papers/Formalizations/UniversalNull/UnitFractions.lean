import Formalizations.UniversalNull.TrivialSeparation

/-! Recover the rational scale in an arbitrary linearly ordered
abelian group from integer equations with a chosen positive unit. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

variable {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {a x y : G} {p q : ℚ}

def UnitFraction (a : G) (p : ℚ) (x : G) : Prop :=
  ∃ n z : ℤ, 0 < n ∧ n • x = z • a ∧ (n : ℚ) * p = z

theorem UnitFraction.common (h : UnitFraction a p x) (k : UnitFraction a q y) :
    ∃ n z t : ℤ, 0 < n ∧ n • x = z • a ∧ n • y = t • a ∧
      (n : ℚ) * p = z ∧ (n : ℚ) * q = t := by
  obtain ⟨b,c,d,e,f⟩ := h
  obtain ⟨i,j,l,m,r⟩ := k
  refine ⟨b*i,i*c,b*j,mul_pos d l,?_,?_,?_,?_⟩
  · rw [mul_comm b i,mul_smul,e,mul_smul]
  · rw [mul_smul,m,mul_smul]
  · rw [mul_comm b i,Int.cast_mul,mul_assoc,f,Int.cast_mul]
  rw [Int.cast_mul,mul_assoc,r,Int.cast_mul]

theorem UnitFraction.lt (pos : 0 < a) (h : UnitFraction a p x) (k : UnitFraction a q y) :
    x < y ↔ p < q := by
  obtain ⟨n,z,t,g,b,c,f,j⟩ := h.common k
  have w : 0 < (n : ℚ) := Int.cast_pos.mpr g
  rw [← zsmul_lt_zsmul_iff_right g,b,c,zsmul_lt_zsmul_iff_left pos,
    ← mul_lt_mul_iff_right₀ w,f,j,Int.cast_lt]

theorem UnitFraction.unique (pos : 0 < a) (h : UnitFraction a p x) (k : UnitFraction a p y) :
    x = y := by
  apply le_antisymm <;> apply le_of_not_gt
  · exact fun u => lt_irrefl _ ((k.lt pos h).mp u)
  exact fun u => lt_irrefl _ ((h.lt pos k).mp u)

theorem UnitFraction.add (h : UnitFraction a p x) (k : UnitFraction a q y) :
    UnitFraction a (p + q) (x + y) := by
  obtain ⟨n,z,t,g,b,c,f,j⟩ := h.common k
  exact ⟨n,z+t,g,by rw [smul_add,b,c,add_smul],by rw [mul_add,f,j,Int.cast_add]⟩

theorem UnitFraction.of_denominator (h : ∀ n : ℕ, 0 < n → ∃ x : G, n • x = a) (q : ℚ) :
    ∃ y, UnitFraction a q y := by
  obtain ⟨x,e⟩ := h q.den q.den_pos
  refine ⟨q.num • x,q.den,q.num,Int.natCast_pos.mpr q.den_pos,?_,?_⟩
  · rw [smul_comm,natCast_zsmul,e]
  rw [Int.cast_natCast,mul_comm]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp q.num_div_den.symm

theorem UnitFraction.of_difference {n m k : ℕ} (p : 0 < n) (e : n • x + m • a = k • a) :
    ∃ q, UnitFraction a q x := by
  let z : ℤ := (k : ℤ) - m
  refine ⟨(z : ℚ) / n,n,z,Int.natCast_pos.mpr p,?_,?_⟩
  · unfold z
    rw [sub_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul]
    exact eq_sub_of_add_eq e
  rw [Int.cast_natCast,mul_comm,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p.ne')]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

import Formalizations.UniversalNull.BorelPrice
import Formalizations.UniversalNull.ReadRealSum

/-! Choose the canonical integer part at each denominator. All
comparisons use the strict rational cut of the outer price. -/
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

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

section
variable (M : Structure.{u})
set_predicate PriceDigit_d / priceDigit_m (w P C E D L A z o t X n k) in M :=
  ⟪(k ∈ n ∨ k = n) ∧ ((∀ i, i ∉ n) ∨
    ∃ j ∈ w, ∃ l ∈ w, (∀ i, i ∉ j) ∧ NextIndex_d(k,l) ∧
      ∃ a ∈ D, ∃ b ∈ D, Ratio_d(w,D,A,z,o,a,n,j,k) ∧ Ratio_d(w,D,A,z,o,b,n,j,l) ∧
        ¬ PriceLess_d(P,C,E,D,L,t,X,a) ∧ PriceLess_d(P,C,E,D,L,t,X,b))⟫

set_predicate PriceCode_d / priceCode_m (w P C E D L A z o t X R) in M :=
  ⟪∀ n k, entry_sat_l(n,k,R) → PriceDigit_d(w,P,C,E,D,L,A,z,o,t,X,n,k)⟫
end

variable {V : StandardWorld.{u}} {μ : Measure Bits} [IsProbabilityMeasure μ]
  {t : V.model.Domain} (r : Ruler V)

theorem Ruler.ratio_zero (x : ℚ) (n k : ℕ) :
    Ratio_d V.model V.w r.D r.A r.z r.o (r.num x) (V.nat n) (V.nat 0) (V.nat k) ↔
      (n:ℝ) * (x:ℝ) = k := by
  rw [r.ratio_iff,Nat.cast_zero,add_zero]
  norm_cast

theorem Ruler.price_digit (e : r.cuts t = lawCuts μ) (X) (n k : ℕ) :
    PriceDigit_d V.model V.w V.P V.C V.E r.D r.L r.A r.z r.o t X (V.nat n) (V.nat k) ↔
      ⌊(n:ℝ) * V.price μ X⌋₊ = k := by
  have m : 0 ≤ V.price μ X := (V.cost_bounds μ _).1
  have s : V.price μ X ≤ 1 := (V.cost_bounds μ _).2
  unfold PriceDigit_d
  have ext : (∀ i, V.model.mem i (V.nat k) ↔ V.model.mem i (V.nat n)) ↔ V.nat k = V.nat n :=
    ⟨V.extensional.eq_of_same_members _ _,fun e _ => by rw [e]⟩
  rw [V.mem_check,ext,V.check_injective.eq_iff,← le_iff_lt_or_eq,
    Nat.floor_eq_iff (mul_nonneg (by positivity) m)]
  constructor
  · rintro ⟨l,h|⟨j,hj,u,hu,h,f,a,ha,b,hb,p,q,y,v⟩⟩
    · have r := StandardWorld.index_start h
      have d : k = 0 := by omega
      simp [r,d]
    obtain ⟨j,rfl⟩ := V.ordinary_nat hj
    obtain rfl := StandardWorld.index_start h
    obtain ⟨u,rfl⟩ := V.ordinary_nat hu
    obtain rfl := (V.next_iff k u).mp f
    obtain ⟨a,rfl⟩ := r.num_all ha
    obtain ⟨b,rfl⟩ := r.num_all hb
    rw [r.ratio_zero] at p q
    rw [r.price_lt e] at y v
    have hn : (0:ℝ) < n := by
      by_contra! w
      have z : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast w)
      simp [z] at q
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.cast_add,Nat.cast_one] at q
    exact ⟨p ▸ mul_le_mul_of_nonneg_left (le_of_not_gt y) hn.le,
      q ▸ mul_lt_mul_of_pos_left v hn⟩
  rintro ⟨l,h⟩
  have u : k ≤ n := by
    exact_mod_cast l.trans (mul_le_of_le_one_right (by positivity) s)
  refine ⟨u,?_⟩
  rcases n.eq_zero_or_pos with rfl|p
  · exact .inl V.empty_check
  have a (j : ℕ) : (n : ℝ) * (((j:ℚ)/n:ℚ):ℝ) = j := by
    push_cast
    field_simp
  have b : (n:ℝ) * ((((k+1:ℕ):ℚ)/n:ℚ):ℝ) = (k:ℝ)+1 :=
    (a (k+1)).trans (by simp)
  refine .inr ⟨_,V.check_mem 0,_,V.check_mem (k+1),V.empty_check,
    (V.next_iff k _).mpr rfl,_,r.num_mem ((k:ℚ)/n),_,r.num_mem (((k+1:ℕ):ℚ)/n),
    (r.ratio_zero _ _ _).mpr (a k),(r.ratio_zero _ _ _).mpr (a (k+1)),?_,?_⟩
  · rw [r.price_lt e,not_lt]
    exact le_of_mul_le_mul_left ((a k).le.trans l) (by positivity : (0:ℝ) < n)
  rw [r.price_lt e]
  exact lt_of_mul_lt_mul_left (h.trans_eq b.symm) (by positivity : (0:ℝ) ≤ n)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

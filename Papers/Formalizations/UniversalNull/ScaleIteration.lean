import Formalizations.UniversalNull.ScaleGroup
import Formalizations.UniversalNull.UnitFractions
import Formalizations.UniversalNull.FiniteRows

/-! The least closed relation defining repeated sums cannot contain
extra values. At row n we impose only the first n+1 entries. -/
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

variable {U : StandardWorld.{u}}

variable (r : Ruler U)

theorem StandardWorld.index_start {n : ℕ} (h : ∀ a, ¬ U.model.mem a (U.nat n)) :
    n = 0 := by
  by_contra e
  exact h _ (U.lt_check (Nat.pos_of_ne_zero e))

theorem Ruler.repeated_value (n : ℕ) (x y : r.Entry)
    (h : Repeated_d U.model U.w r.D r.A r.z
      (U.nat n) x.val y.val) : y = n • x := by
  obtain ⟨R,g⟩ := U.finite_rows r.D (fun i => (i • x).val) (n+1)
  have a : EdgeRel_d U.model R (U.nat n) y.val := by
    apply h
    · intro i hi z
      obtain ⟨m,rfl⟩ := U.ordinary_nat hi
      have e := StandardWorld.index_start (U := U) z
      exact (g m _ r.spec.1).mpr fun _ => by rw [e,zero_smul]; rfl
    intro i hi j hj b hb c hc d k f
    obtain ⟨u,rfl⟩ := U.ordinary_nat hi
    obtain ⟨v,rfl⟩ := U.ordinary_nat hj
    obtain rfl := (U.next_iff u v).mp d
    refine (g (u+1) _ hc).mpr fun l => ?_
    have e := (g u _ hb).mp k (by omega)
    rw [e] at f
    have p := (r.sum_value (u • x) x ⟨c,hc⟩).mp f
    rw [succ_nsmul]
    exact congrArg Ruler.Entry.val p
  exact Ruler.Entry.inj r ((g n _ y.mem).mp a n.lt_succ_self)

theorem Ruler.denominators (n : ℕ) (pos : 0 < n) : ∃ x : r.Entry, n • x = r.unit := by
  obtain ⟨x,a,b⟩ := r.recips _ (U.check_mem n) ⟨_,U.lt_check pos⟩
  exact ⟨⟨x,a⟩,(r.repeated_value n _ r.unit b).symm⟩

theorem Ruler.represents (x : r.Entry) : ∃ q, UnitFraction r.unit q x := by
  obtain ⟨n,hn,non,m,hm,k,hk,u,hu,v,hv,t,ht,a,b,c,e⟩ := r.fractions x.val x.mem
  obtain ⟨n,rfl⟩ := U.ordinary_nat hn
  obtain ⟨m,rfl⟩ := U.ordinary_nat hm
  obtain ⟨k,rfl⟩ := U.ordinary_nat hk
  have z : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    exact U.empty_check _ non.choose_spec)
  have l := (r.sum_value ⟨u,hu⟩ ⟨v,hv⟩ ⟨t,ht⟩).mp e
  rw [r.repeated_value n x ⟨u,hu⟩ a,r.repeated_value m r.unit ⟨v,hv⟩ b,
    r.repeated_value k r.unit ⟨t,ht⟩ c] at l
  exact UnitFraction.of_difference z l.symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

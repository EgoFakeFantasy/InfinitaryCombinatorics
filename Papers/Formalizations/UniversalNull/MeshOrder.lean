import Formalizations.UniversalNull.MeshOps
import Mathlib.Algebra.Order.Ring.Basic
import Formalizations.UniversalNull.Detection
import Formalizations.UniversalNull.KeyCount
import Formalizations.UniversalNull.DrawPanel
import Formalizations.UniversalNull.QuotientPanel

/-! Strict comparison and unit steps of the internal frequency grids. -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {hw : M.IsOmega w}
namespace Mesh

theorem one_pos : 0 < (1 : Mesh Z hw) := (lt_iff _ _).mpr succ_zero.predecessor_mem

theorem one_le {a : Mesh Z hw} (h : 0 < a) : 1 ≤ a := by
  apply inc Z
  intro x hx
  exact ((single x).mp hx).symm ▸ (lt_iff _ _).mp h

theorem gap {a b : Mesh Z hw} (h : a < b) : ∃ c, 0 < c ∧ a+c = b := by
  let A := a.val
  let B := b.val
  obtainₛ D,cut := ⟪x ∈ B | x ∉ A⟫
  have fd := ZF.finite_subset_l pairs zf b.small (Y := D) (fun x m => ((cut x).mp m).1)
  refine ⟨size Z hw fd,(size_pos _).mpr ⟨A,(cut _).mpr ⟨(lt_iff _ _).mp h,KP.mem_irrefl_d kp _⟩⟩,
    sum_eq ⟨A,D,B,a.self,size_spec fd,?_,?_,b.self⟩⟩
  · exact fun x e => ((cut x).mp e.2).2 e.1
  intro x
  rw [cut x]
  exact ⟨fun hx => or_iff_not_imp_left.mpr (fun n => ⟨hx,n⟩),
    fun e => e.elim (b.cardinal.1.transitive _ ((lt_iff _ _).mp h) x) And.left⟩

theorem grows (a : Mesh Z hw) {c : Mesh Z hw} (h : 0 < c) : a < a + c := by
  obtain ⟨X,Y,A,hx,hy,dis,un,ha⟩ := sum_spec a c
  have fx := small_of_size (a := a) hx.2
  have fy := small_of_size (a := c) hy.2
  have fa := small_of_size (a := a+c) ha.2
  rw [← size_eq fx hx.2,← show size Z hw fa = size Z hw fx + c by
    rw [size_eq fx hx.2,size_eq fa ha.2]]
  have sub : M.MemberSubset X A := fun x e => (un x).mpr (.inl e)
  refine lt_of_le_not_ge ((size_le _ _).mpr (inc Z sub)) ?_
  intro le
  obtain ⟨y,oy⟩ := (pos_iff _).mp h
  obtain ⟨v,hv,_⟩ := hy.2.choose_spec.1.1.2.2 y oy
  exact dis v ⟨exhaust Z hw fa sub ((size_le (Z := Z) (hw := hw) fa fx).mp
    le) v ((un v).mpr (.inr hv)),hv⟩

theorem sum_strict (a : Mesh Z hw) {b c : Mesh Z hw} (h : b < c) : a+b < a+c := by
  obtain ⟨d,hd,rfl⟩ := gap h
  rw [← add_assoc]
  exact grows _ hd

theorem product_pos {a b : Mesh Z hw} (ha : 0 < a) (hb : 0 < b) : 0 < a*b := by
  obtain ⟨x,hx⟩ := (pos_iff _).mp ha
  obtain ⟨y,hy⟩ := (pos_iff _).mp hb
  let X := a.val
  let Y := b.val
  obtainₛ D,pd := ⟪X × Y⟫ using pairs
  have fd := ZF.finite_product_l pairs zf hw a.small b.small pd
  rw [← show size Z hw fd = a*b from (mul_eq ⟨X,Y,D,a.self,b.self,pd,size_spec fd⟩).symm]
  obtain ⟨u,hu⟩ := (pairs).total x y
  exact (size_pos _).mpr ⟨u,(pd u).mpr ⟨x,hx,y,hy,hu⟩⟩

theorem mul_strict {a b c : Mesh Z hw} (ha : 0 < a) (h : b < c) : a*b < a*c := by
  obtain ⟨d,hd,rfl⟩ := gap h
  rw [mul_add]
  exact grows _ (product_pos ha hd)

instance : IsStrictOrderedRing (Mesh Z hw) where
  add_le_add_left a b h c := by
    rw [add_comm a,add_comm b]
    exact h.eq_or_lt.elim (fun e => le_of_eq (congrArg (c + ·) e)) (fun l => (sum_strict c l).le)
  le_of_add_le_add_left a _ _ h := le_of_not_gt fun l => (sum_strict a l).not_ge h
  zero_le_one := nonneg _
  exists_pair_ne := ⟨0,1,ne_of_lt one_pos⟩
  mul_lt_mul_of_pos_left := by
    intro a h b c l
    exact mul_strict h l
  mul_lt_mul_of_pos_right := by
    intro a h b c l
    rw [mul_comm _ a,mul_comm _ a]
    exact mul_strict h l

theorem step {a b : Mesh Z hw} : a < b ↔ a+1 ≤ b := by
  refine ⟨fun h => ?_,fun h => lt_of_lt_of_le (grows a one_pos) h⟩
  obtain ⟨d,hd,rfl⟩ := gap h
  exact add_le_add_right (one_le hd) _

theorem succ (a : Mesh Z hw) : M.SuccessorOf (a+1).val a.val := by
  intro x
  constructor
  · intro hx
    let b : Mesh Z hw := ⟨x,(hw.isOrdinal kp).transitive _ (a+1).mem x hx⟩
    have le : b ≤ a := le_of_not_gt fun h => ((lt_iff b (a+1)).mpr hx).not_ge (step.mp h)
    exact ((le_iff_mem_eq b a).mp le).imp_right fun e v => by change M.mem v b.val ↔ _; rw [e]
  intro e
  rcases e with l|e
  · exact (a+1).cardinal.1.transitive _ ((lt_iff _ _).mp (grows a one_pos)) x l
  exact (Z.1.eq_of_same_members x a.val e).symm ▸ (lt_iff _ _).mp (grows a one_pos)

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

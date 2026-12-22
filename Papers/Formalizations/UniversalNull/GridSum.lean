import Formalizations.UniversalNull.GridValue

/-! Mesh estimates for finite additivity. The two summands can both have
chosen the lower of two adjacent cells at an endpoint. -/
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

def Near (a b c : Mesh Z hw) : Prop := a ≤ b+c ∧ b ≤ a+c

theorem Near.refl (a : Mesh Z hw) : Near a a 0 := by
  rw [Near,add_zero]
  exact ⟨le_rfl,le_rfl⟩

theorem Near.symm {a b c : Mesh Z hw} (h : Near a b c) : Near b a c := And.symm h

theorem Near.trans {a b c d e : Mesh Z hw} (h : Near a b d) (g : Near b c e) :
    Near a c (d+e) := by
  constructor
  · rw [add_comm d,← add_assoc]
    exact le_trans h.1 (add_le_add_left g.1 d)
  rw [← add_assoc]
  exact le_trans g.2 (add_le_add_left h.2 e)

theorem Near.add {a b c d e f : Mesh Z hw} (h : Near a b c) (g : Near d e f) :
    Near (a+d) (b+e) (c+f) := by
  constructor
  · rw [add_add_add_comm b]
    exact add_le_add h.1 g.1
  rw [add_add_add_comm a]
  exact add_le_add h.2 g.2

theorem Near.weaken {a b c d : Mesh Z hw} (h : Near a b c) (le : c ≤ d) : Near a b d :=
  ⟨le_trans h.1 (add_le_add_right le _),le_trans h.2 (add_le_add_right le _)⟩

theorem Near.scale {a b c : Mesh Z hw} (h : Near a b c) (n : Mesh Z hw) :
    Near (a*n) (b*n) (c*n) := by
  rw [Near,← add_mul,← add_mul]
  exact ⟨mul_le_mul_of_nonneg_right h.1 n.nonneg,mul_le_mul_of_nonneg_right h.2 n.nonneg⟩

theorem from_near (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s) (c : Mesh Z hw)
    (h : ∀ p, Near (digit hr p) (digit hs p) c) : ValueEq_d M r s :=
  ⟨from_error hr hs c (fun p => (h p).1),from_error hs hr c (fun p => (h p).2)⟩

theorem close_digit (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s) (e : ValueEq_d M r s)
    (n : Mesh Z hw) : Near (digit hr n) (digit hs n) 1 :=
  ⟨(value_le hr hs).mp e.1 n,(value_le hs hr).mp e.2 n⟩

theorem sum_error (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (add : RealSum_d pairs w r s t) (n : Mesh Z hw) :
    Near (digit hr n + digit hs n) (digit ht n) (1+1) := by
  obtain ⟨D,X,Y,W,fd,inh,wd,un,dis,x,y,u⟩ :=
    add _ _ _ _ (digit_entry hr n) (digit_entry hs n) (digit_entry ht n)
  have xd : M.MemberSubset X D := fun i h => wd i ((un i).mpr (.inl h))
  have yd : M.MemberSubset Y D := fun i h => wd i ((un i).mpr (.inr h))
  have fw := ZF.finite_subset_l pairs zf fd wd
  have fx := ZF.finite_subset_l pairs zf fd xd
  have fy := ZF.finite_subset_l pairs zf fd yd
  have hx := ((within_iff n (digit hr n) fd fx xd).mp x).2
  have hy := ((within_iff n (digit hs n) fd fy yd).mp y).2
  have hu := ((within_iff n (digit ht n) fd fw wd).mp u).2
  have eq := size_add (Z := Z) (hw := hw) fx fy (fun i h => dis i h.1 h.2) un fw
  have pos := (size_pos (Z := Z) (hw := hw) fd).mpr inh
  rw [eq,mul_add] at hu
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [add_mul]
    exact le_trans (add_le_add hx.1 hy.1) (le_trans hu.2
      (mul_le_mul_of_nonneg_right (add_le_add_right (grows 1 one_pos).le _) pos.le))
  apply le_of_mul_le_mul_right _ pos
  rw [add_add_add_comm,add_mul]
  exact le_trans hu.1 (add_le_add hx.2 hy.2)

theorem sum_congr (Z : M.Models ZFC) (hw : M.IsOmega w) (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (hu : UnitReal_d pairs w u) (hv : UnitReal_d pairs w v)
    (hx : UnitReal_d pairs w x) (a : RealSum_d pairs w r s t) (b : RealSum_d pairs w u v x)
    (e : ValueEq_d M r u) (f : ValueEq_d M s v) :
    ValueEq_d M t x := by
  apply from_near ht hx ((1+1)+(1+1)+(1+1) : Mesh Z hw)
  intro n
  exact (((sum_error hr hs ht a n).symm.trans
    ((close_digit hr hu e n).add (close_digit hs hv f n))).trans (sum_error hu hv hx b n))

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

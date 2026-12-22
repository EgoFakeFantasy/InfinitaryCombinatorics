import Formalizations.UniversalNull.MeshSize

/-! Reuse cardinal arithmetic for finite disjoint unions and products. -/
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

theorem small_of_size {a : Mesh Z hw} (e : M.Equinumerous pairs a.val X) :
    Finite_d pairs w X := by
  obtain ⟨f,hf⟩ := e.symm zf pairs
  exact ⟨_,a.mem,f,hf.1⟩

theorem sum_exists (a b : Mesh Z hw) :
    ∃ c : Mesh Z hw, M.IsCardinalAddition pairs c.val a.val b.val := by
  have ne : w ≠ a.val := fun e => KP.mem_irrefl_d kp w (show M.mem w w by have h := a.mem; rw [← e] at h; exact h)
  obtain ⟨U,X,Y,l,r,dis,un⟩ := ZF.tagged_union_exists_d zf pairs ne a.val b.val
  have ex := ZF.equinumerous_cartesianRow zf pairs l
  have ey := ZF.equinumerous_cartesianRow zf pairs r
  have fu := ZF.finite_union_l pairs zf hw (small_of_size (a := a) ex) (small_of_size (a := b) ey) un
  exact ⟨size Z hw fu,X,Y,U,⟨a.cardinal,ex⟩,⟨b.cardinal,ey⟩,dis,un,size_spec (Z := Z) (hw := hw) fu⟩

theorem mul_exists (a b : Mesh Z hw) :
    ∃ c : Mesh Z hw, M.IsCardinalMultiplication pairs c.val a.val b.val := by
  let X := a.val
  let Y := b.val
  obtainₛ P,pd := ⟪X × Y⟫ using pairs
  have fp := ZF.finite_product_l pairs zf hw a.small b.small pd
  exact ⟨size Z hw fp,a.val,b.val,P,a.self,b.self,pd,size_spec (Z := Z) (hw := hw) fp⟩

instance : Add (Mesh Z hw) := ⟨fun a b => (sum_exists a b).choose⟩
instance : Mul (Mesh Z hw) := ⟨fun a b => (mul_exists a b).choose⟩

theorem sum_spec (a b : Mesh Z hw) : M.IsCardinalAddition pairs (a + b).val a.val b.val :=
  (sum_exists a b).choose_spec

theorem mul_spec (a b : Mesh Z hw) : M.IsCardinalMultiplication pairs (a * b).val a.val b.val :=
  (mul_exists a b).choose_spec

theorem sum_eq {a b c : Mesh Z hw} (h : M.IsCardinalAddition pairs c.val a.val b.val) :
    a + b = c := ext (Structure.IsCardinalAddition.eq zf pairs (sum_spec a b) h)

theorem mul_eq {a b c : Mesh Z hw} (h : M.IsCardinalMultiplication pairs c.val a.val b.val) :
    a * b = c := ext (Structure.IsCardinalMultiplication.eq zf pairs (mul_spec a b) h)

theorem size_add (fx : Finite_d pairs w X) (fy : Finite_d pairs w Y) (d : M.IsDisjoint X Y)
    (un : M.IsUnionOfTwo A X Y) (fa : Finite_d pairs w A) :
    size Z hw fa = size Z hw fx + size Z hw fy :=
  (sum_eq ⟨X,Y,A,size_spec (Z := Z) (hw := hw) fx,size_spec (Z := Z) (hw := hw) fy,d,un,size_spec (Z := Z) (hw := hw) fa⟩).symm

theorem size_mul (fx : Finite_d pairs w X) (fy : Finite_d pairs w Y)
    (pd : prod A X Y) (fa : Finite_d pairs w A) :
    size Z hw fa = size Z hw fx * size Z hw fy :=
  (mul_eq ⟨X,Y,A,size_spec (Z := Z) (hw := hw) fx,size_spec (Z := Z) (hw := hw) fy,pd,size_spec (Z := Z) (hw := hw) fa⟩).symm

theorem add_swap (a b : Mesh Z hw) : a + b = b + a :=
  ext (Structure.IsCardinalAddition.commutative zf pairs (sum_spec a b) (sum_spec b a))

theorem mul_swap (a b : Mesh Z hw) : a * b = b * a :=
  ext (Structure.IsCardinalMultiplication.commutative zf pairs (mul_spec a b) (mul_spec b a))

theorem zero_sum (a : Mesh Z hw) : 0 + a = a :=
  sum_eq ⟨_,_,a.val,self (0 : Mesh Z hw),a.self,fun x h => empty x h.1,
    fun x => ⟨Or.inr,fun h => h.resolve_left (empty x)⟩,a.self⟩

theorem zero_product (a : Mesh Z hw) : 0 * a = 0 := by
  refine mul_eq ⟨_,_,_,self (0 : Mesh Z hw),a.self,?_,self (0 : Mesh Z hw)⟩
  intro z
  exact ⟨fun h => (empty z h).elim,fun ⟨x,h,_⟩ => (empty x h).elim⟩

theorem one_product (a : Mesh Z hw) : 1 * a = a := by
  obtain ⟨X,row⟩ := ZF.exists_cartesianRow zf pairs (0 : Mesh Z hw).val a.val
  refine mul_eq ⟨_,_,X,self (1 : Mesh Z hw),a.self,?_,a.cardinal,ZF.equinumerous_cartesianRow zf pairs row⟩
  intro z
  rw [row z]
  refine ⟨fun h => ⟨_,succ_zero.predecessor_mem,h⟩,?_⟩
  rintro ⟨x,hx,v,hv,code⟩
  exact ⟨v,hv,((single x).mp hx) ▸ code⟩

theorem distrib (a b c : Mesh Z hw) : a * (b + c) = a * b + a * c :=
  ext (Structure.IsCardinalMultiplication.leftDistributive zf pairs (sum_spec b c)
    (mul_spec a (b+c)) (mul_spec a b) (mul_spec a c) (sum_spec _ _))

instance : CommSemiring (Mesh Z hw) where
  add_assoc a b c := ext (Structure.IsCardinalAddition.associative zf pairs
    (sum_spec a b) (sum_spec _ c) (sum_spec b c) (sum_spec a _))
  add_comm := add_swap
  zero_add := zero_sum
  add_zero a := (add_swap _ _).trans (zero_sum a)
  nsmul := nsmulRec
  mul_assoc a b c := ext (Structure.IsCardinalMultiplication.associative zf pairs
    (mul_spec a b) (mul_spec _ c) (mul_spec b c) (mul_spec a _))
  mul_comm := mul_swap
  one_mul := one_product
  mul_one a := (mul_swap _ _).trans (one_product a)
  zero_mul := zero_product
  mul_zero a := (mul_swap _ _).trans (zero_product a)
  left_distrib := distrib
  right_distrib a b c := by rw [mul_swap,distrib,mul_swap c a,mul_swap c b]

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

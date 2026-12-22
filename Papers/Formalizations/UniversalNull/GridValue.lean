import Formalizations.UniversalNull.MeshBands

/-! Extensional order on closed mesh codes. Comparing the lower endpoint
of one interval with the upper endpoint of the other at *every* mesh is
equivalent to allowing any fixed finite rounding error at every mesh. -/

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


section
variable (M : Structure.{u})
set_predicate ValueLE_d / valueLE_m (r s) in M :=
  ⟪∀ n k l, entry_sat_l(n,k,r) → entry_sat_l(n,l,s) →
    ∀ i ∈ k, i ∈ l ∨ Formula.satisfies_extensionalEq_iff_eq(i,l)⟫

set_predicate ValueEq_d / valueEq_m (r s) in M :=
  ⟪ValueLE_d(r,s) ∧ ValueLE_d(s,r)⟫

end

namespace Mesh

def digit (hr : UnitReal_d pairs w r) (n : Mesh Z hw) : Mesh Z hw :=
  ⟨(hr.1.2.2 _ n.mem).choose,(hr.1.2.2 _ n.mem).choose_spec.1⟩

theorem digit_entry (hr : UnitReal_d pairs w r) (n : Mesh Z hw) :
    ent n.val (digit hr n).val r := (hr.1.2.2 _ n.mem).choose_spec.2

theorem digit_at (hr : UnitReal_d pairs w r) {n : Mesh Z hw}
    (h : ent n.val k r) : (digit hr n).val = k := hr.1.1.2 _ _ _ (digit_entry hr n) h

theorem digit_le (hr : UnitReal_d pairs w r) (n : Mesh Z hw) : digit hr n ≤ n := by
  have h := digit_entry hr n
  obtain ⟨_,_,_,_,_,a,_⟩ := hr.2 _ _ _ _ h h
  exact (bound_index _ _).mp a.1

theorem coherent (hr : UnitReal_d pairs w r) (n m : Mesh Z hw) :
    digit hr n * m ≤ (digit hr m + 1) * n := by
  obtain ⟨_,_,fd,inh,sub,a,b⟩ := hr.2 _ _ _ _ (digit_entry hr n) (digit_entry hr m)
  exact cross fd inh sub a b

theorem value_le (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s) :
    ValueLE_d M r s ↔ ∀ n : Mesh Z hw, digit hr n ≤ digit hs n + 1 := by
  constructor
  · intro h n
    apply inc Z
    intro x hx
    exact (succ _ x).mpr ((h _ _ _ (digit_entry hr n) (digit_entry hs n) x hx).imp_right
      fun e => by rw [e]; exact fun _ => Iff.rfl)
  intro le n k l nk nl i hi
  let m : Mesh Z hw := ⟨n,hr.1.input_mem_of_pairMember nk⟩
  have ki : M.mem i (digit hr m).val := (digit_at hr (n := m) nk).symm ▸ hi
  have si : M.mem i (digit hs m + 1).val := by
    rcases (le_iff_mem_eq _ _).mp (le m) with l|e
    · exact (digit hs m + 1).cardinal.1.transitive _ l i ki
    exact e ▸ ki
  rw [← digit_at hs (n := m) nl]
  exact ((succ (digit hs m) i).mp si).imp_right (Z.1.eq_of_same_members _ _)

/-- A gap of one unit is detected after increasing the mesh beyond
the total fixed error. No external Archimedean assumption is needed. -/
theorem remove_error {a b : Mesh Z hw} (c : Mesh Z hw) (h : ∀ p, a*p ≤ b*p+c) : a ≤ b := by
  apply le_of_not_gt
  intro l
  have e := le_trans (mul_le_mul_of_nonneg_right (step.mp l) (nonneg (c+1))) (h (c+1))
  rw [add_mul,one_mul] at e
  exact (grows c one_pos).not_ge (le_of_add_le_add_left e)

theorem from_error (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s) (c : Mesh Z hw)
    (h : ∀ p, digit hr p ≤ digit hs p + c) : ValueLE_d M r s := by
  apply (value_le (Z := Z) (hw := hw) hr hs).mpr
  intro n
  apply remove_error ((c+1)*n)
  intro p
  calc
    _ ≤ (digit hr p+1)*n := coherent hr n p
    _ ≤ (digit hs p+c+1)*n :=
      mul_le_mul_of_nonneg_right (add_le_add_left (h p) _) n.nonneg
    _ = digit hs p*n + (c+1)*n := by rw [add_assoc,add_mul]
    _ ≤ _ := add_le_add_left (coherent hs p n) _

theorem value_trans (Z : M.Models ZFC) (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (a : ValueLE_d M r s) (b : ValueLE_d M s t)
    (hw : M.IsOmega w) : ValueLE_d M r t := by
  apply from_error hr ht (1+1 : Mesh Z hw)
  intro n
  rw [← add_assoc]
  exact le_trans ((value_le hr hs).mp a n) (add_le_add_left ((value_le hs ht).mp b n) _)

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

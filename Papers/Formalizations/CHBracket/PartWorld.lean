import Formalizations.CHBracket.ElementaryPart

/-!
# The elementary map from the transitive collapse

Its range is precisely the original submodel. In particular we can
pull back truth from the host with arbitrary parameters in the range.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Part
variable {V : World} (M : Part V)

def imageModel := structureOn M.image (M.inh.map M.out)

def iso : MembershipIso M.imageModel M.model where
  f := M.bijection.symm
  exactMem a b := by
    obtain ⟨x,rfl⟩ := M.bijection.surjective a
    obtain ⟨y,rfl⟩ := M.bijection.surjective b
    change M.col x.val ∈ M.col y.val ↔ (M.bijection.symm (M.bijection x)).val ∈
      (M.bijection.symm (M.bijection y)).val
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact M.member_iff x.property

theorem extensional : Extensional M.imageModel := by
  constructor
  intro x y h
  exact Subtype.ext (ZFSet.ext fun z =>
    ⟨fun u => (h ⟨z,M.transitive.subset_of_mem x.property u⟩).mp u,
     fun u => (h ⟨z,M.transitive.subset_of_mem y.property u⟩).mpr u⟩)

def W : World := ⟨M.image,M.transitive,M.inh.map M.out,M.iso.models M.theory M.extensional⟩

def inv (x : Z) : Z := if h : x ∈ M.image then (M.bijection.symm ⟨x,h⟩).val else ∅

theorem inv_at (x : ↥M.image) : M.inv x.val = (M.bijection.symm x).val := by
  rw [inv,dite_eq_left x.property]

theorem inv_col {x} (h : x ∈ M.X) : M.inv (M.col x) = x := by
  exact (M.inv_at (M.bijection ⟨x,h⟩)).trans
    (congrArg Subtype.val (M.bijection.symm_apply_apply ⟨x,h⟩))

theorem inv_mem {x} (h : x ∈ M.W.U) : M.inv x ∈ M.X := by
  rw [M.inv_at ⟨x,h⟩]
  exact Subtype.property _

theorem col_inv {x} (h : x ∈ M.W.U) : M.col (M.inv x) = x := by
  rw [M.inv_at ⟨x,h⟩]
  exact congrArg Subtype.val (M.bijection.apply_symm_apply ⟨x,h⟩)

def uncollapse : Elementary M.W V where
  j := M.inv
  maps h := M.subset (M.inv_mem h)
  transfer φ ρ := by
    refine (M.iso.holds φ ρ).trans ((M.transfer φ (M.iso.transport ρ)).trans ?_)
    apply iff_of_eq
    apply congrArg (fun η : Env V.M _ => Formula.satisfies η φ)
    apply congrArg₂ (@Env.mk V.M _)
    · exact funext fun i => Subtype.ext (M.inv_at (ρ.bound i)).symm
    exact funext fun i => Subtype.ext (M.inv_at (ρ.free i)).symm

theorem fixed {x : Z} (h : ∀ y ∈ x, y ∈ M.X ∧ M.col y = y) : M.col x = x := by
  apply ZFSet.ext
  intro z
  rw [M.predecessor]
  constructor
  · rintro ⟨y,_,p,rfl⟩
    rwa [(h _ p).2]
  exact fun p => ⟨z,(h _ p).1,p,(h _ p).2⟩

theorem internal {x} (h : x ∈ M.X) (e : M.col x = x) : x ∈ M.W.U :=
  e ▸ M.hit h

end Part

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

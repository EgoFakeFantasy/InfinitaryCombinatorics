import Formalizations.CHBracket.MixedPalette
import Formalizations.CHBracket.QuotientSets

/-!
# Pulling finite sets back to the ambient model

An internal enumeration in the extension takes its values in a
ground set. Pull back the entire finite function, then take its
range. In particular a set of colours chosen in the extension
is already a ground parameter.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

theorem pull_finite {B : M.Domain} {X : A.N.Domain}
    (fin : Finite_d (pairing A.map.zfc) (A.e A.P.ω) X)
    (sub : A.N.MemberSubset X (A.e B)) : ∃ Y, M.MemberSubset Y B ∧ A.e Y = X := by
  have z := ZFC.models_zf_l A.P.z
  have w := ZFC.models_zf_l A.map.zfc
  let I := pairing A.map.zfc
  obtain ⟨n,i,j⟩ := fin
  obtain ⟨m,f,k,_,b⟩ := ZF.small_enumeration_l I w (ZF.omega_cardinal_l I w A.map.nat) i j
  have g : A.N.IsSetFunctionFromTo I f m (A.e B) := by
    refine ⟨b.1.1.1,b.1.1.2.1,?_⟩
    intro x h
    obtain ⟨y,v,t⟩ := b.1.1.2.2 _ h
    exact ⟨y,sub _ v,t⟩
  obtain ⟨a,s,_,t,rfl,rfl⟩ := image_finite_function_pull_l z w A.e A.map.inj A.map.full
    A.P.hw A.map.nat k g
  obtain ⟨Y,l⟩ := ZF.exists_range_of_setFunction z (pairing A.P.z) t.1 t.2.1
  refine ⟨Y,fun _ h => t.output_mem_of_pairMember ((l _).mp h).choose_spec,?_⟩
  apply w.1.eq_of_same_members
  intro y
  constructor
  · intro m
    obtain ⟨c,o,rfl⟩ := (A.map.full _ _).mp m
    obtain ⟨v,q⟩ := (l _).mp o
    exact b.1.1.output_mem_of_pairMember (A.entry_iff.mp q)
  intro h
  obtain ⟨x,_,p⟩ := b.2 _ h
  obtain ⟨r,u,e,rfl,rfl⟩ := image_entry_pull_l A.ground_kp w.1 A.e A.map.inj A.map.full p
  exact A.mem_iff.mpr ((l _).mpr ⟨r,e⟩)

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
include t

theorem pull_colours {X} (sub : A.N.MemberSubset X (A.e d)) :
    ∃ Y, M.MemberSubset Y d ∧ A.e Y = X :=
  A.pull_finite ⟨A.e d,A.mem_iff.mpr t.table.hd,
    ZF.exists_inclusionInjection (ZFC.models_zf_l A.map.zfc) (pairing A.map.zfc) sub⟩ sub

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

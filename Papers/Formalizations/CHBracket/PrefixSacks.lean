import Formalizations.CHBracket.PrefixCapture

/-!
# A genuine Sacks generic after any bounded stock of parameters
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
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}
namespace Stage
variable {A : Mixed M} (t : A.Stage i) {Z W : A.N.Domain}

structure SacksStep (t : A.Stage i) where
  two : t.N.Domain
  top : t.N.Domain
  Q : t.N.Domain
  V : t.N.Domain
  trees : BinaryTree.Order (pairing t.map.zfc) (t.e A.P.ω) two top Q V false
  H : A.N.Domain
  sub : A.N.MemberSubset H (t.j Q)
  gen : Generic_d t.N Q V Q (fun q => A.N.mem (t.j q) H)

theorem sacks_step {β C T} (l : A.P.Row β C T) (s : M.SuccessorOf β i)
    (b : M.mem β A.length) (step : A.P.TreeStep i t.B t.R C T) :
    Nonempty t.SacksStep := by
  obtain ⟨η,v,H,h,g⟩ := A.P.tree_generic t.row l A.last s
    (A.P.ordinal.transitive.memberSubset b) step A.gen t.pre
  obtain ⟨w,k,r⟩ := (TreeFactor.formula_iff t.map.zfc Sacks.test η).mp v
  obtain ⟨B,o⟩ := BinaryTree.sacks_order t.map.zfc r
  have e : w = t.e A.P.ω := t.map.zfc.1.eq_of_same_members _ _ fun x =>
    ⟨k.2 _ t.map.nat.1 x,t.map.nat.2 _ k.1 x⟩
  subst w
  exact ⟨⟨B,_,_,_,o,H,h,g⟩⟩

end Stage

theorem later_sacks (k : M.mem γ A.length) :
    ∃ i, M.MemberSubset γ i ∧ ∃ t : A.Stage i, Nonempty t.SacksStep := by
  obtain ⟨α,β,δ,_,B,R,C,T,_,_,d,e,s,_,r,_,a,c,_,t,_⟩ :=
    A.P.block A.ready.2.1.2.1.isLimitOrdinal k
  have m := A.P.ordinal.transitive _ d _ r.predecessor_mem
  have n := A.P.ordinal.transitive _ m _ s.predecessor_mem
  obtain ⟨V⟩ := A.stage n
  obtain ⟨rfl,rfl⟩ := A.P.unique a V.row
  exact ⟨α,A.P.even_large e (A.P.ordinal.mem n),V,V.sacks_step c s m t⟩

theorem simultaneous_sacks (a : A.Early Z) (b : A.Early W) :
    ∃ i, ∃ t : A.Stage i, t.Contains Z ∧ t.Contains W ∧ Nonempty t.SacksStep := by
  obtain ⟨_,k,v⟩ := A.both_early a b
  obtain ⟨i,m,t,e⟩ := A.later_sacks k
  exact ⟨i,t,(v i m t).1,(v i m t).2,e⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

import Formalizations.CHBracket.FanPerfect
import Formalizations.CHBracket.MixedLast
import Formalizations.CHBracket.RowSacksProperty

/-!
# The ground-model tests lemma for the actual alternating iteration

A prescribed answer set can be any member of the intermediate model.
The same ground family is used at every prefix.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
variable {c d h f g M N₀ V : S.Domain}
variable {N : Structure.{1}}
namespace Guest
variable (δ : Guest S N w)
local notation "I" => pairing δ.source
local notation "J" => pairing δ.target
variable {p' s' E' : N.Domain}

theorem tests {B' T' Q' R'} (r : Catalogue I w B T K c L)
    (ord : BinaryTree.Order J (δ.e w) B' T' Q' R' false) :
    Last.Tests_d J (δ.e w) Q' R' (δ.e L) := by
  have h := ((ord.cond T').mp ord.top).1
  have t := δ.digits r.digits
  obtain rfl := BinaryTree.unique_space δ.target t h.1 (δ.space r.space) h.2.1
  obtain rfl := BinaryTree.two_unique δ.target t h.1
  intro x p
  obtain ⟨U,k,g,F,V,s⟩ := δ.schedule r ((ord.cond _).mp p).1
  exact ⟨δ.e U,δ.mem.mpr k,fun H _ => Schedule.answers δ.target δ.nat ord p s H⟩

end Guest
end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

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
open Fan

theorem bound (s : M.IsFunctionSpace (pairing A.P.z) X A.P.ω A.P.ω) :
    Bounding.Cofinal_d (pairing t.map.zfc) (t.e A.P.ω) (t.e X) := by
  obtain ⟨f,g⟩ := A.count
  exact (Bounding.checked_iff A.P.z (A.P.stable t.row).1.base t.map.zfc t.e
    t.map.checks).mp (A.P.bounding f g s t.row t.pre.generic)

def guest : Guest M t.N A.P.ω :=
  ⟨A.P.z,t.map.zfc,t.e,t.map.inj,t.map.full,A.P.hw,t.map.nat,
    fun _ => t.bound,fun _ => t.sacks_property⟩

end Stage

open Fan

theorem ground_tests {B T K c L} (r : Catalogue (pairing A.P.z) A.P.ω B T K c L) :
    A.GroundTests L :=
  fun t P => t.guest.tests r P.trees

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

import Formalizations.CHBracket.TailComposition
import Formalizations.CHBracket.MixedGradePatch

/-!
# The checked successor order and its quotient in the intermediate extension

Haoxuan Ye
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

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open ReadingRows Axiomatization
variable {g₀ : t.GradingData} {i₀ m₀ n₀ r₀ p₀ q₀ F₀ C₀ : M.Domain}
variable {F C Z n j' i' p' q' : A.N.Domain}

theorem root_generic : RootFilter t.T.first A.length t.G := root_filter (T := t.T) t.gen

theorem tail_read :
    A.N.mem (A.e r) P.Q ↔ InTail t.T.first A.length t.G r := by
  refine P.tail.read.trans ⟨?_,?_⟩
  · rintro ⟨a,u,h⟩
    exact ⟨((P.L.single _ _).mp u).1,a,h,((P.L.single _ _).mp u).2⟩
  rintro ⟨m,a,h,u⟩
  exact ⟨a,(P.L.single _ _).mpr ⟨m,u⟩,h⟩

def system : TailSystem t.successorOrder where
  α := A.e A.length
  G := P.G
  Q := P.Q
  cut := A.mem_iff.mpr t.T.move
  level := by
    intro a h
    obtain ⟨b,m,rfl⟩ := (P.filter _).mp h
    exact A.level_iff.mp (root_generic.has _ m)
  up := by
    intro a b u l r
    obtain ⟨p,e,rfl⟩ := (P.filter _).mp u
    obtain ⟨q,_,rfl⟩ := (A.map.full t.T.first.B _).mp l.1
    exact P.filter.read.mpr (root_generic.up _ _ e (A.level_iff.mpr l) (A.entry_iff.mpr r))
  pair := by
    intro a b u v
    obtain ⟨p,e,rfl⟩ := (P.filter _).mp u
    obtain ⟨q,f,rfl⟩ := (P.filter _).mp v
    obtain ⟨z,m,h,l⟩ := root_generic.pair _ _ e f
    exact ⟨_,P.filter.read.mpr m,A.entry_iff.mp h.2,A.entry_iff.mp l.2⟩
  live := by
    intro p
    constructor
    · intro h
      obtain ⟨r,m,rfl⟩ := (P.tail _).mp h
      obtain ⟨hr,a,g,l⟩ := P.tail_read.mp h
      exact ⟨A.mem_iff.mpr hr,_,P.filter.read.mpr g,A.cut_iff.mp l⟩
    rintro ⟨h,a,g,l⟩
    obtain ⟨r,m,rfl⟩ := (A.map.full t.T.first.B _).mp h
    obtain ⟨z,u,rfl⟩ := (P.filter _).mp g
    exact P.tail_read.mpr ⟨m,_,u,A.cut_iff.mpr l⟩

theorem mod_order :
    P.system.Le (A.e s) (A.e r) ↔ Below t.T.first A.length t.G r s := by
  constructor
  · rintro ⟨a,g,p,m,⟨v,l⟩,u⟩
    obtain ⟨b,h,rfl⟩ := (P.filter _).mp g
    obtain ⟨q,_,rfl⟩ := (A.map.full t.T.first.B _).mp m
    exact ⟨_,_,h,⟨A.rebase_iff.mpr v,A.cut_iff.mpr l⟩,A.entry_iff.mpr u⟩
  rintro ⟨b,q,h,⟨v,l⟩,u⟩
  exact ⟨_,P.filter.read.mpr h,_,A.mem_iff.mpr (t.T.first.rebase_le v).1,
    ⟨A.rebase_iff.mp v,A.cut_iff.mp l⟩,A.entry_iff.mp u⟩

theorem mod_keep :
    P.system.Keep g₀.actual (A.e i) (A.e j) (A.e r) (A.e s) ↔
      Preserved g₀.first A.length t.G i j r s := by
  constructor
  · rintro ⟨a,g,p,m,⟨v,l⟩,u,k⟩
    obtain ⟨b,h,rfl⟩ := (P.filter _).mp g
    obtain ⟨q,_,rfl⟩ := (A.map.full t.T.first.B _).mp m
    exact ⟨_,_,h,⟨A.rebase_iff.mpr v,A.cut_iff.mpr l⟩,A.entry_iff.mpr u,A.keep_iff.mpr k⟩
  rintro ⟨b,q,h,⟨v,l⟩,u,k⟩
  exact ⟨_,P.filter.read.mpr h,_,A.mem_iff.mpr (t.T.first.rebase_le v).1,
    ⟨A.rebase_iff.mp v,A.cut_iff.mp l⟩,A.entry_iff.mp u,A.keep_iff.mp k⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

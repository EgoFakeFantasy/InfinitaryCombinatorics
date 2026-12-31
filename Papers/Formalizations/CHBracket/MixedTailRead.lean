import Formalizations.CHBracket.MixedTail
import Formalizations.CHBracket.TailSequences
import MadBlockImage

/-!
# Reading a new sequence by a ground table

Only the product of the ground natural numbers and the ground conditions
is needed as the domain of the reading. The sequence may itself be new.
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

def SequenceTable (F : A.N.Domain) (F₀ : M.Domain) :=
  ∀ n, M.mem n A.P.ω → ∀ p, Hit t.T.first A.length t.G F₀ n p ↔
    A.N.mem (A.e p) P.Q ∧ Rd_entry_d (A.e n) (A.e p) F

theorem sequence_table (F : A.N.Domain) : ∃ R, P.SequenceTable F R := by
  obtain ⟨X,x⟩ := KP.kprod_exists_l A.ground_kp A.P.ω t.T.first.B
  obtain ⟨R,u⟩ := reading (t := t) X F
  refine ⟨R,?_⟩
  intro n hn p
  have f := root_generic (t := t)
  constructor
  · intro h
    have m := f.hit_tail h
    obtain ⟨z,k,v⟩ := (f.hit_iff m).mp h
    exact ⟨P.tail_read.mpr m,_,A.pair_iff.mp k,(u _ ((x _).mpr ⟨_,hn,_,m.1,k⟩)).mpr v⟩
  rintro ⟨h,z,k,v⟩
  have m := P.tail_read.mp h
  obtain ⟨y,l⟩ := (kp_pair_l A.ground_kp).total n p
  have eq := kpair_unique_l _ A.map.zfc.1 k (A.pair_iff.mp l)
  exact (f.hit_iff m).mpr ⟨y,l,(u _ ((x _).mpr ⟨_,hn,_,m.1,l⟩)).mp (eq ▸ v)⟩

theorem pull_budget (b : g₀.actual.Budget C) :
    ∃ D, g₀.first.Budget D ∧ A.e D = C := by
  obtain ⟨X,x⟩ := KP.kprod_exists_l A.ground_kp g₀.first.E A.P.ω
  have sub : A.N.MemberSubset C (A.e X) := by
    intro z m
    obtain ⟨i,h,n,v,k,_⟩ := b.1.1 _ m
    obtain ⟨r,u,rfl⟩ := (A.map.full g₀.first.E _).mp h
    obtain ⟨s,e,rfl⟩ := (A.map.full A.P.ω _).mp v
    obtain ⟨y,l⟩ := (kp_pair_l A.ground_kp).total r s
    exact (A.map.full _ _).mpr ⟨_,(x _).mpr ⟨_,u,_,e,l⟩,
      kpair_unique_l _ A.map.zfc.1 (A.pair_iff.mp l) k⟩
  obtain ⟨D,_,f,rfl⟩ := Mad.Blocks.finite_pull A.P.z A.map.zfc A.e A.map.inj A.map.full
    A.P.hw A.map.nat sub b.2
  exact ⟨D,⟨A.mask_iff.mpr b.1,f⟩,rfl⟩

theorem pull_back (b : g₀.actual.BackOf (A.e A.length) (A.e C₀)) :
    g₀.first.BackOf A.length C₀ := by
  intro i ei n hn k
  exact (b _ (A.mem_iff.mpr ei) _ (A.mem_iff.mpr hn) (A.entry_iff.mp k)).imp
    (fun e => A.map.inj e) A.mem_iff.mp

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

import Formalizations.CHBracket.MixedTailRead
import Formalizations.CHBracket.StageChain

/-!
# Descent and stabilization of the interpreted ground table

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

theorem table_final (iv : g₀.actual.Intervals) (seq : P.system.Sequence g₀.actual F)
    (u : P.SequenceTable F F₀) (ei : g₀.first.Active i) (ia : ¬ M.mem i A.length)
    (hm : M.mem m₀ A.P.ω) (v : Rd_entry_d (A.e n₀) p F)
    (k : P.system.Stays g₀.actual F (A.e i) (A.e m₀) (A.e n₀) p) :
    Final g₀.first A.length t.G F₀ i m₀ n₀ := by
  intro j hj jn l hl jl q r x y
  exact (P.mod_keep (g₀ := g₀)).mp (P.system.eventually A.map.nat iv seq
    (A.mem_iff.mpr ei) (fun a => ia (A.mem_iff.mp a)) (A.mem_iff.mpr hm) v k
    (fun a => jn (A.mem_iff.mp a)) (A.mem_iff.mpr jl)
    ((u _ hj _).mp x).2 ((u _ hl _).mp y).2)

theorem table_chain (iv : g₀.actual.Intervals) (seq : P.system.Sequence g₀.actual F)
    (u : P.SequenceTable F F₀) : Chain g₀.first A.length t.G F₀ := by
  refine ⟨A.P.hw,?_,?_,?_⟩
  · intro n hn
    obtain ⟨p,m,v⟩ := seq.fn.2.2 _ (A.mem_iff.mpr hn)
    obtain ⟨r,_,rfl⟩ := (P.tail _).mp m
    exact ⟨r,(u _ hn _).mpr ⟨m,v⟩⟩
  · intro j l hj hl jl p q m n
    exact P.mod_order.mp (seq.descends _ _ _ _ (A.mem_iff.mpr jl)
      ((u _ hj _).mp m).2 ((u _ hl _).mp n).2)
  intro i ei ia m hm
  obtain ⟨n,p,h,k⟩ := seq.stable _ (A.mem_iff.mpr ei)
    (fun a => ia (A.mem_iff.mp a)) _ (A.mem_iff.mpr hm)
  obtain ⟨a,v,rfl⟩ := (A.map.full A.P.ω _).mp (seq.fn.input_mem_of_pairMember h)
  exact ⟨a,v,P.table_final iv seq u ei ia hm h k⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

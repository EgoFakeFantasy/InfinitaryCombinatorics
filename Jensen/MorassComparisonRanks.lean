import MorassComparisonGaps

/-! # Placing all cofinal marks by a single rank map

The order on the downward closure may insert unmarked paths at
arbitrary positions. Restrict its enumeration to the selected threads
and change the domain back to the ordinals indexing them.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate ThreadRanks_d / threadRanks_m (G D h S u T w F) in M :=
  ⟪Arrow_d(u,w,F) ∧ ∀ y b, rd_entry0_sat_l(y,b,F) →
    ∃ q, Thread_d(G,D,h,S,y,q) ∧ rd_entry0_sat_l(q,b,T)⟫

structure ThreadRanks (Z : M.Models ZF) (G D h S u Q P T w F : M.Domain) : Prop where
  line : ThreadLine Z G D h S u Q
  num : Numbered Z D h P T w
  sub : M.MemberSubset Q P
  rank : ThreadRanks_d G D h S u T w F

theoremₛ ThreadLine.rank (line : ThreadLine Z G D h S u Q)
    (num : Numbered Z D h P T w) (sub : M.MemberSubset Q P) :
    ∃ F, ThreadRanks Z G D h S u Q P T w F := by
  let I := pairs Z
  obtainₛ F,fn,read := ⟪y ∈ u ↦ b ∈ w | ∃ q, Thread_d(G,D,h,S,y,q) ∧
    rd_entry0_sat_l(q,b,T)⟫ using I
  case total =>
    intro y yu
    obtain ⟨q,mq,d⟩ := line.get yu
    obtain ⟨b,r⟩ := num.image (sub _ mq)
    exact ⟨b,q,d,r⟩
  case unique =>
    rintro y yu b c ⟨q,d,r⟩ ⟨p,e,s⟩
    obtain rfl := line.unique yu d e
    exact num.eq r s
  case bound =>
    rintro _ _ _ ⟨_,_,s⟩
    exact num.level s
  refine ⟨F,line,num,sub,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,fun _ _ e => ((read _ _).mp e).2⟩
  intro t y a b ta yb
  obtain ⟨tu,p,d,r⟩ := (read _ _).mp ta
  obtain ⟨yu,q,e,s⟩ := (read _ _).mp yb
  refine ⟨fun ty => (num.order r s).mp (line.lt yu ty d e),?_⟩
  intro ab
  rcases line.nodes.1.compare_eq_l Z.1 tu yu with rfl|ty|yt
  · obtain rfl := line.unique tu d e
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (num.eq r s ▸ ab)).elim
  · exact ty
  exact (num.asymm d.1 e.1 ((num.order r s).mpr ab) (line.lt tu yt e d)).elim

namespace ThreadRanks
variable (ranks : ThreadRanks Z G D h S u Q P T w F)
include ranks

theoremₛ value (yu : M.mem y u) (q₀ : Thread_d G D h S y q) (qb : Rd_entry_d q b T) :
    Rd_entry_d y b F := by
  obtain ⟨c,yc⟩ := ranks.rank.1.get yu
  obtain ⟨p,p₀,pc⟩ := ranks.rank.2 _ _ yc
  obtain rfl := ranks.line.unique yu p₀ q₀
  exact ranks.num.eq pc qb ▸ yc

theoremₛ lower (yb : Rd_entry_d y b F) (r₀ : Rd_entry_d r c T)
    (cb : M.mem c b) (mr : M.mem r Q) :
    ∃ t, M.mem t y ∧ Rd_entry_d t c F := by
  obtain ⟨t,tu,s⟩ := ranks.line.read mr
  have tc := ranks.value tu s r₀
  exact ⟨t,(ranks.rank.1.strict tc yb).mpr cb,tc⟩

end ThreadRanks

end InfinitaryCombinatorics.Jensen.Morass

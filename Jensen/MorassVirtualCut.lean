import MorassVirtualRoom
import MorassSplitRow

/-! # Taking the rank of the projected path as a cut

A strict predecessor of the cut which lies above the old marks
comes from the original source. This gives gap bounds for the
whole open prefix, even at a limit with no last lower mark.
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

namespace Fan
variable (fan : Fan Z G D h S y Q i k g x a)
include fan

theoremₛ virtual_gaps (vp : VirtualPath_d G D h S i k g x a p)
    (ranks : ThreadRanks Z G D h S y Q P T w F)
    (pd : Rd_entry_d p d T) (gate : Gate_d D h P T w k f) (ad : Rd_entry_d a d f)
    (vd : M.mem v d) : (∃ t, Rd_entry_d t v f) ∨ RankBound_d F y v := by
  by_cases n : RankBound_d F y v
  · exact .inr n
  have num := ranks.num
  obtain ⟨r,mr,rv⟩ := num.preimage (num.wo.transitive _ (num.level pd) _ vd)
  have fresh (t) (mt : M.mem t Q) (rt : UnderPath_d D r t) : False := by
    obtain ⟨z,zy,t₀⟩ := fan.read mt
    obtain ⟨c,tc⟩ := num.image (ranks.sub _ mt)
    refine n ⟨z,zy,c,ranks.value zy t₀ tc,?_⟩
    rcases rt with rfl|e
    · exact .inl (num.eq rv tc)
    exact .inr ((num.order rv tc).mp e)
  obtain ⟨b,ray⟩ := fan.virtual_pull vp num.lim (num.path mr) ((num.order rv pd).mpr vd) fresh
  exact .inl ⟨b,gate.prefix num ad pd ray.shadow rv⟩

theoremₛ virtual_cut (vp : VirtualPath_d G D h S i k g x a p)
    (ranks : ThreadRanks Z G D h S y Q P T w F)
    (pd : Rd_entry_d p d T) (room : StraightRoom D h P)
    (app : Append_d D h E w A)
    (read : ∀ k f, Rd_entry_d k f A ↔ Gate_d D h P T w k f) :
    CutLift_d E S F h i k g x y a d := by
  have num := ranks.num
  obtain ⟨f,gate,ad,_⟩ := num.straight_gate room vp.2.1 pd
  refine ⟨f,⟨fan.kh,w,A,app.last,(read _ _).mpr gate⟩,ad,?_,?_⟩
  · intro t tx z b tz kb
    obtain ⟨r,mr,r₀⟩ := fan.get (fan.zy tx tz)
    obtain ⟨c,rc⟩ := num.image (ranks.sub _ mr)
    exact ⟨c,ranks.value (fan.zy tx tz) r₀ rc,
      gate.prefix num ad pd (fan.virtual_ray vp tx tz kb r₀).shadow rc⟩
  intro b ba z bz v vz
  obtain ⟨_,_,c⟩ := fan.cell fan.kh
  have zd := ((gate.arrow num c).2 _ _ _ _ bz ad).mp ba
  exact fan.virtual_gaps vp ranks pd gate ad ((num.wo.mem (num.level pd)).transitive _ zd _ vz)

theoremₛ virtual_extension (lim : M.IsLimitOrdinal h)
    (vp : VirtualPath_d G D h S i k g x a p)
    (base : Base Z ω κ) (hk : M.mem h κ) (width : NarrowLevels_d D h κ)
    (sites : SplitSites_d G D h S) (rigid : RigidSites_d G D h S)
    (gaps : ComparisonGaps_d G D h S) :
    ∃ P T w, M.MemberSubset Q P ∧ M.mem p P ∧
      Extension Z D h P T w ∧ M.mem w κ ∧ StraightRoom D h P := by
  have ctx : Limit Z D h := ⟨fan.toStage,lim⟩
  have inc := fan.straight_includes fan.straight
  have jump := fan.jumps fan.law sites gaps
  obtain ⟨q,mq⟩ := fan.chain.1
  have pause := fan.higher_pauses lim fan.law sites rigid inc vp.1 mq (fan.virtual_above vp lim mq)
  obtain ⟨W,chain,ord,sub,last,recurs⟩ := fan.virtual_chain lim vp jump
  obtain ⟨P,T,w,slides,wp,ext,wk⟩ := chain.last_recurrent ctx base hk width inc
    fan.straight ord recurs last.1 last.2 pause
  have qp : M.MemberSubset Q P := fun _ m => wp _ (sub _ m)
  exact ⟨P,T,w,qp,wp _ last.1,ext,wk,fan.virtual_room lim vp slides qp jump pause⟩

end Fan

end InfinitaryCombinatorics.Jensen.Morass

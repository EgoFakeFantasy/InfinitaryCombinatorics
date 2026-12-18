import LaverPure
import PureLetters

/-! Pure decision for internal Laver trees using the same barriers as the properness proof. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

theoremₛ pure_choice (hw : M.IsOmega ω) (pos : order) (m : aux)
    (tab : Bounding.Table M ω A T H)
    (cut : ∀ p, M.mem p C ↔ M.mem p A ∧ Trunk_d pairs ω p t) :
    Narrow.PureChoice M A T H C := by
  refine ⟨fun p hp => ((cut p).mp hp).1,?_⟩
  intro p hp i x
  obtain ⟨pa,tr⟩ := (cut p).mp hp
  obtainₛ D,law := ⟪r ∈ A | Bounding.mark_sat_l(H,i,x,r)⟫
  by_cases good : Good_d pairs ω S A D t p
  · obtain_dep ⟨q,hq,qp,stem,bar⟩ := good
    refine ⟨q,(cut q).mpr ⟨hq,stem⟩,(pos.2.2.2 q p).mpr ⟨hq,pa,qp⟩,.inl ?_⟩
    intro r hr rq
    have sub := ((pos.2.2.2 r q).mp rq).2.2
    obtain_dep ⟨v,vr,d,hd,dd,inc⟩ := bar r sub (tall Z hw m (forget Z hw pos m hr))
    obtain_dep ⟨s,hs,sr,sd⟩ := cone_below Z hw pos m hr hd vr
      (fun y hy => inc y (sub y hy))
    exact ⟨s,hs,(pos.2.2.2 s r).mpr ⟨hs,hr,sr⟩,tab.down d s hd hs
      ((pos.2.2.2 s d).mpr ⟨hs,hd,sd⟩) i x ((law d).mp dd).2⟩
  obtain_dep ⟨q,hq,qp,stem,miss⟩ := avoid_barrier Z hw pos m pa tr.1
    (tr.2.2 t tr.1 (fun _ h => h)) good
  refine ⟨q,(cut q).mpr ⟨hq,stem⟩,(pos.2.2.2 q p).mpr ⟨hq,pa,qp⟩,.inr ?_⟩
  intro r hr rq mark
  exact miss r hr ((pos.2.2.2 r q).mp rq).2.2 ((law r).mpr ⟨hr,mark⟩)

/-- Strengthen without changing the trunk, making one value dense at
each position of the requested initial segment. -/
theoremₛ read_block (hw : M.IsOmega ω) (pos : order) (m : aux)
    (tab : Bounding.Table M ω A T H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs ω a) (hp : M.mem p A) (tr : Trunk_d pairs ω p t)
    (hd : M.mem d ω) :
    ∃ q, M.mem q A ∧ Trunk_d pairs ω q t ∧ M.MemberSubset q p ∧ Narrow.Reads_d M A T H d q := by
  obtainₛ C,cut := ⟪r ∈ A | trunk_sat_l(ω,r,t)⟫ using pairs
  obtain_dep ⟨q,hq,qp,yes⟩ := Narrow.pure_block Z hw tab valid fa
    (pure_choice Z hw pos m tab cut) ((cut p).mpr ⟨hp,tr⟩) d hd
  obtain ⟨qa,stem⟩ := (cut q).mp hq
  exact ⟨q,qa,stem,((pos.2.2.2 q p).mp qp).2.2,yes⟩

end Laver
end InfinitaryCombinatorics.CountableSupport

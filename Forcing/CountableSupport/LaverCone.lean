import LaverProper
import MillerBranch
import RowSeparative
import SuccessorBasis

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

theoremₛ cone_at (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (hx : M.mem x p) : ∃ q, M.mem q A ∧ Narrow_d M p x q := by
  have tree := (m.2.1 p).mp (forget Z hw pos m hp)
  obtain_dep ⟨s,hs,xs,split⟩ := tree.2.2 x hx
  obtain_dep ⟨q,hq,_,law⟩ := restrict Z hw pos m hp hs split
  refine ⟨q,hq,fun y hy => ((law y).mp hy).1,?_⟩
  intro y hy
  obtain ⟨yp,ys|sy⟩ := (law y).mp hy
  · exact Miller.compare Z hw m (tree.1.1 y yp) (tree.1.1 x hx) (tree.1.1 s hs) ys xs
  · exact .inr (go xs sy)

include Z in
theoremₛ separative (hw : M.IsOmega ω) (pos : order) : Separative_d M A T := by
  obtain_dep ⟨B,R,m⟩ := auxiliary Z hw pos
  intro p hp q hq cmp
  have edge := pos.2.2.2
  refine (edge p q).mpr ⟨hp,hq,fun w hw' => ?_⟩
  obtain_dep ⟨r,hr,sub,guide⟩ := cone_at Z hw pos m hp hw'
  obtain_dep ⟨u,hu,ur,uq⟩ := cmp r hr ((edge r p).mpr ⟨hr,hp,sub⟩)
  have mu := forget Z hw pos m hu
  obtain_dep ⟨s,hs,_⟩ := ((m.2.1 u).mp mu).2.1
  exact ((edge u q).mp uq).2.2 w (reaches Z hw m mu hs
    ((trees Z pos hp).2.1.1 w hw') (fun z hz _ => guide z (((edge u r).mp ur).2.2 z hz)))

theoremₛ sepFactor : SepFactor.{u} formula := by
  intro N z η sat
  obtain_dep ⟨w,hw,pos⟩ := (TreeFactor.formula_iff z test η).mp sat
  exact separative z hw pos

theoremₛ realSized : RealSized.{u} formula := by
  intro N z η sat w H k hw power _ cap
  obtain_dep ⟨a,ha,pos⟩ := (TreeFactor.formula_iff z test η).mp sat
  have eq := z.1.eq_of_same_members a w (fun x => ⟨ha.2 _ hw.1 x,hw.2 _ ha.1 x⟩)
  subst a
  obtain_dep ⟨B,R,m⟩ := auxiliary z hw pos
  have sub : N.MemberSubset (η.bound 1) B := fun _ h => forget z hw pos m h
  obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l z) (pairing z) sub
  obtain_dep ⟨g,hg⟩ := Miller.size_le z hw m power cap
  exact ZF.exists_compositionInjection (ZFC.models_zf_l z) (pairing z) hf hg

end Laver
end InfinitaryCombinatorics.CountableSupport

import LaverIteration
import MillerProper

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Trunk_d / trunk_m (ω p t) in M using I :=
  ⟪t ∈ p ∧ (∀ x ∈ p, x ⊆ t ∨ t ⊆ x) ∧
    ∀ x ∈ p, t ⊆ x → Miller.split_sat_l(ω,p,x)⟫

theoremₛ trees (pos : order) (hp : M.mem p A) : Condition_d pairs ω S p :=
  (read Z _ _ _).mp (((pos.2.1 p).mp hp).2)

theoremₛ member (pos : order) (hp : Condition_d pairs ω S p) : M.mem p A :=
  (pos.2.1 p).mpr ⟨hp.2.1.1,(read Z _ _ _).mpr hp⟩

theoremₛ auxiliary (hw : M.IsOmega ω) (pos : order) :
    ∃ B R, Miller.Poset_d pairs ω B R S := by
  obtain_dep ⟨B,R,Y,m⟩ := poset_exists Z hw
  have eq := Z.1.eq_of_same_members Y S fun x =>
    (m.1 x).trans (((read Z _ _ _).mp pos.1).1 x).symm
  exact ⟨B,R,eq ▸ m⟩

theoremₛ forget (hw : M.IsOmega ω) (pos : order) (m : aux) (hp : M.mem p A) : M.mem p B :=
  (m.2.1 p).mpr (miller Z hw (trees Z pos hp))

theoremₛ stem_le (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (stem : Trunk_d pairs ω p t)
    (split : Split_d pairs ω p x) : M.MemberSubset t x := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨a,ha,_,u,hu,su⟩ := split o ho
  obtain_dep ⟨b,_,ab,v,hv,sv⟩ := split a ha
  apply Classical.byContradiction
  intro no
  have ut := child Z hw m ((trees Z pos hp).2.1.1 t stem.1) su no (stem.2.1 u hu).symm
  have vt := child Z hw m ((trees Z pos hp).2.1.1 t stem.1) sv no (stem.2.1 v hv).symm
  have eq := siblings Z m ((trees Z pos hp).2.1.1 t stem.1) su sv ut vt
  exact (KP.mem_irrefl_d kp b (eq ▸ ab)).elim

theoremₛ fork (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (split : Split_d pairs ω p x) :
    ∀ y, M.mem y p → M.MemberSubset x y → Split_d pairs ω p y := by
  obtain_dep ⟨_,_,t,stem⟩ := trees Z pos hp
  have tx := stem_le Z hw pos m hp stem split
  exact fun y hy xy => stem.2.2 y hy (go tx xy)

theoremₛ restrict (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (xt : M.mem x p) (split : Split_d pairs ω p x) :
    ∃ q, M.mem q A ∧ Trunk_d pairs ω q x ∧
      ∀ y, M.mem y q ↔ M.mem y p ∧ Cone_d M x y := by
  obtainₛ q,law := ⟪y ∈ p | Miller.cone_sat_l(x,y)⟫
  have tree := (trees Z pos hp).2.1
  have sub : M.MemberSubset q p := fun y hy => ((law y).mp hy).1
  have root : Trunk_d pairs ω q x := by
    refine ⟨(law x).mpr ⟨xt,.inl fun _ e => e⟩,fun y hy => ((law y).mp hy).2,?_⟩
    intro y hy xy n hn
    obtain_dep ⟨a,ha,na,v,hv,e⟩ := fork Z hw pos m hp split y (sub y hy) xy n hn
    exact ⟨a,ha,na,v,(law v).mpr ⟨hv,.inr (go xy (Fseq_end_d.subset_l pairs e))⟩,e⟩
  refine ⟨q,member Z pos ⟨m.1,⟨go sub tree.1,?_⟩,x,root⟩,root,law⟩
  intro y hy v vs vy
  refine (law v).mpr ⟨tree.2 y (sub y hy) v vs vy,?_⟩
  rcases ((law y).mp hy).2 with yx | xy
  · exact .inl (go vy yx)
  exact compare Z hw m vs (tree.1 x xt) (tree.1 y (sub y hy)) vy xy

end Laver
end InfinitaryCombinatorics.CountableSupport

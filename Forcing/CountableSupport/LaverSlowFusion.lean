import LaverPlay

/-! Fusing a sequence with just one extra alternative at each stage. -/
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

local_alias "game" => Play pairs ω S A T H F J z E X

/-- Every trunk ever placed on a list is covered by a condition
at every stage. Earlier stages cover by refinement, and later ones
retain the slot. -/
theoremₛ covers_live (hw : M.IsOmega ω) (run : game)
    (il : Entry_d M i L E) (jk : Entry_d M j K E) (hx : Live_d pairs ω K x) :
    ∃ n p, Entry_d M n p L ∧ M.mem x p := by
  obtain_dep ⟨n,p,np,tr⟩ := hx
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i (run.fn.input_mem_of_pairMember il)
      j (run.fn.input_mem_of_pairMember jk) with eq | lt | gt
  · have ij := Z.1.eq_of_same_members i j eq
    subst j
    exact ⟨n,p,run.fn.1.2 i K L jk il ▸ np,tr.1⟩
  · obtain_dep ⟨l,q,lq,sub⟩ := (run.chain i j L K lt il jk).2 n p np
    exact ⟨l,q,lq,sub x tr.1⟩
  obtain_dep ⟨q,nq,stem⟩ := (run.chain j i K L gt jk il).1 n x ⟨p,np,tr⟩
  exact ⟨n,q,nq,stem.1⟩

/-- Repeated visits give arbitrarily large immediate children to every
live trunk, even though a step creates just one new slot. -/
theoremₛ live_splits (hw : M.IsOmega ω) (colors : Stem.Colors pairs ω J)
    (run : game) (il : Entry_d M i L E) (xl : Live_d pairs ω L x)
    (inc : ∀ j K y, Entry_d M j K E → Live_d pairs ω K y → M.mem y q) :
    Miller.Split_d pairs ω q x := by
  obtain_dep ⟨l,slot⟩ := xl
  obtain_dep ⟨k,_,ik,_,fl,_⟩ := run.stage i L il
  have hi := run.fn.input_mem_of_pairMember il
  obtain_dep ⟨s,si,hs⟩ := hw.1.2 i hi
  have hk : M.mem k ω := si.eq Z.1 ik ▸ hs
  have hl : M.mem l ω := by
    obtain ⟨p,lp,_⟩ := slot
    exact (hw.isOrdinal kp).transitive k hk l (fl.input_mem_of_pairMember lp)
  obtain_dep ⟨Y,inf,row⟩ := colors.2 l hl
  intro n hn
  obtain_dep ⟨a,ha,ia,na⟩ := above_two Z hw hi hn
  obtain_dep ⟨j,jy,aj⟩ := inf.2 a ha
  have hj := inf.1 j jy
  have lt := ((hw.isOrdinal kp).mem hj).transitive a aj
  obtain_dep ⟨k,jk,hk⟩ := hw.1.2 j hj
  obtain_dep ⟨U,_,ju⟩ := run.fn.2.2 j hj
  obtain_dep ⟨V,_,kv⟩ := run.fn.2.2 k hk
  obtain_dep ⟨b,hb,jb,v,ext,live⟩ := (run.next j k U V jk ju kv).2 l x (row j jy)
    ((run.chain i j L U (lt i ia) il ju).1 l x slot)
  exact ⟨b,hb,((hw.isOrdinal kp).mem hb).transitive j jb n (lt n na),v,inc k V v kv live,ext⟩

/-- The downward closure of all live trunks is the fused Laver tree. -/
theoremₛ slow_fusion (hw : M.IsOmega ω) (pos : order) (m : aux)
    (colors : Stem.Colors pairs ω J) (run : game) (zs : M.mem z S) :
    ∃ q, M.mem q A ∧ ∀ i L, Entry_d M i L E →
      ∀ x, M.mem x q → ∃ j p, Entry_d M j p L ∧ M.mem x p := by
  obtainₛ q,law := ⟪x ∈ S | ∃ i L t, entry_sat_l(i,L,E) ∧ live_sat_l(ω,L,t) ∧ x ⊆ t⟫ using pairs
  have inc j K y (jk : Entry_d M j K E) (yk : Live_d pairs ω K y) : M.mem y q := by
    obtain_dep ⟨_,_,_,_,_,_,closed⟩ := run.stage j K jk
    exact (law y).mpr ⟨(closed y yk).1,j,K,y,jk,yk,fun _ h => h⟩
  have down : Tree_d (M := M) S q := by
    refine ⟨fun x hx => ((law x).mp hx).1,?_⟩
    intro x hx y ys yx
    obtain_dep ⟨_,i,L,t,il,live,xt⟩ := (law x).mp hx
    exact (law y).mpr ⟨ys,i,L,t,il,live,go yx xt⟩
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨L,_,ol⟩ := run.fn.2.2 o ho
  obtain_dep ⟨k,_,sk,_,fl,_,closed⟩ := run.stage o L ol
  obtain_dep ⟨p,hp,op⟩ := fl.2.2 o sk.predecessor_mem
  obtain_dep ⟨_,_,t,tr⟩ := trees Z pos hp
  have root := closed t ⟨o,p,op,tr⟩
  refine ⟨q,member Z pos ⟨m.1,down,z,(law z).mpr
    ⟨zs,o,L,t,ol,⟨o,p,op,tr⟩,root.2.1⟩,?_,?_⟩,?_⟩
  · intro x hx
    obtain_dep ⟨xs,j,K,y,jk,live,xy⟩ := (law x).mp hx
    obtain_dep ⟨_,_,_,_,_,_,ok⟩ := run.stage j K jk
    have ty := ok y live
    exact compare Z hw m xs zs ty.1 xy ty.2.1
  · intro x hx zx
    obtain_dep ⟨xs,j,K,y,jk,live,xy⟩ := (law x).mp hx
    obtain_dep ⟨_,_,_,_,_,_,ok⟩ := run.stage j K jk
    exact live_splits Z hw colors run jk ((ok y live).2.2 x xs zx xy) inc
  intro i L il x hx
  obtain_dep ⟨xs,j,K,y,jk,live,xy⟩ := (law x).mp hx
  obtain_dep ⟨l,r,lr,yr⟩ := covers_live Z hw run il jk live
  obtain_dep ⟨_,_,_,_,fn,_⟩ := run.stage i L il
  exact ⟨l,r,lr,(trees Z pos (fn.output_mem_of_pairMember lr)).2.1.2 y yr x xs xy⟩

end Laver
end InfinitaryCombinatorics.CountableSupport

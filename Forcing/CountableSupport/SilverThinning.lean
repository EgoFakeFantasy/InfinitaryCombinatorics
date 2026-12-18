import SilverFront
import SacksThinning

/-! Silver thinning by one synchronized free digit and the common binary front lemma. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable {D V W Y E C G d l f h z w c o Z₀ P F U g : M.Domain}

/-- Synchronize the cone of one chosen fork above the protected
height. Every cone now splits at the same new free level. -/
theoremₛ silver_thin (hw : M.IsOmega ω) (pos : Order pairs ω B S A T true)
    (hp : M.mem p A) (hn : M.mem n ω) :
    ∃ m q, M.mem m ω ∧ M.mem q A ∧ Keeps_d pairs n p q ∧ Prepared_d pairs ω B q n m := by
  obtain ⟨h,un⟩ := (pos.cond p).mp hp
  obtain_dep ⟨o,ho,_⟩ := h.2.2.2.1
  obtain_dep ⟨s,hs,ls,_⟩ := through Z hw h ho hn
  obtain_dep ⟨t,ht,st,split⟩ := h.2.2.2.2 s hs
  obtain_dep ⟨l,hl,ft⟩ := (h.2.1 t).mp (h.2.2.1.1 t ht)
  have lt := length Z hw hl ft
  have nl := shorter Z ls lt st
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 l hl
  obtain_dep ⟨r,hr,cone⟩ := narrow Z hw pos hp ht
  obtain ⟨g,ur⟩ := (pos.cond r).mp hr
  have rp : M.MemberSubset r p := fun x hx => ((cone x).mp hx).1
  obtain_dep ⟨q,hq,uq,keep,_,inc,tail⟩ := synchronized_tail Z hw h g (un rfl) (ur rfl)
    ((cone s).mpr ⟨hs,.inl st⟩) ls rp
  have tq := inc t ((cone t).mpr ⟨ht,.inl (fun _ e => e)⟩)
  have digit x (hx : M.mem x q) i (il : M.mem i l) (high : ¬ M.mem i n) a
      (ix : Entry_d M i a x) : Entry_d M i a t := by
    obtain_dep ⟨u,hu,iu⟩ := tail x hx i a ix high
    rcases ((cone u).mp hu).2 with ut | tu
    · exact promote ut iu
    obtain_dep ⟨v,_,iv⟩ := ft.2.2 i il
    obtain_dep ⟨_,_,fu⟩ := (g.2.1 u).mp (g.2.2.1.1 u hu)
    exact fu.1.2 i v a (promote tu iv) iu ▸ iv
  have fixed : Fixed M q n l := fun x y hx hy i il high a d ix iy =>
    ft.1.2 i a d (digit x hx i il high a ix) (digit y hy i il high d iy)
  refine ⟨m,q,hm,(pos.cond q).mpr ⟨hq,fun _ => uq⟩,keep,⟨?_,?_⟩,fixed_thin Z hw hq hn nl fixed sm⟩
  · rcases (hw.isOrdinal kp).compare_eq_l Z.1 hn hl with eq | less | great
    · exact eq.symm ▸ sm.predecessor_mem
    · exact (sm n).mpr (.inl less)
    exact (KP.mem_irrefl_d kp l (nl l great)).elim
  intro u hu lu
  obtain_dep ⟨v,hv,lv,comp⟩ := through Z hw hq hu hl
  refine ⟨v,hv,initial Z hw hq.2.1 (hq.2.2.1.1 u hu) (hq.2.2.1.1 v hv) lu lv nl comp,
    ⟨l,sm.predecessor_mem,lv⟩,?_⟩
  intro a ha
  obtain_dep ⟨y,hy,e⟩ := split a ha
  exact uq l hl t tq v hv lt lv a ha
    ⟨y,inc y ((cone y).mpr ⟨hy,.inr (Fseq_end_d.subset_l pairs e)⟩),e⟩

theoremₛ thin (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A) (hn : M.mem n ω) :
    ∃ m q, M.mem m ω ∧ M.mem q A ∧ Keeps_d pairs n p q ∧ Prepared_d pairs ω B q n m := by
  cases b
  · obtain_dep ⟨m,q,hm,hq,keep,front⟩ := sacks_thin Z hw ((pos.cond p).mp hp).1 hn
    exact ⟨m,q,hm,(pos.cond q).mpr ⟨hq,fun e => Bool.noConfusion e⟩,keep,front⟩
  exact silver_thin Z hw pos hp hn

end BinaryTree
end InfinitaryCombinatorics.CountableSupport

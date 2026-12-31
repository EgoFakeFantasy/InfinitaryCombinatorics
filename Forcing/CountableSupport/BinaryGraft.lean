import BinaryPatch
import BinaryCone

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

/-- Silver grafts all tails simultaneously. Initial words of length n
are unchanged. Every higher digit must occur somewhere in r. -/
theoremₛ synchronized_tail (hw : M.IsOmega ω) (h : perf p) (g : perf r)
    (un : Uniform_d pairs ω B p) (ur : Uniform_d pairs ω B r)
    (hs : M.mem s r) (ls : M.IsSequenceOfLength pairs s n) (rp : M.MemberSubset r p) :
    ∃ q, perf q ∧ Uniform_d pairs ω B q ∧ Keeps_d pairs n p q ∧ Above_d M s q r ∧
      M.MemberSubset r q ∧ ∀ x, M.mem x q → Tail_d M n r x := by
  obtainₛ q,law := ⟪x ∈ p | tail_sat_l(n,r,x)⟫
  have tree := h.2.2.1
  have sub : M.MemberSubset q p := fun x hx => ((law x).mp hx).1
  have inc : M.MemberSubset r q := fun x hx => (law x).mpr ⟨rp x hx,fun _ _ e _ => ⟨x,hx,e⟩⟩
  have perfect : perf q := by
    obtain_dep ⟨o,ho,empty⟩ := g.2.2.2.1
    refine ⟨h.1,h.2.1,⟨go sub tree.1,?_⟩,⟨o,inc o ho,empty⟩,?_⟩
    · intro x hx y ys yx
      exact (law y).mpr ⟨tree.2 x (sub x hx) y ys yx,
        fun i a ia => ((law x).mp hx).2 i a (promote yx ia)⟩
    intro x hx
    obtain ⟨xp,tail⟩ := (law x).mp hx
    obtain_dep ⟨k,hk,fx⟩ := (h.2.1 x).mp (tree.1 x xp)
    obtain_dep ⟨t,ht,_,l,_,kl,lt⟩ := high Z hw g hs k hk
    obtain_dep ⟨v,hv,tv,split⟩ := g.2.2.2.2 t ht
    obtain_dep ⟨m,hm,fv⟩ := (g.2.1 v).mp (g.2.2.1.1 v hv)
    have lv := length Z hw hm fv
    obtain_dep ⟨y,yp,ly,xy,ty⟩ := splice Z hw h un tail xp (length Z hw hk fx) hv (rp v hv) lv
      (go kl (shorter Z lt lv tv))
    refine ⟨y,(law y).mpr ⟨yp,ty⟩,xy,?_⟩
    intro a ha
    obtain_dep ⟨u,hu,last⟩ := split a ha
    obtain_dep ⟨w,wp,e⟩ := un m hm v (rp v hv) y yp lv ly a ha ⟨u,rp u hu,last⟩
    refine ⟨w,(law w).mpr ⟨wp,?_⟩,e⟩
    intro i c ic high'
    rcases (Fseq_end_d.entries_l pairs Z.1 e ly.2.2 i c).mp ic with old | fresh
    · exact ty i c old high'
    exact ⟨u,hu,(Fseq_end_d.entries_l pairs Z.1 last lv.2.2 i c).mpr (.inr fresh)⟩
  refine ⟨q,perfect,uniform_of_digits Z hw perfect ?_,⟨sub,?_⟩,?_,inc,fun x hx => ((law x).mp hx).2⟩
  · intro t ts allowed
    refine (law t).mpr ⟨from_digits Z hw h un ts ?_,?_⟩
    · intro i a ia
      obtain_dep ⟨u,hu,iu⟩ := allowed i a ia
      exact ⟨u,sub u hu,iu⟩
    intro i a ia
    obtain_dep ⟨u,hu,iu⟩ := allowed i a ia
    exact ((law u).mp hu).2 i a iu
  · intro t ht lt
    exact (law t).mpr ⟨ht,fun i a ia high => (high ((lt.2.2 i).mpr ⟨a,ia⟩)).elim⟩
  intro t ht st
  apply from_digits Z hw g ur (tree.1 t (sub t ht))
  intro i a ia
  by_cases hi : M.mem i n
  · obtain_dep ⟨c,ic⟩ := (ls.2.2 i).mp hi
    obtain_dep ⟨_,_,ft⟩ := (h.2.1 t).mp (tree.1 t (sub t ht))
    exact ⟨s,hs,ft.1.2 i c a (promote st ic) ia ▸ ic⟩
  exact ((law t).mp ht).2 i a ia hi

/-- The projection used for grafting one cone. -/
theoremₛ synchronize (hw : M.IsOmega ω) (h : perf p) (g : perf r)
    (un : Uniform_d pairs ω B p) (ur : Uniform_d pairs ω B r)
    (hs : M.mem s r) (ls : M.IsSequenceOfLength pairs s n) (rp : M.MemberSubset r p) :
    ∃ q, perf q ∧ Uniform_d pairs ω B q ∧ Keeps_d pairs n p q ∧ Above_d M s q r := by
  obtain_dep ⟨q,hq,uq,keep,above,_⟩ := synchronized_tail Z hw h g un ur hs ls rp
  exact ⟨q,hq,uq,keep,above⟩

/-- A common interface for single-cone and synchronized grafts. -/
theoremₛ graft (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A) (hr : M.mem r A)
    (hs : M.mem s r) (ls : M.IsSequenceOfLength pairs s n) (rp : M.MemberSubset r p) :
    ∃ q, M.mem q A ∧ Keeps_d pairs n p q ∧ Above_d M s q r := by
  obtain ⟨h,un⟩ := (pos.cond p).mp hp
  obtain ⟨g,ur⟩ := (pos.cond r).mp hr
  by_cases silver : b = true
  · obtain_dep ⟨q,f,u,keep,above⟩ := synchronize Z hw h g (un silver) (ur silver) hs ls rp
    exact ⟨q,(pos.cond q).mpr ⟨f,fun _ => u⟩,keep,above⟩
  obtain_dep ⟨q,f,keep,above⟩ := patch Z hw h g hs ls rp
  exact ⟨q,(pos.cond q).mpr ⟨f,fun e => (silver e).elim⟩,keep,above⟩

/-- A restriction below the selected node converts local coverage
into a common extension for any stronger condition through the node. -/
theoremₛ covered (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A)
    (hr : M.mem r A) (hs : M.mem s p) (above : Above_d M s p r) :
    Cmp_d M A T A p r := by
  obtain_dep ⟨q,hq,law⟩ := narrow Z hw pos hp hs
  have sub : M.MemberSubset q p := fun t ht => ((law t).mp ht).1
  refine ⟨q,⟨hq,fun e => KP.mem_irrefl_d kp A (e ▸ hq),(pos.edge q p).mpr ⟨hq,hp,sub⟩⟩,
    (pos.edge q r).mpr ⟨hq,hr,?_⟩⟩
  intro t ht
  rcases ((law t).mp ht).2 with ts | st
  · exact ((pos.cond r).mp hr).1.2.2.1.2 s (above s hs (fun _ h => h)) t
      (((pos.cond p).mp hp).1.2.2.1.1 t (sub t ht)) ts
  exact above t (sub t ht) st

end BinaryTree
end InfinitaryCombinatorics.CountableSupport

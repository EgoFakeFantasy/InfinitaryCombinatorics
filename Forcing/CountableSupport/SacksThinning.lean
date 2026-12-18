import SacksFront
import BlockTests

/-! The controlled front construction for perfect binary trees without the uniformity requirement. -/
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

/-- Take the cones through a nonempty family of nodes of a fixed level. -/
theoremₛ restrict_front (hw : M.IsOmega ω) (h : perf p) (level : Level_d pairs p m U)
    (someNode : ∃ x, M.mem x U) :
    ∃ q, perf q ∧ M.MemberSubset q p ∧ M.MemberSubset U q ∧
      ∀ x, M.mem x q → M.IsSequenceOfLength pairs x m → M.mem x U := by
  obtainₛ q,law := ⟪x ∈ p | ∃ v ∈ U, Miller.cone_sat_l(v,x)⟫
  have tr := h.2.2.1
  have sub : M.MemberSubset q p := fun x hx => ((law x).mp hx).1
  have inc : M.MemberSubset U q :=
    fun x hx => (law x).mpr ⟨(level x hx).1,x,hx,.inl (fun _ a => a)⟩
  obtain_dep ⟨o,ho,empty⟩ := h.2.2.2.1
  obtain_dep ⟨u,hu⟩ := someNode
  refine ⟨q,⟨h.1,h.2.1,⟨go sub tr.1,?_⟩,
    ⟨o,(law o).mpr ⟨ho,u,hu,.inl (fun i hi => (empty i hi).elim)⟩,empty⟩,?_⟩,sub,inc,?_⟩
  · intro x hx y ys yx
    obtain_dep ⟨xp,v,hv,cone⟩ := (law x).mp hx
    refine (law y).mpr ⟨tr.2 x xp y ys yx,v,hv,?_⟩
    rcases cone with xv | vx
    · exact .inl (go yx xv)
    exact comparable Z hw h.2.1 ys (tr.1 v (level v hv).1) (tr.1 x xp) yx vx
  · intro x hx
    obtain_dep ⟨xp,v,hv,cone⟩ := (law x).mp hx
    obtain_dep ⟨s,hs,xs,vs⟩ : ∃ s, M.mem s p ∧ M.MemberSubset x s ∧ M.MemberSubset v s := by
      rcases cone with xv | vx
      · exact ⟨v,(level v hv).1,xv,fun _ a => a⟩
      exact ⟨x,xp,fun _ a => a,vx⟩
    obtain_dep ⟨t,ht,st,split⟩ := h.2.2.2.2 s hs
    have vt := go vs st
    refine ⟨t,(law t).mpr ⟨ht,v,hv,.inr vt⟩,go xs st,?_⟩
    intro a ha
    obtain_dep ⟨y,hy,e⟩ := split a ha
    exact ⟨y,(law y).mpr ⟨hy,v,hv,.inr (go vt (Fseq_end_d.subset_l pairs e))⟩,e⟩
  intro x hx lx
  obtain_dep ⟨xp,v,hv,cone⟩ := (law x).mp hx
  obtain ⟨vp,lv⟩ := level v hv
  exact (same_on_cone Z hw h.2.1 (tr.1 x xp) (tr.1 v vp) lx lv cone).symm ▸ hv

/-- Prune to the two selected continuations above each old node.
No bound on the next physical splitting height is needed. -/
theoremₛ sacks_thin (hw : M.IsOmega ω) (h : perf p) (hn : M.mem n ω) :
    ∃ m q, M.mem m ω ∧ perf q ∧ Keeps_d pairs n p q ∧ Prepared_d pairs ω B q n m := by
  obtain_dep ⟨m,hm,raise⟩ := raise_height Z hw h hn
  obtainₛ L,level := ⟪s ∈ p | Formula.satisfies_isSequenceOfLength_iff(s,n)⟫ using pairs
  obtainₛ P,prod := ⟪L × B⟫ using pairs
  obtain_dep ⟨U,hi,cap,choose⟩ := choose_front Z hw h hm raise (fun s => (level s).mp) prod
  obtain_dep ⟨o,ho,_⟩ := h.2.2.2.1
  obtain_dep ⟨s,hs,ls,_⟩ := through Z hw h ho hn
  obtain_dep ⟨_,_,_,_,both⟩ := choose s ((level s).mpr ⟨hs,ls⟩)
  obtain_dep ⟨a,ha⟩ := digits h.1
  obtain_dep ⟨_,_,_,x,hx,_⟩ := both a ha
  obtain_dep ⟨q,hq,sub,inc,only⟩ := restrict_front Z hw h hi ⟨x,hx⟩
  have tr := h.2.2.1
  have kept s (ps : M.mem s p) (ls : M.IsSequenceOfLength pairs s n) :
      M.mem s q ∧ Fork_d pairs ω B q s m := by
    obtain_dep ⟨t,ht,st,lt,split⟩ := choose s ((level s).mpr ⟨ps,ls⟩)
    have both d (hd : M.mem d B) : ∃ v, M.mem v q ∧ Fseq_end_d pairs ω v t d := by
      obtain_dep ⟨v,hv,e,y,hy,vy⟩ := split d hd
      exact ⟨v,hq.2.2.1.2 y (inc y hy) v (tr.1 v hv) vy,e⟩
    obtain_dep ⟨v,hv,e⟩ := both a ha
    have tq := hq.2.2.1.2 v hv t (tr.1 t ht) (Fseq_end_d.subset_l pairs e)
    exact ⟨hq.2.2.1.2 t tq s (tr.1 s ps) st,t,tq,st,lt,both⟩
  refine ⟨m,q,hm,hq,⟨sub,fun s hs ls => (kept s hs ls).1⟩,
    ⟨raise.1,fun s hs ls => (kept s (sub s hs) ls).2⟩,?_⟩
  intro Y D k words dh ord fit X xs
  apply BlockSplitting.small_subset Z (X := U) (fun u hu => only u (xs u hu).1 (xs u hu).2)
  apply cap k ord
  refine BlockSplitting.small_subset Z ?_ fit
  intro c hc
  obtain_dep ⟨s,hs,d,hd,sd⟩ := (prod c).mp hc
  obtain ⟨ps,ln⟩ := (level s).mp hs
  exact (dh c).mpr ⟨s,words s (at_length Z hw h.2.1 (tr.1 s ps) ln).2,d,hd,sd⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport

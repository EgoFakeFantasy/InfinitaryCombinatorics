import BinaryRun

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
local_alias "seq" => Run pairs ω B A T J N H p

variable (M : Structure.{u}) in
set_predicate Growing_d / growing_m (H i) in M :=
  ⟪∀ n q, frame_sat_l(H,i,n,q) → i ⊆ n⟫

theoremₛ growing (hw : M.IsOmega ω) (h : seq) : ∀ i, M.mem i ω → Growing_d M H i := by
  apply hw.induction (Growing_d M H)
  · obtainₛ C,law := ⟪i ∈ ω | growing_sat_l(H,i)⟫
    exact ⟨C,law⟩
  · exact fun _ empty _ _ _ x hx => (empty x hx).elim
  intro i hi ih j succ m v jv x hx
  obtain_dep ⟨n,u,iu⟩ := h.total i hi
  have nm := (h.chain i j n u m v succ.predecessor_mem iu jv).1
  have hm := (h.valid j m v jv).2.1
  rcases (succ x).mp hx with xi | eq
  · exact ((hw.isOrdinal kp).mem hm).transitive n nm x (ih n u iu x xi)
  have e := Z.1.eq_of_same_members x i eq
  subst x
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi n (h.valid i n u iu).2.1 with a | il | ni
  · exact (Z.1.eq_of_same_members i n a).symm ▸ nm
  · exact ((hw.isOrdinal kp).mem hm).transitive n nm i il
  exact (KP.mem_irrefl_d kp n (ih n u iu n ni)).elim

def Intersection (M : Structure.{u}) (S H q : M.Domain) : Prop :=
  ∀ x, M.mem x q ↔ M.mem x S ∧ ∀ i n u, Frame_d M H i n u → M.mem x u

theorem below_all (f : Intersection M S H q) (iu : Frame_d M H i n u) :
    M.MemberSubset q u := fun x hx => ((f x).mp hx).2 i n u iu

/-- A node at or below a protected level survives every future step. -/
theoremₛ frozen (hw : M.IsOmega ω) (pos : ord) (h : seq) (f : Intersection M S H q)
    (iu : Frame_d M H i n u) (hx : M.mem x u)
    (lx : M.IsSequenceOfLength pairs x k) (kn : M.MemberSubset k n) : M.mem x q := by
  obtain ⟨hi,hn,hu,_⟩ := h.valid i n u iu
  have pu := ((pos.cond u).mp hu).1
  refine (f x).mpr ⟨pu.2.2.1.1 x hx,?_⟩
  intro j m v jv
  obtain ⟨hj,_,hv,_⟩ := h.valid j m v jv
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hi hj with eq | ij | ji
  · subst j
    exact (h.unique i n u m v iu jv).2 ▸ hx
  · exact below_level Z hw pu ((pos.cond v).mp hv).1 (h.chain i j n u m v ij iu jv).2 hn hx lx kn
  exact (h.chain j i m v n u ji jv iu).2.1 x hx

/-- At row i the protected height is at least i. At the next row a
fork through every node of that level, including both children, is
protected. The intersection therefore remains perfect. -/
theoremₛ fusion (hw : M.IsOmega ω) (pos : ord) (h : seq) :
    ∃ q, Intersection M S H q ∧ M.mem q A ∧ M.MemberSubset q p := by
  obtainₛ q,f := ⟪x ∈ S | ∀ i n u, frame_sat_l(H,i,n,u) → x ∈ u⟫
  change Intersection M S H q at f
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have start := h.first o empty
  have init := ((pos.cond p).mp (h.valid o o p start).2.2.1).1
  have tree {i n u} (a : Frame_d M H i n u) := ((pos.cond u).mp (h.valid i n u a).2.2.1).1
  have down : Tree_d (M := M) S q := by
    refine ⟨fun x hx => ((f x).mp hx).1,?_⟩
    intro x hx y ys yx
    exact (f y).mpr ⟨ys,fun i n u a => (tree a).2.2.1.2 x (below_all f a x hx) y ys yx⟩
  obtain_dep ⟨z,hz,ez⟩ := init.2.2.2.1
  have hz' : M.mem z q := by
    refine (f z).mpr ⟨init.2.2.1.1 z hz,?_⟩
    intro i n u a
    obtain_dep ⟨e,he,_⟩ := (tree a).2.2.2.1
    exact (tree a).2.2.1.2 e he z (init.2.2.1.1 z hz) (fun x hx => (ez x hx).elim)
  have perfect : perf q := by
    refine ⟨init.1,init.2.1,down,⟨z,hz',ez⟩,?_⟩
    intro x hx
    obtain_dep ⟨i,hi,fx⟩ := (init.2.1 x).mp (down.1 x hx)
    obtain_dep ⟨n,u,iu⟩ := h.total i hi
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨m,v,jv⟩ := h.total j hj
    obtain ⟨_,hn,_,_⟩ := h.valid i n u iu
    obtain ⟨_,hm,_,_⟩ := h.valid j m v jv
    obtain ⟨raise,keep,_⟩ := h.step i j n u m v ij iu jv
    have xu := below_all f iu x hx
    obtain_dep ⟨s,hs,ls,comp⟩ := through Z hw (tree iu) xu hn
    have xs := initial Z hw init.2.1 (down.1 x hx) ((tree iu).2.2.1.1 s hs)
      (length Z hw hi fx) ls (growing Z hw h i hi n u iu) comp
    obtain_dep ⟨t,ht,st,⟨k,km,lt⟩,split⟩ := raise.2 s hs ls
    have survive {w l} (wh : M.mem w u) (lw : M.IsSequenceOfLength pairs w l)
        (lm : M.MemberSubset l m) : M.mem w q :=
      frozen Z hw pos h f jv (below_level Z hw (tree iu) (tree jv) keep hm wh lw lm) lw lm
    have sub := ((hw.isOrdinal kp).mem hm).transitive k km
    refine ⟨t,survive ht lt sub,go xs st,?_⟩
    intro a ha
    obtain_dep ⟨w,wh,e⟩ := split a ha
    obtain_dep ⟨l,kl,_⟩ := hw.1.2 k ((hw.isOrdinal kp).transitive m hm k km)
    refine ⟨w,survive wh (next_length Z e lt kl) ?_,e⟩
    intro y hy
    rcases (kl y).mp hy with yk | eq
    · exact sub y yk
    exact (Z.1.eq_of_same_members y k eq).symm ▸ km
  refine ⟨q,f,(pos.cond q).mpr ⟨perfect,?_⟩,below_all f start⟩
  intro silver
  apply uniform_of_digits Z hw perfect
  intro x xs digits
  refine (f x).mpr ⟨xs,?_⟩
  intro i n u iu
  apply from_digits Z hw (tree iu) (((pos.cond u).mp (h.valid i n u iu).2.2.1).2 silver) xs
  intro k a e
  obtain_dep ⟨v,hv,iv⟩ := digits k a e
  exact ⟨v,below_all f iu v hv,iv⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport

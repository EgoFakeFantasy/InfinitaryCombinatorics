import Formalizations.MeetingMADNegativeInner.NativeDyadicOne
import MassCancel

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate PrefixToken_d / prefixToken_m (n p) in M :=
  ⟪∃ i ∈ n, ∃ q, kpair_sat_l(p,i,q)⟫

variable (M : Structure.{u}) in
set_predicate DyadicEarlyCode_d / dyadicEarlyCode_m (f a n X) in M :=
  ⟪∀ p, p ∈ X ↔ dyadicToken_sat_l(f,n,p) ∧ prefixToken_sat_l(a,p)⟫

variable (M : Structure.{u}) in
set_predicate DyadicTailCode_d / dyadicTailCode_m (f a n X) in M :=
  ⟪∀ p, p ∈ X ↔ dyadicToken_sat_l(f,n,p) ∧ ¬prefixToken_sat_l(a,p)⟫

include Z in
theoremₛ dyadic_early_tail_exists {f a n X : M.Domain}
    (code : DyadicMassCode_d M f n X) :
    ∃ E R, DyadicEarlyCode_d M f a n E ∧ DyadicTailCode_d M f a n R ∧
      ∀ p, M.mem p X ↔ M.mem p E ∨ M.mem p R := by
  obtainₛ E,cutE := ⟪p ∈ X | prefixToken_sat_l(a,p)⟫
  obtainₛ R,cutR := ⟪p ∈ X | ¬prefixToken_sat_l(a,p)⟫
  have he p : M.mem p E ↔ DyadicToken_d M f n p ∧ PrefixToken_d M a p :=
    (cutE p).trans (and_congr (code p) Iff.rfl)
  have hr p : M.mem p R ↔ DyadicToken_d M f n p ∧ ¬PrefixToken_d M a p :=
    (cutR p).trans (and_congr (code p) Iff.rfl)
  refine ⟨E,R,he,hr,?_⟩
  intro p
  constructor
  · intro hp
    exact (Classical.em (PrefixToken_d M a p)).elim
      (fun h => .inl ((cutE p).mpr ⟨hp,h⟩))
      (fun h => .inr ((cutR p).mpr ⟨hp,h⟩))
  · intro hp
    exact hp.elim (fun h => ((cutE p).mp h).1) (fun h => ((cutR p).mp h).1)

/-- Split a later denominator into its old and new bit coordinates. -/
theoremₛ power_split_injection {a b T Pa Pb Pt W : M.Domain}
    (_sub : M.MemberSubset a b) (tail : ∀ x, M.mem x T ↔ M.mem x b ∧ ¬ M.mem x a)
    (pa : M.IsPowerSetOf Pa a) (pb : M.IsPowerSetOf Pb b) (pt : M.IsPowerSetOf Pt T)
    (prod : M.IsCartesianProduct pairs W Pa Pt) : M.CardinalLessOrEqual pairs Pb W := by
  obtainₛ g,fg,edge := ⟪C ∈ Pb ↦ y ∈ W |
    ∃ A B, (∀ x, x ∈ A ↔ x ∈ C ∧ x ∈ a) ∧
      (∀ x, x ∈ B ↔ x ∈ C ∧ x ∉ a) ∧ kpair_sat_l(y,A,B)⟫ using pairs
  case total =>
    intro C hC
    obtainₛ A,ha := ⟪x ∈ C | x ∈ a⟫
    obtainₛ B,hb := ⟪x ∈ C | x ∉ a⟫
    obtain_dep ⟨y,code⟩ := (pairs).total A B
    exact ⟨y,A,B,ha,hb,code⟩
  case unique =>
    intro C hC y z hy hz
    obtain_dep ⟨A,B,ha,hb,cy⟩ := hy
    obtain_dep ⟨A',B',ha',hb',cz⟩ := hz
    have ea := Z.1.eq_of_same_members A A' (fun x => (ha x).trans (ha' x).symm)
    have eb := Z.1.eq_of_same_members B B' (fun x => (hb x).trans (hb' x).symm)
    subst A'
    subst B'
    exact kpair_unique_l M Z.1 cy cz
  case bound =>
    intro C y hC hy
    obtain_dep ⟨A,B,ha,hb,code⟩ := hy
    have hA : M.mem A Pa := (pa A).mpr (fun x hx => ((ha x).mp hx).2)
    have hB : M.mem B Pt := (pt B).mpr (fun x hx =>
      (tail x).mpr ⟨(pb C).mp hC x ((hb x).mp hx).1,((hb x).mp hx).2⟩)
    exact (prod y).mpr ⟨A,hA,B,hB,code⟩
  refine ⟨g,fg,?_⟩
  intro C D y cy dy
  obtain_dep ⟨A,B,ha,hb,cc⟩ := ((edge C y).mp cy).2
  obtain_dep ⟨A',B',ha',hb',dd⟩ := ((edge D y).mp dy).2
  obtain ⟨ea,eb⟩ := kpair_injective_l M cc dd
  subst A'
  subst B'
  apply Z.1.eq_of_same_members C D
  intro x
  by_cases hx : M.mem x a
  · exact ⟨fun h => ((ha' x).mp ((ha x).mpr ⟨h,hx⟩)).1,
      fun h => ((ha x).mp ((ha' x).mpr ⟨h,hx⟩)).1⟩
  · exact ⟨fun h => ((hb' x).mp ((hb x).mpr ⟨h,hx⟩)).1,
      fun h => ((hb x).mp ((hb' x).mpr ⟨h,hx⟩)).1⟩

/-- Each early numerator token can be independently inflated by a subset
of the later bit coordinates. Old position and rank are unchanged, and
the extra bits can be recovered from the output. -/
theoremₛ token_inflate_injection {w f a b T Pt X E W : M.Domain}
    (hw : M.IsOmega w) (ha : M.mem a w) (hb : M.mem b w) (sub : M.MemberSubset a b)
    (tail : ∀ x, M.mem x T ↔ M.mem x b ∧ ¬ M.mem x a)
    (pt : M.IsPowerSetOf Pt T) (code : DyadicMassCode_d M f a X)
    (early : DyadicEarlyCode_d M f a b E)
    (prod : M.IsCartesianProduct pairs W X Pt) : M.CardinalLessOrEqual pairs W E := by
  obtainₛ g,fg,edge := ⟪p ∈ W ↦ y ∈ E |
    ∃ x C i c B q D q',
      kpair_sat_l(p,x,C) ∧ kpair_sat_l(x,i,q) ∧ kpair_sat_l(q,c,B) ∧
      (∀ z, z ∈ D ↔ z ∈ B ∨ z ∈ C) ∧ kpair_sat_l(q',c,D) ∧ kpair_sat_l(y,i,q')⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨x,hx,C,hC,pc⟩ := (prod p).mp hp
    obtain_dep ⟨i,hi,r,c,B,q,ir,cr,bn,bl,cq,iq⟩ := (code x).mp hx
    obtain_dep ⟨D,un⟩ := KP.exists_unionOfTwo kp B C
    obtain_dep ⟨q',cq'⟩ := (pairs).total c D
    obtain_dep ⟨y,iy⟩ := (pairs).total i q'
    exact ⟨y,x,C,i,c,B,q,D,q',pc,iq,cq,un,cq',iy⟩
  case unique =>
    intro p _ y z hy hz
    obtain_dep ⟨x,C,i,c,B,q,D,q',pc,iq,cq,un,cq',iy⟩ := hy
    obtain_dep ⟨x',C',i',c',B',v,D',v',pc',iv,cv,un',cv',iz⟩ := hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pc'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M iq iv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cq cv
    have de := Z.1.eq_of_same_members D D' (fun x => (un x).trans (un' x).symm)
    subst D'
    have qe := kpair_unique_l M Z.1 cq' cv'
    subst v'
    exact kpair_unique_l M Z.1 iy iz
  case bound =>
    intro p y hp hy
    obtain_dep ⟨x,C,i,c,B,q,D,q',pc,iq,cq,un,cq',iy⟩ := hy
    obtain_dep ⟨x',hx,C',hC,pc'⟩ := (prod p).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pc'
    obtain_dep ⟨i',hi,r,c',B',v,ir,cr,bn,bl,cv,iv⟩ := (code x).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M iq iv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cq cv
    have cT := (pt C).mp hC
    have Db : M.MemberSubset D b := fun z hz =>
      ((un z).mp hz).elim (fun h => sub z (bn z h)) (fun h => ((tail z).mp (cT z h)).1)
    have later : ∀ z, M.mem z D → M.mem i z := by
      intro z hz
      rcases (un z).mp hz with h | h
      · exact bl z h
      · obtain ⟨zb,za⟩ := (tail z).mp (cT z h)
        have zw := (hw.isOrdinal kp).transitive b hb z zb
        rcases (hw.isOrdinal kp).compare_eq_l Z.1 ha zw with e | az | za'
        · exact e ▸ hi
        · exact ((hw.isOrdinal kp).mem zw).transitive a az i hi
        · exact (za za').elim
    exact (early y).mpr ⟨⟨i,sub i hi,r,c,D,q',ir,cr,Db,later,cq',iy⟩,
      i,hi,q',iy⟩
  refine ⟨g,fg,?_⟩
  intro p p' y py p'y
  obtain_dep ⟨x,C,i,c,B,q,D,q',pc,iq,cq,un,cq',iy⟩ := ((edge p y).mp py).2
  obtain_dep ⟨x',C',i',c',B',v,D',v',pc',iv,cv,un',cv',iy'⟩ := ((edge p' y).mp p'y).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M iy iy'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cq' cv'
  obtain_dep ⟨x0,hx,C0,hC,pc0⟩ := (prod p).mp (fg.input_mem_of_pairMember py)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pc0
  obtain_dep ⟨x1,hx',C1,hC',pc1⟩ := (prod p').mp (fg.input_mem_of_pairMember p'y)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc' pc1
  obtain_dep ⟨i0,_,r,c0,B0,q0,_,_,ba,_,cqb,iqu⟩ := (code x).mp hx
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M iq iqu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cq cqb
  obtain_dep ⟨i1,_,r1,c1,B1,q1,_,_,ba',_,cqb',iqu'⟩ := (code x').mp hx'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M iv iqu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cv cqb'
  have ca : ∀ z, M.mem z C → ¬ M.mem z a := fun z hz => ((tail z).mp ((pt C).mp hC z hz)).2
  have ca' : ∀ z, M.mem z C' → ¬ M.mem z a := fun z hz => ((tail z).mp ((pt C').mp hC' z hz)).2
  have be : B = B' := Z.1.eq_of_same_members B B' (fun z => by
    constructor
    · intro hz
      exact ((un' z).mp ((un z).mpr (.inl hz))).resolve_right (fun h => ca' z h (ba z hz))
    · intro hz
      exact ((un z).mp ((un' z).mpr (.inl hz))).resolve_right (fun h => ca z h (ba' z hz)))
  have ce : C = C' := Z.1.eq_of_same_members C C' (fun z => by
    constructor
    · intro hz
      exact ((un' z).mp ((un z).mpr (.inr hz))).resolve_left (fun h => ca z hz (ba' z h))
    · intro hz
      exact ((un z).mp ((un' z).mpr (.inr hz))).resolve_left (fun h => ca' z hz (ba z h)))
  subst B'
  subst C'
  have qe := kpair_unique_l M Z.1 cq cv
  subst v
  have xe := kpair_unique_l M Z.1 iq iv
  subst x'
  exact kpair_unique_l M Z.1 pc pc'

end Formalizations.MeetingMADNegativeInner


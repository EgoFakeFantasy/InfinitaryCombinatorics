import Formalizations.CHBracket.RealBits
import Formalizations.CHBracket.Compress

/-!
# The symmetric graph of the binary colouring

The orientation of the pair comes from ordinal membership. Its colour
records whether the associated binary sequences increase. Diagonal
entries receive the second colour and play no role in the conclusion.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Sierpinski
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Rise_d / rise_m (w f x y) in M using I :=
  ⟪(x ∈ y ∧ up_sat_l(w,f,x,y)) ∨ (y ∈ x ∧ up_sat_l(w,f,y,x))⟫

set_predicate Label_d / label_m (w f x y a b n) in M using I :=
  ⟪(rise_sat_l(w,f,x,y) ∧ Formula.satisfies_extensionalEq_iff_eq(n,a)) ∨
    (¬ rise_sat_l(w,f,x,y) ∧ Formula.satisfies_extensionalEq_iff_eq(n,b))⟫

set_predicate Mark_d / mark_m (u w f a b) in M using I :=
  ⟪∃ t x y n, kpair_sat_l(u,t,n) ∧ kpair_sat_l(t,x,y) ∧ label_sat_l(w,f,x,y,a,b,n)⟫

variable {w c f d a b x y : M.Domain}

theorem reflect : Rise_d I w f x y ↔ Rise_d I w f y x := or_comm

theorem forward (zf : M.Models ZF) (hc : M.IsOrdinal c) (hy : M.mem y c) (xy : M.mem x y) :
    Rise_d I w f x y ↔ Up_d I w f x y := by
  refine ⟨fun t => t.elim And.right (fun k => ?_),fun t => .inl ⟨xy,t⟩⟩
  exact (KP.mem_irrefl_d (ZF.modelsKP zf) y ((hc.mem hy).transitive x xy _ k.1)).elim

theorem graph (zf : M.Models ZF) (w f c d a b : M.Domain) :
    ∃ R, ∀ x, M.mem x c → ∀ y, M.mem y c → ∀ n, M.mem n d →
      (Edge_d (canonical zf) R x y n ↔ Label_d (canonical zf) w f x y a b n) := by
  let J := canonical zf
  have hExt := zf.1
  obtain ⟨S,sq⟩ := ZF.exists_cartesianProduct zf J c c
  obtain ⟨X,hX⟩ := ZF.exists_cartesianProduct zf J S d
  obtainₛ R, hR := ⟪u ∈ X | mark_sat_l(u,w,f,a,b)⟫ using J
  refine ⟨R,fun x hx y hy n hn => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,u,hu,r⟩
    obtain ⟨v,i,j,m,hv,hij,label⟩ := ((hR u).mp r).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hu hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ht hij
    exact label
  intro label
  obtain ⟨t,ht⟩ := J.total x y
  obtain ⟨u,hu⟩ := J.total t n
  have hs := (sq _).mpr ⟨x,hx,y,hy,ht⟩
  exact ⟨t,ht,u,hu,(hR u).mpr ⟨(hX _).mpr ⟨t,hs,n,hn,hu⟩,t,x,y,n,hu,ht,label⟩⟩

theorem paint {R : M.Domain} (ha : M.mem a d) (hb : M.mem b d)
    (read : ∀ x, M.mem x c → ∀ y, M.mem y c → ∀ n, M.mem n d →
      (Edge_d I R x y n ↔ Label_d I w f x y a b n)) : Paint_d I d c R := by
  intro x hx y hy
  refine ⟨?_,?_,?_⟩
  · by_cases h : Rise_d I w f x y
    · exact ⟨a,ha,(read x hx y hy a ha).mpr (.inl ⟨h,rfl⟩)⟩
    exact ⟨b,hb,(read x hx y hy b hb).mpr (.inr ⟨h,rfl⟩)⟩
  · intro n hn e
    apply (read y hy x hx n hn).mpr
    rcases (read x hx y hy n hn).mp e with k|k
    · exact .inl ⟨(reflect I).mp k.1,k.2⟩
    exact .inr ⟨mt (reflect I).mpr k.1,k.2⟩
  intro n hn m hm e g
  rcases (read x hx y hy n hn).mp e with l|l <;>
    rcases (read x hx y hy m hm).mp g with r|r
  · exact l.2.trans r.2.symm
  · exact (r.1 l.1).elim
  · exact (l.1 r.1).elim
  exact l.2.trans r.2.symm

end Sierpinski

end InfinitaryCombinatorics.Formalizations.CHBracket.Object

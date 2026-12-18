import SplitColours

/-! Replacing a name of a real by a table with dense tails. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

section
variable (M : Structure.{u})

set_predicate OpenRows_d / openRows_m (ω D V H) in M :=
  ⟪(∀ q ∈ D, ∀ j ∈ ω, ∀ i ∈ ω, ∃ r ∈ D, entry_sat_l(r,q,V) ∧ reach_sat_l(ω,H,j,i,r)) ∧
    ∀ r ∈ D, ∀ s ∈ D, entry_sat_l(s,r,V) → ∀ j n, rowHit_sat_l(H,j,n,r) → rowHit_sat_l(H,j,n,s)⟫

set_predicate AboveBit_d / aboveBit_m (D V F n q) in M :=
  ⟪∃ p ∈ D, entry_sat_l(q,p,V) ∧ entry_sat_l(n,p,F)⟫

set_predicate FiniteBelow_d / finiteBelow_m (ω D V F q) in M :=
  ⟪∃ i ∈ ω, ∀ n ∈ ω, i ∈ n → ∀ r ∈ D, entry_sat_l(r,q,V) → ¬ aboveBit_sat_l(D,V,F,n,r)⟫

set_predicate Padded_d / padded_m (ω D V F n q) in M :=
  ⟪aboveBit_sat_l(D,V,F,n,q) ∨ finiteBelow_sat_l(ω,D,V,F,q)⟫
end

theoremₛ OpenRows_d.rich (h : OpenRows_d M ω D V H) (p : M.Domain) :
    RichRows M ω D V H p := fun q hq _ => h.1 q hq

theoremₛ padded_down (O : Cond_order_d M D V D) (hq : M.mem q D) (hr : M.mem r D)
    (rq : Entry_d M r q V) (hit : Padded_d M ω D V F n q) : Padded_d M ω D V F n r := by
  rcases hit with ⟨p,hp,qp,bit⟩ | ⟨i,hi,fin⟩
  · exact .inl ⟨p,hp,O.trans r q p hr hq hp rq qp,bit⟩
  exact .inr ⟨i,hi,fun k hk ik s hs sr => fin k hk ik s hs (O.trans s r q hs hr hq sr rq)⟩

/-- Add all bits on conditions below which the original name has
a finite bound. This makes every tail dense, even if the top did
not decide whether the name is infinite. -/
theoremₛ padded_table (hw : M.IsOmega ω) (O : Cond_order_d M D V D)
    (prod : M.IsCartesianProduct pairs W ω ω) (prod' : M.IsCartesianProduct pairs L W A)
    (sub : M.MemberSubset D A) (F : M.Domain) :
    ∃ H, M.MemberSubset H L ∧ OpenRows_d M ω D V H ∧
      ∀ j, M.mem j ω → ∀ n, M.mem n ω → ∀ q, M.mem q D →
        (RowHit_d M H j n q ↔ Padded_d M ω D V F n q) := by
  obtainₛ H,law := ⟪y ∈ L | ∃ x j n q, kpair_sat_l(y,x,q) ∧ kpair_sat_l(x,j,n) ∧
    q ∈ D ∧ padded_sat_l(ω,D,V,F,n,q)⟫
  have read j n q : RowHit_d M H j n q ↔ M.mem j ω ∧ M.mem n ω ∧ M.mem q D ∧
      Padded_d M ω D V F n q := by
    constructor
    · rintro ⟨x,key,y,yp,hy⟩
      obtain_dep ⟨yl,z,i,k,r,yr,code,hd,hit⟩ := (law y).mp hy
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M yp yr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key code
      obtain_dep ⟨w,hw',a,_,p⟩ := (prod' y).mp yl
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M p yp
      obtain_dep ⟨b,hb,c,hc,h⟩ := (prod _).mp hw'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M h key
      exact ⟨hb,hc,hd,hit⟩
    rintro ⟨hj,hn,hq,yes⟩
    obtain_dep ⟨x,key⟩ := (pairs).total j n
    obtain_dep ⟨y,pair⟩ := (pairs).total x q
    exact ⟨x,key,y,pair,(law y).mpr
      ⟨(prod' y).mpr ⟨x,(prod x).mpr ⟨j,hj,n,hn,key⟩,q,sub q hq,pair⟩,x,j,n,q,pair,key,hq,yes⟩⟩
  refine ⟨H,fun y hy => ((law y).mp hy).1,⟨?_,?_⟩,fun j hj n hn q hq =>
    (read j n q).trans ⟨fun h => h.2.2.2,fun h => ⟨hj,hn,hq,h⟩⟩⟩
  · intro q hq j hj i hi
    by_cases yes : ∃ n, M.mem n ω ∧ M.mem i n ∧
        ∃ r, M.mem r D ∧ Entry_d M r q V ∧ AboveBit_d M D V F n r
    · obtain_dep ⟨n,hn,ine,r,hr,rq,bit⟩ := yes
      exact ⟨r,hr,rq,n,hn,ine,(read j n r).mpr ⟨hj,hn,hr,.inl bit⟩⟩
    obtain_dep ⟨n,s,hn⟩ := hw.1.2 i hi
    exact ⟨q,hq,O.refl q hq,n,hn,s.predecessor_mem,(read j n q).mpr
      ⟨hj,hn,hq,.inr ⟨i,hi,fun k hk ik r hr rq bit => yes ⟨k,hk,ik,r,hr,rq,bit⟩⟩⟩⟩
  intro q hq r hr rq j n mark
  obtain ⟨hj,hn,_,hit⟩ := (read j n q).mp mark
  exact (read j n r).mpr ⟨hj,hn,hr,padded_down O hq hr rq hit⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport

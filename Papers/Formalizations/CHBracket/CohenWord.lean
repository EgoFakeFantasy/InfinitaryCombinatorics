import Formalizations.CHBracket.CohenBoard
import Formalizations.CHBracket.CohenNeighbors

/-!
# Writing an internal natural number along one edge

The string of zeros has the internal length n and is constructed by
two Cartesian products. No assumption about standard naturals is used.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U V W I D L T E Y₀ X₀ : S.Domain}


set_predicate Digit_d / digit_m (p a m y) in S :=
  ⟪∃ x, kpair0_sat_l(x,a,m) ∧ rd_entry0_sat_l(x,y,p)⟫

set_predicate Word_d / word_m (o l p a n) in S :=
  ⟪Digit_d(p,a,n,l) ∧ ∀ m ∈ n, Digit_d(p,a,m,o)⟫

theorem lift_entry (u : Entry_d S x y p) (h : S.MemberSubset p q) : Entry_d S x y q := by
  obtain ⟨v,r,t⟩ := u
  exact ⟨v,r,h v t⟩

theorem Digit_d.up (u : Digit_d (S := S) p a m y) (h : S.MemberSubset p q) :
    Digit_d (S := S) q a m y := by
  obtain ⟨x,r,t⟩ := u
  exact ⟨x,r,lift_entry t h⟩

theorem Word_d.up (u : Word_d (S := S) o l p a n) (h : S.MemberSubset p q) :
    Word_d (S := S) o l q a n :=
  ⟨Digit_d.up u.1 h,fun m t => Digit_d.up (u.2 m t) h⟩

namespace Board
variable (M : Board S w k c J B R)

include M in
theorem subcondition (h : S.mem p B) (s : S.MemberSubset q p) : S.mem q B := by
  obtain ⟨⟨f,y⟩,v⟩ := (M.fn p).mp h
  exact (M.fn q).mpr ⟨⟨⟨fun x u => f.1 _ (s _ u),
    fun x a b u t => f.2 _ _ _ (lift_entry u s) (lift_entry t s)⟩,
    fun x a u => y _ _ (lift_entry u s)⟩,ZF.finite_subset_l _ (ZFC.models_zf_l M.z) v s⟩

theorem union (h : S.mem p B) (k' : S.mem q B) (agree : Agree_d (pairing M.z) p q) :
    ∃ r, S.mem r B ∧ S.IsUnionOfTwo r p q := by
  have z := ZFC.models_zf_l M.z
  obtain ⟨s,f,u,v⟩ := ZF.fn_union_l (pairing M.z) z M.hw ((M.fn _).mp h) ((M.fn _).mp k') agree
  obtain ⟨r,t⟩ := KP.exists_unionOfTwo (ZF.modelsKP z) p q
  exact ⟨r,M.subcondition ((M.fn _).mpr f) (fun x m => ((t x).mp m).elim (u x) (v x)),t⟩

theorem singleton (a : S.Domain) :
    ∃ Y, (∀ x, S.mem x Y ↔ x = a) ∧ Finite_d (pairing M.z) w Y := by
  have z := ZFC.models_zf_l M.z
  obtain ⟨Y,t⟩ := KP.exists_insert (ZF.modelsKP z) M.o a
  exact ⟨Y,fun x => (t x).trans (or_iff_right (M.ho x)),
    ZF.finite_insert_l _ z M.hw (ZF.finite_empty_l _ z M.hw M.ho) t⟩

theorem zeros (ha : S.mem a J) (hn : S.mem n w) :
    ∃ p, S.mem p B ∧ (∀ m, S.mem m n → Digit_d (S := S) p a m M.o) ∧
      ∀ x y, Entry_d S x y p → ∃ m, S.mem m n ∧ KPair_d S x a m := by
  have z := ZFC.models_zf_l M.z
  have k₀ := ZF.modelsKP z
  let I := pairing M.z
  obtain ⟨H,hH,fH⟩ := M.singleton a
  obtain ⟨L,hL,fL⟩ := M.singleton M.o
  obtain ⟨D,d⟩ := KP.kprod_exists_l k₀ H n
  obtain ⟨p,t⟩ := KP.kprod_exists_l k₀ D L
  have fn : Finite_d I w n := ⟨n,hn,ZF.exists_inclusionInjection z _ (fun _ => id)⟩
  have fd := ZF.finite_product_l I z M.hw fH fn (W := D) d
  have fp := ZF.finite_product_l I z M.hw fd fL (W := p) t
  have shape x y (h : Entry_d S x y p) : y = M.o ∧ ∃ m, S.mem m n ∧ KPair_d S x a m := by
    obtain ⟨v,r,s⟩ := h
    obtain ⟨x',u,y',j,l⟩ := (t _).mp s
    obtain ⟨rfl,rfl⟩ := kpair_injective_l S r l
    obtain ⟨a',b,m,e,g⟩ := (d _).mp u
    obtain rfl := (hH _).mp b
    exact ⟨(hL _).mp j,m,e,g⟩
  refine ⟨p,(M.fn p).mpr ⟨⟨⟨?_,?_⟩,?_⟩,fp⟩,?_,fun _ _ e => (shape _ _ e).2⟩
  · intro v hv
    obtain ⟨x,_,y,_,r⟩ := (t v).mp hv
    exact ⟨x,y,r⟩
  · exact fun x y u e f => (shape x y e).1.trans (shape x u f).1.symm
  · intro x y e
    obtain ⟨rfl,m,hm,r⟩ := shape _ _ e
    exact ⟨(M.cols x).mpr ⟨a,ha,m,M.hw.transitive k₀ _ hn _ hm,r⟩,
      (M.bits _).mpr (.inl rfl)⟩
  intro m hm
  obtain ⟨x,hx⟩ := I.total a m
  obtain ⟨v,hv⟩ := I.total x M.o
  exact ⟨x,hx,v,hv,(t _).mpr
    ⟨x,(d _).mpr ⟨a,(hH _).mpr rfl,m,hm,hx⟩,M.o,(hL _).mpr rfl,hv⟩⟩

theorem write (hi : S.mem i c) (hj : S.mem j c) (key : KPair_d S a i j)
    (hn : S.mem n w) (hp : S.mem p B) (free : ¬ Touch_d (S := S) p i j) :
    ∃ r, S.mem r B ∧ S.MemberSubset p r ∧ Word_d (S := S) M.o M.l r a n := by
  have z := ZFC.models_zf_l M.z
  have ha := (M.edges a).mpr ⟨i,hi,j,hj,key⟩
  have empty x m (r : KPair_d S x a m) y (h : Entry_d S x y p) : False := by
    obtain ⟨v,s,t⟩ := h
    exact free ⟨v,t,x,a,m,y,s,r,.inl key⟩
  obtain ⟨d,hd,zeros,shape⟩ := M.zeros ha hn
  have agree : Agree_d (pairing M.z) p d := by
    intro x y u e f
    obtain ⟨m,_,r⟩ := shape _ _ f
    exact (empty x m r y e).elim
  obtain ⟨q,hq,t⟩ := M.union hp hd agree
  obtain ⟨x,r⟩ := (pairing M.z).total a n
  have new : ¬ ∃ y, S.PairMember (pairing M.z) x y q := by
    rintro ⟨y,v,s,u⟩
    rcases (t _).mp u with h | h
    · exact empty x n r y ⟨_,s,h⟩
    obtain ⟨m,hm,l⟩ := shape x y ⟨_,s,h⟩
    obtain ⟨_,rfl⟩ := kpair_injective_l S r l
    exact KP.mem_irrefl_d (ZF.modelsKP z) _ hm
  obtain ⟨u,f,h,b⟩ := ZF.fn_insert_l (pairing M.z) z M.hw ((M.fn _).mp hq)
    ((M.cols x).mpr ⟨a,ha,n,hn,r⟩) ((M.bits _).mpr (.inr rfl)) new
  exact ⟨u,(M.fn _).mpr f,fun v m => h v ((t v).mpr (.inl m)),⟨x,r,b⟩,
    fun m e => Digit_d.up (zeros m e) (fun v l => h v ((t v).mpr (.inr l)))⟩

end Board

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

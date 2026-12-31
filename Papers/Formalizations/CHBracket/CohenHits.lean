import Formalizations.CHBracket.CohenWord
import Formalizations.CHBracket.CohenCertificates

/-!
# Every new uncountable set sees all prescribed words

The ground set of successful conditions depends on the membership
table and the chosen number. Genericity suffices once a successful
extension is found below every condition of the actual filter.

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
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U W I D L T E Y₀ X₀ : S.Domain}


set_predicate Success_d / success_m (B c o l T n d) in S :=
  ⟪∃ i ∈ c, ∃ j ∈ c, i ∈ j ∧ (∃ p ∈ B, p ⊆ d ∧ rd_entry0_sat_l(p,i,T)) ∧
    (∃ q ∈ B, q ⊆ d ∧ rd_entry0_sat_l(q,j,T)) ∧
    ∃ a, kpair0_sat_l(a,i,j) ∧ Word_d(o,l,d,a,n)⟫

variable {M : Board S w k c J B R} {g : S.Domain → Prop}
namespace View
variable (V : View M g)
include V

theorem reach (D : S.Domain) (h : ∀ b, g b → ∃ d, S.mem d B ∧ S.MemberSubset b d ∧ S.mem d D) :
    ∃ d, g d ∧ S.mem d D := by
  have zf' := ZFC.models_zf_l M.z
  obtainₛ U, u := ⟪p ∈ B | p ∈ D ∨ ∀ d ∈ B, d ∈ D → ¬ p ⊆ d⟫
  obtain ⟨p,hp,x⟩ := V.gen.meets _ V.base U (by
    intro b hb
    by_cases t : ∃ d, S.mem d B ∧ S.MemberSubset b d ∧ S.mem d D
    · obtain ⟨d,y,m,v⟩ := t
      exact ⟨d,⟨y,fun e => KP.mem_irrefl_d (ZF.modelsKP zf') B (e ▸ y),
        (M.le _ _).mpr ⟨y,hb.1,m⟩⟩,(u _).mpr ⟨y,.inl v⟩⟩
    exact ⟨b,⟨hb.1,hb.2.1,M.order.refl _ hb.1⟩,(u _).mpr
      ⟨hb.1,.inr (fun d hd m v => t ⟨d,hd,v,m⟩)⟩⟩)
  obtain ⟨d,y,m,v⟩ := h _ hp
  exact ⟨p,hp,((u p).mp x).2.resolve_right fun no => no d y v m⟩

theorem agree (hp : g p) (hq : g q) : Agree_d (pairing M.z) p q := by
  obtain ⟨r,hr,u,v⟩ := V.gen.directed _ _ hp hq
  have f := ((M.fn _).mp (V.gen.proper _ hr).1).1.1
  exact fun x y t e l => f.2 x y t (lift_entry e ((M.le _ _).mp u).2.2)
    (lift_entry l ((M.le _ _).mp v).2.2)

theorem program (hi : S.mem i c) (hj : S.mem j c) (ij : S.mem i j)
    (left : Clear (S := S) g b T i j) (right : Clear (S := S) g b T j i) (hn : S.mem n w) :
    ∃ d, S.mem d B ∧ S.MemberSubset b d ∧ Success_d (S := S) B c M.o M.l T n d := by
  obtain ⟨p,hp,u,⟨x,hx,s,e⟩,r⟩ := left
  obtain ⟨q,hq,_,⟨y,hy,t,f⟩,l⟩ := right
  obtain ⟨a,h⟩ := (pairing M.z).total i j
  obtain ⟨z,hz,v⟩ := M.union (V.gen.proper _ hp).1 (V.gen.proper _ hq).1 (V.agree hp hq)
  have avoid : ¬ Touch_d (S := S) z i j := by
    rintro ⟨m,hm,edge⟩
    rcases (v m).mp hm with w | w
    · exact r ⟨m,w,edge⟩
    exact l (Touch_d.flip ⟨m,w,edge⟩)
  obtain ⟨d,hd,sub,word⟩ := M.write hi hj h hn hz avoid
  have ps : S.MemberSubset p d := fun m b => sub m ((v m).mpr (.inl b))
  have qs : S.MemberSubset q d := fun m b => sub m ((v m).mpr (.inr b))
  exact ⟨d,hd,fun m b => ps m (u m b),i,hi,j,hj,ij,
    ⟨x,(V.gen.proper _ hx).1,fun m b => ps m (s m b),e⟩,
    ⟨y,(V.gen.proper _ hy).1,fun m b => qs m (t m b),f⟩,a,h,word⟩

theorem hits {A : (M.ext g).Domain} (sub : (M.ext g).MemberSubset A (V.e c))
    (size : (M.ext g).Equinumerous (pairing V.z) (V.e k) A) (hn : S.mem n w) :
    ∃ i, V.e i ∈ A ∧ ∃ j, V.e j ∈ A ∧ S.mem i j ∧
      ∃ a, KPair_d S a i j ∧ ∃ d, g d ∧ Word_d (S := S) M.o M.l d a n := by
  obtain ⟨T,tr⟩ := V.trace A
  have zf' := ZFC.models_zf_l M.z
  let o := M.o
  let l := M.l
  obtainₛ D, f := ⟪d ∈ B | success_sat_l(B,c,o,l,T,n,d)⟫
  obtain ⟨d,hd,h⟩ := V.reach D (by
    intro b hb
    obtain ⟨i,hi,j,hj,ij,p,q⟩ := V.certified sub size tr hb
    obtain ⟨d,u,v,s⟩ := V.program hi hj ij p q hn
    exact ⟨d,u,v,(f _).mpr ⟨u,s⟩⟩)
  obtain ⟨db,i,hi,j,hj,ij,⟨p,u,t,e⟩,⟨q,v,r,k'⟩,a,y,word⟩ := (f d).mp h
  exact ⟨i,(tr i hi).mpr ⟨p,V.gen.upward d p hd u ((M.le _ _).mpr ⟨db,u,t⟩),e⟩,
    j,(tr j hj).mpr ⟨q,V.gen.upward d q hd v ((M.le _ _).mpr ⟨db,v,r⟩),k'⟩,ij,a,y,d,hd,word⟩

end View

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

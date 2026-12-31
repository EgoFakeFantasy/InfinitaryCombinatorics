import Formalizations.CHBracket.FactorIdentity
import Formalizations.CHBracket.ColorTable
import Formalizations.CHBracket.FactorGrades

/-!
# Small tables of four ordinals

The same box representation as for color names works for the two
graded relations. The tables are subsets of the inaccessible rank
and can be supplied as parameters to the strongly Ramsey witness.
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

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette

def BoxTable (κ T : S.Domain) (f : S.Domain → S.Domain → S.Domain → S.Domain → Prop) :=
  ∀ i p q r, Cell_d (S := S) T i p q r ↔
    S.mem i κ ∧ S.mem p κ ∧ S.mem q κ ∧ S.mem r κ ∧ f i p q r

include Z in
theoremₛ box_table {f : S.Domain → S.Domain → S.Domain → S.Domain → Prop}
    (ready : Ready_d pairs κ) (space : Supported (S := S) κ κ κ W)
    (full : ∀ z, (∃ i, S.mem i κ ∧ ∃ p, S.mem p κ ∧ ∃ q, S.mem q κ ∧
      ∃ r, S.mem r κ ∧ Box_d (S := S) z i p q r) → S.mem z W)
    (read : ∀ z, S.mem z T ↔ S.mem z W ∧ ∃ i p q r, Box_d (S := S) z i p q r ∧ f i p q r) :
    Light_d pairs κ T ∧ BoxTable (S := S) κ T f := by
  obtain ⟨_,V₀,_,v,_⟩ := ready.2.2
  constructor
  · have lim := limit zf ready.1
    apply subset_rank_light Z ready v
    intro z hz
    obtain ⟨i,hi,p,hp,q,hq,r,hr,_,_,_,_,_,_,k,l,e⟩ := space z ((read z).mp hz).1
    have mem {a} (h : S.mem a κ) : S.mem a V₀ := ZF.v_ordinal_mem_l pairs zf v h
    exact ZF.v_kpair_mem_l zf lim v (ZF.v_kpair_mem_l zf lim v (mem hi) (mem hp) l)
      (ZF.v_kpair_mem_l zf lim v (mem hq) (mem hr) e) k
  intro i p q r
  constructor
  · rintro ⟨z,hz,box⟩
    obtain ⟨hw,i',p',q',r',other,h⟩ := (read _).mp hz
    obtain ⟨rfl,rfl,rfl,rfl⟩ := box_injective box other
    obtain ⟨a,ha,b,hb,c,hc,d,hd,s⟩ := space _ hw
    obtain ⟨rfl,rfl,rfl,rfl⟩ := box_injective box s
    exact ⟨ha,hb,hc,hd,h⟩
  rintro ⟨hi,hp,hq,hr,h⟩
  obtain ⟨u,l⟩ := pairs.total i p
  obtain ⟨v,g⟩ := pairs.total q r
  obtain ⟨z,s⟩ := pairs.total u v
  have b := box_of s l g
  exact ⟨z,(read _).mpr ⟨full _ ⟨i,hi,p,hp,q,hq,r,hr,b⟩,i,p,q,r,b,h⟩,b⟩

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate RawDuo_d / rawDuo_m (F G T i p q r) in S using I :=
  ⟪∃ j B R D V h, treeLayer_sat_l(F,G,i,j,B,R,D,V,h) ∧
    ∃ a b c, entry_sat_l(a,p,T) ∧ entry_sat_l(b,q,T) ∧ entry_sat_l(c,r,T) ∧
      Transition.gradeDuo_sat_l(i,B,R,D,h,a,b,c)⟫

set_predicate RawGuard_d / rawGuard_m (F G T b i m p q) in S using I :=
  ⟪∃ j B R D V h, treeLayer_sat_l(F,G,i,j,B,R,D,V,h) ∧
    ∃ a c, entry_sat_l(a,p,T) ∧ entry_sat_l(c,q,T) ∧
      Transition.gradeGuard_sat_l(i,B,R,D,V,b,h,m,a,c)⟫

end
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.RowTrack

/-!
# A successor step above the distinguished cut

The two restricted conditions remain incompatible and predense over
the previous amalgam. This is what permits the next two-step mix.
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
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
variable {P : Run S κ}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

namespace Kit
variable (h : Kit P B R D V K α a b u p q)
include h

theorem at_cut (g : Track P D V K α a b u p q i G) (ai : S.mem α i) :
    Entry_d S α u G := by
  obtain ⟨x,e⟩ := (g.dom _).mp ai
  obtain ⟨_,_,_,_,_,_,_,_,_,_,t⟩ := g.line _ _ e
  have f := t (fun _ z => z)
  have eq := f.eq P.z.1 (self_restrict P.z ((P.stable h.base).1.rows _ h.fork.root))
  exact eq ▸ e

theorem advance (r : P.Row i C T) (d : P.Row j X Y)
    (s : S.SuccessorOf i j) (ai : S.mem α i)
    (next : Row_pr_next_d (M := S) j X Y P.b C T)
    (g : Track P D V K α a b u p q i G) :
    ∃ z, Line_d I P.F K D V α a b u p q i z ∧
      ∀ j x, Entry_d S j x G → S.IsRestrictionOf I x z j := by
  have oi := P.it.1.conditions.1.mem (P.index r)
  have oj := oi.mem s.predecessor_mem
  have ji := oi.transitive.memberSubset s.predecessor_mem
  have aj : S.MemberSubset α j := ((s α).mp ai).elim oj.transitive.memberSubset
    (fun f _ t => (f _).mp t)
  have ac := P.linked h.base d aj
  have dj := P.linked d r ji
  have l := final_link r h.last
  have m := final_link d h.last
  have ox := (P.stable d).1
  have o := (P.stable r).1.order
  obtain ⟨v,t⟩ := (g.dom _).mp s.predecessor_mem
  have hv := g.has d t
  have uv : S.IsRestrictionOf I u v α := by
    rcases (s α).mp ai with f | f
    · exact g.runs _ _ _ _ f (h.at_cut g ai) t
    have eq := P.z.1.eq_of_same_members _ _ f
    subst j
    have ev := g.fn.2 _ _ _ (h.at_cut g ai) t
    exact ev ▸ self_restrict P.z ((P.stable h.base).1.rows _ h.fork.root)
  obtain ⟨_,x,y,_,_,kv,xp,yq,f,b',_⟩ := g.line _ _ t
  have hx : S.mem x X := by
    obtain ⟨x',h',e⟩ := m.restrict _ h.left
    exact e.eq P.z.1 xp ▸ h'
  have hy : S.mem y X := by
    obtain ⟨y',h',e⟩ := m.restrict _ h.right
    exact e.eq P.z.1 yq ▸ h'
  have ha := ac.mem _ h.fork.left
  have hb := ac.mem _ h.fork.right
  have a' := restrict_arm P.z m ha hx hv f
  have b'' := restrict_arm P.z m hb hy hv b'
  have fork := lift P.z h.fork ac ox.order hx hy hv (xp.trans h.ap aj) (yq.trans h.bq aj)
    uv a' b''
  obtain ⟨w,hw,wp⟩ := l.restrict _ h.left
  obtain ⟨k,hk,kq⟩ := l.restrict _ h.right
  obtain ⟨z,hz,vz,kz,zx,zy⟩ := successor P.z ox o dj next fork hw hk
    (wp.trans xp ji) (kq.trans yq ji) kv (fun _ _ e => h.kp' _ _ ((wp.2 _ _).mp e).2)
    (fun _ _ e => h.kq _ _ ((kq.2 _ _).mp e).2)
  have zo := (P.stable h.last).1.order
  have left := extend_arm P.z l zo (dj.mem _ ha) hw hz (compose P.z dj o ha hx hz vz a' zx)
  have right := extend_arm P.z l zo (dj.mem _ hb) hk hz (compose P.z dj o hb hy hz vz b'' zy)
  refine ⟨z,⟨C,w,k,r.1,hz,kz,wp,kq,left,right,fun sub =>
    (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) α (sub _ ai)).elim⟩,?_⟩
  intro n m' e
  rcases (s _).mp (g.prior e) with c | c
  · exact (g.runs _ _ _ _ c e t).comp_l vz (oj.transitive.memberSubset c)
  have eq := P.z.1.eq_of_same_members _ _ c
  subst n
  exact (g.fn.2 _ _ _ t e) ▸ vz

end Kit
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

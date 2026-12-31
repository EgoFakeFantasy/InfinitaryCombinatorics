import Formalizations.CHBracket.FanJobs
import Formalizations.CHBracket.RelativeTables

/-!
# One binary test splits every large cone in every listed level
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
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
open Palette

def Listed (k L R : S.Domain) :=
  (∀ j E, Rd_entry_d j E R → S.mem j k ∧ S.MemberSubset E L) ∧
  ∀ j E U, Rd_entry_d j E R → Rd_entry_d j U R → E = U

include Z

theoremₛ offers (hw : S.IsOmega w) (small : Finite_d pairs w D)
    (h : Listed k L R) :
    ∃ X F, (∀ z, S.mem z X ↔ S.mem z D ∧ Request_d pairs D R z) ∧
      S.IsSetInjectionFromTo pairs F X L ∧
      ∀ z t, Rd_entry_d z t F → Offer_d (S := S) R z t := by
  obtainₛ X, x := ⟪z ∈ D | request_sat_l(D,R,z)⟫ using pairs
  have sub : S.MemberSubset X D := fun _ v => ((x _).mp v).1
  obtain ⟨U,u⟩ := KP.kprod_exists_l kp X L
  obtainₛ G, g := ⟪p ∈ U | ∃ z t, kpair0_sat_l(p,z,t) ∧ offer_sat_l(R,z,t)⟫
  have b : Table X L G (Offer_d (S := S) R) := cut_table kp u g
  have fresh z (m : S.mem z X) H (i : S.CardinalLessOrEqual pairs H X) :
      ∃ t, S.mem t L ∧ Rd_entry_d z t G ∧ ¬ S.mem t H := by
    obtain ⟨_,s,j,a,d,E,o,v,f⟩ := (x _).mp m
    obtainₛ Q, q := ⟪t ∈ E | s ⊆ t⟫
    by_contra bad
    apply f Q q
    have sub' : S.MemberSubset Q H := by
      intro t y
      by_contra n
      obtain ⟨te,st⟩ := (q t).mp y
      have r := (h.1 _ _ v).2 _ te
      exact bad ⟨t,r,(b.2 _ _).mpr ⟨m,r,s,j,a,d,E,o,v,te,st⟩,n⟩
    exact le_comp zf (ZF.exists_inclusionInjection zf pairs sub')
      (le_comp zf i (ZF.exists_inclusionInjection zf pairs sub))
  obtain ⟨F,a,t⟩ := greedy Z hw (ZF.finite_subset_l pairs zf small sub) fresh
  exact ⟨X,F,x,a,fun _ _ e => ((b.2 _ _).mp (t _ _ e)).2.2⟩

theoremₛ split (hw : S.IsOmega w) (small : Finite_d pairs w D)
    (two : Two_d S B) (d : Jobs_d pairs A k B D) (h : Listed k L R) :
    ∃ C, S.MemberSubset C L ∧ ∀ j E, Rd_entry_d j E R → ∀ s, S.mem s A →
      Heavy_d pairs E s D → Both_d (S := S) E s C := by
  obtain ⟨a,b,empty,one,t⟩ := two
  have ma := (t a).mpr (.inl one.predecessor_mem)
  have mb := t.predecessor_mem
  have ne : a ≠ b := fun e => empty a (e.symm ▸ one.predecessor_mem)
  obtain ⟨X,F,x,f,g⟩ := offers Z hw small h
  obtainₛ C, c := ⟪t ∈ L | mark_sat_l(F,a,t)⟫
  refine ⟨C,fun _ i => ((c _).mp i).1,fun j E r s m p => ?_⟩
  have get i (l : S.mem i B) u (v : S.mem u B) :
      ∃ z y, Box_d (S := S) z s j i u ∧ Rd_entry_d z y F ∧ S.mem y E ∧
        S.MemberSubset s y ∧ (S.mem y C ↔ i = a) := by
    obtain ⟨z,hz,q⟩ := job Z d m (h.1 _ _ r).1 l v
    obtain ⟨y,o,e⟩ := f.1.2.2 z ((x _).mpr ⟨hz,s,j,i,u,E,q,r,p⟩)
    obtain ⟨s',j',_,_,E',q',r',b',w'⟩ := g _ _ e
    obtain ⟨rfl,rfl,_,_⟩ := box_injective q q'
    obtain rfl := h.2 j E E' r r'
    refine ⟨z,y,q,e,b',w',⟨?_,?_⟩⟩
    · intro ys
      obtain ⟨_,z',_,_,_,l',k⟩ := (c _).mp ys
      obtain rfl := f.2 _ _ _ e l'
      exact (box_injective q k).2.2.1
    rintro rfl
    exact (c _).mpr ⟨o,z,s,j,u,e,q⟩
  have twins i (l : S.mem i B) :
      ∃ t u, S.mem t E ∧ S.mem u E ∧ S.MemberSubset s t ∧ S.MemberSubset s u ∧
        t ≠ u ∧ (S.mem t C ↔ i = a) ∧ (S.mem u C ↔ i = a) := by
    obtain ⟨x,t,xt,e,r,v,y⟩ := get i l a ma
    obtain ⟨z,u,zu,f',b',c',w⟩ := get i l b mb
    refine ⟨t,u,r,b',v,c',?_,y,w⟩
    rintro rfl
    obtain rfl := f.2 _ _ _ e f'
    exact ne (box_injective xt zu).2.2.2
  obtain ⟨u,v,r,k,su,sv,z,y,l⟩ := twins a ma
  obtain ⟨u',v',r',k',su',sv',z',y',l'⟩ := twins b mb
  exact ⟨⟨u,r,v,k,su,sv,z,y.mpr rfl,l.mpr rfl⟩,
    ⟨u',r',v',k',su',sv',z',fun w => ne (y'.mp w).symm,fun w => ne (l'.mp w).symm⟩⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.FanSigns
import Formalizations.CHBracket.LastTests

/-!
# A perfect subtree for every assignment of answers

The construction takes all initial segments of valid nodes at the
scheduled heights. It needs no choice of a single infinite branch.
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
variable {c d h f g M N₀ V : S.Domain}
local_alias "plan" => Schedule pairs w p g F V U
local_alias "valid" => Valid_d pairs p g F V H

include Z

theoremₛ Schedule.subtree (hw : S.IsOmega w) (v : perf) (d : plan) (H : S.Domain) :
    ∃ q, S.MemberSubset q p ∧ Perfect_d pairs w B T q ∧ Last.Answers_d pairs w U H q := by
  obtainₛ q, law := ⟪s ∈ p | kept_sat_l(p,g,F,V,H,s)⟫ using pairs
  have sub : S.MemberSubset q p := fun _ l => ((law _).mp l).1
  obtain ⟨o,i,empty,r⟩ := Schedule.root Z hw v d H
  refine ⟨q,sub,⟨v.1,v.2.1,⟨Miller.go sub v.2.2.1.1,?_⟩,
    ⟨o,(law o).mpr ⟨i,r⟩,empty⟩,?_⟩,?_⟩
  · intro t ht s hs st
    obtain ⟨m,n,e,x,j,l,a,b⟩ := (law _).mp ht
    exact (law _).mpr ⟨v.2.2.1.2 _ m _ hs st,n,e,x,j,l,a,Miller.go st b⟩
  · intro s hs
    obtain ⟨_,n,k,x,x',lx,u,sx⟩ := (law _).mp hs
    obtain ⟨m,C,a,b⟩ := d.more _ k
    obtain ⟨y,z,j,l,ly,lz,xy,xz,ne,ey,ez⟩ := Schedule.double Z hw v d k a b x' lx u
    obtain ⟨t,f,g',h,yz⟩ := diverge Z hw v j l ly lz ne x' xy xz
    have m' := d.orbit.step n k m a
    refine ⟨t,(law _).mpr ⟨f,m,m',y,j,ly,ey,h⟩,Miller.go sx g',fun c d' => ?_⟩
    obtain ⟨w',p',q',r'⟩ := yz c d'
    refine ⟨w',(law _).mpr ⟨p',m,m',?_⟩,q'⟩
    exact r'.elim (fun v => ⟨y,j,ly,ey,v⟩) (fun v => ⟨z,l,lz,ez,v⟩)
  intro C hC
  obtain ⟨n,k,b⟩ := (d.listed _).mp hC
  obtain ⟨m,_,a,_⟩ := d.more n k
  have read s (h : S.mem s q) (l : S.IsSequenceOfLength pairs s m) :
      S.mem s C ↔ S.mem C H := by
    obtain ⟨t,_,_,_,_,_,v',x⟩ := (law _).mp h
    exact v' n k m C a b s t l x
  exact ⟨fun u => ⟨m,d.orbit.sub _ (d.orbit.step _ k _ a),fun s h l => (read s h l).mpr u⟩,
    fun u s h c => u ((read s h (d.height n m C a b s c)).mp c)⟩

theoremₛ Schedule.answers (hw : S.IsOmega w) (ord : BinaryTree.Order pairs w B T A R false)
    (a : S.mem p A) (d : plan) (H : S.Domain) :
    ∃ q, S.mem q A ∧ Rd_entry_d q p R ∧ Last.Answers_d pairs w U H q := by
  obtain ⟨q,l,h,r⟩ := Schedule.subtree Z hw ((ord.cond p).mp a).1 d H
  have j := (ord.cond q).mpr ⟨h,by simp⟩
  exact ⟨q,j,(ord.edge _ _).mpr ⟨j,a,l⟩,r⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

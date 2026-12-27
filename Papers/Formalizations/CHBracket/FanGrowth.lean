import Formalizations.CHBracket.RowSacksProperty

/-!
# Growth of levels of a perfect tree

Every node on a level has two distinct descendants at a common later
level. The proof works for the model's own natural numbers.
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

include Z

theoremₛ upward (hw : S.IsOmega w) (h : perf) (hs : S.mem s p)
    (ls : S.IsSequenceOfLength pairs s n) (hm : S.mem m w) (nm : S.MemberSubset n m) :
    ∃ t, S.mem t p ∧ S.IsSequenceOfLength pairs t m ∧ S.MemberSubset s t := by
  obtain ⟨t,a,b,d⟩ := BinaryTree.through Z hw h hs hm
  have sub := h.2.2.1.1
  exact ⟨t,a,b,initial Z hw h.2.1 (sub _ hs) (sub _ a) ls b nm d⟩

theoremₛ unique (hw : S.IsOmega w) (h : perf) (hs : S.mem s p) (ht : S.mem t p)
    (ls : S.IsSequenceOfLength pairs s n) (lt : S.IsSequenceOfLength pairs t n)
    (hx : S.mem x p) (su : S.MemberSubset s x) (tu : S.MemberSubset t x) : s = t := by
  have sub := h.2.2.1.1
  exact same_on_cone Z hw h.2.1 (sub _ hs) (sub _ ht) ls lt
    (BinaryTree.comparable Z hw h.2.1 (sub _ hs) (sub _ ht) (sub _ hx) su tu)

theoremₛ sons (hw : S.IsOmega w) (h : perf) (hm : S.mem m w)
    (fork : Fork_d pairs w B p s m) :
    ∃ x y, S.mem x p ∧ S.mem y p ∧ S.IsSequenceOfLength pairs x m ∧
      S.IsSequenceOfLength pairs y m ∧ S.MemberSubset s x ∧ S.MemberSubset s y ∧ x ≠ y := by
  obtain ⟨t,_,st,⟨l,lm,lt⟩,split⟩ := fork
  have o := hw.isOrdinal kp
  obtain ⟨k,e,_⟩ := hw.1.2 l (o.transitive _ hm _ lm)
  have km : S.MemberSubset k m := by
    intro i r
    rcases (e i).mp r with a|a
    · exact (o.mem hm).transitive _ lm _ a
    exact (Z.1.eq_of_same_members _ _ a).symm ▸ lm
  obtain ⟨a,b,z,v,u⟩ := h.1
  have ab := v.predecessor_mem
  obtain ⟨r,f,g⟩ := split a ((u a).mpr (.inl ab))
  obtain ⟨q,d,c⟩ := split b u.predecessor_mem
  have lr := next_length Z g lt e
  have lq := next_length Z c lt e
  obtain ⟨x,hx,lx,rx⟩ := upward Z hw h f lr hm km
  obtain ⟨y,hy,ly,qy⟩ := upward Z hw h d lq hm km
  refine ⟨x,y,hx,hy,lx,ly,Miller.go st (Miller.go (Fseq_end_d.subset_l pairs g) rx),
    Miller.go st (Miller.go (Fseq_end_d.subset_l pairs c) qy),?_⟩
  rintro rfl
  obtain rfl := unique Z hw h f d lr lq hx rx qy
  obtain ⟨_,i,gi⟩ := g
  obtain ⟨_,j,cj⟩ := c
  obtain rfl := gi.prefix_sequence.length_unique Z.1 cj.prefix_sequence
  have eq := lr.2.1.2 _ _ _ gi.last_value cj.last_value
  exact z _ (eq.symm ▸ ab)

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

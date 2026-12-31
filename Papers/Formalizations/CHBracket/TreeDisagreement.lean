import Formalizations.CHBracket.TreeBranches

/-!
# A first disagreement of two finite words

The length and the least differing index are internal naturals.
We recover the actual two children in the tree at that index.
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
namespace Protected
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
variable {o h l M N₀ X₀ n' m' p' q' s' t' x' y' a' b' : S.Domain}
local_alias "perfect" => BinaryTree.Perfect_d pairs w B X
local_alias "treeOrder" => BinaryTree.Order pairs w B X A T false
local_alias "len" => S.IsSequenceOfLength pairs

set_predicate Diff_d / treeDiff_m (s t i) in S :=
  ⟪∃ a b, entry_sat_l(i,a,s) ∧ entry_sat_l(i,b,t) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

include Z

theoremₛ binary (two : Two_d S B) : ∃ o i, (∀ x, ¬ S.mem x o) ∧ S.SuccessorOf i o ∧
    o ≠ i ∧ S.mem o B ∧ S.mem i B ∧ (∀ x, S.mem x B → x = o ∨ x = i) := by
  obtain ⟨o,i,e,d,b⟩ := two
  refine ⟨o,i,e,d,fun h => KP.mem_irrefl_d kp i (h ▸ d.predecessor_mem),
    (b _).mpr (.inl d.predecessor_mem),b.predecessor_mem,?_⟩
  intro x hx
  rcases (b x).mp hx with t | t
  · exact .inl (Z.1.eq_of_same_members _ _ (((d _).mp t).resolve_left (e x)))
  exact .inr (Z.1.eq_of_same_members _ _ t)

theoremₛ digits_exhaust (two : Two_d S B) (ha : S.mem a B) (hb : S.mem b B) (ne : a ≠ b)
    (hc : S.mem c B) : c = a ∨ c = b := by
  obtain ⟨o,i,_,_,_,_,_,h⟩ := binary Z two
  rcases h _ ha with rfl|rfl <;> rcases h _ hb with e|e <;> rcases h _ hc with l|l <;> grind

theoremₛ entry_subset (f : S.IsSetFunction pairs u)
    (h : ∀ i a, Entry_d S i a u → Entry_d S i a t) : S.MemberSubset u t := by
  intro z hz
  obtain ⟨i,a,k⟩ := f.1 _ hz
  obtain ⟨v,b,m⟩ := h i a ⟨z,k,hz⟩
  exact kpair_unique_l S Z.1 b k ▸ m

theoremₛ agree (f : S.IsSetFunctionFromTo pairs u n B)
    (g : S.IsSetFunctionFromTo pairs t m B)
    (st : S.MemberSubset u s) (nm : S.MemberSubset n m)
    (same : ∀ i, S.mem i n → ¬ Diff_d (S := S) s t i) : S.MemberSubset u t := by
  apply entry_subset Z f.1
  intro i a j
  have r := f.input_mem_of_pairMember j
  obtain ⟨b,_,e⟩ := g.2.2 _ (nm _ r)
  have eq : a = b := Classical.byContradiction (fun h => same _ r ⟨a,b,promote st j,e,h⟩)
  exact eq.symm ▸ e

theoremₛ disagree (hw : S.IsOmega w) (space : Fseq_space_d pairs w B X)
    (hs : S.mem s X) (ht : S.mem t X) (no : ¬ Miller.Cone_d S s t) :
    ∃ i, S.mem i w ∧ Diff_d (S := S) s t i ∧ ∀ j, S.mem j i → ¬ Diff_d (S := S) s t j := by
  obtain ⟨n,hn,f⟩ := (space s).mp hs
  obtain ⟨m,hm,g⟩ := (space t).mp ht
  obtainₛ L,hL := ⟪i ∈ w | treeDiff_sat_l(s,t,i)⟫
  have o := hw.isOrdinal kp
  have ex : ∃ i, S.mem i L := by
    by_contra h
    have same i (hi : S.mem i n) : ¬ Diff_d (S := S) s t i :=
      fun c => h ⟨i,(hL i).mpr ⟨o.transitive _ hn _ hi,c⟩⟩
    have eq i (hi : S.mem i m) : ¬ Diff_d (S := S) t s i := by
      rintro ⟨a,b,u,v,j⟩
      exact h ⟨i,(hL i).mpr ⟨o.transitive _ hm _ hi,b,a,v,u,Ne.symm j⟩⟩
    apply no
    rcases o.compare_eq_l Z.1 hn hm with rfl|r|r
    · exact .inr (agree Z f g (fun _ t => t) (fun _ t => t) same)
    · exact .inr (agree Z f g (fun _ t => t) ((o.mem hm).transitive.memberSubset r) same)
    exact .inl (agree Z g f (fun _ t => t) ((o.mem hn).transitive.memberSubset r) eq)
  obtain ⟨i,hi,l⟩ := o.wellOrder.least _ (fun _ e => ((hL _).mp e).1) ex
  obtain ⟨iw,e⟩ := (hL _).mp hi
  refine ⟨i,iw,e,?_⟩
  intro j ji a
  rcases l _ ((hL _).mpr ⟨o.transitive _ iw _ ji,a⟩) with c|c
  · exact KP.mem_irrefl_d kp j ((c _).mp ji)
  exact KP.mem_irrefl_d kp i ((o.mem iw).transitive _ ji _ c)

theoremₛ child (hw : S.IsOmega w) (f : perfect p)
    (ht : S.mem t p) (hi : S.mem i w) (f₀ : S.IsSetFunctionFromTo pairs u i B)
    (ut : S.MemberSubset u t) (e : Entry_d S i a t) :
    ∃ v, S.mem v p ∧ Fseq_end_d pairs w v u a ∧ S.MemberSubset v t := by
  obtain ⟨_,_,g⟩ := (f.2.1 t).mp (f.2.2.1.1 _ ht)
  obtain ⟨j,v,hj,hv,d⟩ := ZF.fseq_end_exists_l pairs zf hw hi f₀ (g.output_mem_of_pairMember e)
  have vt : S.MemberSubset v t := by
    apply entry_subset Z hv.1
    intro k b r
    rcases (Fseq_end_d.entries_l pairs Z.1 d f₀.2.1 _ _).mp r with r|⟨rfl,rfl⟩
    · exact promote ut r
    exact e
  exact ⟨v,f.2.2.1.2 _ ht _ ((f.2.1 _).mpr ⟨j,hj,hv⟩) vt,d,vt⟩

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

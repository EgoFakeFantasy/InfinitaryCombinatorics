import Formalizations.CHBracket.AlternatingRule

/-!
# The longest common initial segment of two distinct words in a tree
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

include Z

theoremₛ exhaustive (t : Two_d S B) (m : S.mem a B) (n : S.mem b B) (ne : a ≠ b) :
    ∀ x, S.mem x B → x = a ∨ x = b := by
  obtain ⟨o,i,h,g,v⟩ := t
  have either y (u : S.mem y B) : y = o ∨ y = i := by
    rcases (v _).mp u with e|e
    · rcases (g _).mp e with k|k
      · exact (h _ k).elim
      exact .inl (Z.1.eq_of_same_members _ _ k)
    exact .inr (Z.1.eq_of_same_members _ _ e)
  intro x k
  rcases either _ k with rfl|rfl <;> rcases either _ m with e|e <;>
    rcases either _ n with f|f <;> first | exact .inl e.symm | exact .inr f.symm |
      exact (ne (e.trans f.symm)).elim

theoremₛ advance (hw : S.IsOmega w) (v : perf) (hs : S.mem s p)
    (ls : S.IsSequenceOfLength pairs s n) (ht : S.mem t p)
    (lt : S.IsSequenceOfLength pairs t m) (st : S.MemberSubset s t) (nm : S.mem n m) :
    ∃ a, S.mem a B ∧ ∃ u, S.mem u p ∧ Fseq_end_d pairs w u s a ∧ S.MemberSubset u t := by
  obtain ⟨hn,fn⟩ := at_length Z hw v.2.1 (v.2.2.1.1 _ hs) ls
  obtain ⟨_,ft⟩ := at_length Z hw v.2.1 (v.2.2.1.1 _ ht) lt
  obtain ⟨a,ma,e⟩ := ft.2.2 _ nm
  obtain ⟨k,u,hk,fu,l⟩ := ZF.fseq_end_exists_l pairs zf hw hn fn ma
  have sub : S.MemberSubset u t := by
    intro c b
    obtain ⟨i,x,r⟩ := fu.1.1 _ b
    have d : Entry_d S i x t := by
      rcases (Fseq_end_d.entries_l pairs Z.1 l fn.2.1 i x).mp ⟨c,r,b⟩ with j|⟨rfl,rfl⟩
      · exact BinaryTree.promote st j
      exact e
    obtain ⟨c',r',v⟩ := d
    exact ((pairs).unique r r').symm ▸ v
  exact ⟨a,ma,u,v.2.2.1.2 _ ht _ ((v.2.1 u).mpr ⟨k,hk,fu⟩) sub,l,sub⟩

theoremₛ shorter_common (hw : S.IsOmega w) (v : perf)
    (a : S.mem x p) (b : S.mem y p) (lx : S.IsSequenceOfLength pairs x m)
    (ly : S.IsSequenceOfLength pairs y m) (ne : x ≠ y) (c : S.mem s p)
    (ls : S.IsSequenceOfLength pairs s i) (sx : S.MemberSubset s x) (sy : S.MemberSubset s y) :
    S.mem i m := by
  have sub := v.2.2.1.1
  rcases KP.ordinal_trichotomy_l kp ls.1 lx.1 with rfl|d|d
  · have u := same_height Z hw v.2.1 (sub _ c) (sub _ a) ls lx sx
    have t := same_height Z hw v.2.1 (sub _ c) (sub _ b) ls ly sy
    exact (ne (u.symm.trans t)).elim
  · exact d
  exact (KP.mem_irrefl_d kp _ (shorter Z ls lx sx _ d)).elim

theoremₛ diverge (hw : S.IsOmega w) (v : perf)
    (a : S.mem x p) (b : S.mem y p) (lx : S.IsSequenceOfLength pairs x m)
    (ly : S.IsSequenceOfLength pairs y m) (ne : x ≠ y) (c : S.mem s p)
    (sx : S.MemberSubset s x) (sy : S.MemberSubset s y) :
    ∃ t, S.mem t p ∧ S.MemberSubset s t ∧ S.MemberSubset t x ∧
      ∀ d, S.mem d B → ∃ u, S.mem u p ∧ Fseq_end_d pairs w u t d ∧
        (S.MemberSubset u x ∨ S.MemberSubset u y) := by
  have sub := v.2.2.1.1
  have lt {s i} (u : S.mem s p) (l : S.IsSequenceOfLength pairs s i) :=
    shorter_common Z hw v a b lx ly ne u l
  obtainₛ D, r := ⟪i ∈ m | ∃ t ∈ p, Formula.satisfies_isSequenceOfLength_iff(t,i) ∧
    t ⊆ x ∧ t ⊆ y⟫ using pairs
  have small := fun z => fun l : S.mem z D => ((r z).mp l).1
  obtain ⟨hm,_⟩ := at_length Z hw v.2.1 (sub _ a) lx
  obtain ⟨n,hn,fn⟩ := (v.2.1 s).mp (sub _ c)
  have ls := BinaryTree.length Z hw hn fn
  have mfin : Finite_d pairs w m :=
    ⟨m,hm,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  obtain ⟨k,g,j⟩ := ZF.finite_max_l pairs zf hw lx.1 (ZF.finite_subset_l pairs zf mfin small)
    small ⟨n,(r _).mpr ⟨lt c ls sx sy,s,c,ls,sx,sy⟩⟩
  obtain ⟨km,t,ht,l,tx,ty⟩ := (r k).mp g
  have nk : S.MemberSubset n k := by
    rcases j n ((r n).mpr ⟨lt c ls sx sy,s,c,ls,sx,sy⟩) with e|e
    · exact l.1.transitive.memberSubset e
    exact fun _ h => e ▸ h
  refine ⟨t,ht,initial Z hw v.2.1 (sub _ c) (sub _ ht) ls l nk
    (BinaryTree.comparable Z hw v.2.1 (sub _ c) (sub _ ht) (sub _ a) sx tx),tx,?_⟩
  obtain ⟨d,md,u,hu,f,ux⟩ := advance Z hw v ht l a lx tx km
  obtain ⟨e,me,w',hw',f',wy⟩ := advance Z hw v ht l b ly ty km
  have diff : d ≠ e := by
    rintro rfl
    obtain rfl := fseq_end_rebuild_l pairs Z.1 f f'
    obtain ⟨i,ki,_⟩ := hw.1.2 k ((hw.isOrdinal kp).transitive _ hm _ km)
    have lu := next_length Z f l ki
    rcases j i ((r _).mpr ⟨lt hu lu ux wy,u,hu,lu,ux,wy⟩) with v|v
    · exact KP.mem_irrefl_d kp _ (lu.1.transitive _ ki.predecessor_mem _ v)
    exact KP.mem_irrefl_d kp _ (v ▸ ki.predecessor_mem)
  intro i mi
  rcases exhaustive Z v.1 md me diff i mi with rfl|rfl
  · exact ⟨u,hu,f,.inl ux⟩
  exact ⟨w',hw',f',.inr wy⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

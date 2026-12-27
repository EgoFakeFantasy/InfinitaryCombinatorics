import Formalizations.CHBracket.TreeSide

/-!
# Reassembling independent thinnings of the two sides

The new stem is the original one. Restriction to either side recovers
exactly the corresponding input, including the common predecessors.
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

variable {I : kpair_convention_l.Interpretation S}

theorem side_sub (k : Side_d I w p s a q) : S.MemberSubset q p := by
  obtain ⟨_,_,_,m⟩ := k
  exact fun _ h => ((m _).mp h).1

include Z

theoremₛ cover (hw : S.IsOmega w) (f : perfect p) (j : Pair_d pairs w B p q r) :
    ∀ t, S.mem t p ↔ S.mem t q ∨ S.mem t r := by
  obtain ⟨s,a,b,k,ha,hb,_,ne,l,r'⟩ := j
  intro t
  refine ⟨?_,fun h => h.elim (side_sub l t) (side_sub r' t)⟩
  intro ht
  obtain ⟨x,hx,dx,m⟩ := l
  obtain ⟨y,hy,dy,n⟩ := r'
  obtain ⟨u,hu,tu,c⟩ := f.2.2.2.2 _ ht
  by_cases e : u = s
  · subst u
    exact .inl ((m _).mpr ⟨ht,.inl (fun _ g => Fseq_end_d.subset_l pairs dx _ (tu _ g))⟩)
  obtain ⟨d,v,hv,mv,l,vu⟩ := stem_branch Z hw f k ⟨hu,c⟩ e
  have h := f.2.2.1.1
  have comp := BinaryTree.comparable Z hw f.2.1 (h _ ht) (h _ mv) (h _ hu) tu vu
  rcases digits_exhaust Z f.1 ha hb ne hv with rfl|rfl
  · exact .inl ((m _).mpr ⟨ht,fseq_end_rebuild_l pairs Z.1 l dx ▸ comp⟩)
  exact .inr ((n _).mpr ⟨ht,fseq_end_rebuild_l pairs Z.1 l dy ▸ comp⟩)

theoremₛ recover (hw : S.IsOmega w) (f : perfect p) (g : perfect x)
    (l : Side_d pairs w p s a q) (k : Side_d pairs w p s b r) (ne : a ≠ b)
    (xq : S.MemberSubset x q) (yr : S.MemberSubset y r)
    (u : ∀ i, S.mem i z ↔ S.mem i x ∨ S.mem i y) :
    Side_d pairs w z s a x := by
  obtain ⟨v,hv,d,m⟩ := l
  obtain ⟨w',hw',e,n⟩ := k
  have vx := contained Z hw f g m hv xq
  refine ⟨v,(u _).mpr (.inl vx),d,fun i =>
    ⟨fun a => ⟨(u _).mpr (.inl a),((m _).mp (xq _ a)).2⟩,?_⟩⟩
  rintro ⟨iz,c⟩
  rcases (u _).mp iz with i'|i'
  · exact i'
  obtain ⟨ip,iw⟩ := (n _).mp (yr _ i')
  have h := f.2.2.1
  rcases c with iv|vi
  · exact g.2.2.1.2 _ vx _ (h.1 _ ip) iv
  have vy := (n _).mpr ⟨hv,by
    rcases iw with iw|wi
    · exact .inl (fun _ a => iw _ (vi _ a))
    exact BinaryTree.comparable Z hw f.2.1 (h.1 _ hv)
      (h.1 _ hw') (h.1 _ ip) vi wi⟩
  exact (distinct Z e d (Ne.symm ne) (((n _).mp vy).2)).elim

theoremₛ reunion (hw : S.IsOmega w) (f : perfect p) (g : perfect x) (h : perfect y)
    (j : Pair_d pairs w B p q r) (xq : S.MemberSubset x q) (yr : S.MemberSubset y r)
    (u : ∀ i, S.mem i z ↔ S.mem i x ∨ S.mem i y) :
    Pair_d pairs w B z x y := by
  obtain ⟨s,a,b,k,ha,hb,emp,ne,l,n⟩ := j
  have zp : S.MemberSubset z p := fun _ e => ((u _).mp e).elim
    (fun e => side_sub l _ (xq _ e)) (fun e => side_sub n _ (yr _ e))
  have l' := recover Z hw f g l n ne xq yr u
  have n' := recover Z hw f h n l (Ne.symm ne) yr xq (fun i => (u i).trans or_comm)
  refine ⟨s,a,b,⟨?_,fun _ j' => k.2 _ (grow zp j')⟩,ha,hb,emp,ne,l',n'⟩
  obtain ⟨v,hv,d,m⟩ := l'
  obtain ⟨w',hw',e,_⟩ := n'
  have vx := (m _).mpr ⟨hv,.inl (fun _ x => x)⟩
  have sx := g.2.2.1.2 _ vx _ (f.2.2.1.1 _ k.1.1) (Fseq_end_d.subset_l pairs d)
  refine ⟨(u _).mpr (.inl sx),?_⟩
  intro c hc
  rcases digits_exhaust Z f.1 ha hb ne hc with rfl|rfl
  · exact ⟨v,hv,d⟩
  exact ⟨w',hw',e⟩

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.TreeDrop
import Formalizations.CHBracket.TreeStem

/-! # The two sides of the first split -/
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

set_predicate Cone_d / splitCone_m (p v q) in S :=
  ⟪∀ t, t ∈ q ↔ t ∈ p ∧ Miller.cone_sat_l(v,t)⟫

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Side_d / splitSide_m (w p s a q) in S using I :=
  ⟪∃ v ∈ p, fseq_end_sat_l(w,v,s,a) ∧ splitCone_sat_l(p,v,q)⟫

set_predicate Pair_d / splitPair_m (w B p q r) in S using I :=
  ⟪∃ s a b, treeStem_sat_l(w,B,p,s) ∧ a ∈ B ∧ b ∈ B ∧ Formula.satisfies_isEmpty_iff(a) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ Side_d(w,p,s,a,q) ∧ Side_d(w,p,s,b,r)⟫

end

include Z

theoremₛ sides (hw : S.IsOmega w) (o : treeOrder) (hp : S.mem p A) :
    ∃ q r, S.mem q A ∧ S.mem r A ∧ Pair_d pairs w B p q r := by
  have f := ((o.cond _).mp hp).1
  obtain ⟨s,j⟩ := stem Z hw f
  obtain ⟨a,b,e,_,ne,ha,hb,_⟩ := binary Z f.1
  obtain ⟨x,hx,k⟩ := j.1.2 _ ha
  obtain ⟨y,hy,l⟩ := j.1.2 _ hb
  obtain ⟨q,hq,v⟩ := narrow Z hw o hp hx
  obtain ⟨r,hr,u⟩ := narrow Z hw o hp hy
  exact ⟨q,r,hq,hr,s,a,b,j,ha,hb,e,ne,⟨x,hx,k,v⟩,⟨y,hy,l,u⟩⟩

theoremₛ side_unique (a₀ : Side_d pairs w p s a q) (a₁ : Side_d pairs w p s a r) : q = r := by
  obtain ⟨x,_,e,m⟩ := a₀
  obtain ⟨y,_,f,n⟩ := a₁
  have eq := fseq_end_rebuild_l pairs Z.1 e f
  subst y
  exact Z.1.eq_of_same_members _ _ (fun i => (m i).trans (n i).symm)

theoremₛ sides_unique (hw : S.IsOmega w) (f : perfect p)
    (j : Pair_d pairs w B p q r) (k : Pair_d pairs w B p x y) : q = x ∧ r = y := by
  obtain ⟨s,a,b,j,ha,hb,e,d,l,r'⟩ := j
  obtain ⟨s',a',b',k,_,hb',e',d',l',r''⟩ := k
  have es := stem_unique Z hw f j k
  have ea := Z.1.eq_of_same_members a a' (fun t => ⟨fun h => (e t h).elim,fun h => (e' t h).elim⟩)
  subst s' a'
  have eb := (digits_exhaust Z f.1 ha hb d hb').resolve_left (Ne.symm d')
  subst b'
  exact ⟨side_unique Z l l',side_unique Z r' r''⟩

theoremₛ distinct (u : Fseq_end_d pairs w x s a) (v : Fseq_end_d pairs w y s b)
    (ne : a ≠ b) : ¬ Miller.Cone_d S x y := by
  obtain ⟨_,n,f⟩ := u
  obtain ⟨_,m,g⟩ := v
  have eq := Structure.IsSequenceOfLength.length_eq Z.1 f.prefix_sequence.2 g.prefix_sequence.2
  subst m
  rintro (yx|xy)
  · exact ne (f.source.2.2.1.2 _ _ _ f.last_value (promote yx g.last_value))
  exact ne (g.source.2.2.1.2 _ _ _ (promote xy f.last_value) g.last_value)

theoremₛ contained (hw : S.IsOmega w) (f : perfect p) (g : perfect r)
    (m : Cone_d (S := S) p v q) (hv : S.mem v p) (rq : S.MemberSubset r q) : S.mem v r :=
  BinaryTree.contains Z hw g (f.2.2.1.1 _ hv) (fun _ a => ((m _).mp (rq _ a)).2)

theoremₛ separate (hw : S.IsOmega w) (f : perfect p) (g : perfect t)
    (a₀ : Side_d pairs w p s a q) (a₁ : Side_d pairs w p s b r)
    (ne : a ≠ b) (tq : S.MemberSubset t q) (tr : S.MemberSubset t r) : False := by
  obtain ⟨v,hv,d,m⟩ := a₀
  obtain ⟨y,_,e,n⟩ := a₁
  have tv := contained Z hw f g m hv tq
  exact distinct Z e d (Ne.symm ne) (((n _).mp (tr _ tv)).2)

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

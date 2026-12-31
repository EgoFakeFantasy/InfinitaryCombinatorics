import Formalizations.CHBracket.FanCommon
import Formalizations.CHBracket.FanTrace

/-!
# Tests chosen in the ground split every node of the actual tree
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
variable {N : Structure.{1}}

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Forked_d / forked_m (p n m C) in S using I :=
  ⟪∃ E, Layer_d(p,m,E) ∧ ∀ s ∈ p, Formula.satisfies_isSequenceOfLength_iff(s,n) →
    Both_d(E,s,C)⟫


namespace Guest
variable (δ : Guest S N w)
local notation "I" => pairing δ.source
local notation "J" => pairing δ.target
variable {p' s' E' : N.Domain}

structure Blocks (δ : Guest S N w) (T K : S.Domain) (p' : N.Domain)
    (g F : S.Domain) : Prop where
  jumps : S.IsSetFunctionFromTo (pairing δ.source) g w w
  tests : S.IsSetFunctionFromTo (pairing δ.source) F w K
  lt : ∀ n m, Rd_entry_d n m g → S.mem n m
  level : ∀ n m C, Rd_entry_d n m g → Rd_entry_d n C F →
    ∀ x, S.mem x C → S.mem x T ∧ S.IsSequenceOfLength (pairing δ.source) x m
  split : ∀ n m C, Rd_entry_d n m g → Rd_entry_d n C F →
    Forked_d (pairing δ.target) p' (δ.e n) (δ.e m) (δ.e C)

theorem blocks (r : Catalogue I w B T K c L) (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p') :
    ∃ g F, δ.Blocks T K p' g F := by
  obtain ⟨h,width,_⟩ := Narrow.successor_width δ.source δ.hw
  obtain ⟨g,fn,b⟩ := δ.heights_ground r.space v width
  obtain ⟨a,s,p,q,t⟩ := δ.trace_levels r v fn width
  obtain ⟨F,f,u⟩ := choices δ.source δ.hw r fn width p q
  refine ⟨g,F,fn,f,(fun _ _ e => (b _ _ e).1),?_,?_⟩
  · intro n m C e d x y
    obtain ⟨m',_,_,_,Y,i,_,_,_,l,z,_⟩ := u _ _ d
    obtain rfl := fn.1.2 _ _ _ e i
    exact (l x).mp (z x y)
  intro n m C e d
  obtain ⟨m',k,A,D,Y,i,j,o,l,y,z⟩ := u _ _ d
  obtain rfl := fn.1.2 _ _ _ e i
  obtain ⟨E,r',mE,code,hit,level'⟩ := t _ _ e
  obtain ⟨E',h',x⟩ := (b n m e).2 k A D j o l
  obtain rfl := δ.target.1.eq_of_same_members E' (δ.e E)
    (fun _ => (h' _).trans (level' _).symm)
  have sub : S.MemberSubset E Y := by
    apply δ.sub.mp
    intro w' h
    obtain ⟨i',ls⟩ := (level' _).mp h
    exact (δ.layer_image r.space y _).mpr ⟨v.2.2.1.1 _ i',ls⟩
  refine ⟨δ.e E,level',fun s' hs ls => ?_⟩
  obtain ⟨s,hs',rfl⟩ := (δ.all _ _).mp (v.2.2.1.1 _ hs)
  have sm := (o s).mpr ⟨hs',(δ.length r.space hs').mp ls⟩
  exact δ.both_image (z.2 E mE sub r' code hit s sm (δ.heavy_pull (x _ hs ls)))

end Guest
end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.LastTests
import Formalizations.CHBracket.LastGraph

/-!
# From repeated test requirements to a dense selection on the Sacks order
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
namespace Last
open Object
variable {F H U V D W L c d a b w p q x y : S.Domain}
variable {G K T u v i j k n z : S.Domain}

include Z

theoremₛ conflict (hw : S.IsOmega w) (pos : BinaryTree.Order pairs w U T B R false)
    (h : S.mem z B) (l : Rd_entry_d z p R) (m : Rd_entry_d z q R)
    (a : Yes_d pairs w p k) (b : No_d (S := S) q k) : False := by
  have t := ((pos.cond z).mp h).1
  obtain ⟨s,r,_⟩ := t.2.2.2.1
  obtain ⟨n,v,e⟩ := a
  obtain ⟨x,f,g,_⟩ := BinaryTree.through Z hw t r v
  exact b x (((pos.edge _ _).mp m).2.2 x f) (e x (((pos.edge _ _).mp l).2.2 x f) g)

theoremₛ frequent
    (tests : Tests_d pairs w B R L) (d : Data_d (S := S) X K L F G W)
    (t : Table X B Y (Accept_d pairs w K F G)) :
    Frequent_d (S := S) X B R Y := by
  intro i a p b
  obtain ⟨V,c,v⟩ := tests p b
  obtain ⟨j,r,e,f⟩ := d.1 V c i a
  obtainₛ H, h := ⟪k ∈ V | rd_entry0_sat_l(j,k,F)⟫
  obtain ⟨q,m,l,u⟩ := v H (fun _ s => ((h _).mp s).1)
  refine ⟨q,m,l,j,r,e,(t.2 _ _).mpr ⟨r,m,fun k s => ⟨?_,?_⟩⟩⟩
  · intro g
    have n := f k s (.inl g)
    exact (u k n).1 ((h _).mpr ⟨n,g⟩)
  intro g
  exact (u k (f k s (.inr g))).2 (fun n => d.2.1 _ r k s ((h _).mp n).2 g)

theoremₛ perfect (hw : S.IsOmega w) (pos : BinaryTree.Order pairs w U T B R false)
    (tests : Tests_d pairs w B R L) (d : Data_d (S := S) X K L F G W) :
    Good_d (S := S) X B R W := by
  obtain ⟨C,c⟩ := KP.kprod_exists_l kp X B
  obtainₛ Y, s := ⟪u ∈ C | ∃ i p, kpair0_sat_l(u,i,p) ∧
    accept_sat_l(w,K,F,G,i,p)⟫ using pairs
  have t : Table X B Y (Accept_d pairs w K F G) := cut_table kp c s
  refine ⟨Y,frequent Z tests d t,?_⟩
  intro i a j b n p _ q _ r v z u l m
  have g := ((t.2 _ _).mp r).2.2
  have h := ((t.2 _ _).mp v).2.2
  rcases d.2.2 i a j b n with ⟨k,y,f⟩ | e
  · rcases f with ⟨o,x⟩|⟨o,x⟩
    · exact (conflict Z hw pos u l m ((g k y).1 o) ((h k y).2 x)).elim
    exact (conflict Z hw pos u m l ((h k y).1 x) ((g k y).2 o)).elim
  exact e

end Last
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.LiftedFiltration
import Formalizations.CHBracket.LabelCells
import Formalizations.CHBracket.ClauseAbsolute

/-!
# Codes for the permitted alternatives of each open clause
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

namespace Cuts
variable {w κ : S.Domain}
namespace Reflection
open Palette
variable {B R L X Y F A i r g p s x q u v : S.Domain} {G : S.Domain → Prop}
variable {D N K H T t d k j a : S.Domain}

theorem box_unique {u v} (e : Extensional S)
    (b : Box_d (S := S) u r k i a) (c : Box_d (S := S) v r k i a) : u = v := by
  obtain ⟨_,_,_,_,_,_,p,h,j⟩ := b
  obtain ⟨_,_,_,_,_,_,q,l,m⟩ := c
  obtain rfl := kpair_unique_l _ e h l
  obtain rfl := kpair_unique_l _ e j m
  exact kpair_unique_l _ e p q

include Z in
theorem small_boxes (h : Inaccessible_d (pairing Z) κ) (m : S.mem N κ) (b : S.mem d κ) :
    ∃ W, SmallSet_d (pairing Z) κ W ∧
      (∀ z, S.mem z W ↔ ∃ r, S.mem r N ∧ ∃ k, S.mem k N ∧
        ∃ i, S.mem i N ∧ ∃ a, S.mem a d ∧ Box_d (S := S) z r k i a) := by
  obtain ⟨W,w⟩ := space (ZF.modelsKP (ZFC.models_zf_l Z)) N d
  obtain ⟨X,x⟩ := KP.kprod_exists_l (ZF.modelsKP (ZFC.models_zf_l Z)) N N
  obtain ⟨Y,y⟩ := KP.kprod_exists_l (ZF.modelsKP (ZFC.models_zf_l Z)) N d
  obtain ⟨T,t⟩ := KP.kprod_exists_l (ZF.modelsKP (ZFC.models_zf_l Z)) X Y
  have s := SmallSet_d.ordinal Z m
  have l := SmallSet_d.product Z h (SmallSet_d.product Z h s s x)
    (SmallSet_d.product Z h s (SmallSet_d.ordinal Z b) y) t
  refine ⟨W,SmallSet_d.subset Z l ?_,w⟩
  intro z q
  obtain ⟨r,f,k,g,i,j,a,b,_,_,u,_,v,_,p,e,c⟩ := (w z).mp q
  exact (t z).mpr ⟨_,(x _).mpr ⟨r,f,k,g,e⟩,_,(y _).mpr ⟨i,j,a,b,c⟩,p⟩

end Reflection

namespace Lifted
open Cuts.Reflection
variable (T : Lifted S κ w) {r k i a q : S.Domain}

theorem option_fixed (F : T.M₀.X.Domain) (u : S.mem r κ) (v : S.mem k κ)
    (m : S.mem i κ) (b : S.mem a κ) (t : S.mem q κ) :
    Option_d (S := S) F.val r k i a q ↔ Option_d (S := S) (T.A.j F).val r k i a q := by
  have l := T.j₁.clause_option F ⟨_,T.W.small u⟩ ⟨_,T.W.small v⟩
    ⟨_,T.W.small m⟩ ⟨_,T.W.small b⟩ ⟨_,T.W.small t⟩
  change Option_d (S := S) F.val r k i a q ↔ Option_d (S := S) (T.A.j F).val
    (T.A.j ⟨_,T.W.small u⟩).val (T.A.j ⟨_,T.W.small v⟩).val
    (T.A.j ⟨_,T.W.small m⟩).val (T.A.j ⟨_,T.W.small b⟩).val (T.A.j ⟨_,T.W.small t⟩).val at l
  rwa [T.A.fixes u,T.A.fixes v,T.A.fixes m,T.A.fixes b,T.A.fixes t] at l

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

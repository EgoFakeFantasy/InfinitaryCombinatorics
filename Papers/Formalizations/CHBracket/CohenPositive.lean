import Formalizations.CHBracket.CohenRead
import Formalizations.CHBracket.JointGoals

/-!
# A positive extension of every model with continuum ℵ₂

Forcing with finite binary functions on the square times omega
preserves the background and gives the all-colors relation.

Haoxuan Ye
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
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U W I D L T E Y₀ X₀ : S.Domain}


variable {M : Board S w k c J B R} {g : S.Domain → Prop}
namespace View
variable (V : View M g)

theorem compatible : ∀ p, p ∈ V.G → ∀ q, q ∈ V.G → Agree_d (pairing V.z) p q := by
  intro x u y v
  obtain ⟨p,hp,rfl⟩ := (V.filter x).mp u
  obtain ⟨q,hq,rfl⟩ := (V.filter y).mp v
  obtain ⟨r,hr,a,b⟩ := V.gen.directed _ _ hp hq
  have f : Pfn_d (pairing V.z) (V.e M.X) (V.e M.Y) (V.e r) :=
    image_pfn_l V.e V.inj V.full ((M.fn r).mp (V.gen.proper r hr).1).1
  exact fun x y t e d => f.1.2 x y t (lift_entry e (V.subset.mpr ((M.le _ _).mp a).2.2))
    (lift_entry d (V.subset.mpr ((M.le _ _).mp b).2.2))

theorem image_digit (h : Digit_d (S := S) p a m y) :
    Digit_d (S := M.ext g) (V.e p) (V.e a) (V.e m) (V.e y) := by
  obtain ⟨x,r,t⟩ := h
  exact ⟨V.e x,image_kpair_l V.e V.full r,V.entry.mpr t⟩

theorem image_word (h : Word_d (S := S) M.o M.l p a n) :
    Word_d (S := M.ext g) (V.e M.o) (V.e M.l) (V.e p) (V.e a) (V.e n) := by
  refine ⟨V.image_digit h.1,fun x t => ?_⟩
  obtain ⟨m,u,rfl⟩ := (V.full _ _).mp t
  exact V.image_digit (h.2 _ u)

theorem rainbow : Rainbow_d (pairing V.z) (V.e w) (V.e k) (V.e c) := by
  obtain ⟨R,r,h⟩ := paint V.z V.nat V.second.1.1 (V.mem.mpr M.zero)
    (fun e => M.split (V.inj e)) V.compatible
  refine ⟨R,r,fun A sub size x hx => ?_⟩
  obtain ⟨n,hn,rfl⟩ := (V.full w _).mp hx
  obtain ⟨i,hi,j,hj,ij,a,d,p,t,f⟩ := V.hits sub size hn
  have ne : V.e i ≠ V.e j := fun e => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l M.z))
    j (V.inj e ▸ ij)
  exact ⟨V.e i,hi,V.e j,hj,ne,h _ (sub _ hi) _ (sub _ hj) _ hx
    ⟨V.e a,.inl ⟨V.mem.mpr ij,image_kpair_l V.e V.full d⟩,V.e p,V.in_filter.mpr t,V.image_word f⟩⟩

include V in
theorem positive (a : Background_d (pairing M.z) w k c P) :
    (M.ext g).Models Joint.positive := by
  obtain ⟨Q,u⟩ := V.background a
  refine Joint.positive_iff.mpr ⟨V.z,(Joint.both_iff _ _).mpr ⟨?_,?_⟩⟩
  · exact (at_env _ (V.e w)).mpr ((continuumTwo_sat_l (pairing V.z) V.z.1 _).mpr
      ⟨V.e w,V.e k,V.e c,Q,u⟩)
  apply (Unordered.strong_at (ZFC.models_zf_l V.z)).mpr
  exact (at_env _ (V.e w)).mpr ((strong_sat_l (pairing V.z) V.z.1 _).mpr
    ⟨V.e w,V.e k,V.e c,u.1,u.2.1,u.2.2.1,V.rainbow⟩)

end View

include Z in
theorem all_positive (a : Background_d (pairing Z) w k c P)
    (j : S.IsCartesianProduct (pairing Z) J c c) (h : Cohen_spec_d (pairing Z) J B R)
    {g : S.Domain → Prop} (gen : Generic_d S B R B g) :
    (extension_l S (ZFC.models_zf_l Z) B R B g).Models Joint.positive := by
  obtain ⟨M⟩ := board Z a j h
  obtain ⟨V⟩ := M.view gen
  exact V.positive a

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

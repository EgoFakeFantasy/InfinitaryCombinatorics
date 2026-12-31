import Formalizations.CHBracket.FactorOrdered
import Formalizations.CHBracket.FactorJoin
import Formalizations.CHBracket.TreeGradesTop

/-!
# Comparing names by their values and recovering joins

Rows need only be equivalent in the preorder. Antisymmetry in the
tree factor turns this equivalence into literal equality of values.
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
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z

theorem value_eq (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (g : J₀.Cell y t q)
    (pq : Entry_d S p q V) (qp : Entry_d S q p V) (gen : Generic_d S B R B U₀) (gx : U₀ x)
    {a b : (Ext).Domain} (vs : Qval_d S B R B U₀ s a) (vt : Qval_d S B R B U₀ t b) :
    a = b := by
  have gy := gen.upward _ _ gx g.pre ((f.order g).mp pq).1
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U₀
  obtain ⟨w,X,L,_,o⟩ := sacks _ gen _ _ vQ vT
  have a₀ := ((o.edge _ _).mp (f.le g pq gen gx vT vs vt)).2.2
  have b₀ := ((o.edge _ _).mp (g.le f qp gen gy vT vt vs)).2.2
  exact (ez gen).1.eq_of_same_members _ _ (fun i => ⟨a₀ i,b₀ i⟩)

theorem le_of_eq (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (g : J₀.Cell y t q)
    (xy : Entry_d S x y R)
    (ok : ∀ U, Generic_d S B R B U → U x → ∀ a b,
      Qval_d S B R B U s a → Qval_d S B R B U t b → a = b) :
    Entry_d S p q V := by
  apply f.test g xy
  intro U gen gx T' a b vT vs vt
  obtain rfl := ok U gen gx _ _ vs vt
  obtain ⟨Q',vQ⟩ := name_value_l (R := R) (z := B) (U := U) J₀.domain_name
  obtain ⟨w,X,L,_,o⟩ := sacks _ gen _ _ vQ vT
  have h := f.member gen gx vQ vs
  exact (o.edge _ _).mpr ⟨h,h,fun _ m => m⟩

theorem join_values (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (g : J₀.Cell x t q)
    (h : J₀.Cell x u r) (j : Cuts.Join_d (S := S) D V p q r) : J₀.Holds Upper x s t u := by
  obtain ⟨z,v,k,d,l⟩ := J₀.join_witness sacks f g j.1.2.2.1
  have vr := l.2 _ h.row j.1.1 j.1.2.1
  have rv := j.2 _ k.row l.1.1 l.1.2.1
  intro U gen gx Q' T' a b c vQ vT vs vt vu
  obtain ⟨i,vz⟩ := name_value_l (R := R) (z := B) (U := U) k.name
  obtain rfl := J₀.value_eq sacks h k rv vr gen gx vu vz
  exact d U gen gx _ _ _ _ _ vQ vT vs vt vz

theorem duo_join (sacks : J₀.SacksFiber) (d : J₀.Duo p q r) :
    Cuts.Join_d (S := S) D V q r p := by
  obtain ⟨x,s,t,u,f,g,h⟩ := J₀.duo_read d
  apply J₀.join_of_holds g h f
  intro U gen gx Q' T' b c a vQ vT vt vu vs
  obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
  have m := f.member gen gx vQ vs
  exact pair_join (ez gen) hw o m (g.member gen gx vQ vt) (h.member gen gx vQ vu)
    ((canonical_at (ez gen) hw ((o.cond _).mp m).1).mp
      ((J₀.duo_iff f g h).mp d U gen gx a b c vs vt vu))

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

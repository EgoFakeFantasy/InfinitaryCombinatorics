import Formalizations.CHBracket.RowTransport

/-!
# Pointwise bounds and narrow slaloms through either type of factor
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

namespace Factor
variable {w W : S.Domain} {η : Env S 3} {H : S.Domain → Prop}
local notation "B" => η.bound 1
local notation "R" => η.bound 2
local notation "b" => η.bound 0

theorem order (t : Factor Z w η) : Cond_order_d S B R B :=
  t.elim (fun a => (Bounding.binary_step _ Sacks.full Sacks.presents S Z η a).1) And.left

theorem base (t : Factor Z w η) (g : Generic_d S B R B H) : H b := by
  obtain ⟨p,k⟩ := g.inhabited
  exact g.upward p b k (t.top Z).1 ((t.top Z).2 p (g.proper p k).1)

theoremₛ bound (hw : S.IsOmega w) (t : Factor Z w η) (g : Generic_d S B R B H)
    (old : Bounding.Cofinal_d pairs w W) :
    Miller.CheckedAt Z Bounding.Property w W b B R H := by
  have O := order Z t
  have hb := base Z t g
  obtain ⟨e,chk,all,inj⟩ := check_map_l O zf g hb
  have C := preserves_zfc_l O Z g
  refine ⟨C,e,chk,?_⟩
  rcases t with a | ⟨_,_,c⟩
  · have f := (Bounding.binary_step _ Sacks.full Sacks.presents S Z η a).2
    exact Bounding.preserve Z hw O g hb C e chk all inj old (fun Y => f w Y hw)
  have d := closed_distributive_l O zf (ZFC.dc_l pairs Z hw) hw c
  constructor
  · intro y l
    obtain ⟨x,i,rfl⟩ := (all W y).mp l
    exact image_function_l e inj all (old.1 x i)
  intro y l
  obtain ⟨x,i,rfl⟩ := no_new_functions_l O zf g d hb e chk all l
  obtain ⟨u,v,k⟩ := old.2 x i
  exact ⟨e u,(image_member_l e inj all).mpr v,
    (Bounding.lt_image Z C e inj all i (old.1 u v)).mpr k⟩

theoremₛ localize (hw : S.IsOmega w) (t : Factor Z w η) (g : Generic_d S B R B H)
    (C : (extension_l S zf B R B H).Models ZFC)
    (e : S.Domain → (extension_l S zf B R B H).Domain)
    (chk : ∀ a s, Check_d S b a s → Qval_d S B R B H s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, S.mem x a ∧ e x = y) (inj : Function.Injective e)
    (test : Narrow.Tests_d pairs w W) :
    Narrow.Captured_d (pairing C) (e w) (e W) := by
  have O := order Z t
  have hb := base Z t g
  rcases t with a | ⟨_,_,c⟩
  · exact (BinaryTree.narrow_step _ Sacks.full Sacks.presents S Z η a).2
      w H hw g C e chk all inj W test
  have d := closed_distributive_l O zf (ZFC.dc_l pairs Z hw) hw c
  intro a X u y l lt
  obtain ⟨p,q,r,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all u
  obtain ⟨x,i,rfl⟩ := no_new_functions_l O zf g d hb e chk all l
  have f := ((test p q).mp r).1.1
  obtain ⟨v,h,s⟩ := Narrow.full Z test p q r x i ((Bounding.lt_image Z C e inj all i f).mp lt)
  refine ⟨e v,(image_member_l e inj all).mpr h,?_⟩
  intro z m
  obtain ⟨z',k,rfl⟩ := (all _ _).mp m
  exact (image_member_l e inj all).mpr (s _ k)

end Factor
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

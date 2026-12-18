import PPointPlay
import BinaryProper

/-! One side of a name and all the possible answers below a Sacks condition. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Sacks
open BinaryTree RowQuotient YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T false

/-- The same side remains attainable throughout a stronger cone.
Its witness in the base may depend on the condition. -/
theoremₛ side (hw : M.IsOmega w) (base : PBase_d pairs w D)
    (bits : Bits M w A T H K) (hp : M.mem p A) :
    ∃ R J, M.mem R A ∧ Entry_d M R p T ∧ (J = H ∨ J = K) ∧
      ∀ q, M.mem q A → Entry_d M q R T →
        ∃ X, M.mem X D ∧ Possible_d M w A T J q X := by
  by_cases yes : ∀ q, M.mem q A → Entry_d M q p T →
      ∃ X, M.mem X D ∧ Possible_d M w A T H q X
  · exact ⟨p,H,hp,bits.refl p hp,.inl rfl,yes⟩
  obtain_dep ⟨R,bad⟩ := Classical.not_forall.mp yes
  obtain_dep ⟨hr,bad⟩ := Classical.not_imp.mp bad
  obtain_dep ⟨rp,no⟩ := Classical.not_imp.mp bad
  refine ⟨R,K,hr,rp,.inr rfl,fun q hq qr => ?_⟩
  obtain_dep ⟨X,xd,either⟩ := possible_side Z hw bits base hq
  refine ⟨X,xd,either.resolve_left fun hit => no ⟨X,xd,fun i hi => ?_⟩⟩
  obtain_dep ⟨r,ha,rq,marks⟩ := hit i hi
  exact ⟨r,ha,bits.trans r q R ha hq hr rq qr,marks⟩

variable (M : Structure.{u}) in
set_predicate Response_d / response_m (H p X i s r) in M :=
  ⟪r ⊆ p ∧ s ∈ r ∧ (∀ t ∈ r, Miller.cone_sat_l(s,t)) ∧
    ∀ x ∈ i, x ∈ X → entry_sat_l(x,r,H)⟫

variable (M : Structure.{u}) in
set_predicate Offers_d / offers_m (w A H p s X) in M :=
  ⟪∀ i ∈ w, ∃ r ∈ A, response_sat_l(H,p,X,i,s,r)⟫

theoremₛ offer (hw : M.IsOmega w) (pos : poset)
    (same : ∀ q, M.mem q A → Entry_d M q R T → ∃ X, M.mem X D ∧ Possible_d M w A T H q X)
    (hp : M.mem p A) (pr : Entry_d M p R T) (hs : M.mem s p) :
    ∃ X, M.mem X D ∧ Offers_d M w A H p s X := by
  obtain_dep ⟨q,hq,law⟩ := BinaryTree.narrow Z hw pos hp hs
  obtain ⟨_,hr,pr'⟩ := (pos.edge p R).mp pr
  obtain_dep ⟨X,xd,hit⟩ := same q hq ((pos.edge q R).mpr
    ⟨hq,hr,fun t ht => pr' t ((law t).mp ht).1⟩)
  refine ⟨X,xd,fun i hi => ?_⟩
  obtain_dep ⟨r,ha,rq,marks⟩ := hit i hi
  have sub := ((pos.edge r q).mp rq).2.2
  have cone t (ht : M.mem t r) := ((law t).mp (sub t ht)).2
  have sr := contains Z hw ((pos.cond r).mp ha).1 (((pos.cond p).mp hp).1.2.2.1.1 s hs) cone
  exact ⟨r,ha,fun t ht => ((law t).mp (sub t ht)).1,sr,cone,marks⟩

end Sacks
end InfinitaryCombinatorics.CountableSupport

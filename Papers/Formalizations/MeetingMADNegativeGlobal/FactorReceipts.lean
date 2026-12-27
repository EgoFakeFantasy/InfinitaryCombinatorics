import Formalizations.MeetingMADNegativeGlobal.NativeFixedReduction
import Formalizations.MeetingMADNegativeGlobal.FactorIntoFinal

/-! Compose the actual immediate-factor receipt with a full image
into the terminal extension. Every transported row, menu, and old-actor
budget is a literal set, not a statement about a new terminal subset. -/
namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeInner

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

variable {w K W h X₀ : M.Domain}

/-- An immediate factor witness for one reflected old MAD gives the
final reduction, once its actual check images are linked to the
terminal iteration's check images. -/
theorem fixed_reduction_via_factor_receipts
    {I N : Structure.{u}} (ZI : I.Models ZFC) (ZN : N.Models ZFC)
    (a : M.Domain → I.Domain) (v : I.Domain → N.Domain)
    (ai : Function.Injective a)
    (af : ∀ x y, I.mem y (a x) ↔ ∃ z, M.mem z x ∧ a z=y)
    (vi : Function.Injective v)
    (vf : ∀ x y, N.mem y (v x) ↔ ∃ z, I.mem z x ∧ v z=y)
    (hw : M.IsOmega w) (wi : I.IsOmega (a w)) (wn : N.IsOmega (v (a w)))
    (grid : DyadicGrid_d pairs w K W)
    (bh : Narrow.Budget_d pairs w h) (dh : DyadicBudget_d pairs w h)
    (family : Narrow.Tests_d pairs w X₀)
    (captured : Narrow.Captured_d (pairing ZN) (v (a w)) (v (a X₀)))
    {F Aold : I.Domain} {A : N.Domain}
    (ff : I.IsSetFunctionFromTo (pairing ZI) F (a W) (a w))
    (ri : DyadicRowInjective_d I F)
    (mad : MadFamily_d (pairing ZN) (v (a w)) A)
    (oldSub : N.MemberSubset (v Aold) A)
    (old : ∀ x, I.mem x Aold → ∃ Y, PacketPreimage_d I F (a W) x Y ∧
      DyadicSmall_d (pairing ZI) (a w) (a K) (a W) Y)
    (poison : ∀ S, PacketMenus.Menu_d pairs w K h S →
      MenuPoison_d (pairing ZI) (a w) (a h) Aold F (a S)) :
    DyadicReduction_d (pairing ZN) (v (a w)) (v (a K)) (v (a W)) A (v F) := by
  let e := v ∘ a
  have ei : Function.Injective e := vi.comp ai
  have ef : ∀ x y, N.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z=y := by
    intro x y
    constructor
    · intro hy
      obtain ⟨q,hq,rfl⟩ := (vf (a x) y).mp hy
      obtain ⟨p,hp,rfl⟩ := (af x q).mp hq
      exact ⟨p,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact (vf (a x) (v (a p))).mpr ⟨a p,(af x (a p)).mpr ⟨p,hp,rfl⟩,rfl⟩
  have gridI := image_dyadic_grid Z ZI a ai af hw wi grid
  have fN := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ZN))) v vi vf ff
  have rN := image_grid_row_injective ZI ZN v vi vf gridI ff ri
  apply fixed_reduction_from_captured_poison Z ZN e ei ef hw wn grid bh dh family captured fN rN mad oldSub
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (vf Aold y).mp hy
    obtain_dep ⟨Y,pre,small⟩ := old x hx
    exact ⟨v Y,image_packet_preimage ZI ZN v vi vf pre,
      image_dyadic_small ZI ZN v vi vf wi wn small⟩
  · intro S hS
    exact image_menu_poison ZI ZN v vi vf wi wn (poison S hS)

#print axioms fixed_reduction_via_factor_receipts
end Formalizations.MeetingMADNegativeGlobal

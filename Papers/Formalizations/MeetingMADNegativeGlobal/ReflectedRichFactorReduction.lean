import Formalizations.MeetingMADNegativeGlobal.ReflectedFactorReduction
import Formalizations.MeetingMADNegativeInner.NativeGenericMapBundle
import Formalizations.MeetingMADNegativeInner.NativeGenericPoison

/-! The second-stage receipt is now discharged by the actual
weighted rich-packet generic, all old actors and literal menus.
This is the complete reflected stage reduction used by the final
diamond iteration. -/
namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeInner
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
variable {α B R b Aname Tname tname C S D V : M.Domain} {U : M.Domain → Prop}
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

theorem reflected_rich_factor_reduction
    (O : Cond_order_d M B R B) (L : Cond_order_d M C S C)
    (last : Cond_order_d M D V D) (lastGen : Generic_d M D V D U)
    (link : Row_link_d pairs α B R C S) (step : Row_next_d M α B R b Aname Tname tname C S)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M Aname Tname) b)
    {j k} (h : PrefixMap Z B R D V U j) (g : PrefixMap Z C S D V U k)
    (hb : M.mem b B ∧ U b)
    {Q J : (earlier).Domain}
    (va : Qval_d M B R B (fun p => M.mem p B ∧ U p) Aname Q)
    (vt : Qval_d M B R B (fun p => M.mem p B ∧ U p) Tname J)
    (factorOrder : Cond_order_d (earlier) Q J Q)
    {w K W h₀ X₀ : M.Domain}
    (hw : M.IsOmega w)
    (grid : DyadicGrid_d pairs w K W)
    (bh : Narrow.Budget_d pairs w h₀) (dh : DyadicBudget_d pairs w h₀)
    (family : Narrow.Tests_d pairs w X₀)
    (f₀ : M.Domain → (earlier).Domain)
    (chk₀ : ∀ a s, Check_d M b a s → Qval_d M B R B (fun p => M.mem p B ∧ U p) s (f₀ a))
    (f₀f : ∀ x y, (earlier).mem y (f₀ x) ↔ ∃ z, M.mem z x ∧ f₀ z=y)
    (f₀i : Function.Injective f₀)
    (nat₀ : (earlier).IsOmega (f₀ w))
    (ZN : (later).Models ZFC)
    (e₀ : M.Domain → (later).Domain)
    (chkN : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e₀ a))
    (natN : (later).IsOmega (e₀ w))
    (captured : Narrow.Captured_d (pairing ZN) (e₀ w) (e₀ X₀))
    {Aold Usel Dal Ssp top : (earlier).Domain} {A : (later).Domain}
    (mad : MadFamily_d (pairing ZN) (e₀ w) A)
    (oldSub : (later).MemberSubset (j Aold) A)
    (oldMad : MadFamily_d (pairing h.zfc) (f₀ w) Aold)
    (sel : NativeSelective (pairing h.zfc) (f₀ w) Aold Usel)
    (alphabet : PacketAlphabet_d (pairing h.zfc) (f₀ w) Dal)
    (space : Fseq_space_d (pairing h.zfc) (f₀ w) Dal Ssp)
    (pos : PacketPoset_d (pairing h.zfc) (f₀ w) Aold Usel (f₀ K) Dal Ssp Q J top) :
    ∃ F, DyadicReduction_d (pairing ZN) (e₀ w) (e₀ K) (e₀ W) A F := by
  apply reflected_factor_reduction Z O L last lastGen link step pre h g hb va vt factorOrder
    hw grid bh dh family f₀ chk₀ nat₀ ZN e₀ chkN natN captured mad oldSub
  intro G gen
  dsimp only
  intro ZI b₁ hb₁ a₁ chk₁ ai₁ af₁ nat₁
  have gridE := image_dyadic_grid Z h.zfc f₀ f₀i f₀f hw nat₀ grid
  have dhE := image_dyadic_budget Z h.zfc f₀ f₀i f₀f hw nat₀ dh
  obtain_dep ⟨branch,F,natI,gridI,branchFn,branches,arityF,ff,ri,rowmap,old⟩ :=
    native_packet_generic_map_bundle h.zfc nat₀ sel alphabet space pos gridE factorOrder gen hb₁ ZI a₁ chk₁ af₁ ai₁
  refine ⟨F,ff,ri,?_,?_⟩
  · intro x hx
    exact old x hx
  · intro S₀ hS
    have menu := PacketMenus.image_menu Z h.zfc f₀ f₀i f₀f hS
    exact native_packet_menu_poison h.zfc ZI nat₀ sel oldMad alphabet space gridE.1 dhE pos gen
      a₁ ai₁ af₁ nat₁ branches rowmap menu

#print axioms reflected_rich_factor_reduction
end Formalizations.MeetingMADNegativeGlobal

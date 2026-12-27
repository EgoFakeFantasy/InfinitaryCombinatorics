import Formalizations.MeetingMADNegativeGlobal.NativePoisonTransport
import Formalizations.MeetingMADNegativeInner.DyadicKatetovSentence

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
variable {w K W F Y : M.Domain}

theorem image_grid_row_injective {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (grid : DyadicGrid_d pairs w K W)
    (ff : M.IsSetFunctionFromTo pairs F W w)
    (ri : DyadicRowInjective_d M F) : DyadicRowInjective_d N (e F) := by
  intro i a b p q z hp hq pz qz
  obtain_dep ⟨p₀,z₀,pz₀,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj full pz
  obtain_dep ⟨q₀,z₁,qz₀,rfl,ezz⟩ := image_entry_pull_l kp C.1 e inj full qz
  have eq := inj ezz
  subst z₁
  obtain_dep ⟨i₀,hi,k,a₀,ik,ak,key⟩ := (grid.2.2 p₀).mp (ff.input_mem_of_pairMember pz₀)
  obtain_dep ⟨i₁,hi',k',b₀,ik',bk,key'⟩ := (grid.2.2 q₀).mp (ff.input_mem_of_pairMember qz₀)
  obtain ⟨ie,ae⟩ := kpair_injective_l N (image_kpair_l e full key) hp
  obtain ⟨ie',be⟩ := kpair_injective_l N (image_kpair_l e full key') hq
  have eq := inj (ie'.trans ie.symm)
  subst i₁
  exact ae.symm.trans ((congrArg e (ri i₀ a₀ b₀ p₀ q₀ z₀ key key' pz₀ qz₀)).trans be)

/-- Actual fixed dyadic Katětov reduction in the terminal model.
Only the local poison certificates, already in that model, are
inputs: no remaining limit, row arithmetic or ideal-closure premise. -/
theorem fixed_reduction_from_captured_poison {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (grid : DyadicGrid_d pairs w K W) {h X₀ : M.Domain}
    (bh : Narrow.Budget_d pairs w h) (dh : DyadicBudget_d pairs w h)
    (family : Narrow.Tests_d pairs w X₀) (captured : Narrow.Captured_d (pairing C) (e w) (e X₀))
    {F Aold A : N.Domain} (ff : N.IsSetFunctionFromTo (pairing C) F (e W) (e w))
    (ri : DyadicRowInjective_d N F)
    (mad : MadFamily_d (pairing C) (e w) A) (oldSub : N.MemberSubset Aold A)
    (old : ∀ a, N.mem a Aold → ∃ Y, PacketPreimage_d N F (e W) a Y ∧
      DyadicSmall_d (pairing C) (e w) (e K) (e W) Y)
    (poison : ∀ S, PacketMenus.Menu_d pairs w K h S →
      MenuPoison_d (pairing C) (e w) (e h) Aold F (e S)) :
    DyadicReduction_d (pairing C) (e w) (e K) (e W) A F := by
  apply dyadic_reduction_of_actors C nat (image_dyadic_grid Z C e inj full hw nat grid) ff ri
  exact capture_every_final_actor Z C e inj full hw nat grid bh dh family captured ff mad oldSub old poison

#print axioms image_grid_row_injective
#print axioms fixed_reduction_from_captured_poison
end Formalizations.MeetingMADNegativeGlobal

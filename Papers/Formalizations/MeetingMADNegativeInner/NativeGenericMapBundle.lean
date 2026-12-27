import Formalizations.MeetingMADNegativeInner.NativePacketGridOrdered
import Formalizations.MeetingMADNegativeInner.NativeActorSmall
import Formalizations.MeetingMADNegativeGlobal.NativeDyadicImage

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- Literal packet grid map is injective in every source row. This is
the exact object-level injection needed for finite-preimage smallness. -/
theorem native_ordered_grid_row_inj {w K W D g F : M.Domain}
    (grid : DyadicGrid_d pairs w K W)
    (fn : M.IsSetFunctionFromTo pairs g w D)
    (ff : M.IsSetFunctionFromTo pairs F W w)
    (rowmap : ∀ n k Q, Entry_d M n k K → Entry_d M n Q g →
      ∃ h, M.IsSetBijectionFromTo pairs h k Q ∧
        (∀ i j x y, M.mem i j → Entry_d M i x h → Entry_d M j y h → M.mem x y) ∧
        ∀ a x p, KPair_d M p n a → (Entry_d M a x h ↔ Entry_d M p x F)) :
    DyadicRowInjective_d M F := by
  intro i a b p q z ip iq pz qz
  obtain_dep ⟨j,jw,k,a',jk,a'k,pa⟩ := (grid.2.2 p).mp (ff.input_mem_of_pairMember pz)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ip pa
  obtain_dep ⟨Q,_,iQ⟩ := fn.2.2 i jw
  obtain_dep ⟨h,bj,_,law⟩ := rowmap i k Q jk iQ
  have az := (law a z p ip).mpr pz
  have bz := (law b z q iq).mpr qz
  have eq := bj.1.2 a b z az bz
  exact eq

variable {w A U K D S C R top W : M.Domain}

/-- Immediate checked extension of the actual packet factor carries one
actual ordered grid map, with the genuine generic branch and row
witnesses, and all old MAD actors already have small preimage. -/
theorem native_packet_generic_map_bundle
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (alphabet : PacketAlphabet_d pairs w D) (space : Fseq_space_d pairs w D S)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (grid : DyadicGrid_d pairs w K W)
    (O : Cond_order_d M C R C) {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    {b} (hb : G b)
    (ez : (extension_l M zf C R C G).Models ZFC)
    (e : M.Domain → (extension_l M zf C R C G).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M C R C G s (e a))
    (full : ∀ a y, (extension_l M zf C R C G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) :
    let N := extension_l M zf C R C G
    ∃ g F, N.IsOmega (e w) ∧ DyadicGrid_d (pairing ez) (e w) (e K) (e W) ∧
      N.IsSetFunctionFromTo (pairing ez) g (e w) (e D) ∧
      (∀ p, G p → PacketBranch_d (pairing ez) (e w) (e D) (e p) g) ∧
      PacketArity_d (pairing ez) (e w) (e K) g ∧
      N.IsSetFunctionFromTo (pairing ez) F (e W) (e w) ∧ DyadicRowInjective_d N F ∧
      (∀ n k Q, Entry_d N n k (e K) → Entry_d N n Q g →
        ∃ h, N.IsSetBijectionFromTo (pairing ez) h k Q ∧
          (∀ i j x y, N.mem i j → Entry_d N i x h → Entry_d N j y h → N.mem x y) ∧
          ∀ a x p, KPair_d N p n a → (Entry_d N a x h ↔ Entry_d N p x F)) ∧
      ∀ a, N.mem a (e A) → DyadicPreimageSmall_d (pairing ez) (e w) (e K) (e W) F a := by
  dsimp only
  let N := extension_l M zf C R C G
  have nat : N.IsOmega (e w) := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have egrid := Formalizations.MeetingMADNegativeGlobal.image_dyadic_grid Z ez e inj full hw nat grid
  obtain_dep ⟨g,fn,branches,arity⟩ :=
    packet_generic_in_extension Z hw sel.free.infinite alphabet space pos O gen hb ez e chk full inj
  obtain_dep ⟨F,ff,rowmap⟩ :=
    packet_grid_map_ordered ez nat egrid.1 fn arity egrid.2.2
  have rowinj := native_ordered_grid_row_inj ez egrid fn ff rowmap
  refine ⟨g,F,nat,egrid,fn,branches,arity,ff,rowinj,rowmap,?_⟩
  intro a ha
  obtain_dep ⟨a₀,ha₀,rfl⟩ := (full A a).mp ha
  exact packet_generic_old_actor_small Z ez hw space grid.1 sel pos gen e inj full nat branches egrid rowmap ha₀

#print axioms native_ordered_grid_row_inj
#print axioms native_packet_generic_map_bundle
end Formalizations.MeetingMADNegativeInner

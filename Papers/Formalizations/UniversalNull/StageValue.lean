import Formalizations.UniversalNull.BranchValue
import YesMetaZFC.Model.Forcing.Stage.Extension
import YesMetaZFC.Model.Forcing.Stage.NameMap.Check

/-! Use the actual upstream name map of a regular forcing map. Its
transitive action on the two generic extensions and its agreement with
checks are consequences of the stage transport theorems. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}


variable {C J₀ z₀ : M.Domain} {U₀ : M.Domain → Prop}
local_alias "target" => extension_l M zf C J₀ z₀ U₀

include Z in
theoremₛ stage_bit (src : Cond_order_d M T R T) (dst : Cond_order_d M C J₀ z₀)
    (reg : Reg_map_d M T R T C J₀ z₀ F)
    (mapTop : ∀ d, ent b d F ↔ d = c)
    (generic : Generic_d M C J₀ z₀ U₀) (gc : U₀ c)
    (e : M.Domain → (target).Domain)
    (check : ∀ x s, Check_d M c x s → Qval_d M C J₀ z₀ U₀ s (e x))
    (code : CodesName_d M w T R b t H) (nt : Name_d M T t) (map : Nmap_d M F t s)
    {v : (target).Domain} (value : Qval_d M C J₀ z₀ U₀ s v) (hi : M.mem i w) :
    (target).mem (e i) v ↔ ∃ p, Pull_generic_d M F U₀ p ∧ ent i p H := by
  have bg : Pull_generic_d M F U₀ b := ⟨c,(mapTop c).mpr rfl,gc⟩
  have meet : ∃ a, Pull_generic_d M F U₀ a := ⟨b,bg⟩
  have old := reg_generic_l src dst zf reg generic meet
  obtain_dep ⟨j,chk,_,_⟩ := check_map_l src zf old bg
  obtain_dep ⟨m,vals,all,inj⟩ := stage_extension_l src dst zf reg generic meet
  obtain_dep ⟨Y,ty⟩ := name_value_l (R := R) (z := T) (U := Pull_generic_d M F U₀) nt
  have eq := qval_unique_l value (vals Y t s ty map)
  obtain_dep ⟨p,cp,_⟩ := zf_check_l M zf (old.proper b bg).1 i
  obtain_dep ⟨q,cq,_⟩ := zf_check_l M zf (generic.proper c gc).1 i
  have ci := qval_unique_l (check i q cq) (vals (j i) p q (chk i p cp) (nmap_check_l zf mapTop cp cq))
  rw [ci,eq]
  exact (image_member_l m inj all).trans (name_value Z src bg old code ty j chk hi)

variable {Ω : M.Domain → Prop}

include Z in
theoremₛ mapped_sample (src : Cond_order_d M T R T) (dst : Cond_order_d M C J₀ z₀)
    (reg : Reg_map_d M T R T C J₀ z₀ F)
    (mapTop : ∀ d, ent b d F ↔ d = c)
    (generic : Generic_d M C J₀ z₀ U₀) (gc : U₀ c)
    (e : M.Domain → (target).Domain)
    (check : ∀ x s, Check_d M c x s → Qval_d M C J₀ z₀ U₀ s (e x))
    (inj : Function.Injective e)
    (all : ∀ q v, (target).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    (code : CodesName_d M w T R b t H) (nt : Name_d M T t) (map : Nmap_d M F t s)
    {y x S' P' : (target).Domain}
    (value : Qval_d M C J₀ z₀ U₀ s y) (real : (target).MemberSubset y (e w))
    (gen : Generic_d M D V D Ω) (gs : ∀ v, (target).mem v S' ↔ ∃ p, Ω p ∧ e p = v)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (sys : System_d pairs w P X T R b D V)
    (bits : RowQuotient.Bits M w T R H K)
    (hk : M.mem k w) (py' : (target).IsPowerSetOf P' (e w))
    (hx : (target).mem x P')
    (sync : ∀ p, Pull_generic_d M F U₀ p ↔ trace M (target) e x w P b T R k Ω p) :
    Readout_d (target) (e w) (e P) S' (e H) (e k) x y := by
  have ez := preserves_zfc_l dst Z generic
  obtain_dep ⟨f,ff,reads⟩ := make_reading ez py' (e P) S' (e H) (e k)
  obtain_dep ⟨v,_,xv⟩ := ff.2.2 x hx
  have read := reads x v xv
  have hb := (reg.domain b c ((mapTop c).mpr rfl)).1
  have eq : v = y := by
    apply ez.1.eq_of_same_members
    intro l
    by_cases hl : (target).mem l (e w)
    · obtain_dep ⟨i,hi,rfl⟩ := (all w l).mp hl
      rw [read_trace Z ez e inj all gen gs hw py sys bits hk py' src hb read hx hi,
        stage_bit Z src dst reg mapTop generic gc e check code nt map value hi]
      exact exists_congr (fun p => and_congr (sync p).symm Iff.rfl)
    exact iff_of_false (fun h => hl ((read l).mp h).1) (fun h => hl (real l h))
  exact eq ▸ read

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest

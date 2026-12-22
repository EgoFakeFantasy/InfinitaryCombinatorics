import Formalizations.UniversalNull.TemplateName
import Formalizations.UniversalNull.ChartPersistence

/-! The branch reading agrees with an actual template name evaluated in
the label extension, and with its image in a further extension. -/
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

open RandomInput Guardrail.Prediction
variable {N : Structure.{u}} (Z' : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (all : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
variable {Ω : M.Domain → Prop} {S' P' f' x' y' u' v' : N.Domain}
    (gen : Generic_d M D V D Ω) (gs : ∀ v, N.mem v S' ↔ ∃ p, Ω p ∧ e p = v)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (sys : System_d pairs w P X T R b D V)
    (bits : RowQuotient.Bits M w T R H K)
    (hk : M.mem k w) (py' : N.IsPowerSetOf P' (e w))
local_alias "edge" => image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj all


include Z in
theoremₛ name_value (ord : Cond_order_d M T R T) (gb : Ω b)
    (filter : Generic_d M T R T Ω) (code : CodesName_d M w T R b t H)
    {Y : (extension_l M zf T R T Ω).Domain} (val : Qval_d M T R T Ω t Y)
    (j : M.Domain → (extension_l M zf T R T Ω).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M T R T Ω s (j a))
    (hi : M.mem i w) :
    (extension_l M zf T R T Ω).mem (j i) Y ↔ ∃ p, Ω p ∧ ent i p H := by
  obtain_dep ⟨a,h,v,ng,cv,ch,force⟩ := code
  have hb := (filter.proper b gb).1
  have ez := preserves_zfc_l ord Z filter
  obtain_dep ⟨e,checks,full,inject⟩ := check_map_l ord zf filter gb
  obtain_dep ⟨G,gv⟩ := name_value_l (R := R) (z := T) (U := Ω) ng.1
  let L := extension_l M zf T R T Ω
  let ρ : Env M 4 := ⟨Surface.sp_cons a (Surface.sp_cons v (Surface.sp_cons h
    (Surface.sp_cons t Fin.elim0))),fun _ => T⟩
  let ξ : Env L 4 := ((((Definable.nilEnv G).push Y).push (e H)).push (e w)).push G
  have vals : ∀ l, Qval_d M T R T Ω (ρ.bound l) (ξ.bound l) :=
    Fin.cases gv (Fin.cases (checks w v cv) (Fin.cases (checks H h ch) (Fin.cases val (fun l => l.elim0))))
  have sat := (forcing_closed_truth_l zf ord filter bitValue_m bitValue_m_freeClosed ρ ξ vals).mp
    ⟨b,gb,force b hb (filter.proper b gb).2⟩
  have bits : BitValue_d L G (e w) (e H) Y := (bitValue_sat_l L ez.1 ξ).mp sat
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb i
  rw [qval_unique_l (chk i s cs) (checks i s cs)]
  exact (bits (e i) ((image_member_l e inject full).mpr hi)).trans
    (generic_value Z ez e inject full (gname_value_l zf ord filter ng gv e checks) i)

local_alias "br" => trace M N e x' w P b T R k Ω
local_alias "lab" => extension_l M zf T R T br

include Z Z' inj all gen gs hw py sys bits hk py' in
theoremₛ branch_value (ord : Cond_order_d M T R T) (hb : M.mem b T)
    (top : ∀ p, M.mem p T → ent p b R) (code : CodesName_d M w T R b t H)
    (read : Readout_d N (e w) (e P) S' (e H) (e k) x' y') (hx : N.mem x' P')
    {Y : (lab).Domain} (val : Qval_d M T R T br t Y)
    (j : M.Domain → (lab).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M T R T br s (j a))
    (hi : M.mem i w) : N.mem (e i) y' ↔ (lab).mem (j i) Y := by
  have nat := (checked_law Z Z' e inj all hw py).1
  have generic := branch_generic Z Z' e inj all hw nat py x' sys hk ord hb gen
  obtain_dep ⟨p,gp⟩ := generic.inhabited
  have gb := generic.upward p b gp hb (top p (generic.proper p gp).1)
  exact (read_trace Z Z' e inj all gen gs hw py sys bits hk py' ord hb read hx hi).trans
    (name_value Z ord gb generic code val j chk hi).symm

include Z Z' inj all gen gs hw py sys bits hk py' in
theoremₛ image_value (ord : Cond_order_d M T R T) (hb : M.mem b T)
    (top : ∀ p, M.mem p T → ent p b R) (code : CodesName_d M w T R b t H)
    (read : Readout_d N (e w) (e P) S' (e H) (e k) x' y') (hx : N.mem x' P')
    {Y : (lab).Domain} (val : Qval_d M T R T br t Y)
    (j : M.Domain → (lab).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M T R T br s (j a))
    (embed : (lab).Domain → N.Domain) (faithful : Function.Injective embed)
    (full : ∀ a v, N.mem v (embed a) ↔ ∃ x, (lab).mem x a ∧ embed x = v)
    (commutes : ∀ a, embed (j a) = e a) (real : (lab).MemberSubset Y (j w)) :
    y' = embed Y := by
  apply Z'.1.eq_of_same_members
  intro r
  have sub : N.MemberSubset (embed Y) (e w) := by
    rw [← commutes]
    intro v hv
    obtain_dep ⟨a,ha,rfl⟩ := (full Y v).mp hv
    exact (image_member_l embed faithful full).mpr (real a ha)
  by_cases hr : N.mem r (e w)
  · obtain_dep ⟨i,hi,rfl⟩ := (all w r).mp hr
    have hit := branch_value Z Z' e inj all gen gs hw py sys bits hk py' ord hb top code read hx val j chk hi
    rw [hit,← commutes i]
    exact (image_member_l embed faithful full).symm
  exact iff_of_false (fun h => hr ((read r).mp h).1) (fun h => hr (sub r h))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest

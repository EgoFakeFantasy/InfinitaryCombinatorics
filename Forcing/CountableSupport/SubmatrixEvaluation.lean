import SubmatrixList
import NicePacking

/-! One function in the extension for the entire indexed family of names. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include O gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))

/-- A single function in the extension evaluates every row.
The argument and value graphs are exact in both directions. -/
theoremₛ evaluate (gb : Ω b) (fn : func f S Q) (stock : Pool_d pairs ν b D N Q)
    {Y : (large).Domain} (pow : (large).IsPowerSetOf Y (e N)) :
    ∃ F, (large).IsSetFunctionFromTo (op) F (e S) Y ∧
      ∀ i, M.mem i S → ∀ y, Entry_d (large) (e i) y F ↔
        ∃ s, ent i s f ∧ Qval_d M D V D Ω s y := by
  have hb := (gen.proper b gb).1
  have names s (hs : M.mem s Q) := simple_name Z hb ((stock s).mp hs).1
  obtain_dep ⟨t,nt,law⟩ := list_name Z hb fn names
  obtain_dep ⟨F,vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  have unpack z (hz : z ∈ F) :
      ∃ i s y, M.mem i S ∧ ent i s f ∧ Qval_d M D V D Ω s y ∧ KPair_d (large) z (e i) y := by
    obtain_dep ⟨u,p,up,_,vu⟩ := (qval_mem_l O zf gen vt).mp hz
    obtain_dep ⟨_,i,hi,s,c,ix,cs,key⟩ := (law u p).mp up
    obtain_dep ⟨y,vs⟩ := name_value_l (R := V) (z := D) (U := Ω)
      (names _ (fn.output_mem_of_pairMember ix))
    exact ⟨i,s,y,hi,ix,vs,nkpair_val_l O zf gen key (chk i c cs) vs vu⟩
  have read i (hi : M.mem i S) y : Entry_d (large) (e i) y F ↔
      ∃ s, ent i s f ∧ Qval_d M D V D Ω s y := by
    constructor
    · rintro ⟨z,key,hz⟩
      obtain_dep ⟨j,s,v,_,js,vs,tag⟩ := unpack z hz
      obtain ⟨eq,rfl⟩ := kpair_injective_l (large) key tag
      have ij := inj eq
      subst j
      exact ⟨s,js,vs⟩
    rintro ⟨s,ix,vs⟩
    obtain_dep ⟨c,cs,nc,_⟩ := zf_check_l M zf hb i
    obtain_dep ⟨u,key⟩ := nkpair_l M zf D c s
    have nu := nkpair_name_l M zf nc (names _ (fn.output_mem_of_pairMember ix)) key
    obtain_dep ⟨z,vu⟩ := name_value_l (R := V) (z := D) (U := Ω) nu
    exact ⟨z,nkpair_val_l O zf gen key (chk i c cs) vs vu,(qval_mem_l O zf gen vt).mpr
      ⟨u,b,(law u b).mpr ⟨rfl,i,hi,s,c,ix,cs,key⟩,gb,vu⟩⟩
  have total x (hx : x ∈ e S) : ∃ y, y ∈ Y ∧ Entry_d (large) x y F := by
    obtain ⟨i,hi,rfl⟩ := (full S x).mp hx
    obtain_dep ⟨s,hs,ix⟩ := fn.2.2 i hi
    obtain_dep ⟨y,vs⟩ := name_value_l (R := V) (z := D) (U := Ω) (names s hs)
    exact ⟨y,(pow y).mpr (simple_value Z O gen e chk full ((stock s).mp hs).1 vs),
      (read i hi y).mpr ⟨s,ix,vs⟩⟩
  have dom x y (xy : Entry_d (large) x y F) : x ∈ e S := by
    obtain_dep ⟨z,key,hz⟩ := xy
    obtain_dep ⟨i,_,_,hi,_,_,tag⟩ := unpack z hz
    exact (full S x).mpr ⟨i,hi,(kpair_injective_l (large) key tag).1.symm⟩
  refine ⟨F,⟨⟨?_,?_⟩,?_,total⟩,read⟩
  · intro z hz
    obtain_dep ⟨i,_,y,_,_,_,tag⟩ := unpack z hz
    exact ⟨e i,y,tag⟩
  · intro x y z xy xz
    obtain ⟨i,hi,rfl⟩ := (full S x).mp (dom x y xy)
    obtain_dep ⟨s,ix,vs⟩ := (read i hi y).mp xy
    obtain_dep ⟨r,ir,vr⟩ := (read i hi z).mp xz
    have eq := fn.1.2 i s r ix ir
    subst r
    exact qval_unique_l vs vr
  intro x
  exact ⟨fun hx => (total x hx).elim fun y h => ⟨y,h.2⟩,fun h => h.elim (dom x)⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport

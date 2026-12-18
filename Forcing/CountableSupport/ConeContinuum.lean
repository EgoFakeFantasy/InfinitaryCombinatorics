import ConeSeed
import MatrixCardinality

/-! Both continuum bounds on the final complete suborder. -/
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
def ReflexiveCode (ψ : BinarySchema 1) : Prop :=
  ∀ {K : Structure.{u}}, K.Models ZFC → ∀ c x, FormulaAt_d K ψ c x x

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


/-- Evaluating the list gives an injection, even if the
continuum target is singular. -/
theoremₛ lower {ψ : BinarySchema 1} (ref : ReflexiveCode.{u} ψ) (gb : Ω b)
    (o : ord γ) (smallN : card N w) (list : Climb_d pairs ψ w D V b c N γ)
    {Y : (large).Domain} (power : (large).IsPowerSetOf Y (e w)) :
    (large).CardinalLessOrEqual (op) (e γ) Y := by
  obtain_dep ⟨a,P,f,ca,p,fn,edges⟩ := list
  obtain_dep ⟨W,pw⟩ := ZF.exists_powerSet (ZFC.models_zf_l C₀) (e N)
  obtain_dep ⟨F,hf,read⟩ := evaluate Z O gen e chk full inj C₀ gb fn p pw
  obtain_dep ⟨j,nw⟩ := smallN
  have iw := ZF.power_injection_l (op) (ZFC.models_zf_l C₀) pw power
    (image_injection_l e inj full nw)
  refine compose_size C₀ ⟨F,hf,?_⟩ iw
  intro x y z xz yz
  obtain ⟨i,hi,rfl⟩ := (full γ x).mp (hf.input_mem_of_pairMember xz)
  obtain ⟨k,hk,rfl⟩ := (full γ y).mp (hf.input_mem_of_pairMember yz)
  obtain_dep ⟨s,ix,vs⟩ := (read i hi z).mp xz
  obtain_dep ⟨t,kt,vt⟩ := (read k hk z).mp yz
  have bad {u v} (h : Forced_d M (opposite ψ) D V a u v)
      (vu : Qval_d M D V D Ω u z) (vv : Qval_d M D V D Ω v z) : False :=
    (opposite_iff ψ (large) (e c) z z).mp (holds Z O gen h (chk c a ca) vu vv)
      (ref C₀ (e c) z)
  rcases KP.ordinal_trichotomy_l kp (o.mem hi) (o.mem hk) with eq | ik | ki
  · exact congrArg e eq
  · exact (bad (edges i k s t ik ix kt) vs vt).elim
  exact (bad (edges k i t s ki kt ix) vt vs).elim

theoremₛ exact_continuum {ψ : BinarySchema 1} (ref : ReflexiveCode.{u} ψ)
    (hw : M.IsOmega w) (gb : Ω b) (cc : Ccc_d M pairs w D V D)
    (inf : M.IsInfiniteCardinal pairs w γ) (cap : Capacity_d pairs w γ)
    (size : card D γ) (sn : card N w) (list : Climb_d pairs ψ w D V b c N γ)
    {Y : (large).Domain} (power : (large).IsPowerSetOf Y (e w)) :
    (large).IsCardinalOf (op) (e γ) Y := by
  obtain_dep ⟨S,space,bound⟩ := cap
  obtainₛ W,pw := ⟪𝒫(w)⟫
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l C₀)) hw
  have hi := proper_continuum_of_codes Z hw pw
    (fun _ _ cross code => compose_size Z (sequence_codes Z hw inf space pw size cross code) bound)
    (fun p hp => ⟨p,below_refl_l O hp (nz Z hp),hp⟩) O (ccc_proper_l O Z hw cc)
      gen gb C₀ e chk full inj nat power
  have lo := lower Z O gen e chk full inj C₀ ref gb inf.1.1 sn list power
  exact ⟨(ccc_infinite_cardinal_l O Z gen hw cc inf gb e inj full chk).1,
    ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l C₀) (op) lo hi⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport

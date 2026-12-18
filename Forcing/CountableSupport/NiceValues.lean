import NiceDecisions

/-! All new subsets have small names, without a well-foundedness hypothesis. -/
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
include O gen chk full

omit full in
theoremₛ checked_mem (hb : M.mem b D) {x : (large).Domain} (vt : Qval_d M D V D Ω t x)
    (i : M.Domain) : e i ∈ x ↔ ∃ p, Ω p ∧ Named_mem_d D V D b t i p := by
  constructor
  · intro h
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb i
    obtain_dep ⟨p,gp,hit⟩ := (qval_mem_forcing_l O zf gen (chk i s cs) vt).mpr h
    exact ⟨p,gp,s,cs,hit⟩
  rintro ⟨p,gp,s,cs,hit⟩
  exact (qval_mem_forcing_l O zf gen (chk i s cs) vt).mp ⟨p,gp,hit⟩

/-- Even if t is only incidentally a subset in this generic,
the chosen small name r has exactly the same value here. -/
theoremₛ same_value (hb : M.mem b D) (s : Simple_d M b D N r)
    (h : Same_d M b D V N t r)
    {x : (large).Domain} (vt : Qval_d M D V D Ω t x) (sub : (large).MemberSubset x (e N)) :
    Qval_d M D V D Ω r x := by
  obtain_dep ⟨y,vy⟩ := name_value_l (R := V) (z := D) (U := Ω) (simple_name Z hb s)
  have into := simple_value Z O gen e chk full s vy
  have law i (hi : M.mem i N) : e i ∈ x ↔ e i ∈ y := by
    rw [checked_mem Z O gen e chk hb vt,checked_mem Z O gen e chk hb vy]
    refine ⟨?_,?_⟩
    · rintro ⟨p,gp,hit⟩
      exact ⟨p,gp,(h i hi p (gen.proper p gp).1).mp hit⟩
    rintro ⟨p,gp,hit⟩
    exact ⟨p,gp,(h i hi p (gen.proper p gp).1).mpr hit⟩
  suffices eq : x = y from eq.symm ▸ vy
  apply (preserves_zfc_l O Z gen).1.eq_of_same_members
  intro a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := (full N a).mp (sub a ha)
    exact (law i hi).mp ha
  intro ha
  obtain ⟨i,hi,rfl⟩ := (full N a).mp (into a ha)
  exact (law i hi).mpr ha

/-- Surjectivity onto every subset of the checked domain. -/
theoremₛ onto (hw : M.IsOmega w) (hb : M.mem b D) (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (size : card N ν)
    {x : (large).Domain} (sub : (large).MemberSubset x (e N)) :
    ∃ r, Nice_d pairs ν b D N r ∧ Qval_d M D V D Ω r x := by
  obtain_dep ⟨t,nt,vt⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) x
  obtain_dep ⟨r,s,h⟩ := normalize Z hw O hb inf cc size nt
  exact ⟨r,s,same_value Z O gen e chk full hb s.1 h vt sub⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport

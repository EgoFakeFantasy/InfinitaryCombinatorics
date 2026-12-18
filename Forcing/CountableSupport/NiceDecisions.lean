import NicePacking

/-! Uniform normalization before choosing the generic, in object ZFC. -/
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
variable (M : Structure.{u}) in
set_predicate Same_d / same_m (b D V N t r) in M :=
  ⟪∀ i ∈ N, ∀ p ∈ D,
    named_mem_sat_l(D,V,D,b,t,i,p) ↔ named_mem_sat_l(D,V,D,b,r,i,p)⟫

include Z in
/-- Equality of the atomic Boolean values on the checked
domain, proved using density and substitution on names. -/
theoremₛ same (O : order D V D) (hb : M.mem b D) (nt : Name_d M D t)
    (tab : Table_d M b D V N t F) (read : Packed_d M b N F r) :
    Same_d M b D V N t r := by
  intro i hi p hp
  constructor
  · intro hit
    apply (Cones.named_regular Z O hb r i).2 p hp (nz Z hp)
    intro q qp
    obtain_dep ⟨A,ia⟩ := tab.1 i hi
    have dec := (tab.2 i A ia).2
    obtain_dep ⟨a,ha,s,sq,sa⟩ := dec.2.2 q qp.1 (named_mem_lower_l O p q hp qp hit)
    obtain_dep ⟨c,cs,nc,_⟩ := zf_check_l M zf hb i
    exact ⟨s,sq,c,cs,mem_force_entry_l O zf sq.1 nc (dec.1.1 a ha).1
      ((read c a).mpr ⟨i,hi,A,cs,ia,ha⟩) sa⟩
  rintro ⟨c,cs,hit⟩
  have nc := check_name_l M (check_range_l M zf) hb cs
  refine ⟨c,cs,mem_force_dense_l O hp ?_⟩
  intro q qp
  obtain_dep ⟨s,u,a,sq,ua,sa,eq⟩ := hit.2 q qp
  obtain_dep ⟨j,_,A,cu,ja,ha⟩ := (read u a).mp ua
  have dec := (tab.2 j A ja).2
  have nu := check_name_l M (check_range_l M zf) hb cu
  obtain_dep ⟨v,cv,yes⟩ := dec.2.1 a ha
  have e := check_unique_l M Z.1 (check_ind_l M zf) b j v u cv cu
  subst v
  have sv := (regular_mem_l O u t).1 a s (dec.1.1 a ha).1 ⟨sq.1,sq.2.1,sa⟩ yes
  exact ⟨s,sq,mem_force_left_l O zf nu nc nt (eq_force_symm_l zf nc nu eq) sv⟩

theoremₛ normalize (hw : M.IsOmega w) (O : order D V D) (hb : M.mem b D)
    (inf : M.IsInfiniteCardinal pairs w ν) (cc : Ccc_d M pairs ν D V D)
    (size : card N ν) (nt : Name_d M D t) :
    ∃ r, Nice_d pairs ν b D N r ∧ Same_d M b D V N t r := by
  obtain_dep ⟨F,r,tab,read,h⟩ := pack Z hw O hb inf cc size t
  exact ⟨r,h,same Z O hb nt tab read⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate NiceLaw_d / niceLaw_m () in M using I, hE :=
  ⟪∀ w ν b D V N, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) →
    cond_order_sat_l(D,V,D) → b ∈ D → ccc_sat_l(ν,D,V,D) →
    Formula.satisfies_cardinalLessOrEqual_iff(N,ν) →
    ∃ P, Pool_d(ν,b,D,N,P) ∧ (∀ r ∈ P, name_sat_l(D,r)) ∧
      ∀ t, name_sat_l(D,t) → ∃ r ∈ P, Same_d(b,D,V,N,t,r)⟫

noncomputable def niceLaw : Sentence := ⟨niceLaw_m,niceLaw_m_freeClosed⟩

theoremₛ derives_nice : Derives ZFC niceLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  apply (niceLaw_sat_l (pairing C) C.1 η).mpr
  intro w ν b D V X hw inf O hb cc size
  obtain_dep ⟨P,hp⟩ := pool C hb ν X
  refine ⟨P,hp,fun r hr => simple_name C hb ((hp r).mp hr).1,fun t nt => ?_⟩
  obtain_dep ⟨r,nr,h⟩ := normalize C hw O hb inf cc size nt
  exact ⟨r,(hp r).mpr nr,h⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport

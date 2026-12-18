import TraceTags
import PrefixContinuum

/-! Simultaneous decisions for an arbitrary relation in the terminal extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

variable {U₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U₀
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ U₀ p)

variable (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
  (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U₀ s (e a))
  (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
  (inj : Function.Injective e) {G' : (later).Domain}
  (filter : ∀ y, y ∈ G' ↔ ∃ p, U₀ p ∧ e p = y)
include ez chk full inj filter

/-- Atomic truth on an arbitrary checked domain. The ground table
is uniform over all members, including all internal codes. -/
theorem checked_table (O : Cond_order_d M D V D) (base : M.mem b D)
    (gen : Generic_d M D V D U₀) {Y' : (later).Domain}
    (sub : (later).MemberSubset Y' (e W)) :
    ∃ T, Decode_d (later) (e W) G' (e T) Y' := by
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U₀) Y'
  obtain_dep ⟨T,table⟩ := decision_table Z D V b t W
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  refine ⟨T,sub,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := (full W x).mp hx
  constructor
  · intro hit
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf base i
    obtain_dep ⟨p,hp,force⟩ := (qval_mem_forcing_l O zf gen (chk i s cs) val).mpr hit
    exact ⟨e p,(filter _).mpr ⟨p,hp,rfl⟩,
      (edge i p T).mp ((table i p).mpr ⟨hi,(gen.proper p hp).1,s,cs,force⟩)⟩
  rintro ⟨q,hq,iq⟩
  obtain ⟨p,hp,rfl⟩ := (filter q).mp hq
  obtain_dep ⟨_,_,s,cs,force⟩ := (table i p).mp ((edge i p T).mpr iq)
  exact (qval_mem_forcing_l O zf gen (chk i s cs) val).mp ⟨p,hp,force⟩

/-- Record decisions for any terminal relation on indices and reals.
The table may be large. No enumeration of the relation in the ground
or in a prefix is assumed. -/
theorem tag_table (O : Cond_order_d M D V D) (base : M.mem b D)
    (gen : Generic_d M D V D U₀) (κ C : M.Domain) (w' A' : (later).Domain) :
    ∃ T, ∀ i H X, i ∈ e κ → H ∈ e C → Decode_d (later) w' G' H X →
      (Entry_d (later) i X A' ↔ ∃ q, q ∈ G' ∧ Tag_d (later) (e T) i H q) := by
  obtainₛ L,prod := ⟪κ × C⟫ using pairs
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj full prod
  obtain_dep ⟨Y,sub,law⟩ := report ez square w' G' A'
  obtain_dep ⟨T,read⟩ := checked_table Z ez e chk full inj filter O base gen sub
  refine ⟨T,?_⟩
  intro i H X hi hc dec
  constructor
  · intro hit
    obtain_dep ⟨z,pair⟩ := (pairing ez).total i H
    obtain_dep ⟨q,hq,edge⟩ := (read.2 z ((square z).mpr ⟨i,hi,H,hc,pair⟩)).mp
      ((law i H z hi hc pair X dec).mpr hit)
    exact ⟨q,hq,z,pair,edge⟩
  rintro ⟨q,hq,z,pair,edge⟩
  exact (law i H z hi hc pair X dec).mp
    ((read.2 z ((square z).mpr ⟨i,hi,H,hc,pair⟩)).mpr ⟨q,hq,edge⟩)

end RowTrace
end InfinitaryCombinatorics.CountableSupport

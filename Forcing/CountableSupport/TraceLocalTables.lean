import TraceTransport

/-! Bounded support for the real code in a positive trace. -/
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

/-- Trim an earlier name's table to the actual prefix, keeping
all its positive hits there. The table is in the single ground
pool of relations on ω times the full order. -/
theorem local_code (O : Cond_order_d M B R B) (link : Row_link_d pairs α B R D V)
    (base : M.mem b B) {j'} (map : PrefixMap Z B R D V U₀ j')
    (prod : M.IsCartesianProduct pairs P w D) (power : M.IsPowerSetOf C P)
    (nr : Name_d M B r) {X' : (later).Domain} (sub : (later).MemberSubset X' (e w))
    (val : Qval_d M D V D U₀ r X') :
    ∃ H, H ∈ e C ∧ LocalTable_d (later) (e w) (e B) H ∧ Decode_d (later) (e w) G' H X' := by
  obtain_dep ⟨A,ap,read⟩ := name_table Z O link base e chk map prod nr val
  obtainₛ H,test := ⟪z ∈ A | ∃ n ∈ w, ∃ p ∈ B, kpair_sat_l(z,n,p)⟫
  have loc : LocalTable_d M w B H := fun z hz => ((test z).mp hz).2
  have hc := (power H).mpr (fun z hz => ap z ((test z).mp hz).1)
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  refine ⟨e H,(image_member_l e inj full).mpr hc,(local_image Z ez e inj full).mpr loc,sub,?_⟩
  intro y hy
  obtain ⟨n,hn,rfl⟩ := (full w y).mp hy
  apply (read n hn).trans
  constructor
  · rintro ⟨p,hp,pb,z,key,za⟩
    exact ⟨e p,(filter _).mpr ⟨p,hp,rfl⟩,(edge n p H).mp
      ⟨z,key,(test z).mpr ⟨za,n,hn,p,pb,key⟩⟩⟩
  rintro ⟨q,hq,hit⟩
  obtain ⟨p,hp,rfl⟩ := (filter q).mp hq
  have nh := (edge n p H).mpr hit
  have pb := local_edge loc nh
  obtain_dep ⟨z,key,zh⟩ := nh
  exact ⟨p,hp,pb,z,key,((test z).mp zh).1⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport

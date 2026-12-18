import TraceTransport

/-! Reconstructing the entire positive trace in the earlier structure. -/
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

variable {N : Structure.{u}} (C₀ : N.Models ZFC) (e : M.Domain → N.Domain)
  (inj : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C₀ inj full

/-- A positive trace is the image of a set in the earlier structure.
The real read by the local code is reconstructed there, even if the
input x was given first in N. -/
theorem seen_image {G' : N.Domain}
    (agree : ∀ p, M.mem p B → (N.mem (e p) G' ↔ M.mem p G)) (w C T i : M.Domain) :
    ∃ L, ∀ x, Seen_d N (e w) (e C) G' (e T) (e B) (e i) x ↔ N.mem x (e L) := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtainₛ L,mem := ⟪X ∈ P | seen_sat_l(w,C,G,T,B,i,X)⟫
  refine ⟨L,?_⟩
  intro x
  constructor
  · rintro ⟨H',hc,loc,read,p',hp,pb,tag⟩
    obtain ⟨H,hH,rfl⟩ := (full C H').mp hc
    obtain ⟨p,bp,rfl⟩ := (full B p').mp pb
    have useH := (local_image Z C₀ e inj full).mp loc
    obtainₛ Y,test := ⟪n ∈ w | ∃ q ∈ G, entry_sat_l(n,q,H)⟫
    have interior : Decode_d M w G H Y := ⟨fun n h => ((test n).mp h).1,
      fun n hn => (test n).trans (and_iff_right hn)⟩
    have out := (decode_image Z C₀ e inj full agree useH).mpr interior
    exact (full L x).mpr ⟨Y,(mem Y).mpr ⟨(power Y).mpr interior.1,H,hH,useH,
      interior,p,(agree p bp).mp hp,bp,(tag_image Z C₀ e inj full).mp tag⟩,
      decode_unique C₀ out read⟩
  intro hx
  obtain ⟨X,hX,rfl⟩ := (full L x).mp hx
  obtain_dep ⟨_,H,hH,loc,read,p,hp,pb,tag⟩ := (mem X).mp hX
  exact ⟨e H,(image_member_l e inj full).mpr hH,(local_image Z C₀ e inj full).mpr loc,
    (decode_image Z C₀ e inj full agree loc).mpr read,e p,(agree p pb).mpr hp,
    (image_member_l e inj full).mpr pb,(tag_image Z C₀ e inj full).mpr tag⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport

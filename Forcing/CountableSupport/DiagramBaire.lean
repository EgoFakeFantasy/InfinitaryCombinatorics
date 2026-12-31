import DiagramGraphs
import StemAgreement
import LocalDigits

/-! Read the Baire and slalom comparisons without any validity hypothesis. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
variable {K : Structure.{u}} (C : K.Models ZFC)
    (e : M.Domain → K.Domain) (inj : Function.Injective e)
    (full : ∀ a y, K.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C inj full

theoremₛ matches_iff :
    Stem.Matches_d K (e w) (e f) (e g) ↔ Stem.Matches_d M w f g := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  have mem {a b} : K.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  constructor
  · intro ok n hn
    obtain_dep ⟨t,ht,nt,z,hz,fz,gz⟩ := ok (e n) (mem.mpr hn)
    obtain ⟨i,hi,rfl⟩ := (full w t).mp ht
    obtain ⟨x,hx,rfl⟩ := (full w z).mp hz
    exact ⟨i,hi,mem.mp nt,x,hx,(edge _ _ _).mpr fz,(edge _ _ _).mpr gz⟩
  intro ok t ht
  obtain ⟨n,hn,rfl⟩ := (full w t).mp ht
  obtain_dep ⟨i,hi,ni,x,hx,fx,gx⟩ := ok n hn
  exact ⟨e i,mem.mpr hi,mem.mpr ni,e x,mem.mpr hx,(edge _ _ _).mp fx,(edge _ _ _).mp gx⟩

theoremₛ eventually_iff :
    Values.Eventually_d K (e w) (e f) (e g) ↔ Values.Eventually_d M w f g := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  have mem {a b} : K.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  constructor
  · rintro ⟨t,ht,ok⟩
    obtain ⟨n,hn,rfl⟩ := (full w t).mp ht
    refine ⟨n,hn,fun i hi ni x y ix iy => ?_⟩
    exact (ok (e i) (mem.mpr hi) (mem.mpr ni) _ _
      ((edge _ _ _).mp ix) ((edge _ _ _).mp iy)).imp (fun h => inj h) mem.mp
  rintro ⟨n,hn,ok⟩
  refine ⟨e n,mem.mpr hn,fun t ht nt a b ta tb => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (full w t).mp ht
  obtain_dep ⟨j,x,jx,ji,rfl⟩ := image_entry_pull_l kp C.1 e inj full ta
  obtain_dep ⟨k,y,ky,ki,rfl⟩ := image_entry_pull_l kp C.1 e inj full tb
  exact (ok i hi (mem.mp nt) x y (inj ji ▸ jx) (inj ki ▸ ky)).imp (congrArg e) mem.mpr

theoremₛ captures_iff : WidthCoding.Captures K (e w) (e f) (e s) ↔
    WidthCoding.Captures M w f s := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  have mem {a b} : K.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  constructor
  · rintro ⟨t,ht,ok⟩
    obtain ⟨n,hn,rfl⟩ := (full w t).mp ht
    exact ⟨n,hn,fun i hi h x hx ix => (edge _ _ _).mpr (ok (e i)
      (mem.mpr hi) (fun a => h (mem.mp a)) (e x) (mem.mpr hx) ((edge _ _ _).mp ix))⟩
  rintro ⟨n,hn,ok⟩
  refine ⟨e n,mem.mpr hn,fun t ht h z hz tz => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (full w t).mp ht
  obtain ⟨x,hx,rfl⟩ := (full w z).mp hz
  exact (edge _ _ _).mp (ok i hi (fun a => h (mem.mpr a)) x hx ((edge _ _ _).mpr tz))

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport

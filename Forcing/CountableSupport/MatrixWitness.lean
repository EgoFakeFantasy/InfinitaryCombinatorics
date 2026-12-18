import MatrixLCU

/-! Quantifying over all internal smaller infinite cardinals in the final extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
variable (box : Box pairs w b δ γ W X L F' G' D V P Q A T t)
include box
variable (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))

omit box gen chk in
/-- Any internal cardinal below the length is an old initial
ordinal. A ground bijection with a shorter ordinal would remain
a bijection by fullness, even without ccc. -/
theoremₛ initial (om : ord μ) (c : (large).IsCardinal (op) (e μ)) :
    M.IsCardinal pairs μ := by
  refine ⟨om,?_⟩
  rintro α lt ⟨s,h,onto⟩
  refine c.2 (e α) ((image_member_l e inj full).mpr lt) ⟨e s,image_injection_l e inj full h,?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := (full μ a).mp ha
  obtain_dep ⟨i,hi,ix⟩ := onto x hx
  exact ⟨e i,(image_member_l e inj full).mpr hi,(image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 i x s).mp ix⟩

theoremₛ witness (og : ord γ) (book : Free_d M w P Q E) :
    Witness_d (op) (e w) (e γ) := by
  have row := Box.row Z box
  have nat := image_omega_l (hEN := C₀.1) e inj full zf
    (internal_foundation_l row.order zf gen) box.omega
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l C₀)) Y (e w))
  obtain_dep ⟨f,fn,good⟩ := strong_matches Z box gen e chk full inj C₀ nat book
  have test := good w ⟨ZF.omega_cardinal_l pairs zf box.omega,
    ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  refine ⟨f,fn,lcu C₀ nat test,test,?_⟩
  intro a ha c sub
  obtain ⟨μ,hm,rfl⟩ := (full γ a).mp ha
  have below : M.MemberSubset w μ := fun _ h =>
    (image_member_l e inj full).mp (sub _ ((image_member_l e inj full).mpr h))
  exact good μ ⟨initial Z e full inj C₀ (og.mem hm) c,ZF.exists_inclusionInjection zf pairs below⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport

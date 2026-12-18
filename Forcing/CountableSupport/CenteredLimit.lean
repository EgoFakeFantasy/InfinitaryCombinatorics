import CenteredReading
import FiniteReading

/-! Counting null tests at uncountable limits with σ-centered proper prefixes. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
open Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D Ω

/-- At uncountable cofinality the terminal order need not be
σ-centered. Only the prefix at which the real is read is used. -/
theoremₛ predict_limit (hw : M.IsOmega w) (sys : Row_system_d pairs δ F K b)
    (supp : Row_system_supp_d pairs true w F) (pr : Proper_d pairs w D V D)
    (lim : BoundedLimit Z w γ) (ord : M.IsOrdinal γ)
    (hd : ent γ D F) (hv : ent γ V K)
    (pieces : ∀ α, M.mem α γ → ∀ B R, ent α B F → ent α R K → Sigma_d pairs w B R)
    (gen : Generic_d M D V D Ω)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (nat : (later).IsOmega (e w)) (blocks : Mad.Blocks.Space pairs w A)
    (names : M.IsSetInjectionFromTo pairs E A w)
    {x} (xw : (later).MemberSubset x (e w)) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ PrefixHit_d (later) (e w) (e E) (e g) x := by
  obtain_dep ⟨c,f,cf,_,fi,fn,read⟩ := read_with_cover Z hw (CantorMass.refl Z w)
    sys supp pr lim hd hv gen
  have reads : Reads Z w γ F K b D V Ω := ⟨c,f,cf,fi,fn,read⟩
  obtain_dep ⟨α,B,R,ha,hb,hr,j,map,_,y,_,_,rfl⟩ :=
    (Reads.union_of_prefixes Z reads sys ord hd hv gen x (e w) nat).mp xw
  have st := sys.stages α B R hb hr
  obtain_dep ⟨p,hp⟩ := map.generic.inhabited
  have gb := map.generic.upward p b hp st.base (st.top p (map.generic.proper p hp).1)
  obtain_dep ⟨i,ci,full,mono⟩ := check_map_l st.order zf map.generic gb
  have comm a : j (i a) = e a := by
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf st.base a
    exact qval_unique_l (map.names _ _ (ci a s cs)) (chk a s cs)
  have nw := image_omega_l (hEN := map.zfc.1) i mono full zf
    (internal_foundation_l st.order zf map.generic) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l map.zfc)) T (i w))
  obtain_dep ⟨g,fg,hit⟩ := predict Z hw st.order (pieces α ha B R hb hr) map.generic gb
    map.zfc i ci full mono nw blocks names y
  refine ⟨g,fg,?_⟩
  have lifted := image_hit map.zfc ez j map.injective map.full hit
  rw [comm w,comm E,comm g] at lifted
  exact lifted

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Covered_d / covered_m (w Y) in M using J :=
  ⟪∀ P k, Formula.satisfies_isPowerSet_iff(P,w) → Formula.satisfies_isOrdinal_iff(k) →
    Formula.satisfies_cardinalLessOrEqual_iff(Y,k) →
    ∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧ CantorMass.cover_sat_l(w,P,A)⟫

theoremₛ covered {N : Structure.{u}} (C₀ : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (nat : N.IsOmega (e w)) (old : M.IsFunctionSpace pairs Y w w)
    (names : M.IsSetInjectionFromTo pairs E B w)
    (pred : ∀ x, N.MemberSubset x (e w) →
      ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ PrefixHit_d N (e w) (e E) (e g) x) :
    Covered_d (pairing C₀) (e w) (e Y) := by
  intro P k power ord size
  apply null_cover C₀ nat power (image_injection_l e inj all names) _ ord size
  · intro x hx
    obtain_dep ⟨g,fg,hit⟩ := pred x ((power x).mp hx)
    exact ⟨e g,(image_member_l e inj all).mpr ((old g).mpr fg),hit⟩
  intro t ht
  obtain ⟨g,hg,rfl⟩ := (all Y t).mp ht
  exact image_function_l e inj all ((old g).mp hg)

end Centered
end InfinitaryCombinatorics.CountableSupport

import RestrictedRandomOffer
import RestrictedRandomPoint

/-! Read the actual restricted random real in the one-step extension and in later extensions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
open Matrix Submatrix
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Prediction
open DiagramCodes InternalRelation
open CantorMass
/-- The filter can be read after further forcing. Only the earlier
codes have to lie in the prefix, with no bound on the later reals. -/
theoremₛ generic {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (e₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ t, M.mem t a ∧ e₀ t = y)
    (hw : M.IsOmega w) (alpha : RandomCode.Alphabet_d pairs w E)
    (tag : key a E μ S) (result : Small.Solution_d pairs request w θ P o A a Q)
    {G₀ : K₀.Domain} (sub : K₀.MemberSubset G₀ (e₀ P))
    (gen : Generic_d M P Q P (fun p => K₀.mem (e₀ p) G₀)) :
    ∃ x, K₀.MemberSubset x (e₀ w) ∧
      ∀ i g, ent i g S → ∀ J, ¬ RandomCode.Recurs_d (pairing C₀) (e₀ w) (e₀ E) J (e₀ g) x := by
  obtain_dep ⟨I,V,T,f,⟨pre,_,_,_,u,key',test⟩,pr,_⟩ := result
  obtain_dep ⟨_,_,_,R,_,_,_,tag',key'',ran,_,spec⟩ := (offer_iff Z).mp test
  obtain ⟨rfl,rfl,rfl⟩ := triple_unique tag tag'
  obtain ⟨rfl,rfl,rfl⟩ := triple_unique key' key''
  obtain_dep ⟨U,ui,gu,_⟩ := Small.image_generic Z pr C₀ e₀ inj full pre sub gen
  obtain_dep ⟨x,xw,read⟩ := point Z C₀ e₀ inj full hw spec ui gu
  exact ⟨x,xw,fun i g ig => escapes Z C₀ e₀ inj full hw spec gu read alpha
    ((ran g).mpr ⟨i,ig⟩)⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Avoidance_d / avoidance_m (w E S) in M using I₀ :=
  ⟪∃ x, x ⊆ w ∧ ∀ i g, entry_sat_l(i,g,S) → ∀ J, ¬ RandomCode.recurs_sat_l(w,E,J,g,x)⟫

theoremₛ adds (hw : M.IsOmega w) (alpha : RandomCode.Alphabet_d pairs w E)
    (tag : key a E μ S) (result : Small.Solution_d pairs request w θ P o A a Q)
    (pre : order P Q P) (gen : Generic_d M P Q P Ω) (gb : Ω o)
    (e₀ : M.Domain → (extension_l M zf P Q P Ω).Domain)
    (chk : ∀ v t, Check_d M o v t → Qval_d M P Q P Ω t (e₀ v)) (inj : Function.Injective e₀)
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ t, M.mem t a ∧ e₀ t = y)
    (ez : (extension_l M zf P Q P Ω).Models ZFC) :
    Avoidance_d (pairing ez) (e₀ w) (e₀ E) (e₀ S) := by
  obtain_dep ⟨G₀,sub,filter⟩ := Eventual.filter_set Z pre gen gb e₀ chk inj full
  obtain_dep ⟨x,xw,ok⟩ := generic Z ez e₀ inj full hw alpha tag result sub filter
  refine ⟨x,xw,fun i g ig => ?_⟩
  obtain_dep ⟨j,y,jy,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e₀ inj full ig
  exact ok j y jy

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport

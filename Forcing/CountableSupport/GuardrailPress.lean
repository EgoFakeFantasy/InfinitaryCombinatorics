import GuardrailLetters
import GuardrailMarks

/-! Make a finite family of comparisons simultaneous at the prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
section
variable (M : Structure.{u})

set_predicate Accepts_d / accepts_m (D V b W P S k x y r) in M :=
  ⟪∀ z ∈ P, Bounding.mark_sat_l(S,y,k,z) → Press_d(D,V,b,W,r,x,z)⟫

set_predicate Single_d / single_m (w X P S) in M :=
  ⟪∀ y ∈ X, ∀ k ∈ w, ∀ p ∈ P, ∀ q ∈ P, Bounding.mark_sat_l(S,y,k,p) →
    Bounding.mark_sat_l(S,y,k,q) → Formula.satisfies_extensionalEq_iff_eq(p,q)⟫
end

variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e₀ a))
    (inj : Function.Injective e₀)
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    {G₀ Q₀ : (large).Domain} (read : ∀ x, x ∈ G₀ ↔ ∃ p, Ω p ∧ e₀ p = x)
    (vq : Qval_d M D V D Ω W Q₀)
    (ez : (large).Models ZFC) (nat : (large).IsOmega (e₀ w))
include O gen chk inj full read vq ez nat

/-- Read all the comparisons below one prefix condition. Single
valuedness is required only at the selected index of each request. -/
theoremₛ press_all (hb : M.mem b D) (nw : Name_d M D W)
    (single : Single_d M w X P S) (ax : M.MemberSubset A X) (fa : fin w A)
    (hk : M.mem k w) (test : ∀ y, M.mem y A → ∀ z, M.mem z P →
      Bounding.Mark_d M S y k z → Entry_d (large) (e₀ x) (e₀ z) Q₀) :
    ∃ r, Ω r ∧ ∀ y, M.mem y A → Accepts_d M D V b W P S k x y r := by
  obtainₛ Y,un := ⟪A ∪ D⟫
  obtainₛ F,_rel,law := ⟪y, p ∈ Y | Accepts_d(D,V,b,W,P,S,k,x,y,p)⟫ using pairs
  have down : Persistent_d M D V F := by
    intro p hp q hq qp a ap
    obtain ⟨ay,_,ok⟩ := (law _ _).mp ap
    exact (law _ _).mpr ⟨ay,(un q).mpr (Or.inr hq),
      fun z hz mark => press_down Z O hb nw hp hq qp (ok z hz mark)⟩
  obtain_dep ⟨r,gr,all⟩ := in_limits Z ez e₀ inj full O gen read nat fa down (by
    intro y hy
    have pick : ∃ p, Ω p ∧ Accepts_d M D V b W P S k x y p := by
      by_cases h : ∃ z, M.mem z P ∧ Bounding.Mark_d M S y k z
      · obtain_dep ⟨z,hz,mark⟩ := h
        obtain_dep ⟨p,gp,hit⟩ := (press_iff Z O hb gen e₀ chk vq).mp (test y hy z hz mark)
        exact ⟨p,gp,fun a ha a' => single y (ax y hy) k hk z hz a ha mark a' ▸ hit⟩
      obtain_dep ⟨p,gp⟩ := gen.inhabited
      exact ⟨p,gp,fun z hz mark => (h ⟨z,hz,mark⟩).elim⟩
    obtain_dep ⟨p,gp,ok⟩ := pick
    exact ⟨p,gp,(law y p).mpr ⟨(un y).mpr (Or.inl hy),
      (un p).mpr (Or.inr (gen.proper p gp).1),ok⟩⟩)
  exact ⟨r,gr,fun y hy => ((law y r).mp (all y hy)).2.2⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport

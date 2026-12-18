import PredictionChoice

/-! Legal responses are old sets, though the sequence of responses may be new. The fallback cannot occur on a valid input in the generic. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
open Escape
local_alias "says" => Escape.Says_d M
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (j₀ : M.Domain → K₀.Domain)
    (one : Function.Injective j₀)
    (all : ∀ a y, K₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)

include Z C₀ one all in
theoremₛ mark_value {y₀ : K₀.Domain} (m : Bounding.Mark_d K₀ (j₀ A) (j₀ d) (j₀ n) y₀) :
    ∃ y, mark A d n y ∧ j₀ y = y₀ := by
  obtain_dep ⟨v,tag,vy⟩ := m
  obtain_dep ⟨_,y,_,_,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ one all vy
  exact ⟨y,(image_mark Z C₀ j₀ one all).mp ⟨v,tag,vy⟩,rfl⟩

include Z C₀ one all in
theoremₛ alphabet_image (legal : Alphabet_d M w A) : Alphabet_d K₀ (j₀ w) (j₀ A) := by
  intro d' hd' n' hn'
  obtain ⟨d,hd,rfl⟩ := (all _ _).mp hd'
  obtain ⟨n,hn,rfl⟩ := (all _ _).mp hn'
  obtain_dep ⟨y,my⟩ := (legal d hd n hn).1
  refine ⟨⟨j₀ y,(image_mark Z C₀ j₀ one all).mpr my⟩,?_⟩
  intro y' m
  obtain_dep ⟨u,mu,rfl⟩ := mark_value Z C₀ j₀ one all m
  obtain_dep ⟨x,hx,out⟩ := (legal d hd n hn).2 u mu
  exact ⟨j₀ x,(image_member_l j₀ one all).mpr hx,fun h => out ((image_member_l j₀ one all).mp h)⟩

variable (row : Row_stage_d M α D V b)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    (inj : Function.Injective e₀)
include row gen ez chk full inj

omit ez inj in
theoremₛ decision {g₀ : (large).Domain} (v : Qval_d M D V D Ω s g₀) :
    Entry_d (large) (e₀ n) (e₀ y) g₀ ↔ ∃ p, Ω p ∧ Decides_d M D V b s n y p := by
  constructor
  · rintro ⟨a,key,ha⟩
    obtain_dep ⟨z,tag⟩ := pairs.total n y
    have eq := kpair_unique_l (large) (preserves_zfc_l row.order Z gen).1 key
      (image_kpair_l e₀ full tag)
    subst a
    obtain_dep ⟨p,gp,yes⟩ := (Submatrix.checked_mem Z row.order gen e₀ chk row.base v z).mp ha
    exact ⟨p,gp,z,tag,yes⟩
  rintro ⟨p,gp,z,tag,yes⟩
  exact ⟨e₀ z,image_kpair_l e₀ full tag,
    (Submatrix.checked_mem Z row.order gen e₀ chk row.base v z).mpr ⟨p,gp,yes⟩⟩

theoremₛ guess_value {g₀ : (large).Domain} (v : Qval_d M D V D Ω s g₀)
    (has : ∃ u, Bounding.Mark_d (large) (e₀ A) (e₀ d) (e₀ n) u ∧ Entry_d (large) (e₀ n) u g₀)
    (gp : Ω p) (guess : Guess_d M D V b A d s n y p) :
    Entry_d (large) (e₀ n) (e₀ y) g₀ := by
  rcases guess.2 with yes | no
  · exact (decision Z row gen e₀ chk full v).mpr ⟨p,gp,yes⟩
  obtain_dep ⟨u,h,nu⟩ := has
  obtain_dep ⟨z,mz,rfl⟩ := mark_value Z ez e₀ inj full h
  obtain_dep ⟨q,gq,a,tag,hit⟩ := (decision Z row gen e₀ chk full v).mp nu
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  have hr := gen.proper r gr
  exact (no ⟨r,hr.1,rp,z,mz,a,tag,named_mem_lower_l row.order q r
    (gen.proper q gq).1 ⟨hr.1,hr.2,rq⟩ hit⟩).elim

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport

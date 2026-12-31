import SmallPullback

/-! The coding itself is absolute for full embeddings. The ccc needs a separate argument, for example a checked linked cover. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Small
open Eventual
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
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (e : M.Domain → K₀.Domain)
    (inj : Function.Injective e)
    (full : ∀ a y, K₀.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C₀ inj full


theoremₛ image_code (h : Coded_d pairs P Q o A X V t f) :
    Coded_d (pairing C₀) (e P) (e Q) (e o) (e A) (e X) (e V) (e t) (e f) := by
  have mem {a b} : K₀.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have ab := image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1
  obtain ⟨⟨fn,onto,ot,agree⟩,below⟩ := h
  refine ⟨⟨image_function_l e inj full fn,?_,(ab _ _ _).mp ot,?_⟩,?_⟩
  · intro x hx
    obtain_dep ⟨a,ha,rfl⟩ := (full X x).mp hx
    obtain_dep ⟨p,hp,pa⟩ := onto a ha
    exact ⟨e p,mem.mpr hp,(ab _ _ _).mp pa⟩
  · intro p q y x z py qy px qz
    obtain_dep ⟨r,a,ra,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 e inj full py
    obtain_dep ⟨s,d,sd,rfl,h₁⟩ := image_entry_pull_l kp C₀.1 e inj full qy
    obtain_dep ⟨u,i,ui,h₂,rfl⟩ := image_entry_pull_l kp C₀.1 e inj full px
    obtain_dep ⟨v,j,vj,h₃,rfl⟩ := image_entry_pull_l kp C₀.1 e inj full qz
    have e₁ := inj h₁
    have e₂ := inj h₂
    have e₃ := inj h₃
    subst d u v
    exact congrArg e (agree r s a i j ra sd ui vj)
  intro p q
  constructor
  · intro pq
    obtain_dep ⟨r,s,rs,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 e inj full pq
    obtain_dep ⟨hr,hs,x,y,rx,sy,xy⟩ := (below r s).mp rs
    exact ⟨mem.mpr hr,mem.mpr hs,e x,e y,(ab _ _ _).mp rx,
      (ab _ _ _).mp sy,(ab _ _ _).mp xy⟩
  rintro ⟨hp,hq,x,y,px,qy,xy⟩
  obtain_dep ⟨r,u,ru,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 e inj full px
  obtain_dep ⟨s,v,sv,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 e inj full qy
  exact (ab _ _ _).mp ((below r s).mpr
    ⟨mem.mp hp,mem.mp hq,u,v,ru,sv,(ab _ _ _).mpr xy⟩)

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport

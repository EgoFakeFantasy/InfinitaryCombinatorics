import RestrictedTrim

/-! Meet simultaneous demands for digits and promises by trimming the dense witnesses of the full forcing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Restricted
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
open CantorMass Stem Localization
variable {φ χ₀ : BinarySchema 1}
variable (gen : Generic_d M B V B Ω) (part : Slice_d M R D T B V)
include gen part

theoremₛ directed (hp : Ω p) (hq : Ω q) :
    ∃ r, Ω r ∧ ent r p T ∧ ent r q T := by
  obtain_dep ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
  exact ⟨r,hr,((part.2 r p).mp rp).2.2,((part.2 r q).mp rq).2.2⟩

theoremₛ admissible (pos : Stem.Order_d φ χ₀ pairs w D T t)
    (hp : Ω p) (ps : KPair_d M p s F) : Admits (M := M) φ w s F := by
  obtain_dep ⟨_,_,mem,_⟩ := pos
  obtain_dep ⟨_,_,_,ps',h⟩ := (mem p).mp ((part.1 p).mp (gen.proper p hp).1).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
  exact h

theoremₛ demand (down : Hereditary M φ w) (pos : Stem.Order_d φ χ₀ pairs w D T t)
    (hr : M.mem f R)
    (dense : ∀ p, M.mem p D → ∃ q, M.mem q D ∧ ent q p T ∧ Localization.Demand_d M i f q) :
    ∃ q, Ω q ∧ Localization.Demand_d M i f q := by
  let ρ := ((Definable.nilEnv i).push i).push f
  let test : UnarySchema 2 := { code := closedₛ Localization.demand_m (.bound 2) (.bound 1) .newest }
  have read q : test.denote ρ q ↔ Localization.Demand_d M i f q :=
    readₛ Localization.demand_sat_l M Z.1 (ρ.push q) (.bound 2) (.bound 1) .newest
  suffices ∃ q, Ω q ∧ test.denote ρ q by
    obtain_dep ⟨q,hq,h⟩ := this
    exact ⟨q,hq,(read q).mp h⟩
  apply Mathias.meet Z gen test ρ
  intro p hp
  obtain_dep ⟨r,hd,rp,s,F,a,rs,hf,ia⟩ := dense p ((part.1 p).mp hp).1
  obtain_dep ⟨q,H,hq,qs,keep,below⟩ := trim Z down pos part hd rs
  exact ⟨q,hq,below p hp rp,(read q).mpr ⟨s,H,a,qs,keep f hf hr,ia⟩⟩

theoremₛ natural_hit (hw : M.IsOmega w) (pos : Stem.Order_d natStemTest domTest pairs w D T t)
    (hi : M.mem i w) (hr : M.mem f R) (ff : func f w w) : ∃ q, Ω q ∧ Localization.Demand_d M i f q :=
  demand Z gen part (natural Z w) pos hr (natural_dense Z hw pos (dom_high Z hw) hi ff)

theoremₛ slot_hit (hw : M.IsOmega w) (pos : Stem.Order_d locStemTest catchTest pairs w D T t)
    (hi : M.mem i w) (hr : M.mem f R) (ff : func f w w) : ∃ q, Ω q ∧ Localization.Demand_d M i f q :=
  demand Z gen part (slaloms Z w) pos hr (Localization.dense Z hw pos hi ff)

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport

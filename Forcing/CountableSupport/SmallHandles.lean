import SmallChain

/-! Conditions of the same colour have identical projections. Every already selected response of that colour works, uniformly for all banks. -/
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
variable (pr : Coded_d pairs P Q o A X V t f)
include pr

theoremₛ replace_right (hp : M.mem p P) (py : ent q y A) (ry : ent r y A)
    (hq : M.mem q P) (hr : M.mem r P) (pq : ent p q Q) : ent p r Q := by
  obtain_dep ⟨x,_,px⟩ := pr.1.1.2.2 p hp
  obtain_dep ⟨z,_,qz⟩ := pr.1.1.2.2 q hq
  obtain_dep ⟨a,_,ra⟩ := pr.1.1.2.2 r hr
  have eq := pr.1.2.2.2 q r y z a py ry qz ra
  subst a
  exact (edge Z pr px ra).mp ((edge Z pr px qz).mpr pq)

theoremₛ handles (pre : Preord_d M X V) (filters : Available_d pairs w H F) (Y W : M.Domain) :
    Handles_d pairs w P Q Y A H W F := by
  have refl := (preorder Z pr pre).1
  constructor
  · intro y _ x hx L sub _ all
    by_cases ne : ∃ q, M.mem q L
    · obtain_dep ⟨q,hq⟩ := ne
      obtain_dep ⟨qy,p,hp,px,pq⟩ := all q hq
      exact ⟨p,hp,px,fun r hr => replace_right Z pr hp qy (all r hr).1
        (sub q hq) (sub r hr) pq⟩
    exact ⟨x,hx,refl x hx,fun r hr => (ne ⟨r,hr⟩).elim⟩
  intro h hh U hu y _ g _ mono z hz zy _ x hx xz
  have top' := (filters.2 h hh U hu).1.1.2.1
  exact ⟨w,top',fun k _ r hr kr =>
    ⟨x,hx,refl x hx,replace_right Z pr hx zy (mono k r kr) hz hr xz⟩⟩

omit pr in
theoremₛ realize (hw : M.IsOmega w) (kit : Kit_d pairs w γ μ θ P o Y A H W)
    (filters : Available_d pairs w H F) (size : card X θ)
    (pre : Preord_d M X V) (top' : Top_d (M := M) X V t) (cc : Ccc_d M pairs w X V X) :
    ∃ Q, Preord_d M P Q ∧ Top_d (M := M) P Q o ∧ Ccc_d M pairs w P Q P ∧
      Handles_d pairs w P Q Y A H W F ∧
      (∃ f, Coded_d pairs P Q o A X V t f) ∧ ∃ E, Dense_set_d M P Q P E ∧ card E X := by
  obtain_dep ⟨f,proj⟩ := projection Z hw kit size top'.1
  obtain_dep ⟨Q,pull⟩ := code Z P V f
  have h : Coded_d pairs P Q o A X V t f := ⟨proj,pull⟩
  exact ⟨Q,preorder Z h pre,terminal Z h top',ccc Z h pre cc,
    handles Z h pre filters Y W,⟨f,h⟩,dense Z h pre⟩

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport

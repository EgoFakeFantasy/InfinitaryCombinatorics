import GuardrailFollow

/-! Use condition-indexed support data at repeated indices. -/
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
variable (M : Structure.{u}) in
set_predicate Source_d / source_m (I Q f v y) in M :=
  ⟪∃ i p, ∃ x ∈ I, kpair_sat_l(v,i,x) ∧ entry_sat_l(i,p,f) ∧ Allows_d(Q,p,x,y)⟫

/-- Pull back both the supports and the permitted colors along
an arbitrary indexed sequence of conditions. -/
theoremₛ indexed (fn : func f A E) (rows : FiniteRows_d pairs w E T)
    (colors : Colored_d M I X E T Q) :
    ∃ S P, FiniteRows_d pairs w A S ∧ Colored_d M I X A S P ∧
      ∀ i p, ent i p f →
        (∀ x, ent i x S ↔ ent p x T) ∧ ∀ x, ent p x T → ∀ y,
          (Allows_d M P i x y → Allows_d M Q p x y) ∧
          (M.mem y X → Allows_d M Q p x y → Allows_d M P i x y) := by
  obtainₛ K,rect := ⟪A × I⟫ using pairs
  obtainₛ U,un := ⟪A ∪ I⟫
  obtainₛ W,more := ⟪K ∪ X⟫
  obtainₛ S,_rel,sup := ⟪i, x ∈ U | i ∈ A ∧ x ∈ I ∧
    ∃ p, entry_sat_l(i,p,f) ∧ entry_sat_l(p,x,T)⟫ using pairs
  obtainₛ P,_rel',paint := ⟪v, y ∈ W | Source_d(I,Q,f,v,y)⟫ using pairs
  have edge i p (ip : ent i p f) x : ent i x S ↔ ent p x T := by
    constructor
    · intro h
      obtain_dep ⟨_,_,_,_,q,iq,qx⟩ := (sup i x).mp h
      exact fn.1.2 i q p iq ip ▸ qx
    intro hit
    have ia := fn.input_mem_of_pairMember ip
    have xi := (colors p (fn.output_mem_of_pairMember ip) x hit).1
    exact (sup i x).mpr ⟨(un i).mpr (.inl ia),(un x).mpr (.inr xi),ia,xi,p,ip,hit⟩
  refine ⟨S,P,?_,?_,fun i p ip => ⟨edge i p ip,?_⟩⟩
  · intro i hi
    obtain_dep ⟨p,hp,ip⟩ := fn.2.2 i hi
    obtain_dep ⟨L,finL,hit⟩ := rows p hp
    exact ⟨L,finL,fun x => (hit x).trans (edge i p ip x).symm⟩
  · intro i hi x ix
    obtain_dep ⟨p,hp,ip⟩ := fn.2.2 i hi
    obtain_dep ⟨xi,y,hy,ok⟩ := colors p hp x ((edge i p ip x).mp ix)
    obtain_dep ⟨v,key⟩ := (pairs).total i x
    have hv := (rect v).mpr ⟨i,hi,x,xi,key⟩
    exact ⟨xi,y,hy,v,key,(paint v y).mpr
      ⟨(more v).mpr (.inl hv),(more y).mpr (.inr hy),i,p,x,xi,key,ip,ok⟩⟩
  intro x px y
  constructor
  · rintro ⟨v,key,vy⟩
    obtain_dep ⟨_,_,j,q,z,_,tag,jq,ok⟩ := (paint v y).mp vy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact fn.1.2 i q p jq ip ▸ ok
  intro hy ok
  have ia := fn.input_mem_of_pairMember ip
  have xi := (colors p (fn.output_mem_of_pairMember ip) x px).1
  obtain_dep ⟨v,key⟩ := (pairs).total i x
  have hv := (rect v).mpr ⟨i,ia,x,xi,key⟩
  exact ⟨v,key,(paint v y).mpr ⟨(more v).mpr (.inl hv),(more y).mpr (.inr hy),i,p,x,xi,key,ip,ok⟩⟩

theoremₛ pull (fn : func f A E) (rows : FiniteRows_d pairs w E T)
    (colors : Colored_d M I X E T Q) :
    ∃ S P, FiniteRows_d pairs w A S ∧ Colored_d M I X A S P ∧
      ∀ i p, ent i p f →
        (∀ x, ent i x S ↔ ent p x T) ∧ ∀ h, Fits_d M S P i h → Fits_d M T Q p h := by
  obtain_dep ⟨S,P,fin',col,read⟩ := indexed Z fn rows colors
  refine ⟨S,P,fin',col,fun i p ip => ⟨(read i p ip).1,?_⟩⟩
  intro h fits x px
  obtain_dep ⟨y,xy,allowed⟩ := fits x (((read i p ip).1 x).mpr px)
  exact ⟨y,xy,((read i p ip).2 x px y).1 allowed⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport

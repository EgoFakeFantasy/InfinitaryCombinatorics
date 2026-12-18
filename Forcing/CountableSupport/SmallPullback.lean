import SmallLabels
import MatrixRecode

/-! Pull back the order along a many-to-one map. Compatibility and the designated top are preserved exactly. -/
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
section
variable (M : Structure.{u})
set_predicate Via_d / via_m (V f p q) in M :=
  ⟪∃ x y, entry_sat_l(p,x,f) ∧ entry_sat_l(q,y,f) ∧ entry_sat_l(x,y,V)⟫

set_predicate Pullback_d / pullback_m (P Q V f) in M :=
  ⟪∀ p q, entry_sat_l(p,q,Q) ↔ p ∈ P ∧ q ∈ P ∧ Via_d(V,f,p,q)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Coded_d / coded_m (P Q o A X V t f) in M using I₀ :=
  ⟪Projection_d(P,o,A,X,t,f) ∧ Pullback_d(P,Q,V,f)⟫

include Z in
theoremₛ code (P V f : M.Domain) : ∃ Q, Pullback_d M P Q V f := by
  obtainₛ Q,_r,edge := ⟪p, q ∈ P | Via_d(V,f,p,q)⟫ using pairs
  exact ⟨Q,edge⟩

variable (pr : Coded_d pairs P Q o A X V t f)
include pr

theoremₛ edge (px : ent p x f) (qy : ent q y f) : ent x y V ↔ ent p q Q := by
  have fn := pr.1.1
  refine ⟨fun xy => (pr.2 p q).mpr
    ⟨fn.input_mem_of_pairMember px,fn.input_mem_of_pairMember qy,x,y,px,qy,xy⟩,?_⟩
  intro pq
  obtain_dep ⟨_,_,a,b,pa,qb,ab⟩ := (pr.2 p q).mp pq
  have e := fn.1.2 p a x pa px
  have d := fn.1.2 q b y qb qy
  subst a b
  exact ab

theoremₛ compatible (px : ent p x f) (qy : ent q y f) :
    cmp X V X x y ↔ cmp P Q P p q :=
  surjective_cmp Z pr.1.1 pr.1.2.1 (fun _ _ _ _ => edge Z pr) px qy

theoremₛ preorder (pre : Preord_d M X V) : Preord_d M P Q := by
  have fn := pr.1.1
  constructor
  · intro p hp
    obtain_dep ⟨x,hx,px⟩ := fn.2.2 p hp
    exact (edge Z pr px px).mp (pre.1 x hx)
  intro p q r hp hq hr pq qr
  obtain_dep ⟨x,hx,px⟩ := fn.2.2 p hp
  obtain_dep ⟨y,hy,qy⟩ := fn.2.2 q hq
  obtain_dep ⟨z,hz,rz⟩ := fn.2.2 r hr
  exact (edge Z pr px rz).mp (pre.2 x y z hx hy hz
    ((edge Z pr px qy).mpr pq) ((edge Z pr qy rz).mpr qr))

theoremₛ terminal (top' : Top_d (M := M) X V t) : Top_d (M := M) P Q o := by
  have ot := pr.1.2.2.1
  refine ⟨pr.1.1.input_mem_of_pairMember ot,?_⟩
  intro p hp
  obtain_dep ⟨x,hx,px⟩ := pr.1.1.2.2 p hp
  exact (edge Z pr px ot).mp (top'.2 x hx)

theoremₛ ordered (pre : Preord_d M X V) : order P Q P := by
  have h := preorder Z pr pre
  exact {refl := h.1, trans := h.2, zero :=
    fun p _ e => (KP.mem_irrefl_d kp P ((pr.2 p P).mp e).2.1).elim}

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport

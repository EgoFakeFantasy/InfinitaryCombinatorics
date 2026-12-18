import RandomEscape

/-! A dense avoidance criterion for preserving all sets of positive outer measure. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomPreservation
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf A T A Ω

theorem misses_of_cone (dec : Decisions_d M w A T H) (gen : Generic_d M A T A Ω)
    (gq : Ω q) (cone : ∀ r, M.mem r A → ent r q T → Miss_d pairs w E J x k j H r) :
    ∀ r, Ω r → Miss_d pairs w E J x k j H r := by
  intro r gr i hi ik ij v mark
  obtain_dep ⟨s,gs,sr,sq⟩ := gen.directed r q gr gq
  have hs := (gen.proper s gs).1
  exact cone s hs sq i hi ik ij v (dec.2.2.1 r (gen.proper r gr).1 s hs sr i v mark)

theoremₛ generic_escape (dense : Avoids pairs w A T E J X)
    (gen : Generic_d M A T A Ω) (dec : Decisions_d M w A T H) :
    ∃ x, M.mem x X ∧ Misses pairs w E J x H Ω := by
  obtainₛ Y,cut := ⟪q ∈ A | escapes_sat_l(w,A,T,E,J,X,H,q)⟫ using pairs
  obtain_dep ⟨b,gb⟩ := gen.inhabited
  obtain_dep ⟨q,gq,hq⟩ := gen.meets b gb Y (by
    intro p hp
    obtain_dep ⟨q,qp,esc⟩ := dense H dec p hp.1
    exact ⟨q,qp,(cut q).mpr ⟨qp.1,esc⟩⟩)
  obtain_dep ⟨_,x,hx,j,hj,k,hk,safe⟩ := (cut q).mp hq
  exact ⟨x,hx,j,hj,k,hk,misses_of_cone Z dec gen gq safe⟩

/-- Every test of the extension is read from the ground stock,
including a test chosen in response to the entire checked set. -/
theoremₛ positive_of_avoidance (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) (pos : Positive_d pairs w X)
    (dense : Avoids pairs w A T E J X) (O : Cond_order_d M A T A)
    (gen : Generic_d M A T A Ω) (gb : Ω b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M A T A Ω s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ u, M.mem u a ∧ e u = y) (inj : Function.Injective e) :
    Positive_d (pairing ez) (e w) (e X) := by
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l O zf gen) hw
    (fun B => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) B (e w))
  obtain_dep ⟨P,py,sub,_⟩ := pos
  obtain_dep ⟨Q,pq⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e w)
  refine ⟨Q,pq,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (all X y).mp hy
    exact (pq _).mpr ((subset_iff e inj all).mpr ((py x).mp (sub x hx)))
  intro small
  obtain_dep ⟨f,fn,hit⟩ := code_null ez nat pq (image_alphabet Z ez e inj all hw nat alpha)
    (image_partition Z ez e inj all part) small
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := A) (R := T) (z := A) (U := Ω) f
  obtain_dep ⟨H,dec,sound⟩ := name_decisions Z hw O b t
  obtain_dep ⟨x,hx,esc⟩ := generic_escape Z dense gen dec
  exact (misses_iff Z ez e inj all hw nat alpha dec gen gb fn
    (sound Ω gen gb ez e chk all inj f val fn)).mp esc (hit _ ((all X _).mpr ⟨x,hx,rfl⟩))

theoremₛ preserves (hw : M.IsOmega w) (step : Single_d pairs w A T)
    (pos : Positive_d pairs w X) (O : Cond_order_d M A T A)
    (gen : Generic_d M A T A Ω) (gb : Ω b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M A T A Ω s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ u, M.mem u a ∧ e u = y) (inj : Function.Injective e) :
    Positive_d (pairing ez) (e w) (e X) := by
  obtain_dep ⟨E,alpha⟩ := alphabet Z hw
  obtain_dep ⟨J,part⟩ := partition Z hw
  exact positive_of_avoidance Z hw alpha part pos (avoids_of_single Z hw step alpha part pos)
    O gen gb ez e chk all inj

end RandomPreservation
end InfinitaryCombinatorics.CountableSupport

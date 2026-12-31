import RandomApproximations
import BoundQuotient

/-! Reading finite approximations over an arbitrary smaller row. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω

/-- All dense requests and finite realization claims are checked in
the quotient over the particular prefix filter. -/
theoremₛ live_batch (hw : M.IsOmega w) (hi : M.mem i w) (hl : M.mem l w)
    (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (dec : Decisions_d M w D V H)
    (denseY : Dense_set_d M D V D Y) (gen : Generic_d M B R B Ω)
    (hp : Active M B D V Ω p)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M B R B Ω t (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ y, y ∈ G ↔ ∃ x, Ω x ∧ e x = y) :
    ∃ g F, Batch_d (pairing ez) (e w) (e B) (e D) (e V) (e H)
      (e p) (e l) (e i) (e Y) G g F := by
  obtain_dep ⟨A,carrier,tab⟩ := Bounding.quotient_table Z row O link gen e chk all inj (dec.table O)
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l row.order zf gen) hw
    (fun X => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) X (e w))
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  apply make_batch ez nat (mem.mpr hi) (mem.mpr hl) _ tab _ _ ((carrier _).mpr ⟨p,hp,rfl⟩)
  · intro u
    constructor
    · intro hu
      obtain ⟨q,hq,rfl⟩ := (carrier u).mp hu
      exact (accepted_iff Z ez.1 e all inj filter D V q).mpr hq
    rintro ⟨ud,ok⟩
    obtain ⟨q,hq,rfl⟩ := (all D u).mp ud
    exact (carrier _).mpr ⟨q,(accepted_iff Z ez.1 e all inj filter D V q).mp
      ⟨mem.mpr hq,ok⟩,rfl⟩
  · intro u hu j x y hx hy
    obtain ⟨q,hq,rfl⟩ := (carrier u).mp hu
    obtain_dep ⟨a,r,h,rfl,rfl⟩ := Bounding.mark_pull Z ez e inj all hx
    obtain_dep ⟨c,s,t,eq,rfl⟩ := Bounding.mark_pull Z ez e inj all hy
    have same := inj eq
    subst c
    exact congrArg e (dec.2.2.2 q hq.1 a r s h t)
  intro u hu
  obtain ⟨q,hq,rfl⟩ := (carrier u).mp hu
  obtain_dep ⟨r,hr,rq,ry⟩ := RowQuotient.dense Z row O link gen denseY hq
  exact ⟨e r,(carrier _).mpr ⟨r,hr,rfl⟩,(edge r q V).mp rq,mem.mpr ry⟩

include Z in
theoremₛ code9 (w B D V H p l i Y : M.Domain) : ∃ a, Context_d M a w B D V H p l i Y := by
  have triple (a b c : M.Domain) : ∃ t, Triple_d M t a b c := by
    obtain_dep ⟨u,bc⟩ := pairs.total b c
    obtain_dep ⟨t,au⟩ := pairs.total a u
    exact ⟨t,u,bc,au⟩
  obtain_dep ⟨x,hx⟩ := triple w B D
  obtain_dep ⟨y,hy⟩ := triple V H p
  obtain_dep ⟨z,hz⟩ := triple l i Y
  obtain_dep ⟨a,ha⟩ := triple x y z
  exact ⟨a,x,y,z,ha,hx,hy,hz⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport

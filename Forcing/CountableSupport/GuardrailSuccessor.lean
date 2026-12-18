import GuardrailFair

/-! Successor step of the guardrail induction for an actual YesMetaZFC row. -/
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
variable (ext : Extension pairs i j b t P D V B R W)
    (good : Good_d pairs w i b t P D V X K J W)
include ext good

/-- A trial realized in the prefix can always be continued if
there is no specified last component to preserve. -/
theoremₛ Extension.slide (ax : M.MemberSubset A X) (fa : fin w A) (hk : M.mem k w)
    (hp : M.mem p D) (old : Realized_d M i b t P D V J A k p) :
    ∃ q, M.mem q B ∧ ent q p R ∧ Realized_d M j b t P B R J A k q := by
  obtain_dep ⟨_,ca,_,next⟩ := ext.factor
  obtain_dep ⟨_,_,_,_,_,_,sect,_,_,_,test⟩ := good
  obtain_dep ⟨r,hr,rp,z,hz,all⟩ := (test A ax fa p hp).1 k hk
  obtain_dep ⟨q,hq,slot'⟩ := slot Z ext.row ca next hr hz
  refine ⟨q,hq,?_,ext.realize Z sect hr hz slot' (realize_down ext.row.order hp hr rp old) all⟩
  obtain_dep ⟨_,_,append⟩ := slot'
  have qr := ext.link.below q r hq
    ⟨(ext.row.rows r hr).graph,row_append_prefix_l (KP.mem_irrefl_d kp i)
      (ext.row.rows _ hr) append⟩
  exact ext.ran.order.trans q r p hq (ext.link.mem _ hr) (ext.link.mem _ hp)
    qr ((ext.link.order _ _ hr hp).mpr rp)

/-- Refine the possibly mixed last component to a check, then
synchronize its ultrafilter constraint with the old hits. -/
theoremₛ Extension.fair : Fair_d pairs w j b t P B R X K J := by
  intro A ax fa p hp active n hn
  obtain_dep ⟨_,ca,named,next⟩ := ext.factor
  obtain_dep ⟨_,_,_,_,_,root,sect,dom,left,right,test⟩ := good
  obtain_dep ⟨r,x,u,hr,hx,hu,tag,up⟩ := slot_dense Z ext.row ca next named hp
  obtain_dep ⟨k,hk,nk,s,hs,sr,hit,z,hz,zx,all⟩ := (test A ax fa r hr).2 x hx (by
    intro y hy
    obtain ⟨pre,here⟩ := (ext.cover Z root hr hx tag).mp
      (cover_down ext.ran.order hp hu up (active y hy))
    exact ⟨(left _ _).mpr ⟨ax y hy,hr,pre⟩,here⟩) n hn
  obtain_dep ⟨q,hq,qtag⟩ := slot Z ext.row ca next hs hz
  have qu := (ext.edge Z hs hr hz hx qtag tag).mpr ⟨sr,zx⟩
  refine ⟨k,hk,nk,q,hq,ext.ran.order.trans _ _ _ hq hu hp qu up,
    ext.realize Z sect hs hz qtag ?_ all⟩
  intro y hy a key
  exact (read_trial Z dom right (ax y hy) hk hs key).mp (hit y hy)

end Guardrail
end InfinitaryCombinatorics.CountableSupport

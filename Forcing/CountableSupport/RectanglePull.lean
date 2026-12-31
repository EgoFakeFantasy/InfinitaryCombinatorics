import RectangleEmbedding
import RectangleGeneric

/-! Mutual genericity survives restriction to a regular subforcing of either side. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
include Z in
/-- A regular embedding on the second side pulls a generic pair
back to a generic pair, not just two separately generic filters. -/
theoremₛ pull_pairs {Γ : M.Domain → Prop}
    (joint : ∀ A, DensePairs_d M B R C J A → ∃ r s, (M.mem r B ∧ Ω r) ∧ Γ s ∧ ent r s A)
    (right : Generic_d M C J C Γ) (reg : Reg_embed_d M P Q P C J C f)
    (dense : DensePairs_d M B R P Q A) :
    ∃ r s, (M.mem r B ∧ Ω r) ∧ Pull_generic_d M f Γ s ∧ ent r s A := by
  obtainₛ W,un := ⟪B ∪ C⟫
  obtainₛ H,_graph,edge := ⟪r, t ∈ W | ∃ s y, entry_sat_l(r,s,A) ∧
    entry_sat_l(s,y,f) ∧ entry_sat_l(t,y,J)⟫ using pairs
  obtain_dep ⟨r,t,gr,gt,key⟩ := joint H (by
    intro a ha x hx
    obtain_dep ⟨p,hp,_,red⟩ := reg.reduction x hx (nz Z hx)
    obtain_dep ⟨r,hr,s,hs,ra,sp,rs⟩ := dense a ha p hp
    obtain_dep ⟨y,sy⟩ := reg.total s hs (nz Z hs)
    obtain_dep ⟨v,vx,vy⟩ := red s y sy sp
    exact ⟨r,hr,v,vx.1,ra,vx.2.2,(edge r v).mpr
      ⟨(un _).mpr (.inl hr),(un _).mpr (.inr vx.1),s,y,rs,sy,vy⟩⟩)
  obtain_dep ⟨_,_,s,y,rs,sy,ty⟩ := (edge r t).mp key
  exact ⟨r,s,gr,⟨y,sy,right.upward t y gt (reg.domain s y sy).2.2.1 ty⟩,rs⟩

variable (O : order B R B) (oc : order C J C) (od : order D V D)
    (sub : Complete_d M B R D V) (other : Complete_d M C J D V)
    (apartRows : Apart_d M B R C J D V) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (small).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M B R B cut t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include O oc od sub other apartRows gen chk full inj

theoremₛ paired (hb : M.mem b B) :
    Generic_d (small) (e C) (e J) (e C) (CheckedFilter (N := small) e C Ω) := by
  obtain_dep ⟨_,a⟩ := model Z O od sub gen
  obtain_dep ⟨_,c⟩ := model Z oc od other gen
  let Γ := fun s => M.mem s C ∧ Ω s
  have eq : CheckedFilter (N := small) e C Γ = CheckedFilter (N := small) e C Ω := by
    funext y
    exact propext ⟨fun ⟨s,hs,sy⟩ => ⟨s,hs.2,sy⟩,fun ⟨s,hs,sy⟩ => ⟨s,⟨hs.1,hs⟩,sy⟩⟩
  rw [← eq]
  exact mutual_generic Z O oc a.generic c.generic
    (fun _ => meet_pairs Z sub.1 other.1 (projects apartRows) gen) e chk full inj hb

theoremₛ paired_embedding (hb : M.mem b B) (op : order P Q P)
    (reg : Reg_embed_d M P Q P C J C f) :
    Generic_d (small) (e P) (e Q) (e P) (CheckedFilter (N := small) e P
      (Pull_generic_d M f (fun s => M.mem s C ∧ Ω s))) := by
  obtain_dep ⟨_,a⟩ := model Z O od sub gen
  obtain_dep ⟨_,c⟩ := model Z oc od other gen
  have pull := reg_generic_l op oc zf reg c.generic (reg.pull_inhabited_l op zf c.generic)
  exact mutual_generic Z O op a.generic pull
    (fun _ => pull_pairs Z (fun _ => meet_pairs Z sub.1 other.1 (projects apartRows) gen) c.generic reg)
    e chk full inj hb

end Matrix
end InfinitaryCombinatorics.CountableSupport

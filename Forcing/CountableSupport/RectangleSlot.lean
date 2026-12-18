import RectangleGeneric

/-! Checked-coordinate conditions, including the omitted top, form a dense product. -/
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
variable (M : Structure.{u}) in
set_predicate Slot_d / slotAt_m (i b t r p x) in M satisfies slotAt_sat_l :=
  ⟪∃ s, check_sat_l(b,p,s) ∧ row_append_sat_l(i,t,r,s,x)⟫

include Z in
theoremₛ slot_unique (h : Slot_d M i b t r p x) (g : Slot_d M i b t r p y) : x = y := by
  obtain_dep ⟨s,hs,ax⟩ := h
  obtain_dep ⟨u,hu,ay⟩ := g
  have eq := check_unique_l M Z.1 (check_ind_l M zf) b p s u hs hu
  subst u
  exact row_append_unique_l M Z.1 ax ay

include Z in
theoremₛ slot_injective (hr : Row_d M i r)
    (h : Slot_d M i b t r p x) (g : Slot_d M i b t r q x) : p = q := by
  obtain_dep ⟨s,hs,ax⟩ := h
  obtain_dep ⟨u,hu,ay⟩ := g
  have eq := (row_append_injective_l Z.1 (KP.mem_irrefl_d kp i) hr hr ax ay).2
  subst u
  exact check_injective_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) b p q s hs hu

variable (row : Row_stage_d M i D V b) (ca : Check_d M b P A) (ct : Check_d M b Q T)
    (next : Row_next_d M i D V b A T t C J)
include Z row ca ct next

omit ct in
theoremₛ slot_mem (hr : M.mem r D) (hp : M.mem p P) (h : Slot_d M i b t r p x) :
    M.mem x C := by
  obtain_dep ⟨s,hs,ax⟩ := h
  have key := (check_entry_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) ca s b).mpr ⟨rfl,p,hp,hs⟩
  obtain_dep ⟨u,tag⟩ := pairs.total r s
  exact entry_row Z row next key hr (row.top r hr) tag ⟨r,s,tag,ax⟩

omit ct in
theoremₛ slot (hr : M.mem r D) (hp : M.mem p P) :
    ∃ x, M.mem x C ∧ Slot_d M i b t r p x := by
  obtain_dep ⟨s,hs,_⟩ := zf_check_l M zf row.base p
  obtain_dep ⟨x,ax⟩ := row_append_exists_l M kp i t r s
  have h : Slot_d M i b t r p x := ⟨s,hs,ax⟩
  exact ⟨x,slot_mem Z row ca next hr hp h,h⟩

omit ct in
/-- The conditions may be checked labels even when the iterand's
order is a genuinely new relation. -/
theoremₛ slot_rel (hr : M.mem r D) (ha : M.mem a D) (hp : M.mem p P) (hq : M.mem q P)
    (x' : Slot_d M i b t r p x) (y' : Slot_d M i b t a q y) :
    ent x y J ↔ ent r a V ∧
      ∃ s u, Check_d M b p s ∧ Check_d M b q u ∧ Rel_force_d M D V D T r s u := by
  obtain_dep ⟨s,hs,ax⟩ := x'
  obtain_dep ⟨u,hu,ay⟩ := y'
  obtain_dep ⟨W,E,I,_,step,repr⟩ := next
  obtain_dep ⟨k,rs⟩ := pairs.total r s
  obtain_dep ⟨l,au⟩ := pairs.total a u
  have key := check_entry_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) ca
  have hk := entry_step Z row step ((key s b).mpr ⟨rfl,p,hp,hs⟩) hr (row.top r hr) rs
  have hl := entry_step Z row step ((key u b).mpr ⟨rfl,q,hq,hu⟩) ha (row.top a ha) au
  obtain_dep ⟨F,_,law,edge⟩ := row_repr_map_l zf step row.rows repr
  rw [edge k l x y ((law _ _).mpr ⟨hk,r,s,rs,ax⟩) ((law _ _).mpr ⟨hl,a,u,au,ay⟩),
    two_step_le_l step hk hl rs au]
  refine ⟨fun h => ⟨h.1.2.2,s,u,hs,hu,h.2⟩,?_⟩
  rintro ⟨ra,s',u',hs',hu',rel⟩
  have eq := check_unique_l M Z.1 (check_ind_l M zf)
  rw [eq b p s' s hs' hs,eq b q u' u hu' hu] at rel
  exact ⟨⟨hr,nz Z hr,ra⟩,rel⟩

theoremₛ slot_order (hr : M.mem r D) (ha : M.mem a D) (hp : M.mem p P) (hq : M.mem q P)
    (x' : Slot_d M i b t r p x) (y' : Slot_d M i b t a q y) :
    ent x y J ↔ ent r a V ∧ ent p q Q := by
  rw [slot_rel Z row ca next hr ha hp hq x' y']
  have rb : Below_d M D V D r b := ⟨hr,nz Z hr,row.top _ hr⟩
  constructor
  · rintro ⟨ra,s,u,hs,hu,h⟩
    exact ⟨ra,check_rel_reflect_l row.order zf row.base ct hs hu rb h⟩
  rintro ⟨ra,pq⟩
  obtain_dep ⟨s,hs,_⟩ := x'
  obtain_dep ⟨u,hu,_⟩ := y'
  exact ⟨ra,s,u,hs,hu,check_rel_force_l row.order zf row.base ct hs hu rb pq⟩

omit ct in
theoremₛ slot_dense (h : Named_d M D V b A T t) (hx : M.mem x C) :
    ∃ r p y, M.mem r D ∧ M.mem p P ∧ M.mem y C ∧ Slot_d M i b t r p y ∧ ent y x J := by
  obtain_dep ⟨r,s,c,hr,key,_,simple⟩ := decide_entry Z row h next hx
  obtain_dep ⟨_,p,hp,hs⟩ := (check_entry_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) ca s c).mp key
  obtain_dep ⟨_,y,tag,⟨_,_,tag',ay⟩,hy,yx⟩ := simple r hr (row.order.refl _ hr)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  exact ⟨_,p,y,hr,hp,hy,⟨_,hs,ay⟩,yx⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport

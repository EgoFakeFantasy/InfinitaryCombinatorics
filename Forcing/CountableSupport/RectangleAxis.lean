import RectangleOutside

/-! Coordinate filters and the product test with a disjoint intermediate model. -/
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
set_predicate Axis_d / axis_m (b i t B R P Q D V) in M :=
  ⟪∀ A, DensePairs_d(B,R,P,Q,A) → ∀ x ∈ D, ∃ y ∈ D, entry_sat_l(y,x,V) ∧
    ∃ r ∈ B, ∃ p ∈ P, ∃ z ∈ D, entry_sat_l(y,r,V) ∧ entry_sat_l(y,z,V) ∧
      Slot_d(i,b,t,b,p,z) ∧ entry_sat_l(r,p,A)⟫

def Coordinate (M : Structure.{u}) (i b t : M.Domain) (Ω : M.Domain → Prop) (p : M.Domain) : Prop :=
  ∃ x, Slot_d M i b t b p x ∧ Ω x

include Z in
theoremₛ axis (od : order D V D) (other : Complete_d M C J D V)
    (joint : Apart_d M B R C J D V)
    (law : ∀ p x, ent p x f ↔ M.mem p P ∧ Slot_d M i b t b p x)
    (reg : Reg_embed_d M P Q P C J C f) : Axis_d M b i t B R P Q D V := by
  intro A dense x hx
  obtain_dep ⟨u,v,h⟩ := joint x hx
  obtain_dep ⟨a,ha,_,red⟩ := reg.reduction v h.2.2.1 (nz Z h.2.2.1)
  obtain_dep ⟨r,hr,p,hp,ru,pa,rp⟩ := dense u h.2.1 a ha
  obtain_dep ⟨z,pz⟩ := reg.total p hp (nz Z hp)
  obtain_dep ⟨s,sv,sz⟩ := red p z pz pa
  obtain_dep ⟨y,hy,yx,yr,ys⟩ := h.2.2.2 r hr ru s sv.1 sv.2.2
  have hz := (reg.domain p z pz).2.2.1
  exact ⟨y,hy,yx,r,hr,p,hp,z,other.1 _ hz,yr,
    od.trans _ _ _ hy (other.1 _ sv.1) (other.1 _ hz) ys ((other.2.1 s sv.1 z hz).mpr sz),
    ((law p z).mp pz).2,rp⟩

variable (hw : M.IsOmega w) (mat : Grid_d pairs w b δ X L)
    (lo : Cell_d M L S F G) (top : Cell_d M L W F' G')
    (sw : M.MemberSubset S W)
    (hb : ent γ B F) (hr : ent γ R G) (hd : ent γ D F') (hv : ent γ V G')
include hw mat lo top sw hb hr hd hv
variable (mid : Cell_d M L U H K) (on' : Loaded_d M δ b U H K)
    (uw : M.MemberSubset U W) (dis : Split_d M S U)
    (ig : M.mem i γ) (sel : Pick_d M U i A T t) (ca : Check_d M b P A) (ct : Check_d M b Q T)
include mid on' uw dis ig sel ca ct

theoremₛ slot_projection : Axis_d M b i t B R P Q D V := by
  obtain_dep ⟨C,J,f,_,other,h,law,reg⟩ :=
    outside Z hw mat lo top sw hb hr hd hv mid on' uw dis ig sel ca ct
  have sys := ((mat.2.2.1 _ _ _).mp top).2.1
  exact axis Z (sys.stages γ D V hd hv).order other h law reg

/-- The canonical coordinate filter in the full extension is
generic for the image of P over the entire disjoint row. The
filter is fixed independently of that row. -/
theoremₛ slot_generic (op : order P Q P) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (small).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M B R B cut t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e) :
    Generic_d (small) (e P) (e Q) (e P) (CheckedFilter (N := small) e P (Coordinate M i b t Ω)) := by
  obtain_dep ⟨C,J,f,oc,other,h,law,reg⟩ :=
    outside Z hw mat lo top sw hb hr hd hv mid on' uw dis ig sel ca ct
  have largeSys := ((mat.2.2.1 _ _ _).mp top).2.1
  have gd := (largeSys.conditions.2.2 γ).mpr ⟨D,hd⟩
  have smallRow := ((mat.2.2.1 _ _ _).mp lo).2.1.stages γ B R hb hr
  have sub := mat.2.2.2 _ _ _ _ _ _ lo top sw γ gd B R D V hb hr hd hv
  have pull := paired_embedding Z smallRow.order oc (largeSys.stages γ D V hd hv).order
    sub other h gen e chk full inj smallRow.base op reg
  have eq : CheckedFilter (N := small) e P (Coordinate M i b t Ω) =
      CheckedFilter (N := small) e P (Pull_generic_d M f (fun s => M.mem s C ∧ Ω s)) := by
    funext y
    apply propext
    constructor
    · rintro ⟨p,⟨hp,x,px,gx⟩,py⟩
      have key := (law p x).mpr ⟨hp,px⟩
      exact ⟨p,⟨hp,x,key,(reg.domain _ _ key).2.2.1,gx⟩,py⟩
    rintro ⟨p,⟨hp,x,px,_,gx⟩,py⟩
    exact ⟨p,⟨hp,x,((law _ _).mp px).2,gx⟩,py⟩
  rw [eq]
  exact pull

end Matrix
end InfinitaryCombinatorics.CountableSupport

import RectangleTest

/-! Mutual genericity for disjoint rows over an arbitrary ground model. -/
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
/-- The image of the actual filter restricted to the second row. -/
def CheckedFilter {N : Structure.{u}} (e : M.Domain → N.Domain)
    (C : M.Domain) (Ω : M.Domain → Prop) (y : N.Domain) : Prop :=
  ∃ s, (M.mem s C ∧ Ω s) ∧ e s = y

variable (O : order B R B) (ordC : order C J C)
    {Γ : M.Domain → Prop}
    (left : Generic_d M B R B cut)
    (right : Generic_d M C J C Γ)
    (together : ∀ A, DensePairs_d M B R C J A → ∃ r s, (M.mem r B ∧ Ω r) ∧ Γ s ∧ ent r s A)
    (e : M.Domain → (small).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M B R B cut t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include O ordC left right together chk full inj

/-- The second filter meets every dense set in the first
extension, including new dense sets and local tests below p. -/
theoremₛ meet_new (hb : M.mem b B) (gp : Γ p) (X : (small).Domain)
    (dense : Dense_d (small) (e C) (e J) (e C) (fun y => y ∈ X) (e p)) :
    ∃ y, CheckedFilter (N := small) e C Γ y ∧ y ∈ X := by
  have z := preserves_zfc_l O Z left
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  have edge a s := image_entry_iff_l e inj full (KP.exists_pair kp) z.1 a s J
  obtain_dep ⟨f,_,vf⟩ := value_name_l (M := M) (B := B) (R := R) (z := B) (U := cut) X
  obtain_dep ⟨A,da,read⟩ := test_pairs Z O ordC b f (right.proper p gp).1
  obtain_dep ⟨r,s,gr,gs,key⟩ := together A da
  rcases read r s key with nc | ⟨sp,yes | no⟩
  · obtain_dep ⟨t,gt,ts,tp⟩ := right.directed s p gs gp
    exact (nc ⟨t,⟨(right.proper _ gt).1,nz Z (right.proper _ gt).1,ts⟩,tp⟩).elim
  · obtain_dep ⟨c,check,forced⟩ := yes
    exact ⟨e s,⟨s,⟨(right.proper _ gs).1,gs⟩,rfl⟩,(qval_mem_forcing_l O zf left (chk s c check) vf).mp ⟨r,gr,forced⟩⟩
  obtain_dep ⟨y,ys,yx⟩ := dense (e s) ⟨mem.mpr (right.proper _ gs).1,fun eq => nz Z (right.proper _ gs).1 (inj eq),(edge s p).mp sp⟩
  obtain_dep ⟨a,ha,rfl⟩ := (full C y).mp ys.1
  obtain_dep ⟨c,check,_⟩ := zf_check_l M zf hb a
  obtain_dep ⟨u,gu,force⟩ := (qval_mem_forcing_l O zf left (chk a c check) vf).mpr yx
  obtain_dep ⟨v,gv,vr,vu⟩ := left.directed r u gr gu
  exact (no ⟨v,gv.1,a,ha,vr,(edge a s).mpr ys.2.2,c,check,
    (regular_mem_l O c f).1 _ _ gu.1 ⟨gv.1,nz Z gv.1,vu⟩ force⟩).elim

theoremₛ mutual_generic (hb : M.mem b B) :
    Generic_d (small) (e C) (e J) (e C) (CheckedFilter (N := small) e C Γ) := by
  have z := preserves_zfc_l O Z left
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  have edge a s := image_entry_iff_l e inj full (KP.exists_pair kp) z.1 a s J
  constructor
  · rintro _ ⟨s,⟨_,gs⟩,rfl⟩
    exact ⟨mem.mpr (right.proper _ gs).1,fun eq => nz Z (right.proper _ gs).1 (inj eq)⟩
  · obtain_dep ⟨s,gs⟩ := right.inhabited
    exact ⟨e s,s,⟨(right.proper _ gs).1,gs⟩,rfl⟩
  · rintro _ y ⟨s,⟨_,gs⟩,rfl⟩ hy sy
    obtain_dep ⟨a,ha,rfl⟩ := (full C y).mp hy
    exact ⟨a,⟨ha,right.upward _ _ gs ha ((edge s a).mpr sy)⟩,rfl⟩
  · rintro _ _ ⟨s,⟨_,gs⟩,rfl⟩ ⟨p,⟨_,gp⟩,rfl⟩
    obtain_dep ⟨r,gr,rs,rp⟩ := right.directed _ _ gs gp
    exact ⟨e r,⟨r,⟨(right.proper _ gr).1,gr⟩,rfl⟩,(edge r s).mp rs,(edge r p).mp rp⟩
  rintro _ ⟨p,⟨_,gp⟩,rfl⟩
  exact meet_new Z O ordC left right together e chk full inj hb gp

end Matrix
end InfinitaryCombinatorics.CountableSupport

import BookkeepingDecode
import BookkeepingPrefix
import DiagramGraphs

/-! A task captures every member of a small terminal family, even if neither the family nor its indexing injection was in the ground. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Bookkeeping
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
local_alias "times" => M.IsOrdinalMultiplication pairs
local_alias "plus" => M.IsOrdinalAddition pairs
theoremₛ recover {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC)
    (e₀ : M.Domain → K₀.Domain) (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ u, M.mem u a ∧ e₀ u = y)
    (data : Decode_d pairs w ξ X S)
    {i₀ f₀ : K₀.Domain} (hi : K₀.mem i₀ (e₀ ξ))
    (ff : K₀.IsSetFunctionFromTo (pairing C₀) f₀ (e₀ w) (e₀ w))
    (row : Section_d K₀ (e₀ X) i₀ f₀) :
    ∃ i f, ent i f S ∧ e₀ i = i₀ ∧ e₀ f = f₀ := by
  obtain ⟨i,idx,rfl⟩ := (full ξ i₀).mp hi
  obtainₛ N,box := ⟪w × w⟫ using pairs
  obtainₛ g,read := ⟪v ∈ N | entry_sat_l(i,v,X)⟫
  have fg := graph_sub C₀ (image_product_l e₀ inj full box) ff
  have eq : e₀ g = f₀ := by
    apply C₀.1.eq_of_same_members
    intro v
    constructor
    · intro hv
      obtain ⟨t,ht,rfl⟩ := (full g v).mp hv
      exact (row _).mpr ((image_entry_iff_l e₀ inj full (KP.exists_pair kp) C₀.1 i t X).mp
        ((read t).mp ht).2)
    intro hv
    obtain ⟨t,ht,rfl⟩ := (full N v).mp (fg v hv)
    exact (full g _).mpr ⟨t,(read t).mpr ⟨ht,
      (image_entry_iff_l e₀ inj full (KP.exists_pair kp) C₀.1 i t X).mpr ((row _).mp hv)⟩,rfl⟩
  have sec : Section_d M X i g := by
    intro v
    have mem : K₀.mem (e₀ v) (e₀ g) ↔ M.mem v g := image_member_l e₀ inj full
    rw [← mem,eq,row]
    exact (image_entry_iff_l e₀ inj full (KP.exists_pair kp) C₀.1 i v X).symm
  have fun' := (DiagramCodes.function_iff Z C₀ e₀ inj full (f := g) (A := w) (B := w)).mp
    (eq.symm ▸ ff)
  obtain_dep ⟨_,fn⟩ := data.1.1
  obtain_dep ⟨f,_,h⟩ := fn.2.2 i idx
  exact ⟨i,f,h,rfl,(congrArg e₀ (data.2 i f h g fun' sec)).trans eq⟩

theoremₛ family (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (fs : Row_system_supp_d pairs false w F) (cof : M.IsCofinality pairs μ π)
    (lt : M.mem ν μ) (hd : ent π D F) (hv : ent π V G)
    (cc : Ccc_d M pairs w D V D) (inf : M.IsInfiniteCardinal pairs w ν)
    (box : prod N w w) (rect : prod L ν N)
    (dense : Dense_set_d M D V D U) (ue : M.MemberSubset U E)
    (plan : Book_d pairs b α μ ν π E L J g) (ix : M.mem ξ μ) (idx : M.MemberSubset ξ ν)
    (gen : Generic_d M D V D Ω) (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y) (inj : Function.Injective e)
    (ez : (large).Models ZFC) {Y₀ : (large).Domain}
    (size : (large).CardinalLessOrEqual (pairing ez) Y₀ (e ξ))
    (real : ∀ f, f ∈ Y₀ → (large).IsSetFunctionFromTo (pairing ez) f (e w) (e w)) :
    ∃ k B R r, M.mem k π ∧ ent k B F ∧ ent k R G ∧ Task_d M J k ξ r ∧
      Simple_d M b B L r ∧ ∃ x, Qval_d M D V D Ω r x ∧
      ∀ f, f ∈ Y₀ → ∃ i, i ∈ e ξ ∧ Section_d (large) x i f := by
  have sn := ZF.infinite_product_l pairs zf hw inf inf.2 inf.2 box
  have sl := ZF.infinite_product_l pairs zf hw inf (reflexive_size Z ν) sn rect
  obtain_dep ⟨x,hx,ok⟩ := encode ez (image_product_l e inj full box)
    (image_product_l e inj full rect) (show (large).MemberSubset (e ξ) (e ν) from by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := (full ξ y).mp hy
      exact (full ν _).mpr ⟨i,idx i hi,rfl⟩) size real
  obtain_dep ⟨k,B,R,r,hk,hb,hr,job,s,vr⟩ :=
    reflected Z hw sys fs cof lt hd hv cc inf sl dense ue plan ix gen e chk full hx
  exact ⟨k,B,R,r,hk,hb,hr,job,s,x,vr,ok⟩

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport

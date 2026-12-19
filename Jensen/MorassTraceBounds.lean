import MorassReflectedBounds

/-! # Transporting fixed points along an ordinal trace

The trace of β in the collapse is δ. The ambient bound b need
not be fixed by the collapse. Intersect with X first and transport
the resulting initial segment to the image of b.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate OrdinalTrace_d / ordinalTraceMorass_m (j V β δ) in M :=
  ⟪Incl_d(δ,V) ∧ ∀ x y, rd_entry0_sat_l(x,y,j) → (x ∈ β ↔ y ∈ δ)⟫

theoremₛ OrdinalTrace_d.back (tr : OrdinalTrace_d j V β δ)
    (iso : Mc_iso_d X V j) (yd : M.mem y δ) :
    ∃ x, M.mem x β ∧ M.mem x X ∧ Rd_entry_d x y j := by
  obtain ⟨x,e⟩ := iso.onto _ (tr.1 _ yd)
  exact ⟨x,(tr.2 _ _ e).mpr yd,(iso.function.bound_l e).1,e⟩

theoremₛ OrdinalTrace_d.forward (tr : OrdinalTrace_d j V β δ)
    (iso : Mc_iso_d X V j) (xb : M.mem x β) (xm : M.mem x X) :
    ∃ y, M.mem y δ ∧ Rd_entry_d x y j := by
  obtain ⟨y,_,e⟩ := iso.function.2.1 _ xm
  exact ⟨y,(tr.2 _ _ e).mp xb,e⟩

theoremₛ copy_members (Z : M.Models ZF) (iso : Mc_iso_d X V j) (tv : M.TransitiveSet V)
    (ab : Rd_entry_d a b j) : ∃ Y, Copies_d j Y b ∧ M.MemberSubset Y a := by
  obtainₛ Y, read := ⟪x ∈ X | x ∈ a⟫
  refine ⟨Y,⟨?_,?_⟩,fun x m => ((read _).mp m).2⟩
  · intro x m
    obtain ⟨xm,xa⟩ := (read _).mp m
    obtain ⟨y,_,e⟩ := iso.function.2.1 _ xm
    exact ⟨y,(iso.member _ _ _ _ e ab).mp xa,e⟩
  intro y m
  obtain ⟨x,e⟩ := iso.onto _ (tv _ (iso.function.bound_l ab).2 _ m)
  exact ⟨x,(read _).mpr ⟨(iso.function.bound_l e).1,(iso.member _ _ _ _ e ab).mpr m⟩,e⟩

theoremₛ OrdinalTrace_d.transfer (tr : OrdinalTrace_d j V β δ)
    (Z : M.Models ZF) (h : Mirror X V j B D r v) (tv : M.TransitiveSet V)
    (bc : Shut_d B X) (cl : Shut_d r X) (cp : Copies_d j q n)
    (f : Fix_d B r β q b) (bb' : Rd_entry_d b b' j) : Fix_d D v δ n b' := by
  obtain ⟨a,copy,ab⟩ := copy_members Z h.iso tv bb'
  obtain ⟨A,c,sub⟩ := f
  have small : Contains_d B r a q q A :=
    ⟨sub_comp ab c.1,c.2⟩
  obtain ⟨Y,ya,yx,d⟩ := small.inter Z
    ⟨copy.left h.iso,cp.left h.iso,cp.left h.iso,bc,cl⟩
  obtain ⟨T,e⟩ := copy_ex Z h.iso yx
  refine ⟨T,(h.contains copy cp cp e).mp d,?_⟩
  intro y yd yt
  obtain ⟨x,xb,_,xy⟩ := tr.back h.iso yd
  exact (h.iso.member _ _ _ _ xy bb').mp
    (sub x xb (ya _ ((e.at_edge h.iso xy).mpr yt)))

end InfinitaryCombinatorics.Jensen.Morass

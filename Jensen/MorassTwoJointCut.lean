import MorassTwoRecurringLeg
import MorassTwoGapSlot
import MorassTwoJointColumns

/-! # Canonical bounds on points sharing an incoming arrow

At a permanent gap, cut the joint images from each earlier level
just above their strict predecessors. Agreement shows that the bound
is independent of the chosen incoming arrow.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate JointBound_d / morassTwoJointBound_m (F i ξ y z) in M :=
  ⟪∀ u ∈ y, JointAt_d(F,i,ξ,u,y) → u ∈ z⟫

set_predicate JointCut_d / morassTwoJointCut_m (F i ξ y z) in M :=
  ⟪z ∈ y ∧ JointBound_d(F,i,ξ,y,z) ∧ ∀ v ∈ z, ¬ JointBound_d(F,i,ξ,y,v)⟫

theoremₛ JointAt_d.later (one : JointAt_d F i ξ u y) (st : Stage Z F N)
    (ξn : M.mem ξ N) (ij : M.mem i j) (jξ : M.mem j ξ) : JointAt_d F j ξ u y := by
  obtain ⟨_,_,_,leg,xu,zy⟩ := one
  obtain ⟨_,_,a,b,mul⟩ := st.factor ξn ij jξ leg
  obtain ⟨_,_,p⟩ := st.mid ξn a b leg mul xu
  obtain ⟨_,_,q⟩ := st.mid ξn a b leg mul zy
  exact ⟨_,_,_,b,p,q⟩

theoremₛ joint_bound_iff (st : Stage Z F N) (ξn : M.mem ξ N)
    (leg : Leg_d F i ξ m) (xy : Rd_entry_d x y m) :
    JointBound_d F i ξ y z ↔ GapSlot_d m x z := by
  constructor
  · exact fun b t tx _ h => b _ ((st.strict ξn leg h xy).mp tx) ⟨_,_,_,leg,h,xy⟩
  rintro b u uy ⟨_,_,_,e,p,q⟩
  have tx := (st.strict ξn e p q).mpr uy
  obtain ⟨rfl,agree⟩ := st.agree ξn e leg q xy
  exact b _ tx _ (agree _ tx _ p)

theoremₛ PermanentGap_d.cut (gap : PermanentGap_d F ξ y) (st : Stage Z F N)
    (ξn : M.mem ξ N) (pt : Pt_d F ξ y) (iξ : M.mem i ξ) :
    ∃ z, JointCut_d F i ξ y z := by
  obtain ⟨_,_,p,xy⟩ := st.reaches ξn _ iξ _ pt
  obtain ⟨_,_,ci⟩ := st.cell (st.down ξn iξ)
  obtain ⟨_,_,cξ⟩ := st.cell ξn
  obtain ⟨z,zy,cut,min⟩ := (gap _ _ _ p xy).first_slot Z
    (st.arrow ξn ci cξ p) (st.row ξn cξ).1 xy
  exact ⟨z,zy,(joint_bound_iff st ξn p xy).mpr cut,
    fun _ l b => min _ l ((joint_bound_iff st ξn p xy).mp b)⟩

theoremₛ JointCut_d.le (c₀ : JointCut_d F i ξ y u) (Z : M.Models ZF) (oy : M.IsOrdinal y)
    (vy : M.mem v y) (bound : JointBound_d F i ξ y v) : Le_d u v := by
  rcases oy.compare_eq_l Z.1 c₀.1 vy with rfl|l|l
  · exact .inl rfl
  · exact .inr l
  exact (c₀.2.2 _ l bound).elim

theoremₛ JointCut_d.mono (c₀ : JointCut_d F i ξ y u) (c₁ : JointCut_d F j ξ y v)
    (st : Stage Z F N) (ξn : M.mem ξ N) (oy : M.IsOrdinal y)
    (ij : M.mem i j) (jξ : M.mem j ξ) : Le_d u v :=
  c₀.le Z oy c₁.1 fun _ l m => c₁.2.1 _ l (m.later st ξn ij jξ)

theoremₛ JointCut_d.missed (cut : JointCut_d F i ξ y u) (Z : M.Models ZF) :
    ¬ JointAt_d F i ξ u y :=
  fun p => KP.mem_irrefl_d (ZF.modelsKP Z) _ (cut.2.1 _ cut.1 p)

end InfinitaryCombinatorics.Jensen.MorassTwo

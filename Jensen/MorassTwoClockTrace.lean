import MorassTwoClockWindow

/-! # Transporting the same cut through all later ancestors

At any two times after a cut is seen, every map carrying the
ancestor of the label to its next representative also carries
the canonical cut. No extension of the whole stem is required.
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

theoremₛ JointCut_d.between (cut : JointCut_d F a ξ y v)
    (st : Stage Z F N) (ξn : M.mem ξ N) (ab : M.mem a b)
    (visible : JointAt_d F b ξ v y) (leg : Leg_d F b c m)
    (xz : Rd_entry_d x z m) (last : Edge_d F c z ξ y) :
    ∃ u w, JointCut_d F a b x u ∧ JointCut_d F a c z w ∧ Rd_entry_d u w m := by
  obtain ⟨_,n,zy⟩ := last
  obtain ⟨_,r,prod⟩ := st.compose ξn leg n
  obtain ⟨u,h,uv⟩ := (cut.visible_iff st ξn ab r (prod _ _ _ xz zy)).mp visible
  obtain ⟨w,uw,wv⟩ := st.mid ξn leg n r prod uv
  exact ⟨u,w,h,cut.pull st ξn (st.earlier (st.down ξn n.1) leg.1 ab) n zy wv,uw⟩

set_predicate CutTrace_d / morassTwoCutTrace_m (F a b ξ y v) in M :=
  ⟪JointAt_d(F,b,ξ,v,y) ∧
    (∀ n x, Leg_d(F,b,ξ,n) → rd_entry0_sat_l(x,y,n) →
      ∃ u, JointCut_d(F,a,b,x,u) ∧ rd_entry0_sat_l(u,v,n)) ∧
    ∀ c m x z, Leg_d(F,b,c,m) → rd_entry0_sat_l(x,z,m) → Edge_d(F,c,z,ξ,y) →
      ∃ u w, JointCut_d(F,a,b,x,u) ∧ JointCut_d(F,a,c,z,w) ∧ rd_entry0_sat_l(u,w,m)⟫

theoremₛ JointCut_d.trace (cut : JointCut_d F a ξ y v)
    (st : Stage Z F N) (ξn : M.mem ξ N) (ab : M.mem a b)
    (visible : JointAt_d F b ξ v y) : CutTrace_d F a b ξ y v :=
  ⟨visible,fun _ _ n xy => (cut.visible_iff st ξn ab n xy).mp visible,
    fun _ _ _ _ m xz => cut.between st ξn ab visible m xz⟩

set_predicate ClockTraces_d / morassTwoClockTraces_m (C κ F ξ q p) in M :=
  ⟪∀ i j a b l y, rd_entry0_sat_l(i,a,p) → rd_entry0_sat_l(j,b,p) → i ∈ j →
    NextLabel_d(C,κ,i,l) → rd_entry0_sat_l(l,y,q) →
    (∃ v z, JointCut_d(F,a,ξ,y,v) ∧ JointCut_d(F,b,ξ,y,z) ∧ v ∈ z ∧
      CutTrace_d(F,a,b,ξ,y,v)) ∧
    ∀ x t m, Edge_d(F,b,x,ξ,y) → Leg_d(F,a,b,m) → rd_entry0_sat_l(t,x,m) →
      ArrowGap_d(m,t)⟫

theoremₛ SlotClock_d.traces (clock : SlotClock_d C κ F ξ q p)
    (ctx : Timing Z κ γ F N ξ q) (ok : M.IsOrdinal κ) : ClockTraces_d C κ F ξ q p := by
  intro i j a b l y ia jb ij onset ly
  have bξ := (clock.1.fn.bound_l jb).2
  obtain ⟨v,h⟩ := ctx.cut ly (clock.1.fn.bound_l ia).2
  obtain ⟨z,k⟩ := ctx.cut ly bξ
  have seen := clock.seen ctx.st ctx.ξn ok ia jb ij onset ly h
  refine ⟨⟨v,z,h,k,h.rises k seen,h.trace ctx.st ctx.ξn ((clock.1.strict ia jb).mp ij) seen⟩,?_⟩
  rintro x t m ⟨_,n,xy⟩ leg tx
  obtain ⟨_,cut,_⟩ := clock.cut_at ctx ok ia jb ij onset ly n xy h
  exact cut.opens ctx.st (ctx.st.down ctx.ξn bξ) leg tx

end InfinitaryCombinatorics.Jensen.MorassTwo

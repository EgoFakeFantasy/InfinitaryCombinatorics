import MorassTwoCutPreimage

/-! # Joint predecessors and cuts at limit levels

A pair read together from a limit level is read together from some
strictly earlier level. Thus at each limit index the canonical cut
is the union of all previous cuts, including at countable cofinality.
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

theoremₛ JointAt_d.earlier (both : JointAt_d F b c u y) (st : Stage Z F N)
    (cn : M.mem c N) (lim : M.IsLimitOrdinal b) (ab : M.mem a b) :
    ∃ i, M.mem a i ∧ M.mem i b ∧ JointAt_d F i c u y := by
  obtain ⟨_,_,_,leg,h,k⟩ := both
  have bn := st.down cn leg.1
  obtain ⟨_,ai,_,_,_,m,p₀,q₀⟩ := Ancestors_d.common st bn lim ab
    (st.bounds cn leg h).1 (st.bounds cn leg k).1
  obtain ⟨_,n,prod⟩ := st.compose cn m leg
  exact ⟨_,ai,m.1,_,_,_,n,prod _ _ _ p₀ h,prod _ _ _ q₀ k⟩

set_predicate CutLimit_d / morassTwoCutLimit_m (F b c y z) in M :=
  ⟪∀ r, r ∈ z ↔ ∃ a ∈ b, ∃ v, JointCut_d(F,a,c,y,v) ∧ r ∈ v⟫

theoremₛ JointCut_d.continuous (cut : JointCut_d F b c y z) (st : Stage Z F N)
    (cn : M.mem c N) (lim : M.IsLimitOrdinal b) (bc : M.mem b c)
    (pt : Pt_d F c y) (gap : PermanentGap_d F c y) : CutLimit_d F b c y z := by
  obtain ⟨_,_,cell,m⟩ := id pt
  have oy := (st.row cn cell).1.mem m
  intro r
  constructor
  · intro rz
    apply Classical.byContradiction
    intro no
    apply cut.2.2 _ rz
    intro u uy both
    obtain ⟨_,ab⟩ := lim.2.1
    obtain ⟨i,_,ib,seen⟩ := both.earlier st cn lim ab
    obtain ⟨v,bound⟩ := gap.cut st cn pt (st.earlier cn bc ib)
    have uv := bound.2.1 _ uy seen
    rcases oy.compare_eq_l Z.1 (oy.transitive _ cut.1 _ rz) bound.1 with rfl|rv|vr
    · exact uv
    · exact (no ⟨i,ib,v,bound,rv⟩).elim
    exact (oy.mem (oy.transitive _ cut.1 _ rz)).transitive _ vr _ uv
  rintro ⟨_,ab,_,h,rv⟩
  rcases h.mono cut st cn oy ab bc with rfl|vz
  · exact rv
  exact (oy.mem cut.1).transitive _ vz _ rv

theoremₛ JointCut_d.rises (u₀ : JointCut_d F a c y u)
    (v₀ : JointCut_d F b c y v) (visible : JointAt_d F b c u y) : M.mem u v :=
  v₀.2.1 _ u₀.1 visible

end InfinitaryCombinatorics.Jensen.MorassTwo

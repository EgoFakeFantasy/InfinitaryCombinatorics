import MorassTwoRankValues

/-! # Path order modulo the club filter

For paths in different diagrams, comparison on a stationary set
already implies comparison on a club. The conclusion depends on the
two global ranks. Both quantifiers range over clubs in the model.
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

set_predicate OftenLE_d / morassTwoOftenLE_m (θ p q) in M :=
  ⟪∀ C, Oc_club_d(θ,C) → ∃ i ∈ C, ∃ x y, rd_entry0_sat_l(i,x,p) ∧
    rd_entry0_sat_l(i,y,q) ∧ Le_d(x,y)⟫

set_predicate ClubLE_d / morassTwoClubLE_m (θ p q) in M :=
  ⟪∃ C, Oc_club_d(θ,C) ∧ ∀ i ∈ C, ∀ x y, rd_entry0_sat_l(i,x,p) →
    rd_entry0_sat_l(i,y,q) → Le_d(x,y)⟫

set_predicate ClubEQ_d / morassTwoClubEQ_m (θ p q) in M :=
  ⟪∃ C, Oc_club_d(θ,C) ∧ ∀ i ∈ C, ∀ x y, rd_entry0_sat_l(i,x,p) →
    rd_entry0_sat_l(i,y,q) → Same_d(x,y)⟫

theoremₛ ClubLE_d.often (h : ClubLE_d θ p q) (base : Base Z ω θ)
    (hp : Path_d D θ p) (hq : Path_d F θ q) : OftenLE_d θ p q := by
  obtain ⟨B,b,k⟩ := h
  intro C c
  obtain ⟨A,a,r⟩ := oc_inter_club_l (pairs Z) Z base.hw base.wk base.reg b c
  obtain ⟨i,m,n⟩ := (oc_stationary_self_l base.lim).2 _ a
  obtain ⟨s,t⟩ := (r i).mp n
  obtain ⟨x,u⟩ := hp.get m
  obtain ⟨y,v⟩ := hq.get m
  exact ⟨i,t,x,y,u,v,k i s x y u v⟩

namespace Position_d
variable (srcPos : Position_d D θ p β) (dstPos : Position_d F θ q γ)

include srcPos in
theoremₛ ordinal (Z : M.Models ZF) : M.IsOrdinal β := by
  obtain ⟨_,_,_,k,u⟩ := srcPos
  exact k.2.1.mem ((k.listing Z).mem u)

include srcPos dstPos

theoremₛ compare (base : Base Z ω θ) (d : Diagram_d D θ) (e : Diagram_d F θ)
    (n : NarrowLevels_d D θ θ) (l : Le_d β γ) :
    ∃ C, Oc_club_d θ C ∧ ∀ i, M.mem i C → ∀ x y,
      Rd_entry_d i x p → Rd_entry_d i y q → Le_d x y ∧ (M.mem β γ → M.mem x y) := by
  have hp := srcPos.path
  have hq := dstPos.path
  obtain ⟨_,_,_,k,u⟩ := srcPos
  obtain ⟨_,_,_,r,v'⟩ := dstPos
  exact RankComparison.values ⟨base,k.numbered base d hp,r.numbered base e hq,n,u,v',l⟩

theoremₛ club_le (base : Base Z ω θ) (d : Diagram_d D θ) (e : Diagram_d F θ)
    (n : NarrowLevels_d D θ θ) (l : Le_d β γ) : ClubLE_d θ p q := by
  obtain ⟨C,c,h⟩ := srcPos.compare dstPos base d e n l
  exact ⟨C,c,fun _ m _ _ u v' => (h _ m _ _ u v').1⟩

theoremₛ le_of_often (base : Base Z ω θ) (d : Diagram_d D θ) (e : Diagram_d F θ)
    (m : NarrowLevels_d F θ θ) (h : OftenLE_d θ p q) : Le_d β γ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (srcPos.ordinal Z) (dstPos.ordinal Z) with eq|l|l
  · exact .inl eq
  · exact .inr l
  obtain ⟨C,c,g⟩ := dstPos.compare srcPos base e d m (.inr l)
  obtain ⟨i,ic,x,y,u,v',xy⟩ := h _ c
  obtain ⟨_,_,t,j⟩ := dstPos.path.point v'
  have st : Stage Z F θ := ⟨base.ord,e⟩
  exact (xy.not_lt Z ((st.row (dstPos.path.idx v') t).1.mem j) ((g i ic y x v' u).2 l)).elim

theoremₛ often_iff (base : Base Z ω θ) (d : Diagram_d D θ) (e : Diagram_d F θ)
    (n : NarrowLevels_d D θ θ) (m : NarrowLevels_d F θ θ) :
    OftenLE_d θ p q ↔ Le_d β γ :=
  ⟨srcPos.le_of_often dstPos base d e m,fun l => (srcPos.club_le dstPos base d e n l).often base srcPos.path dstPos.path⟩

theoremₛ club_iff (base : Base Z ω θ) (d : Diagram_d D θ) (e : Diagram_d F θ)
    (n : NarrowLevels_d D θ θ) (m : NarrowLevels_d F θ θ) :
    ClubLE_d θ p q ↔ Le_d β γ :=
  ⟨fun h => srcPos.le_of_often dstPos base d e m (h.often base srcPos.path dstPos.path),srcPos.club_le dstPos base d e n⟩

theoremₛ club_eq (base : Base Z ω θ) (d : Diagram_d D θ) (e : Diagram_d F θ)
    (n : NarrowLevels_d D θ θ) (m : NarrowLevels_d F θ θ) (eq : β = γ) :
    ClubEQ_d θ p q := by
  obtain ⟨C,c,h⟩ := srcPos.club_le dstPos base d e n (.inl eq)
  obtain ⟨B,k,g⟩ := dstPos.club_le srcPos base e d m (.inl eq.symm)
  obtain ⟨A,r,z⟩ := oc_inter_club_l (pairs Z) Z base.hw base.wk base.reg c k
  refine ⟨A,r,?_⟩
  intro i l x y u v'
  obtain ⟨ci,bi⟩ := (z _).mp l
  obtain ⟨_,_,t,j⟩ := dstPos.path.point v'
  have st : Stage Z F θ := ⟨base.ord,e⟩
  exact (h _ ci _ _ u v').antisymm Z ((st.row (dstPos.path.idx v') t).1.mem j) (g _ bi _ _ v' u)

end Position_d

end InfinitaryCombinatorics.Jensen.MorassTwo

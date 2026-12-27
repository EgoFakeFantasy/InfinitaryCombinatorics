import MorassTwoFirstBoundary

/-! # Arrows between successor ordinals with one movable point

Use the horizontal row i + 1 at i. An arrow out of that row fixes
all earlier points and sends i to the specified value t. Its graph
does not depend on the target height once the target contains t.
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

set_predicate Tip_d / morassTwoTip_m (i t f) in M :=
  ⟪(∀ z ∈ f, ∃ x y, kpair_sat_l(z,x,y)) ∧
    ∀ x y, rd_entry0_sat_l(x,y,f) ↔
      (x ∈ i ∧ Same_d(x,y)) ∨ (Same_d(x,i) ∧ Same_d(y,t))⟫

set_predicate TipLeg_d / morassTwoTipLeg_m (i j f) in M :=
  ⟪∃ t, Le_d(i,t) ∧ Le_d(t,j) ∧ Tip_d(i,t,f)⟫

theoremₛ tip (Z : M.Models ZF) (oh : M.IsOrdinal H) (ih : M.mem i H) (th : M.mem t H) :
    ∃ f, Tip_d i t f := by
  let I := pairs Z
  obtainₛ f, rel, read := ⟪x, y ∈ H |
    (x ∈ i ∧ Same_d(x,y)) ∨ (Same_d(x,i) ∧ Same_d(y,t))⟫ using I
  refine ⟨f,rel.1,fun x y => (read _ _).trans ⟨fun a => a.2.2,?_⟩⟩
  rintro (⟨l,rfl⟩|⟨rfl,rfl⟩)
  · have m := oh.transitive _ ih _ l
    exact ⟨m,m,.inl ⟨l,rfl⟩⟩
  exact ⟨ih,th,.inr ⟨rfl,rfl⟩⟩

namespace Tip_d
variable (tip₀ : Tip_d i t f)
include tip₀

theoremₛ unique (Z : M.Models ZF) (r : Tip_d i t g) : f = g := by
  have e x y := (tip₀.2 x y).trans (r.2 x y).symm
  exact Z.1.eq_of_same_members f g fun z =>
    ⟨relation_subset Z tip₀.1 (fun _ _ => (e _ _).mp) z,
      relation_subset Z r.1 (fun _ _ => (e _ _).mpr) z⟩

theoremₛ hit : Rd_entry_d i t f := (tip₀.2 _ _).mpr (.inr ⟨rfl,rfl⟩)

theoremₛ fix : Fixed_d i f := fun _ m => (tip₀.2 _ _).mpr (.inl ⟨m,rfl⟩)

theoremₛ value (Z : M.Models ZF) (e : Rd_entry_d x y f) (d : Rd_entry_d x z f) : y = z := by
  rcases (tip₀.2 _ _).mp e with ⟨l,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (tip₀.2 _ _).mp d with ⟨m,rfl⟩|⟨u,rfl⟩
  · rfl
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (show M.mem i i from u ▸ l)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ m).elim
  rfl

theoremₛ input (e : Rd_entry_d x y f) : Le_d x i :=
  ((tip₀.2 _ _).mp e).elim (fun a => .inr a.1) (fun a => .inl a.1)

theoremₛ output (it : Le_d i t) (ot : M.IsOrdinal t) (e : Rd_entry_d x y f) : Le_d y t := by
  rcases (tip₀.2 _ _).mp e with ⟨xi,rfl⟩|⟨_,rfl⟩
  · exact .inr (it.below ot xi)
  exact .inl rfl

theoremₛ lift_lt (Z : M.Models ZF) (it : Le_d i t) (ot : M.IsOrdinal t)
    (e : Rd_entry_d x y f) (d : Rd_entry_d a b f) : M.mem x a ↔ M.mem y b := by
  have oi := it.ord ot
  rcases (tip₀.2 _ _).mp e with ⟨xi,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (tip₀.2 _ _).mp d with ⟨ai,rfl⟩|⟨rfl,rfl⟩
  · exact Iff.rfl
  · exact ⟨fun _ => it.below ot xi,fun _ => xi⟩
  · exact ⟨fun l => (KP.mem_irrefl_d (ZF.modelsKP Z) _ (oi.transitive _ ai _ l)).elim,
      fun l => (KP.mem_irrefl_d (ZF.modelsKP Z) _ (ot.transitive _ (it.below ot ai) _ l)).elim⟩
  exact ⟨fun l => (KP.mem_irrefl_d (ZF.modelsKP Z) _ l).elim,
    fun l => (KP.mem_irrefl_d (ZF.modelsKP Z) _ l).elim⟩

theoremₛ arrow (Z : M.Models ZF) (oj : M.IsOrdinal j) (it : Le_d i t) (tj : Le_d t j)
    (si : M.SuccessorOf a i) (sj : M.SuccessorOf b j) : Arrow_d a b f := by
  have ot := tj.ord oj
  have target {x y} (e : Rd_entry_d x y f) :=
    (Le_d.pred Z sj).mpr ((tip₀.output it ot e).trans tj oj)
  refine ⟨⟨?_,?_,fun _ _ _ _ _ _ => tip₀.value Z⟩,fun _ _ _ _ => tip₀.lift_lt Z it ot⟩
  · intro k m
    obtain ⟨x,y,p⟩ := tip₀.1 _ m
    have e : Rd_entry_d x y f := ⟨k,p,m⟩
    exact ⟨x,(Le_d.pred Z si).mpr (tip₀.input e),y,target e,p⟩
  intro x m
  rcases pred_cases Z si m with rfl|l
  · exact ⟨_,target tip₀.hit,tip₀.hit⟩
  exact ⟨_,target (tip₀.fix _ l),tip₀.fix _ l⟩

theoremₛ compose (Z : M.Models ZF) (oj : M.IsOrdinal j) (ij : M.mem i j)
    (b₀ : Tip_d j v g) (c₀ : Tip_d i w h) (e : Rd_entry_d t w g) : Product_d f g h := by
  intro x y z m n
  rcases (tip₀.2 _ _).mp m with ⟨xi,rfl⟩|⟨rfl,rfl⟩
  · rw [← b₀.value Z (b₀.fix _ (oj.transitive _ ij _ xi)) n]
    exact c₀.fix _ xi
  exact b₀.value Z e n ▸ c₀.hit

end Tip_d

end InfinitaryCombinatorics.Jensen.MorassTwo

import MorassTwoUpperLimit

/-! # Smallness at continuous upper limits

Bound the actual selected codes, not equivalence classes. For a
fixed target row each earlier arrow yields at most one selected
code. Regularity now applies to the union indexed by the old rows.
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


namespace DirectUpper
variable (ctx : DirectUpper Z D N U H θ W K C)
include ctx

theoremₛ small_at (base : Base Z ω κ) (jh : M.mem j H)
    (old : Light_d (pairs Z) κ U j)
    (all : ∀ g, M.mem g P → CloseAt_d D U K C θ i j g) :
    Few_d (pairs Z) κ P := by
  by_cases ex : ∃ g, M.mem g P
  · obtain ⟨g,gp⟩ := ex
    obtain ⟨a,A,_,ci,l,_⟩ := all _ gp
    obtain ⟨_,_,cj⟩ := ctx.old.1.cell jh
    obtain ⟨X,fib,size⟩ := old _ _ cj _ l.1
    let ρ : Env M 5 := (⟨fun _ => D,fun _ => D⟩ : Env M 1)
      |>.push K |>.push C |>.push a |>.push θ
    let φ : BinarySchema 5 :=
      {code := closedₛ morassTwoSelectEnd_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read f y : φ.denote ρ f y ↔ SelectEnd_d D K C a θ f y :=
      readₛ morassTwoSelectEnd_sat_l Z.1 ..
    apply base.cover φ ρ size
    · intro f _ Y cut
      apply base.one
      intro y z hy hz
      exact ((read _ _).mp ((cut _).mp hy).2).unique
        ((read _ _).mp ((cut _).mp hz).2) Z ctx.sel
    intro y yp
    obtain ⟨_,_,f,src,⟨_,_,_,t,e⟩,v⟩ := all _ yp
    obtain ⟨rfl,_⟩ := ctx.old.1.eq (ctx.down jh l.1) ci src
    exact ⟨f,(fib f).mpr ((ctx.old.1.eq jh t cj).2 ▸ e),(read _ _).mpr v⟩
  exact base.one fun _ _ h _ => (ex ⟨_,h⟩).elim

theoremₛ small_family (base : Base Z ω κ) (hk : M.mem H κ)
    (old : ∀ j, M.mem j H → Light_d (pairs Z) κ U j)
    (all : ∀ g, M.mem g P → DirectMap_d D U K C H θ i g) :
    Few_d (pairs Z) κ P := by
  let ρ : Env M 6 := (⟨fun _ => D,fun _ => D⟩ : Env M 1)
    |>.push U |>.push K |>.push C |>.push θ |>.push i
  let φ : BinarySchema 6 :=
    {code := closedₛ morassTwoCloseAt_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read j y : φ.denote ρ j y ↔ CloseAt_d D U K C θ i j y :=
    readₛ morassTwoCloseAt_sat_l Z.1 ..
  apply base.cover φ ρ (few_mem Z hk)
  · intro j jh X cut
    exact ctx.small_at (i := i) base jh (old _ jh)
      fun _ x => (read _ _).mp ((cut _).mp x).2
  intro y yp
  obtain ⟨j,jh,q⟩ := all _ yp
  exact ⟨j,jh,(read _ _).mpr q⟩

theoremₛ lights (base : Base Z ω κ) (hk : M.mem H κ)
    (old : ∀ j, M.mem j H → Light_d (pairs Z) κ U j)
    (read : ∀ i g, Rd_entry_d i g F ↔ DirectMap_d D U K C H θ i g)
    (add : Append_d U H T θ F) (next : M.SuccessorOf L H) :
    ∀ j, M.mem j L → Light_d (pairs Z) κ T j := by
  intro j jl a A ca
  rcases pred_cases Z next jl with rfl|jh
  · obtain ⟨ea,eA⟩ := (add.2 _ _).mp ca
    subst a A
    intro i _
    obtain ⟨P,fib⟩ := fibre_ex Z F i
    exact ⟨P,fib,ctx.small_family (i := i) base hk old fun _ h =>
      (read _ _).mp ((fib _).mp h)⟩
  exact old _ jh _ _ ((add.1 _ jh _ _).mp ca)

end DirectUpper

end InfinitaryCombinatorics.Jensen.MorassTwo

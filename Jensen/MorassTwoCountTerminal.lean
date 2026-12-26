import MorassTwoTerminalKey
import MorassTwoUpperWidth

/-! # Counting distinct terminal actions

The count is internal to the model. Use regularity for the later
stage, the old upper leg, the target coordinate and its last
lower arrow. No bound on the ambient code space is required.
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


set_predicate KeyAt_d / morassTwoKeyAt_m (D U A θ i a j g y m) in M :=
  ⟪∃ e, TerminalKey_d(D,U,A,θ,i,a,j,g,y,e,m)⟫

set_predicate KeyOver_d / morassTwoKeyOver_m (D U A θ i a j g m) in M :=
  ⟪∃ y ∈ θ, KeyAt_d(D,U,A,θ,i,a,j,g,y,m)⟫

set_predicate KeyVia_d / morassTwoKeyVia_m (D U A θ i a j m) in M :=
  ⟪∃ g, KeyOver_d(D,U,A,θ,i,a,j,g,m)⟫

def DistinctActions (D a P : M.Domain) : Prop :=
  ∀ m n, M.mem m P → M.mem n P → Equal_d D a m n → m = n

theoremₛ DistinctActions.sub (h : DistinctActions D a P) (r : M.MemberSubset X P) :
    DistinctActions D a X :=
  fun _ _ m n => h _ _ (r _ m) (r _ n)

structure SmallAtlas (Z : M.Models ZF) (ω κ D N U H A θ : M.Domain) : Prop
    extends SourceAtlas Z D N U H A θ where
  base : Base Z ω κ
  tn : M.mem θ N
  hk : M.mem H κ
  tk : M.mem θ κ
  lower : Light_d (pairs Z) κ D θ
  upper : ∀ j, M.mem j H → Light_d (pairs Z) κ U j

namespace SmallAtlas
variable (ctx : SmallAtlas Z ω κ D N U H A θ)
include ctx

theoremₛ few_at (ci : Cell_d U i a B) (jh : M.mem j H) (yt : M.mem y θ)
    (apart : DistinctActions D a P)
    (all : ∀ m, M.mem m P → KeyAt_d D U A θ i a j g y m) : Few_d (pairs Z) κ P := by
  obtain ⟨_,_,c⟩ := ctx.old.cell ctx.tn
  obtain ⟨_,fib,few⟩ := ctx.lower _ _ c _ yt
  let ρ : Env M 9 := (⟨fun _ => D,fun _ => D⟩ : Env M 1)
    |>.push U |>.push A |>.push θ |>.push i |>.push a |>.push j |>.push g |>.push y
  let φ : BinarySchema 9 :=
    {code := closedₛ morassTwoTerminalKey_m
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read e m : φ.denote ρ e m ↔ TerminalKey_d D U A θ i a j g y e m :=
    readₛ morassTwoTerminalKey_sat_l Z.1 ..
  apply ctx.base.cover φ ρ few
  · intro e _ X cut
    apply ctx.base.one
    intro m n u v
    obtain ⟨mp,r⟩ := (cut _).mp u
    obtain ⟨np,s⟩ := (cut _).mp v
    exact apart m n mp np (ctx.same_key ctx.tn jh ci ((read _ _).mp r) ((read _ _).mp s))
  intro m mp
  obtain ⟨e,t⟩ := all _ mp
  exact ⟨e,(fib _).mpr (ctx.old.entry ctx.tn c t.arrow),(read _ _).mpr t⟩

theoremₛ few_over (ci : Cell_d U i a B) (jh : M.mem j H)
    (apart : DistinctActions D a P)
    (all : ∀ m, M.mem m P → KeyOver_d D U A θ i a j g m) : Few_d (pairs Z) κ P := by
  let ρ : Env M 8 := (⟨fun _ => D,fun _ => D⟩ : Env M 1)
    |>.push U |>.push A |>.push θ |>.push i |>.push a |>.push j |>.push g
  let φ : BinarySchema 8 :=
    {code := closedₛ morassTwoKeyAt_m
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest}
  have read y m : φ.denote ρ y m ↔ KeyAt_d D U A θ i a j g y m :=
    readₛ morassTwoKeyAt_sat_l Z.1 ..
  apply ctx.base.cover φ ρ (few_mem Z ctx.tk)
  · intro y yt X cut
    exact ctx.few_at (g := g) ci jh yt (apart.sub fun _ h => ((cut _).mp h).1)
      fun _ h => (read _ _).mp ((cut _).mp h).2
  intro m mp
  obtain ⟨y,yt,t⟩ := all _ mp
  exact ⟨y,yt,(read _ _).mpr t⟩

theoremₛ few_via (ci : Cell_d U i a B) (jh : M.mem j H)
    (apart : DistinctActions D a P)
    (all : ∀ m, M.mem m P → KeyVia_d D U A θ i a j m) : Few_d (pairs Z) κ P := by
  by_cases ex : ∃ m, M.mem m P
  · obtain ⟨_,mp⟩ := ex
    obtain ⟨_,_,_,_,t⟩ := all _ mp
    obtain ⟨_,_,c⟩ := ctx.data.1.1.cell jh
    obtain ⟨_,fib,few⟩ := ctx.upper _ jh _ _ c _ t.old.1
    let ρ : Env M 7 := (⟨fun _ => D,fun _ => D⟩ : Env M 1)
      |>.push U |>.push A |>.push θ |>.push i |>.push a |>.push j
    let φ : BinarySchema 7 :=
      {code := closedₛ morassTwoKeyOver_m
        (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
        (.bound 2) (.bound 1) .newest}
    have read g m : φ.denote ρ g m ↔ KeyOver_d D U A θ i a j g m :=
      readₛ morassTwoKeyOver_sat_l Z.1 ..
    apply ctx.base.cover φ ρ few
    · intro g _ X cut
      exact ctx.few_over (g := g) ci jh (apart.sub fun _ h => ((cut _).mp h).1)
        fun _ h => (read _ _).mp ((cut _).mp h).2
    intro m mu
    obtain ⟨g,h⟩ := all _ mu
    refine ⟨g,(fib _).mpr ?_,(read _ _).mpr h⟩
    obtain ⟨_,_,_,k⟩ := h
    obtain ⟨_,_,_,d,l⟩ := k.old
    exact (ctx.data.1.1.eq jh d c).2 ▸ l
  exact ctx.base.one fun _ _ h _ => (ex ⟨_,h⟩).elim

theoremₛ few (ci : Cell_d U i a B) (apart : DistinctActions D a P)
    (all : ∀ m, M.mem m P → Terminal_d D U A H θ i a m) : Few_d (pairs Z) κ P := by
  let ρ : Env M 6 := (⟨fun _ => D,fun _ => D⟩ : Env M 1)
    |>.push U |>.push A |>.push θ |>.push i |>.push a
  let φ : BinarySchema 6 :=
    {code := closedₛ morassTwoKeyVia_m
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest}
  have read j m : φ.denote ρ j m ↔ KeyVia_d D U A θ i a j m :=
    readₛ morassTwoKeyVia_sat_l Z.1 ..
  apply ctx.base.cover φ ρ (few_mem Z ctx.hk)
  · intro j jh X cut
    exact ctx.few_via ci jh (apart.sub fun _ h => ((cut _).mp h).1)
      fun _ h => (read _ _).mp ((cut _).mp h).2
  intro m mp
  obtain ⟨j,jh,t⟩ := ctx.key ci (all _ mp)
  exact ⟨j,jh,(read _ _).mpr t⟩

end SmallAtlas

end InfinitaryCombinatorics.Jensen.MorassTwo

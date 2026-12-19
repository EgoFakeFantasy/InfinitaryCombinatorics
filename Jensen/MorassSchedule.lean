import MorassRecursion

/-! # A single narrow diagram of any height up to κ

Every step of the recursion is checked against the actual common
diagram. At every potential first failure there is an admissible row,
so no default value ever occurs.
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

set_predicate Realized_d / realizedRow_m (κ R S D h) in M :=
  ⟪∃ w A, Cell_d(D,h,w,A) ∧ Selected_d(κ,R,S,D,h,w,A)⟫

namespace Schedule
variable (run : Schedule Z κ R S D l)
include run

theoremₛ unique (b : Cell_d D j w A) (c : Cell_d D j v B) :
    w = v ∧ A = B := by
  obtain ⟨x,e,m⟩ := b
  obtain ⟨y,f,n⟩ := c
  obtain rfl := run.fn.2 j x y e f
  exact kpair_injective_l M m n

theoremₛ assemble (o : M.IsOrdinal h)
    (done : ∀ j, M.mem j h → Realized_d κ R S D j) :
    Stage Z D h ∧ NarrowLevels_d D h κ ∧ Inclusions_d D h ∧ Policy_d R D h := by
  have good {j w A} (jh : M.mem j h) (c : Cell_d D j w A) : GoodRow_d κ R D j w A := by
    obtain ⟨_,_,a,r⟩ := done j jh
    obtain ⟨rfl,rfl⟩ := run.unique a c
    exact r.1
  refine ⟨⟨o,⟨?_,fun _ _ _ _ _ _ b c => run.unique b c⟩,fun _ jh _ _ c => (good jh c).2.1⟩,
    fun _ jh _ _ c => (good jh c).1,fun _ jh _ _ c => (good jh c).2.2.1,?_⟩
  · intro j jh
    obtain ⟨_,_,c,_⟩ := done j jh
    exact ⟨_,_,c⟩
  intro j jh i s u B b
  obtain ⟨_,_,c,r⟩ := done j jh
  obtain ⟨d,g,a,m,n⟩ := r.1.2.2.2 i s u B b
  exact ⟨d,g,a,⟨s.predecessor_mem,_,_,c,m⟩,n⟩

theoremₛ all_rows (base : Base Z ω κ) : ∀ j, M.mem j l → Realized_d κ R S D j := by
  apply Classical.byContradiction
  intro fail
  obtainₛ X, read := ⟪j ∈ l | ¬ Realized_d(κ,R,S,D,j)⟫
  have ex : ∃ j, M.mem j X := Classical.byContradiction fun n =>
    fail fun j jl => Classical.byContradiction fun bad => n ⟨j,(read _).mpr ⟨jl,bad⟩⟩
  obtain ⟨h,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ex
  obtain ⟨hl,no⟩ := (read h).mp m
  obtain ⟨ctx,width,inc,_⟩ := run.assemble (run.ord.mem hl) fun j jh =>
    Classical.byContradiction fun n =>
      min j ((read j).mpr ⟨run.ord.transitive _ hl _ jh,n⟩) jh
  have bad := fun r => no (run.step hl ctx width r)
  have ne : ∃ i, M.mem i h := Classical.byContradiction fun empty =>
    bad (first_row D h base (fun i ih => empty ⟨i,ih⟩) R)
  obtain ⟨i,ih⟩ := ne
  rcases limit_or_next Z ctx.ord ih with lim|⟨k,s⟩
  · have limCtx : Limit Z D h := ⟨ctx,lim⟩
    exact bad (limCtx.direct_row base (run.sub _ hl) width inc R)
  exact bad (ctx.next_row base s width inc R)

end Schedule

theoremₛ Base.lower_diagram (base : Base Z ω κ) (R S : M.Domain) (o : M.IsOrdinal l)
    (sub : M.MemberSubset l κ) :
    ∃ D, Stage Z D l ∧ NarrowLevels_d D l κ ∧ Inclusions_d D l ∧ Policy_d R D l ∧
      ∀ j, M.mem j l → Realized_d κ R S D j := by
  obtain ⟨D,run⟩ := base.schedule R S o sub
  have all := run.all_rows base
  obtain ⟨ctx,width,inc,p⟩ := run.assemble o all
  exact ⟨D,ctx,width,inc,p,all⟩

end InfinitaryCombinatorics.Jensen.Morass

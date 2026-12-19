import MorassGapRoom

/-! # Carrying all visible marks through the appended row

Once a gate hits the rank of a path, the very same gate must take
each shadow visible there to its own rank. This allows many marks
to be prescribed at once.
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

set_predicate Carries_d / carries_m (D P T A) in M :=
  ⟪∀ q ∈ P, ∀ i x, rd_entry0_sat_l(i,x,q) →
    ∃ f, rd_entry0_sat_l(i,f,A) ∧ ∀ p ∈ P, ∀ y z,
      Shadow_d(D,p,q,i,y) → rd_entry0_sat_l(p,z,T) → rd_entry0_sat_l(y,z,f)⟫

theoremₛ Gate_d.transport (gate : Gate_d D h P T w i f)
    (ctx : Numbered Z D h P T w)
    (ix : Rd_entry_d i x q) (qv : Rd_entry_d q v T) (xv : Rd_entry_d x v f)
    (d : Shadow_d D p q i y) (pz : Rd_entry_d p z T) : Rd_entry_d y z f := by
  obtain ⟨j,r,g,a⟩ := gate
  obtain ⟨b,t,xb,s,tv⟩ := a.read xv
  have eq := ctx.inj tv qv
  subst t
  have hp := ctx.path (ctx.member pz)
  have hq := ctx.path (ctx.member qv)
  obtain ⟨l,jl⟩ := hp.get a.jh
  have e := d.lift ctx.toStage hq ix jl s.entry a.map xb
  have c := (d.later ctx.toStage hp hq a.map.1 jl).chain s ctx.toStage hq (ctx.path a.mq)
  exact a.val ctx ⟨l,p,e,c,pz⟩

theoremₛ Extension.carries (ctx : Extension Z D h P T w)
    (read : ∀ i f, Rd_entry_d i f A ↔ Gate_d D h P T w i f) :
    Carries_d D P T A := by
  intro q mq i x ix
  obtain ⟨v,qv⟩ := ctx.image mq
  obtain ⟨f,g,xv⟩ := ctx.hit ix qv
  exact ⟨f,(read _ _).mpr g,fun _ _ _ _ a b => g.transport ctx.toNumbered ix qv xv a b⟩

theoremₛ Chain_d.intermediate (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (size : Few_d (pairs Z) κ Q)
    (ord : OrderedMarks_d D Q) (stable : StableMarks_d D h Q)
    (jumps : CofinalJumps_d D h Q) (s : M.SuccessorOf l h) :
    ∃ E w A P T, Append_d D h E w A ∧ Stage Z E l ∧ NarrowLevels_d E l κ ∧
      Closure_d D h Q P ∧ Enumeration_d D P T w ∧ Carries_d D P T A := by
  obtain ⟨P,c⟩ := closure_ex Z D h Q
  have line := c.stable_line ctx chain ord stable
  obtain ⟨T,w,b⟩ := line.enumerate
  have wk := b.small_width base hk width size (c.sub chain) fun p mp => ((c p).mp mp).2
  have ext : Extension Z D h P T w := ⟨b,c.jump_room ctx chain jumps⟩
  obtain ⟨A,row,read⟩ := ext.build
  obtain ⟨E,a⟩ := append_row Z D h w A
  refine ⟨E,w,A,P,T,a,a.stage ctx.toStage row s,?_,c,
    ⟨b.fn,fun _ m => b.preimage m,fun _ _ _ m n => b.inj m n,
      fun _ _ _ _ m n => b.order m n⟩,ext.carries read⟩
  intro j jl u B d
  rcases pred_cases Z s jl with rfl|jh
  · exact ((a.2 _ _).mp d).1.symm ▸ wk
  exact width _ jh _ _ ((a.1 _ jh _ _).mp d)

end InfinitaryCombinatorics.Jensen.Morass

import MorassTraceAgreement

/-! # The companion at a bounded trace

Collapse the full enlargement. Every layer below the supremum is
fixed pointwise. Two-way comparison factorization supplies the
new endpoint, with the original smaller seed.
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

theoremₛ Enlargement.move_to_trace
    (big : Enlargement Z ω T A κ β U L B W E s p i X r κ Y)
    (read : Slice_d β Y δ) (sm : SmallLimit_d (pairs Z) ω κ δ) :
    ∃ Q, Crossing_d (pairs Z) ω A κ δ i Q ∧
      ∀ x, M.mem x δ ∧ M.mem x Q ↔ M.mem x β ∧ M.mem x X := by
  have arc := big.arc
  have loc := big.loc
  have full := big.full read sm
  have cl := big.hull.2.1.2.2.2
  obtain ⟨V,N,D,R,F,t,j,l,_,st,red⟩ :=
    arc.hierarchy.collapse loc.1 (loc.2.2.2.1.trans big.seg) big.hull.1 cl.1 cl.2
  have dst := arc.good l
  have iso := red.sy.iso
  obtain ⟨m,cp⟩ := copy_ex Z iso big.hull.2.1.2.1
  have cc : Condensed Z ω U B W r κ p Y κ V D R t m j :=
    ⟨big.src.cut big.seg.1,dst.toBasis.cut st.1,big.kl,sub_id _,big.hull,
      fun _ m _ => m,red.sy,red.base,dst.tr,cp⟩
  have fix := fixes_transitive Z iso dst.tr sm.2.1.transitive read.right
  have tr : OrdinalTrace_d j V β δ := by
    refine ⟨fix.copy.right iso,?_⟩
    intro x y e
    constructor
    · intro xb
      have xd := (read _).mpr ⟨xb,(iso.function.bound_l e).1⟩
      exact (Transitions.value_unique iso.function (fix _ xd) e) ▸ xd
    intro yd
    obtain rfl := iso.injective _ _ _ e (fix _ yd)
    exact read.left _ yd
  have gen := cc.standard red.order big.seg.1 big.std
  have ku := big.std.1.2.2.1.1
  have guard := full.2.2.2.2.guard cc.src big.hull.1 ku
  have v := guard.recognize arc.hierarchy cc ku big.ky tr full.2.2.2.1 l st gen.1
  obtain ⟨Q,xq⟩ := copy_ex Z iso big.sub
  have d := (full.factor cc ku tr (big.kl.1.transitive _ big.ik) xq).mp big.small
  have trace x : M.mem x δ ∧ M.mem x Q ↔ M.mem x β ∧ M.mem x X := by
    constructor
    · rintro ⟨xd,m⟩
      exact ⟨read.left _ xd,(xq.at_edge iso (fix _ xd)).mpr m⟩
    rintro ⟨xb,m⟩
    have xd := (read _).mpr ⟨xb,big.sub _ m⟩
    exact ⟨xd,(xq.at_edge iso (fix _ xd)).mp m⟩
  refine ⟨Q,⟨?_,_,_,_,_,_,_,_,v,gen,d⟩,trace⟩
  apply big.visit.1.agreement arc loc.1 (sub_comp read.left loc.2.1) read.left sm trace
  intro η hd G C u
  obtain ⟨gy,sub⟩ := big.contains_carrier read sm.2.1 hd u
  obtain ⟨gg,id'⟩ := fixed_carrier Z iso dst.tr gy (u.tr arc.hw) sub
  exact ⟨xq.at_edge iso gg,fun _ m => xq.at_edge iso (id' _ m)⟩

theoremₛ Crossing_d.companion (h : Crossing_d (pairs Z) ω A κ β i X)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω κ β)
    (wk : M.mem ω κ) (kl : M.IsLimitOrdinal κ) (ik : M.mem i κ) (il : M.IsLimitOrdinal i)
    (bounded : ¬ CofinalTrace_d β X) :
    ∃ δ, M.mem δ β ∧ SmallLimit_d (pairs Z) ω κ δ ∧ TraceSup_d β X δ ∧
      ∃ Q, Crossing_d (pairs Z) ω A κ δ i Q ∧
        ∀ x, M.mem x δ ∧ M.mem x Q ↔ M.mem x β ∧ M.mem x X := by
  obtain ⟨U,L,B,W,E,s,p,l,d,a⟩ := h.2
  obtain ⟨r,reach⟩ := reach_ex Z W s X
  have src := (arc.good l.1).toBasis.cut l.2.2.2.1.1
  have op := a.open_reach arc l d sm ik il reach
  have gen := d.1.2.2.1
  obtain ⟨Y,g⟩ := (src.cut (reach.seg src.ord).1).hull gen.1 gen.2.1 gen.2.1
  have big : Enlargement Z ω T A κ β U L B W E s p i X r κ Y :=
    ⟨arc,sm,wk,kl,l,d,h,ik,reach,op,kl.1.transitive _ ik,sub_id _,g⟩
  obtain ⟨δ,db,sup',sd,read⟩ := big.limit bounded
  exact ⟨δ,db,sd,sup',big.move_to_trace read sd⟩

end InfinitaryCombinatorics.Jensen.Morass

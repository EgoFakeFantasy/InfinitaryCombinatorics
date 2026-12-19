import MorassCanonicalRead

/-! # Factor maps inherit the canonical readings

The ambient label disappears from the conclusion. This is what lets two
factors landing at a single coordinate be compared even when that
coordinate came from two different ordinal charts.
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

namespace TraceRead_d

theoremₛ factor (src : TraceRead_d (pairs Z) ω κ i F) (dst : TraceRead_d (pairs Z) ω κ j H)
    (hw : M.IsOmega ω) (a : Arrow_d u θ F) (b : Arrow_d v θ H)
    (c : Arrow_d s v f) (so : M.IsOrdinal s) (vo : M.IsOrdinal v) (p : Product_d f H F) :
    TraceRead_d (pairs Z) ω j i f := by
  intro x z xz
  obtain ⟨t,zt⟩ := b.get (c.fn.bound_l xz).2
  have xt := p _ _ _ xz zt
  obtain ⟨l,g,prior,first,read⟩ := src x t xt
  obtain ⟨l',h,later,last,view⟩ := dst z t zt
  obtain rfl := prior.unique later hw
  refine ⟨h,g,last,first,?_⟩
  intro d dz y dy
  obtain ⟨r,dr⟩ := b.get (vo.transitive _ (b.fn.bound_l zt).1 _ dz)
  have rt := (b.strict dr zt).mp dz
  obtain ⟨w,_,rw⟩ := prior.inj.1.2.2 _ rt
  have e := (view r rt w rw).2 _ dr
  obtain rfl := Transitions.value_unique (fn0_of_function_l (ZF.modelsKP Z) last.inj.1) e dy
  obtain ⟨range,values⟩ := read r rt w rw
  refine ⟨⟨?_,?_⟩,fun m md => values m (p _ _ _ md dr)⟩
  · intro wi
    obtain ⟨m,mr⟩ := range.mp wi
    have mx := (a.strict mr xt).mpr rt
    obtain ⟨n,mn⟩ := c.get (so.transitive _ (c.fn.bound_l xz).1 _ mx)
    obtain ⟨q,nq⟩ := b.get (c.fn.bound_l mn).2
    obtain rfl := a.eq mr (p _ _ _ mn nq)
    exact ⟨m,b.inj Z vo nq dr ▸ mn⟩
  rintro ⟨m,md⟩
  exact range.mpr ⟨m,p _ _ _ md dr⟩

theoremₛ range_iff (src : TraceRead_d (pairs Z) ω j i f)
    (dst : TraceRead_d (pairs Z) ω j i g) (hw : M.IsOmega ω)
    (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z g) (bz : M.mem b z) :
    (∃ a, Rd_entry_d a b f) ↔ ∃ a, Rd_entry_d a b g := by
  obtain ⟨l,_,prior,_,read⟩ := src x z xz
  obtain ⟨h,_,later,_,view⟩ := dst y z yz
  obtain rfl := prior.unique later hw
  obtain ⟨w,_,e⟩ := prior.inj.1.2.2 _ bz
  exact (read b bz w e).1.symm.trans (view b bz w e).1

end TraceRead_d

end InfinitaryCombinatorics.Jensen.Morass

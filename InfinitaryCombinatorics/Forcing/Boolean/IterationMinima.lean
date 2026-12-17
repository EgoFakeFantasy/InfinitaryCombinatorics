import InfinitaryCombinatorics.Forcing.Boolean.IterationRead

/-! Interpret the internal least-size assertions in the common API.
Lower bounds in the iteration library negate a competing family. The
Boolean vocabulary asks for an explicit counterexample to each family. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w κ : M.Domain}
  (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
include Z hw

theoremₛ unbounded_iff (X : M.Domain) :
    Unbounded_d pairs w X ↔ UnboundedFamily pairs w X := by
  constructor
  · rintro ⟨fn,h⟩
    refine ⟨fn,fun g hg => ?_⟩
    obtain_dep ⟨f,hf,n⟩ := h g hg
    exact ⟨f,hf,fun l => n ((leStar_iff Z hw (fn f hf) hg).mpr l)⟩
  rintro ⟨fn,h⟩
  refine ⟨fn,fun g hg => ?_⟩
  obtain_dep ⟨f,hf,n⟩ := h g hg
  exact ⟨f,hf,fun l => n ((leStar_iff Z hw (fn f hf) hg).mp l)⟩

theoremₛ dominating_iff (X : M.Domain) :
    Dominating_d pairs w X ↔ DominatingFamily pairs w X := by
  constructor
  · rintro ⟨fn,h⟩
    refine ⟨fn,fun f hf => ?_⟩
    obtain_dep ⟨g,hg,l⟩ := h f hf
    exact ⟨g,hg,(leStar_iff Z hw hf (fn g hg)).mp l⟩
  rintro ⟨fn,h⟩
  refine ⟨fn,fun f hf => ?_⟩
  obtain_dep ⟨g,hg,l⟩ := h f hf
  exact ⟨g,hg,(leStar_iff Z hw hf (fn g hg)).mpr l⟩

theoremₛ splitting_iff (X : M.Domain) :
    Splitting_d M w X ↔ SplittingFamily M w X := by
  constructor
  · rintro ⟨sub,h⟩
    refine ⟨sub,fun y hy inf => ?_⟩
    obtain_dep ⟨s,hs,cut⟩ := h y hy ((large_iff Z hw hy).mpr inf)
    exact ⟨s,hs,(cuts_iff Z hw hy).mp cut⟩
  rintro ⟨sub,h⟩
  refine ⟨sub,fun y hy inf => ?_⟩
  obtain_dep ⟨s,hs,cut⟩ := h y hy ((large_iff Z hw hy).mp inf)
  exact ⟨s,hs,(cuts_iff Z hw hy).mpr cut⟩

theoremₛ reaping_iff (X : M.Domain) :
    Reaping_d M w X ↔ ReapingFamily M w X := by
  constructor
  · rintro ⟨inf,h⟩
    refine ⟨fun x hx => ⟨(inf x hx).1,(large_iff Z hw (inf x hx).1).mp (inf x hx).2⟩,?_⟩
    intro s hs
    obtain_dep ⟨x,hx,n⟩ := h s hs
    exact ⟨x,hx,fun l => n ((cuts_iff Z hw (inf x hx).1).mpr l)⟩
  rintro ⟨inf,h⟩
  refine ⟨fun x hx => ⟨(inf x hx).1,(large_iff Z hw (inf x hx).1).mpr (inf x hx).2⟩,?_⟩
  intro s hs
  obtain_dep ⟨x,hx,n⟩ := h s hs
  exact ⟨x,hx,fun l => n ((cuts_iff Z hw (inf x hx).1).mp l)⟩

theoremₛ bound_at (h : UnbLeast_d pairs w κ) : BoundAt_d pairs w κ := by
  obtain_dep ⟨card,⟨A,size,good⟩,low⟩ := (read_least pairs w κ).2.1.mp h
  refine ⟨card,⟨A,size,(unbounded_iff Z hw A).mpr good⟩,?_⟩
  intro μ lt X cap fn
  by_contra bad
  apply low μ lt X cap
  apply (unbounded_iff Z hw X).mp
  refine ⟨fn,fun g hg => ?_⟩
  by_contra no
  exact bad ⟨g,hg,fun f hf => Classical.byContradiction fun n => no ⟨f,hf,n⟩⟩

theoremₛ dom_at (h : DomLeast_d pairs w κ) : DomAt_d pairs w κ := by
  obtain_dep ⟨card,⟨A,size,good⟩,low⟩ := (read_least pairs w κ).1.mp h
  refine ⟨card,⟨A,size,(dominating_iff Z hw A).mpr good⟩,?_⟩
  intro μ lt X cap fn
  by_contra bad
  apply low μ lt X cap
  apply (dominating_iff Z hw X).mp
  refine ⟨fn,fun f hf => ?_⟩
  by_contra no
  exact bad ⟨f,hf,fun g hg l => no ⟨g,hg,l⟩⟩

theoremₛ split_at (h : SplitLeast_d pairs w κ) : SplitAt_d pairs w κ := by
  obtain_dep ⟨card,⟨A,size,good⟩,low⟩ := (read_least pairs w κ).2.2.mp h
  exact ⟨card,⟨A,size,(splitting_iff Z hw A).mpr good⟩,
    fun μ lt X cap split => low μ lt X cap ((splitting_iff Z hw X).mp split)⟩

theoremₛ reaping_at (h : ReapLeast_d pairs w κ) : ReapingAt_d pairs w κ := by
  obtain_dep ⟨card,⟨A,size,good⟩,low⟩ := h
  refine ⟨card,⟨A,size,(reaping_iff Z hw A).mpr good⟩,?_⟩
  intro μ lt X cap inf
  by_contra bad
  apply low μ lt X cap
  apply (reaping_iff Z hw X).mp
  refine ⟨inf,fun s hs => ?_⟩
  by_contra no
  exact bad ⟨s,hs,fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩⟩

end Iteration
end InfinitaryCombinatorics.Forcing.Boolean

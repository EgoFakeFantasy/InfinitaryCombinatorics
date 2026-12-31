import BlockTests
import FrechetLinked

/-! Countable ground exceptions for each interval name over a σ-Fréchet-linked order. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

open Bounding
section
variable (M : Structure.{u})

set_predicate Miss_d / miss_m (w H c x q) in M :=
  ⟪∃ i ∈ w, ∃ j, mark_sat_l(H,i,j,q) ∧ ¬ hits_sat_l(c,x,i,j)⟫

set_predicate Trapped_d / trapped_m (w D V H c A x) in M :=
  ⟪∃ p ∈ A, ∀ q ∈ D, entry_sat_l(q,p,V) → ¬ Miss_d(w,H,c,x,q)⟫

private set_predicate TrapFibre_d / trapFibre_m (w X D V H c A Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ X ∧ Trapped_d(w,D,V,H,c,A,x)⟫

end

/-- Within one linked piece each coordinate has a common upper bound
on a possible reading. Hence all members for which this piece can force
a hit at every coordinate pass the same ground interval test. -/
theoremₛ piece (hw : M.IsOmega w) (T : Table M w D V H) (linked : Frechet.Linked_d pairs w D V A)
    (trap : ∀ x, M.mem x Y → Trapped_d M w D V H c A x) : Defect_d M w c Y := by
  intro i hi
  obtain_dep ⟨n,hn,cap⟩ := Frechet.ceiling Z T linked hi
  refine ⟨n,hn,fun x hx => ?_⟩
  obtain_dep ⟨p,hp,no⟩ := trap x hx
  obtain_dep ⟨q,hq,qp,j,jn,mark⟩ := cap p hp
  have hit : Hits_d M c x i j :=
    Classical.byContradiction fun miss => no q hq qp ⟨i,hi,j,mark,miss⟩
  obtain_dep ⟨a,aj,ia,color⟩ := hit
  exact ⟨a,((hw.isOrdinal kp).mem hn).transitive j jn a aj,ia,color⟩

/-- The exceptional set is constructed in the ground before choosing
a generic, uniformly for all possible readings of this table. -/
theoremₛ trapped (hw : M.IsOmega w) (thin : Thin_d pairs w X) (hc : M.mem c w)
    (T : Table M w D V H) (sigma : Frechet.Sigma_d pairs w D V) :
    ∃ S, M.CardinalLessOrEqual pairs S w ∧
      ∀ x, M.mem x X → Trapped_d M w D V H c D x → M.mem x S := by
  obtain_dep ⟨C,count,cover,linked⟩ := sigma
  obtainₛ S,mem := ⟪x ∈ X | trapped_sat_l(w,D,V,H,c,D,x)⟫
  refine ⟨S,?_,fun x hx hit => (mem x).mpr ⟨hx,hit⟩⟩
  obtainₛ P,py := ⟪𝒫(X)⟫
  obtainₛ F,fn,law := ⟪A ∈ C ↦ Y ∈ P | trapFibre_sat_l(w,X,D,V,H,c,A,Y)⟫ using pairs
  case total =>
    intro A _
    obtainₛ Y,test := ⟪x ∈ X | trapped_sat_l(w,D,V,H,c,A,x)⟫
    exact ⟨Y,test⟩
  case unique =>
    intro A _ B L one two
    exact Z.1.eq_of_same_members B L (fun x => (one x).trans (two x).symm)
  case bound =>
    intro A Y _ test
    exact (py Y).mpr (fun x hx => ((test x).mp hx).1)
  apply countable_cover Z hw count fn
  · intro A Y ay
    obtain ⟨ha,test⟩ := (law A Y).mp ay
    exact thin c hc Y (fun x hx => ((test x).mp hx).1)
      (piece Z hw T (linked A ha) (fun x hx => ((test x).mp hx).2))
  intro x hx
  obtain_dep ⟨hxX,p,hp,ok⟩ := (mem x).mp hx
  obtain_dep ⟨A,ha,pa⟩ := cover p hp
  obtain_dep ⟨Y,_,ay⟩ := fn.2.2 A ha
  exact ⟨A,Y,ay,(((law A Y).mp ay).2 x).mpr ⟨hxX,p,pa,ok⟩⟩

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport

import MorassClosedSegment
import MorassBoundedCharts
import MorassPatches

/-! # Keeping points with cofinal predecessors below them

An admissible set of marks has this property at every point strictly
below a mark. Take the union of all admissible sets. It is closed under
adding any point whose strict predecessors already pass the test.
The top point of a row is deliberately exempt.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Frequent_d / frequentMark_m (ω D j y) in M using I :=
  ⟪∀ l ∈ j, ∃ i ∈ j, l ∈ i ∧
    ∃ x f, rd_entry0_sat_l(i,x,D) ∧ Segment_d(ω,i,x,j,y,f)⟫

set_predicate AdmissibleMark_d / admissibleMark_m (ω Q D j y) in M using I :=
  ⟪(∃ t, Places_d(Q,t,j,y)) ∧ ∀ z ∈ y, Frequent_d(ω,D,j,z)⟫

set_predicate Viable_d / viableMarks_m (ω Q D) in M using I :=
  ⟪∀ j y, rd_entry0_sat_l(j,y,D) → AdmissibleMark_d(ω,Q,D,j,y)⟫

set_predicate MaxMarks_d / maxMarks_m (ω Q D) in M using I :=
  ⟪∀ j y, rd_entry0_sat_l(j,y,D) ↔ ∃ A, Viable_d(ω,Q,A) ∧ rd_entry0_sat_l(j,y,A)⟫

end

theoremₛ Places_d.bounds (r : OrdinalFamily_d κ θ Q) (o : M.IsOrdinal κ)
    (m : Places_d Q t j y) : M.mem j κ ∧ M.mem y κ ∧ M.mem t θ := by
  obtain ⟨_,p,e⟩ := m
  obtain ⟨jk,_,_,_,uk,a,_⟩ := r.2.2 _ _ p
  have b := a.fn.bound_l e
  exact ⟨jk,o.transitive _ uk _ b.1,b.2⟩

theoremₛ max_marks (Z : M.Models ZF) (o : M.IsOrdinal κ)
    (r : OrdinalFamily_d κ θ Q) (ω : M.Domain) :
    ∃ D, MaxMarks_d (pairs Z) ω Q D := by
  let I := pairs Z
  obtainₛ D, _rel, read := ⟪j, y ∈ κ | ∃ A, Viable_d(ω,Q,A) ∧ rd_entry0_sat_l(j,y,A)⟫ using I
  refine ⟨D,fun j y => ⟨fun m => ((read _ _).mp m).2.2,?_⟩⟩
  rintro ⟨A,h,m⟩
  obtain ⟨_,p⟩ := (h _ _ m).1
  obtain ⟨jk,yk,_⟩ := p.bounds r o
  exact (read _ _).mpr ⟨jk,yk,A,h,m⟩

theoremₛ AdmissibleMark_d.mono (m : AdmissibleMark_d (pairs Z) ω Q D j y)
    (sub : ∀ i x, Rd_entry_d i x D → Rd_entry_d i x E) :
    AdmissibleMark_d (pairs Z) ω Q E j y := by
  refine ⟨m.1,?_⟩
  intro z zy l lj
  obtain ⟨i,ij,li,x,f,n,p⟩ := m.2 z zy l lj
  exact ⟨i,ij,li,x,f,sub _ _ n,p⟩

namespace MaxMarks_d

theoremₛ viable (h : MaxMarks_d (pairs Z) ω Q D) : Viable_d (pairs Z) ω Q D := by
  intro j y m
  obtain ⟨A,a,n⟩ := (h _ _).mp m
  exact (a j y n).mono fun i x e => (h i x).mpr ⟨A,a,e⟩

theoremₛ insert (h : MaxMarks_d (pairs Z) ω Q D)
    (m : AdmissibleMark_d (pairs Z) ω Q D j y) : Rd_entry_d j y D := by
  obtain ⟨p,k⟩ := (pairs Z).total j y
  obtainₛ E, read := ⟪D ∪ {p}⟫
  have sub : ∀ i x, Rd_entry_d i x D → Rd_entry_d i x E := by
    rintro i x ⟨w,l,n⟩
    exact ⟨w,l,(read _).mpr (.inl n)⟩
  apply (h _ _).mpr
  refine ⟨E,?_,p,k,(read _).mpr (.inr rfl)⟩
  rintro i x ⟨w,l,n⟩
  rcases (read _).mp n with d|rfl
  · exact (h.viable _ _ ⟨w,l,d⟩).mono sub
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
  exact m.mono sub

theoremₛ downward (h : MaxMarks_d (pairs Z) ω Q D) (o : M.IsOrdinal κ)
    (r : OrdinalFamily_d κ θ Q) (m : Rd_entry_d j y D) (zy : M.mem z y) :
    Rd_entry_d j z D := by
  obtain ⟨⟨_,_,n,e⟩,p⟩ := h.viable _ _ m
  obtain ⟨_,_,_,_,uk,a,_⟩ := r.2.2 _ _ n
  have yu := (a.fn.bound_l e).1
  have uo := o.mem uk
  obtain ⟨t,d⟩ := a.get (uo.transitive _ yu _ zy)
  exact h.insert ⟨⟨t,_,n,d⟩,fun x xz => p _ ((uo.mem yu).transitive _ zy _ xz)⟩

end MaxMarks_d

end InfinitaryCombinatorics.Jensen.Morass

import Formalizations.UniversalNull.PrefixStabilizer
import FiniteSeparation

/-! A finite family of disjoint source cylinders and a tuple of
points in the remainders of their respective cells. One threshold works
at every later common depth. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

section
variable (M : Structure.{u})
set_predicate Layout_d / layout_m (P n N C) in M :=
  ⟪(∀ c ∈ C, ∃ k ∈ N, ∃ i ∈ N, ∃ a, tile_sat_l(c,k,i,a) ∧ n ⊆ i) ∧
    ∀ c ∈ C, ∀ d ∈ C, ∀ k, ∀ x ∈ P, covers_sat_l(c,k,x) → covers_sat_l(d,k,x) →
      Formula.satisfies_extensionalEq_iff_eq(c,d)⟫

set_predicate Arrow_d / arrow_m (C E m c d) in M :=
  ⟪c ∈ C ∧ ∃ k i a y, tile_sat_l(c,k,i,a) ∧ entry_sat_l(c,y,E) ∧ tile_sat_l(d,k,m,y)⟫
end

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Targets_d / targets_m (P n C E) in M using K₀ :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(E,C,P) ∧ ∀ c ∈ C, ∀ k i a y,
    tile_sat_l(c,k,i,a) → entry_sat_l(c,y,E) →
      CantorMass.agree_sat_l(n,a,y) ∧ ∀ d ∈ C, ¬ covers_sat_l(d,k,y)⟫

include Z in
theoremₛ tile_eq (ct : Tile_d M c k i a) (dt : Tile_d M d k i a) : c = d := by
  obtain_dep ⟨v,cv,va⟩ := ct
  obtain_dep ⟨u,du,ua⟩ := dt
  exact (pairs).unique cv ((pairs).unique ua va ▸ du)

theoremₛ arrows (hw : M.IsOmega w) (hN : M.mem N w) (hm : M.mem m w)
    (layout : Layout_d M P n N C) (target : Targets_d pairs P n C E) :
    ∃ H, ∀ c d, ent c d H ↔ Arrow_d M C E m c d ∨ Arrow_d M C E m d c := by
  obtainₛ I,wp := ⟪w × P⟫ using pairs
  obtainₛ J,wi := ⟪w × I⟫ using pairs
  obtainₛ K,un := ⟪C ∪ J⟫
  obtainₛ H,rel,read := ⟪c,d ∈ K | arrow_sat_l(C,E,m,c,d) ∨ arrow_sat_l(C,E,m,d,c)⟫ using pairs
  have bounded c d (cd : Arrow_d M C E m c d) : M.mem c K ∧ M.mem d K := by
    obtain_dep ⟨hc,k,i,a,y,ct,cy,u,du,uy⟩ := cd
    obtain_dep ⟨l,hl,j,_,b,t,_⟩ := layout.1 c hc
    obtain ⟨rfl,rfl,rfl⟩ := tile_unique ct t
    have hu := (wp u).mpr ⟨m,hm,y,target.1.1.output_mem_of_pairMember cy,uy⟩
    exact ⟨(un c).mpr (.inl hc),(un d).mpr (.inr ((wi d).mpr
      ⟨k,(hw.isOrdinal kp).transitive N hN k hl,u,hu,du⟩))⟩
  refine ⟨H,fun c d => (read c d).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro (cd|dc)
  · exact ⟨(bounded c d cd).1,(bounded c d cd).2,.inl cd⟩
  exact ⟨(bounded d c dc).2,(bounded d c dc).1,.inr dc⟩

theoremₛ target_depth (hw : M.IsOmega w) (power : pow P w) (hN : M.mem N w)
    (fin : Finite_d pairs w C) (target : Targets_d pairs P n C E) :
    ∃ j, M.mem j w ∧ M.MemberSubset N j ∧
      ∀ m, M.MemberSubset j m → ∀ c d x y, ent c x E → ent d y E →
        CantorMass.Agree_d M m x y → c = d := by
  obtain_dep ⟨i,hi,dist⟩ := Centered.distinguish Z hw power target.1 (fun _ h => h) fin
  obtain_dep ⟨j,hj,nj,ij⟩ := join_nat Z hw hN hi
  exact ⟨j,hj,nj,fun m jm c d x y cx dy eq => dist c d x y
    (target.1.1.input_mem_of_pairMember cx) (target.1.1.input_mem_of_pairMember dy) cx dy
    (trim ij (trim jm eq))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix

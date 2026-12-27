import Formalizations.CHBracket.RelativeTables

/-!
# Choosing witnesses in a source without Power Set

The well-order of the range comes from the source itself. The
ambient model is used neither to compare candidates nor to pick
a function that might lie outside the source.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

set_predicate First_d / first_m (B a e R x y) in S :=
  ⟪rd_entry0_sat_l(x,y,R) ∧ ∃ i ∈ a, rd_entry0_sat_l(i,y,e) ∧
      ¬ ∃ j ∈ i, ∃ z ∈ B, rd_entry0_sat_l(j,z,e) ∧ rd_entry0_sat_l(x,z,R)⟫

namespace Frame
variable (W : Frame (S := S) κ)

theorem uniform {A B R : W.X.Domain}
    (total : ∀ x, W.X.mem x A → ∃ y, W.X.mem y B ∧ Rd_entry_d x y R) :
    ∃ g, Fn0_d A B g ∧ ∀ x y, Rd_entry_d x y g → Rd_entry_d x y R := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨a,e,o,t,u⟩ := W.enumeration B
  obtain ⟨P,b⟩ := KP.kprod_exists_l K A B
  obtainₛ g, h := ⟪p ∈ P | ∃ x y, kpair0_sat_l(p,x,y) ∧ first_sat_l(B,a,e,R,x,y)⟫ via sep
  have r : Table A B g (First_d (S := W.X) B a e R) := cut_table K b h
  refine ⟨_,r.graph ?_ ?_,fun x y d => ((r.2 _ _).mp d).2.2.1⟩
  · intro x m
    obtainₛ L, l := ⟪i ∈ a | ∃ y ∈ B, Rd_entry_d(i,y,e) ∧ Rd_entry_d(x,y,R)⟫ via sep
    obtain ⟨y,n,q⟩ := total _ m
    obtain ⟨i,c,v⟩ := t _ n
    obtain ⟨j,d,f⟩ := KP.mem_minimal_exists_d K ⟨_,(l i).mpr ⟨c,y,n,v,q⟩⟩
    obtain ⟨w,z,yz,k,p⟩ := (l _).mp d
    refine ⟨_,yz,p,j,w,k,?_⟩
    rintro ⟨i',m',b',c',d',f'⟩
    exact f _ ((l i').mpr ⟨o.transitive _ w _ m',b',c',d',f'⟩) m'
  rintro x _ y ym z zm ⟨p,i,m,f,h⟩ ⟨q,j,n,g,k⟩
  rcases KP.ordinal_trichotomy_l K (o.mem m) (o.mem n) with rfl|e'|e'
  · exact u i m y ym z zm f g
  · exact False.elim (k ⟨_,e',y,ym,f,p⟩)
  exact False.elim (h ⟨_,e',z,zm,g,q⟩)

theorem skolem {n} (p : BinarySchema n) (ρ : Env W.X n) (A : W.X.Domain)
    (h : ∀ x, W.X.mem x A → ∃ y, p.denote ρ x y) :
    ∃ B g, Fn0_d A B g ∧ ∀ x y, Rd_entry_d x y g → p.denote ρ x y := by
  obtain ⟨B,t⟩ := W.collect p ρ A h
  obtain ⟨R,r⟩ := schema_table W.base W.separation p ρ A B
  have a (x) (m : W.X.mem x A) : ∃ y, W.X.mem y B ∧ Rd_entry_d x y R := by
    obtain ⟨y,n,v⟩ := t _ m
    exact ⟨_,n,(r.2 _ _).mpr ⟨m,n,v⟩⟩
  obtain ⟨g,f,v⟩ := W.uniform a
  exact ⟨_,_,f,fun x y d => ((r.2 _ _).mp (v _ _ d)).2.2⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

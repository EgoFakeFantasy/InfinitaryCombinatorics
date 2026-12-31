import Formalizations.CHBracket.HeightQuotient
import Formalizations.CHBracket.MixedTail
import Formalizations.CHBracket.MixedHeights

/-!
# Escape at the first active coordinate of the mixed quotient

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

open Axiomatization Axiomatization.Inside Heights
open Palette

theorem height_cell {H i n p q : M.Domain} : Cell_d (S := M) H i n p q ↔
    Cell_d (S := A.N) (A.e H) (A.e i) (A.e n) (A.e p) (A.e q) := by
  let ρ : Env M 5 := ⟨![H,i,n,p,q],fun _ => H⟩
  exact (cell_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (cell_delta ..) ρ).trans
      (cell_sat_l A.map.zfc.1 _ _ _ _ _ _))

theorem height_next {i j : M.Domain} : NextIndex_d (S := M) i j ↔
    NextIndex_d (S := A.N) (A.e i) (A.e j) := by
  let ρ : Env M 2 := ⟨![i,j],fun _ => i⟩
  exact (nextIndex_sat_l A.P.z.1 ρ (.bound 0) (.bound 1)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (nextIndex_delta ..) ρ).trans
      (nextIndex_sat_l A.map.zfc.1 _ _ _))

theorem height_disjoint {B R p q : M.Domain} : Disjoint_d (S := M) B R p q ↔
    Disjoint_d (S := A.N) (A.e B) (A.e R) (A.e p) (A.e q) := by
  let ρ : Env M 4 := ⟨![B,R,p,q],fun _ => B⟩
  exact (disjointRows_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (disjointRows_delta ..) ρ).trans
      (disjointRows_sat_l A.map.zfc.1 _ _ _ _ _))

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)

theorem escape_control {g : t.GradingData} (u : t.Coded g) :
    ∃ j H, Heights.Control P.system g.actual j H := by
  obtain ⟨H,v,v'⟩ := t.exists_heights u
  obtain ⟨j,jk,sc,_⟩ := g.first.next g.critical
  have e := A.height_next.mp ((next_index A.P.z.1 (t.T.first.ord.mem jk)).mpr sc)
  have m := A.mem_iff.mpr jk
  refine ⟨A.e j,A.e H,m,(next_index A.map.zfc.1 (t.successorOrder.ord.mem m)).mp e,v'.1,?_⟩
  intro q hq
  obtain ⟨r,_,rfl⟩ := (P.tail _).mp hq
  obtain ⟨n,hn,d⟩ := Heights.quotient (root_generic (t := t)) v.2 g.critical jk sc (P.tail_read.mp hq)
  refine ⟨A.e n,A.mem_iff.mpr hn,?_⟩
  intro a la ha
  obtain ⟨x,_,rfl⟩ := (A.map.full t.T.first.B _).mp la.1
  obtain ⟨s,hs,sr,ap⟩ := d _ (A.level_iff.mpr la) (A.height_cell.mpr ha)
  exact ⟨_,P.tail_read.mpr hs,A.entry_iff.mp sr,A.height_disjoint.mp ap⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

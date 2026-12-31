import Formalizations.CHBracket.ReflectInside
import Formalizations.CHBracket.MeasureSetup

/-!
# Reading the tests using only the initial rank

Bounded relations used by the two reflection arguments have rank
below the iteration length. These steps work already for a source
containing the indicated rank segment.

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

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

open Axiomatization Axiomatization.Inside

theorem measure_values (Y : A.N.Domain) (m : A.N.mem Y (A.e t.T.W.D)) :
    A.N.MemberSubset Y (A.e A.length) := by
  obtain ⟨L,l,rfl⟩ := (A.map.full _ _).mp m
  intro i v
  obtain ⟨x,u,rfl⟩ := (A.map.full _ _).mp v
  exact A.mem_iff.mpr ((t.T.W.internal _ l).2 _ u)

def Ranked := ∃ V, V_d (pairing A.P.z) A.length V ∧ M.mem V t.T.W.U

theorem Closed.ranked {t : A.Setup d c} (h : t.Closed) : t.Ranked := h.rank

namespace Ranked
variable {t : A.Setup d c} (h : t.Ranked)
variable {X Y F N B : M.Domain}

theorem relation {V : M.Domain} (v : V_d (pairing A.P.z) A.length V)
    (m : M.mem X V) (b : M.mem Y V)
    (e : ∀ p, M.mem p F → ∃ x, M.mem x X ∧ ∃ y, M.mem y Y ∧ KPair_d M p x y) :
    M.mem F V := by
  obtain ⟨P,p⟩ := KP.kprod_exists_l A.ground_kp X Y
  have q := ZF.v_product_mem_l (pairing A.P.z) (ZFC.models_zf_l A.P.z) v
    A.ready.2.1.2.1.isLimitOrdinal m b (P := P) p
  exact v_subset_mem_l _ v q (fun i a => (p i).mpr (e i a))

include h in
theorem ordinal_relation (a : M.mem X A.length) (b : M.mem Y A.length)
    (e : ∀ p, M.mem p F → ∃ x, M.mem x X ∧ ∃ y, M.mem y Y ∧ KPair_d M p x y) :
    M.mem F t.T.M₀.U := by
  obtain ⟨V,v,i⟩ := h
  have z := ZFC.models_zf_l A.P.z
  exact t.T.M₀.down i (relation v (ZF.v_ordinal_mem_l _ z v a) (ZF.v_ordinal_mem_l _ z v b) e)

open Cuts.Reflection Palette

include h in
theorem box_relation (a : M.mem N A.length) (b : M.mem B A.length)
    (k : ∀ z, M.mem z X ↔ ∃ r, M.mem r N ∧ ∃ s, M.mem s N ∧
      ∃ i, M.mem i N ∧ ∃ j, M.mem j d ∧ Box_d (S := M) z r s i j)
    (e : ∀ p, M.mem p F → ∃ x, M.mem x X ∧ ∃ y, M.mem y B ∧ KPair_d M p x y) :
    M.mem F t.T.M₀.U := by
  obtain ⟨V,v,l⟩ := h
  have z := ZFC.models_zf_l A.P.z
  have n := ZF.v_ordinal_mem_l _ z v a
  have m := ZF.v_ordinal_mem_l _ z v t.table.dk
  obtain ⟨U,u⟩ := KP.kprod_exists_l A.ground_kp N N
  obtain ⟨Y,y⟩ := KP.kprod_exists_l A.ground_kp N d
  have x : M.mem X V := by
    apply relation v (relation (F := U) v n n fun _ => (u _).mp)
      (relation (F := Y) v n m fun _ => (y _).mp)
    intro p j
    obtain ⟨r,f,s,g,i,o,j,b,_,_,_,_,_,_,q,w,c⟩ := (k p).mp j
    exact ⟨_,(u _).mpr ⟨_,f,_,g,w⟩,_,(y _).mpr ⟨_,o,_,b,c⟩,q⟩
  exact t.T.M₀.down l (relation v x (ZF.v_ordinal_mem_l _ z v b) e)

end Ranked

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

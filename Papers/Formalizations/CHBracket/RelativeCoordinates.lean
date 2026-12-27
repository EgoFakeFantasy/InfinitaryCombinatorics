import Formalizations.CHBracket.RelativeFactorGraph

/-!
# The two projections of the product filter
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

namespace Frame
variable (W : Frame (S := S) κ)

theorem unpack (p : W.X.Domain) (m : W.X.mem p W.double.carrier) :
    ∃ i, W.X.mem i W.K ∧ ∃ j, W.X.mem j W.K ∧ KPair_d W.X p i j := by
  obtain ⟨a,b,c,d,e⟩ := (W.box_iff p.val).mp m
  exact ⟨⟨_,W.small b⟩,b,⟨_,W.small d⟩,d,(W.pair_iff _ _ _).mpr e⟩

theorem first_exists : ∃ L : Projection W.single W.double,
    ∀ i j, S.mem i κ → S.mem j κ → L.atIndex (W.pair i j) = i := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.double.carrier W.K
  obtainₛ G, h := ⟪p ∈ D | ∃ a i, kpair0_sat_l(p,a,i) ∧ ∃ j, kpair0_sat_l(a,i,j)⟫ via sep
  have t : Table W.double.carrier W.K G (fun a i => ∃ j, KPair_d W.X a i j) := cut_table K d h
  obtain ⟨f,r⟩ := W.double.choose_values t (fun a m => by
    obtain ⟨i,b,j,_,e⟩ := W.unpack _ m
    exact ⟨i,b,j,e⟩)
  have read (i j) (m : S.mem i κ) (n : S.mem j κ) :
      (W.double.val f (W.pair i j)).val = i := by
    let p : W.X.Domain := ⟨_,W.down W.box_mem (W.in_box m n)⟩
    obtain ⟨v,e⟩ := r p (W.in_box m n)
    exact ((kp_pair_l W.kp).injective ((W.pair_iff _ _ _).mp e) (W.paired i j)).1
  refine ⟨⟨f,?_,?_⟩,read⟩
  · intro p u
    obtain ⟨i,m,j,n,e⟩ := (W.box_iff _).mp u
    rw [kpair_unique_l S W.zfc.1 e (W.paired i j),read _ _ m n]
    exact m
  intro q b
  refine W.single.mono (W.nested b) fun i m c => ?_
  obtain ⟨j,n,k⟩ := W.single.point c
  rwa [read i j m n] at k

theorem last_exists : ∃ L : Projection W.single W.double,
    ∀ i j, S.mem i κ → S.mem j κ → L.atIndex (W.pair i j) = j := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.double.carrier W.K
  obtainₛ G, h := ⟪p ∈ D | ∃ a j, kpair0_sat_l(p,a,j) ∧ ∃ i, kpair0_sat_l(a,i,j)⟫ via sep
  have t : Table W.double.carrier W.K G (fun a j => ∃ i, KPair_d W.X a i j) := cut_table K d h
  obtain ⟨f,r⟩ := W.double.choose_values t (fun a m => by
    obtain ⟨i,_,j,b,e⟩ := W.unpack _ m
    exact ⟨j,b,i,e⟩)
  have read (i j) (m : S.mem i κ) (n : S.mem j κ) :
      (W.double.val f (W.pair i j)).val = j := by
    let p : W.X.Domain := ⟨_,W.down W.box_mem (W.in_box m n)⟩
    obtain ⟨v,e⟩ := r p (W.in_box m n)
    exact ((kp_pair_l W.kp).injective ((W.pair_iff _ _ _).mp e) (W.paired i j)).2
  refine ⟨⟨f,?_,?_⟩,read⟩
  · intro p u
    obtain ⟨i,m,j,n,e⟩ := (W.box_iff _).mp u
    rw [kpair_unique_l S W.zfc.1 e (W.paired i j),read _ _ m n]
    exact n
  intro q b
  obtain ⟨i,m,c⟩ := W.single.point (W.nested b)
  exact W.single.mono c fun j n k => (read i j m n) ▸ k

def left := W.first_exists.choose
def right := W.last_exists.choose

theorem fst_val {i j} (m : S.mem i κ) (n : S.mem j κ) :
    W.left.atIndex (W.pair i j) = i := W.first_exists.choose_spec i j m n

theorem snd_val {i j} (m : S.mem i κ) (n : S.mem j κ) :
    W.right.atIndex (W.pair i j) = j := W.last_exists.choose_spec i j m n

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

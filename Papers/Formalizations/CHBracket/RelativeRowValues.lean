import Formalizations.CHBracket.RelativeWideTrace
import Formalizations.CHBracket.RelativeProjection

/-!
# Row functions and the simultaneous table of their large fibres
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

theorem slice (g : W.double.Rep) {i} (m : S.mem i κ) :
    ∃ f : W.single.Rep, ∀ j, S.mem j κ →
      W.single.val f j = W.double.val g (W.pair i j) := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  let a : W.X.Domain := ⟨_,W.small m⟩
  let B := g.graph
  obtain ⟨Y,b⟩ := entry_bound K B
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.K Y
  obtainₛ G, h := ⟪p ∈ D | ∃ j y, kpair0_sat_l(p,j,y) ∧
    ∃ z, kpair0_sat_l(z,a,j) ∧ Rd_entry_d(z,y,B)⟫ via sep
  have t : Table W.K Y G (fun j y => ∃ z, KPair_d W.X z a j ∧ Rd_entry_d z y B) :=
    cut_table K d h
  have total (j) (n : W.X.mem j W.K) :
      ∃ y, W.X.mem y Y ∧ ∃ z, KPair_d W.X z a j ∧ Rd_entry_d z y B := by
    let p : W.X.Domain := ⟨_,W.down W.box_mem (W.in_box m n)⟩
    have v := W.double.eval_at g p (W.in_box m n)
    exact ⟨_,b _ _ v,_,(W.pair_iff p a j).mpr (W.paired i _),v⟩
  obtain ⟨f,r⟩ := W.single.choose_values t total
  refine ⟨f,fun j n => ?_⟩
  obtain ⟨z,c,u⟩ := r ⟨_,W.small n⟩ n
  rw [kpair_unique_l S W.zfc.1 (W.paired i j) ((W.pair_iff _ _ _).mp c)]
  exact (W.double.read_at g u).symm

theorem fibres (g : W.double.Rep) :
    ∃ C, S.mem C W.U ∧ ∀ i a, S.mem i κ → S.mem a κ →
      (Rd_entry_d i a C ↔ W.single.Big (fun j => (W.double.val g (W.pair i j)).val = a)) := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  let F := g.graph
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.double.carrier W.K
  obtainₛ G, h := ⟪p ∈ D | ∃ t j, kpair0_sat_l(p,t,j) ∧ ∃ i a z,
    kpair0_sat_l(t,i,a) ∧ kpair0_sat_l(z,i,j) ∧ Rd_entry_d(z,a,F)⟫ via sep
  have t : Table W.double.carrier W.K G (fun p j => ∃ i a z,
      KPair_d W.X p i a ∧ KPair_d W.X z i j ∧ Rd_entry_d z a F) := cut_table K d h
  obtain ⟨C,c,u⟩ := W.wide_trace G.property
  refine ⟨_,c,fun i a m b => (W.pair_entry _ _ _).symm.trans
    ((u _).trans ((and_iff_right (W.in_box m b)).trans (W.single.congr ?_)))⟩
  intro j n
  let p : W.X.Domain := ⟨_,W.down W.box_mem (W.in_box m b)⟩
  let y : W.X.Domain := ⟨_,W.small n⟩
  refine (W.entry_iff p y G).symm.trans ((t.2 p y).trans
    ((and_iff_right (W.in_box m b)).trans ((and_iff_right n).trans ?_)))
  constructor
  · rintro ⟨i',a',z,r,s,f⟩
    obtain ⟨v,w⟩ := (kp_pair_l W.kp).injective ((W.pair_iff _ _ _).mp r) (W.paired i a)
    have l : KPair_d S z.val i j := v ▸ (W.pair_iff _ _ _).mp s
    rw [kpair_unique_l S W.zfc.1 (W.paired i j) l]
    exact (W.double.eval_eq (f := g) ((W.entry_iff _ _ _).mp f)).trans w
  intro k
  let x : W.X.Domain := ⟨_,W.small m⟩
  let v : W.X.Domain := ⟨_,W.small b⟩
  let z : W.X.Domain := ⟨_,W.down W.box_mem (W.in_box m n)⟩
  refine ⟨x,v,z,(W.pair_iff _ _ _).mpr (W.paired _ _),
    (W.pair_iff _ _ _).mpr (W.paired _ _),?_⟩
  have q := W.double.eval_at g z (W.in_box m n)
  have e : W.double.val g z.val = v := Subtype.ext k
  rwa [e] at q

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

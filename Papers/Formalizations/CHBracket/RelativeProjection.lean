import Formalizations.CHBracket.RelativeExtension

/-!
# Pulling back representatives along a projection of measured sets

The domain of the coordinate map is the larger index set. It is an
actual function of the source. The measure requirement is only the
forward implication on events read from the smaller index set.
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

theorem entry_bound (k : S.Models KP) (F : S.Domain) :
    ∃ B, ∀ i x, Rd_entry_d i x F → S.mem x B := by
  obtain ⟨A,a⟩ := KP.exists_union k F
  obtain ⟨B,b⟩ := KP.exists_union k A
  refine ⟨B,?_⟩
  rintro i x ⟨p,⟨s,t,_,h,r⟩,m⟩
  exact (b _).mpr ⟨t,(a _).mpr ⟨p,m,(r _).mpr (.inr rfl)⟩,(h _).mpr (.inr rfl)⟩

structure Projection {W : Frame (S := S) κ} (P Q : Index W) where
  coord : Q.Rep
  into : ∀ i, S.mem i Q.I → S.mem (Q.val coord i).val P.I
  push : ∀ p : S.Domain → Prop, Q.Big (fun i => p (Q.val coord i).val) → P.Big p



namespace Projection
variable {W : Frame (S := S) κ} {P Q : Index W} (L : Projection P Q)
def atIndex (i : S.Domain) := (Q.val L.coord i).val

theorem pull_exists (f : P.Rep) :
    ∃ g : Q.Rep, ∀ i, S.mem i Q.I → Q.val g i = P.val f (L.atIndex i) := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  let A := L.coord.graph
  let B := f.graph
  obtain ⟨Y,b⟩ := entry_bound K B
  obtain ⟨D,d⟩ := KP.kprod_exists_l K Q.carrier Y
  obtainₛ G, h := ⟪p ∈ D | ∃ i y, kpair0_sat_l(p,i,y) ∧
    ∃ j, Rd_entry_d(i,j,A) ∧ Rd_entry_d(j,y,B)⟫ via sep
  have t : Table Q.carrier Y G (fun i y => ∃ j, Rd_entry_d i j A ∧ Rd_entry_d j y B) :=
    cut_table K d h
  have total (i : W.X.Domain) (m : W.X.mem i Q.carrier) :
      ∃ y, W.X.mem y Y ∧ ∃ j, Rd_entry_d i j A ∧ Rd_entry_d j y B := by
    have e := P.eval_at f (Q.val L.coord i.val) (L.into i.val m)
    exact ⟨_,b _ _ e,_,Q.eval_at L.coord i m,e⟩
  obtain ⟨g,u⟩ := Q.choose_values t total
  refine ⟨g,fun i m => ?_⟩
  let a : W.X.Domain := ⟨_,W.down Q.i_mem m⟩
  obtain ⟨j,c,e⟩ := u a m
  have q : Q.val L.coord i = j := Q.read_at L.coord c
  rw [atIndex,q]
  exact (P.read_at f e).symm

def pull (f : P.Rep) := (L.pull_exists f).choose

theorem pull_val (f : P.Rep) {i} (m : S.mem i Q.I) :
    Q.val (L.pull f) i = P.val f (L.atIndex i) :=
  (L.pull_exists f).choose_spec i m

theorem to_small {p q : S.Domain → Prop}
    (e : ∀ i, S.mem i Q.I → (q i ↔ p (L.atIndex i))) (h : Q.Big q) : P.Big p :=
  L.push _ (Q.mono h fun i m => (e i m).mp)

theorem transfer {p q : S.Domain → Prop} (t : ¬ Q.Big q → Q.Big (fun i => ¬ q i))
    (e : ∀ i, S.mem i Q.I → (q i ↔ p (L.atIndex i))) : Q.Big q ↔ P.Big p := by
  refine ⟨L.to_small e,fun k => ?_⟩
  by_contra h
  exact P.disjoint k (L.to_small (fun i m => not_congr (e i m)) (t h))

end Projection
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

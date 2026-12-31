import Formalizations.CHBracket.RelativeTails
import Formalizations.CHBracket.RelativeValues

/-!
# The pressing-down consequence of internal normality

A relation is allowed to have several values. If a large set of
indices admits some smaller value, one fixed column is large.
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

theorem ends {R i j} (r : S.mem R W.U) (e : Rd_entry_d i j R) :
    S.mem i W.U ∧ S.mem j W.U := by
  obtain ⟨_,⟨_,t,_,u,v⟩,m⟩ := e
  have b := W.down (W.down r m) ((v t).mpr (.inr rfl))
  exact ⟨W.down b ((u _).mpr (.inl rfl)),W.down b ((u _).mpr (.inr rfl))⟩

theorem negative_table {R} (r : S.mem R W.U) :
    ∃ C, S.mem C W.U ∧ ∀ i j, S.mem i κ → S.mem j κ →
      (Rd_entry_d i j C ↔ ¬ Rd_entry_d j i R) := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  let T : W.X.Domain := ⟨_,r⟩
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.K W.K
  obtainₛ C, c := ⟪p ∈ D | ∃ i j, kpair0_sat_l(p,i,j) ∧ ¬ Rd_entry_d(j,i,T)⟫ via sep
  have t : Table W.K W.K C (fun i j => ¬ Rd_entry_d j i T) := cut_table K d c
  exact ⟨_,C.property,fun _ _ a b => (W.rectangle t a b).trans
    (not_congr (W.entry_iff _ _ T))⟩

theorem pressing {R} (r : S.mem R W.U)
    (u : W.single.Big (fun i => ∃ a, S.mem a i ∧ Rd_entry_d i a R)) :
    ∃ a, S.mem a κ ∧ W.single.Big (fun i => Rd_entry_d i a R) := by
  by_contra no
  obtain ⟨C,c,l⟩ := W.negative_table r
  obtain ⟨g,t,b,v⟩ := W.rows W.mem W.mem c
  have h (i) (m : S.mem i κ) (A) (e : Rd_entry_d i A g) (j) :
      S.mem j A ↔ S.mem j κ ∧ ¬ Rd_entry_d j i R :=
    (v i A e j).trans (and_congr_right fun n => l _ _ m n)
  have into : Into_d S κ g W.D := by
    intro i m A e
    obtain ⟨B,k,f⟩ := W.column r m
    have n := (W.single.complement k f).mpr (fun x => no ⟨i,m,x⟩)
    exact (W.single.read (W.ends t (link.mp e)).2 (h _ m _ (link.mp e))).mpr n
  obtain ⟨L,m,w⟩ := W.normal _ t b into
  have a : W.single.Big (fun i => S.mem i L) := ⟨_,m,fun _ k => k⟩
  obtain ⟨i,k,⟨j,d,e⟩,q⟩ := W.single.point (W.single.both.mpr ⟨u,a⟩)
  have y := W.ord.transitive i k j d
  obtain ⟨A,n,_⟩ := b.2 j y
  exact ((h j y A (link.mp n) i).mp (((w i).mp q).2 j d A n)).2 e

theorem regress (f : W.single.Rep)
    (t : W.single.Big (fun i => S.mem (W.single.val f i).val i)) :
    ∃ a, S.mem a κ ∧ W.single.Big (fun i => (W.single.val f i).val = a) := by
  have b : W.single.Big (fun i => ∃ a, S.mem a i ∧ Rd_entry_d i a (W.single.raw f)) :=
    W.single.mono t fun i m h => ⟨_,h,W.single.value f m⟩
  obtain ⟨a,m,u⟩ := W.pressing f.graph.property b
  exact ⟨_,m,W.single.mono u fun _ _ e => W.single.eval_eq (f := f) e⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.RelativeDouble
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import Formalizations.CHBracket.RelativeSupply

/-!
# Countable intersections as computed by the ambient model

The matrix of tests may be any set of the ambient model. Its rows
need only contain large sets. The source is required to be closed
under sequences of length the ambient model's own natural numbers.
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

def Index.Meets {W : Frame (S := S) κ} (P : Index W) (w : S.Domain) :=
  ∀ R, (∀ n, S.mem n w → P.Big (fun i => Rd_entry_d n i R)) →
    ∃ i, S.mem i P.I ∧ ∀ n, S.mem n w → Rd_entry_d n i R

namespace Frame
variable (W : Frame (S := S) κ) {w : S.Domain}

theorem single_meets (h : S.IsOmega w) (c : OmegaClosed_d (S := S) W.U w) :
    W.single.Meets w := by
  intro R t
  have Z := W.zf
  let I := kp_pair_l W.kp
  let D := W.D
  letₛ H := ⟪w ∪ D⟫
  obtainₛ T, _tr, r := ⟪n, A ∈ H | ∀ i ∈ A, Rd_entry_d(n,i,R)⟫ using I
  have u : ∀ n, S.mem n w → ∃ A, S.mem A D ∧ S.PairMember I n A T := by
    intro n m
    obtain ⟨A,a,k⟩ := t n m
    exact ⟨_,a,(r _ _).mpr ⟨(hH _).mpr (.inl m),(hH _).mpr (.inr a),k⟩⟩
  obtain ⟨f,g,b⟩ := ZFC.uniformize_l I W.zfc u
  obtain ⟨s,v⟩ := sequence (fn0_of_function_l W.kp g)
  have m := c _ s (fun i n A e => (W.internal _ (v i n A e)).1)
  obtain ⟨C,d,q⟩ := W.complete w (uncountable Z W.start h) f m s v
  obtain ⟨i,l⟩ := W.positive d
  refine ⟨_,(W.internal _ d).2 _ l,fun n a => ?_⟩
  obtain ⟨A,_,e⟩ := g.2.2 n a
  exact ((r _ _).mp (b _ _ e)).2.2 i (((q i).mp l).2 _ a _ (link.mpr e))

theorem double_meets (h : S.IsOmega w) (c : OmegaClosed_d (S := S) W.U w) :
    W.double.Meets w := by
  intro R t
  have Z := W.zf
  let I := kp_pair_l W.kp
  let D := W.D
  have sub := W.ord.transitive w (uncountable Z W.start h)
  obtainₛ T, _tr, r := ⟪n, i ∈ κ |
    ∃ A ∈ D, ∀ j ∈ A, ∃ p, kpair0_sat_l(p,i,j) ∧ Rd_entry_d(n,p,R)⟫ using I
  have rows (n) (m : S.mem n w) : W.single.Big (fun i => Rd_entry_d n i T) := by
    apply W.single.mono (W.nested (t _ m))
    rintro i b ⟨A,a,e⟩
    exact (r n i).mpr ⟨sub _ m,b,A,a,fun j d => ⟨_,W.paired _ _,e j d⟩⟩
  obtain ⟨i,b,k⟩ := W.single_meets h c T rows
  obtainₛ Y, _yr, y := ⟪n, j ∈ κ | ∃ p, kpair0_sat_l(p,i,j) ∧ Rd_entry_d(n,p,R)⟫ using I
  have columns (n) (m : S.mem n w) : W.single.Big (fun j => Rd_entry_d n j Y) := by
    obtain ⟨A,a,e⟩ := ((r _ _).mp (k _ m)).2.2
    exact ⟨_,a,fun j d => (y _ _).mpr ⟨sub _ m,(W.internal _ a).2 _ d,e _ d⟩⟩
  obtain ⟨j,d,e⟩ := W.single_meets h c Y columns
  refine ⟨_,W.in_box b d,fun n m => ?_⟩
  obtain ⟨p,f,q⟩ := ((y _ _).mp (e _ m)).2.2
  exact kpair_unique_l S W.zfc.1 f (W.paired i j) ▸ q

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

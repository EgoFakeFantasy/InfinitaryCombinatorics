import Formalizations.CHBracket.RelativeIntersection

/-!
# One diagonal for all accepted rows

Normality is applied to the internal sequence obtained by padding
rejected rows with the full set. The conclusion is uniform in the row
number and does not require the source to contain an external list.

Haoxuan Ye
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

theorem diagonal_rows {R} (r : S.mem R W.U) :
    ∃ L, S.mem L W.D ∧ ∀ x, S.mem x L → ∀ i, S.mem i x →
      W.single.Big (fun y => Rd_entry_d i y R) → Rd_entry_d i x R := by
  obtain ⟨G,m,h⟩ := W.pad_rows r
  obtain ⟨g,k,s,e⟩ := W.rows W.mem W.mem m
  have v : Into_d S κ g W.D := by
    intro i a A q
    have z := (W.ends k (link.mp q)).2
    apply (W.single.read z (e _ _ (link.mp q))).mpr
    by_cases t : W.single.Big (fun y => Rd_entry_d i y R)
    · exact W.single.mono t fun x n j => (h _ _ a n).mpr (fun _ => j)
    exact W.single.all fun x n => (h _ _ a n).mpr (fun u => False.elim (t u))
  obtain ⟨L,l,u⟩ := W.normal _ k s v
  refine ⟨_,l,fun x n i a => ?_⟩
  have b := (W.internal _ l).2 x n
  have j := W.ord.transitive _ b _ a
  obtain ⟨A,q,_⟩ := s.2 i j
  exact (h i x j b).mp (((e i A (link.mp q) x).mp (((u _).mp n).2 i a A q)).2)


theorem diagonal_list {F} (r : S.mem F W.U)
    (u : ∀ i, S.mem i κ → ∀ x y, Rd_entry_d i x F → Rd_entry_d i y F → x = y) :
    ∃ L, S.mem L W.D ∧ ∀ i Y, S.mem i κ → Rd_entry_d i Y F → S.mem Y W.D →
      ∀ x, S.mem x L → S.mem i x → S.mem x Y := by
  have k := W.base
  have sep : Sep_schema_d W.X := W.separation
  let f : W.X.Domain := ⟨_,r⟩
  obtain ⟨B,b⟩ := KP.kprod_exists_l k W.K W.K
  obtainₛ R, m := ⟪p ∈ B | ∃ i x, kpair0_sat_l(p,i,x) ∧
    ∃ Y, rd_entry0_sat_l(i,Y,f) ∧ x ∈ Y⟫ via sep
  have t : Table W.K W.K R (fun i x => ∃ Y, Rd_entry_d i Y f ∧ W.X.mem x Y) :=
    cut_table k b m
  obtain ⟨L,l,g⟩ := W.diagonal_rows R.property
  refine ⟨_,l,fun i Y a e y x n v => ?_⟩
  have w : W.single.Big (fun z => Rd_entry_d i z R.val) := by
    refine ⟨_,y,fun z p => ?_⟩
    exact (W.rectangle t a ((W.internal _ y).2 _ p)).mpr
      ⟨⟨_,(W.internal _ y).1⟩,(W.entry_iff _ _ _).mpr e,p⟩
  obtain ⟨Z,q,h⟩ := (W.rectangle t a ((W.internal _ l).2 _ n)).mp (g _ n _ v w)
  exact u _ a _ _ ((W.entry_iff _ _ _).mp q) e ▸ (show S.mem x Z.val from h)

theorem final_segment {L i} (l : S.mem L W.D) (a : S.mem i κ) :
    ∃ Y, S.mem Y W.D ∧ ∀ x, S.mem x Y ↔ S.mem x L ∧ S.mem i x := by
  have k := W.base
  have sep : Sep_schema_d W.X := W.separation
  let B : W.X.Domain := ⟨_,(W.internal _ l).1⟩
  let c : W.X.Domain := ⟨_,W.small a⟩
  obtainₛ Y, y := ⟪x ∈ B | c ∈ x⟫ via sep
  have e (x) : S.mem x Y.val ↔ S.mem x L ∧ S.mem i x := by
    constructor
    · intro h
      exact (y ⟨_,W.down Y.property h⟩).mp h
    rintro ⟨h,t⟩
    exact (y ⟨_,W.down B.property h⟩).mpr ⟨h,t⟩
  refine ⟨_,?_,e⟩
  exact (W.single.read (p := fun x => S.mem x L ∧ S.mem i x) Y.property
    (fun x => (e x).trans (and_iff_right_of_imp fun h => (W.internal _ l).2 _ h.1).symm)).mpr
      (W.single.both.mpr ⟨⟨_,l,fun _ => id⟩,W.above a⟩)

end Frame

namespace Power
variable {W : Frame (S := S) κ} (A : Power W.single)

theorem diagonal_rows {R} (r : S.mem R A.U) :
    ∃ L, S.mem L W.D ∧ ∀ x, S.mem x L → ∀ i, S.mem i x →
      W.single.Big (fun y => Rd_entry_d i y R) → Rd_entry_d i x R := by
  obtain ⟨T,t,_,u⟩ := A.common_table r
  obtain ⟨L,l,g⟩ := W.diagonal_rows t
  refine ⟨_,l,fun x n i a h => ?_⟩
  have b := (W.internal _ l).2 _ n
  have j := W.ord.transitive _ b _ a
  exact (u i x j b).mp (g x n i a ((W.single.congr (u i · j ·)).mpr h))

theorem diagonal_list {F} (r : S.mem F A.U)
    (u : ∀ i, S.mem i κ → ∀ x y, Rd_entry_d i x F → Rd_entry_d i y F → x = y) :
    ∃ L, S.mem L W.D ∧ ∀ i Y, S.mem i κ → Rd_entry_d i Y F → S.mem Y W.D →
      ∀ x, S.mem x L → S.mem i x → S.mem x Y := by
  obtain ⟨R,m,t⟩ := A.flatten r
  obtain ⟨L,l,g⟩ := W.diagonal_rows m
  refine ⟨_,l,fun i Y a e y x n v => ?_⟩
  have w : W.single.Big (fun z => Rd_entry_d i z R) :=
    ⟨_,y,fun _ p => (t _ _ a ((W.internal _ y).2 _ p)).mpr ⟨_,e,p⟩⟩
  obtain ⟨Z,q,h⟩ := (t _ _ a ((W.internal _ l).2 _ n)).mp (g _ n _ v w)
  exact u _ a _ _ q e ▸ h

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.RelativeTestTransfer
import Formalizations.CHBracket.RelativeIntersection

/-!
# Simultaneous agreement without closure under all short sequences

The positive columns and the negative columns are read as two
internal lists. Bounded intersection applies to each list.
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

theorem flip {R} (r : S.mem R W.U) :
    ∃ T, S.mem T W.U ∧ ∀ i j, S.mem i κ → S.mem j κ →
      (Rd_entry_d i j T ↔ Rd_entry_d j i R) := by
  obtain ⟨G,m,h⟩ := W.negative_table r
  obtain ⟨T,u,v⟩ := W.cut_not W.box_mem m
  refine ⟨_,u,fun i j a b => ?_⟩
  rw [← W.pair_entry,v,and_iff_right (W.in_box a b),W.pair_entry,h _ _ a b,not_not]

theorem thin {R a} (r : S.mem R W.U) (m : S.mem a κ) :
    ∃ C, S.mem C W.D ∧ ∀ x, S.mem x C → ∀ i, S.mem i a →
      (Rd_entry_d x i R ↔ Bit_d (S := S) κ W.D R i) := by
  obtain ⟨G,g,h⟩ := W.negative_table r
  obtain ⟨T,t,k⟩ := W.flip r
  obtain ⟨A,u,y⟩ := W.bounded_rows g m
  obtain ⟨B,v,z⟩ := W.bounded_rows t m
  obtain ⟨C,c,l⟩ := W.intersect u v
  refine ⟨_,c,fun x b i n => ?_⟩
  have e := (W.internal _ c).2 _ b
  have w := W.ord.transitive _ m i n
  obtain ⟨s,d⟩ := (l _).mp b
  constructor
  · intro p
    obtain ⟨H,a',f⟩ := W.column r w
    by_cases q : S.mem H W.D
    · exact ⟨_,q,f⟩
    have j := (W.single.complement a' f).mpr (fun b' => q ((W.single.read a' f).mpr b'))
    have o := ((y _).mp s).2 _ n (W.single.mono j fun _ b' r' => (h _ _ w b').mpr r')
    exact False.elim ((h _ _ w e).mp o p)
  rintro ⟨Y,b',r'⟩
  have p : W.single.Big (fun x => Rd_entry_d i x T) :=
    ⟨_,b',fun j q => (k _ _ w ((W.internal _ b').2 _ q)).mpr (((r' j).mp q).2)⟩
  exact (k _ _ w e).mp (((z _).mp d).2 _ n p)

theorem bounds_graph {a f} (m : S.mem a κ) (s : S.mem f W.U) (q : Fn0_d a κ f) :
    ∃ C, S.mem C W.D ∧ ∀ x, S.mem x C → ∀ i y, Rd_entry_d i y f → ¬ S.mem x y := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  let F : W.X.Domain := ⟨_,s⟩
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.K W.K
  obtainₛ G, h := ⟪p ∈ D | ∃ i x, kpair0_sat_l(p,i,x) ∧
    ¬ ∃ y, Rd_entry_d(i,y,F) ∧ x ∈ y⟫ via sep
  have t : Table W.K W.K G (fun i x => ¬ ∃ y, Rd_entry_d i y F ∧ W.X.mem x y) :=
    cut_table K d h
  obtain ⟨C,c,k⟩ := W.bounded_rows G.property m
  refine ⟨_,c,fun x u i y e b => ?_⟩
  obtain ⟨p,v⟩ := q.bound_l e
  have j := W.ord.transitive _ m i p
  have l : W.single.Big (fun z => Rd_entry_d i z G.val) := by
    refine W.single.mono (W.exclude v) ?_
    intro z n w
    apply (W.rectangle t j n).mpr
    rintro ⟨r,h',t'⟩
    have a := (fn0_function_l W.kp q).1.2 _ _ _ ((W.entry_iff _ _ _).mp h') e
    exact w (a ▸ t')
  have a := ((k _).mp u).2 _ p l
  exact (W.rectangle t j ((W.internal _ c).2 _ u)).mp a
    ⟨⟨_,W.small v⟩,(W.entry_iff _ _ _).mpr e,b⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

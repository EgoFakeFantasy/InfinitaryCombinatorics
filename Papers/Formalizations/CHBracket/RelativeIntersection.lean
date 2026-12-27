import Formalizations.CHBracket.RelativeArrays

/-!
# One measure-one set for a bounded portion of an internal list

The list may start in the first power. There is no assumption that
every one of its entries is large. The intersection ignores precisely
the entries rejected by the measure.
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

theorem pad_rows {R} (r : S.mem R W.U) :
    ∃ G, S.mem G W.U ∧ ∀ i j, S.mem i κ → S.mem j κ → (Rd_entry_d i j G ↔
      (W.single.Big (fun x => Rd_entry_d i x R) → Rd_entry_d i j R)) := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨C,m,u⟩ := W.trace r
  let T : W.X.Domain := ⟨_,r⟩
  let H : W.X.Domain := ⟨_,m⟩
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.K W.K
  obtainₛ G, h := ⟪p ∈ D | ∃ i j, kpair0_sat_l(p,i,j) ∧
    (i ∈ H → Rd_entry_d(i,j,T))⟫ via sep
  have t : Table W.K W.K G (fun i j => W.X.mem i H → Rd_entry_d i j T) := cut_table K d h
  exact ⟨_,G.property,fun i j b c => (W.rectangle t b c).trans
    (imp_congr ((u i).trans (and_iff_right b)) (W.entry_iff _ _ _))⟩

theorem bounded_rows {R β} (r : S.mem R W.U) (b : S.mem β κ) :
    ∃ L, S.mem L W.D ∧ ∀ x, S.mem x L ↔ S.mem x κ ∧ ∀ i, S.mem i β →
      W.single.Big (fun y => Rd_entry_d i y R) → Rd_entry_d i x R := by
  obtain ⟨G,m,h⟩ := W.pad_rows r
  obtain ⟨g,k,s,e⟩ := W.rows (W.small b) W.mem m
  have l := W.ord.transitive _ b
  have v : Into_d S β g W.D := by
    intro i a A q
    have z := (W.ends k (link.mp q)).2
    apply (W.single.read z (e _ _ (link.mp q))).mpr
    by_cases t : W.single.Big (fun y => Rd_entry_d i y R)
    · exact W.single.mono t fun x n j => (h _ _ (l i a) n).mpr (fun _ => j)
    exact W.single.all fun x n => (h _ _ (l i a) n).mpr (fun u => False.elim (t u))
  obtain ⟨L,y,t⟩ := W.complete _ b _ k s v
  refine ⟨L,y,fun x => (t x).trans (and_congr_right fun n => ?_)⟩
  constructor
  · intro p i a
    obtain ⟨A,q,_⟩ := s.2 i a
    exact (h i x (l i a) n).mp (((e i A (link.mp q) x).mp (p _ a _ q)).2)
  intro p i a A q
  exact (e _ _ (link.mp q) x).mpr ⟨n,(h _ _ (l i a) n).mpr (p _ a)⟩

end Frame



namespace Power
variable {W : Frame (S := S) κ} (A : Power W.single)

theorem bounded_array {g β} (m : S.mem g A.U) (u : Sequence_d S κ g) (v : Subsets_d S κ κ g)
    (b : S.mem β κ) :
    ∃ L, S.mem L W.D ∧ ∀ x, S.mem x L ↔ S.mem x κ ∧
      ∀ i, S.mem i β → ∀ Y, Rd_entry_d i Y g → S.mem Y W.D → S.mem x Y := by
  obtain ⟨R,r,t⟩ := A.flatten m
  have z := A.array m u v
  have l := W.ord.transitive _ b
  have p (i Y) (a : S.mem i β) (e : Rd_entry_d i Y g) (x) :
      S.mem x Y ↔ S.mem x κ ∧ Rd_entry_d i x R := by
    constructor
    · intro h
      have w := v _ (l i a) _ (link.mpr e) _ h
      exact ⟨w,(t _ _ (l i a) w).mpr ⟨_,e,h⟩⟩
    rintro ⟨w,k⟩
    obtain ⟨Y',q,h⟩ := (t _ _ (l i a) w).mp k
    obtain ⟨_,_,q'⟩ := u.2 _ (l i a)
    exact ((q' _ (link.mpr q)).symm.trans (q' _ (link.mpr e))) ▸ h
  obtain ⟨L,m',y⟩ := W.bounded_rows r b
  refine ⟨_,m',fun x => (y x).trans (and_congr_right fun n => ?_)⟩
  constructor
  · intro w i a Y e h
    exact (p _ _ a e x).mpr ⟨n,w i a ((W.single.read (W.ends z e).2 (p _ _ a e)).mp h)⟩
  intro w i a h
  obtain ⟨Y,q,_⟩ := u.2 _ (l i a)
  have e := link.mp q
  exact ((p i Y a e x).mp (w _ a _ e ((W.single.read (W.ends z e).2 (p _ _ a e)).mpr h))).2

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

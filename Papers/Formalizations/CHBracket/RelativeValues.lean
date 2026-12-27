import Formalizations.CHBracket.RelativeWellFounded
import YesMetaZFC.SetTheory.Collapse.RelationCongruence

/-!
# Evaluating internal graphs at a common coordinate

Values off the carrier are fixed only to avoid dependent domains.
All assertions about a value are restricted to the carrier.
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

open YesMetaZFC.SetTheory.LargeCardinal YesMetaZFC.SetTheory.Internal

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)
variable {n : ℕ}

def val (f : P.Rep) (i : S.Domain) : W.X.Domain :=
  if m : S.mem i P.I then
    ((f.domain ⟨_,W.down P.i_mem m⟩).mp m).choose
  else W.K

theorem value (f : P.Rep) {i} (m : S.mem i P.I) : Rd_entry_d i (P.val f i).val (P.raw f) := by
  rw [val,dite_eq_left m]
  let j : W.X.Domain := ⟨_,W.down P.i_mem m⟩
  exact (W.entry_iff j _ f.graph).mp (((f.domain j).mp m).choose_spec)

theorem eval_eq {f : P.Rep} {i x} (e : Rd_entry_d i x (P.raw f)) : (P.val f i).val = x :=
  P.unique (P.raw_mem f) (P.value f ((P.entries (P.raw_mem f)).bound_l e).1) e

theorem eval_at (f : P.Rep) (i : W.X.Domain) (m : W.X.mem i P.carrier) :
    Rd_entry_d i (P.val f i.val) f.graph := (W.entry_iff _ _ _).mpr (P.value f m)

theorem read_at (f : P.Rep) {i x : W.X.Domain} (m : Rd_entry_d i x f.graph) :
    P.val f i.val = x := Subtype.ext (P.eval_eq (f := f) ((W.entry_iff _ _ _).mp m))

theorem less (f g : P.Rep) : Rd_entry_d (P.raw f) (P.raw g) P.rel ↔
    P.Big (fun i => W.X.mem (P.val f i) (P.val g i)) := by
  rw [P.rel_iff,and_iff_right (P.raw_mem f),and_iff_right (P.raw_mem g)]
  apply P.congr
  intro i m
  constructor
  · rintro ⟨x,y,h,k,t⟩
    change S.mem (P.val f i).val (P.val g i).val
    rw [P.eval_eq (f := f) h,P.eval_eq (f := g) k]
    exact t
  exact fun t => ⟨_,_,P.value f m,P.value g m,t⟩

def sample (r : Fin n → P.Rep) (i : S.Domain) : Env W.X n :=
  ⟨fun j => P.val (r j) i,fun _ => W.K⟩

abbrev TrueAt (r : Fin n → P.Rep) (φ : Formula 0 n) (i : S.Domain) :=
  Definitional.Semantics.satisfies Semantics.interpretation (P.sample r i) φ

theorem pointwise (r : Fin n → P.Rep) (φ : Formula 0 n) (i : W.X.Domain)
    (m : W.X.mem i P.carrier) :
    Nu_point_d W.base φ r W.K i ↔ P.TrueAt r φ i.val := by
  constructor
  · rintro ⟨v,t,h⟩
    have e : (P.sample r i.val).bound = v := funext fun j => P.read_at (r j) (t j)
    subst v
    exact h
  exact fun h => ⟨_,fun j => P.eval_at (r j) i m,h⟩

theorem truth_set (r : Fin n → P.Rep) (φ : Formula 0 n) (b : φ.FreeClosed) :
    ∃ A, S.mem A W.U ∧ ∀ i, S.mem i A ↔ S.mem i P.I ∧ P.TrueAt r φ i := by
  obtain ⟨A,h⟩ := W.separation (nu_point_schema_m φ b)
    (nu_parameter_env_l W.base r W.K) P.carrier
  have t (i : W.X.Domain) : W.X.mem i A ↔ W.X.mem i P.carrier ∧ P.TrueAt r φ i.val :=
    (h i).trans (and_congr_right fun m =>
      (nu_point_schema_sat_l W.base φ b r W.K i).trans (P.pointwise _ _ i m))
  exact ⟨_,A.property,fun _ =>
    ⟨fun k => (t ⟨_,W.down A.property k⟩).mp k,fun k => (t ⟨_,W.down P.i_mem k.1⟩).mpr k⟩⟩

theorem truth_neg (r : Fin n → P.Rep) (φ : Formula 0 n) (b : φ.FreeClosed) :
    P.Big (fun i => ¬ P.TrueAt r φ i) ↔ ¬ P.Big (P.TrueAt r φ) := by
  obtain ⟨_,a,h⟩ := P.truth_set r φ b
  exact P.complement a h

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

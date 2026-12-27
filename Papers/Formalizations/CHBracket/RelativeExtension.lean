import Formalizations.CHBracket.RelativeValues

/-!
# Extending partial choices and making diagonal representatives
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

theorem choose_values {B G : W.X.Domain} {R : W.X.Domain → W.X.Domain → Prop}
    (t : Table P.carrier B G R) (h : ∀ i, W.X.mem i P.carrier → ∃ y, W.X.mem y B ∧ R i y) :
    ∃ f : P.Rep, ∀ i : W.X.Domain, W.X.mem i P.carrier → R i (P.val f i.val) := by
  have a (i) (m : W.X.mem i P.carrier) : ∃ y, W.X.mem y B ∧ Rd_entry_d i y G := by
    obtain ⟨y,b,u⟩ := h _ m
    exact ⟨y,b,(t.2 _ _).mpr ⟨m,b,u⟩⟩
  obtain ⟨_,b,k⟩ := W.uniform a
  obtain ⟨f,e⟩ := P.rep_of_function b
  refine ⟨f,fun i m => ((t.2 _ _).mp (k _ _ ?_)).2.2⟩
  rw [← e]
  exact P.eval_at f i m

theorem extend {A B g : W.X.Domain} (u : Fn0_d A B g) (o : W.X.Domain) :
    ∃ f : P.Rep, ∀ i : W.X.Domain, W.X.mem i P.carrier → W.X.mem i A →
      Rd_entry_d i (P.val f i.val) g := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨Y,t⟩ := KP.exists_insert K B o
  obtain ⟨D,d⟩ := KP.kprod_exists_l K P.carrier Y
  obtainₛ G, h := ⟪p ∈ D | ∃ i y, kpair0_sat_l(p,i,y) ∧
    (i ∈ A → Rd_entry_d(i,y,g))⟫ via sep
  apply P.choose_values (cut_table K d h)
  intro i _
  by_cases m : W.X.mem i A
  · obtain ⟨y,b,v⟩ := u.2.1 _ m
    exact ⟨_,(t _).mpr (.inl b),fun _ => v⟩
  exact ⟨_,(t _).mpr (.inr rfl),fun n => False.elim (m n)⟩

theorem fixed_exists (a : W.X.Domain) :
    ∃ f : P.Rep, ∀ i, S.mem i P.I → P.val f i = a := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨B,b⟩ := KP.exists_pair K a a
  obtain ⟨D,d⟩ := KP.kprod_exists_l K P.carrier B
  obtainₛ G, h := ⟪p ∈ D | ∃ i y, kpair0_sat_l(p,i,y) ∧ y = a⟫ via sep
  have t : Table P.carrier B G (fun _ y => y = a) := cut_table K d h
  obtain ⟨f,q⟩ := P.choose_values t (fun _ _ => ⟨a,(b _).mpr (.inl rfl),rfl⟩)
  exact ⟨_,fun i m => q ⟨_,W.down P.i_mem m⟩ m⟩

def fixed (a : W.X.Domain) : P.Rep := (P.fixed_exists a).choose

theorem fixed_val (a : W.X.Domain) {i} (m : S.mem i P.I) : P.val (P.fixed a) i = a :=
  (P.fixed_exists a).choose_spec _ m

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

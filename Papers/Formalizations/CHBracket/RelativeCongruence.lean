import Formalizations.CHBracket.RelativeLos

/-!
# Equality of predecessors on the space of graphs

For the first application of Łoś the target has all graphs as
its domain. Extensional equality there means precisely equality
of predecessor classes. This supplies the congruence required
by the internal collapse, with no external induction on the model.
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

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)

def graphs : Structure.{1} :=
  ⟨P.Rep,⟨P.fixed W.K⟩,fun f g => Rd_entry_d (P.raw f) (P.raw g) P.rel⟩

theorem same_predecessors (f g : P.Rep) :
    (∀ v : P.Rep, P.graphs.mem v f ↔ P.graphs.mem v g) ↔
      P.Big (fun i => P.val f i = P.val g i) := by
  let r : Fin 2 → P.Rep := ![f,g]
  let ρ : Env P.graphs 2 := ⟨r,fun _ => f⟩
  let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have b : φ.FreeClosed := by
    intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  exact (Formula.satisfies_extensionalEq_iff ρ (.bound 0) (.bound 1)).symm.trans
    ((P.los (Q := P.graphs) id Function.surjective_id (fun _ _ => Iff.rfl) φ b r ρ
      (fun _ => rfl)).trans (P.congr fun i _ =>
        Formula.satisfies_extensionalEq_iff_eq W.base.1 (P.sample r i) (.bound 0) (.bound 1)))

theorem respects (a b) (m : S.mem a P.functions) (n : S.mem b P.functions)
    (h : ∀ t, S.mem t P.functions → (Rd_entry_d t a P.rel ↔ Rd_entry_d t b P.rel))
    (p) (k : S.mem p P.functions) (u : Rd_entry_d a p P.rel) : Rd_entry_d b p P.rel := by
  obtain ⟨f,rfl⟩ := P.realize m
  obtain ⟨g,rfl⟩ := P.realize n
  obtain ⟨v,rfl⟩ := P.realize k
  have e := (P.same_predecessors f g).mp (fun t => h _ (P.raw_mem t))
  exact (P.less _ _).mpr (P.mono (P.both.mpr ⟨e,(P.less _ _).mp u⟩) fun _ _ t => t.1 ▸ t.2)

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

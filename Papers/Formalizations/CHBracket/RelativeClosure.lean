import Formalizations.CHBracket.RelativeLiftSequence
import Formalizations.CHBracket.RelativeDiagram
import Formalizations.CHBracket.RelativeEvaluation

/-!
# Closure under the same ground sequences

The transposition argument works at every length fixed pointwise
by the diagonal map. It applies in particular to the ground's own
natural numbers, and to every short length in the strongly Ramsey case.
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

namespace Power
variable {W : Frame (S := S) κ} {P : Index W} (V : Power P)
variable {n : ℕ}

theorem closed_at (d : W.X.Domain) (c : OmegaClosed_d (S := S) W.U d.val)
    (hd : (V.j d).val = d.val)
    (b : ∀ n : W.X.Domain, W.X.mem n d → (V.j n).val = n.val) :
    OmegaClosed_d (S := S) V.U d.val := by
  intro g u t
  obtain ⟨a,f,h⟩ := V.lift_sequence u t c
  obtain ⟨B,v,q⟩ := P.transpose (a := a) (d := d) f
  have e : Fn0_d (V.j d).val (V.j B).val (V.value v) := by
    apply (V.los_function (P.fixed d) (P.fixed B) v).mpr
    refine P.all fun i m => ?_
    rw [P.fixed_val _ m,P.fixed_val _ m]
    exact (q i m).1
  rw [hd] at e
  have eq : g = V.value v := by
    apply seq_eq W.zfc.1 u (sequence e).1
    intro n x s
    obtain ⟨l,k,rfl⟩ := h n x s
    have y := (f.bound_l k).1
    let j : W.X.Domain := ⟨_,W.down d.property y⟩
    have z : Rd_entry_d (V.j j).val (V.value l) (V.value v) := by
      apply (V.los_entry (P.fixed j) l v).mpr
      refine P.all fun i m => ?_
      rw [P.fixed_val _ m]
      exact (q i m).2 j l.graph _ ((W.entry_iff _ _ _).mpr k)
        (P.eval_at l ⟨_,W.down P.i_mem m⟩ m)
    rwa [b j y] at z
  exact eq.symm ▸ V.hit v

end Power



namespace Power
variable {W : Frame (S := S) κ} (A : Power W.single) (B : Power W.double)

include A in
theorem double_fixes {i} (m : S.mem i κ) : (B.j ⟨i,W.small m⟩).val = i := by
  let x : W.X.Domain := ⟨_,W.small m⟩
  have h : A.j x = ⟨i,A.tr _ A.contains _ m⟩ := Subtype.ext (A.fixes m)
  change (B.j x).val = i
  rw [← W.right.commutes A B x,h]
  exact A.sigma_fixes B m

theorem both_closed {d} (m : S.mem d κ) (c : OmegaClosed_d (S := S) W.U d) :
    OmegaClosed_d (S := S) A.U d ∧ OmegaClosed_d (S := S) B.U d := by
  let x : W.X.Domain := ⟨_,W.small m⟩
  exact ⟨A.closed_at x c (A.fixes m) (fun n h => A.fixes (W.ord.transitive _ m _ h)),
    B.closed_at x c (A.double_fixes B m)
      (fun n h => A.double_fixes B (W.ord.transitive _ m _ h))⟩

theorem both_countably_closed {w} (h : S.IsOmega w) (c : OmegaClosed_d (S := S) W.U w) :
    OmegaClosed_d (S := S) A.U w ∧ OmegaClosed_d (S := S) B.U w :=
  A.both_closed B (uncountable W.zf W.start h) c

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

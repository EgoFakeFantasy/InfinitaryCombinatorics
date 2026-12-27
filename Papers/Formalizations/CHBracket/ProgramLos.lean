import Formalizations.CHBracket.ProgramComparison

/-!
# Łoś's theorem for internal formula codes

The induction uses separation in the surrounding model of ZFC. Neither
the formula nor its length is assumed standard. At existential rows the
source supplies an actual representative for the witness.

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

namespace Programs
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r t x y z : S.Domain}

variable {W : Frame (S := S) κ} (P : Index W)
local notation "I" => pairing W.zfc

namespace Comparison
variable {C : S.Domain} {P} {V : Power P} (u : Comparison V w R E F n T K)
local notation "row" => Los_d I w W.U R E F n V.U T K P.D P.functions V.π
local notation "atRow" => Truth_d I w W.U R E F n
include u

theorem existential (eval : Seval_d I W.U R E F n H)
    (ev : Seval_d I V.U T K F n C) (hr : S.mem r n) (h : Rd_entry_d r c F)
    (o : Sop_d I 3 c i j) (hi : S.mem i w) (hj : S.mem j r) (ih : row j) : row r := by
  intro A a g hg t
  change Ssat_d I V.U T K F n r g ↔ P.Big (atRow A r)
  rw [ssat_exists_l I W.zf u.src.code ev h o hg,u.src.witness a hr eval h o hi hj]
  have fn := fn0_function_l W.kp a
  have gf := (u.space _).mp hg
  have pf := (fn0_function_l W.kp V.fn).1
  constructor
  · rintro ⟨x,k,m,l,sat⟩
    obtain ⟨v,rfl⟩ := V.covers m
    obtain ⟨B,b,z⟩ := senv_update_exists_l I W.zf fn hi (P.raw_mem v)
    have hk := (u.space _).mpr (l.function_l I gf hi m)
    exact ⟨v,B,b,(ih _ (fn0_of_function_l W.kp z) _ hk
      (t.update_l I pf (V.entry v) b l)).mp sat⟩
  rintro ⟨v,B,b,d⟩
  obtain ⟨k,l,m⟩ := senv_update_exists_l I W.zf gf hi (V.hit v)
  have z := b.function_l I fn hi (P.raw_mem v)
  exact ⟨_,k,V.hit v,l,(ih _ (fn0_of_function_l W.kp z) _ ((u.space _).mpr m)
    (t.update_l I pf (V.entry v) b l)).mpr d⟩

theorem step (eval : Seval_d I W.U R E F n H) (ev : Seval_d I V.U T K F n C)
    (hr : S.mem r n) (ih : ∀ j, S.mem j r → row j) : row r := by
  obtain ⟨c,h⟩ := (u.src.code.2.1.2.2 _).mp hr
  rcases u.src.code.2.2 _ _ h with ⟨i,j,o,a,b⟩|⟨i,j,o,a,b⟩|⟨i,j,o,a,b⟩|⟨i,j,o,a,b⟩
  · exact u.membership eval ev h o a b
  · exact u.equality eval ev h o a b
  · intro A f g hg t
    change Ssat_d I V.U T K F n r g ↔ P.Big (atRow A r)
    rw [ssat_nor_l I W.zf u.src.code ev h o hg,u.src.nor f hr eval h o a b]
    exact not_congr (or_congr (ih _ a _ f _ hg t) (ih _ b _ f _ hg t))
  exact u.existential eval ev hr h o a b (ih _ b)

theorem los (hr : S.mem r n) : row r := by
  obtain ⟨H,eval⟩ := seval_exists_l I W.zf W.U R E F u.src.code.2.1.1
  obtain ⟨C,ev⟩ := seval_exists_l I W.zf V.U T K F u.src.code.2.1.1
  let U := W.U
  let Y := V.U
  let D := P.D
  let J := P.functions
  let π := V.π
  let ρ := ((((((((((((⟨Fin.elim0,fun _ => w⟩ : Env S 0).push w).push U).push R).push E).push F).push n).push Y).push T).push K).push D).push J).push π
  let φ : UnarySchema 12 := {
    code := closedₛ programLos_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read p : φ.denote ρ p ↔ Los_d I w U R E F n Y T K D J π p :=
    readₛ programLos_sat_l I W.zfc.1 (ρ.push p) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  refine (read r).mp (sfm_induction_l I W.zf u.src.code φ ρ ?_ hr)
  intro p t ih
  exact (read p).mpr (u.step eval ev t fun j l => (read j).mp (ih _ l))

end Comparison

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

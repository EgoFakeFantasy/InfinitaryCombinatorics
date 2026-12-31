import Formalizations.CHBracket.FirstDifference
import Formalizations.CHBracket.LargeHistory

/-!
# Counting the cuts

At a fixed internal length n the prefixes give an injection into
the finite set P(n). The internal countable cover theorem then
bounds any monotone set by ω.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Sierpinski
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

variable {w c P H f : M.Domain}

theorem cut_fibre (zf : M.Models ZF) (hw : M.IsOmega w) (hc : M.IsOrdinal c)
    (hs : M.MemberSubset H c) {n D} (hn : M.mem n w)
    (hD : ∀ x, M.mem x D → M.mem x H ∧ Cut_d I H f n x) :
    M.CardinalLessOrEqual I D w := by
  have hExt := zf.1
  obtain ⟨Q,hQ⟩ := ZF.exists_powerSet zf n
  obtainₛ F, funF, read :=
    ⟪x ∈ D ↦ A ∈ Q | ∀ j, j ∈ A ↔ j ∈ n ∧ bit_sat_l(f,x,j)⟫ using I
  case total =>
    intro x _
    obtainₛ A, hA := ⟪j ∈ n | bit_sat_l(f,x,j)⟫ using I
    exact ⟨A,hA⟩
  case unique =>
    exact fun _ _ A B a b => hExt.eq_of_same_members A B fun j => (a j).trans (b j).symm
  case bound => exact fun _ A _ a => (hQ A).mpr fun j hj => ((a j).mp hj).1
  have fin : Finite_d I w n := ⟨n,hn,ZF.exists_inclusionInjection zf I fun _ h => h⟩
  refine ErdosRado.compose I zf (Y := Q) ⟨F,funF,?_⟩
    (ZF.finite_countable_l I zf hw (ZF.finite_power_l zf I hw fin hQ))
  intro x y A ax ay
  obtain ⟨dx,a⟩ := (read x A).mp ax
  obtain ⟨dy,b⟩ := (read y A).mp ay
  obtain ⟨hx,l⟩ := hD x dx
  obtain ⟨hy,r⟩ := hD y dy
  have agree : Same_d I f x y n := fun j hj =>
    ⟨fun t => ((b j).mp ((a j).mpr ⟨hj,t⟩)).2,
      fun t => ((a j).mp ((b j).mpr ⟨hj,t⟩)).2⟩
  rcases hc.compare_eq_l hExt (hs x hx) (hs y hy) with e|e|e
  · exact e
  · exact (l _ hy e agree).elim
  exact (r _ hx e fun j hj => (agree j hj).symm).elim

theorem countable (z : M.Models ZFC) (hw : M.IsOmega w) (hc : M.IsOrdinal c)
    (power : M.IsPowerSetOf P w) (hf : M.IsSetInjectionFromTo I f c P)
    (hs : M.MemberSubset H c)
    (mono : ∀ a, M.mem a H → ∀ b, M.mem b H → ∀ d, M.mem d H →
      M.mem a b → M.mem b d → (Up_d I w f a b ↔ Up_d I w f b d)) :
    M.CardinalLessOrEqual I H w := by
  have zf := ZFC.models_zf_l z
  let φ : BinarySchema 2 := {code := closedₛ (cut_m (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 2 := ⟨![f,H],fun _ => w⟩
  have sat n x : φ.denote ρ n x ↔ Cut_d I H f n x := by
    rw [BinarySchema.denote_iff]
    unfold φ
    rw [Definitional.ClosedFormula.erase_of_open,cut_sat_l I]
    rfl
  refine ZFC.countable_cover_l I z hw φ ρ
    (ZF.exists_inclusionInjection zf I (fun _ h => h)) ?_ ?_
  · intro n hn D h
    exact cut_fibre I zf hw hc hs hn (f := f) fun x hx =>
      ((h x).trans (and_congr_right fun _ => sat n x)).mp hx
  intro x hx
  obtain ⟨n,hn,e⟩ := tail_cut I zf hw hc power hf hs mono hx
  exact ⟨n,hn,(sat n x).mpr e⟩

end Sierpinski

end InfinitaryCombinatorics.Formalizations.CHBracket.Object

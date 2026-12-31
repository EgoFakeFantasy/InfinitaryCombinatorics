import Formalizations.CHBracket.ArrayLevels
import Formalizations.CHBracket.ArrayHistories

/-!
# The first differing bit at a chosen coordinate

Time and the ordinal order of coordinates need not agree. Two
prefixes may already differ at larger coordinates when their
first differing bit at the selected coordinate is reached.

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

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

set_predicate Before_d / arrayBefore_m (K i x y) in S :=
  ⟪∃ r, rd_entry0_sat_l(r,i,K) ∧ ¬ r ∈ x ∧ r ∈ y ∧
    ∀ s ∈ r, rd_entry0_sat_l(s,i,K) → (s ∈ x ↔ s ∈ y)⟫

theorem before_diff (e : Before_d (S := S) K i x y) : Differ_d (S := S) K i x y := by
  obtain ⟨r,a,b,c,_⟩ := e
  exact ⟨r,a,fun h => b (h.mpr c)⟩

theorem before_or_after (Z : S.Models ZFC) (ow : S.IsOrdinal w) (f : Fn0_d w E K)
    (d : Differ_d (S := S) K i x y) :
    Before_d (S := S) K i x y ∨ Before_d (S := S) K i y x := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtainₛ A,g := ⟪r ∈ w | rd_entry0_sat_l(r,i,K) ∧ ¬ (r ∈ x ↔ r ∈ y)⟫
  obtain ⟨s,b,e⟩ := d
  obtain ⟨r,t,l⟩ := ow.wellOrder.least A (fun _ a => ((g _).mp a).1)
    ⟨s,(g _).mpr ⟨(coords Z f b).1,b,e⟩⟩
  obtain ⟨rw,a,v⟩ := (g _).mp t
  have h : ∀ j, S.mem j r → Rd_entry_d j i K → (S.mem j x ↔ S.mem j y) := by
    intro j jr z
    by_contra bad
    rcases l j ((g _).mpr ⟨(coords Z f z).1,z,bad⟩) with eq|rj
    · exact KP.mem_irrefl_d kp' _ ((eq _).mp jr)
    exact KP.mem_irrefl_d kp' _ ((ow.mem rw).transitive _ jr _ rj)
  by_cases m : S.mem r x
  · exact .inr ⟨r,a,fun n => v (iff_of_true m n),m,fun _ b' z => (h _ b' z).symm⟩
  exact .inl ⟨r,a,m,by_contra (fun n => v (iff_of_false m n)),h⟩

theorem before_up (on' : S.IsOrdinal n) (t : Trunc_d (S := S) n x u)
    (l : Trunc_d (S := S) n y v) (e : Before_d (S := S) K i u v) :
    Before_d (S := S) K i x y := by
  obtain ⟨r,a,b,c,h⟩ := e
  have rn := trunc_sub l _ c
  refine ⟨r,a,fun d => b ((trunc_on t rn).mpr d),(trunc_on l rn).mp c,?_⟩
  intro s sr z
  have sn := on'.transitive _ rn _ sr
  exact (trunc_on t sn).symm.trans ((h _ sr z).trans (trunc_on l sn))

theorem before_cut (Z : S.Models ZFC) (sc : S.SuccessorOf j i)
    (e : Agree_d (S := S) K i x y) (t : Trunc_d (S := S) r x u)
    (l : Trunc_d (S := S) r y v)
    (h : ∀ s, S.mem s r → Rd_entry_d s i K → (S.mem s x ↔ S.mem s y)) :
    Agree_d (S := S) K j u v := by
  intro k kj s a
  by_cases sr : S.mem s r
  · refine (trunc_on t sr).trans (Iff.trans ?_ (trunc_on l sr).symm)
    rcases succ_mem Z sc kj with ki|rfl
    · exact e _ ki _ a
    exact h _ sr a
  exact iff_of_false (fun b => sr (trunc_sub t _ b)) (fun b => sr (trunc_sub l _ b))

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

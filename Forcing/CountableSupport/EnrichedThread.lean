import RequestRecursion
import FamilyReading

/-! Definable invariants along the proper iteration thread. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

variable {x₀ : M.Domain}

/-- Use the same internal indexed choice for any definable extra
predicate on the prefix master. -/
theorem run_enriched {n} (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F T b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    {γ₀} (cof : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀)
    (idx : ∀ i a, Entry_d M i a A → M.mem a N ∧ M.mem a γ)
    (seq : M.IsSetFunctionFromTo pairs E ω W)
    (good : M.Domain → M.Domain → M.Domain → Prop)
    (η : Env M n) (φ : BinarySchema (n+8))
    (law : ∀ i y, φ.denote (requestEnv η F T b D V N A E) i y ↔
      ∃ α B R m τ, Entry_d M i α A ∧ Entry_d M α B F ∧ Entry_d M α R T ∧
        Row_pr_state_d pairs α B R b D N y ∧ KPair_d M y m τ ∧ good B R m)
    (step : ∀ i Y α B R β C S y m τ, M.mem α N → M.mem β N → M.mem β γ → M.MemberSubset α β →
      Entry_d M α B F → Entry_d M α R T → Entry_d M β C F → Entry_d M β S T →
      Row_link_d pairs α B R C S → Row_link_d pairs β C S D V →
      Entry_d M i Y E → Row_pr_state_d pairs α B R b D N y → KPair_d M y m τ → good B R m →
      ∃ z s σ, Row_pr_state_d pairs β C S b D N z ∧ KPair_d M z s σ ∧ good C S s ∧
        Row_pr_move_d pairs α B R b D V N β S Y y z)
    (init : ∃ α B R m τ, Entry_d M b α A ∧ Entry_d M α B F ∧ Entry_d M α R T ∧
      Row_pr_state_d pairs α B R b D N x₀ ∧ KPair_d M x₀ m τ ∧ good B R m) :
    ∃ X Q, M.IsSetFunctionFromTo pairs Q ω X ∧ Entry_d M b x₀ Q ∧
      (∀ i x, Entry_d M i x Q → Row_pr_thread_d pairs F T b D N A i x) ∧
      ∀ i j x y, M.SuccessorOf j i → Entry_d M i x Q → Entry_d M j y Q →
        Row_pr_advance_d pairs F T b D V N A E i x y := by
  apply serial_thread Z hw sys.empty η φ _ law _ init
  · rintro i j y hi ij ⟨α, B, R, m, τ, ia, hb, hr, st, key, good⟩
    obtain_dep ⟨l, il, hl⟩ := hw.1.2 i hi
    have same := Z.1.eq_of_same_members l j (fun t => (il t).trans (ij t).symm)
    have hj : M.mem j ω := same ▸ hl
    have f := cof.isSetFunctionFromTo
    obtain_dep ⟨β, bg, jb⟩ := f.2.2 j hj
    obtain ⟨an, _⟩ := idx i α ia
    obtain ⟨bn, lt⟩ := idx j β jb
    obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hd lt
    obtain_dep ⟨Y, _, iy⟩ := seq.2.2 i hi
    have ab : M.MemberSubset α β := by
      rcases cof.isNondecreasing.2 i hi j hj ij.predecessor_mem α β ia jb with eq | lt'
      · exact eq ▸ fun _ h => h
      exact (cof.1.1.mem bg).transitive.memberSubset lt'
    have first := sys.links α β B R C S hb hr hc hs ab
    have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
    have last := sys.links β γ C S D V hc hs hd hv (ord.transitive.memberSubset lt)
    obtain_dep ⟨z, s, σ, new, code, valid, mv⟩ :=
      step i Y α B R β C S y m τ an bn lt ab hb hr hc hs first last iy st key good
    exact ⟨z, ⟨β, C, S, s, σ, jb, hc, hs, new, code, valid⟩,
      j, α, B, R, β, C, S, Y, ij, ia, jb, hb, hr, hc, hs, iy, mv⟩
  rintro i y ⟨α, B, R, _, _, ia, hb, hr, st, _⟩
  exact ⟨α, B, R, ia, hb, hr, st⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport

import HullTables
import HullFinite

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

variable {ω A b δ F T γ D V H : M.Domain}

private theorem add_four (hw : M.IsOmega ω) {E} (size : M.CardinalLessOrEqual pairs E ω)
    (a b c d : M.Domain) :
    ∃ Y, M.CardinalLessOrEqual pairs Y ω ∧ ∀ N, M.MemberSubset Y N →
      M.MemberSubset E N ∧ M.mem a N ∧ M.mem b N ∧ M.mem c N ∧ M.mem d N := by
  obtain_dep ⟨E₁, h₁⟩ := KP.exists_insert kp E a
  obtain_dep ⟨E₂, h₂⟩ := KP.exists_insert kp E₁ b
  obtain_dep ⟨E₃, h₃⟩ := KP.exists_insert kp E₂ c
  obtain_dep ⟨Y, h₄⟩ := KP.exists_insert kp E₃ d
  have small := ZF.countable_insert_l pairs zf hw (ZF.countable_insert_l pairs zf hw
    (ZF.countable_insert_l pairs zf hw (ZF.countable_insert_l pairs zf hw size h₁) h₂) h₃) h₄
  refine ⟨Y, small, fun N inc => ?_⟩
  have i₃ x h := inc x ((h₄ x).mpr (Or.inl h))
  have i₂ x h := i₃ x ((h₃ x).mpr (Or.inl h))
  have i₁ x h := i₂ x ((h₂ x).mpr (Or.inl h))
  exact ⟨fun x h => i₁ x ((h₁ x).mpr (Or.inl h)), i₁ a ((h₁ a).mpr (Or.inr rfl)),
    i₂ b ((h₂ b).mpr (Or.inr rfl)), i₃ c ((h₃ c).mpr (Or.inr rfl)), inc d ((h₄ d).mpr (Or.inr rfl))⟩

/-- Choose the tables and name selectors before asking the proper
iteration lemma for a hull. The extra countable set E is arbitrary. -/
theorem prepare_hull (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F T b)
    (hd : Entry_d M γ D F) (A V H : M.Domain) {E} (size : M.CardinalLessOrEqual pairs E ω) :
    ∃ Y, M.CardinalLessOrEqual pairs Y ω ∧ ∀ N, M.MemberSubset Y N →
      M.MemberSubset E N ∧ ∃ P L W f g R, M.TransitiveSet P ∧ PairClosed M P ∧
        Chooser Z fitSchema P b f ∧ M.mem f N ∧ Chooser Z answerSchema P b g ∧ M.mem g N ∧
        Inside M P N ω ∧ Inside M P N A ∧ Inside M P N F ∧ Inside M P N T ∧
        Inside M P N D ∧ Inside M P N V ∧ Inside M P N H ∧ Inside M P N L ∧
        Inside M P N R ∧ (∀ X n, M.mem n ω → M.MemberSubset X n → M.mem X R ∧ Inside M P N X) ∧
        Traced M N b A ∧ M.IsCartesianProduct pairs W D D ∧ Traced M N b W ∧
        M.IsSetFunction pairs L ∧ ∀ i, M.mem i γ → ∀ B S, Entry_d M i B F → Entry_d M i S T →
          ∃ J, Entry_d M i J L ∧ Continuations Z ω A B S b D V H J := by
  obtain_dep ⟨L, funL, rows⟩ := row_tables Z sys hd ω A V H
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs D D
  obtain_dep ⟨a, U, au, aa⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b A
  obtain_dep ⟨w, C, wc, ww⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b W
  obtain_dep ⟨R, small, all⟩ := finite_requests Z hw
  obtain_dep ⟨E₀, join⟩ := KP.exists_unionOfTwo kp E R
  have s₀ := ZF.countable_union_two_l pairs zf hw size small join
  obtain_dep ⟨E₁, s₁, h₁⟩ := add_four Z hw s₀ ω A F T
  obtain_dep ⟨E₂, s₂, h₂⟩ := add_four Z hw s₁ D V H L
  obtain_dep ⟨E₃, s₃, h₃⟩ := add_four Z hw s₂ R W U C
  obtain_dep ⟨χ, P, reg, lt, hered, cover⟩ := ZFC.h_cover_l pairs Z hw E₃
  have trans := ZF.h_transitive_l pairs zf hered
  have closed : PairClosed M P := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt hered xy hx hy
  obtain_dep ⟨f, sel⟩ := name_selector Z fitSchema b P
  obtain_dep ⟨g, ans⟩ := name_selector Z answerSchema b P
  obtain_dep ⟨Y₁, hf⟩ := KP.exists_insert kp E₃ f
  obtain_dep ⟨Y, hg⟩ := KP.exists_insert kp Y₁ g
  refine ⟨Y, ZF.countable_insert_l pairs zf hw (ZF.countable_insert_l pairs zf hw s₃ hf) hg,
    fun N inc => ?_⟩
  have sub x h := inc x ((hg x).mpr (.inl h))
  have e₃ : M.MemberSubset E₃ N := fun x h => sub x ((hf x).mpr (.inl h))
  obtain ⟨e₂, rn, wn, un, cn⟩ := h₃ N e₃
  obtain ⟨e₁, dn, vn, hn, ln⟩ := h₂ N e₂
  obtain ⟨e₀, on, an, fn, tn⟩ := h₁ N e₁
  obtain ⟨p₂, rp, _, _, _⟩ := h₃ P (trans E₃ cover)
  obtain ⟨p₁, dp, vp, hp, lp⟩ := h₂ P p₂
  obtain ⟨_, op, ap, fp, tp⟩ := h₁ P p₁
  refine ⟨fun x h => e₀ x ((join x).mpr (.inl h)), P, L, W, f, g, R, trans, closed, sel,
    sub f ((hf f).mpr (.inr rfl)), ans, inc g ((hg g).mpr (.inr rfl)),
    ⟨op, on⟩, ⟨ap, an⟩, ⟨fp, fn⟩, ⟨tp, tn⟩, ⟨dp, dn⟩, ⟨vp, vn⟩, ⟨hp, hn⟩,
    ⟨lp, ln⟩, ⟨rp, rn⟩, ?_, ⟨an, U, a, un, au, aa⟩, prod, ⟨wn, C, w, cn, wc, ww⟩, funL, rows⟩
  intro X n hx xn
  have xr := all X n hx xn
  exact ⟨xr, trans R rp X xr, e₀ X ((join X).mpr (.inr xr))⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport

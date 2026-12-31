import SplitAdvance
import HullPreparation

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

variable {ω A b δ F T γ D V H K p J W : M.Domain}

/-- The strengthened induction property for one specific splitter.
Ordinary properness alone does not assert this property. -/
def SplitsLift (ω b B R N X : M.Domain) (U : M.Domain → Prop) : Prop :=
  let L := extension_l M zf B R B U
  ∀ e : M.Domain → L.Domain, (∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) →
    ∀ Y, Ng_mem_d M B R B U N Y → InfiniteReal_d L (e ω) Y → Split_d L (e ω) Y (e X)

def SplitMoves (ω b F T γ D V H p J N X : M.Domain) : Prop :=
  ∀ α B R, M.mem α γ → M.mem α N → Entry_d M α B F → Entry_d M α R T →
    ∀ s, Mstr_d M B R B N s → ∀ U, Generic_d M B R B U → U s →
      SplitsLift Z ω b B R N X U →
      ∀ q, Active M B D V U q → M.mem q N → Entry_d M q p V → ∀ k,
        ∃ r, M.mem r N ∧ Active M B D V U r ∧ Entry_d M r q V ∧ SplitTask_d M ω H V p X J k r

/-- One splitter for all member rows, all active conditions and all
requests. At the chosen prefix the splitter must still split the
infinite reals of the lifted hull. -/
theorem uniform_split_lift {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (fam : OmegaSplit_d M ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (bits : Bits M W D V H K) (hp : M.mem p D)
    (rich : RichRows M ω D V H p) (sch : Miller.Schedule M ω J)
    {E} (small : M.CardinalLessOrEqual pairs E ω) :
    ∃ χ I N X, Hsub_d pairs ω χ I N ∧ M.MemberSubset E N ∧
      M.mem ω N ∧ M.mem F N ∧ M.mem T N ∧ M.mem b N ∧ M.mem p N ∧
      (∀ β, M.mem β N → Row_pil_stage_d pairs F T b N β) ∧
      M.mem X A ∧ (∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X) ∧
      ∃ w v, Hlift_d M ω δ F T b χ I N w v ∧ SplitMoves Z ω b F T γ D V H p J N X := by
  obtain_dep ⟨t, L, graph, dt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b D
  obtain_dep ⟨E₁, s₁, h₁⟩ := add_four Z hw small ω F T D
  obtain_dep ⟨E₂, s₂, h₂⟩ := add_four Z hw s₁ V H p L
  obtain_dep ⟨κ, P, reg, lt, layer, cover⟩ := ZFC.h_cover_l pairs Z hw E₂
  have tr := ZF.h_transitive_l pairs zf layer
  have closed : PairClosed M P := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt layer xy hx hy
  obtain ⟨e₁, vp, hp', _, _⟩ := h₂ P (tr E₂ cover)
  obtain ⟨_, wp, fp, tp, dp⟩ := h₁ P e₁
  obtain_dep ⟨f, sel⟩ := name_selector Z setSchema b P
  obtain_dep ⟨g, pick⟩ := name_selector Z markSchema b P
  obtain_dep ⟨E₃, hf⟩ := KP.exists_insert kp E₂ f
  obtain_dep ⟨E₄, hg⟩ := KP.exists_insert kp E₃ g
  have size := ZF.countable_insert_l pairs zf hw (ZF.countable_insert_l pairs zf hw s₂ hf) hg
  obtain_dep ⟨C, χ, I, N, w, v, _, family, hull, inc, wn, fn, tn, _, bn, aux, _, lift, _⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it size
  have pil := row_pr_induction_l Z rule it family hull lift fn tn aux wn
  have sub x h := inc x ((hg x).mpr (.inl h))
  obtain ⟨s, vn, hn, pn, ln⟩ := h₂ N (fun x h => sub x ((hf x).mpr (.inl h)))
  have en := (h₁ N s).1
  have dn := (h₁ N s).2.2.2.2
  obtain_dep ⟨X, xa, splits⟩ := split_hull Z hw fam hull.2.2.2.2.1
  refine ⟨χ, I, N, X, hull, en, wn, fn, tn, bn, pn, pil, xa, splits, w, v, lift, ?_⟩
  intro α B R ha an hb hr m master U gen gm kept q active qn qp k
  have sys := it.1
  have row := sys.stages α B R hb hr
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have link := sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset ha)
  have gb := gen.upward m b gm row.base (row.top m master.1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨τ, name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G, gv⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  have filter := gname_value_l zf row.order gen name gv e chk
  exact split_advance Z hull closed tr row (sys.stages γ D V hd hv).order link gen master gm
    e chk full inj filter (kept e chk) sel (sub f ((hf f).mpr (.inr rfl))) pick
    (inc g ((hg g).mpr (.inr rfl)))
    ⟨(trans_entry_l tr fp hb).2, hull_lookup Z hull sys.conditions.2.1 fn an hb⟩
    ⟨(trans_entry_l tr tp hr).2, hull_lookup Z hull sys.relations.2.1 tn an hr⟩
    ⟨wp, wn⟩ ⟨dp, dn⟩ ⟨vp, vn⟩ ⟨hp', hn⟩ ⟨dn, L, t, ln, graph, dt⟩
    rich hp bits active qn qp sch k

theorem uniform_split_moves {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (fam : OmegaSplit_d M ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (bits : Bits M W D V H K) (hp : M.mem p D)
    (rich : RichRows M ω D V H p) (sch : Miller.Schedule M ω J)
    {E} (small : M.CardinalLessOrEqual pairs E ω) :
    ∃ χ I N X, Hsub_d pairs ω χ I N ∧ M.MemberSubset E N ∧
      M.mem ω N ∧ M.mem F N ∧ M.mem T N ∧ M.mem b N ∧ M.mem p N ∧
      (∀ β, M.mem β N → Row_pil_stage_d pairs F T b N β) ∧
      M.mem X A ∧ (∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X) ∧
      SplitMoves Z ω b F T γ D V H p J N X := by
  obtain_dep ⟨χ, I, N, X, hull, inc, wn, fn, tn, bn, pn, pil, xa, splits, _, _, _, moves⟩ :=
    uniform_split_lift Z hw fam rule pr it hd hv bits hp rich sch small
  exact ⟨χ, I, N, X, hull, inc, wn, fn, tn, bn, pn, pil, xa, splits, moves⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport

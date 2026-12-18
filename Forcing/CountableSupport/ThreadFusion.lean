import RequestFusion
import HullPreparation

/-! Common fusion for scheduled quotient moves. -/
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

/-- The fusion extends every prefix master exactly and realizes every
anchor in the final quotient, including at nonstandard indices. -/
def Fused (I : kpair_convention_l.Interpretation M) (F T b D V N A Q q : M.Domain) : Prop :=
  ∀ i y α B R m τ, Entry_d M i y Q → Entry_d M i α A →
    Entry_d M α B F → Entry_d M α R T → KPair_d M y m τ → M.mem m B → Name_d M B τ →
      M.IsRestrictionOf I m q α ∧ Row_quot_lower_d I α B R b D V N τ m q

/-- The support argument for any schedule of quotient moves. One may
start at an arbitrary prescribed master and quotient name. The runner
uses the internal cofinal sequence of N ∩ γ, not an external sequence. -/
theorem fuse_schedule_with {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {τ}
    (hull : Hsub_d pairs ω χ I N) (fn : M.mem F N) (wn : M.mem ω N)
    (rule : Row_rule_d pairs true ω φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (gn : M.mem γ N) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (an : M.mem α N) (ag : M.mem α γ) (hb : Entry_d M α B F) (hr : Entry_d M α R T)
    (master : Mstr_d M B R B N m) (name : Name_d M B τ)
    (E : M.Domain) (goal : M.Domain → Prop)
    (runner : ∀ γ₀ A x, M.IsCofinalOrdinalSequence pairs A ω γ₀ →
      (∀ i a, Entry_d M i a A → M.mem a N ∧ M.mem a γ) →
      Entry_d M b α A → KPair_d M x m τ →
      ∃ X Q, M.IsSetFunctionFromTo pairs Q ω X ∧ Entry_d M b x Q ∧
        (∀ i y, Entry_d M i y Q → Row_pr_thread_d pairs F T b D N A i y) ∧
        (∀ i j y z, M.SuccessorOf j i → Entry_d M i y Q → Entry_d M j z Q →
          Row_pr_advance_d pairs F T b D V N A E i y z) ∧
        ∀ q, M.mem q D → Fused pairs F T b D V N A Q q → goal q) :
    ∃ q, M.mem q D ∧ M.IsRestrictionOf pairs m q α ∧ Row_quot_lower_d pairs α B R b D V N τ m q ∧
      goal q ∧ (M.IsSetFunction pairs E →
        (∀ Y, M.mem Y N → Dense_set_d M D V D Y → ∃ i, M.mem i ω ∧ Entry_d M i Y E) →
        Mstr_d M D V D N q) ∧
      ∀ U, Generic_d M D V D U → U q → ∀ i, M.mem i ω →
        ∃ Y r, Entry_d M i Y E ∧ U r ∧ M.mem r Y := by
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  have dn := hull_lookup Z hull sys.conditions.2.1 fn gn hd
  obtain_dep ⟨hw, reg, lt, layer, count, _, _, _, _, model, incl, elem⟩ := id hull
  obtain_dep ⟨C, γ₀, _, _, cut, cof, le, _, _, _, _, _, _, support⟩ :=
    row_model_sequence_l Z hw reg lt layer model.2 incl elem count wn lim gn ag an dn fin.order
  have ac := (cut α).mpr ⟨an, ag⟩
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs (show M.MemberSubset C N from
    fun x h => ((cut x).mp h).1)
  obtain_dep ⟨g, hg⟩ := count
  obtain_dep ⟨A, seq, strict, start⟩ := ZF.cc_strict_cofinal_from_l pairs zf hw cof
    (ZF.exists_compositionInjection zf pairs hf hg) ac
  have weak : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀ :=
    ⟨strict.1, ⟨strict.isIncreasing.1, fun i hi j hj ij u v iu jv =>
      .inr (strict.isIncreasing.2 i hi j hj ij u v iu jv)⟩, strict.2.2⟩
  obtain_dep ⟨x, code⟩ := (pairs).total m τ
  obtain_dep ⟨X, Q, run, zero, states, moves, finish⟩ := runner γ₀ A x strict
    (fun i a ia => (cut a).mp (seq.output_mem_of_pairMember ia)) (start b sys.empty) code
  have gd := (sys.conditions.2.2 γ).mpr ⟨D, hd⟩
  have small : M.mem γ₀ δ := by
    by_cases eq : γ₀ = γ
    · exact eq.symm ▸ gd
    have sg := Structure.IsOrdinal.mem_of_properSubset Z.1 cof.1.1 lim.1
      ⟨le, fun h => eq (Z.1.eq_of_same_members γ₀ γ h)⟩ (KP.difference_exists_d kp γ₀ γ)
    exact sys.conditions.1.transitive γ gd γ₀ sg
  obtain_dep ⟨P, hp⟩ := (sys.conditions.2.2 γ₀).mp small
  obtain_dep ⟨S, hs⟩ := (sys.relations.2.2 γ₀).mp small
  obtain_dep ⟨F', T', hf', ht', _, limit⟩ := row_iteration_limit_l zf hw rule it cof.1 hp hs
  have bound r (rd : M.mem r D) (rn : M.mem r N) :=
    support r rn (fin.rows r rd) (it.2.1 γ D hd r rd)
  obtain_dep ⟨q, hq, pre⟩ := row_pr_fuse_l Z hw sys (sys.conditions.1.transitive.memberSubset small)
    hf' ht' it.2.1 limit weak run states moves
  have fused : Fused pairs F T b D V N A Q q := by
    intro i y a U Y p t iy ia hu hy key hu' nt
    have stage := sys.stages a U Y hu hy
    have self : M.IsRestrictionOf pairs p p a :=
      ⟨(stage.rows p hu').graph, fun i v => ⟨fun h => ⟨(stage.rows p hu').domain i v h,h⟩,And.right⟩⟩
    exact row_pr_total_l zf hw sys hd hv hp hs le hf' ht' limit weak run states moves
      hq pre bound (weak.isSetFunctionFromTo.output_mem_of_pairMember ia) hu hy nt iy ia hy key
      (fun _ h => h) self (row_cut_base_l Z.1 (KP.exists_pair kp) stage hu')
  obtain ⟨rest,low⟩ := fused b x α B R m τ zero (start b sys.empty) hb hr code master.1 name
  have qd := (sys.links γ₀ γ P S D V hp hs hd hv le).mem q hq
  exact ⟨q,qd,rest,low,finish q qd fused,
    fun seq' dense => row_pr_master_l zf hw sys hd hv hp hs le hf' ht' limit weak run states moves
      seq' dense bound hq pre,
    thread_hits Z hw sys hd hv hp hs le hf' ht' limit weak run states moves hq pre bound⟩

/-- The scheduled-request version for clients needing only generic hits. -/
theorem fuse_schedule {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {τ}
    (hull : Hsub_d pairs ω χ I N) (fn : M.mem F N) (wn : M.mem ω N)
    (rule : Row_rule_d pairs true ω φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (gn : M.mem γ N) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (an : M.mem α N) (ag : M.mem α γ) (hb : Entry_d M α B F) (hr : Entry_d M α R T)
    (master : Mstr_d M B R B N m) (name : Name_d M B τ)
    (E : M.Domain)
    (runner : ∀ γ₀ A x, M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀ →
      (∀ i a, Entry_d M i a A → M.mem a N ∧ M.mem a γ) →
      Entry_d M b α A → KPair_d M x m τ →
      ∃ X Q, M.IsSetFunctionFromTo pairs Q ω X ∧ Entry_d M b x Q ∧
        (∀ i y, Entry_d M i y Q → Row_pr_thread_d pairs F T b D N A i y) ∧
        ∀ i j y z, M.SuccessorOf j i → Entry_d M i y Q → Entry_d M j z Q →
          Row_pr_advance_d pairs F T b D V N A E i y z) :
    ∃ q, M.mem q D ∧ M.IsRestrictionOf pairs m q α ∧ Row_quot_lower_d pairs α B R b D V N τ m q ∧
      (M.IsSetFunction pairs E →
        (∀ Y, M.mem Y N → Dense_set_d M D V D Y → ∃ i, M.mem i ω ∧ Entry_d M i Y E) →
        Mstr_d M D V D N q) ∧
      ∀ U, Generic_d M D V D U → U q → ∀ i, M.mem i ω →
        ∃ Y r, Entry_d M i Y E ∧ U r ∧ M.mem r Y := by
  obtain_dep ⟨q,hq,rest,low,_,make,hits⟩ :=
    fuse_schedule_with Z hull fn wn rule it lim gn hd hv an ag hb hr master name E
      (fun _ => True) (by
        intro γ₀ A x strict idx start key
        have weak : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀ :=
          ⟨strict.1, ⟨strict.isIncreasing.1, fun i hi j hj ij u v iu jv =>
            .inr (strict.isIncreasing.2 i hi j hj ij u v iu jv)⟩, strict.2.2⟩
        obtain_dep ⟨X,Q,seq,init,states,moves⟩ := runner γ₀ A x weak idx start key
        exact ⟨X,Q,seq,init,states,moves,fun _ _ _ => trivial⟩)
  exact ⟨q,hq,rest,low,make,hits⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport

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

variable {ω A b δ F T γ D V H K α p : M.Domain}

/-- The same X is used on all pairs of member cuts. In particular,
neither a new prefix generic nor a new active condition changes X.
The transition starts from finite realizability for X. -/
def UniformMoves (ω A b F T γ D V H p α N X : M.Domain) : Prop :=
  ∀ i B R j C S, M.mem i γ → M.mem i N → M.mem j γ → M.mem j N →
    M.MemberSubset α i → M.MemberSubset i j →
    Entry_d M i B F → Entry_d M i R T → Entry_d M j C F → Entry_d M j S T →
    ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b B R U →
      ∀ r, M.mem r N → M.mem r D → Entry_d M r p V → Possible M ω B D V H r X U →
        ∀ k, M.mem k ω → HullMove Z ω A b B C S D V H N r X k U

theorem uniform_moves {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (base : PBase_d pairs ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (bits : Bits M ω D V H K) (hp : M.mem p D)
    (stable : Stable Z ω A b F T γ D V H p α)
    {E Y k} (small : M.CardinalLessOrEqual pairs E ω) (ya : M.mem Y A) (hk : M.mem k ω) :
    ∃ χ I N X, Hsub_d pairs ω χ I N ∧ M.MemberSubset E N ∧
      M.mem ω N ∧ M.mem A N ∧ M.mem δ N ∧ M.mem F N ∧ M.mem T N ∧ M.mem b N ∧
      (∀ β, M.mem β N → Row_pil_stage_d pairs F T b N β) ∧
      M.mem X A ∧ M.MemberSubset X Y ∧ (∀ x, M.mem x X → M.mem k x) ∧
      UniformMoves Z ω A b F T γ D V H p α N X := by
  obtain_dep ⟨E', size, prep⟩ := prepare_hull Z hw it.1 hd A V H small
  obtain_dep ⟨χ, I, N, X, hull, inc, wn, an, δn, fn, tn, bn, pil, xa, xy, above, lower, _⟩ :=
    PPoint.master_family Z hw base rule pr it size ya hk
  obtain_dep ⟨en, P, L, W, f, g, Q, tr, closed, sel, sf, ans, sg, wo, ao, fo, to', dn,
    vn, hn, ln, finite, requests, trace, prod, codes, funL, rows⟩ := prep N inc
  refine ⟨χ, I, N, X, hull, en, wn, an, δn, fn, tn, bn, pil, xa, xy, above, ?_⟩
  intro i B R j C S hi iN hj jN ai ij hb hr hc hs m master U gen gm kept r rn rd rp can l hl
  have sys := it.1
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have O := (sys.stages γ D V hd hv).order
  have first := sys.links i j B R C S hb hr hc hs ij
  have last := sys.links j γ C S D V hc hs hd hv (ord.transitive.memberSubset hj)
  have late := stable j C S hj (fun x hx => ij x (ai x hx)) hc hs
  obtain_dep ⟨J, jl, table⟩ := rows j hj C S hc hs
  have get {L i x} (funL : M.IsSetFunction pairs L) (inside : Inside M P N L)
      (hin : M.mem i N) (ix : Entry_d M i x L) : Inside M P N x :=
    ⟨(trans_entry_l tr inside.1 ix).2, hull_lookup Z hull funL inside.2 hin ix⟩
  exact hull_advance Z enum onto hw (sys.stages i B R hb hr) (sys.stages j C S hc hs)
    first last O gen bits kept table
    (fun G g kept' q hq qr => late G g kept' q hq (O.trans q r p hq.1 rd hp qr rp))
    hull closed sel sf ans sg (get sys.conditions.2.1 fo iN hb) (get sys.relations.2.1 to' iN hr)
    wo ao (get sys.conditions.2.1 fo jN hc) (get sys.relations.2.1 to' jN hs)
    dn vn hn (get funL ln jN jl) ⟨tr D dn.1 r rd, rn⟩ finite requests tr trace prod codes
    master gm (base.1 X xa).1 lower can hl
end RowQuotient

end InfinitaryCombinatorics.CountableSupport

import TracePreservation

/-! Simultaneous requests at any nonzero row equipped with a lifted trace. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowQuotient
open Miller YesMetaZFC.SetTheory.Internal

variable {w b δ F T γ D V X Y p : M.Domain}

/-- An inner hull chooses a witness and its countable list of requests.
The list may depend on the hull, so put it only into the outer hull.
The very same master condition works for every request. -/
theoremₛ meet_requests {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) (hw : M.IsOmega w)
    (rule : Row_rule_d pairs true w φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true w b φ ρ δ F T)
    (bg : M.mem b γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (next : LiftedTraceSuccessors Z w b δ F T γ D V)
    (hp : M.mem p D) (small : M.CardinalLessOrEqual pairs Y w)
    (task : M.Domain → M.Domain → M.Domain → Prop)
    (choose : ∀ N, M.CardinalLessOrEqual pairs N w → M.MemberSubset Y N → RefinesIn M D V N →
      ∃ x Q L, M.mem x X ∧ M.IsSetFunctionFromTo pairs Q w L ∧
        ∀ i E, Entry_d M i E Q → TraceDense_d M D V N E ∧ ∀ r, M.mem r E → task x i r) :
    ∃ m, M.mem m D ∧ Entry_d M m p V ∧ ∃ x, M.mem x X ∧ ∃ N W, TraceMaster_d M D V N W m ∧
      ∀ i, M.mem i w → ∃ E, M.mem E W ∧ TraceDense_d M D V N E ∧
        ∀ r, M.mem r E → task x i r := by
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  obtain_dep ⟨A,size,step⟩ := next
  obtain_dep ⟨B,both⟩ := KP.exists_unionOfTwo kp A Y
  obtain_dep ⟨f,refineIn⟩ := refine_seed Z hw D V
  obtain_dep ⟨C,bound,seed⟩ := add_four Z hw (ZF.countable_union_two_l pairs zf hw size small both)
    D p f γ
  obtain_dep ⟨_,χ,I,N,a,v,_,_,hull,inc,wn,fn,tn,_,bn,_,_,lift,_⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it bound
  obtain ⟨en,_,pn,hf,gn⟩ := seed N inc
  have closed := refineIn χ I N hull hf
  obtain_dep ⟨x,Q,L,hx,seq,req⟩ := choose N hull.2.2.2.2.1
    (fun t h => en t ((both t).mpr (.inr h))) closed
  obtain_dep ⟨C',cnt,seed'⟩ := add_four Z hw hull.2.2.2.2.1 Q N γ x
  obtain_dep ⟨_,κ,H,W,_,_,_,_,outer,inc',ww,_⟩ := row_iteration_pr_prepare_l Z hw rule pr it cnt
  obtain ⟨sub,qw,nw,_⟩ := seed' W inc'
  have adj := step χ I N κ H W hull outer (fun t h => en t ((both t).mpr (.inl h)))
    sub nw wn fn tn bn a v lift closed
  have stage := trace_induction Z enum onto hull outer sub nw fn tn wn rule it hd hv closed adj
  obtain_dep ⟨D₀,S,hb,hr⟩ := prefix_rows Z sys hd bg
  have le : M.MemberSubset b γ := fun t h => (sys.empty t h).elim
  obtain_dep ⟨m,master,mp⟩ := first_trace Z sys.empty (sys.stages b D₀ S hb hr) fin bn
    (stage gn b D₀ S D V bn le hb hr hd hv) hp pn
  refine ⟨m,master.1,mp,x,hx,N,W,master,fun i hi => ?_⟩
  obtain_dep ⟨E,_,ie⟩ := seq.2.2 i hi
  exact ⟨E,hull_lookup Z outer seq.1 qw (hull_nat Z outer ww i hi) ie,req i E ie⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport

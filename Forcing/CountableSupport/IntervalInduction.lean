import EnrichedThread

/-! Composition and transfinite induction for strengthened masters. -/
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

/-- Strengthen the proper iteration lemma by an arbitrary predicate
on masters. Projection, composition and ordinal induction only need
to know that each such master is a condition in its row. -/
def MasterInterval (test : M.Domain → M.Domain → M.Domain → Prop)
    (α B R b D V N : M.Domain) : Prop :=
  ∀ p τ K, test B R p → Row_quot_d pairs α B b D N K → Name_d M B τ → Mem_force_d M B R B p τ K →
    ∃ q, test D V q ∧ M.IsRestrictionOf pairs p q α ∧ Row_quot_lower_d pairs α B R b D V N τ p q

variable (test : M.Domain → M.Domain → M.Domain → Prop)
    (condition : ∀ B R p, test B R p → M.mem p B)

include condition in
theorem interval_id (row : Row_stage_d M α B R b) : MasterInterval Z test α B R b B R N := by
  intro m τ K trace _ _ _
  have self p (hp : M.mem p B) : M.IsRestrictionOf pairs p p α :=
    ⟨(row.rows p hp).graph, fun i s => ⟨fun h => ⟨(row.rows p hp).domain i s h, h⟩, And.right⟩⟩
  refine ⟨m, trace, self m (condition B R m trace), fun r a v c dec _ w splice => ?_⟩
  obtain_dep ⟨rd, _, _, rest, _, ca, _⟩ := dec
  have eq := rest.eq Z.1 (self r rd)
  have same := row_splice_absorb_l Z.1 (row.rows m (condition B R m trace)) splice
  subst a w
  exact ca.2.2

include condition in
/-- Compose the strengthened intervals by projecting the old name
and transferring it back through the middle master. -/
theorem interval_comp (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M C S C)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (left : MasterInterval Z test α B R b C S N)
    (right : MasterInterval Z test β C S b D V N) :
    MasterInterval Z test α B R b D V N := by
  intro m τ K trace quot name hit
  obtain_dep ⟨hw, reg, _, hh, _, _, _, _, _, model, sub, elem⟩ := hull
  obtain_dep ⟨σ, K', f, F, ns, qs, proj, cf, app, sk, rel⟩ :=
    row_project_name_l zf hw reg.isLimitOrdinal hh model.2 sub elem bn ab row last quot name hit
  obtain_dep ⟨s, good, ms, low⟩ := left m σ K' trace qs ns sk
  obtain_dep ⟨g, gn⟩ := gname_exists_l zf (first.mem b row.base)
  have accept := row_quot_accept_l zf row.order L first ns (condition C S s good) ms qs sk gn low
  obtain_dep ⟨Q, qt, nt, tk⟩ := row_quot_transfer_l zf row L first (condition C S s good) ms proj cf quot name ns
    hit rel gn accept
  obtain_dep ⟨q, out, sq, final⟩ := right s τ Q good qt nt tk
  exact ⟨q, out, ms.comp_l sq ab, row_quot_lower_comp_l zf hw reg.isLimitOrdinal hh model.2
    sub elem bn ab row L first proj app name (condition C S s good) ms sq low final⟩

def MasterStage (F T b N γ : M.Domain) : Prop :=
  M.mem γ N → ∀ α B R D V, M.mem α N → M.MemberSubset α γ →
    Entry_d M α B F → Entry_d M α R T → Entry_d M γ D F → Entry_d M γ V T →
      MasterInterval Z test α B R b D V N

include condition in
/-- The supplied formula permits induction over the model's own
ordinals. No well-foundedness of the external membership relation is used. -/
theorem interval_induction {n} (hull : Hsub_d pairs ω χ I N) (sys : Row_system_d pairs δ F T b)
    (hd : Entry_d M γ D F) (ψ : UnarySchema n) (η : Env M n)
    (law : ∀ i, ψ.denote η i ↔ MasterStage Z test F T b N i)
    (next : ∀ α B R β C S, M.mem α N → M.mem β N → M.MemberSubset β γ → M.SuccessorOf β α →
      Entry_d M α B F → Entry_d M α R T → Entry_d M β C F → Entry_d M β S T →
        MasterInterval Z test α B R b C S N)
    (limit : ∀ i C S, M.IsLimitOrdinal i → M.mem i N → M.MemberSubset i γ →
      Entry_d M i C F → Entry_d M i S T → (∀ j, M.mem j i → MasterStage Z test F T b N j) →
      ∀ α B R, M.mem α N → M.mem α i → Entry_d M α B F → Entry_d M α R T →
        MasterInterval Z test α B R b C S N) :
    MasterStage Z test F T b N γ := by
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  apply (law γ).mp
  apply ord.inductionWithin (ψ.denote η)
  · obtain_dep ⟨C, sep⟩ := ZF.separation_exists_d zf ψ.neg η γ
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using sep i⟩
  intro i io le ih
  have ig : M.MemberSubset i γ := le.elim (fun eq => eq ▸ fun _ h => h) ord.transitive.memberSubset
  apply (law i).mpr
  intro ni α B R C S an ai hb hr hc hs
  have ad := (sys.conditions.2.2 α).mpr ⟨B, hb⟩
  have id' := (sys.conditions.2.2 i).mpr ⟨C, hc⟩
  rcases sys.conditions.1.wellOrder.linear.compare α ad i id' with eq | lt | gt
  · have same := Z.1.eq_of_same_members α i eq
    subst α
    have bc := sys.conditions.2.1.2 i B C hb hc
    have rs := sys.relations.2.1.2 i R S hr hs
    subst B R
    exact interval_id Z test condition (sys.stages i C S hc hs)
  · rcases io.classify Z.1 with zero | ⟨j, jo, succ⟩ | lim
    · exact (zero α lt).elim
    · obtain_dep ⟨hw, _, _, hh, _, _, _, _, _, model, inc, elem⟩ := id hull
      have jn := selem_predecessor_l pairs model.2 (ZF.h_transitive_l pairs zf hh) zf hw inc elem ni jo succ
      have aj : M.MemberSubset α j := by
        rcases (succ α).mp lt with h | eq
        · exact jo.transitive.memberSubset h
        exact fun x hx => (eq x).mp hx
      have ji := succ.predecessor_mem
      obtain_dep ⟨P, L, hp, hl⟩ := prefix_rows Z sys hc ji
      exact interval_comp Z test condition hull jn aj (sys.stages α B R hb hr) (sys.stages j P L hp hl).order
        (sys.links α j B R P L hb hr hp hl aj)
        (sys.links j i P L C S hp hl hc hs (io.transitive.memberSubset ji))
        ((law j).mp (ih j ji) jn α B R P L an aj hb hr hp hl)
        (next j P L i C S jn ni ig succ hp hl hc hs)
    exact limit i C S lim ni ig hc hs (fun j ji => (law j).mp (ih j ji)) α B R an lt hb hr
  exact (KP.mem_irrefl_d kp i (ai i gt)).elim

end RowQuotient
end InfinitaryCombinatorics.CountableSupport

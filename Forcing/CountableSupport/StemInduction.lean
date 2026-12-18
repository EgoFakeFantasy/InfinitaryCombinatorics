import StemSuccessor

/-! Internal transfinite induction for finite support iterations with marked stems. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

theoremₛ common_stage (sys : Row_system_d pairs δ F K b) (ord : M.IsOrdinal α)
    (each : ∀ p, M.mem p D → ∃ i B, M.mem i α ∧ ent i B F ∧ M.mem p B)
    (hp : M.mem p D) (hq : M.mem q D) :
    ∃ i B R, M.mem i α ∧ ent i B F ∧ ent i R K ∧ M.mem p B ∧ M.mem q B := by
  obtain_dep ⟨i,B,hi,hb,pb⟩ := each p hp
  obtain_dep ⟨j,C,hj,hc,qc⟩ := each q hq
  obtain_dep ⟨R,hr⟩ := (sys.relations.2.2 i).mp ((sys.conditions.2.2 i).mpr ⟨B,hb⟩)
  obtain_dep ⟨T,ht⟩ := (sys.relations.2.2 j).mp ((sys.conditions.2.2 j).mpr ⟨C,hc⟩)
  rcases ord.wellOrder.linear.compare i hi j hj with eq | ij | ji
  · have eq' := Z.1.eq_of_same_members i j eq
    subst j
    have bc := sys.conditions.2.1.2 _ _ _ hb hc
    subst C
    exact ⟨i,B,R,hi,hb,hr,pb,qc⟩
  · have link := sys.links i j B R C T hb hr hc ht ((ord.mem hj).transitive.memberSubset ij)
    exact ⟨j,C,T,hj,hc,ht,link.mem p pb,qc⟩
  have link := sys.links j i C T B R hc ht hb hr ((ord.mem hi).transitive.memberSubset ji)
  exact ⟨i,B,R,hi,hb,hr,pb,link.mem q qc⟩

private theoremₛ zero_pieces (st : Row_stage_d M i B R b) (zero : ¬ ∃ j, M.mem j i) :
    Pieces_d pairs F K b S E B R := by
  have empty p (hp : M.mem p B) j x (jx : ent j x p) : False :=
    zero ⟨j,(st.rows p hp).domain j x jx⟩
  refine ⟨fun p hp => ⟨p,hp,st.order.refl p hp,fun j x h => (empty p hp j x h).elim⟩,?_⟩
  intro c p hp mp q hq _
  have eq := entry_ext_l M Z.1 (st.rows p hp).graph (st.rows q hq).graph
    (fun j x => iff_of_false (empty p hp j x) (empty q hq j x))
  subst q
  exact ⟨p,hp,mp,st.order.refl p hp,st.order.refl p hp⟩

variable {φ ψ : BinarySchema 1} {η₀ : Env M 0}
local_alias "stems" => successor (Definable.nameSchema (Stem.formula φ ψ))

/-- Induct on the internal ordinal. Neither the order of the stages nor
the model's finite supports have to be standard externally. -/
theoremₛ pieces (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (spec : Definable.Ordered.{u} (Stem.formula φ ψ)) (free : Stem.FreeSide.{u} φ)
    (hw : M.IsOmega w) (words : Fseq_space_d pairs w w S)
    (labels : M.IsSetInjectionFromTo pairs E I P)
    (it : Row_iteration_d pairs false w b stems η₀ δ F K)
    (hd : ent α D F) (hv : ent α V K) : Pieces_d pairs F K b S E D V := by
  have rule := order_rule_for Z false hw (Definable.ordered_factor Z _ spec η₀)
  have oa := it.1.conditions.1.mem ((it.1.conditions.2.2 α).mpr ⟨D,hd⟩)
  let ρ := (((((Definable.nilEnv F).push F).push K).push b).push S).push E
  let θ : UnarySchema 5 := {
    code := closedₛ prefix_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : θ.denote ρ i ↔ Prefix_d pairs F K b S E i :=
    readₛ prefix_sat_l pairs Z.1 (ρ.push i) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (rel α).mp ?_ D V hd hv
  apply oa.inductionWithin (θ.denote ρ)
  · obtain_dep ⟨C,hC⟩ := ZF.separation_exists_d zf θ.neg ρ α
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using hC i⟩
  intro i ord _ ih
  apply (rel i).mpr
  intro B R hb hr
  obtain_dep ⟨F',K',cut,_,part,action⟩ := row_iteration_step_l zf hw rule it hb hr
  rcases action with ⟨⟨j,succ⟩,_⟩ | lim
  · obtain_dep ⟨C,T,hc,ht⟩ := prefix_rows Z it.1 hb succ.predecessor_mem
    exact next_pieces Z enum onto spec free hw words labels it succ hc ht hb hr
      ((rel j).mp (ih j succ.predecessor_mem) C T hc ht)
  by_cases ne : ∃ j, M.mem j i
  · have each p (hp : M.mem p B) : ∃ j C, M.mem j i ∧ ent j C F ∧ M.mem p C := by
      obtain_dep ⟨j,C,hc,pc⟩ := row_lim_bounded_l zf part.1 hw lim.sup ne ((lim.conditions p).mp hp)
      obtain ⟨ji,hj⟩ := (cut.2 j C).mp hc
      exact ⟨j,C,ji,hj,pc⟩
    constructor
    · intro p hp
      obtain_dep ⟨j,C,T,hj,hc,ht,pc,_⟩ := common_stage Z it.1 ord each hp hp
      have link := it.1.links j i C T B R hc ht hb hr (ord.transitive.memberSubset hj)
      obtain_dep ⟨r,rc,rp,early⟩ := ((rel j).mp (ih j hj) C T hc ht).1 p pc
      exact ⟨r,link.mem r rc,(link.order r p rc pc).mpr rp,early⟩
    intro c p hp mp q hq mq
    obtain_dep ⟨j,C,T,hj,hc,ht,pc,qc⟩ := common_stage Z it.1 ord each hp hq
    have link := it.1.links j i C T B R hc ht hb hr (ord.transitive.memberSubset hj)
    obtain_dep ⟨r,rc,mr,rp,rq⟩ := ((rel j).mp (ih j hj) C T hc ht).2 c p pc mp q qc mq
    exact ⟨r,link.mem r rc,mr,(link.order r p rc pc).mpr rp,(link.order r q rc qc).mpr rq⟩
  exact zero_pieces Z (it.1.stages i B R hb hr) ne

end Centered
end InfinitaryCombinatorics.CountableSupport
